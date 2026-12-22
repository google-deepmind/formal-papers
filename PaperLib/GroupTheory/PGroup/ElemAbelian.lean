module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod

import Mathlib.FieldTheory.Finiteness

/-!
# Elementary Abelian $p$-Subgroups and the Quillen and Green–Leary Categories

This module defines elementary abelian $p$-subgroups of an arbitrary multiplicative group $G$,
establishes their permanence properties and $(\mathbb{Z}/p\mathbb{Z})$-linear correspondence, and
constructs the Quillen category $\mathcal{A}_p(G)$ and the $n$-th Green–Leary category
$\mathcal{A}_p^{(n)}(G)$ together with their faithful forgetful functors to `FGModuleCat (ZMod p)`
and the identity-on-objects embedding $\mathcal{A}_p(G) \hookrightarrow \mathcal{A}_p^{(n)}(G)$.

## Main declarations

- `Subgroup.IsElemAbelian`, `Subgroup.elemAbelianRank`, `zmodLinearMapEquivMonoidHom`,
  `Subgroup.IsElemAbelian.linearMapEquivMonoidHom`, `MonoidHom.toZModLinearMap`: elementary abelian
  $p$-subgroups, $\mathbb{F}_p$-rank, and linear–multiplicative correspondence.
- `QuillenCategory`, `QuillenCategory.Hom`, `QuillenCategory.ofLE`, `QuillenCategory.ofConj`,
  `QuillenCategory.toFGModuleCat`: the Quillen category $\mathcal{A}_p(G)$ and its faithful
  linearization functor.
- `GreenLearyCategory`, `GreenLearyCategory.Hom`, `GreenLearyCategory.ofLE`,
  `GreenLearyCategory.ofConj`, `GreenLearyCategory.toFGModuleCat`,
  `CategoryTheory.quillenToGreenLeary`: the $n$-th Green–Leary category $\mathcal{A}_p^{(n)}(G)$,
  its faithful linearization functor, and the faithful identity-on-objects embedding from
  `QuillenCategory`.
- `exists_nontrivial_isElemAbelian`, `not_isElemAbelian_two_top_zmod_four`,
  `instNontrivialQuillenCategoryZMod`, `isEmpty_quillenCategory_hom_top_bot_zmod_two`,
  `instNontrivialGreenLearyCategoryZMod`, `not_full_quillenToGreenLeary_zero_zmod_two_prod`:
  positive and negative `[Nontrivial]` witnesses.
-/

@[expose] public section

open CategoryTheory

/-! ### 1. Elementary Abelian $p$-Subgroups and Linear–Multiplicative Correspondence -/

section ElemAbelian

namespace Subgroup

/-- A subgroup $E \le G$ is an *elementary abelian $p$-subgroup* if $E$ is commutative and every
element $x \in E$ satisfies $x^p = 1$. -/
def IsElemAbelian (p : ℕ) {G : Type*} [Group G] (E : Subgroup G) : Prop :=
  IsMulCommutative ↥E ∧ ∀ x ∈ E, x ^ p = 1

lemma isElemAbelian_def (p : ℕ) {G : Type*} [Group G] (E : Subgroup G) :
    E.IsElemAbelian p = (IsMulCommutative ↥E ∧ ∀ x ∈ E, x ^ p = 1) := rfl

@[grind =]
lemma isElemAbelian_iff {p : ℕ} {G : Type*} [Group G] {E : Subgroup G} :
    E.IsElemAbelian p ↔ IsMulCommutative ↥E ∧ ∀ x ∈ E, x ^ p = 1 := Iff.rfl

/-- Commutativity extracted from `Subgroup.IsElemAbelian`. -/
theorem IsElemAbelian.isMulCommutative {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}
    (hE : E.IsElemAbelian p) : IsMulCommutative ↥E := hE.1

/-- Ambient $p$-th power law for elements of an elementary abelian $p$-subgroup. -/
theorem IsElemAbelian.pow_eq_one {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}
    (hE : E.IsElemAbelian p) {x : G} (hx : x ∈ E) : x ^ p = 1 := hE.2 x hx

/-- Subtype $p$-th power law on `↥E` for an elementary abelian $p$-subgroup. -/
theorem IsElemAbelian.coe_pow_eq_one {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}
    (hE : E.IsElemAbelian p) (x : ↥E) : x ^ p = 1 :=
  Subtype.ext (hE.2 x.val x.property)

/-- The trivial subgroup `⊥` is an elementary abelian $p$-subgroup for every $p \in \mathbb{N}$. -/
@[simp]
theorem isElemAbelian_bot (p : ℕ) (G : Type*) [Group G] :
    (⊥ : Subgroup G).IsElemAbelian p :=
  ⟨inferInstance, fun x hx ↦ by rw [Subgroup.mem_bot.mp hx, one_pow]⟩

/-- Any subgroup contained in an elementary abelian $p$-subgroup is elementary abelian. -/
theorem IsElemAbelian.mono {p : ℕ} {G : Type*} [Group G] {E₁ E₂ : Subgroup G}
    (hle : E₁ ≤ E₂) (hE₂ : E₂.IsElemAbelian p) : E₁.IsElemAbelian p := by
  refine ⟨⟨⟨fun a b ↦ ?_⟩⟩, fun x hx ↦ hE₂.2 x (hle hx)⟩
  have hcomm := @mul_comm' ↥E₂ _ hE₂.1 ⟨a.val, hle a.property⟩ ⟨b.val, hle b.property⟩
  exact Subtype.ext (congrArg (Subtype.val : ↥E₂ → G) hcomm)

/-- Homomorphic image of an elementary abelian $p$-subgroup is elementary abelian. -/
theorem IsElemAbelian.map {p : ℕ} {G H : Type*} [Group G] [Group H] {E : Subgroup G}
    (f : G →* H) (hE : E.IsElemAbelian p) : (E.map f).IsElemAbelian p := by
  have := hE.1
  refine ⟨inferInstance, fun y hy ↦ ?_⟩
  rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
  rw [← map_pow, hE.2 x hx, map_one]

/-- Preimage of an elementary abelian $p$-subgroup along an injective homomorphism is elementary
abelian. -/
theorem IsElemAbelian.comap_of_injective {p : ℕ} {G H : Type*} [Group G] [Group H]
    {E : Subgroup G} {f : H →* G} (hf : Function.Injective f) (hE : E.IsElemAbelian p) :
    (E.comap f).IsElemAbelian p := by
  have := hE.1
  refine ⟨E.comap_injective_isMulCommutative hf, fun x hx ↦ hf ?_⟩
  rw [map_pow, map_one]
  exact hE.2 (f x) hx

/-- The range of any group homomorphism from `Multiplicative V`, where $V$ is a `(ZMod p)`-module,
is an elementary abelian $p$-subgroup. -/
theorem isElemAbelian_range_of_module (p : ℕ) {V G : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Group G] (f : Multiplicative V →* G) : f.range.IsElemAbelian p := by
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  rcases MonoidHom.mem_range.mp hx with ⟨v, rfl⟩
  rw [← map_pow]
  have hv : v ^ p = 1 := by
    rw [← ofAdd_toAdd v, ← ofAdd_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p) p (Multiplicative.toAdd v),
      ZMod.natCast_self p, zero_smul, ofAdd_zero]
  rw [hv, map_one]

/-- For any `(ZMod p)`-module $V$, `(⊤ : Subgroup (Multiplicative V))` is elementary abelian. -/
@[simp]
theorem isElemAbelian_top_multiplicative (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    (⊤ : Subgroup (Multiplicative V)).IsElemAbelian p := by
  have h := isElemAbelian_range_of_module p (MonoidHom.id (Multiplicative V))
  rwa [MonoidHom.range_eq_top.mpr Function.surjective_id] at h

/-- Canonical `CommGroup` structure on `↥E` induced by `hE : E.IsElemAbelian p`. -/
@[instance_reducible]
def IsElemAbelian.commGroup {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}
    (hE : E.IsElemAbelian p) : CommGroup ↥E where
  __ := Subgroup.toGroup E
  mul_comm := have := hE.1; mul_comm'

/-- Canonical `(ZMod p)`-module structure on `Additive ↥E` induced by `hE : E.IsElemAbelian p`. -/
@[instance_reducible]
def IsElemAbelian.moduleZMod {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}
    (hE : E.IsElemAbelian p) :
    let _ := hE.commGroup; Module (ZMod p) (Additive ↥E) :=
  let _ := hE.commGroup
  AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hE.coe_pow_eq_one, ofMul_one]

/-- Rank (`(ZMod p)`-vector space dimension) of an elementary abelian $p$-subgroup $E \le G$
for a prime $p$ (meaningful under `[Finite ↥E]`, as `Module.finrank` defaults to `0` on
infinite-dimensional spaces). -/
noncomputable def elemAbelianRank (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (E : Subgroup G) (hE : E.IsElemAbelian p) : ℕ :=
  let _ := hE.commGroup
  let _ := hE.moduleZMod
  Module.finrank (ZMod p) (Additive ↥E)

lemma elemAbelianRank_def (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (E : Subgroup G) (hE : E.IsElemAbelian p) :
    E.elemAbelianRank p hE =
      (let _ := hE.commGroup; let _ := hE.moduleZMod
       Module.finrank (ZMod p) (Additive ↥E)) := rfl

/-- Cardinality of a finite elementary abelian $p$-subgroup equals $p^{\mathrm{rk}_p(E)}$. -/
theorem IsElemAbelian.natCard_eq_pow_elemAbelianRank {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {E : Subgroup G} [Finite ↥E] (hE : E.IsElemAbelian p) :
    Nat.card ↥E = p ^ E.elemAbelianRank p hE := by
  let _ := hE.commGroup
  let _ := hE.moduleZMod
  have : Finite (Additive ↥E) := ‹Finite ↥E›
  rw [elemAbelianRank_def, ← Nat.card_congr Additive.toMul,
    Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

/-- The trivial subgroup has elementary abelian rank $0$. -/
@[simp]
theorem elemAbelianRank_bot (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] :
    (⊥ : Subgroup G).elemAbelianRank p (isElemAbelian_bot p G) = 0 := by
  let _ := (isElemAbelian_bot p G).commGroup
  let _ := (isElemAbelian_bot p G).moduleZMod
  exact Module.finrank_zero_of_subsingleton

end Subgroup

/-- Canonical equivalence between `(ZMod p)`-linear maps `V →ₗ[ZMod p] Additive H` and group
homomorphisms `Multiplicative V →* H` for any `(ZMod p)`-module $V$ and commutative group $H$
whose additive group carries a `(ZMod p)`-module structure. -/
def zmodLinearMapEquivMonoidHom (p : ℕ) (V H : Type*) [AddCommGroup V] [Module (ZMod p) V]
    [CommGroup H] [Module (ZMod p) (Additive H)] :
    (V →ₗ[ZMod p] Additive H) ≃ (Multiplicative V →* H) where
  toFun f :=
    { toFun := fun x ↦ Additive.toMul (f (Multiplicative.toAdd x))
      map_one' := by rw [toAdd_one, map_zero, toMul_zero]
      map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, toMul_add] }
  invFun φ :=
    ({ toFun := fun v ↦ Additive.ofMul (φ (Multiplicative.ofAdd v))
       map_zero' := by rw [ofAdd_zero, map_one, ofMul_one]
       map_add' := fun v w ↦ by rw [ofAdd_add, map_mul, ofMul_mul] } :
        V →+ Additive H).toZModLinearMap p
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma zmodLinearMapEquivMonoidHom_apply {p : ℕ} {V H : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [CommGroup H] [Module (ZMod p) (Additive H)] (f : V →ₗ[ZMod p] Additive H)
    (x : Multiplicative V) :
    zmodLinearMapEquivMonoidHom p V H f x = Additive.toMul (f (Multiplicative.toAdd x)) := rfl

@[simp, grind =]
lemma zmodLinearMapEquivMonoidHom_symm_apply {p : ℕ} {V H : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [CommGroup H] [Module (ZMod p) (Additive H)]
    (φ : Multiplicative V →* H) (v : V) :
    (zmodLinearMapEquivMonoidHom p V H).symm φ v = Additive.ofMul (φ (Multiplicative.ofAdd v)) :=
  rfl

/-- Bridge equivalence `(V →ₗ[ZMod p] Additive ↥E) ≃ (Multiplicative V →* ↥E)` attached to an
elementary abelian $p$-subgroup `hE : E.IsElemAbelian p`. -/
def Subgroup.IsElemAbelian.linearMapEquivMonoidHom {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}
    (hE : E.IsElemAbelian p) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    let _ := hE.commGroup; let _ := hE.moduleZMod
    (V →ₗ[ZMod p] Additive ↥E) ≃ (Multiplicative V →* ↥E) :=
  let _ := hE.commGroup
  let _ := hE.moduleZMod
  zmodLinearMapEquivMonoidHom p V ↥E

lemma Subgroup.IsElemAbelian.linearMapEquivMonoidHom_def {p : ℕ} {G : Type*} [Group G]
    {E : Subgroup G} (hE : E.IsElemAbelian p) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    hE.linearMapEquivMonoidHom V =
      (let _ := hE.commGroup; let _ := hE.moduleZMod
       zmodLinearMapEquivMonoidHom p V ↥E) := rfl

/-- Reinterpret a group homomorphism between commutative groups with `(ZMod p)`-module additive
structures as a `(ZMod p)`-linear map. -/
def MonoidHom.toZModLinearMap (p : ℕ) {H₁ H₂ : Type*} [CommGroup H₁] [Module (ZMod p) (Additive H₁)]
    [CommGroup H₂] [Module (ZMod p) (Additive H₂)] (φ : H₁ →* H₂) :
    Additive H₁ →ₗ[ZMod p] Additive H₂ :=
  ({ toFun := fun x ↦ Additive.ofMul (φ (Additive.toMul x))
     map_zero' := by rw [toMul_zero, map_one, ofMul_one]
     map_add' := fun x y ↦ by rw [toMul_add, map_mul, ofMul_mul] } :
      Additive H₁ →+ Additive H₂).toZModLinearMap p

lemma MonoidHom.toZModLinearMap_def (p : ℕ) {H₁ H₂ : Type*} [CommGroup H₁]
    [Module (ZMod p) (Additive H₁)] [CommGroup H₂] [Module (ZMod p) (Additive H₂)] (φ : H₁ →* H₂) :
    φ.toZModLinearMap p =
      ({ toFun := fun x ↦ Additive.ofMul (φ (Additive.toMul x))
         map_zero' := by rw [toMul_zero, map_one, ofMul_one]
         map_add' := fun x y ↦ by rw [toMul_add, map_mul, ofMul_mul] } :
          Additive H₁ →+ Additive H₂).toZModLinearMap p := rfl

@[simp, grind =]
lemma MonoidHom.toZModLinearMap_apply {p : ℕ} {H₁ H₂ : Type*} [CommGroup H₁]
    [Module (ZMod p) (Additive H₁)] [CommGroup H₂] [Module (ZMod p) (Additive H₂)] (φ : H₁ →* H₂)
    (x : Additive H₁) :
    φ.toZModLinearMap p x = Additive.ofMul (φ (Additive.toMul x)) := rfl

end ElemAbelian

/-! ### 2. The Quillen Category $\mathcal{A}_p(G)$ -/

section QuillenCategorySection

universe v u

/-- Objects of the Quillen category $\mathcal{A}_p(G)$: elementary abelian $p$-subgroups of $G$. -/
@[ext]
structure QuillenCategory (p : ℕ) (G : Type u) [Group G] where
  /-- Underlying subgroup of $G$. -/
  subgroup : Subgroup G
  /-- Proof that `subgroup` is an elementary abelian $p$-subgroup of $G$. -/
  isElemAbelian : subgroup.IsElemAbelian p

namespace QuillenCategory

/-- Trivial elementary abelian $p$-subgroup `⊥` as an object of `QuillenCategory p G`. -/
def bot (p : ℕ) (G : Type u) [Group G] : QuillenCategory p G :=
  ⟨⊥, Subgroup.isElemAbelian_bot p G⟩

lemma bot_def (p : ℕ) (G : Type u) [Group G] :
    bot p G = ⟨⊥, Subgroup.isElemAbelian_bot p G⟩ := rfl

@[simp, grind =]
lemma bot_subgroup (p : ℕ) (G : Type u) [Group G] : (bot p G).subgroup = ⊥ := rfl

/-- `QuillenCategory p G` is inhabited by `bot p G`. -/
instance instInhabited (p : ℕ) (G : Type u) [Group G] : Inhabited (QuillenCategory p G) :=
  ⟨bot p G⟩

/-- When $G$ is finite, `QuillenCategory p G` is finite. -/
instance instFinite (p : ℕ) (G : Type u) [Group G] [Finite G] : Finite (QuillenCategory p G) :=
  Finite.of_injective QuillenCategory.subgroup fun _ _ ↦ QuillenCategory.ext

/-- Canonical `CommGroup` structure on `↥E.subgroup` for `E : QuillenCategory p G`. -/
instance instCommGroupSubgroup {p : ℕ} {G : Type u} [Group G] (E : QuillenCategory p G) :
    CommGroup ↥E.subgroup :=
  E.isElemAbelian.commGroup

/-- Canonical `(ZMod p)`-module structure on `Additive ↥E.subgroup` for
`E : QuillenCategory p G`. -/
instance instModuleZModAdditiveSubgroup {p : ℕ} {G : Type u} [Group G] (E : QuillenCategory p G) :
    Module (ZMod p) (Additive ↥E.subgroup) :=
  E.isElemAbelian.moduleZMod

/-- Finite generation of `Additive ↥E.subgroup` over `ZMod p` when $G$ is finite. -/
instance instModuleFiniteAdditiveSubgroup {p : ℕ} {G : Type u} [Group G] [Finite G]
    (E : QuillenCategory p G) : Module.Finite (ZMod p) (Additive ↥E.subgroup) :=
  let _ : Finite (Additive ↥E.subgroup) := inferInstanceAs (Finite ↥E.subgroup)
  Module.Finite.of_finite

/-- Image object $\mathrm{im}(\varphi) \in \mathcal{A}_p(G)$ of a homomorphism
`φ : Multiplicative V →* G`. -/
def rangeObj (p : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {G : Type u} [Group G]
    (φ : Multiplicative V →* G) : QuillenCategory p G :=
  ⟨φ.range, Subgroup.isElemAbelian_range_of_module p φ⟩

lemma rangeObj_def (p : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {G : Type u}
    [Group G] (φ : Multiplicative V →* G) :
    rangeObj p φ = ⟨φ.range, Subgroup.isElemAbelian_range_of_module p φ⟩ := rfl

@[grind =]
lemma rangeObj_subgroup (p : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {G : Type u}
    [Group G] (φ : Multiplicative V →* G) :
    (rangeObj p φ).subgroup = φ.range := rfl

/-- Corestriction of `φ : Multiplicative V →* G` as a `(ZMod p)`-linear map
`V →ₗ[ZMod p] Additive ↥(rangeObj p φ).subgroup`. -/
def rangeLinearMap (p : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {G : Type u}
    [Group G] (φ : Multiplicative V →* G) :
    V →ₗ[ZMod p] Additive ↥(rangeObj p φ).subgroup :=
  (zmodLinearMapEquivMonoidHom p V ↥(rangeObj p φ).subgroup).symm φ.rangeRestrict

@[simp, grind =]
lemma rangeLinearMap_apply (p : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {G : Type u}
    [Group G] (φ : Multiplicative V →* G) (v : V) :
    rangeLinearMap p φ v = Additive.ofMul (φ.rangeRestrict (Multiplicative.ofAdd v)) := rfl

@[grind =]
lemma coe_toMul_rangeLinearMap_apply (p : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {G : Type u} [Group G] (φ : Multiplicative V →* G) (v : V) :
    (Additive.toMul (rangeLinearMap p φ v)).val = φ (Multiplicative.ofAdd v) := rfl

section Morphisms

variable {p : ℕ} {G : Type u} [Group G]

/-- Morphisms in the Quillen category $\mathcal{A}_p(G)$: group homomorphisms $E_1 \to E_2$ induced
by conjugation by an ambient element $g \in G$. -/
@[ext]
structure Hom (E₁ E₂ : QuillenCategory p G) where
  /-- Underlying group homomorphism $E_1 \to E_2$. -/
  toMonoidHom : E₁.subgroup →* E₂.subgroup
  /-- Ambient conjugation witness $g \in G$ inducing `toMonoidHom`. -/
  exists_conj : ∃ g : G, ∀ x : E₁.subgroup, (toMonoidHom x : G) = g * (x : G) * g⁻¹

/-- Every morphism in `QuillenCategory p G` is injective as a group homomorphism. -/
theorem Hom.injective {E₁ E₂ : QuillenCategory p G} (f : Hom E₁ E₂) :
    Function.Injective f.toMonoidHom := by
  obtain ⟨g, hg⟩ := f.exists_conj
  intro x y hxy
  have hval : (f.toMonoidHom x : G) = (f.toMonoidHom y : G) := congrArg Subtype.val hxy
  rw [hg x, hg y] at hval
  exact Subtype.ext (mul_left_cancel (mul_right_cancel hval))

/-- Identity morphism in `QuillenCategory p G`. -/
def Hom.id (E : QuillenCategory p G) : Hom E E where
  toMonoidHom := MonoidHom.id E.subgroup
  exists_conj := ⟨1, fun x ↦ by simp⟩

/-- Composition of morphisms in `QuillenCategory p G`. -/
def Hom.comp {E₁ E₂ E₃ : QuillenCategory p G} (f : Hom E₁ E₂) (f' : Hom E₂ E₃) : Hom E₁ E₃ where
  toMonoidHom := f'.toMonoidHom.comp f.toMonoidHom
  exists_conj := by
    obtain ⟨g₁, hg₁⟩ := f.exists_conj
    obtain ⟨g₂, hg₂⟩ := f'.exists_conj
    refine ⟨g₂ * g₁, fun x ↦ ?_⟩
    change (f'.toMonoidHom (f.toMonoidHom x) : G) = (g₂ * g₁) * (x : G) * (g₂ * g₁)⁻¹
    rw [hg₂ (f.toMonoidHom x), hg₁ x]
    group

/-- Small category structure on `QuillenCategory p G`. -/
instance instCategory : SmallCategory (QuillenCategory p G) where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext]
lemma hom_ext {E₁ E₂ : QuillenCategory p G} {f g : E₁ ⟶ E₂} (h : f.toMonoidHom = g.toMonoidHom) :
    f = g := Hom.ext h

@[simp, grind =]
lemma id_toMonoidHom (E : QuillenCategory p G) :
    (𝟙 E : E ⟶ E).toMonoidHom = MonoidHom.id E.subgroup := rfl

@[simp, grind =]
lemma comp_toMonoidHom {E₁ E₂ E₃ : QuillenCategory p G} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) :
    (f ≫ g).toMonoidHom = g.toMonoidHom.comp f.toMonoidHom := rfl

/-- Subgroup-inclusion morphism $E_1 \to E_2$ in `QuillenCategory p G` for $E_1 \le E_2$. -/
def ofLE {E₁ E₂ : QuillenCategory p G} (h : E₁.subgroup ≤ E₂.subgroup) : E₁ ⟶ E₂ where
  toMonoidHom := Subgroup.inclusion h
  exists_conj := ⟨1, fun x ↦ by simp⟩

lemma ofLE_def {E₁ E₂ : QuillenCategory p G} (h : E₁.subgroup ≤ E₂.subgroup) :
    ofLE h = ⟨Subgroup.inclusion h, ⟨1, fun x ↦ by simp⟩⟩ := rfl

@[simp, grind =]
lemma ofLE_toMonoidHom {E₁ E₂ : QuillenCategory p G} (h : E₁.subgroup ≤ E₂.subgroup) :
    (ofLE h).toMonoidHom = Subgroup.inclusion h := rfl

/-- Morphism $E_1 \to E_2$ in `QuillenCategory p G` induced by conjugation by $g \in G$ whenever
$g E_1 g^{-1} \subseteq E_2$. -/
def ofConj {E₁ E₂ : QuillenCategory p G} (g : G)
    (h : ∀ x ∈ E₁.subgroup, g * x * g⁻¹ ∈ E₂.subgroup) : E₁ ⟶ E₂ where
  toMonoidHom :=
    { toFun := fun x ↦ ⟨g * (x : G) * g⁻¹, h x.val x.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }
  exists_conj := ⟨g, fun _ ↦ rfl⟩

@[simp, grind =]
lemma coe_ofConj_apply {E₁ E₂ : QuillenCategory p G} (g : G)
    (h : ∀ x ∈ E₁.subgroup, g * x * g⁻¹ ∈ E₂.subgroup) (x : E₁.subgroup) :
    ((ofConj g h).toMonoidHom x : G) = g * (x : G) * g⁻¹ := rfl

/-- Underlying `(ZMod p)`-linear map `Additive E₁.subgroup →ₗ[ZMod p] Additive E₂.subgroup` of a
Quillen morphism `f : E₁ ⟶ E₂`. -/
def Hom.toLinearMap {E₁ E₂ : QuillenCategory p G} (f : E₁ ⟶ E₂) :
    Additive E₁.subgroup →ₗ[ZMod p] Additive E₂.subgroup :=
  f.toMonoidHom.toZModLinearMap p

lemma Hom.toLinearMap_def {E₁ E₂ : QuillenCategory p G} (f : E₁ ⟶ E₂) :
    f.toLinearMap = f.toMonoidHom.toZModLinearMap p := rfl

@[simp, grind =]
lemma Hom.toLinearMap_apply {E₁ E₂ : QuillenCategory p G} (f : E₁ ⟶ E₂)
    (x : Additive E₁.subgroup) :
    f.toLinearMap x = Additive.ofMul (f.toMonoidHom (Additive.toMul x)) := rfl

@[simp, grind =]
lemma id_toLinearMap (E : QuillenCategory p G) :
    (𝟙 E : E ⟶ E).toLinearMap = LinearMap.id := by ext _; rfl

@[simp, grind =]
lemma comp_toLinearMap {E₁ E₂ E₃ : QuillenCategory p G} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := by ext _; rfl

/-- Every Quillen morphism induces an injective `(ZMod p)`-linear map. -/
theorem Hom.toLinearMap_injective {E₁ E₂ : QuillenCategory p G} (f : E₁ ⟶ E₂) :
    Function.Injective f.toLinearMap := fun _ _ hxy ↦
  Additive.toMul.injective (f.injective (Additive.ofMul.injective hxy))

end Morphisms

/-- Forgetful functor from `QuillenCategory p G` to `FGModuleCat (ZMod p)` for a finite group $G$
and prime $p$. -/
noncomputable def toFGModuleCat (p : ℕ) (G : Type u) [Group G] [Fact p.Prime] [Finite G] :
    QuillenCategory p G ⥤ FGModuleCat.{u} (ZMod p) where
  obj E := FGModuleCat.of (ZMod p) (Additive ↥E.subgroup)
  map f := FGModuleCat.ofHom f.toLinearMap
  map_id _ := FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

lemma toFGModuleCat_obj_coe (p : ℕ) (G : Type u) [Group G] [Fact p.Prime] [Finite G]
    (E : QuillenCategory p G) :
    ((toFGModuleCat p G).obj E : Type u) = Additive ↥E.subgroup := rfl

@[simp, grind =]
lemma toFGModuleCat_map_apply (p : ℕ) (G : Type u) [Group G] [Fact p.Prime] [Finite G]
    {E₁ E₂ : QuillenCategory p G} (f : E₁ ⟶ E₂) (x : (toFGModuleCat p G).obj E₁) :
    (toFGModuleCat p G).map f x = f.toLinearMap x := rfl

/-- The forgetful functor `QuillenCategory.toFGModuleCat p G` is faithful. -/
instance instFaithfulToFGModuleCat (p : ℕ) (G : Type u) [Group G] [Fact p.Prime] [Finite G] :
    (toFGModuleCat p G).Faithful where
  map_injective {_ _} f g hfg := by
    ext x
    have hx := ConcreteCategory.congr_hom hfg (Additive.ofMul x : (toFGModuleCat p G).obj _)
    exact congrArg Subtype.val (Additive.ofMul.injective hx)

end QuillenCategory

end QuillenCategorySection

/-! ### 3. The Green–Leary Category $\mathcal{A}_p^{(n)}(G)$ -/

section GreenLearyCategorySection

universe v u

/-- Objects of the $n$-th Green–Leary category $\mathcal{A}_p^{(n)}(G)$: elementary abelian
$p$-subgroups of $G$ (identical to the objects of $\mathcal{A}_p(G)$). -/
@[ext]
structure GreenLearyCategory (p : ℕ) (G : Type u) [Group G] (n : ℕ) where
  /-- Underlying subgroup of $G$. -/
  subgroup : Subgroup G
  /-- Proof that `subgroup` is an elementary abelian $p$-subgroup of $G$. -/
  isElemAbelian : subgroup.IsElemAbelian p

namespace GreenLearyCategory

/-- Trivial elementary abelian $p$-subgroup `⊥` in `GreenLearyCategory p G n`. -/
def bot (p : ℕ) (G : Type u) [Group G] (n : ℕ) : GreenLearyCategory p G n :=
  ⟨⊥, Subgroup.isElemAbelian_bot p G⟩

lemma bot_def (p : ℕ) (G : Type u) [Group G] (n : ℕ) :
    bot p G n = ⟨⊥, Subgroup.isElemAbelian_bot p G⟩ := rfl

@[simp, grind =]
lemma bot_subgroup (p : ℕ) (G : Type u) [Group G] (n : ℕ) : (bot p G n).subgroup = ⊥ := rfl

/-- `GreenLearyCategory p G n` is inhabited by `bot p G n`. -/
instance instInhabited (p : ℕ) (G : Type u) [Group G] (n : ℕ) :
    Inhabited (GreenLearyCategory p G n) := ⟨bot p G n⟩

/-- When $G$ is finite, `GreenLearyCategory p G n` is finite. -/
instance instFinite (p : ℕ) (G : Type u) [Group G] [Finite G] (n : ℕ) :
    Finite (GreenLearyCategory p G n) :=
  Finite.of_injective GreenLearyCategory.subgroup fun _ _ ↦ GreenLearyCategory.ext

/-- Canonical `CommGroup` structure on `↥E.subgroup` for `E : GreenLearyCategory p G n`. -/
instance instCommGroupSubgroup {p : ℕ} {G : Type u} [Group G] {n : ℕ}
    (E : GreenLearyCategory p G n) : CommGroup ↥E.subgroup :=
  E.isElemAbelian.commGroup

/-- Canonical `(ZMod p)`-module structure on `Additive ↥E.subgroup` for
`E : GreenLearyCategory p G n`. -/
instance instModuleZModAdditiveSubgroup {p : ℕ} {G : Type u} [Group G] {n : ℕ}
    (E : GreenLearyCategory p G n) : Module (ZMod p) (Additive ↥E.subgroup) :=
  E.isElemAbelian.moduleZMod

/-- Finite generation of `Additive ↥E.subgroup` over `ZMod p` when $G$ is finite. -/
instance instModuleFiniteAdditiveSubgroup {p : ℕ} {G : Type u} [Group G] [Finite G] {n : ℕ}
    (E : GreenLearyCategory p G n) : Module.Finite (ZMod p) (Additive ↥E.subgroup) :=
  let _ : Finite (Additive ↥E.subgroup) := inferInstanceAs (Finite ↥E.subgroup)
  Module.Finite.of_finite

/-- Image object $\mathrm{im}(\varphi) \in \mathcal{A}_p^{(n)}(G)$ of
`φ : Multiplicative V →* G`. -/
def rangeObj (p : ℕ) (n : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {G : Type u}
    [Group G] (φ : Multiplicative V →* G) : GreenLearyCategory p G n :=
  ⟨φ.range, Subgroup.isElemAbelian_range_of_module p φ⟩

@[grind =]
lemma rangeObj_subgroup (p : ℕ) (n : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {G : Type u} [Group G] (φ : Multiplicative V →* G) :
    (rangeObj p n φ).subgroup = φ.range := rfl

/-- Corestriction of `φ : Multiplicative V →* G` as a `(ZMod p)`-linear map
`V →ₗ[ZMod p] Additive ↥(rangeObj p n φ).subgroup`. -/
def rangeLinearMap (p : ℕ) (n : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V] {G : Type u}
    [Group G] (φ : Multiplicative V →* G) :
    V →ₗ[ZMod p] Additive ↥(rangeObj p n φ).subgroup :=
  (zmodLinearMapEquivMonoidHom p V ↥(rangeObj p n φ).subgroup).symm φ.rangeRestrict

@[simp, grind =]
lemma rangeLinearMap_apply (p : ℕ) (n : ℕ) {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {G : Type u} [Group G] (φ : Multiplicative V →* G) (v : V) :
    rangeLinearMap p n φ v = Additive.ofMul (φ.rangeRestrict (Multiplicative.ofAdd v)) := rfl

@[grind =]
lemma coe_toMul_rangeLinearMap_apply (p : ℕ) (n : ℕ) {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] {G : Type u} [Group G] (φ : Multiplicative V →* G) (v : V) :
    (Additive.toMul (rangeLinearMap p n φ v)).val = φ (Multiplicative.ofAdd v) := rfl

section Morphisms

variable {p : ℕ} {G : Type u} [Group G] {n : ℕ}

/-- Morphisms in $\mathcal{A}_p^{(n)}(G)$: injective group homomorphisms $\varphi : E_1 \to E_2$
whose restriction along every homomorphism $\alpha : \mathrm{Multiplicative}((\mathrm{ZMod}\,p)^n)
\to^* E_1$ is induced by ambient conjugation in $G$. -/
@[ext]
structure Hom (E₁ E₂ : GreenLearyCategory p G n) where
  /-- Underlying group homomorphism $E_1 \to E_2$. -/
  toMonoidHom : E₁.subgroup →* E₂.subgroup
  /-- Injectivity of `toMonoidHom`. -/
  injective : Function.Injective toMonoidHom
  /-- Local conjugation along every probe homomorphism from `Multiplicative (Fin n → ZMod p)`. -/
  exists_conj_of_hom :
    ∀ α : Multiplicative (Fin n → ZMod p) →* E₁.subgroup,
      ∃ g : G, ∀ u : Multiplicative (Fin n → ZMod p),
        (toMonoidHom (α u) : G) = g * (α u : G) * g⁻¹

/-- Identity morphism in `GreenLearyCategory p G n`. -/
def Hom.id (E : GreenLearyCategory p G n) : Hom E E where
  toMonoidHom := MonoidHom.id E.subgroup
  injective := Function.injective_id
  exists_conj_of_hom _ := ⟨1, fun _ ↦ by simp⟩

/-- Composition of morphisms in `GreenLearyCategory p G n`. -/
def Hom.comp {E₁ E₂ E₃ : GreenLearyCategory p G n} (f : Hom E₁ E₂) (f' : Hom E₂ E₃) :
    Hom E₁ E₃ where
  toMonoidHom := f'.toMonoidHom.comp f.toMonoidHom
  injective := f'.injective.comp f.injective
  exists_conj_of_hom α := by
    obtain ⟨g₁, hg₁⟩ := f.exists_conj_of_hom α
    obtain ⟨g₂, hg₂⟩ := f'.exists_conj_of_hom (f.toMonoidHom.comp α)
    refine ⟨g₂ * g₁, fun u ↦ ?_⟩
    have h₂ := hg₂ u
    dsimp only [MonoidHom.comp_apply] at h₂ ⊢
    rw [h₂, hg₁ u]
    group

/-- Small category structure on `GreenLearyCategory p G n`. -/
instance instCategory : SmallCategory (GreenLearyCategory p G n) where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext]
lemma hom_ext {E₁ E₂ : GreenLearyCategory p G n} {f g : E₁ ⟶ E₂}
    (h : f.toMonoidHom = g.toMonoidHom) : f = g := Hom.ext h

@[simp, grind =]
lemma id_toMonoidHom (E : GreenLearyCategory p G n) :
    (𝟙 E : E ⟶ E).toMonoidHom = MonoidHom.id E.subgroup := rfl

@[simp, grind =]
lemma comp_toMonoidHom {E₁ E₂ E₃ : GreenLearyCategory p G n} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) :
    (f ≫ g).toMonoidHom = g.toMonoidHom.comp f.toMonoidHom := rfl

/-- Subgroup-inclusion morphism $E_1 \to E_2$ in `GreenLearyCategory p G n` for $E_1 \le E_2$. -/
def ofLE {E₁ E₂ : GreenLearyCategory p G n} (h : E₁.subgroup ≤ E₂.subgroup) : E₁ ⟶ E₂ where
  toMonoidHom := Subgroup.inclusion h
  injective := Subgroup.inclusion_injective h
  exists_conj_of_hom _ := ⟨1, fun _ ↦ by simp⟩

@[simp, grind =]
lemma ofLE_toMonoidHom {E₁ E₂ : GreenLearyCategory p G n} (h : E₁.subgroup ≤ E₂.subgroup) :
    (ofLE h).toMonoidHom = Subgroup.inclusion h := rfl

/-- Ambient-conjugation morphism $E_1 \to E_2$ in `GreenLearyCategory p G n` for
$g E_1 g^{-1} \subseteq E_2$. -/
def ofConj {E₁ E₂ : GreenLearyCategory p G n} (g : G)
    (h : ∀ x ∈ E₁.subgroup, g * x * g⁻¹ ∈ E₂.subgroup) : E₁ ⟶ E₂ where
  toMonoidHom :=
    { toFun := fun x ↦ ⟨g * (x : G) * g⁻¹, h x.val x.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
  injective _ _ hxy :=
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hxy)))
  exists_conj_of_hom _ := ⟨g, fun _ ↦ rfl⟩

@[simp, grind =]
lemma coe_ofConj_apply {E₁ E₂ : GreenLearyCategory p G n} (g : G)
    (h : ∀ x ∈ E₁.subgroup, g * x * g⁻¹ ∈ E₂.subgroup) (x : E₁.subgroup) :
    ((ofConj g h).toMonoidHom x : G) = g * (x : G) * g⁻¹ := rfl

/-- Underlying `(ZMod p)`-linear map `Additive E₁.subgroup →ₗ[ZMod p] Additive E₂.subgroup` of a
Green–Leary morphism `f : E₁ ⟶ E₂`. -/
def Hom.toLinearMap {E₁ E₂ : GreenLearyCategory p G n} (f : E₁ ⟶ E₂) :
    Additive E₁.subgroup →ₗ[ZMod p] Additive E₂.subgroup :=
  f.toMonoidHom.toZModLinearMap p

lemma Hom.toLinearMap_def {E₁ E₂ : GreenLearyCategory p G n} (f : E₁ ⟶ E₂) :
    f.toLinearMap = f.toMonoidHom.toZModLinearMap p := rfl

@[simp, grind =]
lemma Hom.toLinearMap_apply {E₁ E₂ : GreenLearyCategory p G n} (f : E₁ ⟶ E₂)
    (x : Additive E₁.subgroup) :
    f.toLinearMap x = Additive.ofMul (f.toMonoidHom (Additive.toMul x)) := rfl

@[simp, grind =]
lemma id_toLinearMap (E : GreenLearyCategory p G n) :
    (𝟙 E : E ⟶ E).toLinearMap = LinearMap.id := by ext _; rfl

@[simp, grind =]
lemma comp_toLinearMap {E₁ E₂ E₃ : GreenLearyCategory p G n} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := by ext _; rfl

/-- Every Green–Leary morphism induces an injective `(ZMod p)`-linear map. -/
theorem Hom.toLinearMap_injective {E₁ E₂ : GreenLearyCategory p G n} (f : E₁ ⟶ E₂) :
    Function.Injective f.toLinearMap := fun _ _ hxy ↦
  Additive.toMul.injective (f.injective (Additive.ofMul.injective hxy))

end Morphisms

/-- Forgetful functor from `GreenLearyCategory p G n` to `FGModuleCat (ZMod p)` for a finite group
$G$ and prime $p$. -/
noncomputable def toFGModuleCat (p : ℕ) (G : Type u) [Group G] (n : ℕ) [Fact p.Prime] [Finite G] :
    GreenLearyCategory p G n ⥤ FGModuleCat.{u} (ZMod p) where
  obj E := FGModuleCat.of (ZMod p) (Additive ↥E.subgroup)
  map f := FGModuleCat.ofHom f.toLinearMap
  map_id _ := FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

lemma toFGModuleCat_obj_coe (p : ℕ) (G : Type u) [Group G] (n : ℕ) [Fact p.Prime] [Finite G]
    (E : GreenLearyCategory p G n) :
    ((toFGModuleCat p G n).obj E : Type u) = Additive ↥E.subgroup := rfl

@[simp, grind =]
lemma toFGModuleCat_map_apply (p : ℕ) (G : Type u) [Group G] (n : ℕ) [Fact p.Prime] [Finite G]
    {E₁ E₂ : GreenLearyCategory p G n} (f : E₁ ⟶ E₂) (x : (toFGModuleCat p G n).obj E₁) :
    (toFGModuleCat p G n).map f x = f.toLinearMap x := rfl

/-- The forgetful functor `GreenLearyCategory.toFGModuleCat p G n` is faithful. -/
instance instFaithfulToFGModuleCat (p : ℕ) (G : Type u) [Group G] (n : ℕ) [Fact p.Prime]
    [Finite G] : (toFGModuleCat p G n).Faithful where
  map_injective {_ _} f g hfg := by
    ext x
    have hx := ConcreteCategory.congr_hom hfg (Additive.ofMul x : (toFGModuleCat p G n).obj _)
    exact congrArg Subtype.val (Additive.ofMul.injective hx)

end GreenLearyCategory

namespace CategoryTheory

/-- Identity-on-objects faithful embedding functor
$\mathcal{A}_p(G) \hookrightarrow \mathcal{A}_p^{(n)}(G)$. -/
def quillenToGreenLeary (p : ℕ) (G : Type u) [Group G] (n : ℕ) :
    QuillenCategory p G ⥤ GreenLearyCategory p G n where
  obj E := ⟨E.subgroup, E.isElemAbelian⟩
  map f :=
    { toMonoidHom := f.toMonoidHom
      injective := f.injective
      exists_conj_of_hom := fun α ↦
        let ⟨g, hg⟩ := f.exists_conj
        ⟨g, fun u ↦ hg (α u)⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =]
lemma quillenToGreenLeary_obj_subgroup (p : ℕ) (G : Type u) [Group G] (n : ℕ)
    (E : QuillenCategory p G) :
    ((quillenToGreenLeary p G n).obj E).subgroup = E.subgroup := rfl

@[simp, grind =]
lemma quillenToGreenLeary_map_toMonoidHom (p : ℕ) (G : Type u) [Group G] (n : ℕ)
    {E₁ E₂ : QuillenCategory p G} (f : E₁ ⟶ E₂) :
    ((quillenToGreenLeary p G n).map f).toMonoidHom = f.toMonoidHom := rfl

@[simp, grind =]
lemma quillenToGreenLeary_map_toLinearMap (p : ℕ) (G : Type u) [Group G] (n : ℕ)
    {E₁ E₂ : QuillenCategory p G} (f : E₁ ⟶ E₂) :
    ((quillenToGreenLeary p G n).map f).toLinearMap = f.toLinearMap := rfl

/-- `quillenToGreenLeary p G n` is faithful. -/
instance instFaithfulQuillenToGreenLeary (p : ℕ) (G : Type u) [Group G] (n : ℕ) :
    (quillenToGreenLeary p G n).Faithful where
  map_injective h := QuillenCategory.hom_ext (congrArg GreenLearyCategory.Hom.toMonoidHom h)

/-- `quillenToGreenLeary p G n` is bijective on objects. -/
theorem bijective_quillenToGreenLeary_obj (p : ℕ) (G : Type u) [Group G] (n : ℕ) :
    Function.Bijective (quillenToGreenLeary p G n).obj :=
  ⟨fun _ _ h ↦ QuillenCategory.ext (congrArg GreenLearyCategory.subgroup h),
    fun E ↦ ⟨⟨E.subgroup, E.isElemAbelian⟩, rfl⟩⟩

/-- Composing `quillenToGreenLeary` with `GreenLearyCategory.toFGModuleCat` recovers
`QuillenCategory.toFGModuleCat`. -/
@[simp]
lemma quillenToGreenLeary_comp_toFGModuleCat (p : ℕ) (G : Type u) [Group G] (n : ℕ)
    [Fact p.Prime] [Finite G] :
    quillenToGreenLeary p G n ⋙ GreenLearyCategory.toFGModuleCat p G n =
      QuillenCategory.toFGModuleCat p G := rfl

end CategoryTheory

end GreenLearyCategorySection

/-! ### 4. Positive and Negative `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `Subgroup.IsElemAbelian`: for any prime $p$, the top
subgroup of `Multiplicative (ZMod p × ZMod p)` is nontrivial and elementary abelian. -/
theorem exists_nontrivial_isElemAbelian (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (E : Subgroup G),
      Nontrivial ↥E ∧ E.IsElemAbelian p := by
  let G := Multiplicative (ZMod p × ZMod p)
  have hnt : Nontrivial ↥(⊤ : Subgroup G) :=
    ⟨⟨⟨Multiplicative.ofAdd (0, 0), trivial⟩, ⟨Multiplicative.ofAdd (1, 0), trivial⟩,
      fun h ↦ zero_ne_one (congrArg (Prod.fst ∘ Multiplicative.toAdd ∘ Subtype.val) h)⟩⟩
  exact ⟨G, inferInstance, ⊤, hnt, Subgroup.isElemAbelian_top_multiplicative p (ZMod p × ZMod p)⟩

/-- Negative `[Nontrivial]` witness for `Subgroup.IsElemAbelian`: the top subgroup of
`Multiplicative (ZMod 4)` is commutative and nontrivial, yet not elementary abelian at $p = 2$. -/
theorem not_isElemAbelian_two_top_zmod_four :
    Nontrivial ↥(⊤ : Subgroup (Multiplicative (ZMod 4))) ∧
      ¬ (⊤ : Subgroup (Multiplicative (ZMod 4))).IsElemAbelian 2 := by
  refine ⟨⟨⟨⟨Multiplicative.ofAdd 0, trivial⟩, ⟨Multiplicative.ofAdd 1, trivial⟩,
      fun h ↦ by
        have h1 : (0 : ZMod 4) = 1 := congrArg (Multiplicative.toAdd ∘ Subtype.val) h
        exact absurd h1 (by decide)⟩⟩,
    fun h ↦ ?_⟩
  have hpow := h.2 (Multiplicative.ofAdd (1 : ZMod 4)) trivial
  have h2 : (2 : ZMod 4) = 0 := by
    have := congrArg Multiplicative.toAdd hpow
    simpa [← ofAdd_nsmul] using this
  exact absurd h2 (by decide)

/-- `[Nontrivial]` witness on `QuillenCategory p (Multiplicative (ZMod p))` for prime $p$. -/
instance instNontrivialQuillenCategoryZMod (p : ℕ) [Fact p.Prime] :
    Nontrivial (QuillenCategory p (Multiplicative (ZMod p))) := by
  refine ⟨⟨QuillenCategory.bot p (Multiplicative (ZMod p)),
    ⟨⊤, Subgroup.isElemAbelian_top_multiplicative p (ZMod p)⟩, fun h ↦ ?_⟩⟩
  have hsub : (⊥ : Subgroup (Multiplicative (ZMod p))) = ⊤ :=
    congrArg QuillenCategory.subgroup h
  have hmem : Multiplicative.ofAdd (1 : ZMod p) ∈ (⊥ : Subgroup (Multiplicative (ZMod p))) := by
    rw [hsub]; trivial
  have h0 : (1 : ZMod p) = 0 := by
    simpa using congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)
  exact one_ne_zero h0

/-- Negative morphism witness in `QuillenCategory`: there is no morphism from `⊤` to `⊥` in
`QuillenCategory 2 (Multiplicative (ZMod 2))`. -/
theorem isEmpty_quillenCategory_hom_top_bot_zmod_two :
    IsEmpty ((⟨⊤, Subgroup.isElemAbelian_top_multiplicative 2 (ZMod 2)⟩ :
      QuillenCategory 2 (Multiplicative (ZMod 2))) ⟶
      QuillenCategory.bot 2 (Multiplicative (ZMod 2))) := by
  refine ⟨fun f ↦ ?_⟩
  have : Subsingleton ↥(QuillenCategory.bot 2 (Multiplicative (ZMod 2))).subgroup :=
    inferInstanceAs (Subsingleton ↥(⊥ : Subgroup (Multiplicative (ZMod 2))))
  let a : ↥(⊤ : Subgroup (Multiplicative (ZMod 2))) := ⟨Multiplicative.ofAdd 0, trivial⟩
  let b : ↥(⊤ : Subgroup (Multiplicative (ZMod 2))) := ⟨Multiplicative.ofAdd 1, trivial⟩
  have hab : a ≠ b := fun h ↦ zero_ne_one (congrArg (Multiplicative.toAdd ∘ Subtype.val) h)
  exact hab (f.injective (Subsingleton.elim (f.toMonoidHom a) (f.toMonoidHom b)))

/-- `[Nontrivial]` witness on `GreenLearyCategory p (Multiplicative (ZMod p)) n` for prime $p$. -/
instance instNontrivialGreenLearyCategoryZMod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nontrivial (GreenLearyCategory p (Multiplicative (ZMod p)) n) := by
  obtain ⟨E₁, E₂, hne⟩ := exists_pair_ne (QuillenCategory p (Multiplicative (ZMod p)))
  exact ⟨⟨(quillenToGreenLeary p _ n).obj E₁, (quillenToGreenLeary p _ n).obj E₂,
    fun h ↦ hne ((bijective_quillenToGreenLeary_obj p _ n).1 h)⟩⟩

/-- Separation witness between `QuillenCategory` and `GreenLearyCategory`: on
`G = Multiplicative (ZMod 2 × ZMod 2)` at $n = 0$, `quillenToGreenLeary 2 G 0` is not full. -/
theorem not_full_quillenToGreenLeary_zero_zmod_two_prod :
    IsEmpty ((quillenToGreenLeary 2 (Multiplicative (ZMod 2 × ZMod 2)) 0).Full) := by
  refine ⟨fun hfull ↦ ?_⟩
  let G := Multiplicative (ZMod 2 × ZMod 2)
  let E_Q : QuillenCategory 2 G :=
    ⟨⊤, Subgroup.isElemAbelian_top_multiplicative 2 (ZMod 2 × ZMod 2)⟩
  let E_GL : GreenLearyCategory 2 G 0 := (quillenToGreenLeary 2 G 0).obj E_Q
  let swapHom : ↥E_GL.subgroup →* ↥E_GL.subgroup :=
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd x.val).swap, trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hswap_inj : Function.Injective swapHom := fun _ _ hxy ↦
    Subtype.ext (Multiplicative.toAdd.injective
      (Prod.swap_injective (congrArg (Multiplicative.toAdd ∘ Subtype.val) hxy)))
  let j_GL : E_GL ⟶ E_GL :=
    { toMonoidHom := swapHom
      injective := hswap_inj
      exists_conj_of_hom := fun α ↦ ⟨1, fun u ↦ by
        have hu : u = 1 := Subsingleton.elim u 1
        subst hu
        change (swapHom (α 1) : G) = 1 * (α 1 : G) * 1⁻¹
        rw [map_one, map_one]
        simp⟩ }
  obtain ⟨j_Q, hj_Q⟩ := hfull.map_surjective j_GL
  obtain ⟨g, hg⟩ := j_Q.exists_conj
  let x₀ : ↥E_Q.subgroup := ⟨Multiplicative.ofAdd (1, 0), trivial⟩
  have hx := hg x₀
  rw [mul_comm g x₀.val, mul_assoc, mul_inv_cancel, mul_one] at hx
  have hjx : (j_GL.toMonoidHom x₀ : G) = (j_Q.toMonoidHom x₀ : G) := by rw [← hj_Q]; rfl
  rw [hx] at hjx
  have hpair : ((0 : ZMod 2), (1 : ZMod 2)) = (1, 0) := congrArg Multiplicative.toAdd hjx
  exact zero_ne_one (congrArg Prod.fst hpair)

end Witnesses
