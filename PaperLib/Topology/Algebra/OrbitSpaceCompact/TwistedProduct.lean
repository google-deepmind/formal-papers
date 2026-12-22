module

public import Mathlib.Topology.Algebra.Group.Quotient
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.Topology.FixedPoint.EquivariantRetract.Defs

import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Twisted Products, Slice Presentations, and Equivariant Homogeneous Maps

This module (`PaperLib.Topology.Algebra.OrbitSpaceCompact.TwistedProduct`) develops the twisted
product $G \times_H A$ for a topological group $G$, a subgroup $H \le G$, and a topological
$H$-space $A$, together with Bredon's characterization of spaces equivariantly mapping into
homogeneous spaces $G/H$ and the classification of $G$-equivariant maps and homeomorphisms
between homogeneous spaces.

## Main declarations

- `PaperLib.MulAction.twistedRel`, `PaperLib.MulAction.twistedSetoid`,
  `PaperLib.MulAction.TwistedProduct`, `PaperLib.MulAction.TwistedProduct.mk`,
  `PaperLib.MulAction.TwistedProduct.isOpenQuotientMap_mk`,
  `PaperLib.MulAction.TwistedProduct.instMulAction`,
  `PaperLib.MulAction.TwistedProduct.instContinuousSMul`,
  `PaperLib.MulAction.twistedProductQuotientMap`: the twisted product equivalence relation
  $(g_1, a_1) \sim (g_2, a_2) \iff \exists h \in H,\, g_1 h = g_2 \land a_1 = h \cdot a_2$, the
  quotient space $G \times_H A$, openness of its quotient projection, its continuous left
  $G$-action, and the natural equivariant projection $G \times_H A \to G/H$.
- `PaperLib.MulAction.orbitQuotientMulAction`,
  `PaperLib.MulAction.instContinuousSMulOrbitRelQuotient`: scoped trivial continuous $G$-action on
  the orbit quotient `MulAction.orbitRel.Quotient G X` inside scope
  `PaperLib.MulAction.TwistedProduct`.
- `PaperLib.MulAction.equivMapFiberSubMulAction`,
  `PaperLib.MulAction.equivariantHomeomorphTwistedProduct`: Bredon's twisted-product presentation
  $G \times_H h^{-1}((1 : G) H) \simeq_G X$ for any continuous $G$-equivariant map $h : X \to G/H$
  onto a closed subgroup quotient of a compact group $G$ (without Hausdorff assumptions on $G$ or
  $X$).
- `PaperLib.MulAction.equivariantHomeomorphOrbitQuotientProd`: the trivial-subgroup specialization
  $X \simeq_G (X/G) \times G$ for any continuous $G$-equivariant map $h : X \to G$ over a
  topological group $G$.
- `PaperLib.EquivariantMap.exists_quotient_iff_subconjugate`,
  `PaperLib.EquivariantMap.exists_quotient_both_iff_eq_of_normal`,
  `PaperLib.EquivariantMap.exists_quotient_both_iff_isConjugate`,
  `PaperLib.EquivariantHomeomorph.exists_quotient_iff_isConjugate`: existence of $G$-equivariant
  maps $G/H \to G/K$ in terms of subconjugacy, equality of mutually subconjugate normal subgroups,
  conjugacy of mutually subconjugate finite subgroups, and classification of $G$-equivariant
  homeomorphisms $G/H \simeq_G G/K$.
- `PaperLib.EquivariantMap.nonempty_quotient_bot_top_and_not_top_bot_zmod2`,
  `PaperLib.MulAction.nonempty_equivariantHomeomorph_twistedProduct_units_int_prod_real`,
  `PaperLib.MulAction.nonempty_equivariantHomeomorph_orbitQuotientProd_units_int_prod_real`,
  `PaperLib.MulAction.nonempty_equivariantHomeomorph_twistedProduct_nontrivial_subgroup`:
  domain-authentic positive and negative witnesses.

## References

* Pavel S. Gevorgyan, *Equivariant Movability of Topological Groups*, arXiv:2308.01679 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped Pointwise

universe u v w

namespace PaperLib.MulAction

open _root_.MulAction

section TwistedProductRelation

/-- Equivalence relation on $G \times A$ defining the twisted product $G \times_H A$:
$(g_1, a_1) \sim (g_2, a_2)$ iff $\exists h \in H$ with $g_1 h = g_2$ and $a_1 = h \cdot a_2$. -/
@[expose]
def twistedRel (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A] :
    G × A → G × A → Prop :=
  fun p₁ p₂ ↦ ∃ h : H, p₁.1 * (h : G) = p₂.1 ∧ p₁.2 = h • p₂.2

/-- Explicit unfolding lemma for `PaperLib.MulAction.twistedRel`. -/
theorem twistedRel_def (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A] :
    twistedRel G H A = fun p₁ p₂ ↦ ∃ h : H, p₁.1 * (h : G) = p₂.1 ∧ p₁.2 = h • p₂.2 := by
  rfl

/-- Elementwise characterization of `PaperLib.MulAction.twistedRel`. -/
@[grind =]
theorem twistedRel_iff {G : Type v} [Group G] {H : Subgroup G} {A : Type u} [MulAction H A]
    {p₁ p₂ : G × A} :
    twistedRel G H A p₁ p₂ ↔ ∃ h : H, p₁.1 * (h : G) = p₂.1 ∧ p₁.2 = h • p₂.2 := by
  rfl

/-- Setoid on $G \times A$ induced by `PaperLib.MulAction.twistedRel`. -/
@[expose]
def twistedSetoid (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A] :
    Setoid (G × A) where
  r := twistedRel G H A
  iseqv :=
    { refl := fun p ↦ ⟨1, by simp, (one_smul H p.2).symm⟩
      symm := fun {p₁ p₂} ⟨h, hg, ha⟩ ↦ by
        refine ⟨h⁻¹, ?_, ?_⟩
        · calc
            p₂.1 * ((h⁻¹ : H) : G) = (p₁.1 * (h : G)) * (h : G)⁻¹ := by
              rw [← hg, Subgroup.coe_inv]
            _ = p₁.1 := mul_inv_cancel_right p₁.1 (h : G)
        · rw [ha, inv_smul_smul]
      trans := fun {p₁ p₂ p₃} ⟨h₁, hg₁, ha₁⟩ ⟨h₂, hg₂, ha₂⟩ ↦ by
        refine ⟨h₁ * h₂, ?_, ?_⟩
        · calc
            p₁.1 * ((h₁ * h₂ : H) : G) = (p₁.1 * (h₁ : G)) * (h₂ : G) := by
              rw [Subgroup.coe_mul, mul_assoc]
            _ = p₃.1 := by rw [hg₁, hg₂]
        · rw [ha₁, ha₂, mul_smul] }

/-- Explicit structure unfolding lemma for `PaperLib.MulAction.twistedSetoid`. -/
theorem twistedSetoid_def (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A] :
    twistedSetoid G H A =
      ⟨twistedRel G H A, (twistedSetoid G H A).iseqv⟩ := by
  rfl

/-- The twisted product $G \times_H A = (G \times A) / {\sim}$ associated to a subgroup $H \le G$
and a left $H$-space $A$. -/
@[expose]
def TwistedProduct (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A] :
    Type (max u v) :=
  Quotient (twistedSetoid G H A)

end TwistedProductRelation

namespace TwistedProduct

section QuotientStructure

/-- Quotient topology on `PaperLib.MulAction.TwistedProduct G H A` coinduced from `G × A`. -/
instance instTopologicalSpace (G : Type v) [Group G] (H : Subgroup G) (A : Type u)
    [TopologicalSpace G] [TopologicalSpace A] [MulAction H A] :
    TopologicalSpace (TwistedProduct G H A) :=
  instTopologicalSpaceQuotient

/-- Canonical projection `(g, a) ↦ [g, a]` into the twisted product `G ×_H A`. -/
@[expose]
def mk (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A]
    (g : G) (a : A) : TwistedProduct G H A :=
  Quotient.mk (twistedSetoid G H A) (g, a)

/-- Explicit unfolding lemma for `PaperLib.MulAction.TwistedProduct.mk`. -/
theorem mk_def (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A]
    (g : G) (a : A) :
    mk G H A g a = Quotient.mk (twistedSetoid G H A) (g, a) := by
  rfl

/-- Quotient induction principle for `PaperLib.MulAction.TwistedProduct`. -/
@[elab_as_elim]
theorem ind {G : Type v} [Group G] {H : Subgroup G} {A : Type u} [MulAction H A]
    {motive : TwistedProduct G H A → Prop}
    (h : ∀ (g : G) (a : A), motive (mk G H A g a)) (q : TwistedProduct G H A) :
    motive q := by
  exact Quotient.ind (fun p ↦ h p.1 p.2) q

/-- Soundness of `PaperLib.MulAction.TwistedProduct.mk` with respect to
`PaperLib.MulAction.twistedRel`. -/
theorem sound {G : Type v} [Group G] {H : Subgroup G} {A : Type u} [MulAction H A]
    {g₁ g₂ : G} {a₁ a₂ : A} (h : twistedRel G H A (g₁, a₁) (g₂, a₂)) :
    mk G H A g₁ a₁ = mk G H A g₂ a₂ := by
  exact Quotient.sound h

/-- Exactness of `PaperLib.MulAction.TwistedProduct.mk` with respect to
`PaperLib.MulAction.twistedRel`. -/
theorem exact {G : Type v} [Group G] {H : Subgroup G} {A : Type u} [MulAction H A]
    {g₁ g₂ : G} {a₁ a₂ : A} (h : mk G H A g₁ a₁ = mk G H A g₂ a₂) :
    twistedRel G H A (g₁, a₁) (g₂, a₂) := by
  exact Quotient.exact h

/-- Equality of twisted-product classes in terms of `PaperLib.MulAction.twistedRel`. -/
@[simp, grind =]
theorem mk_eq_iff {G : Type v} [Group G] {H : Subgroup G} {A : Type u} [MulAction H A]
    {g₁ g₂ : G} {a₁ a₂ : A} :
    mk G H A g₁ a₁ = mk G H A g₂ a₂ ↔ twistedRel G H A (g₁, a₁) (g₂, a₂) := by
  exact Quotient.eq (r := twistedSetoid G H A)

/-- Balancing rule `[g * h, a] = [g, h • a]` inside the twisted product `G ×_H A`. -/
theorem mk_smul_subgroup {G : Type v} [Group G] (H : Subgroup G) {A : Type u} [MulAction H A]
    (g : G) (h : H) (a : A) :
    mk G H A (g * (h : G)) a = mk G H A g (h • a) := by
  refine sound ⟨h⁻¹, ?_, ?_⟩
  · simp [mul_assoc]
  · simp

/-- Surjectivity of the twisted product quotient projection `(g, a) ↦ [g, a]`. -/
theorem mk_surjective (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A] :
    Surjective (fun p : G × A ↦ mk G H A p.1 p.2) := by
  intro q
  exact ind (fun g a ↦ ⟨(g, a), rfl⟩) q

/-- Universal lifting of a `twistedRel`-invariant function `G → A → β` to
`TwistedProduct G H A`. -/
@[expose]
def lift {G : Type v} [Group G] {H : Subgroup G} {A : Type u} [MulAction H A] {β : Type w}
    (f : G → A → β)
    (hf : ∀ ⦃g₁ g₂ : G⦄ ⦃a₁ a₂ : A⦄, twistedRel G H A (g₁, a₁) (g₂, a₂) → f g₁ a₁ = f g₂ a₂)
    (q : TwistedProduct G H A) : β :=
  Quotient.lift (fun p : G × A ↦ f p.1 p.2) (fun _ _ hrel ↦ hf hrel) q

/-- Evaluation of `PaperLib.MulAction.TwistedProduct.lift` on a class `mk G H A g a`. -/
@[simp, grind =]
theorem lift_mk {G : Type v} [Group G] {H : Subgroup G} {A : Type u} [MulAction H A] {β : Type w}
    (f : G → A → β)
    (hf : ∀ ⦃g₁ g₂ : G⦄ ⦃a₁ a₂ : A⦄, twistedRel G H A (g₁, a₁) (g₂, a₂) → f g₁ a₁ = f g₂ a₂)
    (g : G) (a : A) :
    lift f hf (mk G H A g a) = f g a := by
  rfl

/-- Continuity of the twisted product quotient projection `(g, a) ↦ [g, a]`. -/
@[continuity, fun_prop]
theorem continuous_mk (G : Type v) [Group G] (H : Subgroup G) (A : Type u)
    [TopologicalSpace G] [TopologicalSpace A] [MulAction H A] :
    Continuous (fun p : G × A ↦ mk G H A p.1 p.2) := by
  exact continuous_quot_mk

/-- The projection `G × A → TwistedProduct G H A` is a quotient map. -/
theorem isQuotientMap_mk (G : Type v) [Group G] (H : Subgroup G) (A : Type u)
    [TopologicalSpace G] [TopologicalSpace A] [MulAction H A] :
    IsQuotientMap (fun p : G × A ↦ mk G H A p.1 p.2) := by
  exact isQuotientMap_quot_mk

/-- Continuity of a lifted function out of `TwistedProduct G H A`. -/
theorem continuous_lift {G : Type v} [Group G] {H : Subgroup G} {A : Type u} {β : Type w}
    [TopologicalSpace G] [TopologicalSpace A] [TopologicalSpace β] [MulAction H A]
    {f : G → A → β}
    (hf : ∀ ⦃g₁ g₂ : G⦄ ⦃a₁ a₂ : A⦄, twistedRel G H A (g₁, a₁) (g₂, a₂) → f g₁ a₁ = f g₂ a₂)
    (hcont : Continuous (fun p : G × A ↦ f p.1 p.2)) :
    Continuous (lift f hf) := by
  exact (isQuotientMap_mk G H A).continuous_iff.mpr hcont

/-- When multiplication on `G` is continuous and `H` acts by homeomorphisms on `A`, the
projection `G × A → TwistedProduct G H A` is an open quotient map. -/
theorem isOpenQuotientMap_mk (G : Type v) [Group G] (H : Subgroup G) (A : Type u)
    [TopologicalSpace G] [TopologicalSpace A] [MulAction H A]
    [ContinuousMul G] [ContinuousConstSMul H A] :
    IsOpenQuotientMap (fun p : G × A ↦ mk G H A p.1 p.2) := by
  refine IsOpenQuotientMap.of_isOpenMap_isQuotientMap ?_ (isQuotientMap_mk G H A)
  intro U hU
  rw [← (isQuotientMap_mk G H A).isOpen_preimage]
  have hpre :
      (fun p : G × A ↦ mk G H A p.1 p.2) ⁻¹' ((fun p : G × A ↦ mk G H A p.1 p.2) '' U) =
        ⋃ h : H, (fun p : G × A ↦ (p.1 * (h : G)⁻¹, h • p.2)) ⁻¹' U := by
    ext ⟨g₂, a₂⟩
    simp only [mem_preimage, mem_image, Prod.exists, mk_eq_iff, twistedRel_iff, mem_iUnion]
    constructor
    · rintro ⟨g₁, a₁, hU₁, h, hg, ha⟩
      refine ⟨h, ?_⟩
      have hg' : g₁ = g₂ * (h : G)⁻¹ := by rw [← hg, mul_inv_cancel_right]
      rwa [← hg', ← ha]
    · rintro ⟨h, hmem⟩
      refine ⟨g₂ * (h : G)⁻¹, h • a₂, hmem, h, ?_, rfl⟩
      simp
  rw [hpre]
  refine isOpen_iUnion fun h ↦ hU.preimage ?_
  exact (continuous_fst.mul continuous_const).prodMk (continuous_snd.const_smul h)

end QuotientStructure

section LeftAction

/-- Left translation action of `G` on `TwistedProduct G H A` given by
`g₀ • [g, a] = [g₀ * g, a]`. -/
instance instMulAction (G : Type v) [Group G] (H : Subgroup G) (A : Type u) [MulAction H A] :
    MulAction G (TwistedProduct G H A) where
  smul g₀ := lift (fun g a ↦ mk G H A (g₀ * g) a) fun g₁ g₂ a₁ a₂ ⟨h, hg, ha⟩ ↦
    Quotient.sound ⟨h, by rw [mul_assoc, hg], ha⟩
  one_smul q := by
    induction q using Quotient.inductionOn with | h p =>
    rcases p with ⟨g, a⟩
    exact congrArg (fun x ↦ mk G H A x a) (one_mul g)
  mul_smul g₁ g₂ q := by
    induction q using Quotient.inductionOn with | h p =>
    rcases p with ⟨g, a⟩
    exact congrArg (fun x ↦ mk G H A x a) (mul_assoc g₁ g₂ g)

/-- Left scalar multiplication on `TwistedProduct G H A` satisfies
`g₀ • mk G H A g a = mk G H A (g₀ * g) a`. -/
@[simp, grind =]
theorem smul_mk {G : Type v} [Group G] {H : Subgroup G} {A : Type u} [MulAction H A]
    (g₀ g : G) (a : A) :
    g₀ • mk G H A g a = mk G H A (g₀ * g) a := by
  rfl

/-- Joint continuity of the left `G`-action on `TwistedProduct G H A`. -/
instance instContinuousSMul (G : Type v) [Group G] (H : Subgroup G) (A : Type u)
    [TopologicalSpace G] [TopologicalSpace A] [MulAction H A]
    [ContinuousMul G] [ContinuousConstSMul H A] :
    ContinuousSMul G (TwistedProduct G H A) where
  continuous_smul := by
    rw [← (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_mk G H A)).continuous_comp_iff]
    have hcomp :
        (fun p : G × TwistedProduct G H A ↦ p.1 • p.2) ∘
          Prod.map id (fun p : G × A ↦ mk G H A p.1 p.2) =
          (fun p : G × A ↦ mk G H A p.1 p.2) ∘
            (fun q : G × G × A ↦ (q.1 * q.2.1, q.2.2)) := by
      ext ⟨g₀, g, a⟩; simp [smul_mk]
    rw [hcomp]
    exact (continuous_mk G H A).comp
      ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))

end LeftAction

end TwistedProduct

section TwistedProductQuotientMap

private def twistedProductQuotientFun (G : Type v) [Group G] (H : Subgroup G) (A : Type u)
    [MulAction H A] : TwistedProduct G H A → G ⧸ H :=
  TwistedProduct.lift (fun g _ ↦ (g : G ⧸ H)) fun g₁ g₂ _ _ ⟨h, hg, _⟩ ↦
    QuotientGroup.eq.mpr (by
      have hmem : g₁⁻¹ * g₂ = (h : G) := by
        calc
          g₁⁻¹ * g₂ = g₁⁻¹ * (g₁ * (h : G)) := by rw [hg]
          _ = (h : G) := inv_mul_cancel_left g₁ (h : G)
      rw [hmem]
      exact h.property)

/-- Natural $G$-equivariant continuous projection `TwistedProduct G H A → G ⧸ H` sending
`[g, a] ↦ g H`. -/
def twistedProductQuotientMap (G : Type v) [Group G] (H : Subgroup G) (A : Type u)
    [TopologicalSpace G] [TopologicalSpace A] [MulAction H A] :
    EquivariantMap G (TwistedProduct G H A) (G ⧸ H) where
  toFun := twistedProductQuotientFun G H A
  continuous_toFun :=
    TwistedProduct.continuous_lift _ (QuotientGroup.continuous_mk.comp continuous_fst)
  map_smul' g₀ q := TwistedProduct.ind (fun g a ↦ by
    change twistedProductQuotientFun G H A (g₀ • TwistedProduct.mk G H A g a) =
      g₀ • twistedProductQuotientFun G H A (TwistedProduct.mk G H A g a)
    rw [TwistedProduct.smul_mk]
    change ((g₀ * g : G) : G ⧸ H) = g₀ • (g : G ⧸ H)
    rfl) q

/-- Evaluating `PaperLib.MulAction.twistedProductQuotientMap` on `TwistedProduct.mk G H A g a`
yields the coset `(g : G ⧸ H)`. -/
@[simp, grind =]
theorem twistedProductQuotientMap_mk {G : Type v} [Group G] {H : Subgroup G} {A : Type u}
    [TopologicalSpace G] [TopologicalSpace A] [MulAction H A] (g : G) (a : A) :
    twistedProductQuotientMap G H A (TwistedProduct.mk G H A g a) = (g : G ⧸ H) := by
  rfl

end TwistedProductQuotientMap

section OrbitQuotientTrivialAction

/-- Trivial left $G$-action on the orbit quotient `MulAction.orbitRel.Quotient G X`. Exposed as a
scoped instance inside scope `PaperLib.MulAction.TwistedProduct` to avoid orphan global instances
on quotients. -/
@[expose, instance_reducible]
def orbitQuotientMulAction (G X : Type*) [Group G] [MulAction G X] :
    MulAction G (orbitRel.Quotient G X) where
  smul _ q := q
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

scoped[PaperLib.MulAction.TwistedProduct]
attribute [instance] PaperLib.MulAction.orbitQuotientMulAction

section ScopedOrbitQuotient

open scoped PaperLib.MulAction.TwistedProduct

/-- Joint continuity theorem for the scoped trivial $G$-action on
`MulAction.orbitRel.Quotient G X`. -/
theorem instContinuousSMulOrbitRelQuotient (G X : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] :
    ContinuousSMul G (orbitRel.Quotient G X) :=
  ⟨continuous_snd⟩

scoped[PaperLib.MulAction.TwistedProduct]
attribute [instance] PaperLib.MulAction.instContinuousSMulOrbitRelQuotient

/-- Under `PaperLib.MulAction.orbitQuotientMulAction`, every $g \in G$ acts trivially on
`MulAction.orbitRel.Quotient G X`. -/
@[simp, grind =]
theorem orbitQuotientMulAction_smul {G X : Type*} [Group G] [MulAction G X]
    (g : G) (q : orbitRel.Quotient G X) : g • q = q := by
  rfl

end ScopedOrbitQuotient

end OrbitQuotientTrivialAction

section BredonTwistedProductTheorem

/-- The $H$-invariant fiber $h^{-1}(\{(1 : G) H\}) \subseteq X$ of a continuous $G$-equivariant
map `h : EquivariantMap G X (G ⧸ H)`, bundled as a `SubMulAction H X`. -/
@[expose]
def equivMapFiberSubMulAction {G : Type v} [Group G] {X : Type u} [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] {H : Subgroup G}
    (h : EquivariantMap G X (G ⧸ H)) : SubMulAction H X where
  carrier := {x : X | h x = ((1 : G) : G ⧸ H)}
  smul_mem' k x hx := by
    change h ((k : G) • x) = ((1 : G) : G ⧸ H)
    rw [h.map_smul, hx]
    change (((k : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    exact QuotientGroup.eq.mpr (by simp)

/-- Explicit unfolding lemma for `PaperLib.MulAction.equivMapFiberSubMulAction`. -/
theorem equivMapFiberSubMulAction_def {G : Type v} [Group G] {X : Type u} [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] {H : Subgroup G}
    (h : EquivariantMap G X (G ⧸ H)) :
    (equivMapFiberSubMulAction h : Set X) = {x : X | h x = ((1 : G) : G ⧸ H)} := by
  rfl

/-- Membership characterization for `PaperLib.MulAction.equivMapFiberSubMulAction`. -/
@[simp, grind =]
theorem mem_equivMapFiberSubMulAction_iff {G : Type v} [Group G] {X : Type u} [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] {H : Subgroup G}
    (h : EquivariantMap G X (G ⧸ H)) {x : X} :
    x ∈ equivMapFiberSubMulAction h ↔ h x = ((1 : G) : G ⧸ H) := by
  rfl

/-- When $H \le G$ is closed and multiplication on $G$ is continuous, the fiber
`PaperLib.MulAction.equivMapFiberSubMulAction h` is closed in $X$. -/
theorem isClosed_equivMapFiberSubMulAction {G : Type v} [Group G] {X : Type u}
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousMul G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (h : EquivariantMap G X (G ⧸ H)) :
    IsClosed (equivMapFiberSubMulAction h : Set X) := by
  have : T1Space (G ⧸ H) := QuotientGroup.t1Space_iff.mpr hH
  exact (isClosed_singleton (x := ((1 : G) : G ⧸ H))).preimage h.continuous

private theorem twistedFiberToAmbient_respects {G : Type v} [Group G] {X : Type u}
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] {H : Subgroup G}
    (h : EquivariantMap G X (G ⧸ H)) ⦃g₁ g₂ : G⦄ ⦃a₁ a₂ : equivMapFiberSubMulAction h⦄
    (hrel : twistedRel G H (equivMapFiberSubMulAction h) (g₁, a₁) (g₂, a₂)) :
    g₁ • a₁.val = g₂ • a₂.val := by
  rcases hrel with ⟨k, hg, ha⟩
  have ha' : a₁.val = (k : G) • a₂.val := congrArg Subtype.val ha
  rw [ha', smul_smul, hg]

private def twistedFiberToAmbient {G : Type v} [Group G] {X : Type u} [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] {H : Subgroup G} (h : EquivariantMap G X (G ⧸ H))
    (q : TwistedProduct G H (equivMapFiberSubMulAction h)) : X :=
  TwistedProduct.lift (fun g (a : equivMapFiberSubMulAction h) ↦ g • a.val)
    (twistedFiberToAmbient_respects h) q

private theorem continuous_twistedFiberToAmbient {G : Type v} [Group G] {X : Type u}
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {H : Subgroup G} (h : EquivariantMap G X (G ⧸ H)) :
    Continuous (twistedFiberToAmbient h) :=
  TwistedProduct.continuous_lift (twistedFiberToAmbient_respects h)
    (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))

private theorem bijective_twistedFiberToAmbient {G : Type v} [Group G] {X : Type u}
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] {H : Subgroup G}
    (h : EquivariantMap G X (G ⧸ H)) :
    Bijective (twistedFiberToAmbient h) := by
  constructor
  · intro q₁ q₂ hq
    induction q₁ using TwistedProduct.ind with | h g₁ a₁ =>
    induction q₂ using TwistedProduct.ind with | h g₂ a₂ =>
    change g₁ • a₁.val = g₂ • a₂.val at hq
    have hcoset : (g₁ : G ⧸ H) = (g₂ : G ⧸ H) := by
      have h1 : h (g₁ • a₁.val) = (g₁ : G ⧸ H) := by
        rw [h.map_smul, (mem_equivMapFiberSubMulAction_iff h).mp a₁.property]
        change ((g₁ * 1 : G) : G ⧸ H) = (g₁ : G ⧸ H)
        rw [mul_one]
      have h2 : h (g₂ • a₂.val) = (g₂ : G ⧸ H) := by
        rw [h.map_smul, (mem_equivMapFiberSubMulAction_iff h).mp a₂.property]
        change ((g₂ * 1 : G) : G ⧸ H) = (g₂ : G ⧸ H)
        rw [mul_one]
      rw [← h1, ← h2, hq]
    have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.eq.mp hcoset
    refine TwistedProduct.sound ⟨⟨g₁⁻¹ * g₂, hmem⟩, ?_, ?_⟩
    · exact mul_inv_cancel_left g₁ g₂
    · ext
      change a₁.val = (g₁⁻¹ * g₂) • a₂.val
      rw [mul_smul, ← hq, inv_smul_smul]
  · intro x
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (h x)
    have ha : g⁻¹ • x ∈ equivMapFiberSubMulAction h := by
      rw [mem_equivMapFiberSubMulAction_iff, h.map_smul, ← hg]
      change ((g⁻¹ * g : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [inv_mul_cancel]
    refine ⟨TwistedProduct.mk G H (equivMapFiberSubMulAction h) g ⟨g⁻¹ • x, ha⟩, ?_⟩
    change g • (g⁻¹ • x) = x
    simp

private theorem isClosedMap_twistedFiberToAmbient {G : Type v} [Group G] {X : Type u}
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {H : Subgroup G} (hH : IsClosed (H : Set G))
    (h : EquivariantMap G X (G ⧸ H)) :
    IsClosedMap (twistedFiberToAmbient h) := by
  intro F hF
  let A := equivMapFiberSubMulAction h
  let U : Set (G × A) := (fun p : G × A ↦ TwistedProduct.mk G H A p.1 p.2) ⁻¹' F
  have hU : IsClosed U := hF.preimage (TwistedProduct.continuous_mk G H A)
  have hA : IsClosed (A : Set X) := isClosed_equivMapFiberSubMulAction hH h
  have hEmb : IsClosedEmbedding (Prod.map (id : G → G) (Subtype.val : A → X)) :=
    (IsClosedEmbedding.id (X := G)).prodMap hA.isClosedEmbedding_subtypeVal
  let C : Set (G × X) := Prod.map (id : G → G) (Subtype.val : A → X) '' U
  have hC : IsClosed C := hEmb.isClosedMap U hU
  let φ : G × X → G × X := fun gx ↦ (gx.1, gx.1⁻¹ • gx.2)
  have hφ : Continuous φ :=
    continuous_fst.prodMk ((continuous_inv.comp continuous_fst).smul continuous_snd)
  have himg : twistedFiberToAmbient h '' F = Prod.snd '' (φ ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨q, hqF, rfl⟩
      induction q using TwistedProduct.ind with | h g a =>
      refine ⟨(g, twistedFiberToAmbient h (TwistedProduct.mk G H A g a)), ?_, rfl⟩
      change (g, g⁻¹ • (g • a.val)) ∈ C
      rw [inv_smul_smul]
      exact ⟨(g, a), hqF, rfl⟩
    · rintro ⟨⟨g, y⟩, hyC, rfl⟩
      rcases hyC with ⟨⟨g', a⟩, haU, hpair⟩
      simp only [Prod.map_apply, id_eq, φ, Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, haeq⟩
      refine ⟨TwistedProduct.mk G H A g' a, haU, ?_⟩
      change g' • a.val = y
      rw [haeq, smul_inv_smul]
  rw [himg]
  exact isClosedMap_snd_of_compactSpace _ (hC.preimage hφ)

/-- **Bredon's twisted-product theorem**: If a compact topological group $G$ acts continuously
on a space $X$, $H \le G$ is a closed subgroup, and $h : X \to G/H$ is a continuous $G$-equivariant
map, then $X$ is $G$-equivariantly homeomorphic to the twisted product
$G \times_H h^{-1}((1 : G) H)$, without requiring Hausdorffness on $G$ or $X$. -/
noncomputable def equivariantHomeomorphTwistedProduct
    {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {H : Subgroup G} (hH : IsClosed (H : Set G))
    (h : EquivariantMap G X (G ⧸ H)) :
    EquivariantHomeomorph G (TwistedProduct G H (equivMapFiberSubMulAction h)) X :=
  let e : TwistedProduct G H (equivMapFiberSubMulAction h) ≃ X :=
    Equiv.ofBijective (twistedFiberToAmbient h) (bijective_twistedFiberToAmbient h)
  { toHomeomorph :=
      { toEquiv := e
        continuous_toFun := continuous_twistedFiberToAmbient h
        continuous_invFun := continuous_iff_isClosed.mpr fun F hF ↦ by
          change IsClosed (e.symm ⁻¹' F)
          have heq : e.symm ⁻¹' F = e '' F := by
            ext x
            constructor
            · intro hx
              exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
            · rintro ⟨y, hy, rfl⟩
              simpa using hy
          rw [heq]
          exact isClosedMap_twistedFiberToAmbient hH h F hF }
    map_smul' := fun g₀ q ↦ TwistedProduct.ind (fun g a ↦ by
      change twistedFiberToAmbient h (g₀ • TwistedProduct.mk G H _ g a) =
        g₀ • twistedFiberToAmbient h (TwistedProduct.mk G H _ g a)
      rw [TwistedProduct.smul_mk]
      change (g₀ * g) • a.val = g₀ • (g • a.val)
      exact mul_smul g₀ g a.val) q }

/-- Evaluating `PaperLib.MulAction.equivariantHomeomorphTwistedProduct` on `[g, a]` returns
`g • a.1`. -/
@[simp, grind =]
theorem equivariantHomeomorphTwistedProduct_apply_mk
    {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {H : Subgroup G} (hH : IsClosed (H : Set G))
    (h : EquivariantMap G X (G ⧸ H))
    (g : G) (a : equivMapFiberSubMulAction h) :
    equivariantHomeomorphTwistedProduct hH h
        (TwistedProduct.mk G H (equivMapFiberSubMulAction h) g a) =
      g • a.val := by
  rfl

end BredonTwistedProductTheorem

section OrbitQuotientProd

open scoped PaperLib.MulAction.TwistedProduct

/-- Trivial-subgroup specialization: for any topological group $G$ acting continuously on $X$, a
continuous $G$-equivariant map $h : X \to G$ induces a $G$-equivariant homeomorphism
$X \simeq_G (X/G) \times G$, without compactness or separation hypotheses. -/
noncomputable def equivariantHomeomorphOrbitQuotientProd
    {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (h : EquivariantMap G X G) :
    EquivariantHomeomorph G X (orbitRel.Quotient G X × G) :=
  let sec : orbitRel.Quotient G X → X :=
    Quotient.lift (fun x : X ↦ (h x)⁻¹ • x) fun x₁ x₂ hrel ↦ by
      obtain ⟨c, rfl⟩ := hrel
      have hhc : h (c • x₂) = c * h x₂ := h.map_smul c x₂
      rw [hhc, mul_inv_rev, mul_smul, inv_smul_smul]
  have hsec_cont : Continuous sec :=
    isOpenQuotientMap_quotientMk.isQuotientMap.continuous_iff.mpr
      ((continuous_inv.comp h.continuous).smul continuous_id)
  { toFun := fun x ↦ (Quotient.mk (orbitRel G X) x, h x)
    invFun := fun p ↦ p.2 • sec p.1
    left_inv := fun x ↦ by
      change h x • ((h x)⁻¹ • x) = x
      exact smul_inv_smul (h x) x
    right_inv := fun ⟨q, g⟩ ↦ by
      induction q using Quotient.inductionOn with | h x =>
      change (Quotient.mk (orbitRel G X) (g • sec (Quotient.mk (orbitRel G X) x)),
        h (g • sec (Quotient.mk (orbitRel G X) x))) = (Quotient.mk (orbitRel G X) x, g)
      have hx : sec (Quotient.mk (orbitRel G X) x) = (h x)⁻¹ • x := rfl
      rw [hx]
      ext1
      · exact Quotient.sound ⟨g * (h x)⁻¹, mul_smul g (h x)⁻¹ x⟩
      · rw [h.map_smul, h.map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel, mul_one]
    continuous_toFun := continuous_quotient_mk'.prodMk h.continuous
    continuous_invFun := continuous_snd.smul (hsec_cont.comp continuous_fst)
    map_smul' := fun g x ↦ by
      change (Quotient.mk (orbitRel G X) (g • x), h (g • x)) =
        (g • Quotient.mk (orbitRel G X) x, g • h x)
      rw [orbitQuotientMulAction_smul, h.map_smul]
      exact Prod.ext (Quotient.sound ⟨g, rfl⟩) rfl }

/-- Applying `PaperLib.MulAction.equivariantHomeomorphOrbitQuotientProd` sends `x` to
`([x], h x)`. -/
@[simp, grind =]
theorem equivariantHomeomorphOrbitQuotientProd_apply
    {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (h : EquivariantMap G X G) (x : X) :
    equivariantHomeomorphOrbitQuotientProd h x = (Quotient.mk (orbitRel G X) x, h x) := by
  rfl

/-- Applying the inverse of `PaperLib.MulAction.equivariantHomeomorphOrbitQuotientProd` to
`([x], g)` recovers `g • ((h x)⁻¹ • x)`. -/
@[simp, grind =]
theorem equivariantHomeomorphOrbitQuotientProd_symm_apply
    {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (h : EquivariantMap G X G) (x : X) (g : G) :
    (equivariantHomeomorphOrbitQuotientProd h).symm (Quotient.mk (orbitRel G X) x, g) =
      g • ((h x)⁻¹ • x) := by
  rfl

end OrbitQuotientProd

end PaperLib.MulAction

namespace PaperLib.EquivariantMap

section HomogeneousMaps

/-- **Bredon's homogeneous-space map criterion**: A continuous $G$-equivariant map $G/H \to G/K$
exists if and only if $H$ is subconjugate to $K$ in $G$. -/
theorem exists_quotient_iff_subconjugate
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H K : Subgroup G) :
    Nonempty (EquivariantMap G (G ⧸ H) (G ⧸ K)) ↔ Subgroup.IsSubconjugate H K := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (f ((1 : G) : G ⧸ H))
    refine ⟨g₀⁻¹, fun x hx ↦ ?_⟩
    rcases (Subgroup.mem_pointwise_smul_iff_inv_smul_mem).mp hx with hx'
    have hh : (MulAut.conj g₀⁻¹)⁻¹ • x ∈ H := hx'
    set h : G := (MulAut.conj g₀⁻¹)⁻¹ • x
    have hx_eq : x = g₀⁻¹ * h * g₀ := by
      simp [h, MulAut.conj_apply, mul_assoc]
    have hfix : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      change ((h * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      exact QuotientGroup.eq.mpr (by simpa using hh)
    have hcos : ((g₀ : G) : G ⧸ K) = ((h * g₀ : G) : G ⧸ K) := by
      calc
        ((g₀ : G) : G ⧸ K) = f ((1 : G) : G ⧸ H) := hg₀
        _ = f (h • ((1 : G) : G ⧸ H)) := by rw [hfix]
        _ = h • f ((1 : G) : G ⧸ H) := f.map_smul h _
        _ = h • ((g₀ : G) : G ⧸ K) := by rw [hg₀]
        _ = ((h * g₀ : G) : G ⧸ K) := rfl
    have hmem : g₀⁻¹ * (h * g₀) ∈ K := QuotientGroup.eq.mp hcos
    rwa [hx_eq, mul_assoc]
  · rintro ⟨g, hg⟩
    refine ⟨{
      toFun := Quotient.lift (fun x : G ↦ ((x * g⁻¹ : G) : G ⧸ K)) fun a b hab ↦
        QuotientGroup.eq.mpr (by
          have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
          have hconj : (a * g⁻¹)⁻¹ * (b * g⁻¹) = MulAut.conj g (a⁻¹ * b) := by
            simp [MulAut.conj_apply, mul_assoc]
          rw [hconj]
          exact hg ⟨a⁻¹ * b, hab', rfl⟩)
      continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp (continuous_mul_const g⁻¹))
      map_smul' := fun c q ↦ QuotientGroup.induction_on q fun x ↦ by
        change (((c * x) * g⁻¹ : G) : G ⧸ K) = c • ((x * g⁻¹ : G) : G ⧸ K)
        rw [mul_assoc]
        rfl }⟩

/-- For normal subgroups $H, K \trianglelefteq G$, $G$-equivariant maps exist in both directions
$G/H \to G/K$ and $G/K \to G/H$ if and only if $H = K$. -/
theorem exists_quotient_both_iff_eq_of_normal
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H K : Subgroup G) [H.Normal] [K.Normal] :
    (Nonempty (EquivariantMap G (G ⧸ H) (G ⧸ K)) ∧
      Nonempty (EquivariantMap G (G ⧸ K) (G ⧸ H))) ↔ H = K := by
  rw [exists_quotient_iff_subconjugate H K, exists_quotient_iff_subconjugate K H]
  constructor
  · rintro ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    have hHK : H ≤ K := by
      have hconj : MulAut.conj g₁ • H = H := by
        ext x
        simp
      rwa [hconj] at hg₁
    have hKH : K ≤ H := by
      have hconj : MulAut.conj g₂ • K = K := by
        ext x
        simp
      rwa [hconj] at hg₂
    exact le_antisymm hHK hKH
  · rintro rfl
    exact ⟨Subgroup.isSubconjugate_refl H, Subgroup.isSubconjugate_refl H⟩

/-- When $H \le G$ is finite, $G$-equivariant maps exist in both directions $G/H \to G/K$ and
$G/K \to G/H$ if and only if $H$ and $K$ are conjugate in $G$. -/
theorem exists_quotient_both_iff_isConjugate
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H K : Subgroup G) [Finite H] :
    (Nonempty (EquivariantMap G (G ⧸ H) (G ⧸ K)) ∧
      Nonempty (EquivariantMap G (G ⧸ K) (G ⧸ H))) ↔ Subgroup.IsConjugate H K := by
  rw [exists_quotient_iff_subconjugate H K, exists_quotient_iff_subconjugate K H]
  constructor
  · rintro ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    let K₁ : Subgroup G := MulAut.conj g₁ • H
    let K₂ : Subgroup G := MulAut.conj g₂ • K
    have hc₁ : Nat.card H = Nat.card K₁ := Subgroup.IsConjugate.card_eq ⟨g₁, rfl⟩
    have hc₂ : Nat.card K = Nat.card K₂ := Subgroup.IsConjugate.card_eq ⟨g₂, rfl⟩
    have hfinK₂ : Finite K₂ := Set.Finite.to_subtype (Set.Finite.subset (Set.toFinite H) hg₂)
    have hfinK : Finite K :=
      Finite.of_equiv K₂ (Subgroup.equivSMul (MulAut.conj g₂) K).symm.toEquiv
    have hle : Nat.card K ≤ Nat.card K₁ := by
      rw [hc₂, ← hc₁]
      exact Subgroup.card_le_of_le hg₂
    exact ⟨g₁, Subgroup.eq_of_le_of_card_ge hg₁ hle⟩
  · intro hconj
    exact ⟨hconj.isSubconjugate, (Subgroup.isConjugate_symm hconj).isSubconjugate⟩

end HomogeneousMaps

section Witnesses

/-- Positive and negative homogeneous-map witness on `Multiplicative (ZMod 2)`: there exists a
continuous equivariant map `(G ⧸ ⊥) → (G ⧸ ⊤)`, whereas no continuous equivariant map exists from
`(G ⧸ ⊤)` to `(G ⧸ ⊥)`. -/
theorem nonempty_quotient_bot_top_and_not_top_bot_zmod2 :
    Nonempty (EquivariantMap (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))
        (Multiplicative (ZMod 2) ⧸ (⊤ : Subgroup (Multiplicative (ZMod 2))))) ∧
      ¬ Nonempty (EquivariantMap (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2) ⧸ (⊤ : Subgroup (Multiplicative (ZMod 2))))
        (Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))) := by
  rw [exists_quotient_iff_subconjugate, exists_quotient_iff_subconjugate]
  refine ⟨⟨1, by simp⟩, ?_⟩
  rintro ⟨g, hg⟩
  have htop : MulAut.conj g • (⊤ : Subgroup (Multiplicative (ZMod 2))) = ⊤ := by
    ext x
    simp
  rw [htop] at hg
  have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
    hg trivial
  rw [Subgroup.mem_bot] at hmem
  exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

end Witnesses

end PaperLib.EquivariantMap

namespace PaperLib.EquivariantHomeomorph

/-- For arbitrary subgroups $H, K \le G$ of a topological group $G$, a $G$-equivariant
homeomorphism $G/H \simeq_G G/K$ exists if and only if $H$ and $K$ are conjugate in $G$. -/
theorem exists_quotient_iff_isConjugate
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H K : Subgroup G) :
    Nonempty (EquivariantHomeomorph G (G ⧸ H) (G ⧸ K)) ↔ Subgroup.IsConjugate H K := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e ((1 : G) : G ⧸ H))
    refine ⟨g⁻¹, ?_⟩
    have hstab : MulAction.stabilizer G (e ((1 : G) : G ⧸ H)) =
        MulAction.stabilizer G ((1 : G) : G ⧸ H) := by
      ext x
      simp only [MulAction.mem_stabilizer_iff]
      rw [← e.map_smul, (EquivLike.apply_eq_iff_eq e)]
    rw [← hg, MulAction.stabilizer_quotient_mk, MulAction.stabilizer_quotient] at hstab
    calc
      MulAut.conj g⁻¹ • H = MulAut.conj g⁻¹ • (MulAut.conj g • K) := by rw [hstab]
      _ = K := by simp [← mul_smul]
  · rintro ⟨g, hg⟩
    have hsub1 : MulAut.conj g • H ≤ K := hg.le
    have hsub2 : MulAut.conj g⁻¹ • K ≤ H := by
      rw [← hg, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    refine ⟨{
      toFun := Quotient.lift (fun x : G ↦ ((x * g⁻¹ : G) : G ⧸ K)) fun a b hab ↦
        QuotientGroup.eq.mpr (by
          have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
          have hconj : (a * g⁻¹)⁻¹ * (b * g⁻¹) = MulAut.conj g (a⁻¹ * b) := by
            simp [mul_assoc]
          rw [hconj]
          exact hsub1 ⟨a⁻¹ * b, hab', rfl⟩)
      invFun := Quotient.lift (fun y : G ↦ ((y * g : G) : G ⧸ H)) fun a b hab ↦
        QuotientGroup.eq.mpr (by
          have hab' : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
          have hconj : (a * g)⁻¹ * (b * g) = MulAut.conj g⁻¹ (a⁻¹ * b) := by
            simp [mul_assoc]
          rw [hconj]
          exact hsub2 ⟨a⁻¹ * b, hab', rfl⟩)
      left_inv := fun q ↦ QuotientGroup.induction_on q fun x ↦ by simp
      right_inv := fun q ↦ QuotientGroup.induction_on q fun y ↦ by simp
      continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp (continuous_mul_const g⁻¹))
      continuous_invFun := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp (continuous_mul_const g))
      map_smul' := fun c q ↦ QuotientGroup.induction_on q fun x ↦ by
        change (((c * x) * g⁻¹ : G) : G ⧸ K) = c • ((x * g⁻¹ : G) : G ⧸ K)
        rw [mul_assoc]
        rfl }⟩

end PaperLib.EquivariantHomeomorph

namespace PaperLib.MulAction

open _root_.MulAction

section TwistedProductWitnesses

open scoped PaperLib.MulAction.TwistedProduct

/-- Positive realization of `PaperLib.MulAction.equivariantHomeomorphTwistedProduct`: for the sign
action of `ℤˣ` on `ℤˣ × ℝ` and the equivariant projection `ℤˣ × ℝ → ℤˣ ⧸ ⊥`, the twisted product
`TwistedProduct ℤˣ ⊥ (equivMapFiberSubMulAction h)` is equivariantly homeomorphic to `ℤˣ × ℝ`. -/
theorem nonempty_equivariantHomeomorph_twistedProduct_units_int_prod_real :
    let h : EquivariantMap ℤˣ (ℤˣ × ℝ) (ℤˣ ⧸ (⊥ : Subgroup ℤˣ)) :=
      { toFun := fun p ↦ (p.1 : ℤˣ ⧸ (⊥ : Subgroup ℤˣ))
        continuous_toFun := QuotientGroup.continuous_mk.comp continuous_fst
        map_smul' := fun _ _ ↦ rfl }
    Nonempty (EquivariantHomeomorph ℤˣ
      (TwistedProduct ℤˣ (⊥ : Subgroup ℤˣ) (equivMapFiberSubMulAction h)) (ℤˣ × ℝ)) := by
  intro h
  have : ContinuousSMul ℤˣ ℤˣ := ⟨continuous_of_discreteTopology⟩
  exact ⟨equivariantHomeomorphTwistedProduct (isClosed_discrete _) h⟩

/-- Positive realization of `PaperLib.MulAction.equivariantHomeomorphOrbitQuotientProd`: for the
sign action of `ℤˣ` on `ℤˣ × ℝ`, projecting to the first factor induces a `ℤˣ`-equivariant
homeomorphism `ℤˣ × ℝ ≃ₜ_ℤˣ orbitRel.Quotient ℤˣ (ℤˣ × ℝ) × ℤˣ`. -/
theorem nonempty_equivariantHomeomorph_orbitQuotientProd_units_int_prod_real :
    Nonempty (EquivariantHomeomorph ℤˣ (ℤˣ × ℝ)
      (orbitRel.Quotient ℤˣ (ℤˣ × ℝ) × ℤˣ)) := by
  let h : EquivariantMap ℤˣ (ℤˣ × ℝ) ℤˣ :=
    { toFun := Prod.fst
      continuous_toFun := continuous_fst
      map_smul' := fun _ _ ↦ rfl }
  have : ContinuousSMul ℤˣ ℤˣ := ⟨continuous_of_discreteTopology⟩
  exact ⟨equivariantHomeomorphOrbitQuotientProd h⟩

/-- Positive realization of `PaperLib.MulAction.equivariantHomeomorphTwistedProduct` for a
nontrivial proper closed subgroup `H = ⊥ × ⊤` inside `G = ℤˣ × Multiplicative (ZMod 2)`: both
`H ≠ ⊥` and `H ≠ ⊤` hold, and `TwistedProduct G H (equivMapFiberSubMulAction h) ≃ₜ_G G`. -/
theorem nonempty_equivariantHomeomorph_twistedProduct_nontrivial_subgroup :
    let G := ℤˣ × Multiplicative (ZMod 2)
    let H : Subgroup G := Subgroup.prod ⊥ ⊤
    let h : EquivariantMap G G (G ⧸ H) :=
      { toFun := fun g ↦ (g : G ⧸ H)
        continuous_toFun := QuotientGroup.continuous_mk
        map_smul' := fun _ _ ↦ rfl }
    H ≠ ⊥ ∧ H ≠ ⊤ ∧ Nonempty (EquivariantHomeomorph G
      (TwistedProduct G H (equivMapFiberSubMulAction h)) G) := by
  intro G H h
  refine ⟨?_, ?_, ⟨equivariantHomeomorphTwistedProduct (isClosed_discrete _) h⟩⟩
  · intro hbot
    have hmem : ((1 : ℤˣ), Multiplicative.ofAdd (1 : ZMod 2)) ∈ H := ⟨rfl, trivial⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Prod.snd hmem
    exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
  · intro htop
    have hmem : ((-1 : ℤˣ), (1 : Multiplicative (ZMod 2))) ∈ H := htop ▸ trivial
    have h1 : (-1 : ℤˣ) = 1 := hmem.1
    exact absurd h1 (by decide)

end TwistedProductWitnesses

end PaperLib.MulAction
