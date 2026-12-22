module

public import PaperLib.GroupTheory.Formation.Basic
public import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable

import PaperLib.GroupTheory.Finite.Carter
import PaperLib.GroupTheory.Finite.PiNilpotent
import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Saturated Formations, Huppert's Frattini Theorem, and Prime-Order Normal Extensions

This module develops the formation of supersolvable groups (`Group.supersolvableClass`,
`Group.supersolvableFormation`), saturated and finite formations (`Group.IsSaturated`,
`Group.IsSaturatedFormation`, `Group.IsFiniteFormation`, `Group.IsFiniteSaturatedFormation`,
`Group.SaturatedFormation`), Frattini-quotient lifting (`Group.IsSaturated.of_le_frattini`),
solvable saturation (`Group.isSaturated_solvableClass`, `Group.solvableSaturatedFormation`),
**Huppert's Frattini theorem** (1954) that a finite group $G$ is supersolvable whenever
$G / \Phi(G)$ is supersolvable (`Group.isSupersolvable_of_isSupersolvable_quotient_frattini`,
`Group.isSaturated_supersolvableClass`, `Group.supersolvableSaturatedFormation`), the prime-order
normal subgroup extension theorem
(`Group.IsFiniteSaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le`), and
`[Nontrivial]` witnesses on `QuaternionGroup 2`, `Equiv.Perm (Fin 3)`, and
`alternatingGroup (Fin 4)`.

## Main declarations

- `Group.supersolvableClass`, `Group.isFormation_supersolvableClass`,
  `Group.supersolvableFormation`, `Group.supersolvableClass_le_solvableClass`,
  `Group.supersolvableFormation_le_solvableFormation`.
- `Group.IsSaturated`, `Group.IsSaturated.of_le_frattini`, `Group.IsSaturatedFormation`,
  `Group.IsFiniteFormation`, `Group.isFiniteFormation_of_isFormation`,
  `Group.IsFiniteSaturatedFormation`, `Group.IsFiniteSaturatedFormation.of_le_frattini`,
  `Group.SaturatedFormation`, `Group.SaturatedFormation.toFiniteSaturatedFormation`.
- `Group.isSolvable_of_isSolvable_quotient_frattini`, `Group.isSaturated_solvableClass`,
  `Group.solvableSaturatedFormation`, `Group.isSupersolvable_of_isSupersolvable_quotient_frattini`,
  `Group.isSupersolvable_quotient_frattini_iff`, `Group.isSaturated_supersolvableClass`,
  `Group.supersolvableSaturatedFormation`,
  `Group.supersolvableSaturatedFormation_le_solvableSaturatedFormation`.
- `Group.IsFiniteSaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le`,
  `Group.IsSaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le`,
  `Group.SaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le`,
  `Group.witness_supersolvableSaturatedFormation_quaternionGroup_two`,
  `Group.witness_supersolvableSaturatedFormation_perm_fin_three`,
  `Group.witness_solvable_not_supersolvable_alternatingGroup_fin_four`.

## References

* Zhenya Liu, Wenbin Guo, *The permutability of $\sigma_i$-sylowizers of some
  $\sigma_i$-subgroups in finite groups*, arXiv:2301.02337 (2023) (source licensed under CC BY
  4.0).
-/

public section

open PaperLib
open scoped IsMulCommutative Pointwise commutatorElement

universe u

namespace Group

/-! ### 1. The supersolvable group class and formation -/

section SupersolvableFormation

/-- The group class $\mathfrak{U}$ of all supersolvable groups (`Group.IsSupersolvable`). -/
def supersolvableClass : GroupClass.{u} := fun G _ ↦ Group.IsSupersolvable G

theorem supersolvableClass_def :
    supersolvableClass.{u} = fun (G : Type u) [Group G] ↦ Group.IsSupersolvable G := by rfl

@[simp, grind =] theorem supersolvableClass_apply (G : Type u) [Group G] :
    supersolvableClass G ↔ Group.IsSupersolvable G := Iff.rfl

/-- The class $\mathfrak{U}$ of supersolvable groups is isomorphism-closed. -/
theorem isGroupClass_supersolvableClass : IsGroupClass supersolvableClass.{u} :=
  isGroupClass_iff.mpr
    ⟨fun G _ _ ↦ (supersolvableClass_apply G).mpr Group.instIsSupersolvableOfSubsingleton,
      fun e hG ↦ (supersolvableClass_apply _).mpr
        (e.isSupersolvable_iff.mp ((supersolvableClass_apply _).mp hG))⟩

/-- The class $\mathfrak{U}$ of supersolvable groups is subgroup-closed. -/
theorem isSubgroupClosed_supersolvableClass : IsSubgroupClosed supersolvableClass.{u} :=
  isSubgroupClosed_iff.mpr fun G _ H hG ↦ by
    have : Group.IsSupersolvable G := (supersolvableClass_apply G).mp hG
    exact (supersolvableClass_apply H).mpr (Group.IsSupersolvable.subgroup H)

/-- The class $\mathfrak{U}$ of supersolvable groups is quotient-closed. -/
theorem isQuotientClosed_supersolvableClass : IsQuotientClosed supersolvableClass.{u} :=
  isQuotientClosed_iff.mpr fun G _ N _ hG ↦ by
    have : Group.IsSupersolvable G := (supersolvableClass_apply G).mp hG
    exact (supersolvableClass_apply (G ⧸ N)).mpr (Group.instIsSupersolvableQuotient N)

/-- The class $\mathfrak{U}$ of supersolvable groups is subdirect-product-closed ($R_0$-closed). -/
theorem isSubdirectClosed_supersolvableClass : IsSubdirectClosed supersolvableClass.{u} :=
  isSubdirectClosed_iff.mpr fun G _ N₁ N₂ _ _ h₁ h₂ ↦ by
    have : Group.IsSupersolvable (G ⧸ N₁) := (supersolvableClass_apply _).mp h₁
    have : Group.IsSupersolvable (G ⧸ N₂) := (supersolvableClass_apply _).mp h₂
    have : Group.IsSupersolvable ((G ⧸ N₁) × (G ⧸ N₂)) := Group.instIsSupersolvableProd
    let δ : G →* (G ⧸ N₁) × (G ⧸ N₂) :=
      MonoidHom.prod (QuotientGroup.mk' N₁) (QuotientGroup.mk' N₂)
    have hker : δ.ker = N₁ ⊓ N₂ := by
      rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    have : Group.IsSupersolvable δ.range := Group.IsSupersolvable.subgroup δ.range
    let e : G ⧸ (N₁ ⊓ N₂ : Subgroup G) ≃* δ.range :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange δ)
    exact (supersolvableClass_apply _).mpr (e.symm.isSupersolvable_iff.mp inferInstance)

/-- The class $\mathfrak{U}$ of supersolvable groups is a formation. -/
theorem isFormation_supersolvableClass : IsFormation supersolvableClass.{u} :=
  isFormation_iff.mpr ⟨isGroupClass_supersolvableClass, isQuotientClosed_supersolvableClass,
    isSubdirectClosed_supersolvableClass⟩

/-- The bundled formation $\mathfrak{U}$ of all supersolvable groups in universe `u`. -/
@[expose] def supersolvableFormation : Formation.{u} :=
  ⟨supersolvableClass, isFormation_supersolvableClass⟩

@[simp] theorem coe_supersolvableFormation :
    (supersolvableFormation.{u} : GroupClass.{u}) = supersolvableClass.{u} := rfl

/-- Every supersolvable group is solvable ($\mathfrak{U} \subseteq \mathfrak{S}$). -/
theorem supersolvableClass_le_solvableClass : supersolvableClass.{u} ≤ solvableClass.{u} :=
  fun G _ hG ↦ by
    have : Group.IsSupersolvable G := (supersolvableClass_apply G).mp hG
    exact (solvableClass_apply G).mpr inferInstance

/-- Inclusion of bundled formations $\mathfrak{U} \le \mathfrak{S}$. -/
theorem supersolvableFormation_le_solvableFormation :
    supersolvableFormation.{u} ≤ solvableFormation.{u} := supersolvableClass_le_solvableClass

end SupersolvableFormation

/-! ### 2. Saturated classes, finite formations, and bundled `SaturatedFormation` -/

section SaturatedAndFiniteFormations

variable {ℭ ℭ₁ ℭ₂ : GroupClass.{u}}

private noncomputable def quotientFrattiniOfLeMulEquiv {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (hN : N ≤ frattini G) :
    ((G ⧸ N) ⧸ frattini (G ⧸ N)) ≃* (G ⧸ frattini G) := by
  let f : G →* (G ⧸ N) ⧸ frattini (G ⧸ N) :=
    (QuotientGroup.mk' (frattini (G ⧸ N))).comp (QuotientGroup.mk' N)
  have hf_surj : Function.Surjective f :=
    (QuotientGroup.mk'_surjective (frattini (G ⧸ N))).comp (QuotientGroup.mk'_surjective N)
  have hf_ker : f.ker = frattini G := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk',
      PaperLib.Subgroup.frattini_quotient_eq_map_of_le_frattini hN, QuotientGroup.comap_map_mk',
      sup_eq_right.mpr hN]
  exact ((QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)).symm

/-- A group class $\mathfrak{C}$ is *saturated* (Frattini-closed on finite groups) if for every
finite group $G$, $G / \Phi(G) \in \mathfrak{C} \implies G \in \mathfrak{C}$. -/
def IsSaturated (ℭ : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], ℭ (G ⧸ frattini G) → ℭ G

theorem isSaturated_def (ℭ : GroupClass.{u}) :
    IsSaturated ℭ = ∀ (G : Type u) [Group G] [Finite G], ℭ (G ⧸ frattini G) → ℭ G := by rfl

@[simp, grind =] theorem isSaturated_iff :
    IsSaturated ℭ ↔ ∀ (G : Type u) [Group G] [Finite G], ℭ (G ⧸ frattini G) → ℭ G := Iff.rfl

/-- Intersection of two saturated group classes is saturated. -/
theorem IsSaturated.inf (h₁ : IsSaturated ℭ₁) (h₂ : IsSaturated ℭ₂) : IsSaturated (ℭ₁ ⊓ ℭ₂) :=
  fun G _ _ ⟨hQ₁, hQ₂⟩ ↦ ⟨h₁ G hQ₁, h₂ G hQ₂⟩

/-- The universal group class $\top$ is saturated. -/
theorem isSaturated_top : IsSaturated (⊤ : GroupClass.{u}) := fun _ _ _ _ ↦ trivial

/-- **Frattini normal-subgroup lifting**: if $\mathfrak{C}$ is saturated and closed under finite
quotients and finite group isomorphisms, then for any finite group $G$ and normal subgroup
$N \le \Phi(G)$, $G / N \in \mathfrak{C}$ implies $G \in \mathfrak{C}$. -/
theorem IsSaturated.of_le_frattini (hSat : IsSaturated ℭ)
    (hEquiv : ∀ {A B : Type u} [Group A] [Finite A] [Group B] [Finite B], (A ≃* B) → ℭ A → ℭ B)
    (hQuot : ∀ (A : Type u) [Group A] [Finite A] (K : Subgroup A) [K.Normal], ℭ A → ℭ (A ⧸ K))
    {G : Type u} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) (hQ : ℭ (G ⧸ N)) : ℭ G :=
  hSat G (hEquiv (quotientFrattiniOfLeMulEquiv hN) (hQuot (G ⧸ N) (frattini (G ⧸ N)) hQ))

/-- A group class $\mathfrak{C}$ is a *saturated formation* if it is a formation and saturated. -/
def IsSaturatedFormation (ℭ : GroupClass.{u}) : Prop := IsFormation ℭ ∧ IsSaturated ℭ

theorem isSaturatedFormation_def (ℭ : GroupClass.{u}) :
    IsSaturatedFormation ℭ = (IsFormation ℭ ∧ IsSaturated ℭ) := by rfl

@[simp, grind =] theorem isSaturatedFormation_iff :
    IsSaturatedFormation ℭ ↔ IsFormation ℭ ∧ IsSaturated ℭ := Iff.rfl

/-- Underlying formation proof of a saturated formation. -/
theorem IsSaturatedFormation.isFormation (h : IsSaturatedFormation ℭ) : IsFormation ℭ := h.1

/-- Underlying saturation proof of a saturated formation. -/
theorem IsSaturatedFormation.isSaturated (h : IsSaturatedFormation ℭ) : IsSaturated ℭ := h.2

/-- Intersection of two saturated formations is a saturated formation. -/
theorem IsSaturatedFormation.inf (h₁ : IsSaturatedFormation ℭ₁) (h₂ : IsSaturatedFormation ℭ₂) :
    IsSaturatedFormation (ℭ₁ ⊓ ℭ₂) := ⟨h₁.1.inf h₂.1, h₁.2.inf h₂.2⟩

/-- The universal group class $\top$ is a saturated formation. -/
theorem isSaturatedFormation_top : IsSaturatedFormation (⊤ : GroupClass.{u}) :=
  ⟨isFormation_top, isSaturated_top⟩

/-- A group class $\mathfrak{C}$ is a *finite formation* if it contains all subsingleton groups and
is closed on finite groups under `MulEquiv`, quotients, and binary subdirect quotients. -/
def IsFiniteFormation (ℭ : GroupClass.{u}) : Prop :=
  (∀ (G : Type u) [Group G] [Subsingleton G], ℭ G) ∧
    (∀ {G H : Type u} [Group G] [Finite G] [Group H] [Finite H], (G ≃* H) → ℭ G → ℭ H) ∧
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal], ℭ G → ℭ (G ⧸ N)) ∧
    (∀ (G : Type u) [Group G] [Finite G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
      ℭ (G ⧸ N₁) → ℭ (G ⧸ N₂) → ℭ (G ⧸ (N₁ ⊓ N₂ : Subgroup G)))

theorem isFiniteFormation_def (ℭ : GroupClass.{u}) : IsFiniteFormation ℭ =
    ((∀ (G : Type u) [Group G] [Subsingleton G], ℭ G) ∧
      (∀ {G H : Type u} [Group G] [Finite G] [Group H] [Finite H], (G ≃* H) → ℭ G → ℭ H) ∧
      (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal], ℭ G → ℭ (G ⧸ N)) ∧
      (∀ (G : Type u) [Group G] [Finite G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        ℭ (G ⧸ N₁) → ℭ (G ⧸ N₂) → ℭ (G ⧸ (N₁ ⊓ N₂ : Subgroup G)))) := by rfl

@[simp, grind =] theorem isFiniteFormation_iff : IsFiniteFormation ℭ ↔
    (∀ (G : Type u) [Group G] [Subsingleton G], ℭ G) ∧
      (∀ {G H : Type u} [Group G] [Finite G] [Group H] [Finite H], (G ≃* H) → ℭ G → ℭ H) ∧
      (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal], ℭ G → ℭ (G ⧸ N)) ∧
      (∀ (G : Type u) [Group G] [Finite G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        ℭ (G ⧸ N₁) → ℭ (G ⧸ N₂) → ℭ (G ⧸ (N₁ ⊓ N₂ : Subgroup G))) := Iff.rfl

/-- Every finite formation contains all subsingleton groups. -/
theorem IsFiniteFormation.of_subsingleton (hℭ : IsFiniteFormation ℭ) (G : Type u) [Group G]
    [Subsingleton G] : ℭ G := hℭ.1 G

/-- A finite formation is preserved under group isomorphisms out of finite groups. -/
theorem IsFiniteFormation.of_mulEquiv (hℭ : IsFiniteFormation ℭ) {G H : Type u} [Group G]
    [Finite G] [Group H] (e : G ≃* H) (hG : ℭ G) : ℭ H := by
  have : Finite H := Finite.of_equiv G e.toEquiv; exact hℭ.2.1 e hG

/-- Membership in a finite formation is invariant under `MulEquiv` on finite groups. -/
theorem IsFiniteFormation.congr (hℭ : IsFiniteFormation ℭ) {G H : Type u} [Group G] [Finite G]
    [Group H] (e : G ≃* H) : ℭ G ↔ ℭ H := by
  have : Finite H := Finite.of_equiv G e.toEquiv; exact ⟨hℭ.of_mulEquiv e, hℭ.of_mulEquiv e.symm⟩

/-- Every finite formation is closed under quotients of finite groups. -/
theorem IsFiniteFormation.quotient (hℭ : IsFiniteFormation ℭ) (G : Type u) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hG : ℭ G) : ℭ (G ⧸ N) := hℭ.2.2.1 G N hG

/-- Every finite formation is closed under binary subdirect quotients of finite groups. -/
theorem IsFiniteFormation.subdirect (hℭ : IsFiniteFormation ℭ) (G : Type u) [Group G] [Finite G]
    (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal] (h₁ : ℭ (G ⧸ N₁)) (h₂ : ℭ (G ⧸ N₂)) :
    ℭ (G ⧸ (N₁ ⊓ N₂ : Subgroup G)) := hℭ.2.2.2 G N₁ N₂ h₁ h₂

/-- Intersection of two finite formations is a finite formation. -/
theorem IsFiniteFormation.inf (h₁ : IsFiniteFormation ℭ₁) (h₂ : IsFiniteFormation ℭ₂) :
    IsFiniteFormation (ℭ₁ ⊓ ℭ₂) :=
  ⟨fun G _ _ ↦ ⟨h₁.of_subsingleton G, h₂.of_subsingleton G⟩,
    fun e ⟨hG₁, hG₂⟩ ↦ ⟨h₁.of_mulEquiv e hG₁, h₂.of_mulEquiv e hG₂⟩,
    fun G _ _ N _ ⟨hG₁, hG₂⟩ ↦ ⟨h₁.quotient G N hG₁, h₂.quotient G N hG₂⟩,
    fun G _ _ N₁ N₂ _ _ ⟨h₁₁, h₁₂⟩ ⟨h₂₁, h₂₂⟩ ↦
      ⟨h₁.subdirect G N₁ N₂ h₁₁ h₂₁, h₂.subdirect G N₁ N₂ h₁₂ h₂₂⟩⟩

/-- The universal group class $\top$ is a finite formation. -/
theorem isFiniteFormation_top : IsFiniteFormation (⊤ : GroupClass.{u}) :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ _ _ _ _ ↦ trivial⟩

/-- Every formation (`IsFormation`) is in particular a finite formation (`IsFiniteFormation`). -/
theorem isFiniteFormation_of_isFormation (h : IsFormation ℭ) : IsFiniteFormation ℭ := by
  obtain ⟨hG, hQ, hR⟩ := isFormation_iff.mp h
  exact ⟨fun G _ _ ↦ hG.of_subsingleton G, fun e hGc ↦ hG.of_mulEquiv e hGc,
    fun G _ _ N _ hGc ↦ isQuotientClosed_iff.mp hQ G N hGc,
    fun G _ _ N₁ N₂ _ _ h₁ h₂ ↦ isSubdirectClosed_iff.mp hR G N₁ N₂ h₁ h₂⟩

/-- A group class $\mathfrak{C}$ is a *finite saturated formation* if it is a finite formation and
saturated. -/
def IsFiniteSaturatedFormation (ℭ : GroupClass.{u}) : Prop := IsFiniteFormation ℭ ∧ IsSaturated ℭ

theorem isFiniteSaturatedFormation_def (ℭ : GroupClass.{u}) :
    IsFiniteSaturatedFormation ℭ = (IsFiniteFormation ℭ ∧ IsSaturated ℭ) := by rfl

@[simp, grind =] theorem isFiniteSaturatedFormation_iff :
    IsFiniteSaturatedFormation ℭ ↔ IsFiniteFormation ℭ ∧ IsSaturated ℭ := Iff.rfl

/-- Underlying finite formation proof of a finite saturated formation. -/
theorem IsFiniteSaturatedFormation.isFiniteFormation (h : IsFiniteSaturatedFormation ℭ) :
    IsFiniteFormation ℭ := h.1

/-- Underlying saturation proof of a finite saturated formation. -/
theorem IsFiniteSaturatedFormation.isSaturated (h : IsFiniteSaturatedFormation ℭ) :
    IsSaturated ℭ := h.2

/-- Intersection of two finite saturated formations is a finite saturated formation. -/
theorem IsFiniteSaturatedFormation.inf (h₁ : IsFiniteSaturatedFormation ℭ₁)
    (h₂ : IsFiniteSaturatedFormation ℭ₂) : IsFiniteSaturatedFormation (ℭ₁ ⊓ ℭ₂) :=
  ⟨h₁.1.inf h₂.1, h₁.2.inf h₂.2⟩

/-- The universal group class $\top$ is a finite saturated formation. -/
theorem isFiniteSaturatedFormation_top : IsFiniteSaturatedFormation (⊤ : GroupClass.{u}) :=
  ⟨isFiniteFormation_top, isSaturated_top⟩

/-- Every saturated formation is a finite saturated formation. -/
theorem IsSaturatedFormation.isFiniteSaturatedFormation (h : IsSaturatedFormation ℭ) :
    IsFiniteSaturatedFormation ℭ := ⟨isFiniteFormation_of_isFormation h.1, h.2⟩

/-- For a finite saturated formation $\mathfrak{C}$, finite group $G$, and normal subgroup
$N \le \Phi(G)$, $G / N \in \mathfrak{C}$ implies $G \in \mathfrak{C}$. -/
theorem IsFiniteSaturatedFormation.of_le_frattini (hF : IsFiniteSaturatedFormation ℭ)
    {G : Type u} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) (hQ : ℭ (G ⧸ N)) : ℭ G :=
  hF.isSaturated.of_le_frattini (fun e ↦ hF.isFiniteFormation.of_mulEquiv e)
    hF.isFiniteFormation.quotient hN hQ

/-- For a saturated formation $\mathfrak{C}$, finite group $G$, and normal subgroup
$N \le \Phi(G)$, $G / N \in \mathfrak{C}$ implies $G \in \mathfrak{C}$. -/
theorem IsSaturatedFormation.of_le_frattini (hF : IsSaturatedFormation ℭ)
    {G : Type u} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) (hQ : ℭ (G ⧸ N)) : ℭ G :=
  hF.isFiniteSaturatedFormation.of_le_frattini hN hQ

/-- A bundled *saturated formation* of groups in universe `u`, extending `Formation.{u}`. -/
structure SaturatedFormation : Type (u + 1) where
  /-- The underlying bundled formation. -/
  toFormation : Formation.{u}
  /-- Proof that the underlying group class is saturated (`IsSaturated`). -/
  isSaturated : IsSaturated toFormation.carrier

/-- The underlying group class of a bundled `SaturatedFormation`. -/
@[expose] def SaturatedFormation.carrier (F : SaturatedFormation.{u}) : GroupClass.{u} :=
  F.toFormation.carrier

/-- Proof that the underlying group class of a bundled `SaturatedFormation` is a formation. -/
theorem SaturatedFormation.isFormation (F : SaturatedFormation.{u}) : IsFormation F.carrier :=
  F.toFormation.isFormation

/-- Coercion from a bundled `SaturatedFormation` to its underlying `GroupClass`. -/
instance instCoeOutSaturatedFormationGroupClass : CoeOut SaturatedFormation.{u} GroupClass.{u} :=
  ⟨fun F ↦ F.carrier⟩

/-- Extensionality for bundled saturated formations via their underlying group classes. -/
@[ext] theorem SaturatedFormation.ext {F₁ F₂ : SaturatedFormation.{u}}
    (h : (F₁ : GroupClass.{u}) = (F₂ : GroupClass.{u})) : F₁ = F₂ := by
  cases F₁; cases F₂; congr; exact Formation.ext h

/-- Bundled saturated formations are partially ordered by inclusion of underlying group classes. -/
instance instPartialOrderSaturatedFormation : PartialOrder SaturatedFormation.{u} where
  le F₁ F₂ := F₁.carrier ≤ F₂.carrier
  le_refl _ := le_rfl; le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := SaturatedFormation.ext (le_antisymm h₁ h₂)

/-- Bundled saturated formations form a meet-semilattice under intersection. -/
instance instSemilatticeInfSaturatedFormation : SemilatticeInf SaturatedFormation.{u} where
  inf F₁ F₂ := ⟨F₁.toFormation ⊓ F₂.toFormation, F₁.isSaturated.inf F₂.isSaturated⟩
  inf_le_left _ _ := inf_le_left (α := GroupClass.{u})
  inf_le_right _ _ := inf_le_right (α := GroupClass.{u})
  le_inf _ _ _ h₁ h₂ := le_inf (α := GroupClass.{u}) h₁ h₂

/-- The universal saturated formation $\top$ is the top element of `SaturatedFormation`. -/
instance instOrderTopSaturatedFormation : OrderTop SaturatedFormation.{u} where
  top := ⟨⊤, isSaturated_top⟩; le_top _ _ _ _ := trivial

/-- Pointwise order characterization for bundled saturated formations. -/
theorem SaturatedFormation.le_iff {F₁ F₂ : SaturatedFormation.{u}} :
    F₁ ≤ F₂ ↔ (F₁ : GroupClass.{u}) ≤ (F₂ : GroupClass.{u}) := Iff.rfl

@[simp] theorem SaturatedFormation.coe_inf (F₁ F₂ : SaturatedFormation.{u}) :
    ((F₁ ⊓ F₂ : SaturatedFormation.{u}) : GroupClass.{u}) =
      (F₁ : GroupClass.{u}) ⊓ (F₂ : GroupClass.{u}) := rfl

@[simp] theorem SaturatedFormation.coe_top :
    ((⊤ : SaturatedFormation.{u}) : GroupClass.{u}) = (⊤ : GroupClass.{u}) := rfl

/-- The underlying group class of a bundled `SaturatedFormation` satisfies
`IsSaturatedFormation`. -/
theorem SaturatedFormation.isSaturatedFormation (F : SaturatedFormation.{u}) :
    IsSaturatedFormation (F : GroupClass.{u}) := ⟨F.isFormation, F.isSaturated⟩

/-- Every bundled `SaturatedFormation` satisfies `IsFiniteSaturatedFormation` on its underlying
group class. -/
theorem SaturatedFormation.toFiniteSaturatedFormation (F : SaturatedFormation.{u}) :
    IsFiniteSaturatedFormation (F : GroupClass.{u}) :=
  F.isSaturatedFormation.isFiniteSaturatedFormation
end SaturatedAndFiniteFormations

/-! ### 3. Solvable saturation and Huppert's Frattini theorem -/

section HuppertFrattiniTheorem

/-- If the Frattini quotient $G / \Phi(G)$ of a finite group $G$ is solvable, then $G$ is
solvable. -/
theorem isSolvable_of_isSolvable_quotient_frattini {G : Type*} [Group G] [Finite G]
    (h : Group.IsSolvable (G ⧸ frattini G)) : Group.IsSolvable G := by
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  exact @Group.isSolvable_of_subgroup_quotient _ _ (frattini G) _ inferInstance h

/-- A finite group $G$ is solvable if and only if $G / \Phi(G)$ is solvable. -/
theorem isSolvable_quotient_frattini_iff {G : Type*} [Group G] [Finite G] :
    Group.IsSolvable (G ⧸ frattini G) ↔ Group.IsSolvable G :=
  ⟨isSolvable_of_isSolvable_quotient_frattini, fun _ ↦ inferInstance⟩

/-- The class $\mathfrak{S}$ of solvable groups is saturated. -/
theorem isSaturated_solvableClass : IsSaturated solvableClass.{u} :=
  fun G _ _ hQ ↦ (solvableClass_apply G).mpr
    (isSolvable_of_isSolvable_quotient_frattini ((solvableClass_apply _).mp hQ))

/-- The class $\mathfrak{S}$ of solvable groups is a saturated formation. -/
theorem isSaturatedFormation_solvableClass : IsSaturatedFormation solvableClass.{u} :=
  ⟨isFormation_solvableClass, isSaturated_solvableClass⟩

/-- The bundled saturated formation $\mathfrak{S}$ of solvable groups in universe `u`. -/
@[expose] def solvableSaturatedFormation : SaturatedFormation.{u} :=
  ⟨solvableFormation, isSaturated_solvableClass⟩

@[simp] theorem coe_solvableSaturatedFormation :
    (solvableSaturatedFormation.{u} : GroupClass.{u}) = solvableClass.{u} := rfl

@[simp] theorem solvableSaturatedFormation_toFormation :
    solvableSaturatedFormation.{u}.toFormation = solvableFormation.{u} := rfl

private def mulAutToAddAutHom (M : Type*) [Group M] :
    MulAut M →* Multiplicative (AddAut (Additive M)) where
  toFun α := Multiplicative.ofAdd
    { toFun := fun x ↦ Additive.ofMul (α (Additive.toMul x))
      invFun := fun x ↦ Additive.ofMul (α.symm (Additive.toMul x))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ by
        change Additive.ofMul (α (x.toMul * y.toMul)) = _; rw [map_mul, ofMul_mul] }
  map_one' := rfl; map_mul' _ _ := rfl

private lemma step_pow_pred_mem_of_prime_quotient {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) {F_H A₀ B₀ : Subgroup H} [F_H.Normal] [A₀.Normal] [B₀.Normal]
    (hFH_p : IsPGroup p F_H) (hprime : (Nat.card (↥B₀ ⧸ A₀.subgroupOf B₀)).Prime)
    (y : H) {x : F_H} (hx : x ∈ B₀.subgroupOf F_H) :
    x⁻¹ * MulAut.conjNormal (y ^ (p - 1)) x ∈ A₀.subgroupOf F_H := by
  have : Fact p.Prime := ⟨hp⟩
  let A : Subgroup F_H := A₀.subgroupOf F_H; let B : Subgroup F_H := B₀.subgroupOf F_H
  have : A.Normal := Subgroup.normal_subgroupOf; let K : Subgroup ↥B := A.subgroupOf B
  let conjB : H →* MulAut ↥B :=
    { toFun := fun w ↦
        { toFun := fun u ↦ ⟨MulAut.conjNormal w u.val, ‹B₀.Normal›.conj_mem u.val.val u.property w⟩
          invFun := fun u ↦ ⟨MulAut.conjNormal w⁻¹ u.val, ‹B₀.Normal›.conj_mem u.val.val
              u.property w⁻¹⟩
          left_inv := fun u ↦ Subtype.ext ((MulAut.conjNormal w).symm_apply_apply u.val)
          right_inv := fun u ↦ Subtype.ext ((MulAut.conjNormal w).apply_symm_apply u.val)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul (MulAut.conjNormal w) _ _) }
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp }
  have hK_map : ∀ w : H, K.map (conjB w) = K := fun w ↦ by
    ext u; simp only [Subgroup.mem_map]
    refine ⟨fun ⟨v, hv, huv⟩ ↦ huv ▸ ‹A₀.Normal›.conj_mem v.val.val hv w,
      fun hu ↦ ⟨(conjB w).symm u, ‹A₀.Normal›.conj_mem u.val.val hu w⁻¹,
          (conjB w).apply_symm_apply u⟩⟩
  let ρ : H →* MulAut (↥B ⧸ K) :=
    { toFun := fun w ↦ QuotientGroup.congr K K (conjB w) (hK_map w)
      map_one' := by ext q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q; simp
      map_mul' := fun _ _ ↦ by ext q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q; simp }
  let subHom : ↥B →* ↥B₀ :=
    { toFun := fun u ↦ ⟨u.val.val, u.property⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let ψ : ↥B →* ↥B₀ ⧸ A₀.subgroupOf B₀ := (QuotientGroup.mk' _).comp subHom
  have hψ_ker : ψ.ker = K := by
      ext u; exact QuotientGroup.eq_one_iff (⟨u.val.val, u.property⟩ : ↥B₀)
  let ι : (↥B ⧸ K) →* ↥B₀ ⧸ A₀.subgroupOf B₀ :=
    (QuotientGroup.kerLift ψ).comp (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).toMonoidHom
  have hdvd_q : Nat.card (↥B ⧸ K) ∣ Nat.card (↥B₀ ⧸ A₀.subgroupOf B₀) :=
    Subgroup.card_dvd_of_injective ι ((QuotientGroup.kerLift_injective ψ).comp
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).injective)
  have hQ_p : IsPGroup p (↥B ⧸ K) := (hFH_p.to_subgroup B).to_quotient K
  have hρ_pow : ρ (y ^ (p - 1)) = 1 := by
    rw [map_pow]
    rcases (Nat.dvd_prime hprime).mp hdvd_q with hc1 | hcq
    · have hsub : Subsingleton (↥B ⧸ K) := Finite.card_le_one_iff_subsingleton.mp hc1.le
      ext q; exact hsub.elim _ _
    · obtain ⟨k, hk⟩ := hQ_p.exists_card_eq
      have hpr : (Nat.card (↥B ⧸ K)).Prime := hcq ▸ hprime
      have hdvd_pk : Nat.card (↥B ⧸ K) ∣ p ^ k := hk ▸ dvd_rfl
      have hqp : Nat.card (↥B ⧸ K) = p :=
        (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hdvd_pk)
      have : IsCyclic (↥B ⧸ K) := isCyclic_of_prime_card hqp
      have hAut_card : Nat.card (MulAut (↥B ⧸ K)) = p - 1 := by
        rw [IsCyclic.card_mulAut, hqp, Nat.totient_prime hp]
      rw [← hAut_card, pow_card_eq_one']
  have hq_eq :
      (QuotientGroup.mk (conjB (y ^ (p - 1)) ⟨x, hx⟩) : ↥B ⧸ K) = QuotientGroup.mk ⟨x, hx⟩ := by
    change ρ (y ^ (p - 1)) (QuotientGroup.mk ⟨x, hx⟩) = _; rw [hρ_pow]; rfl
  have hmem : (⟨x, hx⟩ : ↥B)⁻¹ * conjB (y ^ (p - 1)) ⟨x, hx⟩ ∈ K := QuotientGroup.eq.mp hq_eq.symm
  exact hmem

private lemma pow_pred_mem_fittingSubgroup_of_not_dvd_orderOf
    {H : Type*} [Group H] [Finite H] [Group.IsSupersolvable H] {p : ℕ} (hp : p.Prime)
    (hFH_p : IsPGroup p (Subgroup.fittingSubgroup H)) {y : H} (hy : ¬ p ∣ orderOf y) :
    y ^ (p - 1) ∈ Subgroup.fittingSubgroup H := by
  have : Fact p.Prime := ⟨hp⟩; let F_H := Subgroup.fittingSubgroup H
  obtain ⟨n, S, hS0, hSlast, hSle, hSnorm, hSprime⟩ :=
    Group.IsSupersolvable.exists_normal_series_prime_card (G := H)
  let U : ℕ → Subgroup F_H := fun i ↦
    if hi : i ≤ n then (S ⟨n - i, by omega⟩).subgroupOf F_H else ⊥
  have hU0 : U 0 = ⊤ := by
    have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
    simp only [U, Nat.zero_le, ↓reduceDIte, hlast, hSlast, Subgroup.top_subgroupOf]
  have hUn : U n = ⊥ := by
    have hzero : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (Nat.sub_self n)
    simp only [U, le_rfl, ↓reduceDIte, hzero, hS0, Subgroup.bot_subgroupOf]
  have hUnorm : ∀ i, (U i).Normal := fun i ↦ by
    by_cases hi : i ≤ n
    · have : (S ⟨n - i, by omega⟩).Normal := hSnorm _
      simp only [U, hi, ↓reduceDIte]; exact Subgroup.normal_subgroupOf
    · simp only [U, hi, ↓reduceDIte]; infer_instance
  have hUanti : ∀ i < n, U (i + 1) ≤ U i := fun i hi ↦ by
    let j : Fin n := ⟨n - (i + 1), by omega⟩
    have h1 : (⟨n - (i + 1), by omega⟩ : Fin (n + 1)) = j.castSucc := rfl
    have h2 : (⟨n - i, by omega⟩ : Fin (n + 1)) = j.succ := Fin.ext (by simp [j]; omega)
    simp only [U, show i + 1 ≤ n by omega, show i ≤ n by omega, ↓reduceDIte, h1, h2]
    exact Subgroup.subgroupOf_mono F_H (hSle j)
  have hUstab : ∀ i < n, ∀ x ∈ U i, x⁻¹ * MulAut.conjNormal (y ^ (p - 1)) x ∈ U (i + 1) := by
    intro i hi x hx; let j : Fin n := ⟨n - (i + 1), by omega⟩
    have h1 : U (i + 1) = (S j.castSucc).subgroupOf F_H := by
      have hc : (⟨n - (i + 1), by omega⟩ : Fin (n + 1)) = j.castSucc := rfl
      simp [U, show i + 1 ≤ n by omega, hc]
    have h2 : U i = (S j.succ).subgroupOf F_H := by
      have hs : (⟨n - i, by omega⟩ : Fin (n + 1)) = j.succ := Fin.ext (by simp [j]; omega)
      simp [U, show i ≤ n by omega, hs]
    have : (S j.castSucc).Normal := hSnorm j.castSucc; have : (S j.succ).Normal := hSnorm j.succ
    rw [h2] at hx; rw [h1]; exact step_pow_pred_mem_of_prime_quotient hp hFH_p (hSprime j) y hx
  let φ : Multiplicative (AddAut (Additive F_H)) :=
    mulAutToAddAutHom F_H (MulAut.conjNormal (y ^ (p - 1)))
  have hφ_pow : φ ^ orderOf y = 1 := by
    rw [← map_pow, ← map_pow, pow_right_comm, pow_orderOf_eq_one, one_pow, map_one, map_one]
  obtain ⟨k, hk⟩ := hFH_p.exists_card_eq; have hcard_add : Nat.card (Additive F_H) = p ^ k := hk
  have hcop : (orderOf y).Coprime (Nat.card (Additive F_H)) :=
    hcard_add ▸ (hp.coprime_iff_not_dvd.mpr hy).symm.pow_right k
  let chain : ℕ → AddSubgroup (Additive F_H) := fun i ↦ Subgroup.toAddSubgroup (U i)
  have hchain_norm : ∀ i, (chain i).Normal := fun i ↦
    ⟨fun a ha b ↦ (hUnorm i).conj_mem a.toMul ha b.toMul⟩
  have hφ_one : φ = 1 :=
    AddAut.eq_one_of_stabilizes_normal_chain_of_coprime φ hφ_pow hcop chain n
      (by simp [chain, hU0]) (by simp [chain, hUn]) hchain_norm
      (fun i hi ↦ hUanti i hi) (fun i hi x hx ↦ hUstab i hi x.toMul hx)
  have hcent : y ^ (p - 1) ∈ Subgroup.centralizer (F_H : Set H) := by
    rw [Subgroup.mem_centralizer_iff]; intro f hf
    have hfix : (φ.toAdd (Additive.ofMul (⟨f, hf⟩ : F_H))).toMul = ⟨f, hf⟩ := by rw [hφ_one]; rfl
    exact eq_comm.mp (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hfix))
  exact Subgroup.centralizer_fittingSubgroup_le_of_isSolvable hcent

private def vecMulEquiv (d p : ℕ) :
    (Fin d → Multiplicative (ZMod p)) ≃* Multiplicative (Fin d → ZMod p) where
  toFun f := Multiplicative.ofAdd fun i ↦ (f i).toAdd
  invFun v i := Multiplicative.ofAdd (v.toAdd i)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

private lemma list_prod_injective_end {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] :
    ∀ (l : List (Module.End K V)), (∀ e ∈ l, Function.Injective e) → Function.Injective l.prod
  | [], _ => Function.injective_id
  | e :: l, hinj => by
    rw [List.prod_cons]
    exact (hinj e List.mem_cons_self).comp
      (list_prod_injective_end l fun f hf ↦ hinj f (List.mem_cons_of_mem e hf))

private lemma X_pow_pred_sub_one_eq_prod_units {p : ℕ} [hp : Fact p.Prime] :
    (Polynomial.X ^ (p - 1) - 1 : Polynomial (ZMod p)) =
      ∏ u : (ZMod p)ˣ, (Polynomial.X - Polynomial.C u.val) := by
  let P : Polynomial (ZMod p) := Polynomial.X ^ (p - 1) - 1
  let Q : Polynomial (ZMod p) := ∏ u : (ZMod p)ˣ, (Polynomial.X - Polynomial.C u.val)
  have hPm : P.Monic := Polynomial.monic_X_pow_sub_one (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_sub_C u.val
  have hPdeg : P.natDegree = p - 1 := by
    simpa [P] using Polynomial.natDegree_X_pow_sub_C (R := ZMod p) (n := p - 1) (1 : ZMod p)
  have hQdeg : Q.natDegree = p - 1 := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (ZMod p)ˣ)
      (fun u : (ZMod p)ˣ ↦ Polynomial.X - Polynomial.C u.val)
      fun u _ ↦ Polynomial.monic_X_sub_C u.val]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  by_contra hne; have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_eq : P.degree = Q.degree := by
    rw [Polynomial.degree_eq_natDegree hPm.ne_zero, Polynomial.degree_eq_natDegree hQm.ne_zero,
      hPdeg, hQdeg]
  have hlt_deg : (P - Q).degree < P.degree :=
    Polynomial.degree_sub_lt_left hdeg_eq hPm.ne_zero (by rw [hPm.leadingCoeff, hQm.leadingCoeff])
  have hlt_nat : (P - Q).natDegree < Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out, ← hPdeg]
    exact Polynomial.natDegree_lt_natDegree hsub_ne hlt_deg
  refine hsub_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q)
    Units.val_injective (fun u ↦ ?_) hlt_nat)
  have hu_pow : u.val ^ (p - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Nat.totient_prime hp.out, ZMod.pow_totient, Units.val_one]
  have hQ_eval : Polynomial.eval u.val Q = 0 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp)
  simp [P, hu_pow, hQ_eval]

private lemma exists_scalar_of_pow_pred_eq_one_of_commute {G : Type*} [Group G] {p d : ℕ}
    [Fact p.Prime] (hd : 1 ≤ d) (T : G →* Module.End (ZMod p) (Fin d → ZMod p))
    (hcomm : ∀ g₁ g₂ : G, Commute (T g₁) (T g₂)) (hpow : ∀ g : G, (T g) ^ (p - 1) = 1)
    (hirr : ∀ W : Submodule (ZMod p) (Fin d → ZMod p),
      (∀ g : G, ∀ w ∈ W, T g w ∈ W) → W = ⊥ ∨ W = ⊤) (g : G) :
    ∃ c : ZMod p, T g = c • (1 : Module.End (ZMod p) (Fin d → ZMod p)) := by
  classical
  by_contra hno; push Not at hno
  let V := Fin d → ZMod p; let E : (ZMod p)ˣ → Module.End (ZMod p) V := fun u ↦ T g - u.val • 1
  have hinj : ∀ u : (ZMod p)ˣ, Function.Injective (E u) := fun u ↦ by
    rw [← LinearMap.ker_eq_bot]
    refine (hirr (LinearMap.ker (E u)) fun h w hw ↦ ?_).resolve_right fun htop ↦
      hno u.val (sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop))
    rw [LinearMap.mem_ker] at hw ⊢
    have hTh : E u (T h w) = T h (E u w) := by
      change (T g * T h) w - u.val • (T h w) = T h (T g w - u.val • w)
      rw [(hcomm g h).eq, map_sub, map_smul]; rfl
    rw [hTh, hw, map_zero]
  let L : List (ZMod p)ˣ := (Finset.univ : Finset (ZMod p)ˣ).toList
  have hpoly_list : (Polynomial.X ^ (p - 1) - 1 : Polynomial (ZMod p)) =
      (L.map fun u : (ZMod p)ˣ ↦ Polynomial.X - Polynomial.C u.val).prod := by
    rw [X_pow_pred_sub_one_eq_prod_units,
      ← Finset.prod_map_toList (Finset.univ : Finset (ZMod p)ˣ)
        (fun u : (ZMod p)ˣ ↦ Polynomial.X - Polynomial.C u.val)]
  have haeval := congrArg (Polynomial.aeval (T g)) hpoly_list
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, hpow g, sub_self, map_list_prod,
    List.map_map] at haeval
  have hmap_eq : L.map ((Polynomial.aeval (T g)) ∘ fun u : (ZMod p)ˣ ↦
      Polynomial.X - Polynomial.C u.val) = L.map E :=
    List.map_congr_left fun u _ ↦ by
      simp [E, Function.comp_apply, Algebra.algebraMap_eq_smul_one]
  rw [hmap_eq] at haeval
  have hzero_inj : Function.Injective (0 : Module.End (ZMod p) V) :=
    haeval ▸ list_prod_injective_end (L.map E) fun e he ↦ by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp he; exact hinj u
  let v : V := fun _ ↦ 1; have hv0 : v ≠ 0 := fun hv ↦ one_ne_zero (congrFun hv ⟨0, by omega⟩)
  exact hv0 (hzero_inj (by simp : (0 : Module.End (ZMod p) V) v = (0 : Module.End (ZMod p) V) 0))

private lemma isCyclic_of_minimalNormal_scalar_action {K : Type*} [Group K]
    {N : Subgroup K} (hN_min : PaperLib.Subgroup.IsMinimalNormal N)
    {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (eN : N ≃* (Fin d → Multiplicative (ZMod p)))
    (hcomm_CN : _root_.commutator K ≤ Subgroup.centralizer (N : Set K))
    (hpow_CN : ∀ g : K, g ^ (p - 1) ∈ Subgroup.centralizer (N : Set K)) : IsCyclic N := by
  have : N.Normal := hN_min.normal
  let eV : N ≃* Multiplicative (Fin d → ZMod p) := eN.trans (vecMulEquiv d p)
  let conjV : K → (Fin d → ZMod p) →+ (Fin d → ZMod p) := fun g ↦
    { toFun := fun v ↦ (eV (MulAut.conjNormal g (eV.symm (Multiplicative.ofAdd v)))).toAdd
      map_zero' := by simp
      map_add' := fun v₁ v₂ ↦ by
        change (eV (MulAut.conjNormal g (eV.symm (Multiplicative.ofAdd v₁ *
          Multiplicative.ofAdd v₂)))).toAdd = _
        rw [map_mul, map_mul, map_mul, toAdd_mul] }
  let T : K →* Module.End (ZMod p) (Fin d → ZMod p) :=
    { toFun := fun g ↦
        { toAddHom := (conjV g).toAddHom
          map_smul' := fun c v ↦ by
            dsimp only [RingHom.id_apply]
            have hc1 : c • v = c.val • v := by
              conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
            have hc2 : c • (conjV g v) = c.val • (conjV g v) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
            change conjV g (c • v) = c • conjV g v; rw [hc1, hc2, map_nsmul] }
      map_one' := by ext v i; simp [conjV]
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [conjV] }
  have hconj_eq_of_mem_CN : ∀ {g : K}, g ∈ Subgroup.centralizer (N : Set K) →
      (MulAut.conjNormal g : N ≃* N) = 1 := fun {g} hg ↦ by
    ext ⟨x, hx⟩; exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hg x hx).symm
  have hT_comm : ∀ g₁ g₂ : K, Commute (T g₁) (T g₂) := fun g₁ g₂ ↦ by
    rw [commute_iff_eq, ← map_mul, ← map_mul]
    have hc : ⁅g₁, g₂⁆ ∈ Subgroup.centralizer (N : Set K) :=
      hcomm_CN (Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂))
    have hmul : g₁ * g₂ = ⁅g₁, g₂⁆ * (g₂ * g₁) := by simp [commutatorElement_def, mul_assoc]
    have heq : (MulAut.conjNormal (g₁ * g₂) : N ≃* N) = MulAut.conjNormal (g₂ * g₁) := by
      rw [hmul, map_mul, hconj_eq_of_mem_CN hc, one_mul]
    ext v i; simp [T, conjV, heq]
  have hT_pow : ∀ g : K, (T g) ^ (p - 1) = 1 := fun g ↦ by
    rw [← map_pow]; have heq := hconj_eq_of_mem_CN (hpow_CN g); ext v i; simp [T, conjV, heq]
  have hT_irr : ∀ W : Submodule (ZMod p) (Fin d → ZMod p),
      (∀ g : K, ∀ w ∈ W, T g w ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW ↦ by
    let W_sub : Subgroup N := (AddSubgroup.toSubgroup W.toAddSubgroup).comap eV.toMonoidHom
    let L : Subgroup K := W_sub.map N.subtype
    have hL_norm : L.Normal := ⟨fun x hx g ↦ by
      obtain ⟨u, huW, rfl⟩ := Subgroup.mem_map.mp hx
      have hTu : T g (eV u).toAdd = (eV (MulAut.conjNormal g u)).toAdd := by simp [T, conjV]
      refine ⟨MulAut.conjNormal g u, ?_, rfl⟩
      change (eV (MulAut.conjNormal g u)).toAdd ∈ W; rw [← hTu]; exact hW g (eV u).toAdd huW⟩
    rcases hN_min.eq_bot_or_eq_self hL_norm (Subgroup.map_subtype_le W_sub) with hbot | hself
    · left; rw [eq_bot_iff]; intro w hw
      let u : N := eV.symm (Multiplicative.ofAdd w)
      have huW : u ∈ W_sub := by change (eV u).toAdd ∈ W; simpa [u] using hw
      have hu_eq1 : u = 1 :=
        Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem N.subtype huW))
      have hw0 : w = (eV u).toAdd := by simp [u]
      rw [hw0, hu_eq1, map_one]; rfl
    · right; rw [eq_top_iff]; intro w _
      let u : N := eV.symm (Multiplicative.ofAdd w)
      have huL : (u : K) ∈ L := by rw [hself]; exact u.property
      obtain ⟨v, hvW, hvu⟩ := Subgroup.mem_map.mp huL
      have hvu_eq : v = u := N.subtype_injective hvu
      have hw_eq : w = (eV v).toAdd := by simp [hvu_eq, u]
      have hv_mem : (eV v).toAdd ∈ W := hvW; exact hw_eq ▸ hv_mem
  have hpow_n : ∀ (u : N) (m : ℕ), (eV (u ^ m)).toAdd = m • (eV u).toAdd := fun u m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', map_mul, toAdd_mul, ih, succ_nsmul']
  obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN_min.ne_bot
  let Z : Subgroup K := Subgroup.zpowers (x : K)
  have hZN : Z ≤ N := Subgroup.zpowers_le.mpr x.property
  have hZ_ne : Z ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr fun h ↦ hx1 (Subtype.ext h)
  have hZ_norm : Z.Normal := ⟨fun y hy g ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    obtain ⟨c, hc⟩ := exists_scalar_of_pow_pred_eq_one_of_commute hd T hT_comm hT_pow hT_irr g
    have hgx : MulAut.conjNormal g x = x ^ c.val := by
      apply eV.injective; apply Multiplicative.toAdd.injective
      have hTv : T g (eV x).toAdd = c • (eV x).toAdd := by rw [hc]; rfl
      have hTdef : T g (eV x).toAdd = (eV (MulAut.conjNormal g x)).toAdd := by simp [T, conjV]
      have hcs : c • (eV x).toAdd = c.val • (eV x).toAdd := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
      rw [← hTdef, hTv, hcs, hpow_n]
    have hgx_val : g * (x : K) * g⁻¹ = (x : K) ^ c.val := congrArg Subtype.val hgx
    have hconj_zpow : g * (x : K) ^ m * g⁻¹ = (g * (x : K) * g⁻¹) ^ m :=
      map_zpow (MulAut.conj g) (x : K) m
    rw [hconj_zpow, hgx_val, ← zpow_natCast, ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers (x : K) ((c.val : ℤ) * m)⟩
  have hZ_eq : Z = N := (hN_min.eq_bot_or_eq_self hZ_norm hZN).resolve_left hZ_ne
  exact (MulEquiv.subgroupCongr hZ_eq).isCyclic.mp inferInstance

/-- **Huppert's Frattini theorem** (1954): if the Frattini quotient $G / \Phi(G)$ of a finite group
$G$ is supersolvable, then $G$ is supersolvable. -/
theorem isSupersolvable_of_isSupersolvable_quotient_frattini {G : Type*} [Group G]
    [Finite G] (h : Group.IsSupersolvable (G ⧸ frattini G)) : Group.IsSupersolvable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K], Nat.card K = c →
      Group.IsSupersolvable (K ⧸ frattini K) → Group.IsSupersolvable K from
    this (Nat.card G) G rfl h
  intro c; induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ hc hQ
    by_cases hΦ_bot : frattini K = ⊥
    · exact ((QuotientGroup.quotientMulEquivOfEq hΦ_bot).trans
        QuotientGroup.quotientBot).isSupersolvable_iff.mp hQ
    have : Group.IsSupersolvable (K ⧸ frattini K) := hQ
    have : Group.IsSolvable K := isSolvable_of_isSolvable_quotient_frattini inferInstance
    have hquot_sup : ∀ (L : Subgroup K) [L.Normal], L ≠ ⊥ → Group.IsSupersolvable (K ⧸ L) :=
      fun L _ hL_ne ↦ by
        have hlt_c : Nat.card (K ⧸ L) < c := by
          rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup L]
          exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot L).mpr hL_ne)
        let f : K →* (K ⧸ L) ⧸ frattini (K ⧸ L) :=
          (QuotientGroup.mk' (frattini (K ⧸ L))).comp (QuotientGroup.mk' L)
        have hle_ker : frattini K ≤ f.ker := by
          rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
          exact frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective L)
        have hf_surj : Function.Surjective (QuotientGroup.lift (frattini K) f hle_ker) := fun z ↦ by
          obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (frattini (K ⧸ L)) z
          obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective L q
          exact ⟨QuotientGroup.mk' (frattini K) k, rfl⟩
        exact ih (Nat.card (K ⧸ L)) hlt_c (K ⧸ L) rfl (Group.IsSupersolvable.of_surjective hf_surj)
    let Φ_ns : PaperLib.NormalSubgroup K := ⟨frattini K, inferInstance⟩
    have hΦ_ns_ne : Φ_ns ≠ ⊥ :=
      fun hb ↦ hΦ_bot (congrArg PaperLib.NormalSubgroup.toSubgroup hb)
    obtain ⟨A, hA_atom, hA_le⟩ := (IsAtomic.eq_bot_or_exists_atom_le Φ_ns).resolve_left hΦ_ns_ne
    let N : Subgroup K := A.toSubgroup
    have hN_min : PaperLib.Subgroup.IsMinimalNormal N :=
      (PaperLib.NormalSubgroup.isAtom_iff A).mp hA_atom
    have : N.Normal := hN_min.normal; have hN_le_Φ : N ≤ frattini K := hA_le
    by_cases h_other : ∃ L : Subgroup K, L.Normal ∧ L ≠ ⊥ ∧ ¬ N ≤ L
    · obtain ⟨L, hLN, hL_ne, hnot_le⟩ := h_other; have : L.Normal := hLN
      have hinf_bot : N ⊓ L = ⊥ :=
        (hN_min.eq_bot_or_eq_self (Subgroup.normal_inf_normal N L) inf_le_left).resolve_right
          fun heq ↦ hnot_le (inf_eq_left.mp heq)
      have : Group.IsSupersolvable (K ⧸ N) := hquot_sup N hN_min.ne_bot
      have : Group.IsSupersolvable (K ⧸ L) := hquot_sup L hL_ne
      let δ : K →* (K ⧸ N) × (K ⧸ L) :=
        MonoidHom.prod (QuotientGroup.mk' N) (QuotientGroup.mk' L)
      have hδ_inj : Function.Injective δ := by
        rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_prod, QuotientGroup.ker_mk',
          QuotientGroup.ker_mk']; exact hinf_bot
      exact Group.IsSupersolvable.of_injective hδ_inj
    push Not at h_other; have : IsMulCommutative N := hN_min.isMulCommutative_of_isSolvable
    obtain ⟨p, d, hp, hd, ⟨eN⟩⟩ :=
      Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isMulCommutative hN_min
    have : Fact p.Prime := ⟨hp⟩
    have hNP : IsPGroup p N := fun x ↦ ⟨1, eN.injective <| by
      rw [pow_one, map_pow, map_one]; ext i; simp [Pi.pow_apply]⟩
    let F := Subgroup.fittingSubgroup K
    have hF_le_pCore : F ≤ Subgroup.pCore p K := by
      rw [show F = Subgroup.fittingSubgroup K from rfl, Subgroup.fittingSubgroup_eq_iSup_pCore]
      refine iSup₂_le fun q hq_mem ↦ ?_
      by_cases hqp : q = p
      · exact hqp ▸ le_rfl
      · have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq_mem⟩; let Oq := Subgroup.pCore q K
        have hdisj : Disjoint N Oq := IsPiGroup.disjoint_of_disjoint
          (Set.disjoint_singleton.mpr (Ne.symm hqp)) (isPiGroup_singleton_iff_isPGroup.mpr hNP)
          (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore q K))
        have hnot_le : ¬ N ≤ Oq := fun hle ↦
          hN_min.ne_bot ((inf_eq_left.mpr hle).symm.trans (disjoint_iff.mp hdisj))
        exact (by_contra fun hne ↦ hnot_le (h_other Oq inferInstance hne) : Oq = ⊥).le.trans bot_le
    have hFP : IsPGroup p F := (Subgroup.isPGroup_pCore p K).to_le hF_le_pCore
    have hF_ne_bot : F ≠ ⊥ :=
      ne_bot_of_le_ne_bot hN_min.ne_bot (hN_le_Φ.trans Subgroup.frattini_le_fittingSubgroup)
    have : Nontrivial F :=
      Finite.one_lt_card_iff_nontrivial.mp ((Subgroup.one_lt_card_iff_ne_bot F).mpr hF_ne_bot)
    let ZF : Subgroup K := (Subgroup.center F).map F.subtype
    have : ZF.Normal := ConjAct.normal_of_characteristic_of_normal
    have hZF_ne : ZF ≠ ⊥ := fun hbot ↦ Group.IsNilpotent.center_ne_bot F
      ((Subgroup.map_eq_bot_iff_of_injective _ F.subtype_injective).mp hbot)
    have hN_le_ZF : N ≤ ZF := h_other ZF inferInstance hZF_ne
    have hF_le_CN : F ≤ Subgroup.centralizer (N : Set K) := fun f hf x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp (hN_le_ZF hx)
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨f, hf⟩).symm
    let π_Φ := QuotientGroup.mk' (frattini K)
    have hcomm_map : (_root_.commutator K).map π_Φ ≤ Subgroup.fittingSubgroup (K ⧸ frattini K) := by
      have hle_comm : (_root_.commutator K).map π_Φ ≤ _root_.commutator (K ⧸ frattini K) := by
        rw [Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.commutator_le]
        intro x _ y _; rw [Subgroup.mem_comap, map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact hle_comm.trans Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
    rw [Subgroup.fittingSubgroup_quotient_frattini] at hcomm_map
    have hcomm_le_F : _root_.commutator K ≤ F := by
      have hc := Subgroup.map_le_iff_le_comap.mp hcomm_map
      rwa [QuotientGroup.comap_map_mk', sup_eq_right.mpr Subgroup.frattini_le_fittingSubgroup] at hc
    have : IsMulCommutative (K ⧸ F) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm_le_F
    have hKF_ndvd : ¬ p ∣ Nat.card (K ⧸ F) := fun hdvd ↦ by
      obtain ⟨qbar, hqbar⟩ := exists_prime_orderOf_dvd_card' (G := K ⧸ F) p hdvd
      let Zbar : Subgroup (K ⧸ F) := Subgroup.zpowers qbar
      let L : Subgroup K := Zbar.comap (QuotientGroup.mk' F)
      have : L.Normal := Subgroup.normal_comap _
      have hZp : IsPGroup p Zbar :=
        IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hqbar])
      have hLp : IsPGroup p L :=
        hZp.comap_of_ker_isPGroup (QuotientGroup.mk' F) ((QuotientGroup.ker_mk' F).symm ▸ hFP)
      have hLF : L ≤ F := (Subgroup.le_pCore_of_normal_of_isPGroup hLp).trans
        (le_antisymm hF_le_pCore Subgroup.pCore_le_fittingSubgroup).symm.le
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F qbar
      have hqbar1 : QuotientGroup.mk' F g = 1 :=
        (QuotientGroup.eq_one_iff g).mpr (hLF (Subgroup.mem_zpowers _))
      exact hp.ne_one (hqbar.symm.trans (hqbar1 ▸ orderOf_one))
    obtain ⟨Q, hQ_hall⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := K) ({p}ᶜ : Set ℕ)
    have hFQ_top : F ⊔ Q = ⊤ := by
      apply Subgroup.index_eq_one.mp; by_contra hne1
      let r := (F ⊔ Q).index.minFac; have hr : r.Prime := Nat.minFac_prime hne1
      have hdvd_FQ : r ∣ (F ⊔ Q).index := Nat.minFac_dvd _
      by_cases hrp : r = p
      · exact hKF_ndvd
          (F.index_eq_card ▸ (hrp ▸ hdvd_FQ).trans (Subgroup.index_dvd_of_le le_sup_left))
      · exact hQ_hall.not_dvd_index hr hrp (hdvd_FQ.trans (Subgroup.index_dvd_of_le le_sup_right))
    have hFH_p : IsPGroup p (Subgroup.fittingSubgroup (K ⧸ frattini K)) := by
      rw [Subgroup.fittingSubgroup_quotient_frattini]; exact hFP.map π_Φ
    have hpow_CN : ∀ g : K, g ^ (p - 1) ∈ Subgroup.centralizer (N : Set K) := fun g ↦ by
      have hmul : (F : Set K) * (Q : Set K) = Set.univ := by
        rw [← Subgroup.normal_mul, hFQ_top, Subgroup.coe_top]
      obtain ⟨f, hf, q, hqQ, rfl⟩ := Set.mem_mul.mp (hmul ▸ Set.mem_univ g)
      have hq_ndvd : ¬ p ∣ orderOf (π_Φ q) := fun hdvd ↦ by
        have hdvd_q : p ∣ orderOf (⟨q, hqQ⟩ : Q) :=
          (Subgroup.orderOf_mk q hqQ).symm ▸ hdvd.trans (orderOf_map_dvd π_Φ q)
        exact (hQ_hall.isPiGroup ⟨q, hqQ⟩).2 p hp hdvd_q rfl
      have hy_mem : (π_Φ q) ^ (p - 1) ∈ Subgroup.fittingSubgroup (K ⧸ frattini K) :=
        pow_pred_mem_fittingSubgroup_of_not_dvd_orderOf hp hFH_p hq_ndvd
      rw [Subgroup.fittingSubgroup_quotient_frattini, ← map_pow] at hy_mem
      have hq_F : q ^ (p - 1) ∈ F := by
        have hc : q ^ (p - 1) ∈ (F.map π_Φ).comap π_Φ := hy_mem
        rwa [QuotientGroup.comap_map_mk',
          sup_eq_right.mpr Subgroup.frattini_le_fittingSubgroup] at hc
      have hf1 : QuotientGroup.mk' F f = 1 := (QuotientGroup.eq_one_iff f).mpr hf
      have hq1 : QuotientGroup.mk' F (q ^ (p - 1)) = 1 := (QuotientGroup.eq_one_iff _).mpr hq_F
      have hfq_eq : QuotientGroup.mk' F ((f * q) ^ (p - 1)) = 1 := by
        rw [map_pow, map_mul, hf1, one_mul, ← map_pow, hq1]
      exact hF_le_CN ((QuotientGroup.eq_one_iff _).mp hfq_eq)
    have hCycN : IsCyclic N :=
      isCyclic_of_minimalNormal_scalar_action hN_min hd eN (hcomm_le_F.trans hF_le_CN) hpow_CN
    have : Group.IsSupersolvable (K ⧸ N) := hquot_sup N hN_min.ne_bot
    have : IsCyclic ↥(QuotientGroup.mk' N).ker :=
      (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).isCyclic.mpr hCycN
    exact Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' N)

/-- **Huppert's Frattini equivalence**: a finite group $G$ is supersolvable if and only if its
Frattini quotient $G / \Phi(G)$ is supersolvable. -/
theorem isSupersolvable_quotient_frattini_iff {G : Type*} [Group G] [Finite G] :
    Group.IsSupersolvable (G ⧸ frattini G) ↔ Group.IsSupersolvable G :=
  ⟨isSupersolvable_of_isSupersolvable_quotient_frattini, fun _ ↦ inferInstance⟩

/-- The class $\mathfrak{U}$ of supersolvable groups is saturated. -/
theorem isSaturated_supersolvableClass : IsSaturated supersolvableClass.{u} :=
  fun G _ _ hQ ↦ (supersolvableClass_apply G).mpr
    (isSupersolvable_of_isSupersolvable_quotient_frattini
      ((supersolvableClass_apply _).mp hQ))

/-- The class $\mathfrak{U}$ of supersolvable groups is a saturated formation. -/
theorem isSaturatedFormation_supersolvableClass : IsSaturatedFormation supersolvableClass.{u} :=
  ⟨isFormation_supersolvableClass, isSaturated_supersolvableClass⟩

/-- The bundled saturated formation $\mathfrak{U}$ of supersolvable groups in universe `u`. -/
@[expose] def supersolvableSaturatedFormation : SaturatedFormation.{u} :=
  ⟨supersolvableFormation, isSaturated_supersolvableClass⟩

@[simp] theorem coe_supersolvableSaturatedFormation :
    (supersolvableSaturatedFormation.{u} : GroupClass.{u}) = supersolvableClass.{u} := rfl

@[simp] theorem supersolvableSaturatedFormation_toFormation :
    supersolvableSaturatedFormation.{u}.toFormation = supersolvableFormation.{u} := rfl

/-- Inclusion of bundled saturated formations $\mathfrak{U} \le \mathfrak{S}$. -/
theorem supersolvableSaturatedFormation_le_solvableSaturatedFormation :
    supersolvableSaturatedFormation.{u} ≤ solvableSaturatedFormation.{u} :=
  supersolvableClass_le_solvableClass

end HuppertFrattiniTheorem

/-! ### 4. Prime-order normal subgroup extension theorem -/

section PrimeOrderNormalExtension

/-- **Prime-order normal subgroup extension theorem**: if $\mathfrak{C}$ is a finite saturated
formation containing all finite supersolvable groups, then for any finite group $G$ and normal
subgroup $N \trianglelefteq G$ of prime cardinality $p$ with $G / N \in \mathfrak{C}$, one has
$G \in \mathfrak{C}$. -/
theorem IsFiniteSaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le
    {ℭ : GroupClass.{u}} (hF : IsFiniteSaturatedFormation ℭ)
    (hSup : ∀ (H : Type u) [Group H] [Finite H], Group.IsSupersolvable H → ℭ H)
    {G : Type u} [Group G] [Finite G] {N : Subgroup G} [N.Normal] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card N = p) (hQ : ℭ (G ⧸ N)) : ℭ G := by
  by_cases hN_le : N ≤ frattini G
  · exact hF.of_le_frattini hN_le hQ
  have : Fact p.Prime := ⟨hp⟩; have hN_cyc : IsCyclic N := isCyclic_of_prime_card hcard
  have : IsMulCommutative N := inferInstance
  have hN_min : PaperLib.Subgroup.IsMinimalNormal N := by
    refine ⟨‹N.Normal›, mt Subgroup.card_eq_one.mpr (hcard ▸ hp.ne_one), fun K _ hKN ↦ ?_⟩
    rcases (Nat.dvd_prime hp).mp (hcard ▸ Subgroup.card_dvd_of_le hKN) with hc1 | hcp
    · exact Or.inl (Subgroup.card_eq_one.mp hc1)
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge hKN (hcard ▸ hcp.ge))
  obtain ⟨M, _, hcomp⟩ :=
    (PaperLib.Subgroup.IsMinimalNormal.exists_isCoatom_and_isComplement'_iff_not_le_frattini
      hN_min).mpr hN_le
  let C : Subgroup G := Subgroup.centralizer (N : Set G)
  have hC_norm : C.Normal := ⟨fun c hc g ↦ Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
    have hn' : g⁻¹ * n * g ∈ N := by simpa [mul_assoc] using ‹N.Normal›.conj_mem n hn g⁻¹
    have hcn := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * n * g) hn'
    calc n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [hcn]
      _ = (g * c * g⁻¹) * n := by group⟩
  let D : Subgroup G := M ⊓ C
  have hmul_NM : (N : Set G) * (M : Set G) = Set.univ := by
    rw [← Subgroup.normal_mul, hcomp.sup_eq_top, Subgroup.coe_top]
  have hD_norm : D.Normal := ⟨fun x hx g ↦ by
    obtain ⟨n, hn, m, hm, rfl⟩ := Set.mem_mul.mp (hmul_NM ▸ Set.mem_univ g)
    have hmx : m * x * m⁻¹ ∈ D :=
      ⟨M.mul_mem (M.mul_mem hm hx.1) (M.inv_mem hm), hC_norm.conj_mem x hx.2 m⟩
    have hn_comm := Subgroup.mem_centralizer_iff.mp hmx.2 n hn
    have heq : (n * m) * x * (n * m)⁻¹ = m * x * m⁻¹ := by
      calc (n * m) * x * (n * m)⁻¹ = n * (m * x * m⁻¹) * n⁻¹ := by group
        _ = (m * x * m⁻¹) * n * n⁻¹ := by rw [hn_comm]
        _ = m * x * m⁻¹ := by group
    exact heq ▸ hmx⟩
  have hND_bot : N ⊓ D = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left N inf_le_left).trans (disjoint_iff.mp hcomp.disjoint).le)
  let π_D := QuotientGroup.mk' D; let Nbar : Subgroup (G ⧸ D) := N.map π_D
  have : Nbar.Normal := Subgroup.Normal.map inferInstance π_D (QuotientGroup.mk'_surjective D)
  have hNbar_cyc : IsCyclic Nbar := isCyclic_of_surjective _ (π_D.subgroupMap_surjective N)
  let ρ : M →* MulAut N := (MulAut.conjNormal).comp M.subtype
  have hρ_ker : ρ.ker = D.subgroupOf M := by
    ext ⟨m, hm⟩
    simp only [MonoidHom.mem_ker, D, Subgroup.mem_subgroupOf, Subgroup.mem_inf, hm, true_and, C,
      Subgroup.mem_centralizer_iff]
    refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
    · have h1 : ((ρ ⟨m, hm⟩) ⟨n, hn⟩ : G) = n := by rw [h]; rfl
      exact eq_comm.mp (mul_inv_eq_iff_eq_mul.mp h1)
    · ext ⟨n, hn⟩; exact mul_inv_eq_iff_eq_mul.mpr (h n hn).symm
  let eAut : MulAut N ≃* (ZMod p)ˣ :=
    (IsCyclic.mulAutMulEquiv N).trans (Units.mapEquiv (ZMod.ringEquivCongr hcard).toMulEquiv)
  have : IsCyclic (MulAut N) := eAut.isCyclic.mpr inferInstance
  have : (D.subgroupOf M).Normal := Subgroup.normal_subgroupOf
  let ιM : (M ⧸ D.subgroupOf M) →* MulAut N :=
    (QuotientGroup.kerLift ρ).comp (QuotientGroup.quotientMulEquivOfEq hρ_ker.symm).toMonoidHom
  have : IsCyclic (M ⧸ D.subgroupOf M) :=
    isCyclic_of_injective ιM ((QuotientGroup.kerLift_injective ρ).comp
      (QuotientGroup.quotientMulEquivOfEq hρ_ker.symm).injective)
  let θ₀ : M →* (G ⧸ D) ⧸ Nbar := (QuotientGroup.mk' Nbar).comp (π_D.comp M.subtype)
  have hD_ker : D.subgroupOf M ≤ θ₀.ker := fun m hm ↦ by
    have hm1 : π_D (m : G) = 1 := (QuotientGroup.eq_one_iff (m : G)).mpr hm
    change QuotientGroup.mk' Nbar (π_D (m : G)) = 1; rw [hm1, map_one]
  let θ : (M ⧸ D.subgroupOf M) →* (G ⧸ D) ⧸ Nbar := QuotientGroup.lift (D.subgroupOf M) θ₀ hD_ker
  have hθ_surj : Function.Surjective θ := fun z ↦ by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective Nbar z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D q
    obtain ⟨n, hn, m, hm, rfl⟩ := Set.mem_mul.mp (hmul_NM ▸ Set.mem_univ g)
    have hn1 : QuotientGroup.mk' Nbar (π_D n) = 1 :=
      (QuotientGroup.eq_one_iff (π_D n)).mpr (Subgroup.mem_map_of_mem π_D hn)
    refine ⟨QuotientGroup.mk ⟨m, hm⟩, ?_⟩
    change QuotientGroup.mk' Nbar (π_D m) = QuotientGroup.mk' Nbar (π_D (n * m))
    rw [map_mul, map_mul, hn1, one_mul]
  have : IsCyclic ((G ⧸ D) ⧸ Nbar) := isCyclic_of_surjective θ hθ_surj
  have : IsCyclic ↥(QuotientGroup.mk' Nbar).ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' Nbar)).isCyclic.mpr hNbar_cyc
  have : Group.IsSupersolvable (G ⧸ D) :=
    Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' Nbar)
  exact hF.isFiniteFormation.of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hND_bot).trans QuotientGroup.quotientBot)
    (hF.isFiniteFormation.subdirect G N D hQ (hSup (G ⧸ D) inferInstance))

/-- Specialization of `mem_of_normal_prime_card_of_supersolvable_le` to `IsSaturatedFormation`. -/
theorem IsSaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le
    {ℭ : GroupClass.{u}} (hF : IsSaturatedFormation ℭ)
    (hSup : ∀ (H : Type u) [Group H] [Finite H], Group.IsSupersolvable H → ℭ H)
    {G : Type u} [Group G] [Finite G] {N : Subgroup G} [N.Normal] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card N = p) (hQ : ℭ (G ⧸ N)) : ℭ G :=
  hF.isFiniteSaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le hSup hp hcard hQ

/-- Specialization of `mem_of_normal_prime_card_of_supersolvable_le` to a bundled
`SaturatedFormation` containing `supersolvableSaturatedFormation`. -/
theorem SaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le
    (F : SaturatedFormation.{u}) (hle : supersolvableSaturatedFormation.{u} ≤ F)
    {G : Type u} [Group G] [Finite G] {N : Subgroup G} [N.Normal] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card N = p) (hQ : (F : GroupClass.{u}) (G ⧸ N)) :
    (F : GroupClass.{u}) G :=
  F.toFiniteSaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le
    (fun H _ _ hH ↦ hle H _ ((supersolvableClass_apply H).mpr hH)) hp hcard hQ

end PrimeOrderNormalExtension

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses on $Q_8$, $S_3$, and $A_4$ -/

section ConcreteWitnesses

/-- **Active Frattini witness on `QuaternionGroup 2` ($Q_8$)**: $Q_8$ is nontrivial with
nontrivial Frattini subgroup $\Phi(Q_8) = Z(Q_8) \neq \bot$, its Frattini quotient is supersolvable,
and $Q_8$ belongs to `supersolvableSaturatedFormation`. -/
theorem witness_supersolvableSaturatedFormation_quaternionGroup_two :
    Nontrivial (QuaternionGroup 2) ∧ frattini (QuaternionGroup 2) ≠ ⊥ ∧
      Group.IsSupersolvable (QuaternionGroup 2 ⧸ frattini (QuaternionGroup 2)) ∧
      (supersolvableSaturatedFormation : GroupClass) (QuaternionGroup 2) :=
  ⟨⟨1, QuaternionGroup.xa 0, by decide⟩,
    PaperLib.Subgroup.frattini_quaternionGroup_two_eq_center ▸
      PaperLib.Subgroup.center_quaternionGroup_two_ne_bot,
    inferInstance, (supersolvableClass_apply (QuaternionGroup 2)).mpr inferInstance⟩

/-- **Active prime-order complementation witness on `Equiv.Perm (Fin 3)` ($S_3$)**: $S_3$ is
nontrivial and non-nilpotent, its minimal normal subgroup $A_3$ has prime cardinality $3$ and is
not contained in $\Phi(S_3)$, $S_3 / A_3 \in \mathfrak{U}$, and $S_3$ belongs to
`supersolvableSaturatedFormation`. -/
theorem witness_supersolvableSaturatedFormation_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
      Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      ¬ (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) ≤
          frattini (Equiv.Perm (Fin 3)) ∧
      (supersolvableSaturatedFormation : GroupClass)
          (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) ∧
      (supersolvableSaturatedFormation : GroupClass) (Equiv.Perm (Fin 3)) := by
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 3)
    rw [Nat.card_perm, Nat.card_fin] at h2; change 2 * _ = 6 at h2; omega
  have hQ : (supersolvableSaturatedFormation : GroupClass)
      (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    (supersolvableClass_apply _).mpr inferInstance
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩,
    Equiv.Perm.isSupersolvable_and_not_isNilpotent_fin_three.2, hcardA3,
    PaperLib.Subgroup.not_alternatingGroup_fin_three_le_frattini, hQ,
    supersolvableSaturatedFormation.mem_of_normal_prime_card_of_supersolvable_le le_rfl
      Nat.prime_three hcardA3 hQ⟩

/-- **Separation and prime-cardinality sharpness witness on `alternatingGroup (Fin 4)` ($A_4$)**:
$A_4$ is nontrivial and belongs to `solvableSaturatedFormation`, and admits a normal subgroup
(the Klein four-subgroup $V_4$) of prime-power cardinality $4$ with supersolvable quotient
$A_4 / V_4$, yet $A_4 \notin \mathfrak{U}$ and $A_4 / \Phi(A_4)$ is not supersolvable. -/
theorem witness_solvable_not_supersolvable_alternatingGroup_fin_four :
    Nontrivial (alternatingGroup (Fin 4)) ∧
      (solvableSaturatedFormation : GroupClass) (alternatingGroup (Fin 4)) ∧
      (∃ (N : Subgroup (alternatingGroup (Fin 4))) (_ : N.Normal), Nat.card N = 4 ∧
        (supersolvableSaturatedFormation : GroupClass) (alternatingGroup (Fin 4) ⧸ N)) ∧
      ¬ (supersolvableSaturatedFormation : GroupClass) (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsSupersolvable
          (alternatingGroup (Fin 4) ⧸ frattini (alternatingGroup (Fin 4))) := by
  let V4 := alternatingGroup.kleinFour (Fin 4)
  have hV4_norm : V4.Normal := alternatingGroup.normal_kleinFour (by simp)
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  have hcardV4 : Nat.card ↥V4 = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hcardQ : Nat.card (alternatingGroup (Fin 4) ⧸ V4) = 3 := by
    have hm := V4.card_mul_index
    rw [hcardV4, hcardA4, Subgroup.index_eq_card] at hm; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (alternatingGroup (Fin 4) ⧸ V4) := isCyclic_of_prime_card hcardQ
  exact ⟨inferInstance, (solvableClass_apply _).mpr inferInstance,
    ⟨V4, hV4_norm, hcardV4, (supersolvableClass_apply _).mpr inferInstance⟩,
    fun hU ↦ alternatingGroup.not_isSupersolvable_fin_four ((supersolvableClass_apply _).mp hU),
    fun hQ ↦ alternatingGroup.not_isSupersolvable_fin_four
      (isSupersolvable_of_isSupersolvable_quotient_frattini hQ)⟩

end ConcreteWitnesses

end Group

end
