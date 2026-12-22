module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Commuting Double Actions, Topological Descent, and Double-Coset Bridge

This module develops commuting left group actions, their iterated and joint orbit quotients,
topological descent, and the bridge to double cosets on canonical `Mathlib` carriers:

1. **Commuting double actions and topological descent**: for commuting left actions of `G` and `H`
   on `X` (`[SMulCommClass G H X]`), the descended `H`-action on `orbitRel.Quotient G X`, the joint
   double-orbit quotient `MulAction.DoubleOrbitQuotient G H X`, and bijections and quotient-topology
   homeomorphisms $(X / G) / H \simeq X / (G \times H) \simeq (X / H) / G$ with zero continuity
   hypotheses on the group actions.
2. **Double-coset bridge**: left $H$-translation and right-inverse $K$-translation
   ($k \star x = x k^{-1}$) into `DoubleCoset.Quotient (H : Set Γ) K`, together with the companion
   `K.op` identification and the canonical bijection
   `orbitRel.Quotient H (Γ ⧸ K) ≃ DoubleCoset.Quotient (H : Set Γ) K`.

## Main declarations

- `MulAction.instMulActionOrbitRelQuotient`, `MulAction.smul_orbitRelQuotient_mk`,
  `MulAction.doubleOrbitRel`, `MulAction.doubleOrbitRel_iff`, `MulAction.doubleOrbitRel_iff_symm`,
  `MulAction.DoubleOrbitQuotient`, `MulAction.iteratedOrbitEquivDoubleOrbit`,
  `MulAction.iteratedOrbitRightEquivDoubleOrbit`, `MulAction.iteratedOrbitComm`,
  `MulAction.iteratedOrbitHomeomorphDoubleOrbit`,
  `MulAction.iteratedOrbitRightHomeomorphDoubleOrbit`, `MulAction.iteratedOrbitHomeomorphComm`.
- `MulAction.subgroupRightInvMulAction`, `MulAction.subgroupRightInvSMulCommClass`,
  `MulAction.subgroupRightInvOrbitEquivQuotient`, `MulAction.doubleOrbitRightInvEquivDoubleCoset`,
  `MulAction.doubleOrbitOpEquivDoubleCoset`, `MulAction.orbitQuotientGroupEquivDoubleCoset`.
-/

public section

open Topology

namespace MulAction

/-! ### Commuting double actions, topological descent, and double-coset bridge -/

section DoubleOrbit

/-- When the left actions of `G` and `H` on `X` commute (`[SMulCommClass G H X]`), `H` acts on
`orbitRel.Quotient G X` by translating representatives: `h • ⟦x⟧ = ⟦h • x⟧`. -/
instance instMulActionOrbitRelQuotient {G H X : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] :
    MulAction H (orbitRel.Quotient G X) where
  smul h := Quotient.map' (h • ·) fun a b ⟨g, hg⟩ ↦
    ⟨g, by dsimp at hg ⊢; rw [← hg, smul_comm g h b]⟩
  one_smul q := Quotient.inductionOn q fun x ↦ congrArg Quotient.mk'' (one_smul H x)
  mul_smul h₁ h₂ q :=
    Quotient.inductionOn q fun x ↦ congrArg Quotient.mk'' (mul_smul h₁ h₂ x)

/-- Evaluating the descended `H`-action on a `G`-orbit representative class `⟦x⟧`. -/
@[simp]
theorem smul_orbitRelQuotient_mk {G H X : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] (h : H) (x : X) :
    h • (Quotient.mk (orbitRel G X) x) = Quotient.mk (orbitRel G X) (h • x) :=
  (rfl)

/-- The joint double-orbit equivalence relation on `X` induced by commuting left actions of `G` and
`H`: `x` and `y` are related iff `y = g • (h • x)` (equivalently `x = g • (h • y)`) for some
`g : G` and `h : H`. -/
@[instance_reducible]
def doubleOrbitRel (G H X : Type*) [Group G] [Group H] [MulAction G X] [MulAction H X]
    [SMulCommClass G H X] : Setoid X where
  r x y := ∃ g : G, ∃ h : H, g • h • y = x
  iseqv := {
    refl x := ⟨1, 1, by simp⟩
    symm := fun ⟨g, h, hxy⟩ ↦ ⟨g⁻¹, h⁻¹, by
      rw [← hxy, ← smul_comm g h⁻¹ (h • _), inv_smul_smul, inv_smul_smul]⟩
    trans := fun ⟨g₁, h₁, hxy⟩ ⟨g₂, h₂, hyz⟩ ↦ ⟨g₁ * g₂, h₁ * h₂, by
      rw [mul_smul, mul_smul, smul_comm g₂ h₁ (h₂ • _), hyz, hxy]⟩
  }

/-- Symmetric representative formula for `MulAction.doubleOrbitRel`, matching `MulAction.orbitRel`
convention (`∃ g h, g • h • y = x`). -/
theorem doubleOrbitRel_iff_symm {G H X : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] {x y : X} :
    doubleOrbitRel G H X x y ↔ ∃ g : G, ∃ h : H, g • h • y = x :=
  Iff.rfl

/-- Forward representative formula for `MulAction.doubleOrbitRel`: `doubleOrbitRel G H X x y` holds
if and only if `∃ g : G, ∃ h : H, g • h • x = y`. -/
theorem doubleOrbitRel_iff {G H X : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] {x y : X} :
    doubleOrbitRel G H X x y ↔ ∃ g : G, ∃ h : H, g • h • x = y :=
  ⟨fun hxy ↦ (doubleOrbitRel G H X).symm' hxy, fun hyx ↦ (doubleOrbitRel G H X).symm' hyx⟩

/-- The joint double-orbit quotient `X / (G × H)` of `X` by `MulAction.doubleOrbitRel G H X`. -/
abbrev DoubleOrbitQuotient (G H X : Type*) [Group G] [Group H] [MulAction G X] [MulAction H X]
    [SMulCommClass G H X] : Type _ :=
  Quotient (doubleOrbitRel G H X)

section CommutingBijections

variable {G H X : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X] [SMulCommClass G H X]

/-- Canonical bijection `(X / G) / H ≃ X / (G × H)` sending `⟦⟦x⟧_G⟧_H` to
`⟦x⟧_{G × H}`. -/
def iteratedOrbitEquivDoubleOrbit :
    orbitRel.Quotient H (orbitRel.Quotient G X) ≃ DoubleOrbitQuotient G H X where
  toFun := Quotient.lift
    (Quotient.lift (Quotient.mk (doubleOrbitRel G H X)) fun a b ⟨g, hg⟩ ↦
      Quotient.sound ⟨g, 1, by simpa using hg⟩)
    fun q₁ q₂ ⟨h, hh⟩ ↦ by
      induction q₂ using Quotient.inductionOn with | h b =>
      subst hh
      exact Quotient.sound ⟨1, h, by simp⟩
  invFun := Quotient.lift
    (fun x ↦ Quotient.mk (orbitRel H _) (Quotient.mk (orbitRel G X) x))
    fun a b ⟨g, h, hgh⟩ ↦
      Quotient.sound ⟨h, Quotient.sound ⟨g⁻¹, by
        dsimp
        rw [← hgh, inv_smul_smul]⟩⟩
  left_inv q := Quotient.inductionOn q fun r ↦ Quotient.inductionOn r fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

/-- Forward evaluation of `iteratedOrbitEquivDoubleOrbit` on an iterated orbit class. -/
@[simp, grind =]
theorem iteratedOrbitEquivDoubleOrbit_mk (x : X) :
    iteratedOrbitEquivDoubleOrbit
        (Quotient.mk (orbitRel H (orbitRel.Quotient G X)) (Quotient.mk (orbitRel G X) x)) =
      Quotient.mk (doubleOrbitRel G H X) x :=
  (rfl)

/-- Inverse evaluation of `iteratedOrbitEquivDoubleOrbit` on a double-orbit class. -/
@[simp, grind =]
theorem iteratedOrbitEquivDoubleOrbit_symm_mk (x : X) :
    (iteratedOrbitEquivDoubleOrbit (G := G) (H := H) (X := X)).symm
        (Quotient.mk (doubleOrbitRel G H X) x) =
      Quotient.mk (orbitRel H (orbitRel.Quotient G X)) (Quotient.mk (orbitRel G X) x) :=
  (rfl)

/-- Symmetric right-hand bijection `(X / H) / G ≃ X / (G × H)` sending `⟦⟦x⟧_H⟧_G` to
`⟦x⟧_{G × H}`. -/
def iteratedOrbitRightEquivDoubleOrbit :
    @Equiv (@orbitRel.Quotient G (orbitRel.Quotient H X) _
      (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X)))
      (DoubleOrbitQuotient G H X) :=
  let _ : SMulCommClass H G X := SMulCommClass.symm G H X
  (iteratedOrbitEquivDoubleOrbit (G := H) (H := G) (X := X)).trans
    (Quotient.congrRight fun _ b ↦
      ⟨fun ⟨h, g, hhg⟩ ↦ ⟨g, h, by rw [smul_comm g h b, hhg]⟩,
        fun ⟨g, h, hgh⟩ ↦ ⟨h, g, by rw [← smul_comm g h b, hgh]⟩⟩)

/-- Forward evaluation of `iteratedOrbitRightEquivDoubleOrbit` on an iterated orbit class. -/
@[simp, grind =]
theorem iteratedOrbitRightEquivDoubleOrbit_mk (x : X) :
    iteratedOrbitRightEquivDoubleOrbit (G := G) (H := H) (X := X)
        (@Quotient.mk _ (@orbitRel G (orbitRel.Quotient H X) _
          (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X)))
          (Quotient.mk (orbitRel H X) x)) =
      Quotient.mk (doubleOrbitRel G H X) x :=
  (rfl)

/-- Inverse evaluation of `iteratedOrbitRightEquivDoubleOrbit` on a double-orbit class. -/
@[simp, grind =]
theorem iteratedOrbitRightEquivDoubleOrbit_symm_mk (x : X) :
    (iteratedOrbitRightEquivDoubleOrbit (G := G) (H := H) (X := X)).symm
        (Quotient.mk (doubleOrbitRel G H X) x) =
      @Quotient.mk _ (@orbitRel G (orbitRel.Quotient H X) _
        (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X)))
        (Quotient.mk (orbitRel H X) x) :=
  (rfl)

/-- Canonical symmetry bijection `(X / G) / H ≃ (X / H) / G` sending `⟦⟦x⟧_G⟧_H` to
`⟦⟦x⟧_H⟧_G`. -/
def iteratedOrbitComm :
    @Equiv (orbitRel.Quotient H (orbitRel.Quotient G X))
      (@orbitRel.Quotient G (orbitRel.Quotient H X) _
        (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X))) :=
  (iteratedOrbitEquivDoubleOrbit (G := G) (H := H) (X := X)).trans
    (iteratedOrbitRightEquivDoubleOrbit (G := G) (H := H) (X := X)).symm

/-- Forward evaluation of `iteratedOrbitComm` sends `[[x]_G]_H` to `[[x]_H]_G`. -/
@[simp, grind =]
theorem iteratedOrbitComm_mk (x : X) :
    iteratedOrbitComm (G := G) (H := H) (X := X)
        (Quotient.mk (orbitRel H (orbitRel.Quotient G X)) (Quotient.mk (orbitRel G X) x)) =
      @Quotient.mk _ (@orbitRel G (orbitRel.Quotient H X) _
        (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X)))
        (Quotient.mk (orbitRel H X) x) :=
  (rfl)

/-- Inverse evaluation of `iteratedOrbitComm` sends `[[x]_H]_G` to `[[x]_G]_H`. -/
@[simp, grind =]
theorem iteratedOrbitComm_symm_mk (x : X) :
    (iteratedOrbitComm (G := G) (H := H) (X := X)).symm
        (@Quotient.mk _ (@orbitRel G (orbitRel.Quotient H X) _
          (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X)))
          (Quotient.mk (orbitRel H X) x)) =
      Quotient.mk (orbitRel H (orbitRel.Quotient G X)) (Quotient.mk (orbitRel G X) x) :=
  (rfl)

/-- For any topological space `X`, equipping all orbit spaces with their quotient topologies
upgrades `MulAction.iteratedOrbitEquivDoubleOrbit` to a homeomorphism
`(X / G) / H ≃ₜ X / (G × H)` with zero continuity assumptions on the actions of `G` or `H`. -/
def iteratedOrbitHomeomorphDoubleOrbit [TopologicalSpace X] :
    orbitRel.Quotient H (orbitRel.Quotient G X) ≃ₜ DoubleOrbitQuotient G H X where
  toEquiv := iteratedOrbitEquivDoubleOrbit
  continuous_toFun := by
    have hq₁ : IsQuotientMap (Quotient.mk (orbitRel G X)) := isQuotientMap_quot_mk
    have hq₂ : IsQuotientMap (Quotient.mk (orbitRel H (orbitRel.Quotient G X))) :=
      isQuotientMap_quot_mk
    rw [(hq₂.comp hq₁).continuous_iff]
    exact continuous_quot_mk
  continuous_invFun := by
    have hq : IsQuotientMap (Quotient.mk (doubleOrbitRel G H X)) := isQuotientMap_quot_mk
    rw [hq.continuous_iff]
    exact continuous_quot_mk.comp continuous_quot_mk

/-- Underlying equivalence of `iteratedOrbitHomeomorphDoubleOrbit`. -/
@[simp]
theorem iteratedOrbitHomeomorphDoubleOrbit_toEquiv [TopologicalSpace X] :
    (iteratedOrbitHomeomorphDoubleOrbit (G := G) (H := H) (X := X)).toEquiv =
      iteratedOrbitEquivDoubleOrbit :=
  (rfl)

/-- Forward evaluation of `iteratedOrbitHomeomorphDoubleOrbit` on an iterated orbit class. -/
@[simp, grind =]
theorem iteratedOrbitHomeomorphDoubleOrbit_mk [TopologicalSpace X] (x : X) :
    iteratedOrbitHomeomorphDoubleOrbit
        (Quotient.mk (orbitRel H (orbitRel.Quotient G X)) (Quotient.mk (orbitRel G X) x)) =
      Quotient.mk (doubleOrbitRel G H X) x :=
  (rfl)

/-- Inverse evaluation of `iteratedOrbitHomeomorphDoubleOrbit` on a double-orbit class. -/
@[simp, grind =]
theorem iteratedOrbitHomeomorphDoubleOrbit_symm_mk [TopologicalSpace X] (x : X) :
    (iteratedOrbitHomeomorphDoubleOrbit (G := G) (H := H) (X := X)).symm
        (Quotient.mk (doubleOrbitRel G H X) x) =
      Quotient.mk (orbitRel H (orbitRel.Quotient G X)) (Quotient.mk (orbitRel G X) x) :=
  (rfl)

/-- Symmetric quotient-topology homeomorphism `(X / H) / G ≃ₜ X / (G × H)` with zero continuity
assumptions on the actions of `G` or `H`. -/
def iteratedOrbitRightHomeomorphDoubleOrbit [TopologicalSpace X] :
    @Homeomorph (@orbitRel.Quotient G (orbitRel.Quotient H X) _
      (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X)))
      (DoubleOrbitQuotient G H X) _ _ := by
  let _ : SMulCommClass H G X := SMulCommClass.symm G H X
  refine
    { toEquiv := iteratedOrbitRightEquivDoubleOrbit (G := G) (H := H) (X := X)
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have hq₁ : IsQuotientMap (Quotient.mk (orbitRel H X)) := isQuotientMap_quot_mk
    have hq₂ : IsQuotientMap (Quotient.mk (orbitRel G (orbitRel.Quotient H X))) :=
      isQuotientMap_quot_mk
    rw [(hq₂.comp hq₁).continuous_iff]
    exact continuous_quot_mk
  · have hq : IsQuotientMap (Quotient.mk (doubleOrbitRel G H X)) := isQuotientMap_quot_mk
    rw [hq.continuous_iff]
    exact continuous_quot_mk.comp continuous_quot_mk

/-- Underlying equivalence of `iteratedOrbitRightHomeomorphDoubleOrbit`. -/
@[simp]
theorem iteratedOrbitRightHomeomorphDoubleOrbit_toEquiv [TopologicalSpace X] :
    (iteratedOrbitRightHomeomorphDoubleOrbit (G := G) (H := H) (X := X)).toEquiv =
      iteratedOrbitRightEquivDoubleOrbit :=
  (rfl)

/-- Composite quotient-topology symmetry homeomorphism `(X / G) / H ≃ₜ (X / H) / G` requiring
zero continuity assumptions on the actions of `G` or `H`. -/
def iteratedOrbitHomeomorphComm [TopologicalSpace X] :
    @Homeomorph (orbitRel.Quotient H (orbitRel.Quotient G X))
      (@orbitRel.Quotient G (orbitRel.Quotient H X) _
        (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X))) _ _ :=
  (iteratedOrbitHomeomorphDoubleOrbit (G := G) (H := H) (X := X)).trans
    (iteratedOrbitRightHomeomorphDoubleOrbit (G := G) (H := H) (X := X)).symm

/-- Underlying equivalence of `iteratedOrbitHomeomorphComm` coincides with `iteratedOrbitComm`. -/
@[simp]
theorem iteratedOrbitHomeomorphComm_toEquiv [TopologicalSpace X] :
    (iteratedOrbitHomeomorphComm (G := G) (H := H) (X := X)).toEquiv =
      iteratedOrbitComm :=
  (rfl)

/-- Forward evaluation of `iteratedOrbitHomeomorphComm` sends `[[x]_G]_H` to `[[x]_H]_G`. -/
@[simp, grind =]
theorem iteratedOrbitHomeomorphComm_mk [TopologicalSpace X] (x : X) :
    iteratedOrbitHomeomorphComm (G := G) (H := H) (X := X)
        (Quotient.mk (orbitRel H (orbitRel.Quotient G X)) (Quotient.mk (orbitRel G X) x)) =
      @Quotient.mk _ (@orbitRel G (orbitRel.Quotient H X) _
        (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X)))
        (Quotient.mk (orbitRel H X) x) :=
  (rfl)

/-- Inverse evaluation of `iteratedOrbitHomeomorphComm` sends `[[x]_H]_G` to `[[x]_G]_H`. -/
@[simp, grind =]
theorem iteratedOrbitHomeomorphComm_symm_mk [TopologicalSpace X] (x : X) :
    (iteratedOrbitHomeomorphComm (G := G) (H := H) (X := X)).symm
        (@Quotient.mk _ (@orbitRel G (orbitRel.Quotient H X) _
          (@instMulActionOrbitRelQuotient H G X _ _ _ _ (SMulCommClass.symm G H X)))
          (Quotient.mk (orbitRel H X) x)) =
      Quotient.mk (orbitRel H (orbitRel.Quotient G X)) (Quotient.mk (orbitRel G X) x) :=
  (rfl)

end CommutingBijections

section DoubleCosetBridge

variable {Γ : Type*} [Group Γ]

/-- The right-inverse translation action `k ⋆ x := x * (k : Γ)⁻¹` of `K : Subgroup Γ` on
`Γ`, pulled back from `MulOpposite` via `k ↦ MulOpposite.op (k : Γ)⁻¹`. Kept opt-in
(`@[instance_reducible] def`) so as not to conflict with the default left-multiplication action of
`K` on `Γ`. -/
@[instance_reducible]
def subgroupRightInvMulAction (K : Subgroup Γ) : MulAction K Γ :=
  MulAction.compHom Γ
    { toFun := fun k ↦ MulOpposite.op (k : Γ)⁻¹
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [MulOpposite.op_mul] }

/-- Evaluation of `MulAction.subgroupRightInvMulAction`: `k ⋆ x = x * (k : Γ)⁻¹`. -/
theorem subgroupRightInvMulAction_smul (K : Subgroup Γ) (k : K) (x : Γ) :
    @SMul.smul K Γ (subgroupRightInvMulAction K).toSMul k x = x * (k : Γ)⁻¹ :=
  (rfl)

/-- Left translation by `H : Subgroup Γ` commutes with right-inverse translation by
`K : Subgroup Γ` on `Γ`. -/
theorem subgroupRightInvSMulCommClass (H K : Subgroup Γ) :
    @SMulCommClass H K Γ _ (subgroupRightInvMulAction K).toSMul :=
  let _ := subgroupRightInvMulAction K
  { smul_comm := fun h k x ↦ by
      change (h : Γ) * (x * (k : Γ)⁻¹) = ((h : Γ) * x) * (k : Γ)⁻¹
      exact (mul_assoc _ _ _).symm }

/-- Under `MulAction.subgroupRightInvMulAction K`, the orbit quotient `Γ / K` identifies
canonically with the left-coset space `Γ ⧸ K` via `⟦x⟧ ↦ (x : Γ ⧸ K)`. -/
def subgroupRightInvOrbitEquivQuotient (K : Subgroup Γ) :
    @orbitRel.Quotient K Γ _ (subgroupRightInvMulAction K) ≃ Γ ⧸ K :=
  let _ := subgroupRightInvMulAction K
  Quotient.congrRight fun a b ↦ by
    rw [orbitRel_apply, mem_orbit_iff, QuotientGroup.leftRel_apply]
    constructor
    · rintro ⟨k, hk⟩
      change b * (k : Γ)⁻¹ = a at hk
      subst hk
      simp [k.property]
    · intro hab
      refine ⟨⟨a⁻¹ * b, hab⟩, ?_⟩
      change b * (a⁻¹ * b)⁻¹ = a
      simp

/-- Forward evaluation of `subgroupRightInvOrbitEquivQuotient K` sends an orbit class to
`x K`. -/
@[simp, grind =]
theorem subgroupRightInvOrbitEquivQuotient_mk (K : Subgroup Γ) (x : Γ) :
    subgroupRightInvOrbitEquivQuotient K
        (@Quotient.mk _ (@orbitRel K Γ _ (subgroupRightInvMulAction K)) x) =
      (x : Γ ⧸ K) :=
  (rfl)

/-- Inverse evaluation of `subgroupRightInvOrbitEquivQuotient K` sends `x K` to the
orbit class of `x`. -/
@[simp, grind =]
theorem subgroupRightInvOrbitEquivQuotient_symm_mk (K : Subgroup Γ) (x : Γ) :
    (subgroupRightInvOrbitEquivQuotient K).symm (x : Γ ⧸ K) =
      @Quotient.mk _ (@orbitRel K Γ _ (subgroupRightInvMulAction K)) x :=
  (rfl)

/-- Canonical bijection identifying the double-orbit quotient of `Γ` under left `H`-translation and
right-inverse `K`-translation (`MulAction.subgroupRightInvMulAction K`) with the double-coset space
`DoubleCoset.Quotient (H : Set Γ) K` via `⟦x⟧ ↦ DoubleCoset.mk H K x`. -/
def doubleOrbitRightInvEquivDoubleCoset (H K : Subgroup Γ) :
    @DoubleOrbitQuotient H K Γ _ _ _ (subgroupRightInvMulAction K)
      (subgroupRightInvSMulCommClass H K) ≃
      DoubleCoset.Quotient (H : Set Γ) K :=
  let _ := subgroupRightInvMulAction K
  let _ := subgroupRightInvSMulCommClass H K
  Quotient.congrRight fun a b ↦ by
    change (∃ h : H, ∃ k : K, (h : Γ) * (b * (k : Γ)⁻¹) = a) ↔ DoubleCoset.setoid H K a b
    rw [DoubleCoset.rel_iff]
    constructor
    · rintro ⟨h, k, rfl⟩
      refine ⟨(h : Γ)⁻¹, H.inv_mem h.property, (k : Γ), k.property, ?_⟩
      simp [mul_assoc]
    · rintro ⟨h, hh, k, hk, rfl⟩
      refine ⟨⟨h⁻¹, H.inv_mem hh⟩, ⟨k, hk⟩, ?_⟩
      simp [mul_assoc]

/-- Forward evaluation of `doubleOrbitRightInvEquivDoubleCoset H K` sends a double-orbit
class to `H x K`. -/
@[simp, grind =]
theorem doubleOrbitRightInvEquivDoubleCoset_mk (H K : Subgroup Γ) (x : Γ) :
    doubleOrbitRightInvEquivDoubleCoset H K
        (@Quotient.mk _ (@doubleOrbitRel H K Γ _ _ _ (subgroupRightInvMulAction K)
          (subgroupRightInvSMulCommClass H K)) x) =
      DoubleCoset.mk H K x :=
  (rfl)

/-- Inverse evaluation of `doubleOrbitRightInvEquivDoubleCoset H K` sends `H x K` to its
double-orbit class. -/
@[simp, grind =]
theorem doubleOrbitRightInvEquivDoubleCoset_symm_mk (H K : Subgroup Γ) (x : Γ) :
    (doubleOrbitRightInvEquivDoubleCoset H K).symm (DoubleCoset.mk H K x) =
      @Quotient.mk _ (@doubleOrbitRel H K Γ _ _ _ (subgroupRightInvMulAction K)
        (subgroupRightInvSMulCommClass H K)) x :=
  (rfl)

/-- Companion bijection using Mathlib's global `K.op` action on `Γ` (where
`orbitRel.Quotient K.op Γ` is definitionally `Γ ⧸ K`), identifying
`DoubleOrbitQuotient H K.op Γ ≃ DoubleCoset.Quotient (H : Set Γ) K` via
`⟦x⟧ ↦ DoubleCoset.mk H K x`. -/
def doubleOrbitOpEquivDoubleCoset (H K : Subgroup Γ) :
    DoubleOrbitQuotient H K.op Γ ≃ DoubleCoset.Quotient (H : Set Γ) K :=
  Quotient.congrRight fun a b ↦ by
    change (∃ h : H, ∃ k : K.op, (h : Γ) * (b * MulOpposite.unop (k : Γᵐᵒᵖ)) = a) ↔
      DoubleCoset.setoid H K a b
    rw [DoubleCoset.rel_iff]
    constructor
    · rintro ⟨h, k, rfl⟩
      refine ⟨(h : Γ)⁻¹, H.inv_mem h.property, (MulOpposite.unop (k : Γᵐᵒᵖ))⁻¹,
        K.inv_mem (K.mem_op.mp k.property), ?_⟩
      simp [mul_assoc]
    · rintro ⟨h, hh, k, hk, rfl⟩
      refine ⟨⟨h⁻¹, H.inv_mem hh⟩,
        ⟨MulOpposite.op k⁻¹, K.mem_op.mpr (K.inv_mem hk)⟩, ?_⟩
      simp [mul_assoc]

/-- Forward evaluation of `doubleOrbitOpEquivDoubleCoset H K` sends a double-orbit class to
`H x K`. -/
@[simp, grind =]
theorem doubleOrbitOpEquivDoubleCoset_mk (H K : Subgroup Γ) (x : Γ) :
    doubleOrbitOpEquivDoubleCoset H K (Quotient.mk (doubleOrbitRel H K.op Γ) x) =
      DoubleCoset.mk H K x :=
  (rfl)

/-- Inverse evaluation of `doubleOrbitOpEquivDoubleCoset H K` sends `H x K` to its
double-orbit class. -/
@[simp, grind =]
theorem doubleOrbitOpEquivDoubleCoset_symm_mk (H K : Subgroup Γ) (x : Γ) :
    (doubleOrbitOpEquivDoubleCoset H K).symm (DoubleCoset.mk H K x) =
      Quotient.mk (doubleOrbitRel H K.op Γ) x :=
  (rfl)

/-- Canonical bijection identifying the `H`-orbit quotient of `Γ ⧸ K` with the double-coset space
`DoubleCoset.Quotient (H : Set Γ) K` via `⟦(x : Γ ⧸ K)⟧ ↦ DoubleCoset.mk H K x`. -/
def orbitQuotientGroupEquivDoubleCoset (H K : Subgroup Γ) :
    orbitRel.Quotient H (Γ ⧸ K) ≃ DoubleCoset.Quotient (H : Set Γ) K :=
  (iteratedOrbitRightEquivDoubleOrbit (G := H) (H := K.op) (X := Γ)).trans
    (doubleOrbitOpEquivDoubleCoset H K)

/-- Forward evaluation of `orbitQuotientGroupEquivDoubleCoset H K` sends `[x K]_H` to `H x K`. -/
@[simp, grind =]
theorem orbitQuotientGroupEquivDoubleCoset_mk (H K : Subgroup Γ) (x : Γ) :
    orbitQuotientGroupEquivDoubleCoset H K
        (Quotient.mk (orbitRel H (Γ ⧸ K)) (x : Γ ⧸ K)) =
      DoubleCoset.mk H K x :=
  (rfl)

/-- Inverse evaluation of `orbitQuotientGroupEquivDoubleCoset H K` sends `H x K` to `[x K]_H`. -/
@[simp, grind =]
theorem orbitQuotientGroupEquivDoubleCoset_symm_mk (H K : Subgroup Γ) (x : Γ) :
    (orbitQuotientGroupEquivDoubleCoset H K).symm (DoubleCoset.mk H K x) =
      Quotient.mk (orbitRel H (Γ ⧸ K)) (x : Γ ⧸ K) :=
  (rfl)

end DoubleCosetBridge

end DoubleOrbit

end MulAction
