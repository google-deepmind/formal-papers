module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Normalized Crossed $2$-Cocycles and Surface Holonomy Pairings

This module develops Turaev's curried normalized crossed $2$-cocycles $\theta : G \to G \to A$ for
Homotopy Quantum Field Theory (HQFT), bridges $K^\times$-valued normalized $2$-cocycles with
normalized factor sets (`TauCeti.IsFactorSet`), establishes their pointwise abelian group structure
and conjugation-invariant $2$-coboundaries, provides concrete nontrivial $C_3$ and non-abelian
$S_3$ witnesses, and defines surface handle commutator holonomies
(`PaperLib.groupCohomology.totalCommutatorHolonomy`) and accumulated surface $2$-cocycle pairings
(`PaperLib.groupCohomology.surfaceCocyclePairing`) together with their concatenation laws.

## Main definitions

* `PaperLib.groupCohomology.IsConjInvariantTwoCochain`,
  `PaperLib.groupCohomology.IsCrossedCommTwoCochain`,
  `PaperLib.groupCohomology.IsNormalizedTwoCocycle`,
  `PaperLib.groupCohomology.IsNormalizedCrossedCocycle`:
  diagonal conjugation invariance, crossed commutativity, normalized multiplicative $2$-cocycles,
  and normalized crossed $2$-cocycles on curried $2$-cochains $\theta : G \to G \to A$.
* `PaperLib.groupCohomology.normalizedTwoCocycleSubgroup`,
  `PaperLib.groupCohomology.normalizedCrossedCocycleSubgroup`,
  `PaperLib.groupCohomology.twoCoboundary`:
  pointwise subgroups of normalized (crossed) $2$-cocycles and $2$-coboundaries of $1$-cochains.
* `PaperLib.groupCohomology.cyclicThreeCochain`,
  `PaperLib.groupCohomology.cyclicThreeCrossedCocycle`:
  concrete non-constant normalized crossed $2$-cocycle on $C_3$.
* `PaperLib.groupCohomology.cohomologicalHandleFactor`,
  `PaperLib.groupCohomology.totalCommutatorHolonomy`,
  `PaperLib.groupCohomology.surfaceCocyclePairing`:
  single-handle cocycle factors, total surface commutator holonomy, and accumulated $2$-cocycle
  evaluation along handle holonomy lists.

## Main results

* `PaperLib.groupCohomology.instIsFactorSetOfIsNormalizedTwoCocycle`,
  `PaperLib.groupCohomology.isNormalizedTwoCocycle_iff_isFactorSet`,
  `PaperLib.groupCohomology.isNormalizedCrossedCocycle_iff_isFactorSet`:
  one-way typeclass instance and exact equivalences bridging `IsNormalizedTwoCocycle` and
  `IsNormalizedCrossedCocycle` with `TauCeti.IsFactorSet`.
* `PaperLib.groupCohomology.isNormalizedTwoCocycle_twoCoboundary`,
  `PaperLib.groupCohomology.isNormalizedCrossedCocycle_twoCoboundary`:
  $2$-coboundaries of normalized (conjugation-invariant) $1$-cochains are normalized (crossed)
  $2$-cocycles.
* `PaperLib.groupCohomology.exists_nontrivial_isNormalizedCrossedCocycle`,
  `PaperLib.groupCohomology.exists_not_isNormalizedTwoCocycle`,
  `PaperLib.groupCohomology.exists_not_isNormalizedCrossedCocycle`,
  `PaperLib.groupCohomology.exists_not_isConjInvariantTwoCochain`,
  `PaperLib.groupCohomology.exists_not_isCrossedCommTwoCochain`:
  nontrivial $C_3$ crossed $2$-cocycle and separating non-tautology witnesses on $C_3$ and $S_3$.
* `PaperLib.groupCohomology.surfaceCocyclePairing_append`,
  `PaperLib.groupCohomology.surfaceCocyclePairing_append_of_isFactorSet`:
  twisted concatenation laws for surface $2$-cocycle pairings.

## References

* V. Turaev, *Homotopy Quantum Field Theory*, EMS Tracts in Mathematics, vol. 10, European
  Mathematical Society, 2010, DOI: `10.4171/086`.
* V. Turaev, *Homotopy field theory in dimension 2 and group-algebras*, arXiv:math/9910010 (1999).
* R. Dijkgraaf and E. Witten, *Topological gauge theories and group cohomology*, Comm. Math. Phys.
  129 (1990), no. 2, 393–429, DOI: `10.1007/BF02096988`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  DOI: `10.1017/CBO9781139644136`.
* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.groupCohomology

section CrossedCocycles

/-- Diagonal conjugation invariance of a curried $2$-cochain $\theta : G \to G \to A$ on a group
$G$: $\theta(\beta\alpha\beta^{-1}, \beta\gamma\beta^{-1}) = \theta(\alpha, \gamma)$ for all
$\beta, \alpha, \gamma \in G$. -/
class IsConjInvariantTwoCochain {G A : Type*} [Group G] (θ : G → G → A) : Prop where
  /-- Diagonal conjugation by $\beta \in G$ leaves $\theta$ invariant. -/
  conj_eq : ∀ β α γ : G, θ (β * α * β⁻¹) (β * γ * β⁻¹) = θ α γ

/-- Pointwise characterization of `IsConjInvariantTwoCochain`. -/
@[grind =]
theorem isConjInvariantTwoCochain_iff {G A : Type*} [Group G] (θ : G → G → A) :
    IsConjInvariantTwoCochain θ ↔
      ∀ β α γ : G, θ (β * α * β⁻¹) (β * γ * β⁻¹) = θ α γ :=
  ⟨fun h ↦ h.conj_eq, fun h ↦ ⟨h⟩⟩

/-- Turaev's crossed commutativity condition on a curried $2$-cochain $\theta : G \to G \to A$:
$\theta(\beta\alpha\beta^{-1}, \beta) = \theta(\beta, \alpha)$ for all $\alpha, \beta \in G$. -/
class IsCrossedCommTwoCochain {G A : Type*} [Group G] (θ : G → G → A) : Prop where
  /-- Crossed commutativity $\theta(\beta\alpha\beta^{-1}, \beta) = \theta(\beta, \alpha)$. -/
  crossed_comm : ∀ α β : G, θ (β * α * β⁻¹) β = θ β α

/-- Pointwise characterization of `IsCrossedCommTwoCochain`. -/
@[grind =]
theorem isCrossedCommTwoCochain_iff {G A : Type*} [Group G] (θ : G → G → A) :
    IsCrossedCommTwoCochain θ ↔
      ∀ α β : G, θ (β * α * β⁻¹) β = θ β α :=
  ⟨fun h ↦ h.crossed_comm, fun h ↦ ⟨h⟩⟩

/-- On commuting group elements ($\beta\alpha = \alpha\beta$), any $2$-cochain satisfying
`IsCrossedCommTwoCochain` is symmetric: $\theta(\alpha, \beta) = \theta(\beta, \alpha)$. -/
theorem IsCrossedCommTwoCochain.comm_of_mul_comm {G A : Type*} [Group G] {θ : G → G → A}
    [h : IsCrossedCommTwoCochain θ] {α β : G} (hcomm : β * α = α * β) :
    θ α β = θ β α := by
  have hconj : β * α * β⁻¹ = α := by rw [hcomm, mul_inv_cancel_right]
  rw [← h.crossed_comm α β, hconj]

/-- Inverse-pair symmetry $\theta(\alpha, \alpha^{-1}) = \theta(\alpha^{-1}, \alpha)$ under
`IsCrossedCommTwoCochain`. -/
theorem IsCrossedCommTwoCochain.inv_symm {G A : Type*} [Group G] {θ : G → G → A}
    [h : IsCrossedCommTwoCochain θ] (α : G) :
    θ α α⁻¹ = θ α⁻¹ α :=
  h.comm_of_mul_comm (by simp)

/-- Normalized multiplicative $2$-cocycle condition on a curried $2$-cochain
$\theta : G \to G \to A$ for a monoid $G$ and multiplicative unital carrier $A$ with trivial
$G$-action: $\theta(1, \alpha) = 1$, $\theta(\alpha, 1) = 1$, and
$\theta(\alpha, \beta)\theta(\alpha\beta, \gamma) =
\theta(\beta, \gamma)\theta(\alpha, \beta\gamma)$. -/
class IsNormalizedTwoCocycle {G A : Type*} [Monoid G] [MulOneClass A] (θ : G → G → A) : Prop where
  /-- Left normalization $\theta(1, \alpha) = 1$. -/
  one_left : ∀ α : G, θ 1 α = 1
  /-- Right normalization $\theta(\alpha, 1) = 1$. -/
  one_right : ∀ α : G, θ α 1 = 1
  /-- Multiplicative $2$-cocycle identity for the trivial $G$-action. -/
  mul_cocycle : ∀ α β γ : G, θ α β * θ (α * β) γ = θ β γ * θ α (β * γ)

/-- Pointwise characterization of `IsNormalizedTwoCocycle`. -/
@[grind =]
theorem isNormalizedTwoCocycle_iff {G A : Type*} [Monoid G] [MulOneClass A] (θ : G → G → A) :
    IsNormalizedTwoCocycle θ ↔
      (∀ α : G, θ 1 α = 1) ∧
        (∀ α : G, θ α 1 = 1) ∧
        ∀ α β γ : G, θ α β * θ (α * β) γ = θ β γ * θ α (β * γ) :=
  ⟨fun h ↦ ⟨h.one_left, h.one_right, h.mul_cocycle⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- One-way bridge from `IsNormalizedTwoCocycle` to `TauCeti.IsFactorSet` for $K^\times$-valued
curried $2$-cocycles over a commutative semiring $K$. -/
scoped instance instIsFactorSetOfIsNormalizedTwoCocycle {K G : Type*} [CommSemiring K] [Monoid G]
    (θ : G → G → Kˣ) [h : IsNormalizedTwoCocycle θ] : TauCeti.IsFactorSet θ where
  cocycle g j l := by rw [mul_comm, h.mul_cocycle g j l]
  one_left := h.one_left

/-- Over the units $K^\times$ of a commutative semiring $K$, `IsNormalizedTwoCocycle` is equivalent
to `TauCeti.IsFactorSet`. -/
theorem isNormalizedTwoCocycle_iff_isFactorSet {K G : Type*} [CommSemiring K] [Monoid G]
    (θ : G → G → Kˣ) :
    IsNormalizedTwoCocycle θ ↔ TauCeti.IsFactorSet θ :=
  ⟨fun _ ↦ inferInstance, fun h ↦ by
    let _ := h
    exact
      { one_left := TauCeti.IsFactorSet.one_left
        one_right := TauCeti.IsFactorSet.one_right
        mul_cocycle := fun α β γ ↦ by rw [mul_comm, TauCeti.IsFactorSet.cocycle] }⟩

/-- Mixin class asserting that a curried $2$-cochain $\theta : G \to G \to A$ is a normalized
crossed $2$-cocycle in Turaev's sense: a normalized multiplicative $2$-cocycle satisfying diagonal
conjugation invariance and crossed commutativity. -/
class IsNormalizedCrossedCocycle {G A : Type*} [Group G] [MulOneClass A]
    (θ : G → G → A) : Prop
    extends IsNormalizedTwoCocycle θ, IsConjInvariantTwoCochain θ, IsCrossedCommTwoCochain θ

/-- Componentwise characterization of `IsNormalizedCrossedCocycle`. -/
@[grind =]
theorem isNormalizedCrossedCocycle_iff {G A : Type*} [Group G] [MulOneClass A]
    (θ : G → G → A) :
    IsNormalizedCrossedCocycle θ ↔
      IsNormalizedTwoCocycle θ ∧
        IsConjInvariantTwoCochain θ ∧
        IsCrossedCommTwoCochain θ :=
  ⟨fun h ↦ ⟨h.toIsNormalizedTwoCocycle, h.toIsConjInvariantTwoCochain,
      h.toIsCrossedCommTwoCochain⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦
      { toIsNormalizedTwoCocycle := h₁
        toIsConjInvariantTwoCochain := h₂
        toIsCrossedCommTwoCochain := h₃ }⟩

/-- Over $K^\times$ for a commutative semiring $K$, `IsNormalizedCrossedCocycle` is equivalent to
`TauCeti.IsFactorSet` together with diagonal conjugation invariance and crossed commutativity. -/
theorem isNormalizedCrossedCocycle_iff_isFactorSet {K G : Type*} [CommSemiring K] [Group G]
    (θ : G → G → Kˣ) :
    IsNormalizedCrossedCocycle θ ↔
      TauCeti.IsFactorSet θ ∧ IsConjInvariantTwoCochain θ ∧ IsCrossedCommTwoCochain θ := by
  rw [isNormalizedCrossedCocycle_iff, isNormalizedTwoCocycle_iff_isFactorSet]

/-- The trivial $2$-cochain $1 : G \to G \to A$ is invariant under diagonal conjugation. -/
instance instIsConjInvariantTwoCochainOne (G A : Type*) [Group G] [One A] :
    IsConjInvariantTwoCochain (1 : G → G → A) :=
  ⟨fun _ _ _ ↦ rfl⟩

/-- The trivial $2$-cochain $1 : G \to G \to A$ satisfies crossed commutativity. -/
instance instIsCrossedCommTwoCochainOne (G A : Type*) [Group G] [One A] :
    IsCrossedCommTwoCochain (1 : G → G → A) :=
  ⟨fun _ _ ↦ rfl⟩

/-- The trivial $2$-cochain $1 : G \to G \to A$ is a normalized multiplicative $2$-cocycle. -/
instance instIsNormalizedTwoCocycleOne (G A : Type*) [Monoid G] [MulOneClass A] :
    IsNormalizedTwoCocycle (1 : G → G → A) where
  one_left _ := rfl
  one_right _ := rfl
  mul_cocycle _ _ _ := by simp

/-- The trivial $2$-cochain $1 : G \to G \to A$ is a normalized crossed $2$-cocycle. -/
instance instIsNormalizedCrossedCocycleOne (G A : Type*) [Group G] [MulOneClass A] :
    IsNormalizedCrossedCocycle (1 : G → G → A) where

/-- Pointwise product of two normalized multiplicative $2$-cocycles into a commutative group $A$ is
a normalized multiplicative $2$-cocycle. -/
theorem IsNormalizedTwoCocycle.mul {G A : Type*} [Monoid G] [CommGroup A]
    {θ₁ θ₂ : G → G → A} (h₁ : IsNormalizedTwoCocycle θ₁) (h₂ : IsNormalizedTwoCocycle θ₂) :
    IsNormalizedTwoCocycle (θ₁ * θ₂) where
  one_left α := by simp [h₁.one_left, h₂.one_left]
  one_right α := by simp [h₁.one_right, h₂.one_right]
  mul_cocycle α β γ := by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, h₁.mul_cocycle, h₂.mul_cocycle, mul_mul_mul_comm]

/-- Pointwise inverse of a normalized multiplicative $2$-cocycle into a commutative group $A$ is a
normalized multiplicative $2$-cocycle. -/
theorem IsNormalizedTwoCocycle.inv {G A : Type*} [Monoid G] [CommGroup A]
    {θ : G → G → A} (h : IsNormalizedTwoCocycle θ) :
    IsNormalizedTwoCocycle θ⁻¹ where
  one_left α := by simp [h.one_left]
  one_right α := by simp [h.one_right]
  mul_cocycle α β γ := by
    simp only [Pi.inv_apply]
    rw [← mul_inv, h.mul_cocycle, mul_inv]

/-- The subgroup of curried normalized multiplicative $2$-cocycles $\theta : G \to G \to A$ under
pointwise multiplication. -/
@[expose]
def normalizedTwoCocycleSubgroup (G A : Type*) [Monoid G] [CommGroup A] :
    Subgroup (G → G → A) where
  carrier := {θ | IsNormalizedTwoCocycle θ}
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := inferInstance
  inv_mem' h := h.inv

/-- Membership characterization for `normalizedTwoCocycleSubgroup`. -/
@[simp, grind =]
theorem mem_normalizedTwoCocycleSubgroup_iff {G A : Type*} [Monoid G] [CommGroup A]
    (θ : G → G → A) :
    θ ∈ normalizedTwoCocycleSubgroup G A ↔ IsNormalizedTwoCocycle θ :=
  Iff.rfl

/-- Definitional carrier formula for `normalizedTwoCocycleSubgroup`. -/
theorem normalizedTwoCocycleSubgroup_def (G A : Type*) [Monoid G] [CommGroup A] :
    (normalizedTwoCocycleSubgroup G A : Set (G → G → A)) = {θ | IsNormalizedTwoCocycle θ} :=
  rfl

/-- Pointwise product of two normalized crossed $2$-cocycles into a commutative group $A$ is a
normalized crossed $2$-cocycle. -/
theorem IsNormalizedCrossedCocycle.mul {G A : Type*} [Group G] [CommGroup A]
    {θ₁ θ₂ : G → G → A}
    (h₁ : IsNormalizedCrossedCocycle θ₁) (h₂ : IsNormalizedCrossedCocycle θ₂) :
    IsNormalizedCrossedCocycle (θ₁ * θ₂) where
  toIsNormalizedTwoCocycle := h₁.toIsNormalizedTwoCocycle.mul h₂.toIsNormalizedTwoCocycle
  conj_eq β α γ := by simp [h₁.conj_eq, h₂.conj_eq]
  crossed_comm α β := by simp [h₁.crossed_comm, h₂.crossed_comm]

/-- Pointwise inverse of a normalized crossed $2$-cocycle into a commutative group $A$ is a
normalized crossed $2$-cocycle. -/
theorem IsNormalizedCrossedCocycle.inv {G A : Type*} [Group G] [CommGroup A]
    {θ : G → G → A} (h : IsNormalizedCrossedCocycle θ) :
    IsNormalizedCrossedCocycle θ⁻¹ where
  toIsNormalizedTwoCocycle := h.toIsNormalizedTwoCocycle.inv
  conj_eq β α γ := by simp [h.conj_eq]
  crossed_comm α β := by simp [h.crossed_comm]

/-- The subgroup of curried normalized crossed $2$-cocycles $\theta : G \to G \to A$ under
pointwise multiplication. -/
@[expose]
def normalizedCrossedCocycleSubgroup (G A : Type*) [Group G] [CommGroup A] :
    Subgroup (G → G → A) where
  carrier := {θ | IsNormalizedCrossedCocycle θ}
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := inferInstance
  inv_mem' h := h.inv

/-- Membership characterization for `normalizedCrossedCocycleSubgroup`. -/
@[simp, grind =]
theorem mem_normalizedCrossedCocycleSubgroup_iff {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) :
    θ ∈ normalizedCrossedCocycleSubgroup G A ↔ IsNormalizedCrossedCocycle θ :=
  Iff.rfl

/-- Definitional carrier formula for `normalizedCrossedCocycleSubgroup`. -/
theorem normalizedCrossedCocycleSubgroup_def (G A : Type*) [Group G] [CommGroup A] :
    (normalizedCrossedCocycleSubgroup G A : Set (G → G → A)) =
      {θ | IsNormalizedCrossedCocycle θ} :=
  rfl

/-- Multiplicative $2$-coboundary
$(\delta f)(\alpha, \beta) = f(\alpha) f(\beta) f(\alpha\beta)^{-1}$ of a $1$-cochain $f : G \to A$
for the trivial action on a commutative group $A$. -/
@[expose]
def twoCoboundary {G A : Type*} [Mul G] [CommGroup A] (f : G → A) (α β : G) : A :=
  f α * f β * (f (α * β))⁻¹

/-- Pointwise evaluation formula for `twoCoboundary`. -/
@[simp, grind =]
theorem twoCoboundary_apply {G A : Type*} [Mul G] [CommGroup A] (f : G → A) (α β : G) :
    twoCoboundary f α β = f α * f β * (f (α * β))⁻¹ :=
  rfl

/-- Defining formula for `twoCoboundary`. -/
theorem twoCoboundary_def {G A : Type*} [Mul G] [CommGroup A] (f : G → A) :
    twoCoboundary f = fun α β ↦ f α * f β * (f (α * β))⁻¹ :=
  rfl

/-- For any normalized $1$-cochain $f : G \to A$ ($f(1) = 1$) on a monoid $G$ into a commutative
group $A$, `twoCoboundary f` is a normalized multiplicative $2$-cocycle. -/
theorem isNormalizedTwoCocycle_twoCoboundary {G A : Type*} [Monoid G] [CommGroup A]
    {f : G → A} (hf1 : f 1 = 1) :
    IsNormalizedTwoCocycle (twoCoboundary f) where
  one_left α := by simp [hf1]
  one_right α := by simp [hf1]
  mul_cocycle α β γ := by
    simp only [twoCoboundary_apply, mul_assoc]
    calc
      f α * (f β * ((f (α * β))⁻¹ * (f (α * β) * (f γ * (f (α * (β * γ)))⁻¹))))
        = f α * (f β * (f γ * (f (α * (β * γ)))⁻¹)) := by
            rw [inv_mul_cancel_left]
      _ = f β * (f γ * (f α * (f (α * (β * γ)))⁻¹)) := by
            rw [mul_left_comm (f α) (f β), mul_left_comm (f α) (f γ)]
      _ = f β * (f γ * ((f (β * γ))⁻¹ * (f α * (f (β * γ) * (f (α * (β * γ)))⁻¹)))) := by
            rw [← inv_mul_cancel_left (f (β * γ)) (f α * (f (α * (β * γ)))⁻¹),
              mul_left_comm (f (β * γ)) (f α)]

/-- For any normalized conjugation-invariant $1$-cochain $f : G \to A$ ($f(1) = 1$ and
$f(\beta\alpha\beta^{-1}) = f(\alpha)$), `twoCoboundary f` is a normalized crossed $2$-cocycle. -/
theorem isNormalizedCrossedCocycle_twoCoboundary {G A : Type*} [Group G] [CommGroup A]
    {f : G → A} (hf1 : f 1 = 1) (hfconj : ∀ β α : G, f (β * α * β⁻¹) = f α) :
    IsNormalizedCrossedCocycle (twoCoboundary f) where
  toIsNormalizedTwoCocycle := isNormalizedTwoCocycle_twoCoboundary hf1
  conj_eq β α γ := by
    have hgrp : β * α * β⁻¹ * (β * γ * β⁻¹) = β * (α * γ) * β⁻¹ := by simp [mul_assoc]
    simp [hgrp, hfconj]
  crossed_comm α β := by
    have hgrp : β * α * β⁻¹ * β = β * α := inv_mul_cancel_right (β * α) β
    simp [hgrp, hfconj, mul_comm (f α) (f β)]

/-- Normalized conjugation-invariant $1$-cochain $f : C_3 \to \mathbb{Z}^\times$ on the cyclic
group of order $3$, taking value $1$ at the identity and $-1$ on non-identity elements. -/
@[expose]
def cyclicThreeCochain (x : Multiplicative (ZMod 3)) : ℤˣ :=
  if Multiplicative.toAdd x = 0 then 1 else -1

/-- Pointwise evaluation formula for `cyclicThreeCochain`. -/
@[simp, grind =]
theorem cyclicThreeCochain_apply (x : Multiplicative (ZMod 3)) :
    cyclicThreeCochain x = if Multiplicative.toAdd x = 0 then 1 else -1 :=
  rfl

/-- Defining formula for `cyclicThreeCochain`. -/
theorem cyclicThreeCochain_def :
    cyclicThreeCochain = fun x : Multiplicative (ZMod 3) ↦
      if Multiplicative.toAdd x = 0 then 1 else -1 :=
  rfl

/-- Concrete non-constant curried normalized crossed $2$-cocycle
$\delta f : C_3 \to C_3 \to \mathbb{Z}^\times$ on the cyclic group of order $3$, defined as the
$2$-coboundary of `cyclicThreeCochain`. -/
@[expose]
def cyclicThreeCrossedCocycle :
    Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ℤˣ :=
  twoCoboundary cyclicThreeCochain

/-- Pointwise evaluation formula for `cyclicThreeCrossedCocycle`. -/
@[simp, grind =]
theorem cyclicThreeCrossedCocycle_apply (α β : Multiplicative (ZMod 3)) :
    cyclicThreeCrossedCocycle α β =
      cyclicThreeCochain α * cyclicThreeCochain β * (cyclicThreeCochain (α * β))⁻¹ :=
  rfl

/-- Defining formula for `cyclicThreeCrossedCocycle`. -/
theorem cyclicThreeCrossedCocycle_def :
    cyclicThreeCrossedCocycle = twoCoboundary cyclicThreeCochain :=
  rfl

/-- The concrete $2$-cocycle `cyclicThreeCrossedCocycle` on $C_3$ satisfies
`IsNormalizedCrossedCocycle`. -/
theorem isNormalizedCrossedCocycle_cyclicThreeCrossedCocycle :
    IsNormalizedCrossedCocycle cyclicThreeCrossedCocycle :=
  isNormalizedCrossedCocycle_twoCoboundary (f := cyclicThreeCochain) rfl
    fun β α ↦ by rw [mul_comm β α, mul_inv_cancel_right]

/-- Instance registering `cyclicThreeCrossedCocycle` as a normalized crossed $2$-cocycle. -/
instance instIsNormalizedCrossedCocycleCyclicThree :
    IsNormalizedCrossedCocycle cyclicThreeCrossedCocycle :=
  isNormalizedCrossedCocycle_cyclicThreeCrossedCocycle

/-- The concrete normalized crossed $2$-cocycle `cyclicThreeCrossedCocycle` on $C_3$ takes value
$-1 \ne 1$ at the generator pair. -/
theorem cyclicThreeCrossedCocycle_ne_one :
    cyclicThreeCrossedCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ≠ 1 := by
  decide

/-- Positive non-vacuity witness for `IsNormalizedCrossedCocycle` on a nontrivial finite group with
a non-constant $2$-cocycle. -/
theorem exists_nontrivial_isNormalizedCrossedCocycle :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (θ : G → G → ℤˣ),
      θ ≠ 1 ∧ IsNormalizedCrossedCocycle θ :=
  ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, cyclicThreeCrossedCocycle,
    fun h ↦ cyclicThreeCrossedCocycle_ne_one (congr_fun (congr_fun h _) _),
    isNormalizedCrossedCocycle_cyclicThreeCrossedCocycle⟩

/-- Non-tautology witness for `IsNormalizedTwoCocycle`: on any monoid $G$, the constant $2$-cochain
$\theta \equiv -1 \in \mathbb{Z}^\times$ violates left normalization. -/
theorem exists_not_isNormalizedTwoCocycle (G : Type*) [Monoid G] :
    ∃ θ : G → G → ℤˣ, ¬ IsNormalizedTwoCocycle θ :=
  ⟨fun _ _ ↦ -1, fun h ↦ absurd (congr_arg Units.val (h.one_left 1)) (by decide)⟩

/-- Non-tautology witness for `IsNormalizedCrossedCocycle`: on any group $G$, the constant
$2$-cochain $\theta \equiv -1 \in \mathbb{Z}^\times$ violates normalization. -/
theorem exists_not_isNormalizedCrossedCocycle (G : Type*) [Group G] :
    ∃ θ : G → G → ℤˣ, ¬ IsNormalizedCrossedCocycle θ :=
  ⟨fun _ _ ↦ -1, fun h ↦ absurd (congr_arg Units.val (h.one_left 1)) (by decide)⟩

/-- Non-tautology witness for `IsConjInvariantTwoCochain` on the non-abelian symmetric group $S_3$:
the indicator $2$-cochain taking value $-1$ when the first argument is $(0\,1)$ is not invariant
under conjugation by $(1\,2)$. -/
theorem exists_not_isConjInvariantTwoCochain :
    ∃ θ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → ℤˣ,
      ¬ IsConjInvariantTwoCochain θ := by
  refine ⟨fun α _ ↦ if α = Equiv.swap 0 1 then -1 else 1, fun h ↦ ?_⟩
  have h1 := h.conj_eq (Equiv.swap 1 2) (Equiv.swap 0 1) 1
  revert h1
  decide

/-- Non-tautology witness for `IsCrossedCommTwoCochain` on $C_3$: the asymmetric $2$-cochain taking
value $-1$ when the first entry is the generator $g$ and $1$ otherwise violates
$\theta(1 \cdot g \cdot 1^{-1}, 1) = \theta(1, g)$. -/
theorem exists_not_isCrossedCommTwoCochain :
    ∃ θ : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ℤˣ,
      ¬ IsCrossedCommTwoCochain θ := by
  refine ⟨fun α _ ↦ if α = Multiplicative.ofAdd 1 then -1 else 1, fun h ↦ ?_⟩
  have h1 := h.crossed_comm (Multiplicative.ofAdd 1) 1
  revert h1
  decide

end CrossedCocycles

section SurfaceHolonomyPairing

open scoped commutatorElement

/-- Scalar $2$-cocycle handle factor
$\theta(\alpha, \alpha^{-1})^{-1} \theta(\alpha, \beta\alpha^{-1}\beta^{-1}) \in A$ associated with
a surface handle having meridian and longitude holonomies $(\alpha, \beta) \in G \times G$. -/
@[expose]
def cohomologicalHandleFactor {G A : Type*} [Group G] [Group A]
    (θ : G → G → A) (α β : G) : A :=
  (θ α α⁻¹)⁻¹ * θ α (β * α⁻¹ * β⁻¹)

/-- Pointwise evaluation formula for `cohomologicalHandleFactor`. -/
@[simp, grind =]
theorem cohomologicalHandleFactor_apply {G A : Type*} [Group G] [Group A]
    (θ : G → G → A) (α β : G) :
    cohomologicalHandleFactor θ α β = (θ α α⁻¹)⁻¹ * θ α (β * α⁻¹ * β⁻¹) :=
  rfl

/-- Evaluating `cohomologicalHandleFactor` at the trivial $2$-cochain $1 : G \to G \to A$ gives
$1$. -/
@[grind =]
theorem cohomologicalHandleFactor_one {G A : Type*} [Group G] [Group A] (α β : G) :
    cohomologicalHandleFactor (1 : G → G → A) α β = 1 := by
  simp

/-- When $\alpha$ and $\beta$ commute (`Commute α β`), $\beta\alpha^{-1}\beta^{-1} = \alpha^{-1}$
and `cohomologicalHandleFactor θ α β = 1` for an arbitrary $2$-cochain $\theta : G \to G \to A$
without any cocycle hypotheses. -/
theorem cohomologicalHandleFactor_of_commute {G A : Type*} [Group G] [Group A]
    {θ : G → G → A} {α β : G} (hcomm : Commute α β) :
    cohomologicalHandleFactor θ α β = 1 := by
  have hconj : β * α⁻¹ * β⁻¹ = α⁻¹ := by
    rw [hcomm.symm.inv_right.eq, mul_inv_cancel_right]
  rw [cohomologicalHandleFactor_apply, hconj, inv_mul_cancel]

/-- Total surface boundary commutator holonomy $\prod_{j=1}^g [\alpha_j, \beta_j] \in G$ of an
oriented surface with handle holonomy pairs $[(\alpha_1, \beta_1), \dots, (\alpha_g, \beta_g)]$. -/
@[expose]
def totalCommutatorHolonomy {G : Type*} [Group G] : List (G × G) → G
  | [] => 1
  | (α, β) :: rest => ⁅α, β⁆ * totalCommutatorHolonomy rest

/-- Empty handle list evaluates to $1$ under `totalCommutatorHolonomy`. -/
@[simp, grind =]
theorem totalCommutatorHolonomy_nil {G : Type*} [Group G] :
    totalCommutatorHolonomy ([] : List (G × G)) = 1 :=
  rfl

/-- Prepending a handle pair $(\alpha, \beta)$ multiplies `totalCommutatorHolonomy` on the left by
the commutator $[\alpha, \beta]$. -/
@[simp, grind =]
theorem totalCommutatorHolonomy_cons {G : Type*} [Group G] (α β : G) (rest : List (G × G)) :
    totalCommutatorHolonomy ((α, β) :: rest) = ⁅α, β⁆ * totalCommutatorHolonomy rest :=
  rfl

/-- `totalCommutatorHolonomy` agrees with the ordered list product of group commutators
$[\alpha_j, \beta_j]$ along the handle holonomy pairs. -/
theorem totalCommutatorHolonomy_eq_prod_map {G : Type*} [Group G] (hol : List (G × G)) :
    totalCommutatorHolonomy hol = (hol.map fun p ↦ ⁅p.1, p.2⁆).prod := by
  induction hol with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨α, β⟩
    simp [ih]

/-- Concatenating two handle holonomy lists multiplies their total commutator holonomies in $G$. -/
@[simp, grind =]
theorem totalCommutatorHolonomy_append {G : Type*} [Group G] (l₁ l₂ : List (G × G)) :
    totalCommutatorHolonomy (l₁ ++ l₂) =
      totalCommutatorHolonomy l₁ * totalCommutatorHolonomy l₂ := by
  simp [totalCommutatorHolonomy_eq_prod_map]

/-- A genus-$g$ trivial holonomy list $[ (1, 1), \dots, (1, 1) ]$ has trivial total commutator
holonomy. -/
@[simp, grind =]
theorem totalCommutatorHolonomy_replicate_one {G : Type*} [Group G] (g : ℕ) :
    totalCommutatorHolonomy (List.replicate g ((1 : G), (1 : G))) = 1 := by
  induction g with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- A single commuting handle pair $[(\alpha, \beta)]$ has trivial total commutator holonomy. -/
theorem totalCommutatorHolonomy_singleton_of_commute {G : Type*} [Group G]
    {α β : G} (hcomm : Commute α β) :
    totalCommutatorHolonomy [(α, β)] = 1 := by
  rw [totalCommutatorHolonomy_cons, totalCommutatorHolonomy_nil, mul_one, hcomm.commutator_eq]

/-- Accumulated $2$-cocycle evaluation $\langle \theta, u \rangle \in A$ along a list of handle
holonomy pairs $u = [(\alpha_1, \beta_1), \dots, (\alpha_g, \beta_g)]$ on an oriented surface. -/
@[expose]
def surfaceCocyclePairing {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) : List (G × G) → A
  | [] => 1
  | (α, β) :: rest =>
      cohomologicalHandleFactor θ α β * surfaceCocyclePairing θ rest *
        θ ⁅α, β⁆ (totalCommutatorHolonomy rest)

/-- Empty handle list evaluates to $1$ under `surfaceCocyclePairing`. -/
@[simp, grind =]
theorem surfaceCocyclePairing_nil {G A : Type*} [Group G] [CommGroup A] (θ : G → G → A) :
    surfaceCocyclePairing θ [] = 1 :=
  rfl

/-- Recursive step of `surfaceCocyclePairing` when prepending a handle pair $(\alpha, \beta)$. -/
@[simp, grind =]
theorem surfaceCocyclePairing_cons {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) (α β : G) (rest : List (G × G)) :
    surfaceCocyclePairing θ ((α, β) :: rest) =
      cohomologicalHandleFactor θ α β * surfaceCocyclePairing θ rest *
        θ ⁅α, β⁆ (totalCommutatorHolonomy rest) :=
  rfl

/-- Evaluating `surfaceCocyclePairing` at the trivial $2$-cochain $1 : G \to G \to A$ yields $1$
for every handle holonomy sequence. -/
@[simp, grind =]
theorem surfaceCocyclePairing_one {G A : Type*} [Group G] [CommGroup A] (hol : List (G × G)) :
    surfaceCocyclePairing (1 : G → G → A) hol = 1 := by
  induction hol with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨α, β⟩
    simp [ih]

/-- Along the trivial genus-$g$ holonomy list `List.replicate g (1, 1)`, any $2$-cochain
$\theta : G \to G \to A$ satisfying $\theta(1, 1) = 1$ (without cocycle hypotheses) evaluates to
$1$. -/
theorem surfaceCocyclePairing_replicate_one_of_apply_one {G A : Type*} [Group G] [CommGroup A]
    {θ : G → G → A} (h11 : θ 1 1 = 1) (g : ℕ) :
    surfaceCocyclePairing θ (List.replicate g ((1 : G), (1 : G))) = 1 := by
  induction g with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, surfaceCocyclePairing_cons, ih,
      cohomologicalHandleFactor_of_commute (Commute.refl 1), commutatorElement_self,
      totalCommutatorHolonomy_replicate_one, h11, mul_one, mul_one]

/-- Along the trivial genus-$g$ holonomy list `List.replicate g (1, 1)`, any normalized
multiplicative $2$-cocycle evaluates to $1$. -/
theorem surfaceCocyclePairing_replicate_one {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) [hθ : IsNormalizedTwoCocycle θ] (g : ℕ) :
    surfaceCocyclePairing θ (List.replicate g ((1 : G), (1 : G))) = 1 :=
  surfaceCocyclePairing_replicate_one_of_apply_one (hθ.one_left 1) g

/-- On a single torus handle with commuting holonomies (`Commute α β`), any $2$-cochain
$\theta : G \to G \to A$ satisfying $\theta(1, 1) = 1$ (without cocycle hypotheses) evaluates to
$1$. -/
theorem surfaceCocyclePairing_singleton_of_commute_of_apply_one {G A : Type*} [Group G]
    [CommGroup A] {θ : G → G → A} (h11 : θ 1 1 = 1) {α β : G} (hcomm : Commute α β) :
    surfaceCocyclePairing θ [(α, β)] = 1 := by
  rw [surfaceCocyclePairing_cons, surfaceCocyclePairing_nil, totalCommutatorHolonomy_nil,
    cohomologicalHandleFactor_of_commute hcomm, hcomm.commutator_eq, h11, mul_one, mul_one]

/-- On a single torus handle with commuting holonomies (`Commute α β`), any normalized
multiplicative $2$-cocycle evaluates to $1$. -/
theorem surfaceCocyclePairing_singleton_of_commute {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) [hθ : IsNormalizedTwoCocycle θ] {α β : G} (hcomm : Commute α β) :
    surfaceCocyclePairing θ [(α, β)] = 1 :=
  surfaceCocyclePairing_singleton_of_commute_of_apply_one (hθ.one_left 1) hcomm

/-- For any curried normalized multiplicative $2$-cocycle $\theta : G \to G \to A$, concatenating
two handle holonomy lists multiplies their surface cocycle pairings twisted by $\theta$ on their
total commutator holonomies. -/
theorem surfaceCocyclePairing_append {G A : Type*} [Group G] [CommGroup A]
    (θ : G → G → A) [hθ : IsNormalizedTwoCocycle θ] (l₁ l₂ : List (G × G)) :
    surfaceCocyclePairing θ (l₁ ++ l₂) =
      surfaceCocyclePairing θ l₁ * surfaceCocyclePairing θ l₂ *
        θ (totalCommutatorHolonomy l₁) (totalCommutatorHolonomy l₂) := by
  induction l₁ with
  | nil => simp [hθ.one_left]
  | cons p rest ih =>
    rcases p with ⟨α, β⟩
    simp only [List.cons_append, surfaceCocyclePairing_cons, totalCommutatorHolonomy_cons, ih,
      totalCommutatorHolonomy_append]
    have hcoc := hθ.mul_cocycle ⁅α, β⁆ (totalCommutatorHolonomy rest)
      (totalCommutatorHolonomy l₂)
    calc
      cohomologicalHandleFactor θ α β *
          (surfaceCocyclePairing θ rest * surfaceCocyclePairing θ l₂ *
            θ (totalCommutatorHolonomy rest) (totalCommutatorHolonomy l₂)) *
          θ ⁅α, β⁆ (totalCommutatorHolonomy rest * totalCommutatorHolonomy l₂)
        = cohomologicalHandleFactor θ α β * surfaceCocyclePairing θ rest *
            surfaceCocyclePairing θ l₂ *
            (θ (totalCommutatorHolonomy rest) (totalCommutatorHolonomy l₂) *
              θ ⁅α, β⁆ (totalCommutatorHolonomy rest * totalCommutatorHolonomy l₂)) := by
            ac_rfl
      _ = cohomologicalHandleFactor θ α β * surfaceCocyclePairing θ rest *
            surfaceCocyclePairing θ l₂ *
            (θ ⁅α, β⁆ (totalCommutatorHolonomy rest) *
              θ (⁅α, β⁆ * totalCommutatorHolonomy rest) (totalCommutatorHolonomy l₂)) := by
            rw [← hcoc]
      _ = cohomologicalHandleFactor θ α β * surfaceCocyclePairing θ rest *
            θ ⁅α, β⁆ (totalCommutatorHolonomy rest) * surfaceCocyclePairing θ l₂ *
            θ (⁅α, β⁆ * totalCommutatorHolonomy rest) (totalCommutatorHolonomy l₂) := by
            ac_rfl

/-- Concatenation formula for `surfaceCocyclePairing` for any normalized factor set
`TauCeti.IsFactorSet θ`. -/
theorem surfaceCocyclePairing_append_of_isFactorSet {K G : Type*} [CommSemiring K] [Group G]
    (θ : G → G → Kˣ) [TauCeti.IsFactorSet θ] (l₁ l₂ : List (G × G)) :
    surfaceCocyclePairing θ (l₁ ++ l₂) =
      surfaceCocyclePairing θ l₁ * surfaceCocyclePairing θ l₂ *
        θ (totalCommutatorHolonomy l₁) (totalCommutatorHolonomy l₂) := by
  let _ : IsNormalizedTwoCocycle θ := (isNormalizedTwoCocycle_iff_isFactorSet θ).mpr inferInstance
  exact surfaceCocyclePairing_append θ l₁ l₂

end SurfaceHolonomyPairing

end PaperLib.groupCohomology
