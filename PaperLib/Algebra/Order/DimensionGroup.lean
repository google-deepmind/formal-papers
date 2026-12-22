module

public import Mathlib.Algebra.Order.Group.Cone
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Basic.Real.Embedding
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.Subgroup.Saturated

import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Dimension Groups, Order Units, Variable Cones, and Compact Convex State Spaces

This module develops the foundational theory of Riesz interpolation, unperforation, dimension
groups, order units, Archimedean order units, variable pointed-cone carriers (`Order.WithCone`),
and normalized state spaces (`Order.DimensionState`, `Order.stateSpace`) equipped with the
topology of pointwise convergence on `G → ℝ`.

## Main declarations

- `Order.HasRieszInterpolation`: the `2 × 2` Riesz interpolation property on a preordered type.
- `Order.IsUnperforated`: unperforation (`0 < n → 0 ≤ n • g → 0 ≤ g`) on a preordered additive
  monoid, bridged to `(AddSubmonoid.nonneg G).NSMulSaturated`.
- `Order.IsDimensionGroup`: directed partially ordered abelian groups satisfying Riesz
  interpolation and unperforation.
- `Order.IsOrderUnit`, `Order.IsArchimedeanOrderUnit`: order units and Archimedean order units in
  preordered additive commutative groups.
- `Order.WithCone`: type synonym equipping an additive commutative group `G` with the
  translation-invariant partial order induced by a pointed submonoid `C : AddSubmonoid G`.
- `Order.strictInteriorCone`, `Order.perforatedIntCone`: explicit cones on `ℤ × ℤ` and `ℤ`
  witnessing the logical independence of Riesz interpolation and unperforation.
- `Order.DimensionState`, `Order.stateSpace`: normalized monotone additive homomorphisms
  `G →+o ℝ` sending `u ↦ 1`, together with convexity, closedness, Tychonoff compactness, the
  Krein–Milman extreme-point theorem, and Hölder–Dedekind state existence, uniqueness, and
  non-cyclicity density characterization on Archimedean linearly ordered abelian groups.
-/

@[expose] public section

namespace Order

section RieszInterpolation

/-- A preordered type `α` satisfies the `2 × 2` *Riesz interpolation property* if for every four
elements `x₁, x₂, y₁, y₂ : α` with `xᵢ ≤ yⱼ` for all `i, j ∈ {1, 2}`, there exists an element
`z : α` satisfying `x₁ ≤ z`, `x₂ ≤ z`, `z ≤ y₁`, and `z ≤ y₂`. -/
class HasRieszInterpolation (α : Type*) [Preorder α] : Prop where
  /-- Existence of an interpolating element between two lower bounds and two upper bounds. -/
  exists_between : ∀ ⦃x₁ x₂ y₁ y₂ : α⦄,
    x₁ ≤ y₁ → x₁ ≤ y₂ → x₂ ≤ y₁ → x₂ ≤ y₂ → ∃ z : α, x₁ ≤ z ∧ x₂ ≤ z ∧ z ≤ y₁ ∧ z ≤ y₂

/-- Unfolded characterization of `Order.HasRieszInterpolation`. -/
theorem hasRieszInterpolation_iff {α : Type*} [Preorder α] :
    HasRieszInterpolation α ↔ ∀ ⦃x₁ x₂ y₁ y₂ : α⦄,
      x₁ ≤ y₁ → x₁ ≤ y₂ → x₂ ≤ y₁ → x₂ ≤ y₂ → ∃ z : α, x₁ ≤ z ∧ x₂ ≤ z ∧ z ≤ y₁ ∧ z ≤ y₂ :=
  ⟨fun h ↦ h.exists_between, fun h ↦ ⟨h⟩⟩

/-- Every join-semilattice satisfies Riesz interpolation via `z = x₁ ⊔ x₂`. -/
instance instHasRieszInterpolationOfSemilatticeSup {α : Type*} [SemilatticeSup α] :
    HasRieszInterpolation α where
  exists_between x₁ x₂ _ _ h₁₁ h₁₂ h₂₁ h₂₂ :=
    ⟨x₁ ⊔ x₂, le_sup_left, le_sup_right, sup_le h₁₁ h₂₁, sup_le h₁₂ h₂₂⟩

/-- The dual of a preorder with Riesz interpolation also satisfies Riesz interpolation. -/
instance instHasRieszInterpolationOrderDual {α : Type*} [Preorder α] [HasRieszInterpolation α] :
    HasRieszInterpolation αᵒᵈ where
  exists_between _ _ _ _ h₁₁ h₁₂ h₂₁ h₂₂ :=
    let ⟨z, hz₁, hz₂, hzy₁, hzy₂⟩ := HasRieszInterpolation.exists_between (α := α) h₁₁ h₂₁ h₁₂ h₂₂
    ⟨OrderDual.toDual z, hzy₁, hzy₂, hz₁, hz₂⟩

/-- Arbitrary products of preorders with Riesz interpolation satisfy Riesz interpolation. -/
instance instHasRieszInterpolationPi {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, HasRieszInterpolation (α i)] : HasRieszInterpolation (∀ i, α i) where
  exists_between x₁ x₂ y₁ y₂ h₁₁ h₁₂ h₂₁ h₂₂ := by
    classical
    have hex : ∀ i, ∃ z : α i, x₁ i ≤ z ∧ x₂ i ≤ z ∧ z ≤ y₁ i ∧ z ≤ y₂ i := fun i ↦
      HasRieszInterpolation.exists_between (h₁₁ i) (h₁₂ i) (h₂₁ i) (h₂₂ i)
    exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, fun i ↦ (hex i).choose_spec.2.1,
      fun i ↦ (hex i).choose_spec.2.2.1, fun i ↦ (hex i).choose_spec.2.2.2⟩

/-- Riesz interpolation transfers across order isomorphisms. -/
theorem _root_.OrderIso.hasRieszInterpolation_iff {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) : HasRieszInterpolation α ↔ HasRieszInterpolation β := by
  rw [Order.hasRieszInterpolation_iff, Order.hasRieszInterpolation_iff]
  refine ⟨fun h x₁ x₂ y₁ y₂ h₁₁ h₁₂ h₂₁ h₂₂ ↦ ?_, fun h x₁ x₂ y₁ y₂ h₁₁ h₁₂ h₂₁ h₂₂ ↦ ?_⟩
  · obtain ⟨z, hz₁, hz₂, hzy₁, hzy₂⟩ := h (e.symm.le_iff_le.mpr h₁₁) (e.symm.le_iff_le.mpr h₁₂)
      (e.symm.le_iff_le.mpr h₂₁) (e.symm.le_iff_le.mpr h₂₂)
    exact ⟨e z, e.symm_apply_le.mp hz₁, e.symm_apply_le.mp hz₂,
      e.le_symm_apply.mp hzy₁, e.le_symm_apply.mp hzy₂⟩
  · obtain ⟨z, hz₁, hz₂, hzy₁, hzy₂⟩ := h (e.le_iff_le.mpr h₁₁) (e.le_iff_le.mpr h₁₂)
      (e.le_iff_le.mpr h₂₁) (e.le_iff_le.mpr h₂₂)
    exact ⟨e.symm z, e.le_symm_apply.mpr hz₁, e.le_symm_apply.mpr hz₂,
      e.symm_apply_le.mpr hzy₁, e.symm_apply_le.mpr hzy₂⟩

end RieszInterpolation

section Unperforated

/-- A preordered additive monoid `G` is *unperforated* if `0 ≤ n • g` for `0 < n` implies `0 ≤ g`.
-/
class IsUnperforated (G : Type*) [AddMonoid G] [Preorder G] : Prop where
  /-- Nonnegativity of a positive natural multiple implies nonnegativity of the element. -/
  nonneg_of_nsmul_nonneg : ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃g : G⦄, 0 ≤ n • g → 0 ≤ g

/-- Unfolded characterization of `Order.IsUnperforated`. -/
theorem isUnperforated_iff {G : Type*} [AddMonoid G] [Preorder G] :
    IsUnperforated G ↔ ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃g : G⦄, 0 ≤ n • g → 0 ≤ g :=
  ⟨fun h ↦ h.nonneg_of_nsmul_nonneg, fun h ↦ ⟨h⟩⟩

/-- Convenience projection for `Order.IsUnperforated.nonneg_of_nsmul_nonneg`. -/
theorem nonneg_of_nsmul_nonneg {G : Type*} [AddMonoid G] [Preorder G] [IsUnperforated G]
    {n : ℕ} (hn : 0 < n) {g : G} (hg : 0 ≤ n • g) : 0 ≤ g :=
  IsUnperforated.nonneg_of_nsmul_nonneg hn hg

/-- In an unperforated ordered additive commutative group, `n • a ≤ n • b` with `0 < n` implies
`a ≤ b`. -/
theorem le_of_nsmul_le_nsmul {G : Type*} [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
    [IsUnperforated G] {n : ℕ} (hn : 0 < n) {a b : G} (h : n • a ≤ n • b) : a ≤ b := by
  rw [← sub_nonneg]
  exact nonneg_of_nsmul_nonneg hn (by rwa [smul_sub, sub_nonneg])

/-- In an unperforated ordered additive commutative group, multiplication by a positive natural
number reflects and preserves `≤`. -/
@[simp]
theorem nsmul_le_nsmul_iff_right {G : Type*} [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
    [IsUnperforated G] {n : ℕ} (hn : 0 < n) {a b : G} : n • a ≤ n • b ↔ a ≤ b :=
  ⟨le_of_nsmul_le_nsmul hn, fun h ↦ nsmul_le_nsmul_right h n⟩

/-- Every linearly ordered additive commutative group is unperforated. -/
instance instIsUnperforatedOfLinearOrder {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : IsUnperforated G where
  nonneg_of_nsmul_nonneg n hn g hg := by
    by_contra! hlt
    exact (nsmul_neg hlt hn.ne').not_ge hg

/-- Arbitrary products of unperforated preordered additive monoids are unperforated. -/
instance instIsUnperforatedPi {ι : Type*} {G : ι → Type*} [∀ i, AddMonoid (G i)]
    [∀ i, Preorder (G i)] [∀ i, IsUnperforated (G i)] : IsUnperforated (∀ i, G i) where
  nonneg_of_nsmul_nonneg {n} hn {g} hg i := nonneg_of_nsmul_nonneg (n := n) (g := g i) hn (hg i)

/-- Unperforation transfers across ordered additive monoid isomorphisms. -/
theorem _root_.OrderAddMonoidIso.isUnperforated_iff {G H : Type*} [AddMonoid G] [Preorder G]
    [AddMonoid H] [Preorder H] (e : G ≃+o H) : IsUnperforated G ↔ IsUnperforated H := by
  rw [Order.isUnperforated_iff, Order.isUnperforated_iff]
  refine ⟨fun h n hn x hx ↦ ?_, fun h n hn x hx ↦ ?_⟩
  · have hx' : 0 ≤ n • e.symm x := by
      have h0 : e.symm 0 ≤ e.symm (n • x) := (map_le_map_iff e.symm).mpr hx
      rwa [map_zero, map_nsmul] at h0
    have hres : e 0 ≤ e (e.symm x) := (map_le_map_iff e).mpr (h hn hx')
    rwa [map_zero, e.apply_symm_apply] at hres
  · have hx' : 0 ≤ n • e x := by
      have h0 : e 0 ≤ e (n • x) := (map_le_map_iff e).mpr hx
      rwa [map_zero, map_nsmul] at h0
    have hres : 0 ≤ e x := h hn hx'
    rwa [← map_zero e, map_le_map_iff e] at hres

/-- Every unperforated partially ordered abelian group has unique division (`HasUniqueDiv`), i.e.,
is torsion-free as a `ℤ`-module. -/
theorem IsUnperforated.hasUniqueDiv (G : Type*) [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [IsUnperforated G] : HasUniqueDiv G where
  nsmul_right_injective {n} hn a b hab := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    exact le_antisymm (le_of_nsmul_le_nsmul hn_pos hab.le) (le_of_nsmul_le_nsmul hn_pos hab.ge)

end Unperforated

end Order

namespace AddSubmonoid

/-- The nonnegative cone `AddSubmonoid.nonneg G` is `ℕ`-saturated if and only if `G` is
unperforated. -/
@[simp, grind =]
theorem nsmulSaturated_nonneg_iff {G : Type*} [AddMonoid G] [Preorder G] [AddLeftMono G] :
    (AddSubmonoid.nonneg G).NSMulSaturated ↔ Order.IsUnperforated G := by
  rw [Order.isUnperforated_iff]
  refine ⟨fun h n hn g hg ↦ (h hg).resolve_left hn.ne', fun h n g hg ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  · exact Or.inr (h (Nat.pos_of_ne_zero hn) hg)

end AddSubmonoid

namespace Order

section DimensionGroup

/-- A partially ordered abelian group `G` is a *dimension group* if its order is translation-
invariant (`IsOrderedAddMonoid G`), directed (`IsDirectedOrder G`), satisfies Riesz interpolation
(`Order.HasRieszInterpolation G`), and is unperforated (`Order.IsUnperforated G`). -/
class IsDimensionGroup (G : Type*) [AddCommGroup G] [PartialOrder G] : Prop extends
    IsOrderedAddMonoid G, IsDirectedOrder G, HasRieszInterpolation G, IsUnperforated G

/-- Unfolded characterization of `Order.IsDimensionGroup`. -/
theorem isDimensionGroup_iff {G : Type*} [AddCommGroup G] [PartialOrder G] :
    IsDimensionGroup G ↔
      IsOrderedAddMonoid G ∧ IsDirectedOrder G ∧ HasRieszInterpolation G ∧ IsUnperforated G :=
  ⟨fun h ↦ ⟨h.toIsOrderedAddMonoid, h.toIsDirected, h.toHasRieszInterpolation,
    h.toIsUnperforated⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦
      { toIsOrderedAddMonoid := h₁
        toIsDirected := h₂
        toHasRieszInterpolation := h₃
        toIsUnperforated := h₄ }⟩

/-- Every dimension group has unique division (`HasUniqueDiv`), hence is torsion-free. -/
instance IsDimensionGroup.hasUniqueDiv (G : Type*) [AddCommGroup G] [PartialOrder G]
    [IsDimensionGroup G] : HasUniqueDiv G :=
  IsUnperforated.hasUniqueDiv G

/-- Every linearly ordered abelian group is a dimension group. -/
instance instIsDimensionGroupOfLinearOrder {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : IsDimensionGroup G where

/-- Arbitrary products of dimension groups are dimension groups. -/
instance instIsDimensionGroupPi {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, PartialOrder (G i)] [∀ i, IsDimensionGroup (G i)] : IsDimensionGroup (∀ i, G i) where
  directed a b := by
    classical
    have hex : ∀ i, ∃ c : G i, a i ≤ c ∧ b i ≤ c := fun i ↦ exists_ge_ge (a i) (b i)
    exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, fun i ↦ (hex i).choose_spec.2⟩

/-- For every `n : ℕ`, the standard simplicial lattice `Fin n → ℤ` with the coordinatewise order
is a dimension group. -/
theorem isDimensionGroup_pi_int (n : ℕ) : IsDimensionGroup (Fin n → ℤ) :=
  inferInstance

/-- Dimension-group structure is invariant under ordered additive group isomorphisms. -/
theorem _root_.OrderAddMonoidIso.isDimensionGroup_iff {G H : Type*} [AddCommGroup G]
    [PartialOrder G] [AddCommGroup H] [PartialOrder H] (e : G ≃+o H) :
    IsDimensionGroup G ↔ IsDimensionGroup H := by
  rw [Order.isDimensionGroup_iff, Order.isDimensionGroup_iff,
    e.toOrderIso.hasRieszInterpolation_iff, e.isUnperforated_iff]
  have hord : IsOrderedAddMonoid G ↔ IsOrderedAddMonoid H := by
    refine ⟨fun _ ↦ ⟨fun a b hab c ↦ ?_, fun a b hab c ↦ ?_⟩,
      fun _ ↦ ⟨fun a b hab c ↦ ?_, fun a b hab c ↦ ?_⟩⟩
    · rw [← map_le_map_iff e.symm, map_add, map_add]
      exact add_le_add_left ((map_le_map_iff e.symm).mpr hab) (e.symm c)
    · rw [← map_le_map_iff e.symm, map_add, map_add]
      exact add_le_add_right ((map_le_map_iff e.symm).mpr hab) (e.symm c)
    · rw [← map_le_map_iff e, map_add, map_add]
      exact add_le_add_left ((map_le_map_iff e).mpr hab) (e c)
    · rw [← map_le_map_iff e, map_add, map_add]
      exact add_le_add_right ((map_le_map_iff e).mpr hab) (e c)
  have hdir : IsDirectedOrder G ↔ IsDirectedOrder H := by
    refine ⟨fun _ ↦ ⟨fun a b ↦ ?_⟩, fun _ ↦ ⟨fun a b ↦ ?_⟩⟩
    · obtain ⟨c, hca, hcb⟩ := exists_ge_ge (e.symm a) (e.symm b)
      exact ⟨e c, e.toOrderIso.symm_apply_le.mp hca, e.toOrderIso.symm_apply_le.mp hcb⟩
    · obtain ⟨c, hca, hcb⟩ := exists_ge_ge (e a) (e b)
      exact ⟨e.symm c, e.toOrderIso.le_symm_apply.mpr hca, e.toOrderIso.le_symm_apply.mpr hcb⟩
  rw [hord, hdir]

end DimensionGroup

section OrderUnit

variable {G : Type*} [AddCommGroup G] [Preorder G]

/-- An element `u : G` is an *order unit* if `0 ≤ u` and every `g : G` is bounded between
`-(n • u)` and `n • u` for some `n : ℕ`. -/
def IsOrderUnit (u : G) : Prop :=
  0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, -(n • u) ≤ g ∧ g ≤ n • u

/-- Explicit definitional formula for `Order.IsOrderUnit`. -/
theorem isOrderUnit_def (u : G) :
    IsOrderUnit u = (0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, -(n • u) ≤ g ∧ g ≤ n • u) :=
  rfl

/-- Unfolding characterization of `Order.IsOrderUnit`. -/
@[simp, grind =] theorem isOrderUnit_iff {u : G} :
    IsOrderUnit u ↔ 0 ≤ u ∧ ∀ g : G, ∃ n : ℕ, -(n • u) ≤ g ∧ g ≤ n • u :=
  Iff.rfl

/-- An order unit is nonnegative. -/
theorem IsOrderUnit.nonneg {u : G} (hu : IsOrderUnit u) : 0 ≤ u :=
  hu.1

/-- Every element is bounded symmetrically by a natural multiple of an order unit. -/
theorem IsOrderUnit.exists_neg_nsmul_le_and_le_nsmul {u : G} (hu : IsOrderUnit u) (g : G) :
    ∃ n : ℕ, -(n • u) ≤ g ∧ g ≤ n • u :=
  hu.2 g

/-- Constructor for `Order.IsOrderUnit` requiring only upper bounds `g ≤ n • u` in an ordered
additive commutative group. -/
theorem IsOrderUnit.of_forall_exists_le_nsmul [IsOrderedAddMonoid G] {u : G} (hu : 0 ≤ u)
    (h : ∀ g : G, ∃ n : ℕ, g ≤ n • u) : IsOrderUnit u := by
  refine ⟨hu, fun g ↦ ?_⟩
  obtain ⟨n₁, hn₁⟩ := h g
  obtain ⟨n₂, hn₂⟩ := h (-g)
  refine ⟨n₁ + n₂, neg_le.mp ?_, ?_⟩
  · exact hn₂.trans (by rw [add_nsmul]; exact le_add_of_nonneg_left (nsmul_nonneg hu n₁))
  · exact hn₁.trans (by rw [add_nsmul]; exact le_add_of_nonneg_right (nsmul_nonneg hu n₂))

/-- Any ordered additive commutative group admitting an order unit is directed. -/
theorem IsOrderUnit.isDirectedOrder [IsOrderedAddMonoid G] {u : G} (hu : IsOrderUnit u) :
    IsDirectedOrder G where
  directed a b := by
    obtain ⟨n₁, -, ha⟩ := hu.2 a
    obtain ⟨n₂, -, hb⟩ := hu.2 b
    refine ⟨(n₁ + n₂) • u, ?_, ?_⟩
    · exact ha.trans (by rw [add_nsmul]; exact le_add_of_nonneg_right (nsmul_nonneg hu.1 n₂))
    · exact hb.trans (by rw [add_nsmul]; exact le_add_of_nonneg_left (nsmul_nonneg hu.1 n₁))

/-- An element `u : G` is an *Archimedean order unit* if `u` is an order unit and whenever
`n • g ≤ u` holds for every `n : ℕ`, one has `g ≤ 0`. -/
def IsArchimedeanOrderUnit (u : G) : Prop :=
  IsOrderUnit u ∧ ∀ g : G, (∀ n : ℕ, n • g ≤ u) → g ≤ 0

/-- Explicit definitional formula for `Order.IsArchimedeanOrderUnit`. -/
theorem isArchimedeanOrderUnit_def (u : G) :
    IsArchimedeanOrderUnit u = (IsOrderUnit u ∧ ∀ g : G, (∀ n : ℕ, n • g ≤ u) → g ≤ 0) :=
  rfl

/-- Unfolding characterization of `Order.IsArchimedeanOrderUnit`. -/
@[simp, grind =] theorem isArchimedeanOrderUnit_iff {u : G} :
    IsArchimedeanOrderUnit u ↔ IsOrderUnit u ∧ ∀ g : G, (∀ n : ℕ, n • g ≤ u) → g ≤ 0 :=
  Iff.rfl

/-- Every Archimedean order unit is an order unit. -/
theorem IsArchimedeanOrderUnit.isOrderUnit {u : G} (hu : IsArchimedeanOrderUnit u) :
    IsOrderUnit u :=
  hu.1

/-- Archimedean elimination of infinitesimal elements relative to `u`. -/
theorem IsArchimedeanOrderUnit.nonpos_of_forall_nsmul_le {u : G}
    (hu : IsArchimedeanOrderUnit u) {g : G} (hg : ∀ n : ℕ, n • g ≤ u) : g ≤ 0 :=
  hu.2 g hg

end OrderUnit

section OrderUnitBridges

/-- On a nontrivial partially ordered abelian group, every order unit is nonzero. -/
theorem IsOrderUnit.ne_zero {G : Type*} [AddCommGroup G] [PartialOrder G] [Nontrivial G]
    {u : G} (hu : IsOrderUnit u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨n, hlo, hhi⟩ := hu.2 g
  simp only [nsmul_zero, neg_zero] at hlo hhi
  exact hg (le_antisymm hhi hlo)

/-- Order units are preserved and reflected by ordered additive group isomorphisms. -/
theorem _root_.OrderAddMonoidIso.isOrderUnit_map_iff {G H : Type*} [AddCommGroup G] [Preorder G]
    [AddCommGroup H] [Preorder H] (e : G ≃+o H) {u : G} :
    IsOrderUnit (e u) ↔ IsOrderUnit u := by
  rw [isOrderUnit_iff, isOrderUnit_iff]
  refine and_congr (by rw [← map_zero e, map_le_map_iff e]) ⟨fun h g ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨n, hlo, hhi⟩ := h (e g)
    refine ⟨n, ?_, ?_⟩
    · rw [← map_nsmul, ← map_neg, map_le_map_iff e] at hlo; exact hlo
    · rw [← map_nsmul, map_le_map_iff e] at hhi; exact hhi
  · obtain ⟨n, hlo, hhi⟩ := h (e.symm y)
    refine ⟨n, ?_, ?_⟩
    · have hlo' : e (-(n • u)) ≤ e (e.symm y) := (map_le_map_iff e).mpr hlo
      rwa [map_neg, map_nsmul, e.apply_symm_apply] at hlo'
    · have hhi' : e (e.symm y) ≤ e (n • u) := (map_le_map_iff e).mpr hhi
      rwa [map_nsmul, e.apply_symm_apply] at hhi'

/-- Archimedean order units are preserved and reflected by ordered additive group isomorphisms. -/
theorem _root_.OrderAddMonoidIso.isArchimedeanOrderUnit_map_iff {G H : Type*} [AddCommGroup G]
    [Preorder G] [AddCommGroup H] [Preorder H] (e : G ≃+o H) {u : G} :
    IsArchimedeanOrderUnit (e u) ↔ IsArchimedeanOrderUnit u := by
  rw [isArchimedeanOrderUnit_iff, isArchimedeanOrderUnit_iff, e.isOrderUnit_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h y hy ↦ ?_⟩
  · have hg' : ∀ n : ℕ, n • e g ≤ e u := fun n ↦ by
      rw [← map_nsmul, map_le_map_iff e]; exact hg n
    have hres : e g ≤ 0 := h (e g) hg'
    rwa [← map_zero e, map_le_map_iff e] at hres
  · have hy' : ∀ n : ℕ, n • e.symm y ≤ u := fun n ↦ by
      have h0 : e.symm (n • y) ≤ e.symm (e u) := (map_le_map_iff e.symm).mpr (hy n)
      rwa [map_nsmul, e.symm_apply_apply] at h0
    have hres : e (e.symm y) ≤ e 0 := (map_le_map_iff e).mpr (h (e.symm y) hy')
    rwa [e.apply_symm_apply, map_zero] at hres

/-- In a linearly ordered abelian group, a strictly positive element `u > 0` is an Archimedean
order unit if and only if the group satisfies `Archimedean G`. -/
theorem archimedean_iff_isArchimedeanOrderUnit {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {u : G} (hu : 0 < u) :
    Archimedean G ↔ IsArchimedeanOrderUnit u := by
  refine ⟨fun hArch ↦ ?_, fun hUnit ↦ ⟨fun x y hy ↦ ?_⟩⟩
  · refine ⟨IsOrderUnit.of_forall_exists_le_nsmul hu.le fun g ↦ hArch.arch g hu, fun g hg ↦ ?_⟩
    by_contra! hg_pos
    obtain ⟨m, hm⟩ := hArch.arch (u + g) hg_pos
    exact (lt_of_lt_of_le (lt_add_of_pos_right u hg_pos) hm).not_ge (hg m)
  · have hnot : ¬ ∀ m : ℕ, m • y ≤ u := fun hall ↦ hy.not_ge (hUnit.2 y hall)
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    obtain ⟨k, -, hk⟩ := hUnit.1.2 x
    exact ⟨k * m, hk.trans ((nsmul_le_nsmul_right hm.le k).trans_eq (mul_smul k m y).symm)⟩

/-- The all-ones vector `fun _ ↦ 1` is an order unit on `Fin n → ℤ`. -/
theorem isOrderUnit_pi_one (n : ℕ) : IsOrderUnit (fun _ : Fin n ↦ (1 : ℤ)) := by
  refine ⟨fun _ ↦ zero_le_one, fun g ↦ ⟨∑ i : Fin n, (g i).natAbs, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hi : (g i).natAbs ≤ ∑ j : Fin n, (g j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (g j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [Pi.neg_apply, Pi.smul_apply, nsmul_one]; omega
  · have hi : (g i).natAbs ≤ ∑ j : Fin n, (g j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (g j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [Pi.smul_apply, nsmul_one]; omega

/-- The all-ones vector `fun _ ↦ 1` is an Archimedean order unit on `Fin n → ℤ`. -/
theorem isArchimedeanOrderUnit_pi_one (n : ℕ) :
    IsArchimedeanOrderUnit (fun _ : Fin n ↦ (1 : ℤ)) := by
  refine ⟨isOrderUnit_pi_one n, fun g hg i ↦ ?_⟩
  have h2 : 2 * g i ≤ 1 := by simpa using hg 2 i
  change g i ≤ 0; omega

/-- Non-vacuity witness: `(1 : ℤ)` is an Archimedean order unit on the nontrivial group `ℤ`. -/
theorem isArchimedeanOrderUnit_int_one : IsArchimedeanOrderUnit (1 : ℤ) :=
  (archimedean_iff_isArchimedeanOrderUnit Int.one_pos).mp inferInstance

/-- Non-tautology witness: `(0 : ℤ)` is not an order unit on `ℤ`. -/
theorem not_isOrderUnit_int_zero : ¬ IsOrderUnit (0 : ℤ) := by
  intro h
  obtain ⟨n, _, hhi⟩ := h.2 1
  simp only [nsmul_zero] at hhi; omega

/-- Non-tautology witness: `(1, 0)` is an order unit on `ℤ ×ₗ ℤ` that is not Archimedean. -/
theorem isOrderUnit_and_not_isArchimedeanOrderUnit_lex :
    IsOrderUnit (toLex ((1 : ℤ), (0 : ℤ))) ∧
      ¬ IsArchimedeanOrderUnit (toLex ((1 : ℤ), (0 : ℤ))) := by
  refine ⟨⟨Prod.Lex.le_iff.mpr (Or.inl Int.one_pos), fun g ↦ ?_⟩, fun harch ↦ ?_⟩
  · refine ⟨(ofLex g).1.natAbs + 1, Prod.Lex.le_iff.mpr (Or.inl ?_),
      Prod.Lex.le_iff.mpr (Or.inl ?_)⟩
    · change -(((ofLex g).1.natAbs + 1 : ℕ) • (1 : ℤ)) < (ofLex g).1
      rw [nsmul_eq_mul, mul_one]; omega
    · change (ofLex g).1 < ((ofLex g).1.natAbs + 1 : ℕ) • (1 : ℤ)
      rw [nsmul_eq_mul, mul_one]; omega
  · have hle : toLex ((0 : ℤ), (1 : ℤ)) ≤ 0 :=
      harch.2 (toLex (0, 1)) fun _ ↦ Prod.Lex.le_iff.mpr (Or.inl Int.one_pos)
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, h2⟩
    · exact lt_irrefl (0 : ℤ) hlt
    · exact absurd h2 (by decide)

end OrderUnitBridges

/-! ### Variable pointed-cone carrier `Order.WithCone` -/

/-- Type synonym for an additive commutative group `G` equipped with the translation-invariant
partial order induced by a pointed additive submonoid `C : AddSubmonoid G`. -/
def WithCone {G : Type*} [AddCommGroup G] (_ : AddSubmonoid G) : Type _ := G

namespace WithCone

section Group

variable {G : Type*} [AddCommGroup G] (C : AddSubmonoid G)

/-- Additive commutative group structure on `Order.WithCone C` inherited from `G`. -/
instance instAddCommGroup : AddCommGroup (WithCone C) := inferInstanceAs (AddCommGroup G)

/-- Nontriviality of `Order.WithCone C` inherited from `G`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (WithCone C) := inferInstanceAs (Nontrivial G)

/-- Canonical additive equivalence from `G` to `Order.WithCone C`. -/
def toCone : G ≃+ WithCone C := AddEquiv.refl G

/-- Canonical additive equivalence from `Order.WithCone C` back to `G`. -/
def ofCone : WithCone C ≃+ G := AddEquiv.refl G

/-- The inverse of `Order.WithCone.toCone C` is `Order.WithCone.ofCone C`. -/
@[simp] theorem toCone_symm : (toCone C).symm = ofCone C := rfl

/-- The inverse of `Order.WithCone.ofCone C` is `Order.WithCone.toCone C`. -/
@[simp] theorem ofCone_symm : (ofCone C).symm = toCone C := rfl

/-- Round-trip cancellation `ofCone C (toCone C g) = g`. -/
@[simp] theorem ofCone_toCone (g : G) : ofCone C (toCone C g) = g := rfl

/-- Round-trip cancellation `toCone C (ofCone C x) = x`. -/
@[simp] theorem toCone_ofCone (x : WithCone C) : toCone C (ofCone C x) = x := rfl

end Group

section PointedOrder

variable {G : Type*} [AddCommGroup G] {C : AddSubmonoid G} [hC : Fact C.IsPointed]

/-- Translation-invariant partial order `x ≤ y ↔ y - x ∈ C` on `Order.WithCone C`. -/
instance instPartialOrder : PartialOrder (WithCone C) :=
  PartialOrder.ofAddSubmonoid (G := G) hC.out

/-- Translation-invariant ordered additive monoid instance on `Order.WithCone C`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (WithCone C) :=
  IsOrderedAddMonoid.ofAddSubmonoid (G := G) hC.out

/-- Inequality in `Order.WithCone C` is membership of the difference in `C`. -/
@[simp, grind =]
theorem le_iff_sub_mem {x y : WithCone C} : x ≤ y ↔ ofCone C y - ofCone C x ∈ C := Iff.rfl

/-- Nonnegativity in `Order.WithCone C` is membership in `C`. -/
@[grind =] theorem nonneg_iff_mem {x : WithCone C} : 0 ≤ x ↔ ofCone C x ∈ C := by simp

/-- Strict inequality in `Order.WithCone C`. -/
theorem lt_iff_sub_mem_and_ne {x y : WithCone C} :
    x < y ↔ ofCone C y - ofCone C x ∈ C ∧ x ≠ y :=
  lt_iff_le_and_ne

/-- The nonnegative submonoid of `Order.WithCone C` is the image of `C` under `toCone C`. -/
@[simp] theorem nonneg_eq_map :
    AddSubmonoid.nonneg (WithCone C) = C.map (toCone C).toAddMonoidHom := by
  ext x
  simp only [AddSubmonoid.mem_nonneg, nonneg_iff_mem, AddSubmonoid.mem_map]
  exact ⟨fun hx ↦ ⟨ofCone C x, hx, toCone_ofCone C x⟩,
    fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩

/-- Construct an ordered additive monoid homomorphism `WithCone C →+o WithCone D` from an additive
homomorphism `f : G →+ H` mapping `C` into `D`. -/
def orderAddMonoidHomMk {H : Type*} [AddCommGroup H] {D : AddSubmonoid H} [Fact D.IsPointed]
    (f : G →+ H) (hf : ∀ ⦃g : G⦄, g ∈ C → f g ∈ D) :
    WithCone C →+o WithCone D where
  toAddMonoidHom := (toCone D).toAddMonoidHom.comp (f.comp (ofCone C).toAddMonoidHom)
  monotone' _ _ hab := by
    rw [le_iff_sub_mem] at hab ⊢
    simpa [map_sub] using hf hab

/-- Unwrapped action of `Order.WithCone.orderAddMonoidHomMk`. -/
@[simp] theorem ofCone_orderAddMonoidHomMk_apply {H : Type*} [AddCommGroup H] {D : AddSubmonoid H}
    [Fact D.IsPointed] (f : G →+ H) (hf : ∀ ⦃g : G⦄, g ∈ C → f g ∈ D) (x : WithCone C) :
    ofCone D (orderAddMonoidHomMk f hf x) = f (ofCone C x) := rfl

/-- Action of `Order.WithCone.orderAddMonoidHomMk` on `toCone C g`. -/
@[simp] theorem orderAddMonoidHomMk_toCone {H : Type*} [AddCommGroup H] {D : AddSubmonoid H}
    [Fact D.IsPointed] (f : G →+ H) (hf : ∀ ⦃g : G⦄, g ∈ C → f g ∈ D) (g : G) :
    orderAddMonoidHomMk f hf (toCone C g) = toCone D (f g) := rfl

/-- Construct an ordered additive group isomorphism `WithCone C ≃+o WithCone D` from an additive
equivalence `e : G ≃+ H` satisfying `∀ g, e g ∈ D ↔ g ∈ C`. -/
def orderAddMonoidIsoMk {H : Type*} [AddCommGroup H] {D : AddSubmonoid H} [Fact D.IsPointed]
    (e : G ≃+ H) (he : ∀ g : G, e g ∈ D ↔ g ∈ C) :
    WithCone C ≃+o WithCone D where
  toAddEquiv := (ofCone C).trans (e.trans (toCone D))
  map_le_map_iff' {a b} := by
    change ofCone D (toCone D (e (ofCone C b))) - ofCone D (toCone D (e (ofCone C a))) ∈ D ↔
      ofCone C b - ofCone C a ∈ C
    simp [← map_sub, he]

/-- Unwrapped action of `Order.WithCone.orderAddMonoidIsoMk`. -/
@[simp] theorem ofCone_orderAddMonoidIsoMk_apply {H : Type*} [AddCommGroup H] {D : AddSubmonoid H}
    [Fact D.IsPointed] (e : G ≃+ H) (he : ∀ g : G, e g ∈ D ↔ g ∈ C) (x : WithCone C) :
    ofCone D (orderAddMonoidIsoMk e he x) = e (ofCone C x) := rfl

/-- Action of `Order.WithCone.orderAddMonoidIsoMk` on `toCone C g`. -/
@[simp] theorem orderAddMonoidIsoMk_toCone {H : Type*} [AddCommGroup H] {D : AddSubmonoid H}
    [Fact D.IsPointed] (e : G ≃+ H) (he : ∀ g : G, e g ∈ D ↔ g ∈ C) (g : G) :
    orderAddMonoidIsoMk e he (toCone C g) = toCone D (e g) := rfl

/-- Action of the inverse of `Order.WithCone.orderAddMonoidIsoMk` on `toCone D h`. -/
@[simp] theorem orderAddMonoidIsoMk_symm_toCone {H : Type*} [AddCommGroup H] {D : AddSubmonoid H}
    [Fact D.IsPointed] (e : G ≃+ H) (he : ∀ g : G, e g ∈ D ↔ g ∈ C) (h : H) :
    (orderAddMonoidIsoMk e he).symm (toCone D h) = toCone C (e.symm h) := rfl

/-- `Order.WithCone C` is directed if and only if every element of `G` is a difference of two
elements of `C`. -/
theorem isDirectedOrder_iff :
    IsDirectedOrder (WithCone C) ↔ ∀ g : G, ∃ a ∈ C, ∃ b ∈ C, g = a - b := by
  refine ⟨fun h g ↦ ?_, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨z, hz1, hz2⟩ := exists_ge_ge (toCone C g) 0
    exact ⟨ofCone C z, by simpa using hz2, ofCone C z - g, by simpa using hz1, by abel⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := h (ofCone C x - ofCone C y)
    refine ⟨toCone C (ofCone C y + a), ?_, ?_⟩
    · rw [le_iff_sub_mem, ofCone_toCone]
      have heq : ofCone C y + a - ofCone C x = b := by
        calc ofCone C y + a - ofCone C x = a - (ofCone C x - ofCone C y) := by abel
          _ = a - (a - b) := by rw [hab]
          _ = b := by abel
      exact heq ▸ hb
    · rw [le_iff_sub_mem, ofCone_toCone, add_sub_cancel_left]; exact ha

/-- `Order.WithCone C` is unperforated if and only if `C` is `ℕ`-saturated. -/
@[simp] theorem isUnperforated_iff_nsmulSaturated :
    IsUnperforated (WithCone C) ↔ C.NSMulSaturated := by
  rw [Order.isUnperforated_iff, C.nsmulSaturated_iff_nsmul]
  refine ⟨fun h n g hng ↦ ?_, fun h n hn x hx ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl rfl
    · right
      have hx : 0 ≤ n • toCone C g := by simpa [map_nsmul] using hng
      simpa using h (Nat.pos_of_ne_zero hn) hx
  · have hng : n • ofCone C x ∈ C := by simpa [map_nsmul] using hx
    have hg : ofCone C x ∈ C := (h n (ofCone C x) hng).resolve_left hn.ne'
    simpa using hg

/-- Cone-membership characterization of Riesz interpolation on `Order.WithCone C`. -/
theorem hasRieszInterpolation_iff_cone :
    HasRieszInterpolation (WithCone C) ↔
      ∀ ⦃x₁ x₂ y₁ y₂ : G⦄, y₁ - x₁ ∈ C → y₂ - x₁ ∈ C → y₁ - x₂ ∈ C → y₂ - x₂ ∈ C →
        ∃ z : G, z - x₁ ∈ C ∧ z - x₂ ∈ C ∧ y₁ - z ∈ C ∧ y₂ - z ∈ C := by
  rw [hasRieszInterpolation_iff]
  refine ⟨fun h x₁ x₂ y₁ y₂ h₁₁ h₁₂ h₂₁ h₂₂ ↦ ?_, fun h x₁ x₂ y₁ y₂ h₁₁ h₁₂ h₂₁ h₂₂ ↦ ?_⟩
  · obtain ⟨z, hz₁, hz₂, hzy₁, hzy₂⟩ := h (x₁ := toCone C x₁) (x₂ := toCone C x₂)
      (y₁ := toCone C y₁) (y₂ := toCone C y₂) (by simpa) (by simpa) (by simpa) (by simpa)
    exact ⟨ofCone C z, by simpa using hz₁, by simpa using hz₂,
      by simpa using hzy₁, by simpa using hzy₂⟩
  · obtain ⟨z, hz₁, hz₂, hzy₁, hzy₂⟩ := h (by simpa using h₁₁) (by simpa using h₁₂)
      (by simpa using h₂₁) (by simpa using h₂₂)
    exact ⟨toCone C z, by simpa, by simpa, by simpa, by simpa⟩

/-- Cone-membership characterization of order units in `Order.WithCone C`. -/
theorem isOrderUnit_toCone_iff {u : G} :
    IsOrderUnit (toCone C u) ↔ u ∈ C ∧ ∀ g : G, ∃ n : ℕ, n • u - g ∈ C ∧ n • u + g ∈ C := by
  rw [isOrderUnit_iff]
  refine and_congr (by simp) ⟨fun h g ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨n, hlo, hhi⟩ := h (toCone C g)
    exact ⟨n, by simpa [map_nsmul] using hhi,
      by simpa [map_neg, map_nsmul, sub_neg_eq_add, add_comm] using hlo⟩
  · obtain ⟨n, hsub, hadd⟩ := h (ofCone C x)
    exact ⟨n, by simpa [map_neg, map_nsmul, sub_neg_eq_add, add_comm] using hadd,
      by simpa [map_nsmul] using hsub⟩

/-- Cone-membership characterization of Archimedean order units in `Order.WithCone C`. -/
theorem isArchimedeanOrderUnit_toCone_iff {u : G} :
    IsArchimedeanOrderUnit (toCone C u) ↔
      (u ∈ C ∧ ∀ g : G, ∃ n : ℕ, n • u - g ∈ C ∧ n • u + g ∈ C) ∧
        ∀ g : G, (∀ n : ℕ, u - n • g ∈ C) → -g ∈ C := by
  rw [isArchimedeanOrderUnit_iff, isOrderUnit_toCone_iff]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa using h (toCone C g) fun n ↦ by simpa [map_nsmul] using hg n
  · simpa using h (ofCone C x) fun n ↦ by simpa [map_nsmul] using hx n

end PointedOrder

end WithCone

/-! ### Independence counterexamples on `ℤ × ℤ` and `ℤ` -/

section Counterexamples

/-- The strict-interior cone `{(0, 0)} ∪ {(a, b) ∈ ℤ × ℤ | 0 < a ∧ 0 < b}` on `ℤ × ℤ`. -/
def strictInteriorCone : AddSubmonoid (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | (p.1 = 0 ∧ p.2 = 0) ∨ (0 < p.1 ∧ 0 < p.2)}
  zero_mem' := Or.inl ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · simpa [Prod.fst_add, Prod.snd_add, ha1, ha2] using hb
    · rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · exact Or.inr ⟨by simp [hb1, ha1], by simp [hb2, ha2]⟩
      · exact Or.inr ⟨add_pos ha1 hb1, add_pos ha2 hb2⟩

/-- Explicit carrier formula for `Order.strictInteriorCone`. -/
theorem strictInteriorCone_def :
    (strictInteriorCone : Set (ℤ × ℤ)) =
      {p : ℤ × ℤ | (p.1 = 0 ∧ p.2 = 0) ∨ (0 < p.1 ∧ 0 < p.2)} := rfl

/-- Membership characterization for `Order.strictInteriorCone`. -/
@[simp, grind =] theorem mem_strictInteriorCone_iff {p : ℤ × ℤ} :
    p ∈ strictInteriorCone ↔ (p.1 = 0 ∧ p.2 = 0) ∨ (0 < p.1 ∧ 0 < p.2) := Iff.rfl

/-- `Order.strictInteriorCone` is pointed (`strictInteriorCone ∩ -strictInteriorCone = {0}`). -/
theorem isPointed_strictInteriorCone : strictInteriorCone.IsPointed := by
  rintro ⟨a, b⟩ ha hna
  rw [mem_strictInteriorCone_iff] at ha hna
  simp only [Prod.fst_neg, Prod.snd_neg] at hna
  ext <;> dsimp <;> omega

/-- Scoped `Fact` instance for `Order.isPointed_strictInteriorCone`. -/
scoped instance instFactIsPointedStrictInteriorCone : Fact strictInteriorCone.IsPointed :=
  ⟨isPointed_strictInteriorCone⟩

/-- `Order.WithCone Order.strictInteriorCone` is a directed partial order on `ℤ × ℤ`. -/
theorem isDirectedOrder_withCone_strictInteriorCone :
    IsDirectedOrder (WithCone strictInteriorCone) := by
  rw [WithCone.isDirectedOrder_iff]
  rintro ⟨g₁, g₂⟩
  let m : ℤ := g₁.natAbs + g₂.natAbs + 1
  refine ⟨(g₁ + m, g₂ + m), Or.inr ⟨by dsimp [m]; omega, by dsimp [m]; omega⟩,
    (m, m), Or.inr ⟨by dsimp [m]; omega, by dsimp [m]; omega⟩, ?_⟩
  ext <;> simp

/-- `Order.WithCone Order.strictInteriorCone` is unperforated on `ℤ × ℤ`. -/
theorem isUnperforated_withCone_strictInteriorCone :
    IsUnperforated (WithCone strictInteriorCone) := by
  rw [WithCone.isUnperforated_iff_nsmulSaturated]
  rintro n ⟨a, b⟩ hmem
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  · right
    rw [mem_strictInteriorCone_iff] at hmem ⊢
    change ((n : ℤ) * a = 0 ∧ (n : ℤ) * b = 0) ∨ (0 < (n : ℤ) * a ∧ 0 < (n : ℤ) * b) at hmem
    have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hn_nonneg : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(mul_eq_zero.mp h1).resolve_left hn0, (mul_eq_zero.mp h2).resolve_left hn0⟩
    · exact Or.inr ⟨pos_of_mul_pos_right h1 hn_nonneg, pos_of_mul_pos_right h2 hn_nonneg⟩

/-- `Order.WithCone Order.strictInteriorCone` fails the `2 × 2` Riesz interpolation property,
witnessed by `x₁ = (0, 0)`, `x₂ = (1, 0)` and `y₁ = (2, 1)`, `y₂ = (2, 2)`. -/
theorem not_hasRieszInterpolation_withCone_strictInteriorCone :
    ¬ HasRieszInterpolation (WithCone strictInteriorCone) := by
  rw [WithCone.hasRieszInterpolation_iff_cone]
  intro hRiesz
  obtain ⟨⟨z₁, z₂⟩, hz₁, hz₂, hy₁, hy₂⟩ :=
    hRiesz (x₁ := (0, 0)) (x₂ := (1, 0)) (y₁ := (2, 1)) (y₂ := (2, 2))
      (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
      (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
  rw [mem_strictInteriorCone_iff] at hz₁ hz₂ hy₁ hy₂
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at hz₁ hz₂ hy₁ hy₂
  omega

/-- `Order.WithCone Order.strictInteriorCone` is not a dimension group despite being a directed,
unperforated partially ordered abelian group. -/
theorem not_isDimensionGroup_withCone_strictInteriorCone :
    ¬ IsDimensionGroup (WithCone strictInteriorCone) :=
  fun h ↦ not_hasRieszInterpolation_withCone_strictInteriorCone h.toHasRieszInterpolation

/-- The perforated integer cone `{0} ∪ {k ∈ ℤ | 2 ≤ k}` on `ℤ`. -/
def perforatedIntCone : AddSubmonoid ℤ where
  carrier := {k : ℤ | k = 0 ∨ 2 ≤ k}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    change (a = 0 ∨ 2 ≤ a) at ha; change (b = 0 ∨ 2 ≤ b) at hb
    change a + b = 0 ∨ 2 ≤ a + b; omega

/-- Explicit carrier formula for `Order.perforatedIntCone`. -/
theorem perforatedIntCone_def : (perforatedIntCone : Set ℤ) = {k : ℤ | k = 0 ∨ 2 ≤ k} := rfl

/-- Membership characterization for `Order.perforatedIntCone`. -/
@[simp, grind =]
theorem mem_perforatedIntCone_iff {k : ℤ} : k ∈ perforatedIntCone ↔ k = 0 ∨ 2 ≤ k := Iff.rfl

/-- `Order.perforatedIntCone` is pointed on `ℤ`. -/
theorem isPointed_perforatedIntCone : perforatedIntCone.IsPointed := by
  intro k hk hnk; rw [mem_perforatedIntCone_iff] at hk hnk; omega

/-- Scoped `Fact` instance for `Order.isPointed_perforatedIntCone`. -/
scoped instance instFactIsPointedPerforatedIntCone : Fact perforatedIntCone.IsPointed :=
  ⟨isPointed_perforatedIntCone⟩

/-- `Order.WithCone Order.perforatedIntCone` is directed yet fails unperforation (`2 • 1 ≥ 0`
while `¬ 0 ≤ 1`). -/
theorem not_isUnperforated_withCone_perforatedIntCone :
    IsDirectedOrder (WithCone perforatedIntCone) ∧
      ¬ IsUnperforated (WithCone perforatedIntCone) := by
  refine ⟨(WithCone.isDirectedOrder_iff).mpr fun g ↦
    ⟨g + g.natAbs + 2, Or.inr (by omega), g.natAbs + 2, Or.inr (by omega), by omega⟩, ?_⟩
  rw [WithCone.isUnperforated_iff_nsmulSaturated]
  intro hsat
  rcases hsat (Or.inr (by decide) : (2 : ℕ) • (1 : ℤ) ∈ perforatedIntCone) with h0 | h1
  · exact absurd h0 (by decide)
  · rw [mem_perforatedIntCone_iff] at h1; omega

end Counterexamples

/-! ### Normalized states and compact convex state spaces -/

section StateSpace

variable {G : Type*} [AddCommGroup G] [Preorder G]

/-- Subtype of normalized monotone additive group homomorphisms `s : G →+o ℝ` satisfying
`s u = 1`. -/
def DimensionState (u : G) : Type _ := {s : G →+o ℝ // s u = 1}

namespace DimensionState

/-- Extensionality for normalized states `Order.DimensionState u`. -/
@[ext] theorem ext {u : G} {s₁ s₂ : DimensionState u} (h : ∀ g : G, s₁.val g = s₂.val g) : s₁ =
  s₂ :=
  Subtype.ext (DFunLike.ext _ _ h)

/-- Every `DimensionState u` evaluates to `1` at `u`. -/
@[simp] theorem apply_unit {u : G} (s : DimensionState u) : s.val u = 1 := s.property

/-- Every `DimensionState u` maps nonnegative elements of `G` to nonnegative reals. -/
theorem map_nonneg {u : G} (s : DimensionState u) {g : G} (hg : 0 ≤ g) : 0 ≤ s.val g := by
  simpa using s.val.monotone' hg

/-- Order-unit bound `|s g| ≤ n` whenever `-(n • u) ≤ g ≤ n • u`. -/
theorem abs_le_of_neg_nsmul_le_and_le_nsmul {u : G} (s : DimensionState u) {g : G} {n : ℕ}
    (hlo : -(n • u) ≤ g) (hhi : g ≤ n • u) : |s.val g| ≤ n := by
  have h1 : s.val.toAddMonoidHom (-(n • u)) ≤ s.val.toAddMonoidHom g := s.val.monotone' hlo
  have h2 : s.val.toAddMonoidHom g ≤ s.val.toAddMonoidHom (n • u) := s.val.monotone' hhi
  rw [map_neg, map_nsmul] at h1; rw [map_nsmul] at h2
  change -(n • s.val u) ≤ s.val g at h1; change s.val g ≤ n • s.val u at h2
  rw [s.property, nsmul_eq_mul, mul_one] at h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

/-- Pullback of a normalized state along a unit-preserving monotone additive homomorphism. -/
def comp {H : Type*} [AddCommGroup H] [Preorder H] {u : G} {v : H} (s : DimensionState v)
    (f : G →+o H) (huv : f u = v) : DimensionState u :=
  ⟨s.val.comp f, by simp [huv, s.property]⟩

/-- Evaluation formula for `Order.DimensionState.comp`. -/
@[simp] theorem comp_apply {H : Type*} [AddCommGroup H] [Preorder H] {u : G} {v : H}
    (s : DimensionState v) (f : G →+o H) (huv : f u = v) (g : G) :
    (s.comp f huv).val g = s.val (f g) := rfl

/-- Bijection of normalized states induced by a unit-preserving ordered group isomorphism. -/
def congr {H : Type*} [AddCommGroup H] [Preorder H] {u : G} {v : H} (e : G ≃+o H)
    (huv : e u = v) : DimensionState v ≃ DimensionState u where
  toFun s := s.comp (OrderAddMonoidHom.ofClass e) huv
  invFun s :=
    s.comp (OrderAddMonoidHom.ofClass e.symm) (by rw [← huv]; exact e.symm_apply_apply u)
  left_inv s := by ext h; exact congrArg s.val (e.apply_symm_apply h)
  right_inv s := by ext g; exact congrArg s.val (e.symm_apply_apply g)

/-- Evaluation formula for `Order.DimensionState.congr`. -/
@[simp] theorem congr_apply {H : Type*} [AddCommGroup H] [Preorder H] {u : G} {v : H} (e : G ≃+o H)
    (huv : e u = v) (s : DimensionState v) (g : G) :
    (congr e huv s).val g = s.val (e g) := rfl

/-- Evaluation formula for the inverse of `Order.DimensionState.congr`. -/
@[simp] theorem congr_symm_apply {H : Type*} [AddCommGroup H] [Preorder H] {u : G} {v : H}
    (e : G ≃+o H) (huv : e u = v) (s : DimensionState u) (h : H) :
    ((congr e huv).symm s).val h = s.val (e.symm h) := rfl

end DimensionState

/-- The normalized *state space* of `(G, u)` inside `G → ℝ` equipped with the product topology of
pointwise convergence. -/
def stateSpace (u : G) : Set (G → ℝ) := {f : G → ℝ | ∃ s : G →+o ℝ, s u = 1 ∧ ⇑s = f}

/-- Explicit definitional formula for `Order.stateSpace`. -/
theorem stateSpace_def (u : G) : stateSpace u = {f : G → ℝ | ∃ s : G →+o ℝ, s u = 1 ∧ ⇑s = f} :=
  rfl

/-- Unfolding characterization of membership in `Order.stateSpace u`. -/
@[simp, grind =] theorem mem_stateSpace_iff {u : G} {f : G → ℝ} :
    f ∈ stateSpace u ↔ ∃ s : G →+o ℝ, s u = 1 ∧ ⇑s = f := Iff.rfl

/-- Pointwise characterization of `Order.stateSpace u` by additivity, monotonicity, and unit
normalization. -/
theorem mem_stateSpace_iff_add_mono_unit {u : G} {f : G → ℝ} :
    f ∈ stateSpace u ↔ (∀ x y : G, f (x + y) = f x + f y) ∧ Monotone f ∧ f u = 1 := by
  refine ⟨fun ⟨s, hu, hsf⟩ ↦ hsf ▸ ⟨map_add s, s.monotone', hu⟩, fun ⟨hadd, hmono, hu⟩ ↦ ?_⟩
  exact ⟨{ toAddMonoidHom := AddMonoidHom.mk' f hadd, monotone' := hmono }, hu, rfl⟩

/-- Canonical bijection between `Order.DimensionState u` and `Order.stateSpace u`. -/
def dimensionStateEquivStateSpace (u : G) : DimensionState u ≃ stateSpace u where
  toFun s := ⟨⇑s.val, s.val, s.property, rfl⟩
  invFun f :=
    let h := mem_stateSpace_iff_add_mono_unit.mp f.property
    ⟨{ toAddMonoidHom := AddMonoidHom.mk' f.val h.1, monotone' := h.2.1 }, h.2.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Underlying function of `Order.dimensionStateEquivStateSpace u s`. -/
@[simp] theorem coe_dimensionStateEquivStateSpace_apply (u : G) (s : DimensionState u) :
    (dimensionStateEquivStateSpace u s : G → ℝ) = ⇑s.val := rfl

/-- Evaluation formula for the inverse of `Order.dimensionStateEquivStateSpace`. -/
@[simp] theorem dimensionStateEquivStateSpace_symm_apply (u : G) (f : stateSpace u) (g : G) :
    ((dimensionStateEquivStateSpace u).symm f).val g = f.val g := rfl

/-- The normalized state space `Order.stateSpace u` is a convex subset of `G → ℝ`. -/
theorem convex_stateSpace (u : G) : Convex ℝ (stateSpace u) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [mem_stateSpace_iff_add_mono_unit] at hf₁ hf₂ ⊢
  refine ⟨fun x y ↦ ?_, fun x y hxy ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf₁.1 x y, hf₂.1 x y]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf₁.2.1 hxy) ha)
      (mul_le_mul_of_nonneg_left (hf₂.2.1 hxy) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf₁.2.2, hf₂.2.2]; linarith

/-- The normalized state space `Order.stateSpace u` is closed in the product topology on `G → ℝ`.
-/
theorem isClosed_stateSpace (u : G) : IsClosed (stateSpace u) := by
  have heq : stateSpace u =
      ((⋂ p : G × G, {f : G → ℝ | f (p.1 + p.2) = f p.1 + f p.2}) ∩
        (⋂ p : {q : G × G // q.1 ≤ q.2}, {f : G → ℝ | f p.val.1 ≤ f p.val.2})) ∩
        {f : G → ℝ | f u = 1} := by
    ext f; rw [mem_stateSpace_iff_add_mono_unit]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Prod.forall,
      Monotone]
    tauto
  rw [heq]
  exact IsClosed.inter (IsClosed.inter
    (isClosed_iInter fun p ↦ isClosed_eq (continuous_apply (p.1 + p.2))
      ((continuous_apply p.1).add (continuous_apply p.2)))
    (isClosed_iInter fun p ↦ isClosed_le (continuous_apply p.val.1) (continuous_apply p.val.2)))
    (isClosed_eq (continuous_apply u) continuous_const)

/-- Tychonoff compactness of the normalized state space: when `u` is an order unit,
`Order.stateSpace u` is compact in `G → ℝ`. -/
theorem isCompact_stateSpace {u : G} (hu : IsOrderUnit u) : IsCompact (stateSpace u) := by
  classical
  let N : G → ℕ := fun g ↦ (hu.2 g).choose
  have hN : ∀ g : G, -(N g • u) ≤ g ∧ g ≤ N g • u := fun g ↦ (hu.2 g).choose_spec
  have hsub : stateSpace u ⊆ Set.pi Set.univ (fun g : G ↦ Set.Icc (-(N g : ℝ)) (N g : ℝ)) := by
    rintro _ ⟨s, hsu, rfl⟩ g -
    exact abs_le.mp (DimensionState.abs_le_of_neg_nsmul_le_and_le_nsmul ⟨s, hsu⟩
      (hN g).1 (hN g).2)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (isClosed_stateSpace u) hsub

/-- Krein–Milman theorem for the state space of an order-unit group: when `u` is an order unit,
`Order.stateSpace u` equals the closure of the convex hull of its extreme points in `G → ℝ`. -/
theorem closure_convexHull_extremePoints_stateSpace {u : G} (hu : IsOrderUnit u) :
    closure (convexHull ℝ ((stateSpace u).extremePoints ℝ)) = stateSpace u :=
  closure_convexHull_extremePoints (isCompact_stateSpace hu) (convex_stateSpace u)

/-- When `u` is an order unit and `Order.stateSpace u` is nonempty, its set of extreme points is
nonempty. -/
theorem extremePoints_stateSpace_nonempty {u : G} (hu : IsOrderUnit u)
    (hne : (stateSpace u).Nonempty) : ((stateSpace u).extremePoints ℝ).Nonempty :=
  (isCompact_stateSpace hu).extremePoints_nonempty hne

end StateSpace

/-! ### Archimedean linearly ordered abelian groups: unique state & dense-range criterion -/

section ArchimedeanLinearState

/-- Any linearly ordered abelian group admits at most one normalized state at any element `u`. -/
theorem subsingleton_dimensionState_of_linearOrder {G : Type*} [AddCommGroup G] [LinearOrder G]
    (u : G) : Subsingleton (DimensionState u) := by
  refine ⟨fun s₁ s₂ ↦ ?_⟩
  have hnotlt : ∀ (a b : DimensionState u) (g : G), ¬ a.val g < b.val g := by
    intro a b g hlt
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hlt
    have hden_pos : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
    rw [q.cast_def, lt_div_iff₀ hden_pos] at hqa
    rw [q.cast_def, div_lt_iff₀ hden_pos] at hqb
    rcases le_total (q.num • u) (q.den • g) with hle | hle
    · have h0 : a.val.toAddMonoidHom (q.num • u) ≤ a.val.toAddMonoidHom (q.den • g) :=
        a.val.monotone' hle
      rw [map_zsmul, map_nsmul] at h0
      change q.num • a.val u ≤ q.den • a.val g at h0
      rw [a.property, zsmul_eq_mul, mul_one, nsmul_eq_mul] at h0; linarith
    · have h0 : b.val.toAddMonoidHom (q.den • g) ≤ b.val.toAddMonoidHom (q.num • u) :=
        b.val.monotone' hle
      rw [map_nsmul, map_zsmul] at h0
      change q.den • b.val g ≤ q.num • b.val u at h0
      rw [b.property, zsmul_eq_mul, mul_one, nsmul_eq_mul] at h0; linarith
  ext g
  exact le_antisymm (not_lt.mp (hnotlt s₂ s₁ g)) (not_lt.mp (hnotlt s₁ s₂ g))

/-- On a linearly ordered abelian group, `Order.stateSpace u` has at most one element. -/
theorem subsingleton_stateSpace_of_linearOrder {G : Type*} [AddCommGroup G] [LinearOrder G]
    (u : G) : (stateSpace u).Subsingleton := by
  rintro _ ⟨s₁, hu₁, rfl⟩ _ ⟨s₂, hu₂, rfl⟩
  have heq : (⟨s₁, hu₁⟩ : DimensionState u) = ⟨s₂, hu₂⟩ :=
    (subsingleton_dimensionState_of_linearOrder u).elim _ _
  exact congrArg (fun t : DimensionState u ↦ (t.val : G → ℝ)) heq

section Archimedean

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Archimedean G]

/-- Canonical Hölder–Dedekind state `G →+o ℝ` sending `u ↦ 1` on an Archimedean linearly ordered
abelian group with `0 < u`, constructed via `Archimedean.embedReal`. -/
noncomputable def archimedeanOrderAddMonoidHom {u : G} (hu : 0 < u) : G →+o ℝ :=
  let _ : One G := ⟨u⟩
  have _ : ZeroLEOneClass G := ⟨hu.le⟩
  have _ : NeZero (1 : G) := ⟨hu.ne'⟩
  Archimedean.embedReal G

/-- `Order.archimedeanOrderAddMonoidHom hu` evaluates to `1` at `u`. -/
@[simp] theorem archimedeanOrderAddMonoidHom_apply_unit {u : G} (hu : 0 < u) :
    archimedeanOrderAddMonoidHom hu u = 1 := by
  let _ : One G := ⟨u⟩
  have _ : ZeroLEOneClass G := ⟨hu.le⟩
  have _ : NeZero (1 : G) := ⟨hu.ne'⟩
  exact Archimedean.embedReal_one (M := G)

/-- `Order.archimedeanOrderAddMonoidHom hu` is strictly monotone. -/
theorem strictMono_archimedeanOrderAddMonoidHom {u : G} (hu : 0 < u) :
    StrictMono (archimedeanOrderAddMonoidHom hu) := by
  let _ : One G := ⟨u⟩
  have _ : ZeroLEOneClass G := ⟨hu.le⟩
  have _ : NeZero (1 : G) := ⟨hu.ne'⟩
  exact Archimedean.embedRealFun_strictMono G

/-- `Order.archimedeanOrderAddMonoidHom hu` is injective. -/
theorem injective_archimedeanOrderAddMonoidHom {u : G} (hu : 0 < u) :
    Function.Injective (archimedeanOrderAddMonoidHom hu) :=
  (strictMono_archimedeanOrderAddMonoidHom hu).injective

/-- Any monotone additive homomorphism `s : G →+o ℝ` satisfying `s u = 1` on an Archimedean
linearly ordered abelian group with `0 < u` coincides with
`Order.archimedeanOrderAddMonoidHom hu`. -/
theorem eq_archimedeanOrderAddMonoidHom_of_apply_eq_one {u : G} (hu : 0 < u) {s : G →+o ℝ}
    (hsu : s u = 1) : s = archimedeanOrderAddMonoidHom hu := by
  have hsub := subsingleton_dimensionState_of_linearOrder u
  have heq : (⟨s, hsu⟩ : DimensionState u) =
      ⟨archimedeanOrderAddMonoidHom hu, archimedeanOrderAddMonoidHom_apply_unit hu⟩ :=
    hsub.elim _ _
  exact congrArg Subtype.val heq

/-- On an Archimedean linearly ordered abelian group with `0 < u`, the normalized state space
`Order.stateSpace u` is the singleton `{⇑(Order.archimedeanOrderAddMonoidHom hu)}`. -/
theorem stateSpace_eq_singleton_of_archimedean {u : G} (hu : 0 < u) :
    stateSpace u = {⇑(archimedeanOrderAddMonoidHom hu)} := by
  ext f
  simp only [mem_stateSpace_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hf ↦ ⟨archimedeanOrderAddMonoidHom hu,
    archimedeanOrderAddMonoidHom_apply_unit hu, hf.symm⟩⟩
  rintro ⟨s, hsu, rfl⟩
  rw [eq_archimedeanOrderAddMonoidHom_of_apply_eq_one hu hsu]

/-- Every normalized state `s : G →+o ℝ` with `s u = 1` on an Archimedean linearly ordered abelian
group with `0 < u` is strictly monotone. -/
theorem strictMono_of_apply_eq_one_of_archimedean {u : G} (hu : 0 < u) {s : G →+o ℝ}
    (hsu : s u = 1) : StrictMono s := by
  rw [eq_archimedeanOrderAddMonoidHom_of_apply_eq_one hu hsu]
  exact strictMono_archimedeanOrderAddMonoidHom hu

/-- The Hölder–Dedekind embedding `Order.archimedeanOrderAddMonoidHom hu` has dense range in `ℝ`
if and only if `G` is not an additive cyclic group (`¬ IsAddCyclic G`). -/
theorem denseRange_archimedeanOrderAddMonoidHom_iff {u : G} (hu : 0 < u) :
    DenseRange (archimedeanOrderAddMonoidHom hu) ↔ ¬ IsAddCyclic G := by
  let f := archimedeanOrderAddMonoidHom hu
  have hinj : Function.Injective f := injective_archimedeanOrderAddMonoidHom hu
  let e : G ≃+ f.toAddMonoidHom.range :=
    AddEquiv.ofBijective f.toAddMonoidHom.rangeRestrict
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), fun ⟨_, ⟨g, hg⟩⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  change Dense (f.toAddMonoidHom.range : Set ℝ) ↔ ¬ IsAddCyclic G
  rw [AddSubgroup.dense_iff_not_isAddCyclic, e.isAddCyclic]

/-- Any normalized state `s : G →+o ℝ` (`s u = 1`) on an Archimedean linearly ordered abelian
group with `0 < u` has dense range in `ℝ` if and only if `¬ IsAddCyclic G`. -/
theorem denseRange_iff_not_isAddCyclic_of_archimedean {u : G} (hu : 0 < u) {s : G →+o ℝ}
    (hsu : s u = 1) : DenseRange s ↔ ¬ IsAddCyclic G := by
  rw [eq_archimedeanOrderAddMonoidHom_of_apply_eq_one hu hsu]
  exact denseRange_archimedeanOrderAddMonoidHom_iff hu

end Archimedean

end ArchimedeanLinearState

end Order

