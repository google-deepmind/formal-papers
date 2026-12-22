module

public import PaperLib.Algebra.Order.CircularExtension.AlgTranslation
public import PaperLib.Order.Circular.Lexicographic

import PaperLib.GroupTheory.MarkedGroup.Orderable
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Bi-Invariant Circular Orderings and Świerczkowski's Representation Theorem

This file develops right-invariant and bi-invariant circular orderings on groups and proves
Świerczkowski's representation theorem (1959) under standard Lean axioms:

1. **Right-invariant and bi-invariant circular orderings**: `IsRightInvariantCircularOrder`,
   `IsBiInvariantCircularOrder`, conjugation invariance, injective pullback, right- and bi-circular
   orderability predicates, and the canonical bi-invariant circular order on a bi-orderable group.
2. **Inversion reversal and bi-orderability of `CircularExtension`**: every bi-invariant circular
   order cocycle reverses orientation under inversion (`IsBiInvariantCircularOrder.map_inv`), so
   conjugation in `CircularExtension` fixes the central coordinate and `positiveCone` is a
   bi-positive cone.
3. **Homomorphism property of `Group.algTranslationNumber`**: in a bi-ordered group with a central
   positive cofinal element `z`, `Group.algTranslationNumber z` is a monotone group homomorphism
   with kernel `{u | ∀ n > 0, z⁻¹ < u ^ n ∧ u ^ n < z}`.
4. **Lexicographic bi-circular order on `Γ × Circle` and Świerczkowski's theorem**: splicing a
   bi-ordered group `Γ` into the fibers of `Γ × Multiplicative UnitAddCircle` and `Γ × Circle`
   yields canonical bi-invariant circular orders, and every bi-circularly ordered group `(G, φ)`
   embeds via an injective cocycle-preserving homomorphism into `Γ × Circle`.
5. **Torsion and conjugation-inversion witnesses**: `Circle` is bi-circularly orderable yet not
   left-orderable, while conjugating `g` (`g ≠ 1`, `g ^ 2 ≠ 1`) to `g⁻¹` obstructs bi-circular
   orderability, separating circularly orderable groups from bi-circularly orderable groups.

## Main declarations

- `Order.Circular.IsRightInvariantCircularOrder`, `Order.Circular.IsBiInvariantCircularOrder`,
  `Order.Circular.IsRightCircularlyOrderable`, `Order.Circular.IsBiCircularlyOrderable`,
  `MulEquiv.isBiCircularlyOrderable_iff`, `Group.IsBiOrderable.isBiCircularlyOrderable`.
- `Order.Circular.IsBiInvariantCircularOrder.map_inv`,
  `Order.Circular.IsBiInvariantCircularOrder.ofHomCircularOrder_add_mul_inv`,
  `Order.Circular.CircularExtension.conj_of_isBiInvariantCircularOrder`,
  `Order.Circular.CircularExtension.isBiPositiveCone_positiveCone`,
  `Order.Circular.CircularExtension.mulRightMono_of_isBiInvariantCircularOrder`.
- `Group.algTranslationNumber_mul_of_biOrdered`, `Group.algTranslationNumber_monotone`,
  `Group.algTranslationNumber_eq_zero_iff`.
- `Order.Circular.prodUnitAddCircleCircularOrder`, `Order.Circular.prodUnitAddCircleCocycle`,
  `Order.Circular.isBiInvariantCircularOrder_prodUnitAddCircleCocycle`,
  `Order.Circular.unitAddCircleMulEquivCircle`, `Order.Circular.prodCircleCircularOrder`,
  `Order.Circular.prodCircleCocycle`, `Order.Circular.isBiInvariantCircularOrder_prodCircleCocycle`.
- `Order.Circular.exists_biOrdered_prod_unitAddCircle_embedding`,
  `Order.Circular.exists_biOrdered_prod_circle_embedding`,
  `Order.Circular.IsBiCircularlyOrderable.exists_injective_monoidHom_prod_circle`,
  `Order.Circular.isBiCircularlyOrderable_iff_exists_injective_monoidHom_prod_circle`.
- `Order.Circular.isBiCircularlyOrderable_circle`, `Order.Circular.not_isLeftOrderable_circle`,
  `Order.Circular.not_isBiCircularlyOrderable_of_conj_inv`,
  `Order.Circular.exists_isCircularlyOrderable_and_not_isBiCircularlyOrderable`.

## References

* Idrissa Ba, Mohamed Elhamdadi, *Circular orderability and quandles*, arXiv:2204.09458 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology

/-! ### Right-invariant and bi-invariant circular orderings -/

namespace Order.Circular
section BiInvariantCircularOrder

/-- Circular order cocycle `φ` on `G` invariant under right multiplication. -/
def IsRightInvariantCircularOrder {G : Type*} [Mul G] (φ : G × G × G → ℤ) : Prop :=
  IsCircularOrderCocycle φ ∧ ∀ h g₀ g₁ g₂ : G, φ (g₀, g₁, g₂) = φ (g₀ * h, g₁ * h, g₂ * h)

/-- Definitional unfolding of `Order.Circular.IsRightInvariantCircularOrder`. -/
theorem isRightInvariantCircularOrder_def {G : Type*} [Mul G] (φ : G × G × G → ℤ) :
    IsRightInvariantCircularOrder φ = (IsCircularOrderCocycle φ ∧
      ∀ h g₀ g₁ g₂ : G, φ (g₀, g₁, g₂) = φ (g₀ * h, g₁ * h, g₂ * h)) := rfl

@[simp, grind =] theorem isRightInvariantCircularOrder_iff {G : Type*} [Mul G]
    {φ : G × G × G → ℤ} :
    IsRightInvariantCircularOrder φ ↔ IsCircularOrderCocycle φ ∧
      ∀ h g₀ g₁ g₂ : G, φ (g₀, g₁, g₂) = φ (g₀ * h, g₁ * h, g₂ * h) := Iff.rfl

/-- Every right-invariant circular order on `G` is a circular order cocycle. -/
theorem IsRightInvariantCircularOrder.isCircularOrderCocycle {G : Type*} [Mul G]
    {φ : G × G × G → ℤ} (hφ : IsRightInvariantCircularOrder φ) : IsCircularOrderCocycle φ := hφ.1

/-- Right-multiplication invariance of a right-invariant circular order `φ` on `G`. -/
theorem IsRightInvariantCircularOrder.map_mul_right {G : Type*} [Mul G] {φ : G × G × G → ℤ}
    (hφ : IsRightInvariantCircularOrder φ) (h g₀ g₁ g₂ : G) :
    φ (g₀ * h, g₁ * h, g₂ * h) = φ (g₀, g₁, g₂) := (hφ.2 h g₀ g₁ g₂).symm

/-- `circularOrderCocycle G` is right-invariant iff right multiplication preserves `sbtw`. -/
theorem isRightInvariantCircularOrder_circularOrderCocycle_iff {G : Type*} [Mul G]
    [CircularOrder G] :
    IsRightInvariantCircularOrder (circularOrderCocycle G) ↔
      ∀ h x y z : G, sbtw (x * h) (y * h) (z * h) ↔ sbtw x y z := by
  refine ⟨fun hφ h x y z ↦ ?_,
    fun hinv ↦ ⟨isCircularOrderCocycle_circularOrderCocycle G, fun h x y z ↦ ?_⟩⟩
  · rw [← circularOrderCocycle_eq_one_iff, ← circularOrderCocycle_eq_one_iff, hφ.map_mul_right]
  · classical simp only [circularOrderCocycle_def, hinv h x y z, hinv h z y x]

/-- Circular order cocycle `φ` on `G` invariant under both left and right multiplication. -/
def IsBiInvariantCircularOrder {G : Type*} [Mul G] (φ : G × G × G → ℤ) : Prop :=
  IsLeftInvariantCircularOrder φ ∧ IsRightInvariantCircularOrder φ

/-- Definitional unfolding of `Order.Circular.IsBiInvariantCircularOrder`. -/
theorem isBiInvariantCircularOrder_def {G : Type*} [Mul G] (φ : G × G × G → ℤ) :
    IsBiInvariantCircularOrder φ =
      (IsLeftInvariantCircularOrder φ ∧ IsRightInvariantCircularOrder φ) := rfl

@[simp, grind =] theorem isBiInvariantCircularOrder_iff {G : Type*} [Mul G] {φ : G × G × G → ℤ} :
    IsBiInvariantCircularOrder φ ↔
      IsLeftInvariantCircularOrder φ ∧ IsRightInvariantCircularOrder φ := Iff.rfl

/-- Every bi-invariant circular order is left-invariant. -/
theorem IsBiInvariantCircularOrder.isLeftInvariantCircularOrder {G : Type*} [Mul G]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ) : IsLeftInvariantCircularOrder φ :=
  hφ.1

/-- Every bi-invariant circular order is right-invariant. -/
theorem IsBiInvariantCircularOrder.isRightInvariantCircularOrder {G : Type*} [Mul G]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ) : IsRightInvariantCircularOrder φ :=
  hφ.2

/-- Every bi-invariant circular order is a circular order cocycle. -/
theorem IsBiInvariantCircularOrder.isCircularOrderCocycle {G : Type*} [Mul G]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ) : IsCircularOrderCocycle φ :=
  hφ.1.isCircularOrderCocycle

/-- Left-multiplication invariance of a bi-invariant circular order `φ`. -/
theorem IsBiInvariantCircularOrder.map_mul_left {G : Type*} [Mul G] {φ : G × G × G → ℤ}
    (hφ : IsBiInvariantCircularOrder φ) (h g₀ g₁ g₂ : G) :
    φ (h * g₀, h * g₁, h * g₂) = φ (g₀, g₁, g₂) := hφ.1.map_mul_left h g₀ g₁ g₂

/-- Right-multiplication invariance of a bi-invariant circular order `φ`. -/
theorem IsBiInvariantCircularOrder.map_mul_right {G : Type*} [Mul G] {φ : G × G × G → ℤ}
    (hφ : IsBiInvariantCircularOrder φ) (h g₀ g₁ g₂ : G) :
    φ (g₀ * h, g₁ * h, g₂ * h) = φ (g₀, g₁, g₂) := hφ.2.map_mul_right h g₀ g₁ g₂

/-- Conjugation invariance of a bi-invariant circular order `φ` on a group `G`. -/
theorem IsBiInvariantCircularOrder.map_conj {G : Type*} [Group G] {φ : G × G × G → ℤ}
    (hφ : IsBiInvariantCircularOrder φ) (h g₀ g₁ g₂ : G) :
    φ (h * g₀ * h⁻¹, h * g₁ * h⁻¹, h * g₂ * h⁻¹) = φ (g₀, g₁, g₂) := by
  rw [hφ.map_mul_right, hφ.map_mul_left]

/-- Inverse-conjugation invariance of a bi-invariant circular order `φ` on a group `G`. -/
theorem IsBiInvariantCircularOrder.map_inv_conj {G : Type*} [Group G] {φ : G × G × G → ℤ}
    (hφ : IsBiInvariantCircularOrder φ) (h g₀ g₁ g₂ : G) :
    φ (h⁻¹ * g₀ * h, h⁻¹ * g₁ * h, h⁻¹ * g₂ * h) = φ (g₀, g₁, g₂) := by
  simpa only [inv_inv] using hφ.map_conj h⁻¹ g₀ g₁ g₂

/-- `circularOrderCocycle G` is bi-invariant iff both left and right multiplication preserve
`sbtw`. -/
theorem isBiInvariantCircularOrder_circularOrderCocycle_iff {G : Type*} [Mul G] [CircularOrder G] :
    IsBiInvariantCircularOrder (circularOrderCocycle G) ↔
      (∀ h x y z : G, sbtw (h * x) (h * y) (h * z) ↔ sbtw x y z) ∧
      (∀ h x y z : G, sbtw (x * h) (y * h) (z * h) ↔ sbtw x y z) :=
  isBiInvariantCircularOrder_iff.trans
    (and_congr isLeftInvariantCircularOrder_circularOrderCocycle_iff
      isRightInvariantCircularOrder_circularOrderCocycle_iff)

private lemma isCircularOrderCocycle_comp_injective {G H : Type*} {φ : G × G × G → ℤ}
    (hφ : IsCircularOrderCocycle φ) {ι : H → G} (hι : Function.Injective ι) :
    IsCircularOrderCocycle (fun t : H × H × H ↦ φ (ι t.1, ι t.2.1, ι t.2.2)) := by
  refine ⟨fun t ↦ hφ.val_cases _, fun ⟨x, y, z⟩ ↦ ?_, fun a b c d ↦ hφ.cocycle _ _ _ _⟩
  rw [hφ.eq_zero_iff]; simp only [mem_tripleDiag_iff, hι.eq_iff]

/-- Pullback of a right-invariant circular order along an injective multiplicative homomorphism. -/
theorem IsRightInvariantCircularOrder.compHom_of_injective {G H : Type*} [Mul G] [Mul H]
    {φ : G × G × G → ℤ} (hφ : IsRightInvariantCircularOrder φ) {F : Type*} [FunLike F H G]
    [MulHomClass F H G] (ι : F) (hι : Function.Injective ι) :
    IsRightInvariantCircularOrder (fun t : H × H × H ↦ φ (ι t.1, ι t.2.1, ι t.2.2)) :=
  ⟨isCircularOrderCocycle_comp_injective hφ.1 hι, fun h a b c ↦ by
    dsimp only; simp only [map_mul]; exact hφ.2 (ι h) (ι a) (ι b) (ι c)⟩

/-- Pullback of a bi-invariant circular order along an injective multiplicative homomorphism. -/
theorem IsBiInvariantCircularOrder.compHom_of_injective {G H : Type*} [Mul G] [Mul H]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ) {F : Type*} [FunLike F H G]
    [MulHomClass F H G] (ι : F) (hι : Function.Injective ι) :
    IsBiInvariantCircularOrder (fun t : H × H × H ↦ φ (ι t.1, ι t.2.1, ι t.2.2)) :=
  ⟨⟨isCircularOrderCocycle_comp_injective hφ.isCircularOrderCocycle hι, fun h a b c ↦ by
      dsimp only; simp only [map_mul]; exact hφ.1.2 (ι h) (ι a) (ι b) (ι c)⟩,
    hφ.2.compHom_of_injective ι hι⟩

/-- A group `G` is **right-circularly orderable** if it admits a right-invariant circular order
cocycle. -/
def IsRightCircularlyOrderable (G : Type*) [Group G] : Prop :=
  ∃ φ : G × G × G → ℤ, IsRightInvariantCircularOrder φ

/-- Definitional unfolding of `Order.Circular.IsRightCircularlyOrderable`. -/
theorem isRightCircularlyOrderable_def (G : Type*) [Group G] :
    IsRightCircularlyOrderable G = ∃ φ : G × G × G → ℤ, IsRightInvariantCircularOrder φ := rfl

@[simp, grind =] theorem isRightCircularlyOrderable_iff {G : Type*} [Group G] :
    IsRightCircularlyOrderable G ↔ ∃ φ : G × G × G → ℤ, IsRightInvariantCircularOrder φ := Iff.rfl

/-- Right-circular orderability pulls back along injective group homomorphisms. -/
theorem IsRightCircularlyOrderable.of_injective {G H : Type*} [Group G] [Group H]
    (hG : IsRightCircularlyOrderable G) (ι : H →* G) (hι : Function.Injective ι) :
    IsRightCircularlyOrderable H := let ⟨_, hφ⟩ := hG; ⟨_, hφ.compHom_of_injective ι hι⟩

/-- Every subgroup of a right-circularly orderable group is right-circularly orderable. -/
theorem IsRightCircularlyOrderable.subgroup {G : Type*} [Group G]
    (hG : IsRightCircularlyOrderable G) (K : Subgroup G) : IsRightCircularlyOrderable K :=
  hG.of_injective K.subtype K.subtype_injective

/-- A group `G` is **bi-circularly orderable** if it admits a bi-invariant circular order
cocycle. -/
def IsBiCircularlyOrderable (G : Type*) [Group G] : Prop :=
  ∃ φ : G × G × G → ℤ, IsBiInvariantCircularOrder φ

/-- Definitional unfolding of `Order.Circular.IsBiCircularlyOrderable`. -/
theorem isBiCircularlyOrderable_def (G : Type*) [Group G] :
    IsBiCircularlyOrderable G = ∃ φ : G × G × G → ℤ, IsBiInvariantCircularOrder φ := rfl

@[simp, grind =] theorem isBiCircularlyOrderable_iff {G : Type*} [Group G] :
    IsBiCircularlyOrderable G ↔ ∃ φ : G × G × G → ℤ, IsBiInvariantCircularOrder φ := Iff.rfl

/-- Every bi-circularly orderable group is circularly orderable. -/
theorem IsBiCircularlyOrderable.isCircularlyOrderable {G : Type*} [Group G]
    (hG : IsBiCircularlyOrderable G) : IsCircularlyOrderable G :=
  let ⟨φ, hφ⟩ := hG
  ⟨ofHomCircularOrder φ, hφ.isLeftInvariantCircularOrder.isInhomCircularOrder_ofHom⟩

/-- Every bi-circularly orderable group is right-circularly orderable. -/
theorem IsBiCircularlyOrderable.isRightCircularlyOrderable {G : Type*} [Group G]
    (hG : IsBiCircularlyOrderable G) : IsRightCircularlyOrderable G :=
  let ⟨φ, hφ⟩ := hG; ⟨φ, hφ.isRightInvariantCircularOrder⟩

/-- Bi-circular orderability pulls back along injective group homomorphisms. -/
theorem IsBiCircularlyOrderable.of_injective {G H : Type*} [Group G] [Group H]
    (hG : IsBiCircularlyOrderable G) (ι : H →* G) (hι : Function.Injective ι) :
    IsBiCircularlyOrderable H := let ⟨_, hφ⟩ := hG; ⟨_, hφ.compHom_of_injective ι hι⟩

/-- Every subgroup of a bi-circularly orderable group is bi-circularly orderable. -/
theorem IsBiCircularlyOrderable.subgroup {G : Type*} [Group G]
    (hG : IsBiCircularlyOrderable G) (K : Subgroup G) : IsBiCircularlyOrderable K :=
  hG.of_injective K.subtype K.subtype_injective

end BiInvariantCircularOrder
end Order.Circular

/-- Group isomorphisms preserve right-circular orderability. -/
theorem MulEquiv.isRightCircularlyOrderable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Order.Circular.IsRightCircularlyOrderable G ↔ Order.Circular.IsRightCircularlyOrderable H :=
  ⟨fun hG ↦ hG.of_injective e.symm.toMonoidHom e.symm.injective,
    fun hH ↦ hH.of_injective e.toMonoidHom e.injective⟩

/-- Group isomorphisms preserve bi-circular orderability. -/
theorem MulEquiv.isBiCircularlyOrderable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Order.Circular.IsBiCircularlyOrderable G ↔ Order.Circular.IsBiCircularlyOrderable H :=
  ⟨fun hG ↦ hG.of_injective e.symm.toMonoidHom e.symm.injective,
    fun hH ↦ hH.of_injective e.toMonoidHom e.injective⟩

attribute [local instance] LinearOrder.toCircularOrder in
/-- Every bi-orderable group is bi-circularly orderable. -/
theorem Group.IsBiOrderable.isBiCircularlyOrderable {G : Type*} [Group G]
    (hG : Group.IsBiOrderable G) : Order.Circular.IsBiCircularlyOrderable G := by
  obtain ⟨l, hL, hR⟩ := hG; let _ := l; have _ := hL; have _ := hR
  refine ⟨Order.Circular.circularOrderCocycle G,
    Order.Circular.isBiInvariantCircularOrder_circularOrderCocycle_iff.mpr ⟨?_, ?_⟩⟩
  · intro h x y z; simp only [sbtw_iff, mul_lt_mul_iff_left]
  · intro h x y z; simp only [sbtw_iff, mul_lt_mul_iff_right]

/-! ### Inversion reversal and bi-orderability of `CircularExtension` -/

namespace Order.Circular
section InversionAndExtension

private lemma sbtw_one_self_inv_of_sbtw_inv {G : Type*} [Group G] [CircularOrder G]
    (hL : ∀ h x y z : G, sbtw x y z → sbtw (h * x) (h * y) (h * z))
    (hR : ∀ h x y z : G, sbtw x y z → sbtw (x * h) (y * h) (z * h))
    {x y : G} (h1 : sbtw 1 x y) (h2 : sbtw 1 x⁻¹ y⁻¹) : sbtw 1 x x⁻¹ := by
  have hA : sbtw 1 (x⁻¹ * y) x⁻¹ := by
    have h := hL x⁻¹ 1 x y h1; rw [mul_one, inv_mul_cancel] at h; exact h.cyclic_left
  have hB : sbtw 1 y (x⁻¹ * y) := by
    have h := hR y 1 x⁻¹ y⁻¹ h2; rw [one_mul, inv_mul_cancel] at h; exact h.cyclic_right
  exact h1.trans_right (hB.trans_right hA)

private lemma sbtw_inv_of_biInvariant {G : Type*} [Group G] [CircularOrder G]
    (hL : ∀ h x y z : G, sbtw x y z → sbtw (h * x) (h * y) (h * z))
    (hR : ∀ h x y z : G, sbtw x y z → sbtw (x * h) (y * h) (z * h))
    {a b c : G} (habc : sbtw a b c) : sbtw c⁻¹ b⁻¹ a⁻¹ := by
  set u := a⁻¹ * b; set v := a⁻¹ * c
  have huv : sbtw 1 u v := by have h := hL a⁻¹ a b c habc; rwa [inv_mul_cancel] at h
  rcases sbtw_iff_btw_and_ne.mp huv with ⟨_, h1u, huv_ne, hv1⟩
  have h1vu : sbtw 1 v⁻¹ u⁻¹ := by
    by_contra hnot
    rcases (btw_iff_eq_or_sbtw u⁻¹ v⁻¹ 1).mp (btw_iff_not_sbtw.mpr hnot) with
      heq | heq | heq | hs
    · exact huv_ne (inv_injective heq)
    · exact hv1 (inv_eq_one.mp heq)
    · exact h1u (inv_eq_one.mp heq.symm).symm
    · have huvi : sbtw 1 u⁻¹ v⁻¹ := hs.cyclic_right
      have h_uu : sbtw 1 u u⁻¹ := sbtw_one_self_inv_of_sbtw_inv hL hR huv huvi
      have h_uui : sbtw 1 u⁻¹ u := by
        have h := sbtw_one_self_inv_of_sbtw_inv hL hR huvi (by simpa only [inv_inv] using huv)
        rwa [inv_inv] at h
      exact sbtw_asymm h_uu h_uui.cyclic_left
  have h_mul := hR a⁻¹ 1 v⁻¹ u⁻¹ h1vu
  have hv_inv : v⁻¹ * a⁻¹ = c⁻¹ := by simp only [v]; group
  have hu_inv : u⁻¹ * a⁻¹ = b⁻¹ := by simp only [u]; group
  rw [one_mul, hv_inv, hu_inv] at h_mul
  exact h_mul.cyclic_left

/-- **Inversion Reversal for Bi-Invariant Circular Orders.** Every bi-invariant circular order
cocycle `φ` on a group `G` satisfies `φ (a⁻¹, b⁻¹, c⁻¹) = -φ (a, b, c)`. -/
theorem IsBiInvariantCircularOrder.map_inv {G : Type*} [Group G] {φ : G × G × G → ℤ}
    (hφ : IsBiInvariantCircularOrder φ) (a b c : G) :
    φ (a⁻¹, b⁻¹, c⁻¹) = -φ (a, b, c) := by
  let _ : CircularOrder G := hφ.isCircularOrderCocycle.circularOrder
  have hsbtw : ∀ x y z : G, sbtw x y z ↔ φ (x, y, z) = 1 := fun x y z ↦ by
    rw [← circularOrderCocycle_eq_one_iff, circularOrderCocycle_circularOrder]
  have hL : ∀ h x y z : G, sbtw x y z → sbtw (h * x) (h * y) (h * z) := fun h x y z hs ↦ by
    rw [hsbtw] at hs ⊢; rw [hφ.map_mul_left, hs]
  have hR : ∀ h x y z : G, sbtw x y z → sbtw (x * h) (y * h) (z * h) := fun h x y z hs ↦ by
    rw [hsbtw] at hs ⊢; rw [hφ.map_mul_right, hs]
  rcases hφ.isCircularOrderCocycle.val_cases (a, b, c) with hn | h0 | hp
  · have hcba : sbtw c b a := (hsbtw c b a).mpr
      (by have hr := hφ.isCircularOrderCocycle.reverse a b c; omega)
    have hinv : φ (a⁻¹, b⁻¹, c⁻¹) = 1 :=
      (hsbtw a⁻¹ b⁻¹ c⁻¹).mp (sbtw_inv_of_biInvariant hL hR hcba)
    omega
  · have hd : (a⁻¹, b⁻¹, c⁻¹) ∈ tripleDiag G := by
      simpa only [mem_tripleDiag_iff, inv_inj] using
        (hφ.isCircularOrderCocycle.eq_zero_iff (a, b, c)).mp h0
    rw [h0, (hφ.isCircularOrderCocycle.eq_zero_iff _).mpr hd, neg_zero]
  · have hcba_inv : φ (c⁻¹, b⁻¹, a⁻¹) = 1 :=
      (hsbtw c⁻¹ b⁻¹ a⁻¹).mp (sbtw_inv_of_biInvariant hL hR ((hsbtw a b c).mpr hp))
    have hr := hφ.isCircularOrderCocycle.reverse a⁻¹ b⁻¹ c⁻¹; omega

/-- For a bi-invariant circular order `φ` and non-identity elements `h, x : G`, the inhomogeneous
cocycle `f = ofHomCircularOrder φ` satisfies `f h x + f (h * x) h⁻¹ = 1`. -/
theorem IsBiInvariantCircularOrder.ofHomCircularOrder_add_mul_inv {G : Type*} [Group G]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ) {h x : G} (hh : h ≠ 1) (hx : x ≠ 1) :
    ofHomCircularOrder φ h x + ofHomCircularOrder φ (h * x) h⁻¹ = 1 := by
  classical
  have hf := hφ.isLeftInvariantCircularOrder.isInhomCircularOrder_ofHom
  by_cases hhx : h * x = 1
  · rw [hhx, hf.one_left, add_zero, eq_inv_of_mul_eq_one_right hhx, hf.mul_inv_eq_one h hh]
  · have hhi : h⁻¹ ≠ 1 := inv_ne_one.mpr hh
    have hconj_ne : h * x * h⁻¹ ≠ 1 := fun hc ↦ hx <| by
      calc x = h⁻¹ * (h * x * h⁻¹) * h := by group
        _ = h⁻¹ * 1 * h := by rw [hc]
        _ = 1 := by group
    have hcoc : φ (1, h * x, h * x * h⁻¹) = -φ (1, h, h * x) := by
      have h1 : φ (1, h * x * h⁻¹, h * x) = φ ((h * x)⁻¹, h⁻¹, 1⁻¹) := by
        have hm := hφ.map_mul_left (h * x)⁻¹ 1 (h * x * h⁻¹) (h * x)
        have ha : (h * x)⁻¹ * 1 = (h * x)⁻¹ := mul_one _
        have hb : (h * x)⁻¹ * (h * x * h⁻¹) = h⁻¹ := by group
        have hc : (h * x)⁻¹ * (h * x) = 1⁻¹ := by group
        rw [ha, hb, hc] at hm; exact hm.symm
      rw [hφ.isCircularOrderCocycle.swap_snd_thd 1 (h * x * h⁻¹) (h * x), h1,
        hφ.map_inv (h * x) h 1, hφ.isCircularOrderCocycle.reverse 1 h (h * x)]; omega
    have hnot : (1, h, h * x) ∉ tripleDiag G := by
      simp only [mem_tripleDiag_iff, not_or]
      exact ⟨hh.symm, fun heq ↦ hx (mul_left_cancel ((mul_one h).trans heq)).symm, Ne.symm hhx⟩
    simp only [ofHomCircularOrder_def, hh, hx, hhx, hhi, hconj_ne, or_self, ↓reduceIte]
    rcases hφ.isCircularOrderCocycle.val_cases (1, h, h * x) with hv | hv | hv
    · rw [hcoc, hv]; omega
    · exact absurd ((hφ.isCircularOrderCocycle.eq_zero_iff _).mp hv) hnot
    · rw [hcoc, hv]; omega

/-- In `CircularExtension (ofHomCircularOrder φ)` for a bi-invariant circular order `φ`, conjugation
acts purely on the base coordinate and leaves the central integer coordinate unchanged. -/
theorem CircularExtension.conj_of_isBiInvariantCircularOrder {G : Type*} [Group G]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ)
    (y x : CircularExtension (ofHomCircularOrder φ)) :
    y * x * y⁻¹ = ⟨x.z, y.g * x.g * y.g⁻¹⟩ := by
  have hf := hφ.isLeftInvariantCircularOrder.isInhomCircularOrder_ofHom
  ext
  · simp only [CircularExtension.mul_z, CircularExtension.mul_g, CircularExtension.inv_z,
      CircularExtension.inv_g]
    by_cases hy : y.g = 1
    · simp only [hy, one_mul, inv_one, hf.one_left, hf.one_right]; omega
    · by_cases hx : x.g = 1
      · simp only [hx, mul_one, hf.one_right]; omega
      · have hsum := hφ.ofHomCircularOrder_add_mul_inv hy hx
        have hinv := hf.mul_inv_eq_one y.g hy; omega
  · rfl

/-- When `toHomCircularOrder f` is bi-invariant, `CircularExtension.positiveCone f` is a
bi-positive cone on `CircularExtension f`. -/
theorem CircularExtension.isBiPositiveCone_positiveCone {G : Type*} [Group G]
    {f : G → G → ℤ} [hf : IsInhomCircularOrder f]
    (hbi : IsBiInvariantCircularOrder (toHomCircularOrder f)) :
    Group.IsBiPositiveCone (CircularExtension.positiveCone f) := by
  refine ⟨CircularExtension.isLeftPositiveCone_positiveCone, fun y x hx ↦ ?_⟩
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ, IsBiInvariantCircularOrder φ ∧ f = ofHomCircularOrder φ :=
    ⟨toHomCircularOrder f, hbi, (ofHomCircularOrder_toHomCircularOrder hf).symm⟩
  rw [CircularExtension.conj_of_isBiInvariantCircularOrder hφ y x,
    CircularExtension.mem_positiveCone_iff]
  rcases CircularExtension.mem_positiveCone_iff.mp hx with hpos | ⟨hz0, hne⟩
  · exact Or.inl hpos
  · refine Or.inr ⟨hz0, fun hc ↦ hne ?_⟩
    change y.g * x.g * y.g⁻¹ = 1 at hc
    calc x.g = y.g⁻¹ * (y.g * x.g * y.g⁻¹) * y.g := by group
      _ = y.g⁻¹ * 1 * y.g := by rw [hc]
      _ = 1 := by group

/-- Right multiplication on `CircularExtension (ofHomCircularOrder φ)` is monotone whenever `φ` is
a bi-invariant circular order cocycle. -/
theorem CircularExtension.mulRightMono_of_isBiInvariantCircularOrder {G : Type*} [Group G]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ) :
    MulRightMono (CircularExtension (ofHomCircularOrder φ)) := by
  have _ : IsInhomCircularOrder (ofHomCircularOrder φ) :=
    hφ.isLeftInvariantCircularOrder.isInhomCircularOrder_ofHom
  have hbi : IsBiInvariantCircularOrder (toHomCircularOrder (ofHomCircularOrder φ)) := by
    rwa [toHomCircularOrder_ofHomCircularOrder hφ.isLeftInvariantCircularOrder]
  exact (CircularExtension.isBiPositiveCone_positiveCone hbi).mulRightMono

end InversionAndExtension
end Order.Circular

/-! ### Additivity, monotonicity, and kernel of `algTranslationNumber` in ordered groups -/

namespace Group

section LeftOrderedKernel
variable {E : Type*} [Group E] [LinearOrder E] [MulLeftMono E]

/-- **Kernel Characterization of Algebraic Translation Number.** For a central positive cofinal
element `z` of a left-ordered group `E`, `algTranslationNumber z u = 0` holds if and only if
`z⁻¹ < u ^ n` and `u ^ n < z` for every positive natural number `n`. -/
theorem algTranslationNumber_eq_zero_iff {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : IsCofinal z) {u : E} :
    algTranslationNumber z u = 0 ↔ ∀ n : ℕ, 0 < n → z⁻¹ < u ^ n ∧ u ^ n < z := by
  refine ⟨fun hu n hn ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · by_contra hnot
    have hle : u ^ n ≤ z ^ (-1 : ℤ) := by simpa only [zpow_neg_one] using not_lt.mp hnot
    have hub := algTranslationNumber_le_div_of_pow_le_zpow hz hz1 hzc hn hle
    linarith [div_neg_of_neg_of_pos (by norm_num : ((-1 : ℤ) : ℝ) < 0) (Nat.cast_pos.mpr hn)]
  · by_contra hnot
    have hle : z ^ (1 : ℤ) ≤ u ^ n := by simpa only [zpow_one] using not_lt.mp hnot
    have hlb := div_le_algTranslationNumber_of_zpow_le_pow hz hz1 hzc hn hle
    linarith [div_pos (by norm_num : (0 : ℝ) < ((1 : ℤ) : ℝ)) (Nat.cast_pos.mpr hn)]
  · have ht_pos : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht_neg : Tendsto (fun n : ℕ ↦ (-1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds ht_pos
        ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
      (le_of_tendsto_of_tendsto ht_neg tendsto_const_nhds
        ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
    · have hle : u ^ n ≤ z ^ (1 : ℤ) := by simpa only [zpow_one] using (h n hn).2.le
      simpa only [Int.cast_one] using algTranslationNumber_le_div_of_pow_le_zpow hz hz1 hzc hn hle
    · have hle : z ^ (-1 : ℤ) ≤ u ^ n := by simpa only [zpow_neg_one] using (h n hn).1.le
      simpa only [Int.cast_neg, Int.cast_one] using
        div_le_algTranslationNumber_of_zpow_le_pow hz hz1 hzc hn hle

end LeftOrderedKernel

section BiOrderedAlgTranslation
variable {E : Type*} [Group E] [LinearOrder E] [MulLeftMono E] [MulRightMono E]

private lemma mul_pow_le_pow_mul_of_comm_le {a b : E} (hab : a * b ≤ b * a) :
    ∀ k : ℕ, a * b ^ k ≤ b ^ k * a
  | 0 => by simp
  | k + 1 =>
    calc a * b ^ (k + 1) = (a * b ^ k) * b := by rw [pow_succ, mul_assoc]
      _ ≤ (b ^ k * a) * b := (mul_le_mul_iff_right b).mpr (mul_pow_le_pow_mul_of_comm_le hab k)
      _ = b ^ k * (a * b) := mul_assoc _ _ _
      _ ≤ b ^ k * (b * a) := (mul_le_mul_iff_left (b ^ k)).mpr hab
      _ = b ^ (k + 1) * a := by rw [pow_succ, mul_assoc]

private lemma pow_mul_pow_le_mul_pow_of_comm_le {a b : E} (hab : a * b ≤ b * a) :
    ∀ n : ℕ, a ^ n * b ^ n ≤ (a * b) ^ n
  | 0 => by simp
  | n + 1 =>
    calc a ^ (n + 1) * b ^ (n + 1)
        = a ^ n * (a * b ^ n) * b := by rw [pow_succ a n, pow_succ b n]; group
      _ ≤ a ^ n * (b ^ n * a) * b := (mul_le_mul_iff_right b).mpr
          ((mul_le_mul_iff_left (a ^ n)).mpr (mul_pow_le_pow_mul_of_comm_le hab n))
      _ = (a ^ n * b ^ n) * (a * b) := by group
      _ ≤ (a * b) ^ n * (a * b) :=
          (mul_le_mul_iff_right (a * b)).mpr (pow_mul_pow_le_mul_pow_of_comm_le hab n)
      _ = (a * b) ^ (n + 1) := (pow_succ (a * b) n).symm

private lemma center_mul_le_mul_pow {z₁ z₂ a b : E} (hz₁ : z₁ ∈ Subgroup.center E)
    (hz₂ : z₂ ∈ Subgroup.center E) {n : ℕ} (ha : z₁ ≤ a ^ n) (hb : z₂ ≤ b ^ n) :
    z₁ * z₂ ≤ (a * b) ^ n := by
  rcases le_total (a * b) (b * a) with hab | hba
  · exact ((mul_le_mul_iff_right z₂).mpr ha |>.trans
      ((mul_le_mul_iff_left (a ^ n)).mpr hb)).trans (pow_mul_pow_le_mul_pow_of_comm_le hab n)
  · have hba_le : z₁ * z₂ ≤ (b * a) ^ n := by
      rw [← Subgroup.mem_center_iff.mp hz₁ z₂]
      exact ((mul_le_mul_iff_right z₁).mpr hb |>.trans
        ((mul_le_mul_iff_left (b ^ n)).mpr ha)).trans (pow_mul_pow_le_mul_pow_of_comm_le hba n)
    have hconj := (map_le_map_iff (OrderMonoidIso.conj a)).mpr hba_le
    have hlhs : OrderMonoidIso.conj a (z₁ * z₂) = z₁ * z₂ := by
      rw [OrderMonoidIso.conj_apply,
        Subgroup.mem_center_iff.mp (Subgroup.mul_mem _ hz₁ hz₂) a, mul_inv_cancel_right]
    have hrhs : OrderMonoidIso.conj a ((b * a) ^ n) = (a * b) ^ n := by
      rw [map_pow, OrderMonoidIso.conj_apply]; congr 1; group
    rwa [hlhs, hrhs] at hconj

private lemma center_mul_lt_mul_pow {z₁ z₂ a b : E} (hz₁ : z₁ ∈ Subgroup.center E)
    (hz₂ : z₂ ∈ Subgroup.center E) {n : ℕ} (ha : z₁ < a ^ n) (hb : z₂ < b ^ n) :
    z₁ * z₂ < (a * b) ^ n := by
  rcases le_total (a * b) (b * a) with hab | hba
  · exact ((mul_lt_mul_left ha z₂).trans (mul_lt_mul_right hb (a ^ n))).trans_le
      (pow_mul_pow_le_mul_pow_of_comm_le hab n)
  · have hba_lt : z₁ * z₂ < (b * a) ^ n := by
      rw [← Subgroup.mem_center_iff.mp hz₁ z₂]
      exact ((mul_lt_mul_left hb z₁).trans (mul_lt_mul_right ha (b ^ n))).trans_le
        (pow_mul_pow_le_mul_pow_of_comm_le hba n)
    have hconj := (OrderMonoidIso.conj a).strictMono hba_lt
    have hlhs : OrderMonoidIso.conj a (z₁ * z₂) = z₁ * z₂ := by
      rw [OrderMonoidIso.conj_apply,
        Subgroup.mem_center_iff.mp (Subgroup.mul_mem _ hz₁ hz₂) a, mul_inv_cancel_right]
    have hrhs : OrderMonoidIso.conj a ((b * a) ^ n) = (a * b) ^ n := by
      rw [map_pow, OrderMonoidIso.conj_apply]; congr 1; group
    rwa [hlhs, hrhs] at hconj

private lemma mul_pow_lt_center_mul {z₁ z₂ a b : E} (hz₁ : z₁ ∈ Subgroup.center E)
    (hz₂ : z₂ ∈ Subgroup.center E) {n : ℕ} (ha : a ^ n < z₁) (hb : b ^ n < z₂) :
    (a * b) ^ n < z₁ * z₂ := by
  have hinv := center_mul_lt_mul_pow (Subgroup.inv_mem _ hz₂) (Subgroup.inv_mem _ hz₁)
    (a := b⁻¹) (b := a⁻¹) (n := n)
    (by rw [inv_pow]; exact inv_lt_inv_iff.mpr hb) (by rw [inv_pow]; exact inv_lt_inv_iff.mpr ha)
  rw [← mul_inv_rev, ← mul_inv_rev, inv_pow] at hinv
  exact inv_lt_inv_iff.mp hinv

/-- **Additivity of Algebraic Translation Number in Bi-Ordered Groups.** For a central positive
cofinal element `z` of a bi-ordered group `E`, `algTranslationNumber z` is a group homomorphism to
`(ℝ, +)`. -/
theorem algTranslationNumber_mul_of_biOrdered {z : E} (hz : z ∈ Subgroup.center E) (hz1 : 1 < z)
    (hzc : IsCofinal z) (x y : E) :
    algTranslationNumber z (x * y) = algTranslationNumber z x + algTranslationNumber z y := by
  have hbounds : ∀ n : ℕ,
      cofinalFloor z (x ^ n) + cofinalFloor z (y ^ n) ≤ cofinalFloor z ((x * y) ^ n) ∧
        cofinalFloor z ((x * y) ^ n) ≤ cofinalFloor z (x ^ n) + cofinalFloor z (y ^ n) + 1 := by
    intro n
    set k := cofinalFloor z (x ^ n); set l := cofinalFloor z (y ^ n)
    have hlo : z ^ (k + l) ≤ (x * y) ^ n := by
      rw [zpow_add]
      exact center_mul_le_mul_pow (Subgroup.zpow_mem _ hz k) (Subgroup.zpow_mem _ hz l)
        (zpow_cofinalFloor_le hz1 hzc (x ^ n)) (zpow_cofinalFloor_le hz1 hzc (y ^ n))
    have hhi : (x * y) ^ n < z ^ (k + l + 2) := by
      have heq : z ^ (k + l + 2) = z ^ (k + 1) * z ^ (l + 1) := by
        rw [← zpow_add]; congr 1; omega
      rw [heq]
      exact mul_pow_lt_center_mul (Subgroup.zpow_mem _ hz (k + 1)) (Subgroup.zpow_mem _ hz (l + 1))
        (lt_zpow_cofinalFloor_add_one hz1 hzc (x ^ n))
        (lt_zpow_cofinalFloor_add_one hz1 hzc (y ^ n))
    have h1 := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp
      (hlo.trans_lt (lt_zpow_cofinalFloor_add_one hz1 hzc ((x * y) ^ n)))
    have h2 := (zpow_lt_zpow_iff_right_of_one_lt hz1).mp
      ((zpow_cofinalFloor_le hz1 hzc ((x * y) ^ n)).trans_lt hhi)
    omega
  have ht_xy := algTranslationNumber_tendsto hz hz1 hzc (x * y)
  have ht_sum := (algTranslationNumber_tendsto hz hz1 hzc x).add
    (algTranslationNumber_tendsto hz hz1 hzc y)
  refine le_antisymm ?_ ?_
  · have ht_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht_hi : Tendsto (fun n : ℕ ↦ (cofinalFloor z (x ^ n) : ℝ) / (n : ℝ) +
        (cofinalFloor z (y ^ n) : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) atTop
        (𝓝 (algTranslationNumber z x + algTranslationNumber z y)) := by
      simpa only [add_zero] using ht_sum.add ht_inv
    refine le_of_tendsto_of_tendsto ht_xy ht_hi ((eventually_gt_atTop 0).mono fun n _ ↦ ?_)
    have hle : (cofinalFloor z ((x * y) ^ n) : ℝ) ≤
        (cofinalFloor z (x ^ n) : ℝ) + (cofinalFloor z (y ^ n) : ℝ) + 1 := by
      exact_mod_cast (hbounds n).2
    exact (div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)).trans_eq (by ring)
  · refine le_of_tendsto_of_tendsto ht_sum ht_xy ((eventually_gt_atTop 0).mono fun n _ ↦ ?_)
    have hle : (cofinalFloor z (x ^ n) : ℝ) + (cofinalFloor z (y ^ n) : ℝ) ≤
        (cofinalFloor z ((x * y) ^ n) : ℝ) := by exact_mod_cast (hbounds n).1
    exact (add_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right hle (Nat.cast_nonneg n))

/-- **Monotonicity of Algebraic Translation Number in Bi-Ordered Groups.** For any `z : E` in a
bi-ordered group `E`, `algTranslationNumber z` is monotone. -/
theorem algTranslationNumber_monotone (z : E) : Monotone (algTranslationNumber z) := by
  intro x y hxy
  rw [algTranslationNumber_def, algTranslationNumber_def]
  set q : E → ℝ := fun g ↦ (cofinalFloor z g : ℝ)
  by_cases hqm : IsQuasimorphism q
  · by_cases hcond : 1 < z ∧ IsCofinal z
    · refine le_of_tendsto_of_tendsto (hqm.tendsto_homogenizeQuasimorphism x)
        (hqm.tendsto_homogenizeQuasimorphism y) (Eventually.of_forall fun n ↦ ?_)
      have hpow : x ^ n ≤ y ^ n := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simpa only [zpow_natCast] using
            (zpow_le_zpow_iff_left_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr hxy
      have hfl : (cofinalFloor z (x ^ n) : ℝ) ≤ (cofinalFloor z (y ^ n) : ℝ) := by
        exact_mod_cast cofinalFloor_mono hcond.1 hcond.2 hpow
      exact div_le_div_of_nonneg_right hfl (Nat.cast_nonneg n)
    · have hq0 : q = fun _ ↦ 0 := funext fun g ↦ by simp [q, cofinalFloor_def, hcond]
      have hx0 := tendsto_nhds_unique (hqm.tendsto_homogenizeQuasimorphism x)
        (by simp only [hq0, zero_div]; exact tendsto_const_nhds)
      have hy0 := tendsto_nhds_unique (hqm.tendsto_homogenizeQuasimorphism y)
        (by simp only [hq0, zero_div]; exact tendsto_const_nhds)
      rw [hx0, hy0]
  · rw [homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism hqm,
      homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism hqm]

end BiOrderedAlgTranslation
end Group

/-! ### Canonical lexicographic bi-circular order on `Γ × Multiplicative UnitAddCircle` and
`Γ × Circle` -/

namespace Order.Circular
section ProdCircleLexicographic

/-- Canonical linear order on each fiber `{p : Γ × Multiplicative UnitAddCircle // p.2.toAdd = c}`
induced by projecting onto the first coordinate `Γ`. -/
@[instance_reducible]
def prodUnitAddCircleFiberLinearOrder (Γ : Type*) [LinearOrder Γ] (c : UnitAddCircle) :
    LinearOrder {p : Γ × Multiplicative UnitAddCircle // p.2.toAdd = c} :=
  LinearOrder.lift' (fun u ↦ u.val.1) fun u v huv ↦
    Subtype.ext (Prod.ext huv (Multiplicative.toAdd.injective (u.property.trans v.property.symm)))

/-- Definitional unfolding of `Order.Circular.prodUnitAddCircleFiberLinearOrder`. -/
theorem prodUnitAddCircleFiberLinearOrder_def (Γ : Type*) [LinearOrder Γ] (c : UnitAddCircle) :
    prodUnitAddCircleFiberLinearOrder Γ c =
      LinearOrder.lift' (fun u ↦ u.val.1) fun u v huv ↦
        Subtype.ext (Prod.ext huv (Multiplicative.toAdd.injective
            (u.property.trans v.property.symm))) := rfl

@[simp, grind =]
theorem prodUnitAddCircleFiberLinearOrder_le_iff {Γ : Type*} [LinearOrder Γ] {c : UnitAddCircle}
    {u v : {p : Γ × Multiplicative UnitAddCircle // p.2.toAdd = c}} :
    @LE.le _ (prodUnitAddCircleFiberLinearOrder Γ c).toLE u v ↔ u.val.1 ≤ v.val.1 := Iff.rfl

/-- Canonical lexicographic `CircularOrder` on `Γ × Multiplicative UnitAddCircle` extending the
standard circular order on `UnitAddCircle` by the linear order on `Γ` along `p ↦ p.2.toAdd`. -/
@[instance_reducible]
noncomputable def prodUnitAddCircleCircularOrder (Γ : Type*) [LinearOrder Γ] :
    CircularOrder (Γ × Multiplicative UnitAddCircle) :=
  ((btw_isTotalCyclicOrder UnitAddCircle).lex
    (fun p : Γ × Multiplicative UnitAddCircle ↦ p.2.toAdd)
    (prodUnitAddCircleFiberLinearOrder Γ)).toCircularOrder

/-- Definitional unfolding of `Order.Circular.prodUnitAddCircleCircularOrder`. -/
theorem prodUnitAddCircleCircularOrder_def (Γ : Type*) [LinearOrder Γ] :
    prodUnitAddCircleCircularOrder Γ =
      ((btw_isTotalCyclicOrder UnitAddCircle).lex
        (fun p : Γ × Multiplicative UnitAddCircle ↦ p.2.toAdd)
        (prodUnitAddCircleFiberLinearOrder Γ)).toCircularOrder := rfl

/-- Homogeneous circular order cocycle on `Γ × Multiplicative UnitAddCircle` associated to
`prodUnitAddCircleCircularOrder Γ`. -/
noncomputable def prodUnitAddCircleCocycle (Γ : Type*) [LinearOrder Γ] :
    (Γ × Multiplicative UnitAddCircle) ×
      (Γ × Multiplicative UnitAddCircle) ×
      (Γ × Multiplicative UnitAddCircle) → ℤ :=
  @circularOrderCocycle (Γ × Multiplicative UnitAddCircle) (prodUnitAddCircleCircularOrder Γ)

/-- Definitional unfolding of `Order.Circular.prodUnitAddCircleCocycle`. -/
theorem prodUnitAddCircleCocycle_def (Γ : Type*) [LinearOrder Γ] :
    prodUnitAddCircleCocycle Γ =
      @circularOrderCocycle (Γ × Multiplicative UnitAddCircle)
        (prodUnitAddCircleCircularOrder Γ) := rfl

private lemma prodUnitAddCircle_fiberLE_iff {Γ : Type*} [LinearOrder Γ]
    (a b : Γ × Multiplicative UnitAddCircle) :
    fiberLE (fun p : Γ × Multiplicative UnitAddCircle ↦ p.2.toAdd)
      (fun c ↦ (prodUnitAddCircleFiberLinearOrder Γ c).toLE) a b ↔
      a.2 = b.2 ∧ a.1 ≤ b.1 :=
  ⟨fun ⟨h, hle⟩ ↦ ⟨Multiplicative.toAdd.injective h.symm, hle⟩,
    fun ⟨h2, hle⟩ ↦ ⟨congrArg Multiplicative.toAdd h2.symm, hle⟩⟩

/-- Explicit three-case characterization of strict cyclic betweenness in
`prodUnitAddCircleCircularOrder Γ`. -/
theorem prodUnitAddCircleCircularOrder_sbtw_iff {Γ : Type*} [LinearOrder Γ]
    (a b c : Γ × Multiplicative UnitAddCircle) :
    @SBtw.sbtw _ (prodUnitAddCircleCircularOrder Γ).toSBtw a b c ↔
      sbtw a.2.toAdd b.2.toAdd c.2.toAdd ∨
      ((a.2 = b.2 ∧ b.2 ≠ c.2 ∧ a.1 < b.1) ∨
       (b.2 = c.2 ∧ c.2 ≠ a.2 ∧ b.1 < c.1) ∨
       (c.2 = a.2 ∧ a.2 ≠ b.2 ∧ c.1 < a.1)) ∨
      (a.2 = b.2 ∧ b.2 = c.2 ∧
        ((a.1 < b.1 ∧ b.1 < c.1) ∨ (b.1 < c.1 ∧ c.1 < a.1) ∨ (c.1 < a.1 ∧ a.1 < b.1))) := by
  rcases a with ⟨γ₁, u₁⟩; rcases b with ⟨γ₂, u₂⟩; rcases c with ⟨γ₃, u₃⟩
  rw [prodUnitAddCircleCircularOrder_def, IsTotalCyclicOrder.toCircularOrder_sbtw_iff,
    lexCyclicOrder_iff, lexTwoFiberClause_iff, lexOneFiberClause_iff]
  simp only [prodUnitAddCircle_fiberLE_iff, Multiplicative.toAdd.injective.eq_iff,
    Multiplicative.toAdd.injective.ne_iff]
  rcases eq_or_ne u₁ u₂ with rfl | h12
  · rcases eq_or_ne u₁ u₃ with rfl | h13
    · have hbtw : btw u₁.toAdd u₁.toAdd u₁.toAdd := btw_refl _
      have hns : ¬ sbtw u₁.toAdd u₁.toAdd u₁.toAdd := sbtw_irrefl_left
      grind
    · have hbtw : btw u₁.toAdd u₁.toAdd u₃.toAdd := btw_refl_left _ _
      have hns : ¬ sbtw u₁.toAdd u₁.toAdd u₃.toAdd := sbtw_irrefl_left
      grind
  · rcases eq_or_ne u₂ u₃ with rfl | h23
    · have hbtw : btw u₁.toAdd u₂.toAdd u₂.toAdd := btw_refl_right _ _
      have hns : ¬ sbtw u₁.toAdd u₂.toAdd u₂.toAdd := sbtw_irrefl_right
      grind
    · rcases eq_or_ne u₃ u₁ with rfl | h31
      · have hbtw : btw u₃.toAdd u₂.toAdd u₃.toAdd := btw_refl_left_right _ _
        have hns : ¬ sbtw u₃.toAdd u₂.toAdd u₃.toAdd := sbtw_irrefl_left_right
        grind
      · have hsbtw_iff : btw u₁.toAdd u₂.toAdd u₃.toAdd ↔ sbtw u₁.toAdd u₂.toAdd u₃.toAdd := by
          rw [sbtw_iff_btw_and_ne]
          simp [Multiplicative.toAdd.injective.ne_iff, h12, h23, h31]
        grind

/-- Whenever `Γ` is a bi-ordered group, `prodUnitAddCircleCocycle Γ` is a bi-invariant circular
order cocycle on `Γ × Multiplicative UnitAddCircle`. -/
theorem isBiInvariantCircularOrder_prodUnitAddCircleCocycle (Γ : Type*) [Group Γ] [LinearOrder Γ]
    [MulLeftMono Γ] [MulRightMono Γ] :
    IsBiInvariantCircularOrder (prodUnitAddCircleCocycle Γ) := by
  let _ : CircularOrder (Γ × Multiplicative UnitAddCircle) := prodUnitAddCircleCircularOrder Γ
  rw [prodUnitAddCircleCocycle_def]
  have hsbtw_addLeft (c x y z : UnitAddCircle) : sbtw (c + x) (c + y) (c + z) ↔ sbtw x y z := by
    let e := (Dynamics.isOrientationPreservingCircleHomeo_addLeft c).circleOrderEquiv
    have he : ∀ u, e u = c + u := fun _ ↦ rfl
    simpa only [he] using e.map_sbtw_iff (a := x) (b := y) (c := z)
  refine isBiInvariantCircularOrder_circularOrderCocycle_iff.mpr ⟨?_, ?_⟩
  · intro h a b c
    simp only [prodUnitAddCircleCircularOrder_sbtw_iff, Prod.snd_mul, Prod.fst_mul, toAdd_mul,
      hsbtw_addLeft, mul_right_inj, ne_eq, mul_lt_mul_iff_left]
  · intro h a b c
    have hsbtw_rot (x y z : UnitAddCircle) :
        sbtw (x + h.2.toAdd) (y + h.2.toAdd) (z + h.2.toAdd) ↔ sbtw x y z := by
      simpa only [add_comm _ h.2.toAdd] using hsbtw_addLeft h.2.toAdd x y z
    simp only [prodUnitAddCircleCircularOrder_sbtw_iff, Prod.snd_mul, Prod.fst_mul, toAdd_mul,
      hsbtw_rot, mul_left_inj, ne_eq, mul_lt_mul_iff_right]

/-- Canonical multiplicative group isomorphism `Multiplicative UnitAddCircle ≃* Circle` induced by
`t + ℤ ↦ exp(2π i t)`. -/
noncomputable def unitAddCircleMulEquivCircle : Multiplicative UnitAddCircle ≃* Circle where
  toFun x := AddCircle.homeomorphCircle one_ne_zero x.toAdd
  invFun z := Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z)
  left_inv x := by simp
  right_inv z := by simp
  map_mul' x y := by simp [toAdd_mul, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]

/-- Definitional unfolding of `Order.Circular.unitAddCircleMulEquivCircle`. -/
theorem unitAddCircleMulEquivCircle_def :
    unitAddCircleMulEquivCircle =
      { toFun := fun x ↦ AddCircle.homeomorphCircle one_ne_zero x.toAdd
        invFun := fun z ↦ Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z)
        left_inv := fun x ↦ by simp
        right_inv := fun z ↦ by simp
        map_mul' := fun x y ↦ by
          simp [toAdd_mul, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add] } := rfl

/-- Forward evaluation of `unitAddCircleMulEquivCircle`. -/
theorem unitAddCircleMulEquivCircle_apply (x : Multiplicative UnitAddCircle) :
    unitAddCircleMulEquivCircle x = AddCircle.homeomorphCircle one_ne_zero x.toAdd := rfl

/-- Inverse evaluation of `unitAddCircleMulEquivCircle`. -/
@[simp, grind =]
theorem unitAddCircleMulEquivCircle_symm_apply (z : Circle) :
    unitAddCircleMulEquivCircle.symm z =
      Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z) := rfl

/-- Evaluation of `unitAddCircleMulEquivCircle` in terms of `AddCircle.toCircle`. -/
@[simp, grind =]
theorem unitAddCircleMulEquivCircle_eq_toCircle (x : Multiplicative UnitAddCircle) :
    unitAddCircleMulEquivCircle x = AddCircle.toCircle x.toAdd :=
  AddCircle.homeomorphCircle_apply one_ne_zero x.toAdd

/-- Canonical lexicographic `CircularOrder` on `Γ × Circle`, transported from
`prodUnitAddCircleCircularOrder Γ` along `unitAddCircleMulEquivCircle`. -/
@[instance_reducible]
noncomputable def prodCircleCircularOrder (Γ : Type*) [LinearOrder Γ] :
    CircularOrder (Γ × Circle) :=
  @CircularOrder.comap (Γ × Circle) (Γ × Multiplicative UnitAddCircle)
    (prodUnitAddCircleCircularOrder Γ)
    (fun p ↦ (p.1, unitAddCircleMulEquivCircle.symm p.2))
    (fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1
      (unitAddCircleMulEquivCircle.symm.injective (Prod.mk.inj h).2))

/-- Definitional unfolding of `Order.Circular.prodCircleCircularOrder`. -/
theorem prodCircleCircularOrder_def (Γ : Type*) [LinearOrder Γ] :
    prodCircleCircularOrder Γ =
      @CircularOrder.comap (Γ × Circle) (Γ × Multiplicative UnitAddCircle)
        (prodUnitAddCircleCircularOrder Γ)
        (fun p ↦ (p.1, unitAddCircleMulEquivCircle.symm p.2))
        (fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1
          (unitAddCircleMulEquivCircle.symm.injective (Prod.mk.inj h).2)) := rfl

/-- Homogeneous circular order cocycle on `Γ × Circle` associated to `prodCircleCircularOrder Γ`. -/
noncomputable def prodCircleCocycle (Γ : Type*) [LinearOrder Γ] :
    (Γ × Circle) × (Γ × Circle) × (Γ × Circle) → ℤ :=
  @circularOrderCocycle (Γ × Circle) (prodCircleCircularOrder Γ)

/-- Definitional unfolding of `Order.Circular.prodCircleCocycle`. -/
theorem prodCircleCocycle_def (Γ : Type*) [LinearOrder Γ] :
    prodCircleCocycle Γ = @circularOrderCocycle (Γ × Circle) (prodCircleCircularOrder Γ) := rfl

@[simp, grind =]
theorem prodCircleCocycle_apply {Γ : Type*} [LinearOrder Γ] (p₁ p₂ p₃ : Γ × Circle) :
    prodCircleCocycle Γ (p₁, p₂, p₃) =
      prodUnitAddCircleCocycle Γ
        ((p₁.1, unitAddCircleMulEquivCircle.symm p₁.2),
         (p₂.1, unitAddCircleMulEquivCircle.symm p₂.2),
         (p₃.1, unitAddCircleMulEquivCircle.symm p₃.2)) := rfl

/-- Whenever `Γ` is a bi-ordered group, `prodCircleCocycle Γ` is a bi-invariant circular order
cocycle on `Γ × Circle`. -/
theorem isBiInvariantCircularOrder_prodCircleCocycle (Γ : Type*) [Group Γ] [LinearOrder Γ]
    [MulLeftMono Γ] [MulRightMono Γ] :
    IsBiInvariantCircularOrder (prodCircleCocycle Γ) := by
  let e : (Γ × Circle) ≃* (Γ × Multiplicative UnitAddCircle) :=
    (MulEquiv.refl Γ).prodCongr unitAddCircleMulEquivCircle.symm
  exact (isBiInvariantCircularOrder_prodUnitAddCircleCocycle Γ).compHom_of_injective e e.injective

end ProdCircleLexicographic

/-! ### Świerczkowski's representation theorem -/

section Swierczkowski
universe u

section RationalCentralQuotient

private lemma center_commute {E : Type u} [Group E] {x : E} (hx : x ∈ Subgroup.center E) (y : E) :
    Commute y x :=
  Subgroup.mem_center_iff.mp hx y

private lemma rat_mul_common_den (q₁ q₂ : ℚ) :
    ((q₁.den * q₂.den : ℕ) : ℚ) * q₁ = ((q₁.num * q₂.den : ℤ) : ℚ) ∧
      ((q₁.den * q₂.den : ℕ) : ℚ) * q₂ = ((q₂.num * q₁.den : ℤ) : ℚ) := by
  have h1 : (q₁.den : ℚ) * q₁ = q₁.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q₁
  have h2 : (q₂.den : ℚ) * q₂ = q₂.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q₂
  constructor <;> push_cast
  · calc (q₁.den : ℚ) * q₂.den * q₁ = ((q₁.den : ℚ) * q₁) * q₂.den := by ring
      _ = q₁.num * q₂.den := by rw [h1]
  · calc (q₁.den : ℚ) * q₂.den * q₂ = ((q₂.den : ℚ) * q₂) * q₁.den := by ring
      _ = q₂.num * q₁.den := by rw [h2]

private lemma pow_den_eq_pow_of_rat_mul_eq {E : Type u} [Group E] {z : E}
    (hz : z ∈ Subgroup.center E) (p : E × Multiplicative ℚ) {n : ℕ} {m : ℤ}
    (hnm : (n : ℚ) * p.2.toAdd = (m : ℚ)) :
    (p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num) ^ n = (p.1 ^ n * z ^ m) ^ p.2.toAdd.den := by
  set q := p.2.toAdd
  have hq : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  have hint : (n : ℤ) * q.num = (q.den : ℤ) * m := by
    apply Rat.intCast_inj.mp; push_cast
    calc (n : ℚ) * (q.num : ℚ) = (n : ℚ) * ((q.den : ℚ) * q) := by rw [hq]
      _ = (q.den : ℚ) * ((n : ℚ) * q) := by ring
      _ = (q.den : ℚ) * (m : ℚ) := by rw [hnm]
  have hc1 := center_commute (Subgroup.zpow_mem _ hz q.num) (p.1 ^ q.den)
  have hc2 := center_commute (Subgroup.zpow_mem _ hz m) (p.1 ^ n)
  rw [hc1.mul_pow, hc2.mul_pow, ← pow_mul, ← pow_mul, mul_comm q.den n,
    ← zpow_natCast (z ^ q.num), ← zpow_natCast (z ^ m), ← zpow_mul, ← zpow_mul]
  congr 2; linarith

variable {E : Type u} [Group E] [LinearOrder E] [MulLeftMono E] [MulRightMono E]

private lemma eq_one_iff_of_rat_mul_eq {z : E} (hz : z ∈ Subgroup.center E)
    {p : E × Multiplicative ℚ} {n : ℕ} {m : ℤ} (hn : 0 < n)
    (hnm : (n : ℚ) * p.2.toAdd = (m : ℚ)) :
    p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num = 1 ↔ p.1 ^ n * z ^ m = 1 := by
  have hpow := pow_den_eq_pow_of_rat_mul_eq hz p hnm
  have hinj_n : Function.Injective (fun x : E ↦ x ^ n) := (pow_left_strictMono hn.ne').injective
  have hinj_d : Function.Injective (fun x : E ↦ x ^ p.2.toAdd.den) :=
    (pow_left_strictMono p.2.toAdd.pos.ne').injective
  calc p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num = 1
      ↔ (p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num) ^ n = 1 ^ n := hinj_n.eq_iff.symm
    _ ↔ (p.1 ^ n * z ^ m) ^ p.2.toAdd.den = 1 ^ p.2.toAdd.den := by rw [hpow, one_pow, one_pow]
    _ ↔ p.1 ^ n * z ^ m = 1 := hinj_d.eq_iff

private lemma one_lt_iff_of_rat_mul_eq {z : E} (hz : z ∈ Subgroup.center E)
    {p : E × Multiplicative ℚ} {n : ℕ} {m : ℤ} (hn : 0 < n)
    (hnm : (n : ℚ) * p.2.toAdd = (m : ℚ)) :
    1 < p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num ↔ 1 < p.1 ^ n * z ^ m := by
  have hpow := pow_den_eq_pow_of_rat_mul_eq hz p hnm
  have hsm_n : StrictMono (fun x : E ↦ x ^ n) := pow_left_strictMono hn.ne'
  have hsm_d : StrictMono (fun x : E ↦ x ^ p.2.toAdd.den) := pow_left_strictMono p.2.toAdd.pos.ne'
  calc 1 < p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num
      ↔ (1 : E) ^ n < (p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num) ^ n := hsm_n.lt_iff_lt.symm
    _ ↔ (1 : E) ^ p.2.toAdd.den < (p.1 ^ n * z ^ m) ^ p.2.toAdd.den := by
          rw [hpow, one_pow, one_pow]
    _ ↔ 1 < p.1 ^ n * z ^ m := hsm_d.lt_iff_lt

private lemma mem_center_of_ratRel {z : E} (hz : z ∈ Subgroup.center E)
    {p : E × Multiplicative ℚ} (hp : p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num = 1) :
    p.1 ∈ Subgroup.center E := by
  have hbi : Group.IsBiOrderable E :=
    Group.isBiOrderable_iff_exists_mulMono.mpr ⟨inferInstance, inferInstance, inferInstance⟩
  have _ : HasUniqueRoots E := hbi.hasUniqueRoots
  have hpow_eq : p.1 ^ p.2.toAdd.den = z ^ (-p.2.toAdd.num) := by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left hp
  rw [Subgroup.mem_center_iff]
  intro y
  exact (Commute.of_pow_left p.2.toAdd.pos.ne'
    (hpow_eq ▸ (center_commute (Subgroup.zpow_mem _ hz (-p.2.toAdd.num)) y).symm)).eq.symm

private def ratCentralSubgroup {z : E} (hz : z ∈ Subgroup.center E) :
    Subgroup (E × Multiplicative ℚ) where
  carrier := {p | p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num = 1}
  one_mem' := by change (1 : E) ^ (0 : ℚ).den * z ^ (0 : ℚ).num = 1; simp
  mul_mem' {u v} hu hv := by
    set q₁ := u.2.toAdd; set q₂ := v.2.toAdd; set n : ℕ := q₁.den * q₂.den
    have hn : 0 < n := Nat.mul_pos q₁.pos q₂.pos
    obtain ⟨hm₁, hm₂⟩ := rat_mul_common_den q₁ q₂
    have hm : (n : ℚ) * (u * v).2.toAdd = ((q₁.num * q₂.den + q₂.num * q₁.den : ℤ) : ℚ) := by
      rw [Prod.snd_mul, toAdd_mul, mul_add, hm₁, hm₂]; push_cast; ring
    have hu' := (eq_one_iff_of_rat_mul_eq hz hn hm₁).mp hu
    have hv' := (eq_one_iff_of_rat_mul_eq hz hn hm₂).mp hv
    have hcomm_uv : (u.1 * v.1) ^ n = u.1 ^ n * v.1 ^ n :=
      ((center_commute (mem_center_of_ratRel hz hu) v.1).symm).mul_pow n
    refine (eq_one_iff_of_rat_mul_eq hz hn hm).mpr ?_
    calc (u * v).1 ^ n * z ^ (q₁.num * q₂.den + q₂.num * q₁.den)
        = u.1 ^ n * v.1 ^ n * (z ^ (q₁.num * q₂.den) * z ^ (q₂.num * q₁.den)) := by
            rw [Prod.fst_mul, hcomm_uv, zpow_add]
      _ = u.1 ^ n * (z ^ (q₁.num * q₂.den) * v.1 ^ n) * z ^ (q₂.num * q₁.den) := by
            rw [← mul_assoc, mul_assoc (u.1 ^ n),
              Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz _) (v.1 ^ n), mul_assoc]
      _ = (u.1 ^ n * z ^ (q₁.num * q₂.den)) * (v.1 ^ n * z ^ (q₂.num * q₁.den)) := by group
      _ = 1 := by rw [hu', hv', mul_one]
  inv_mem' {u} hu := by
    set q := u.2.toAdd
    have hq : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
    have hm : (q.den : ℚ) * (u⁻¹).2.toAdd = ((-q.num : ℤ) : ℚ) := by
      rw [Prod.snd_inv, toAdd_inv, mul_neg, hq, Int.cast_neg]
    refine (eq_one_iff_of_rat_mul_eq hz q.pos hm).mpr ?_
    rw [Prod.fst_inv, inv_pow, zpow_neg,
      ← (center_commute (Subgroup.zpow_mem _ hz q.num) (u.1 ^ q.den)).mul_inv, hu, inv_one]

private instance instNormalRatCentralSubgroup {z : E} (hz : z ∈ Subgroup.center E) :
    (ratCentralSubgroup hz).Normal where
  conj_mem p hp g := by
    have hcp : p.1 ∈ Subgroup.center E := mem_center_of_ratRel hz hp
    have heq : g * p * g⁻¹ = p := by
      ext
      · simp only [Prod.fst_mul, Prod.fst_inv]
        rw [Subgroup.mem_center_iff.mp hcp g.1, mul_inv_cancel_right]
      · simp only [Prod.snd_mul, Prod.snd_inv, mul_comm g.2 p.2, mul_inv_cancel_right]
    rwa [heq]

private lemma zpow_neg_lt_pow_of_one_lt {z : E} (hz : z ∈ Subgroup.center E)
    {p : E × Multiplicative ℚ} (hp : 1 < p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num)
    {n : ℕ} {m : ℤ} (hn : 0 < n) (hnm : (n : ℚ) * p.2.toAdd = (m : ℚ)) :
    z ^ (-m) < p.1 ^ n := by
  have h := (mul_lt_mul_iff_right (z ^ (-m))).mpr ((one_lt_iff_of_rat_mul_eq hz hn hnm).mp hp)
  rwa [one_mul, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at h

private lemma ratCone_mul {z : E} (hz : z ∈ Subgroup.center E) {u v : E × Multiplicative ℚ}
    (hu : 1 < u.1 ^ u.2.toAdd.den * z ^ u.2.toAdd.num)
    (hv : 1 < v.1 ^ v.2.toAdd.den * z ^ v.2.toAdd.num) :
    1 < (u * v).1 ^ (u * v).2.toAdd.den * z ^ (u * v).2.toAdd.num := by
  set q₁ := u.2.toAdd; set q₂ := v.2.toAdd; set n : ℕ := q₁.den * q₂.den
  have hn : 0 < n := Nat.mul_pos q₁.pos q₂.pos
  obtain ⟨hm₁, hm₂⟩ := rat_mul_common_den q₁ q₂
  have hm : (n : ℚ) * (u * v).2.toAdd = ((q₁.num * q₂.den + q₂.num * q₁.den : ℤ) : ℚ) := by
    rw [Prod.snd_mul, toAdd_mul, mul_add, hm₁, hm₂]; push_cast; ring
  have hprod := Group.center_mul_lt_mul_pow
    (Subgroup.zpow_mem _ hz _) (Subgroup.zpow_mem _ hz _)
    (zpow_neg_lt_pow_of_one_lt hz hu hn hm₁) (zpow_neg_lt_pow_of_one_lt hz hv hn hm₂)
  rw [← zpow_add, ← neg_add] at hprod
  refine (one_lt_iff_of_rat_mul_eq hz hn hm).mpr ?_
  have hmul := (mul_lt_mul_iff_right (z ^ (q₁.num * q₂.den + q₂.num * q₁.den))).mpr hprod
  rwa [← zpow_add, neg_add_cancel, zpow_zero] at hmul

private noncomputable def ratQuotientBiPositiveCone {z : E} (hz : z ∈ Subgroup.center E) :
    Group.BiPositiveCone ((E × Multiplicative ℚ) ⧸ ratCentralSubgroup hz) :=
  QuotientGroup.biPositiveConeOfPreimage (N := ratCentralSubgroup hz)
    {p | 1 < p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num}
    (fun r hr hQ ↦ (hQ.ne' hr).elim)
    (ratCone_mul hz)
    (fun u huN ↦ by
      rcases lt_or_gt_of_ne (Ne.symm huN) with hpos | hneg
      · exact Or.inl hpos
      · refine Or.inr ?_
        set q := u.2.toAdd
        have hq : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
        have hm : (q.den : ℚ) * (u⁻¹).2.toAdd = ((-q.num : ℤ) : ℚ) := by
          rw [Prod.snd_inv, toAdd_inv, mul_neg, hq, Int.cast_neg]
        refine (one_lt_iff_of_rat_mul_eq hz q.pos hm).mpr ?_
        rw [Prod.fst_inv, inv_pow, zpow_neg,
          ← (center_commute (Subgroup.zpow_mem _ hz q.num) (u.1 ^ q.den)).mul_inv]
        exact Left.one_lt_inv_iff.mpr hneg)
    (fun v {u} hu ↦ by
      have hsnd : (v * u * v⁻¹).2 = u.2 := by
        simp only [Prod.snd_mul, Prod.snd_inv, mul_comm v.2 u.2, mul_inv_cancel_right]
      change 1 < (v * u * v⁻¹).1 ^ (v * u * v⁻¹).2.toAdd.den * z ^ (v * u * v⁻¹).2.toAdd.num
      rw [hsnd]
      have hconj_eq : (v * u * v⁻¹).1 ^ u.2.toAdd.den * z ^ u.2.toAdd.num =
          OrderMonoidIso.conj v.1 (u.1 ^ u.2.toAdd.den * z ^ u.2.toAdd.num) := by
        rw [map_mul, map_pow, OrderMonoidIso.conj_apply (f := v.1) (g := z ^ u.2.toAdd.num),
          Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz _) v.1, mul_inv_cancel_right]
        rfl
      rw [hconj_eq, ← map_one (OrderMonoidIso.conj v.1)]
      exact (OrderMonoidIso.conj v.1).strictMono hu)

private lemma mem_ratQuotientBiPositiveCone_of_one_lt {z : E} (hz : z ∈ Subgroup.center E)
    {p : E × Multiplicative ℚ} (hp : 1 < p.1 ^ p.2.toAdd.den * z ^ p.2.toAdd.num) :
    QuotientGroup.mk (s := ratCentralSubgroup hz) p ∈ ratQuotientBiPositiveCone hz := by
  rw [ratQuotientBiPositiveCone,
    QuotientGroup.mem_biPositiveConeOfPreimage_iff (hQ_mul := ratCone_mul hz)]
  exact ⟨p, hp, rfl⟩

end RationalCentralQuotient

private lemma prodUnitAddCircle_sbtw_of_real_chain {Γ : Type u} [One Γ] [LinearOrder Γ]
    {γ₁ γ₂ : Γ} {t₁ t₂ : ℝ} (ht1_nn : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2_le1 : t₂ ≤ 1)
    (h0 : t₁ = 0 → 1 < γ₁) (h12 : t₁ = t₂ → γ₁ < γ₂) (h1 : t₂ = 1 → γ₂ < 1) :
    @SBtw.sbtw _ (prodUnitAddCircleCircularOrder Γ).toSBtw
      (1, 1) (γ₁, Multiplicative.ofAdd (t₁ : UnitAddCircle))
      (γ₂, Multiplicative.ofAdd (t₂ : UnitAddCircle)) := by
  have hcoe_ne_zero : ∀ {r : ℝ}, 0 < r → r < 1 →
      (r : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle) := by
    intro r hr0 hr1 heq
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub r 0).mp heq
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  rw [prodUnitAddCircleCircularOrder_sbtw_iff]
  rcases ht1_nn.eq_or_lt with ht1_0 | ht1_pos
  · have ht1 : t₁ = 0 := ht1_0.symm
    have ha2 : (1 : Multiplicative UnitAddCircle) = Multiplicative.ofAdd (t₁ : UnitAddCircle) :=
      Multiplicative.toAdd.injective (by simp [ht1])
    rcases ht12.eq_or_lt with ht2_eq | ht1_lt_t2
    · have ht2 : t₂ = 0 := ht2_eq.symm.trans ht1
      exact Or.inr (Or.inr ⟨ha2, by simp [ht1, ht2], Or.inl ⟨h0 ht1, h12 ht2_eq⟩⟩)
    · rcases ht2_le1.eq_or_lt with ht2_1 | ht2_lt1
      · exact Or.inr (Or.inr ⟨ha2, Multiplicative.toAdd.injective
          (by simp [ht1, ht2_1, AddCircle.coe_period]), Or.inr (Or.inr ⟨h1 ht2_1, h0 ht1⟩)⟩)
      · refine Or.inr (Or.inl (Or.inl ⟨ha2, fun h ↦ hcoe_ne_zero (ht1 ▸ ht1_lt_t2) ht2_lt1 ?_,
          h0 ht1⟩))
        simpa [ht1] using (congrArg Multiplicative.toAdd h).symm
  · rcases (ht12.trans ht2_le1).eq_or_lt with ht1_1 | ht1_lt1
    · have ht2_1 : t₂ = 1 := le_antisymm ht2_le1 (ht1_1 ▸ ht12)
      exact Or.inr (Or.inr ⟨Multiplicative.toAdd.injective
        (by simp [ht1_1, AddCircle.coe_period]), by simp [ht1_1, ht2_1],
        Or.inr (Or.inl ⟨h12 (ht1_1.trans ht2_1.symm), h1 ht2_1⟩)⟩)
    · rcases ht12.eq_or_lt with ht12_eq | ht1_lt_t2
      · refine Or.inr (Or.inl (Or.inr (Or.inl ⟨by simp [ht12_eq], fun h ↦
          hcoe_ne_zero (ht12_eq ▸ ht1_pos) (ht12_eq ▸ ht1_lt1) ?_, h12 ht12_eq⟩)))
        simpa using congrArg Multiplicative.toAdd h
      · rcases ht2_le1.eq_or_lt with ht2_1 | ht2_lt1
        · refine Or.inr (Or.inl (Or.inr (Or.inr ⟨Multiplicative.toAdd.injective
            (by simp [ht2_1, AddCircle.coe_period]), fun h ↦ hcoe_ne_zero ht1_pos ht1_lt1 ?_,
            h1 ht2_1⟩)))
          simpa using (congrArg Multiplicative.toAdd h).symm
        · refine Or.inl ((Dynamics.isPositivelyOrientedTriple_iff_sbtw _ _ _).mp ?_)
          exact ⟨0, t₁, t₂, by simp, rfl, rfl, ht1_pos, ht1_lt_t2, by linarith⟩

/-- **Świerczkowski's Representation Theorem (`UnitAddCircle` form).** For every group `G` equipped
with a bi-invariant circular order cocycle `φ`, there exist a bi-ordered group `Γ` in the same
universe and an injective group homomorphism `ι : G →* Γ × Multiplicative UnitAddCircle` pulling
`prodUnitAddCircleCocycle Γ` back to `φ`. -/
theorem exists_biOrdered_prod_unitAddCircle_embedding {G : Type u} [Group G]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ) :
    ∃ (Γ : Type u) (_ : Group Γ) (l : LinearOrder Γ),
      @MulLeftMono Γ _ l.toLE ∧ @MulRightMono Γ _ l.toLE ∧
      ∃ ι : G →* Γ × Multiplicative UnitAddCircle, Function.Injective ι ∧
        ∀ g₁ g₂ g₃ : G,
          φ (g₁, g₂, g₃) = @prodUnitAddCircleCocycle Γ l (ι g₁, ι g₂, ι g₃) := by
  let f : G → G → ℤ := ofHomCircularOrder φ
  have hf : IsInhomCircularOrder f := hφ.isLeftInvariantCircularOrder.isInhomCircularOrder_ofHom
  have _ : MulRightMono (CircularExtension f) :=
    CircularExtension.mulRightMono_of_isBiInvariantCircularOrder hφ
  set z : CircularExtension f := CircularExtension.centralGen f
  have hzc_mem : z ∈ Subgroup.center (CircularExtension f) :=
    CircularExtension.centralGen_mem_center
  have hz1 : 1 < z := CircularExtension.one_lt_centralGen
  have hzc : Group.IsCofinal z := CircularExtension.isCofinal_centralGen
  let N := ratCentralSubgroup hzc_mem
  let Γ : Type u := (CircularExtension f × Multiplicative ℚ) ⧸ N
  let B : Group.BiPositiveCone Γ := ratQuotientBiPositiveCone hzc_mem
  let l : LinearOrder Γ := B.toLeftPositiveCone.toLinearOrder
  have hML : @MulLeftMono Γ _ l.toLE := B.toLeftPositiveCone.mulLeftMono_toLinearOrder
  have hMR : @MulRightMono Γ _ l.toLE := B.mulRightMono_toLinearOrder
  let _ : LinearOrder Γ := l; have _ : MulLeftMono Γ := hML; have _ : MulRightMono Γ := hMR
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  have hπ_one : π 1 = 1 := by simpa using LinearMap.congr_fun hπ (1 : ℚ)
  set τ : CircularExtension f → ℝ := Group.algTranslationNumber z
  have hτ_mul : ∀ x y, τ (x * y) = τ x + τ y :=
    Group.algTranslationNumber_mul_of_biOrdered hzc_mem hz1 hzc
  have hτ_inv : ∀ x, τ x⁻¹ = -τ x := Group.algTranslationNumber_inv hzc_mem hz1 hzc
  have hτ_zpow : ∀ k : ℤ, τ (z ^ k) = k := Group.algTranslationNumber_zpow hzc_mem hz1 hzc
  have hτ_one : τ 1 = 0 := Group.algTranslationNumber_one z
  have hτ_z : τ z = 1 := Group.algTranslationNumber_self hzc_mem hz1 hzc
  let β_tilde : CircularExtension f →* Γ :=
    { toFun := fun x ↦ QuotientGroup.mk (s := N) (x, Multiplicative.ofAdd (-π (τ x)))
      map_one' := by simp only [hτ_one, map_zero, neg_zero, ofAdd_zero]; rfl
      map_mul' := fun x y ↦ by
        rw [← QuotientGroup.mk_mul]; congr 1
        refine Prod.ext rfl (Multiplicative.toAdd.injective ?_)
        simp only [Prod.snd_mul, toAdd_mul, toAdd_ofAdd, hτ_mul x y, map_add]; ring }
  have hβ_z : β_tilde z = 1 := by
    change QuotientGroup.mk (s := N) (z, Multiplicative.ofAdd (-π (τ z))) = 1
    rw [hτ_z, hπ_one, QuotientGroup.eq_one_iff]
    change z ^ ((-1 : ℚ).den) * z ^ ((-1 : ℚ).num) = 1
    have hden : (-1 : ℚ).den = 1 := rfl
    have hnum : (-1 : ℚ).num = -1 := rfl
    rw [hden, hnum, pow_one, zpow_neg_one, mul_inv_cancel]
  let α_tilde : CircularExtension f →* Multiplicative UnitAddCircle :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((τ x : ℝ) : UnitAddCircle)
      map_one' := by simp [hτ_one]
      map_mul' := fun x y ↦ by rw [hτ_mul x y, AddCircle.coe_add, ofAdd_add] }
  have hα_z : α_tilde z = 1 := by
    change Multiplicative.ofAdd ((τ z : ℝ) : UnitAddCircle) = 1
    rw [hτ_z, AddCircle.coe_period, ofAdd_zero]
  have hlift_mul : ∀ g₁ g₂ : G,
      (⟨0, g₁⟩ : CircularExtension f) * ⟨0, g₂⟩ = z ^ (f g₁ g₂) * ⟨0, g₁ * g₂⟩ := fun g₁ g₂ ↦ by
    rw [CircularExtension.centralGen_zpow]; ext <;> simp [hf.one_left]
  let β : G →* Γ :=
    { toFun := fun g ↦ β_tilde ⟨0, g⟩
      map_one' := β_tilde.map_one
      map_mul' := fun g₁ g₂ ↦ by
        have hm := β_tilde.map_mul ⟨0, g₁⟩ ⟨0, g₂⟩
        rw [hlift_mul, map_mul, map_zpow, hβ_z, one_zpow, one_mul] at hm; exact hm }
  let α : G →* Multiplicative UnitAddCircle :=
    { toFun := fun g ↦ α_tilde ⟨0, g⟩
      map_one' := α_tilde.map_one
      map_mul' := fun g₁ g₂ ↦ by
        have hm := α_tilde.map_mul ⟨0, g₁⟩ ⟨0, g₂⟩
        rw [hlift_mul, map_mul, map_zpow, hα_z, one_zpow, one_mul] at hm; exact hm }
  let ι₀ : G →* Γ × Multiplicative UnitAddCircle := MonoidHom.prod β α
  have hβ_pos_of_zero : ∀ u : CircularExtension f, τ u = 0 → 1 < u → 1 < β_tilde u := by
    intro u hτu hu
    rw [← Group.LeftPositiveCone.mem_ofLinearOrder_iff (G := Γ),
      B.toLeftPositiveCone.ofLinearOrder_toLinearOrder,
      Group.BiPositiveCone.mem_toLeftPositiveCone_iff]
    have hβu : β_tilde u = QuotientGroup.mk (s := N) (u, 1) := by
      change QuotientGroup.mk (s := N) (u, Multiplicative.ofAdd (-π (τ u))) = _
      rw [hτu, map_zero, neg_zero, ofAdd_zero]
    rw [hβu]
    exact mem_ratQuotientBiPositiveCone_of_one_lt hzc_mem
      (by change 1 < u ^ (0 : ℚ).den * z ^ (0 : ℚ).num; simpa using hu)
  have hβ_lt_iff_of_eq : ∀ x y : CircularExtension f, τ x = τ y →
      (x < y ↔ β_tilde x < β_tilde y) := by
    intro x y hτxy
    have hτ_diff : τ (x⁻¹ * y) = 0 := by rw [hτ_mul, hτ_inv, hτxy, neg_add_cancel]
    have hτ_diff' : τ (y⁻¹ * x) = 0 := by rw [hτ_mul, hτ_inv, hτxy, neg_add_cancel]
    refine ⟨fun hxy ↦ ?_, fun hβxy ↦ ?_⟩
    · have h1 := hβ_pos_of_zero (x⁻¹ * y) hτ_diff (lt_inv_mul_iff_lt.mpr hxy)
      rw [map_mul, map_inv] at h1; exact lt_inv_mul_iff_lt.mp h1
    · rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact hlt
      · exact (lt_irrefl _ hβxy).elim
      · have h1 := hβ_pos_of_zero (y⁻¹ * x) hτ_diff' (lt_inv_mul_iff_lt.mpr hgt)
        rw [map_mul, map_inv] at h1; exact (lt_asymm hβxy (lt_inv_mul_iff_lt.mp h1)).elim
  have hι_inj : Function.Injective ι₀ := by
    rw [injective_iff_map_eq_one]; intro g hg
    have hβg : β_tilde ⟨0, g⟩ = 1 := congrArg Prod.fst hg
    have hαg : ((τ ⟨0, g⟩ : ℝ) : UnitAddCircle) = (0 : ℝ) := by
      simpa [ι₀, α, α_tilde] using congrArg (Multiplicative.toAdd ∘ Prod.snd) hg
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (τ ⟨0, g⟩) 0).mp hαg
    have hτk : τ ⟨0, g⟩ = τ (z ^ k) := by rw [hτ_zpow]; linarith
    have hβk : β_tilde ⟨0, g⟩ = β_tilde (z ^ k) := by rw [hβg, map_zpow, hβ_z, one_zpow]
    have heq_E : (⟨0, g⟩ : CircularExtension f) = z ^ k := by
      rcases lt_trichotomy (⟨0, g⟩ : CircularExtension f) (z ^ k) with hlt | heq | hgt
      · exact (ne_of_lt ((hβ_lt_iff_of_eq _ _ hτk).mp hlt) hβk).elim
      · exact heq
      · exact (ne_of_gt ((hβ_lt_iff_of_eq _ _ hτk.symm).mp hgt) hβk).elim
    rw [CircularExtension.centralGen_zpow] at heq_E
    exact congrArg CircularExtension.g heq_E
  refine ⟨Γ, inferInstance, l, hML, hMR, ι₀, hι_inj, ?_⟩
  let ψ : G × G × G → ℤ := fun t ↦ prodUnitAddCircleCocycle Γ (ι₀ t.1, ι₀ t.2.1, ι₀ t.2.2)
  have hψ : IsLeftInvariantCircularOrder ψ :=
    ((isBiInvariantCircularOrder_prodUnitAddCircleCocycle Γ).compHom_of_injective
      ι₀ hι_inj).isLeftInvariantCircularOrder
  have hpos_imp : ∀ {g₁ g₂ : G}, g₁ ≠ 1 → g₂ ≠ 1 → g₁ ≠ g₂ → φ (1, g₁, g₂) = 1 →
      ψ (1, g₁, g₂) = 1 := by
    intro g₁ g₂ hg₁ hg₂ hg₁₂ hφ1
    set u₁ : CircularExtension f := ⟨0, g₁⟩; set u₂ : CircularExtension f := ⟨0, g₂⟩
    have h1_lt_u₁ : 1 < u₁ := CircularExtension.one_lt_iff.mpr (Or.inr ⟨rfl, hg₁⟩)
    have hu₁_lt_u₂ : u₁ < u₂ := by
      change u₁⁻¹ * u₂ ∈ CircularExtension.positiveCone f
      have hne_inv_mul : g₁⁻¹ * g₂ ≠ 1 := fun h ↦ hg₁₂ (inv_mul_eq_one.mp h)
      have hf1 : f g₁⁻¹ g₂ = 1 := by
        classical
        have hgi : g₁⁻¹ ≠ 1 := inv_ne_one.mpr hg₁
        have hφ_shift : φ (1, g₁⁻¹, g₁⁻¹ * g₂) = -1 := by
          have hm := hφ.map_mul_left g₁ 1 g₁⁻¹ (g₁⁻¹ * g₂)
          rw [mul_one, mul_inv_cancel, mul_inv_cancel_left] at hm
          rw [← hm, hφ.isCircularOrderCocycle.swap_fst_snd, hφ1]
        simp only [f, ofHomCircularOrder_def, hgi, hg₂, hne_inv_mul, or_self, ↓reduceIte,
          hφ_shift]; omega
      rw [CircularExtension.mem_positiveCone_iff]
      refine Or.inr ⟨?_, hne_inv_mul⟩
      simp only [u₁, u₂, CircularExtension.mul_z, CircularExtension.inv_z,
        CircularExtension.inv_g, hf.mul_inv_eq_one g₁ hg₁, hf1]; omega
    have hu₂_lt_z : u₂ < z := by
      simpa [u₂] using (CircularExtension.centralGen_zpow_le_and_lt u₂).2
    have hmono := Group.algTranslationNumber_monotone z
    change @circularOrderCocycle _ (prodUnitAddCircleCircularOrder Γ)
      (ι₀ 1, ι₀ g₁, ι₀ g₂) = 1
    rw [@circularOrderCocycle_eq_one_iff _ (prodUnitAddCircleCircularOrder Γ)]
    have hι1 : ι₀ 1 = (1, 1) := map_one ι₀
    rw [hι1]
    exact prodUnitAddCircle_sbtw_of_real_chain (hτ_one ▸ hmono h1_lt_u₁.le)
      (hmono hu₁_lt_u₂.le) (hτ_z ▸ hmono hu₂_lt_z.le)
      (fun ht1 ↦ by
        rw [← β_tilde.map_one]
        exact (hβ_lt_iff_of_eq 1 u₁ (hτ_one.trans ht1.symm)).mp h1_lt_u₁)
      (fun ht12 ↦ (hβ_lt_iff_of_eq u₁ u₂ ht12).mp hu₁_lt_u₂)
      (fun ht2 ↦ by
        rw [← hβ_z]
        exact (hβ_lt_iff_of_eq u₂ z (ht2.trans hτ_z.symm)).mp hu₂_lt_z)
  intro g₁ g₂ g₃
  change φ (g₁, g₂, g₃) = ψ (g₁, g₂, g₃)
  have hshift_φ : φ (g₁, g₂, g₃) = φ (1, g₁⁻¹ * g₂, g₁⁻¹ * g₃) := by
    simpa only [inv_mul_cancel] using (hφ.map_mul_left g₁⁻¹ g₁ g₂ g₃).symm
  have hshift_ψ : ψ (g₁, g₂, g₃) = ψ (1, g₁⁻¹ * g₂, g₁⁻¹ * g₃) := by
    simpa only [inv_mul_cancel] using (hψ.map_mul_left g₁⁻¹ g₁ g₂ g₃).symm
  rw [hshift_φ, hshift_ψ]
  set a := g₁⁻¹ * g₂; set b := g₁⁻¹ * g₃
  rcases hφ.isCircularOrderCocycle.val_cases (1, a, b) with hn | h0 | hp
  · have hba_pos : φ (1, b, a) = 1 := by
      rw [hφ.isCircularOrderCocycle.swap_snd_thd 1 a b, hn]; rfl
    have hdiag : (1, b, a) ∉ tripleDiag G := fun hd ↦ by
      have := (hφ.isCircularOrderCocycle.eq_zero_iff (1, b, a)).mpr hd; omega
    simp only [mem_tripleDiag_iff, not_or] at hdiag
    have hψ_ba := hpos_imp (Ne.symm hdiag.1) (Ne.symm hdiag.2.2) hdiag.2.1 hba_pos
    rw [hn, hψ.isCircularOrderCocycle.swap_snd_thd 1 b a, hψ_ba]
  · rw [h0, (hψ.isCircularOrderCocycle.eq_zero_iff (1, a, b)).mpr
      ((hφ.isCircularOrderCocycle.eq_zero_iff (1, a, b)).mp h0)]
  · have hdiag : (1, a, b) ∉ tripleDiag G := fun hd ↦ by
      have := (hφ.isCircularOrderCocycle.eq_zero_iff (1, a, b)).mpr hd; omega
    simp only [mem_tripleDiag_iff, not_or] at hdiag
    rw [hp, hpos_imp (Ne.symm hdiag.1) (Ne.symm hdiag.2.2) hdiag.2.1 hp]

/-- **Świerczkowski's Representation Theorem (`Circle` form).** For every group `G` equipped with a
bi-invariant circular order cocycle `φ`, there exist a bi-ordered group `Γ` in the same universe and
an injective group homomorphism `ι : G →* Γ × Circle` pulling `prodCircleCocycle Γ` back to `φ`. -/
theorem exists_biOrdered_prod_circle_embedding {G : Type u} [Group G]
    {φ : G × G × G → ℤ} (hφ : IsBiInvariantCircularOrder φ) :
    ∃ (Γ : Type u) (_ : Group Γ) (l : LinearOrder Γ),
      @MulLeftMono Γ _ l.toLE ∧ @MulRightMono Γ _ l.toLE ∧
      ∃ ι : G →* Γ × Circle, Function.Injective ι ∧
        ∀ g₁ g₂ g₃ : G,
          φ (g₁, g₂, g₃) = @prodCircleCocycle Γ l (ι g₁, ι g₂, ι g₃) := by
  obtain ⟨Γ, _, l, hML, hMR, ι₀, hι₀, hcoc⟩ := exists_biOrdered_prod_unitAddCircle_embedding hφ
  let _ : LinearOrder Γ := l
  let e : (Γ × Multiplicative UnitAddCircle) ≃* (Γ × Circle) :=
    (MulEquiv.refl Γ).prodCongr unitAddCircleMulEquivCircle
  have he : ∀ p : Γ × Multiplicative UnitAddCircle,
      ((e p).1, unitAddCircleMulEquivCircle.symm (e p).2) = p :=
    fun p ↦ Prod.ext rfl (unitAddCircleMulEquivCircle.symm_apply_apply p.2)
  refine ⟨Γ, inferInstance, l, hML, hMR, e.toMonoidHom.comp ι₀, e.injective.comp hι₀, ?_⟩
  intro g₁ g₂ g₃
  rw [hcoc g₁ g₂ g₃]
  change prodUnitAddCircleCocycle Γ (ι₀ g₁, ι₀ g₂, ι₀ g₃) =
    prodCircleCocycle Γ (e (ι₀ g₁), e (ι₀ g₂), e (ι₀ g₃))
  rw [prodCircleCocycle_apply, he, he, he]

/-- **Świerczkowski's Embedding Corollary.** Every bi-circularly orderable group embeds via an
injective group homomorphism into `Γ × Circle` for some bi-ordered group `Γ` in the same
universe. -/
theorem IsBiCircularlyOrderable.exists_injective_monoidHom_prod_circle {G : Type u} [Group G]
    (hG : IsBiCircularlyOrderable G) :
    ∃ (Γ : Type u) (_ : Group Γ) (l : LinearOrder Γ),
      @MulLeftMono Γ _ l.toLE ∧ @MulRightMono Γ _ l.toLE ∧
      ∃ ι : G →* Γ × Circle, Function.Injective ι := by
  obtain ⟨φ, hφ⟩ := hG
  obtain ⟨Γ, _, l, hML, hMR, ι, hι, _⟩ := exists_biOrdered_prod_circle_embedding hφ
  exact ⟨Γ, inferInstance, l, hML, hMR, ι, hι⟩

/-- **Świerczkowski's Characterization of Bi-Circularly Orderable Groups.** A group `G` is
bi-circularly orderable if and only if it embeds into `Γ × Circle` for some bi-ordered group `Γ` in
the same universe. -/
theorem isBiCircularlyOrderable_iff_exists_injective_monoidHom_prod_circle {G : Type u} [Group G] :
    IsBiCircularlyOrderable G ↔
      ∃ (Γ : Type u) (_ : Group Γ) (l : LinearOrder Γ),
        @MulLeftMono Γ _ l.toLE ∧ @MulRightMono Γ _ l.toLE ∧
        ∃ ι : G →* Γ × Circle, Function.Injective ι := by
  refine ⟨IsBiCircularlyOrderable.exists_injective_monoidHom_prod_circle, ?_⟩
  rintro ⟨Γ, _, l, hML, hMR, ι, hι⟩
  let _ : LinearOrder Γ := l; have _ : MulLeftMono Γ := hML; have _ : MulRightMono Γ := hMR
  exact ⟨_, (isBiInvariantCircularOrder_prodCircleCocycle Γ).compHom_of_injective ι hι⟩

end Swierczkowski

/-! ### Sharpness and separation witnesses -/

section Witnesses

/-- Positive witness: `Circle` is bi-circularly orderable. -/
theorem isBiCircularlyOrderable_circle : IsBiCircularlyOrderable Circle :=
  ⟨_, (isBiInvariantCircularOrder_prodCircleCocycle (Multiplicative ℤ)).compHom_of_injective
    (MonoidHom.inr (Multiplicative ℤ) Circle) (Prod.mk_right_injective 1)⟩

/-- Torsion separation witness: `Circle` is not left-orderable (hence not bi-orderable), even though
`isBiCircularlyOrderable_circle` holds. -/
theorem not_isLeftOrderable_circle : ¬ Group.IsLeftOrderable Circle := by
  intro hLO
  have hne : (-1 : Circle) ≠ 1 := fun h ↦ by
    have hc : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val h
    norm_num at hc
  exact hne (hLO.pow_eq_one (by decide : (2 : ℕ) ≠ 0) (by simp))

/-- **Conjugation-Inversion Obstruction to Bi-Circular Orderability.** If `g : G` satisfies `g ≠ 1`,
`g ^ 2 ≠ 1`, and `h * g * h⁻¹ = g⁻¹` for some `h : G`, then `G` is not bi-circularly orderable. -/
theorem not_isBiCircularlyOrderable_of_conj_inv {G : Type*} [Group G] {g h : G}
    (hg1 : g ≠ 1) (hg2 : g ^ 2 ≠ 1) (hconj : h * g * h⁻¹ = g⁻¹) :
    ¬ IsBiCircularlyOrderable G := by
  rintro ⟨φ, hφ⟩
  have hggi : g ≠ g⁻¹ := fun heq ↦ hg2 (by rw [sq, ← mul_inv_cancel g]; exact congrArg (g * ·) heq)
  have hnot_diag : (1, g, g⁻¹) ∉ tripleDiag G := by
    simp only [mem_tripleDiag_iff, not_or]
    exact ⟨hg1.symm, hggi, (inv_ne_one.mpr hg1).symm⟩
  have hne0 : φ (1, g, g⁻¹) ≠ 0 :=
    fun h0 ↦ hnot_diag ((hφ.isCircularOrderCocycle.eq_zero_iff _).mp h0)
  have hconj_inv : h * g⁻¹ * h⁻¹ = g := by
    calc h * g⁻¹ * h⁻¹ = (h * g * h⁻¹)⁻¹ := by group
      _ = (g⁻¹)⁻¹ := by rw [hconj]
      _ = g := inv_inv g
  have hc := hφ.map_conj h 1 g g⁻¹
  rw [mul_one, mul_inv_cancel, hconj, hconj_inv,
    hφ.isCircularOrderCocycle.swap_snd_thd 1 g g⁻¹] at hc
  omega

private def signPow (k : ℤ) : ℤ := Units.val ((-1 : ℤˣ) ^ k)

private lemma signPow_zero : signPow 0 = 1 := rfl

private lemma signPow_one : signPow 1 = -1 := rfl

private lemma signPow_add (k l : ℤ) : signPow (k + l) = signPow k * signPow l := by
  simp only [signPow, zpow_add, Units.val_mul]

@[ext]
private structure KleinBottleGroup where
  a : ℤ
  b : ℤ

private instance instGroupKleinBottleGroup : Group KleinBottleGroup where
  mul x y := ⟨x.a + y.a, x.b + signPow x.a * y.b⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.a, -(signPow (-x.a) * x.b)⟩
  mul_assoc x y z := by
    ext
    · exact add_assoc _ _ _
    · change x.b + signPow x.a * y.b + signPow (x.a + y.a) * z.b =
        x.b + signPow x.a * (y.b + signPow y.a * z.b)
      rw [signPow_add]; ring
  one_mul x := by
    ext
    · exact zero_add x.a
    · change 0 + signPow 0 * x.b = x.b; rw [signPow_zero]; ring
  mul_one x := by
    ext
    · exact add_zero x.a
    · change x.b + signPow x.a * 0 = x.b; ring
  inv_mul_cancel x := by
    ext
    · exact neg_add_cancel x.a
    · change -(signPow (-x.a) * x.b) + signPow (-x.a) * x.b = 0; ring

private lemma isLeftOrderable_kleinBottleGroup : Group.IsLeftOrderable KleinBottleGroup := by
  refine Group.isLeftOrderable_iff_exists_leftPositiveCone.mpr
    ⟨{x : KleinBottleGroup | 0 < x.a ∨ (x.a = 0 ∧ 0 < x.b)}, ?_, ?_, ?_⟩
  · rintro x y (hxa | ⟨hxa, hxb⟩) (hya | ⟨hya, hyb⟩)
    · exact Or.inl (add_pos hxa hya)
    · exact Or.inl (by change 0 < x.a + y.a; omega)
    · exact Or.inl (by change 0 < x.a + y.a; omega)
    · refine Or.inr ⟨by change x.a + y.a = 0; omega, ?_⟩
      change 0 < x.b + signPow x.a * y.b
      rw [hxa, signPow_zero, one_mul]; exact add_pos hxb hyb
  · rintro (h | ⟨_, h⟩) <;> exact lt_irrefl 0 h
  · intro x
    rcases lt_trichotomy 0 x.a with hpos | ha0 | hneg
    · exact Or.inr (Or.inl (Or.inl hpos))
    · rcases lt_trichotomy 0 x.b with hbpos | hb0 | hbneg
      · exact Or.inr (Or.inl (Or.inr ⟨ha0.symm, hbpos⟩))
      · exact Or.inl (KleinBottleGroup.ext ha0.symm hb0.symm)
      · refine Or.inr (Or.inr (Or.inr ⟨by change -x.a = 0; omega, ?_⟩))
        change 0 < -(signPow (-x.a) * x.b)
        rw [← ha0, neg_zero, signPow_zero, one_mul]; omega
    · exact Or.inr (Or.inr (Or.inl (by change 0 < -x.a; omega)))

/-- **Circularly Orderable vs. Bi-Circularly Orderable Separation Witness.** There exists a group
(namely the Klein bottle group `ℤ ⋊_{-1} ℤ`) that is circularly orderable (in fact left-orderable)
yet not bi-circularly orderable. -/
theorem exists_isCircularlyOrderable_and_not_isBiCircularlyOrderable :
    ∃ (G : Type) (_ : Group G),
      IsCircularlyOrderable G ∧ ¬ IsBiCircularlyOrderable G := by
  refine ⟨KleinBottleGroup, inferInstance,
    isLeftOrderable_kleinBottleGroup.isCircularlyOrderable, ?_⟩
  refine not_isBiCircularlyOrderable_of_conj_inv (g := (⟨0, 1⟩ : KleinBottleGroup))
    (h := ⟨1, 0⟩) (fun h ↦ by cases h) (fun h ↦ ?_) ?_
  · have hb : ((⟨0, 1⟩ : KleinBottleGroup) ^ 2).b = 2 := by
      rw [sq]; change (1 : ℤ) + signPow 0 * 1 = 2; rw [signPow_zero]; rfl
    rw [h] at hb; cases hb
  · ext
    · rfl
    · change (0 + signPow 1 * 1) + signPow (1 + 0) * 0 = -(signPow (-0) * 1)
      rw [signPow_one, neg_zero, signPow_zero]; rfl

end Witnesses
end Order.Circular
