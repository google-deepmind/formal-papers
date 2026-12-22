module

public import PaperLib.Algebra.Order.OrderedGroup
public import Mathlib.GroupTheory.Finiteness

import Mathlib.Algebra.Module.PID
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Left-Orderable and Bi-Orderable Groups, Positive Cones, Conradian Orders, and Local Indicability

This file develops left-orderable and bi-orderable groups via invariant linear orders and strict
positive cones, functorial closure under embeddings and lexicographic products, torsion-freeness,
Conradian left-orders and Navas's $n = 2$ characterization, conjugation-swap obstructions to bi-
orderability, the Burns–Hale theorem via ultrafilters on finite subsets, local indicability, and the
Rhemtulla–Rolfsen / Brodskii–Levi theorem that every bi-orderable group is locally indicable.

## Main declarations

- `Prod.Lex.instMulLeftMonoOfStrictMono`, `Prod.Lex.instMulLeftStrictMono`,
  `Prod.Lex.instMulRightMonoOfStrictMono`, `Prod.Lex.instMulRightStrictMono`.
- `Group.IsLeftOrderable`, `Group.IsBiOrderable`, `Group.IsLeftPositiveCone`,
  `Group.IsBiPositiveCone`, `Group.IsLeftPositiveCone.linearOrder`,
  `Group.leftOrderEquivPositiveCone`, `Group.biOrderEquivPositiveCone`,
  `Group.IsLeftOrderable.isMulTorsionFree`.
- `Group.IsConradianOrder`, `Group.IsConradianOrderable`, `Group.isConradianOrder_iff_sq`,
  `Group.IsConradianOrder.of_biOrdered`, `Group.IsConradianOrder.of_isArchimedeanGroup`,
  `Group.not_conjNormal_strictMono_of_swap`, `Group.not_isBiOrderable_of_conj_swap`,
  `Group.exists_not_isConradianOrder`, `Group.exists_isLocallyIndicable_and_not_isBiOrderable`.
- `Group.isLeftOrderable_iff_finset_subsemigroup`, `Group.isLeftOrderable_iff_fg_quotient`,
  `Group.IsIndicable`, `Group.IsLocallyIndicable`, `Group.IsLocallyIndicable.isLeftOrderable`,
  `Group.IsIndicable.of_biOrdered_fg`, `Group.IsBiOrderable.isLocallyIndicable`.

## References

* Sang-hyun Kim, Nicolás Matte Bon, Mikael de la Salle, Michele Triestino, *Subexponential
  growth and $C^1$ actions on one-manifolds*, arXiv:2410.02614 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Prod.Lex
variable {α β : Type*}

/-- Left multiplication on `α ×ₗ β` is monotone when strict on `α` and monotone on `β`. -/
@[to_additive /-- Left addition on `α ×ₗ β` is monotone when strict on `α` and monotone on `β`. -/]
instance instMulLeftMonoOfStrictMono [Mul α] [LT α] [MulLeftStrictMono α]
    [Mul β] [LE β] [MulLeftMono β] :
    MulLeftMono (α ×ₗ β) where
  elim z _ _ hxy := (le_iff.mp hxy).elim
    (fun h ↦ le_iff.mpr (Or.inl (mul_lt_mul_right h (ofLex z).1))) fun ⟨h1, h2⟩ ↦
      le_iff.mpr (Or.inr ⟨by simp [h1], mul_le_mul_right h2 (ofLex z).2⟩)

/-- Left multiplication on `α ×ₗ β` is strictly monotone when strictly monotone on both factors. -/
@[to_additive
  /-- Left addition on `α ×ₗ β` is strictly monotone when strictly monotone on both factors. -/]
instance instMulLeftStrictMono [Mul α] [LT α] [MulLeftStrictMono α]
    [Mul β] [LT β] [MulLeftStrictMono β] : MulLeftStrictMono (α ×ₗ β) where
  elim z _ _ hxy := (lt_iff.mp hxy).elim
    (fun h ↦ lt_iff.mpr (Or.inl (mul_lt_mul_right h (ofLex z).1))) fun ⟨h1, h2⟩ ↦
      lt_iff.mpr (Or.inr ⟨by simp [h1], mul_lt_mul_right h2 (ofLex z).2⟩)

/-- Right multiplication on `α ×ₗ β` is monotone when strict on `α` and monotone on `β`. -/
@[to_additive /-- Right addition on `α ×ₗ β` is monotone when strict on `α` and monotone on `β`. -/]
instance instMulRightMonoOfStrictMono [Mul α] [LT α] [MulRightStrictMono α]
    [Mul β] [LE β] [MulRightMono β] :
    MulRightMono (α ×ₗ β) where
  elim z _ _ hxy := (le_iff.mp hxy).elim
    (fun h ↦ le_iff.mpr (Or.inl (mul_lt_mul_left h (ofLex z).1))) fun ⟨h1, h2⟩ ↦
      le_iff.mpr (Or.inr ⟨by simp [h1], mul_le_mul_left h2 (ofLex z).2⟩)

/-- Right multiplication on `α ×ₗ β` is strictly monotone when strictly monotone on both factors. -/
@[to_additive
  /-- Right addition on `α ×ₗ β` is strictly monotone when strictly monotone on both factors. -/]
instance instMulRightStrictMono [Mul α] [LT α] [MulRightStrictMono α]
    [Mul β] [LT β] [MulRightStrictMono β] : MulRightStrictMono (α ×ₗ β) where
  elim z _ _ hxy := (lt_iff.mp hxy).elim
    (fun h ↦ lt_iff.mpr (Or.inl (mul_lt_mul_left h (ofLex z).1))) fun ⟨h1, h2⟩ ↦
      lt_iff.mpr (Or.inr ⟨by simp [h1], mul_lt_mul_left h2 (ofLex z).2⟩)
end Prod.Lex

namespace Group
section OrderabilityAndCones
open scoped Pointwise

@[to_additive] private lemma mulLeftMono_of_strictMono {G : Type*} [Group G] (l : LinearOrder G)
    (h : @MulLeftStrictMono G _ l.toLT) : @MulLeftMono G _ l.toLE := by
  let _ := l; have _ := h
  exact ⟨fun c _ _ hab ↦ hab.lt_or_eq.elim (fun hlt ↦ (mul_lt_mul_right hlt c).le) (· ▸ le_rfl)⟩

@[to_additive] private lemma mulRightMono_of_strictMono {G : Type*} [Group G] (l : LinearOrder G)
    (h : @MulRightStrictMono G _ l.toLT) : @MulRightMono G _ l.toLE := by
  let _ := l; have _ := h
  exact ⟨fun c _ _ hab ↦ hab.lt_or_eq.elim (fun hlt ↦ (mul_lt_mul_left hlt c).le) (· ▸ le_rfl)⟩

/-- A group `G` is **left-orderable** if it admits a linear order with strictly monotone left
multiplication. -/
@[to_additive /-- An additive group `G` is **left-orderable** if it admits a linear order with
strictly monotone left addition. -/]
def IsLeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT

/-- Definitional unfolding of `Group.IsLeftOrderable`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsLeftOrderable`. -/]
theorem isLeftOrderable_def (G : Type*) [Group G] :
    IsLeftOrderable G = ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT := rfl

/-- Unfolding characterization of `Group.IsLeftOrderable`. -/
@[to_additive (attr := simp, grind =)
  /-- Unfolding characterization of `AddGroup.IsLeftOrderable`. -/]
theorem isLeftOrderable_iff {G : Type*} [Group G] :
    IsLeftOrderable G ↔ ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT := Iff.rfl

/-- Characterization of `Group.IsLeftOrderable` via weak left-monotonicity `MulLeftMono`. -/
@[to_additive
  /-- Characterization of `AddGroup.IsLeftOrderable` via weak left-monotonicity `AddLeftMono`. -/]
theorem isLeftOrderable_iff_exists_mulLeftMono {G : Type*} [Group G] :
    IsLeftOrderable G ↔ ∃ l : LinearOrder G, @MulLeftMono G _ l.toLE :=
  ⟨fun ⟨l, h⟩ ↦ ⟨l, mulLeftMono_of_strictMono l h⟩,
    fun ⟨l, h⟩ ↦ by let _ := l; have _ := h; exact ⟨l, inferInstance⟩⟩

/-- A group `G` is **bi-orderable** if it admits a linear order with strictly monotone left and
right multiplication. -/
@[to_additive /-- An additive group `G` is **bi-orderable** if it admits a linear order with
strictly monotone left and right addition. -/]
def IsBiOrderable (G : Type*) [Group G] : Prop :=
  ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT

/-- Definitional unfolding of `Group.IsBiOrderable`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsBiOrderable`. -/]
theorem isBiOrderable_def (G : Type*) [Group G] : IsBiOrderable G =
    ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT := rfl

/-- Unfolding characterization of `Group.IsBiOrderable`. -/
@[to_additive (attr := simp, grind =)
  /-- Unfolding characterization of `AddGroup.IsBiOrderable`. -/]
theorem isBiOrderable_iff {G : Type*} [Group G] :
    IsBiOrderable G ↔
      ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT := Iff.rfl

/-- Characterization of `Group.IsBiOrderable` via `MulLeftMono` and `MulRightMono`. -/
@[to_additive
  /-- Characterization of `AddGroup.IsBiOrderable` via `AddLeftMono` and `AddRightMono`. -/]
theorem isBiOrderable_iff_exists_mulMono {G : Type*} [Group G] :
    IsBiOrderable G ↔ ∃ l : LinearOrder G, @MulLeftMono G _ l.toLE ∧ @MulRightMono G _ l.toLE :=
  ⟨fun ⟨l, hL, hR⟩ ↦ ⟨l, mulLeftMono_of_strictMono l hL, mulRightMono_of_strictMono l hR⟩,
    fun ⟨l, hL, hR⟩ ↦ by
      let _ := l; have _ := hL; have _ := hR; exact ⟨l, inferInstance, inferInstance⟩⟩

/-- Every bi-orderable group is left-orderable. -/
@[to_additive /-- Every bi-orderable additive group is left-orderable. -/]
theorem IsBiOrderable.isLeftOrderable {G : Type*} [Group G] (h : IsBiOrderable G) :
    IsLeftOrderable G := let ⟨l, hL, _⟩ := h; ⟨l, hL⟩

/-- A subset `P` of a group `G` is a **left positive cone** if it is closed under multiplication,
excludes `1`, and partitions `G \ {1}` into `P` and `P⁻¹`. -/
@[to_additive /-- A subset `P` of an additive group `G` is a **left positive cone** if it is closed
under addition, excludes `0`, and partitions `G \ {0}` into `P` and `-P`. -/]
def IsLeftPositiveCone {G : Type*} [Group G] (P : Set G) : Prop :=
  (∀ ⦃a b : G⦄, a ∈ P → b ∈ P → a * b ∈ P) ∧ (1 : G) ∉ P ∧ ∀ g : G, g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P

/-- Definitional unfolding of `Group.IsLeftPositiveCone`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsLeftPositiveCone`. -/]
theorem isLeftPositiveCone_def {G : Type*} [Group G] (P : Set G) :
    IsLeftPositiveCone P = ((∀ ⦃a b : G⦄, a ∈ P → b ∈ P → a * b ∈ P) ∧
      (1 : G) ∉ P ∧ ∀ g : G, g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P) := rfl

/-- Unfolding characterization of `Group.IsLeftPositiveCone`. -/
@[to_additive (attr := simp, grind =)
  /-- Unfolding characterization of `AddGroup.IsLeftPositiveCone`. -/]
theorem isLeftPositiveCone_iff {G : Type*} [Group G] {P : Set G} :
    IsLeftPositiveCone P ↔ (∀ ⦃a b : G⦄, a ∈ P → b ∈ P → a * b ∈ P) ∧
      (1 : G) ∉ P ∧ ∀ g : G, g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P := Iff.rfl

/-- A subset `P` of a group `G` is a **bi-positive cone** if it is a conjugation-invariant left
positive cone. -/
@[to_additive /-- A subset `P` of an additive group `G` is a **bi-positive cone** if it is a
conjugation-invariant left positive cone. -/]
def IsBiPositiveCone {G : Type*} [Group G] (P : Set G) : Prop :=
  IsLeftPositiveCone P ∧ ∀ (g : G) ⦃a : G⦄, a ∈ P → g * a * g⁻¹ ∈ P

/-- Definitional unfolding of `Group.IsBiPositiveCone`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsBiPositiveCone`. -/]
theorem isBiPositiveCone_def {G : Type*} [Group G] (P : Set G) :
    IsBiPositiveCone P = (IsLeftPositiveCone P ∧ ∀ (g : G) ⦃a : G⦄, a ∈ P → g * a * g⁻¹ ∈ P) := rfl

/-- Unfolding characterization of `Group.IsBiPositiveCone`. -/
@[to_additive (attr := simp, grind =)
  /-- Unfolding characterization of `AddGroup.IsBiPositiveCone`. -/]
theorem isBiPositiveCone_iff {G : Type*} [Group G] {P : Set G} :
    IsBiPositiveCone P ↔ IsLeftPositiveCone P ∧ ∀ (g : G) ⦃a : G⦄, a ∈ P → g * a * g⁻¹ ∈ P :=
  Iff.rfl

variable {G H : Type*} [Group G] [Group H]

/-- A left positive cone is closed under multiplication. -/
@[to_additive /-- An additive left positive cone is closed under addition. -/]
theorem IsLeftPositiveCone.mul_mem {P : Set G} (hP : IsLeftPositiveCone P) {a b : G}
    (ha : a ∈ P) (hb : b ∈ P) : a * b ∈ P := hP.1 ha hb

/-- A left positive cone does not contain `1`. -/
@[to_additive /-- An additive left positive cone does not contain `0`. -/]
theorem IsLeftPositiveCone.one_notMem {P : Set G} (hP : IsLeftPositiveCone P) :
    (1 : G) ∉ P := hP.2.1

/-- Trichotomy for a left positive cone: every element satisfies `g = 1`, `g ∈ P`, or `g⁻¹ ∈ P`. -/
@[to_additive
  /-- Trichotomy for an additive left positive cone: every element satisfies `g = 0`, `g ∈ P`, or
  `-g ∈ P`. -/]
theorem IsLeftPositiveCone.trichotomy {P : Set G} (hP : IsLeftPositiveCone P)
    (g : G) : g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P := hP.2.2 g

/-- If `g` lies in a left positive cone `P`, then `g⁻¹ ∉ P`. -/
@[to_additive /-- If `g` lies in an additive left positive cone `P`, then `-g ∉ P`. -/]
theorem IsLeftPositiveCone.inv_notMem {P : Set G} (hP : IsLeftPositiveCone P)
    {g : G} (hg : g ∈ P) : g⁻¹ ∉ P :=
  fun hinv ↦ hP.one_notMem (mul_inv_cancel g ▸ hP.mul_mem hg hinv)

/-- Pointwise set-algebraic characterization of `Group.IsLeftPositiveCone`. -/
@[to_additive /-- Pointwise set-algebraic characterization of `AddGroup.IsLeftPositiveCone`. -/]
theorem isLeftPositiveCone_iff_mul_subset {P : Set G} :
    IsLeftPositiveCone P ↔ P * P ⊆ P ∧ P ∪ P⁻¹ ∪ {1} = Set.univ ∧ P ∩ P⁻¹ = ∅ := by
  refine ⟨fun hP ↦ ⟨Set.mul_subset_iff.mpr fun _ ha _ hb ↦ hP.mul_mem ha hb,
      Set.eq_univ_of_forall fun g ↦ (hP.trichotomy g).elim3 (fun h ↦ Or.inr (h ▸ rfl))
        (Or.inl ∘ Or.inl) (fun h ↦ Or.inl (Or.inr (Set.mem_inv.mpr h))),
      Set.eq_empty_iff_forall_notMem.mpr fun g ⟨hg, hginv⟩ ↦
        hP.inv_notMem hg (Set.mem_inv.mp hginv)⟩, ?_⟩
  rintro ⟨hmul, huniv, hdisj⟩
  refine ⟨fun a b ha hb ↦ hmul (Set.mul_mem_mul ha hb), fun h1 ↦ ?_, fun g ↦ ?_⟩
  · have hmem : (1 : G) ∈ P ∩ P⁻¹ := ⟨h1, by simpa using h1⟩
    rw [hdisj] at hmem; exact hmem
  · rcases (huniv.symm ▸ Set.mem_univ g : g ∈ P ∪ P⁻¹ ∪ {1}) with (hgP | hgInv) | hg1
    · exact Or.inr (Or.inl hgP)
    · exact Or.inr (Or.inr (Set.mem_inv.mp hgInv))
    · exact Or.inl (Set.mem_singleton_iff.mp hg1)

/-- Any inclusion between left positive cones on `G` is an equality. -/
@[to_additive /-- Any inclusion between additive left positive cones on `G` is an equality. -/]
theorem IsLeftPositiveCone.eq_of_subset {P₁ P₂ : Set G} (hP₁ : IsLeftPositiveCone P₁)
    (hP₂ : IsLeftPositiveCone P₂) (hsub : P₁ ⊆ P₂) : P₁ = P₂ :=
  Set.Subset.antisymm hsub fun g hg₂ ↦ (hP₁.trichotomy g).elim
    (fun h1 ↦ False.elim (hP₂.one_notMem (h1 ▸ hg₂)))
    (Or.elim · id fun hginv₁ ↦ False.elim (hP₂.inv_notMem hg₂ (hsub hginv₁)))

/-- Every bi-positive cone is a left positive cone. -/
@[to_additive /-- Every additive bi-positive cone is an additive left positive cone. -/]
theorem IsBiPositiveCone.isLeftPositiveCone {P : Set G} (hP : IsBiPositiveCone P) :
    IsLeftPositiveCone P := hP.1

/-- A bi-positive cone is closed under conjugation `g * a * g⁻¹`. -/
@[to_additive /-- An additive bi-positive cone is closed under conjugation `g + a + -g`. -/]
theorem IsBiPositiveCone.conj_mem {P : Set G} (hP : IsBiPositiveCone P) (g : G)
    {a : G} (ha : a ∈ P) : g * a * g⁻¹ ∈ P := hP.2 g ha

/-- Canonical `LinearOrder` on `G` induced by a left positive cone `P`, declaring `a ≤ b` iff
`a = b ∨ a⁻¹ * b ∈ P` and `a < b` iff `a⁻¹ * b ∈ P`. -/
@[to_additive /-- Canonical `LinearOrder` on `G` induced by an additive left positive cone `P`. -/,
  instance_reducible]
noncomputable def IsLeftPositiveCone.linearOrder {P : Set G} (hP : IsLeftPositiveCone P) :
    LinearOrder G where
  le a b := a = b ∨ a⁻¹ * b ∈ P
  lt a b := a⁻¹ * b ∈ P
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab; · exact hbc
    rcases hbc with rfl | hbc; · exact Or.inr hab
    exact Or.inr ((by group : (a⁻¹ * b) * (b⁻¹ * c) = a⁻¹ * c) ▸ hP.mul_mem hab hbc)
  lt_iff_le_not_ge a b := by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hab, hba⟩ ↦ hab.resolve_left fun h1 ↦ hba (Or.inl h1.symm)⟩
    rintro (rfl | hba)
    · rw [inv_mul_cancel] at h; exact hP.one_notMem h
    · exact hP.inv_notMem h ((by group : (a⁻¹ * b)⁻¹ = b⁻¹ * a) ▸ hba)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab; · rfl
    rcases hba with rfl | hba; · rfl
    exact False.elim (hP.inv_notMem hab ((by group : (a⁻¹ * b)⁻¹ = b⁻¹ * a) ▸ hba))
  le_total a b := (hP.trichotomy (a⁻¹ * b)).elim3 (Or.inl ∘ Or.inl ∘ inv_mul_eq_one.mp)
    (Or.inl ∘ Or.inr) fun hinv ↦ Or.inr (Or.inr ((by group : (a⁻¹ * b)⁻¹ = b⁻¹ * a) ▸ hinv))
  toDecidableLE _ _ := Classical.dec _

/-- Unfolding `≤` for the linear order induced by a left positive cone `P`. -/
@[to_additive /-- Unfolding `≤` for the linear order induced by an additive left positive cone
`P`. -/]
theorem IsLeftPositiveCone.linearOrder_le_iff {P : Set G} (hP : IsLeftPositiveCone P)
    (a b : G) : hP.linearOrder.le a b ↔ a = b ∨ a⁻¹ * b ∈ P := Iff.rfl

/-- Unfolding `<` for the linear order induced by a left positive cone `P`. -/
@[to_additive /-- Unfolding `<` for the linear order induced by an additive left positive cone
`P`. -/]
theorem IsLeftPositiveCone.linearOrder_lt_iff {P : Set G} (hP : IsLeftPositiveCone P)
    (a b : G) : hP.linearOrder.lt a b ↔ a⁻¹ * b ∈ P := Iff.rfl

/-- Left multiplication is strictly monotone under `hP.linearOrder`. -/
@[to_additive /-- Left addition is strictly monotone under `hP.linearOrder`. -/]
theorem IsLeftPositiveCone.mulLeftStrictMono {P : Set G}
    (hP : IsLeftPositiveCone P) : @MulLeftStrictMono G _ hP.linearOrder.toLT :=
  ⟨fun c a b hab ↦ (IsLeftPositiveCone.linearOrder_lt_iff hP _ _).mpr <|
    (by group : (c * a)⁻¹ * (c * b) = a⁻¹ * b).symm ▸ hab⟩

/-- Left multiplication is monotone under `hP.linearOrder`. -/
@[to_additive /-- Left addition is monotone under `hP.linearOrder`. -/]
theorem IsLeftPositiveCone.mulLeftMono {P : Set G} (hP : IsLeftPositiveCone P) :
    @MulLeftMono G _ hP.linearOrder.toLE :=
  mulLeftMono_of_strictMono hP.linearOrder hP.mulLeftStrictMono

/-- Right multiplication is strictly monotone under `hP.isLeftPositiveCone.linearOrder`. -/
@[to_additive /-- Right addition is strictly monotone under `hP.isLeftPositiveCone.linearOrder`. -/]
theorem IsBiPositiveCone.mulRightStrictMono {P : Set G} (hP : IsBiPositiveCone P) :
    @MulRightStrictMono G _ hP.isLeftPositiveCone.linearOrder.toLT :=
  ⟨fun c a b hab ↦ (IsLeftPositiveCone.linearOrder_lt_iff hP.1 _ _).mpr <|
    (by group : c⁻¹ * (a⁻¹ * b) * (c⁻¹)⁻¹ = (a * c)⁻¹ * (b * c)) ▸ hP.conj_mem c⁻¹ hab⟩

/-- Right multiplication is monotone under `hP.isLeftPositiveCone.linearOrder`. -/
@[to_additive /-- Right addition is monotone under `hP.isLeftPositiveCone.linearOrder`. -/]
theorem IsBiPositiveCone.mulRightMono {P : Set G} (hP : IsBiPositiveCone P) :
    @MulRightMono G _ hP.isLeftPositiveCone.linearOrder.toLE :=
  mulRightMono_of_strictMono hP.isLeftPositiveCone.linearOrder hP.mulRightStrictMono

/-- In any left-ordered group, `{g : G | 1 < g}` is a left positive cone. -/
@[to_additive /-- In any left-ordered additive group, `{g : G | 0 < g}` is a left positive cone. -/]
theorem isLeftPositiveCone_Ioi_one [LinearOrder G] [MulLeftMono G] :
    IsLeftPositiveCone {g : G | (1 : G) < g} :=
  ⟨fun _ _ ha hb ↦ one_lt_mul' ha hb, lt_irrefl 1, fun g ↦
    (lt_trichotomy 1 g).elim3 (Or.inr ∘ Or.inl) (Or.inl ∘ Eq.symm)
      (Or.inr ∘ Or.inr ∘ Left.one_lt_inv_iff.mpr)⟩

/-- In any bi-ordered group, `{g : G | 1 < g}` is a bi-positive cone. -/
@[to_additive /-- In any bi-ordered additive group, `{g : G | 0 < g}` is a bi-positive cone. -/]
theorem isBiPositiveCone_Ioi_one [LinearOrder G] [MulLeftMono G] [MulRightMono G] :
    IsBiPositiveCone {g : G | (1 : G) < g} :=
  ⟨isLeftPositiveCone_Ioi_one, fun g _ ha ↦ by
    simpa only [Set.mem_ofPred_eq, map_one, OrderMonoidIso.conj_apply] using
      (OrderMonoidIso.conj g).strictMono ha⟩

/-- A group is left-orderable if and only if it admits a left positive cone. -/
@[to_additive
  /-- An additive group is left-orderable if and only if it admits a left positive cone. -/]
theorem isLeftOrderable_iff_exists_leftPositiveCone :
    IsLeftOrderable G ↔ ∃ P : Set G, IsLeftPositiveCone P := by
  refine ⟨fun ⟨l, hL⟩ ↦ ?_, fun ⟨P, hP⟩ ↦ ⟨hP.linearOrder, hP.mulLeftStrictMono⟩⟩
  let _ := l; have _ := mulLeftMono_of_strictMono l hL
  exact ⟨{g : G | 1 < g}, isLeftPositiveCone_Ioi_one⟩

/-- A group is bi-orderable if and only if it admits a bi-positive cone. -/
@[to_additive
  /-- An additive group is bi-orderable if and only if it admits a bi-positive cone. -/]
theorem isBiOrderable_iff_exists_biPositiveCone :
    IsBiOrderable G ↔ ∃ P : Set G, IsBiPositiveCone P := by
  refine ⟨fun ⟨l, hL, hR⟩ ↦ ?_, fun ⟨P, hP⟩ ↦ ⟨hP.isLeftPositiveCone.linearOrder,
    hP.isLeftPositiveCone.mulLeftStrictMono, hP.mulRightStrictMono⟩⟩
  let _ := l; have _ := mulLeftMono_of_strictMono l hL; have _ := mulRightMono_of_strictMono l hR
  exact ⟨{g : G | 1 < g}, isBiPositiveCone_Ioi_one⟩

/-- Canonical bijection between left-invariant linear orders on `G` and left positive cones on `G`.
-/
@[to_additive /-- Canonical bijection between left-invariant linear orders on `G` and additive left
positive cones on `G`. -/]
noncomputable def leftOrderEquivPositiveCone :
    {l : LinearOrder G // @MulLeftStrictMono G _ l.toLT} ≃ {P : Set G // IsLeftPositiveCone P} where
  toFun l := ⟨{g : G | l.val.lt 1 g}, by
    let _ := l.val; have _ :=
        mulLeftMono_of_strictMono l.val l.property; exact isLeftPositiveCone_Ioi_one⟩
  invFun P := ⟨P.property.linearOrder, P.property.mulLeftStrictMono⟩
  left_inv l := Subtype.ext <| by
    let _ := l.val; have _ := mulLeftMono_of_strictMono l.val l.property
    exact LinearOrder.ext_lt fun _ _ ↦ lt_inv_mul_iff_lt
  right_inv P := Subtype.ext <| Set.ext fun g ↦ by change 1⁻¹ * g ∈ P.val ↔ g ∈ P.val; simp

/-- Forward evaluation of `Group.leftOrderEquivPositiveCone`. -/
@[to_additive (attr := simp, grind =)
  /-- Forward evaluation of `AddGroup.leftOrderEquivPositiveCone`. -/]
theorem coe_leftOrderEquivPositiveCone_apply
    (l : {l : LinearOrder G // @MulLeftStrictMono G _ l.toLT}) :
    ((leftOrderEquivPositiveCone l : {P : Set G // IsLeftPositiveCone P}) : Set G) =
      {g : G | l.val.lt 1 g} := rfl

/-- Inverse evaluation of `Group.leftOrderEquivPositiveCone`. -/
@[to_additive (attr := simp, grind =)
  /-- Inverse evaluation of `AddGroup.leftOrderEquivPositiveCone`. -/]
theorem coe_leftOrderEquivPositiveCone_symm_apply (P : {P : Set G // IsLeftPositiveCone P}) :
    ((leftOrderEquivPositiveCone.symm P :
      {l : LinearOrder G // @MulLeftStrictMono G _ l.toLT}) : LinearOrder G) =
      P.property.linearOrder := rfl

/-- Canonical bijection between bi-invariant linear orders on `G` and bi-positive cones on `G`. -/
@[to_additive /-- Canonical bijection between bi-invariant linear orders on `G` and additive bi-
positive cones on `G`. -/]
noncomputable def biOrderEquivPositiveCone :
    {l : LinearOrder G // @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT} ≃
      {P : Set G // IsBiPositiveCone P} where
  toFun l := ⟨{g : G | l.val.lt 1 g}, by
    let _ := l.val; have _ := mulLeftMono_of_strictMono l.val l.property.1
    have _ := mulRightMono_of_strictMono l.val l.property.2; exact isBiPositiveCone_Ioi_one⟩
  invFun P := ⟨P.property.isLeftPositiveCone.linearOrder,
      P.property.isLeftPositiveCone.mulLeftStrictMono,
    P.property.mulRightStrictMono⟩
  left_inv l := Subtype.ext <| by
    let _ := l.val; have _ := mulLeftMono_of_strictMono l.val l.property.1
    exact LinearOrder.ext_lt fun _ _ ↦ lt_inv_mul_iff_lt
  right_inv P := Subtype.ext <| Set.ext fun g ↦ by change 1⁻¹ * g ∈ P.val ↔ g ∈ P.val; simp

/-- Forward evaluation of `Group.biOrderEquivPositiveCone`. -/
@[to_additive (attr := simp, grind =)
  /-- Forward evaluation of `AddGroup.biOrderEquivPositiveCone`. -/]
theorem coe_biOrderEquivPositiveCone_apply
    (l : {l : LinearOrder G // @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT}) :
    ((biOrderEquivPositiveCone l : {P : Set G // IsBiPositiveCone P}) : Set G) =
      {g : G | l.val.lt 1 g} := rfl

/-- Inverse evaluation of `Group.biOrderEquivPositiveCone`. -/
@[to_additive (attr := simp, grind =)
  /-- Inverse evaluation of `AddGroup.biOrderEquivPositiveCone`. -/]
theorem coe_biOrderEquivPositiveCone_symm_apply (P : {P : Set G // IsBiPositiveCone P}) :
    ((biOrderEquivPositiveCone.symm P :
      {l : LinearOrder G // @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT}) :
        LinearOrder G) = P.property.isLeftPositiveCone.linearOrder := rfl

/-- Preimage of a left positive cone under an injective group homomorphism is a left positive cone.
-/
@[to_additive
  /-- Preimage of an additive left positive cone under an injective additive group homomorphism is
  an additive left positive cone. -/]
theorem IsLeftPositiveCone.comap {P : Set G} (hP : IsLeftPositiveCone P)
    (f : H →* G) (hf : Function.Injective f) : IsLeftPositiveCone (f ⁻¹' P) :=
  ⟨fun a b ha hb ↦ by simpa only [Set.mem_preimage, map_mul] using hP.mul_mem ha hb,
    fun h1 ↦ hP.one_notMem (by simpa only [Set.mem_preimage, map_one] using h1),
    fun x ↦ (hP.trichotomy (f x)).elim3 (fun h ↦ Or.inl (hf (h.trans f.map_one.symm)))
      (Or.inr ∘ Or.inl) fun h ↦ Or.inr (Or.inr (by simpa only [Set.mem_preimage, map_inv] using h))⟩

/-- Preimage of a bi-positive cone under an injective group homomorphism is a bi-positive cone. -/
@[to_additive
  /-- Preimage of an additive bi-positive cone under an injective additive group homomorphism is an
  additive bi-positive cone. -/]
theorem IsBiPositiveCone.comap {P : Set G} (hP : IsBiPositiveCone P) (f : H →* G)
    (hf : Function.Injective f) : IsBiPositiveCone (f ⁻¹' P) :=
  ⟨hP.isLeftPositiveCone.comap f hf, fun g _ ha ↦ by
    simpa only [Set.mem_preimage, map_mul, map_inv] using hP.conj_mem (f g) ha⟩

/-- Left-orderability pulls back along injective group homomorphisms. -/
@[to_additive /-- Left-orderability pulls back along injective additive group homomorphisms. -/]
theorem IsLeftOrderable.of_injective (hG : IsLeftOrderable G) (f : H →* G)
    (hf : Function.Injective f) : IsLeftOrderable H :=
  let ⟨P, hP⟩ := isLeftOrderable_iff_exists_leftPositiveCone.mp hG
  isLeftOrderable_iff_exists_leftPositiveCone.mpr ⟨f ⁻¹' P, hP.comap f hf⟩

/-- Bi-orderability pulls back along injective group homomorphisms. -/
@[to_additive /-- Bi-orderability pulls back along injective additive group homomorphisms. -/]
theorem IsBiOrderable.of_injective (hG : IsBiOrderable G) (f : H →* G)
    (hf : Function.Injective f) : IsBiOrderable H :=
  let ⟨P, hP⟩ := isBiOrderable_iff_exists_biPositiveCone.mp hG
  isBiOrderable_iff_exists_biPositiveCone.mpr ⟨f ⁻¹' P, hP.comap f hf⟩

/-- Every subgroup of a left-orderable group is left-orderable. -/
@[to_additive /-- Every additive subgroup of a left-orderable additive group is left-orderable. -/]
theorem IsLeftOrderable.subgroup (hG : IsLeftOrderable G) (K : Subgroup G) :
    IsLeftOrderable K := hG.of_injective K.subtype K.subtype_injective

/-- Every subgroup of a bi-orderable group is bi-orderable. -/
@[to_additive /-- Every additive subgroup of a bi-orderable additive group is bi-orderable. -/]
theorem IsBiOrderable.subgroup (hG : IsBiOrderable G) (K : Subgroup G) :
    IsBiOrderable K := hG.of_injective K.subtype K.subtype_injective

/-- Lexicographic product `G ×ₗ H` of two left-orderable groups is left-orderable. -/
@[to_additive
  /-- Lexicographic product `G ×ₗ H` of two left-orderable additive groups is left-orderable. -/]
theorem IsLeftOrderable.prod_lex (hG : IsLeftOrderable G) (hH : IsLeftOrderable H) :
    IsLeftOrderable (G ×ₗ H) := by
  obtain ⟨lG, hmG⟩ := hG; obtain ⟨lH, hmH⟩ := hH
  let _ := lG; let _ := lH; have _ := hmG; have _ := hmH; exact ⟨inferInstance, inferInstance⟩

/-- Lexicographic product `G ×ₗ H` of two bi-orderable groups is bi-orderable. -/
@[to_additive
  /-- Lexicographic product `G ×ₗ H` of two bi-orderable additive groups is bi-orderable. -/]
theorem IsBiOrderable.prod_lex (hG : IsBiOrderable G) (hH : IsBiOrderable H) :
    IsBiOrderable (G ×ₗ H) := by
  obtain ⟨lG, hLG, hRG⟩ := hG; obtain ⟨lH, hLH, hRH⟩ := hH
  let _ := lG; let _ := lH; have _ := hLG; have _ := hRG; have _ := hLH; have _ := hRH
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Direct product `G × H` of two left-orderable groups is left-orderable. -/
@[to_additive
  /-- Direct product `G × H` of two left-orderable additive groups is left-orderable. -/]
theorem IsLeftOrderable.prod (hG : IsLeftOrderable G) (hH : IsLeftOrderable H) :
    IsLeftOrderable (G × H) :=
  (hG.prod_lex hH).of_injective ⟨⟨toLex, rfl⟩, fun _ _ ↦ rfl⟩ toLex.injective

/-- Direct product `G × H` of two bi-orderable groups is bi-orderable. -/
@[to_additive /-- Direct product `G × H` of two bi-orderable additive groups is bi-orderable. -/]
theorem IsBiOrderable.prod (hG : IsBiOrderable G) (hH : IsBiOrderable H) :
    IsBiOrderable (G × H) :=
  (hG.prod_lex hH).of_injective ⟨⟨toLex, rfl⟩, fun _ _ ↦ rfl⟩ toLex.injective

/-- Every group equipped with a left-monotone linear order is torsion-free (`IsMulTorsionFree`). -/
@[to_additive
  /-- Every additive group equipped with a left-monotone linear order is torsion-free
  (`IsAddTorsionFree`). -/]
theorem isMulTorsionFree_of_mulLeftMono [LinearOrder G] [MulLeftMono G] : IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute n hn a b hab hpow := by
    have hxpow : (b⁻¹ * a) ^ n = 1 := by
      rw [hab.symm.inv_left.mul_pow, inv_pow, hpow, inv_mul_cancel]
    have hnpos : (0 : ℤ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rcases lt_trichotomy 1 (b⁻¹ * a) with hlt | heq | hlt
    · have h1 : (1 : G) < (b⁻¹ * a) ^ (n : ℤ) := by
        simpa using zpow_right_strictMono_of_one_lt hlt hnpos
      exact False.elim (lt_irrefl 1 (hxpow ▸ zpow_natCast (b⁻¹ * a) n ▸ h1))
    · exact (inv_mul_eq_one.mp heq.symm).symm
    · have h1 : (1 : G) < ((b⁻¹ * a)⁻¹) ^ (n : ℤ) := by
        simpa using zpow_right_strictMono_of_one_lt (Left.one_lt_inv_iff.mpr hlt) hnpos
      rw [zpow_natCast, inv_pow, hxpow, inv_one] at h1
      exact False.elim (lt_irrefl 1 h1)

/-- Every left-orderable group is torsion-free (`IsMulTorsionFree`). -/
@[to_additive /-- Every left-orderable additive group is torsion-free (`IsAddTorsionFree`). -/]
theorem IsLeftOrderable.isMulTorsionFree (hG : IsLeftOrderable G) :
    IsMulTorsionFree G := by
  obtain ⟨l, hL⟩ := isLeftOrderable_iff_exists_mulLeftMono.mp hG
  let _ := l; have _ := hL; exact isMulTorsionFree_of_mulLeftMono

/-- Positive witness: `Multiplicative ℤ` is bi-orderable. -/
theorem isBiOrderable_multiplicative_int : IsBiOrderable (Multiplicative ℤ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Positive witness: `Multiplicative ℤ` is left-orderable. -/
theorem isLeftOrderable_multiplicative_int : IsLeftOrderable (Multiplicative ℤ) :=
  isBiOrderable_multiplicative_int.isLeftOrderable

/-- Positive witness: `{g : Multiplicative ℤ | 1 < g}` is a bi-positive cone on the nontrivial
group `Multiplicative ℤ`. -/
theorem isBiPositiveCone_Ioi_one_multiplicative_int :
    IsBiPositiveCone {g : Multiplicative ℤ | (1 : Multiplicative ℤ) < g} :=
  isBiPositiveCone_Ioi_one

/-- Negative witness: `∅` is not a bi-positive cone on `Multiplicative ℤ`. -/
theorem not_isBiPositiveCone_empty_multiplicative_int :
    ¬ IsBiPositiveCone (∅ : Set (Multiplicative ℤ)) := fun h ↦
  (h.isLeftPositiveCone.trichotomy (Multiplicative.ofAdd (1 : ℤ))).elim3
    (fun h1 ↦ one_ne_zero (Multiplicative.ofAdd.injective h1)) id id

/-- Negative witness: `ℤˣ` is not left-orderable. -/
theorem not_isLeftOrderable_units_int : ¬ IsLeftOrderable ℤˣ := fun h ↦
  (by decide : (-1 : ℤˣ) ≠ 1) <| @eq_of_pow_eq_pow_of_commute ℤˣ _ h.isMulTorsionFree 2
    (by decide) (-1) 1 (Commute.one_right _) (by decide)

/-- Negative witness: `ℤˣ` is not bi-orderable. -/
theorem not_isBiOrderable_units_int : ¬ IsBiOrderable ℤˣ :=
  fun h ↦ not_isLeftOrderable_units_int h.isLeftOrderable
end OrderabilityAndCones
end Group

/-- Group isomorphisms preserve left-orderability. -/
@[to_additive /-- Additive group isomorphisms preserve left-orderability. -/]
theorem MulEquiv.isLeftOrderable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsLeftOrderable G ↔ Group.IsLeftOrderable H :=
  ⟨fun hG ↦ hG.of_injective e.symm.toMonoidHom e.symm.injective,
    fun hH ↦ hH.of_injective e.toMonoidHom e.injective⟩

/-- Group isomorphisms preserve bi-orderability. -/
@[to_additive /-- Additive group isomorphisms preserve bi-orderability. -/]
theorem MulEquiv.isBiOrderable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsBiOrderable G ↔ Group.IsBiOrderable H :=
  ⟨fun hG ↦ hG.of_injective e.symm.toMonoidHom e.symm.injective,
    fun hH ↦ hH.of_injective e.toMonoidHom e.injective⟩

namespace Group
section Conradian
/-- A linear order on a group `G` is **Conradian** if for all `1 < g` and `1 < h`, there exists
`n ≥ 1` such that `h < g * h ^ n`. -/
@[to_additive /-- A linear order on an additive group `G` is **Conradian** if for all `0 < g` and
`0 < h`, there exists `n ≥ 1` such that `h < g + n • h`. -/]
def IsConradianOrder (G : Type*) [Group G] [LinearOrder G] : Prop :=
  ∀ ⦃g h : G⦄, 1 < g → 1 < h → ∃ n : ℕ, 1 ≤ n ∧ h < g * h ^ n

/-- Definitional unfolding of `Group.IsConradianOrder`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsConradianOrder`. -/]
theorem isConradianOrder_def (G : Type*) [Group G] [LinearOrder G] :
    IsConradianOrder G = ∀ ⦃g h : G⦄, 1 < g → 1 < h → ∃ n : ℕ, 1 ≤ n ∧ h < g * h ^ n := rfl

/-- Unfolding characterization of `Group.IsConradianOrder`. -/
@[to_additive (attr := simp, grind =)
  /-- Unfolding characterization of `AddGroup.IsConradianOrder`. -/]
theorem isConradianOrder_iff {G : Type*} [Group G] [LinearOrder G] :
    IsConradianOrder G ↔ ∀ ⦃g h : G⦄, 1 < g → 1 < h → ∃ n : ℕ, 1 ≤ n ∧ h < g * h ^ n := Iff.rfl

/-- A group `G` is **Conradian-orderable** (`C`-orderable) if it admits a Conradian left-invariant
linear order. -/
@[to_additive /-- An additive group `G` is **Conradian-orderable** if it admits a Conradian left-
invariant linear order. -/]
def IsConradianOrderable (G : Type*) [Group G] : Prop :=
  ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT ∧ @IsConradianOrder G _ l

/-- Definitional unfolding of `Group.IsConradianOrderable`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsConradianOrderable`. -/]
theorem isConradianOrderable_def (G : Type*) [Group G] : IsConradianOrderable G =
    ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT ∧ @IsConradianOrder G _ l := rfl

/-- Unfolding characterization of `Group.IsConradianOrderable`. -/
@[to_additive (attr := simp, grind =)
  /-- Unfolding characterization of `AddGroup.IsConradianOrderable`. -/]
theorem isConradianOrderable_iff {G : Type*} [Group G] : IsConradianOrderable G ↔
    ∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT ∧ @IsConradianOrder G _ l := Iff.rfl

/-- Every Conradian-orderable group is left-orderable. -/
@[to_additive /-- Every Conradian-orderable additive group is left-orderable. -/]
theorem IsConradianOrderable.isLeftOrderable {G : Type*} [Group G]
    (h : IsConradianOrderable G) : IsLeftOrderable G := let ⟨l, hL, _⟩ := h; ⟨l, hL⟩

/-- **Navas's $n = 2$ Theorem.** A left-ordered group `G` is Conradian if and only if
`h < g * h ^ 2` holds for all `1 < g` and `1 < h`. -/
@[to_additive /-- **Navas's $n = 2$ Theorem** (additive form). A left-ordered additive group `G` is
Conradian if and only if `h < g + 2 • h` holds for all `0 < g` and `0 < h`. -/]
theorem isConradianOrder_iff_sq {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] :
    IsConradianOrder G ↔ ∀ ⦃g h : G⦄, 1 < g → 1 < h → h < g * h ^ 2 := by
  refine ⟨fun hC g h hg hh ↦ ?_, fun h2 g h hg hh ↦ ⟨2, by decide, h2 hg hh⟩⟩
  by_contra hnot
  have hle : g * h ^ 2 ≤ h := not_lt.mp hnot
  let a : G := g * h
  have ha : 1 < a := one_lt_mul' hg hh
  have hah : a < g * h ^ 2 := by
    simpa only [a, sq, mul_assoc, mul_one] using (mul_lt_mul_iff_left a).mpr hh
  have hstep : ∀ n : ℕ, 1 ≤ n → ∀ w : G, w * a ^ n < w * h := by
    intro n hn
    induction n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ k ih =>
      intro w
      rcases k with _ | m
      · exact ((mul_lt_mul_iff_left w).mpr
          (by simpa only [zero_add, pow_one] using hah)).trans_le ((mul_le_mul_iff_left w).mpr hle)
      · have h1 := ih (Nat.succ_pos m) (w * a)
        have h2 : (w * a) * a ^ (m + 1) = w * a ^ (m + 2) := by group
        have h3 : (w * a) * h = w * (g * h ^ 2) := by simp only [a, sq, mul_assoc]
        exact (h2 ▸ h3 ▸ h1).trans_le ((mul_le_mul_iff_left w).mpr hle)
  obtain ⟨n, hn, han⟩ := hC hg ha
  exact lt_irrefl a (han.trans (hstep n hn g))

/-- Every bi-ordered group is Conradian. -/
@[to_additive /-- Every bi-ordered additive group is Conradian. -/]
theorem IsConradianOrder.of_biOrdered {G : Type*} [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] : IsConradianOrder G :=
  isConradianOrder_iff_sq.mpr fun _ h hg hh ↦
    ((by simpa only [sq, mul_one] using (mul_lt_mul_iff_left h).mpr hh) : h < h ^ 2).trans
      (by simpa only [one_mul] using (mul_lt_mul_iff_right (h ^ 2)).mpr hg)

/-- Every bi-orderable group is Conradian-orderable. -/
@[to_additive /-- Every bi-orderable additive group is Conradian-orderable. -/]
theorem IsBiOrderable.isConradianOrderable {G : Type*} [Group G]
    (h : IsBiOrderable G) : IsConradianOrderable G := by
  obtain ⟨l, hL, hR⟩ := h
  let _ := l; have _ := mulLeftMono_of_strictMono l hL; have _ := mulRightMono_of_strictMono l hR
  exact ⟨l, hL, IsConradianOrder.of_biOrdered⟩

/-- Every Archimedean left-ordered group is Conradian. -/
@[to_additive /-- Every Archimedean left-ordered additive group is Conradian. -/]
theorem IsConradianOrder.of_isArchimedeanGroup {G : Type*} [Group G] [LinearOrder G]
    [MulLeftMono G] [IsArchimedeanGroup G] : IsConradianOrder G := fun g h _ hh ↦ by
  obtain ⟨n, hn⟩ := IsArchimedeanGroup.arch (g⁻¹ * h) hh
  have hlt : g⁻¹ * h < h ^ (n + 1) :=
    hn.trans_lt (by simpa only [pow_succ, mul_one] using (mul_lt_mul_iff_left (h ^ n)).mpr hh)
  exact ⟨n + 1, Nat.succ_pos n,
    by simpa only [mul_inv_cancel_left] using (mul_lt_mul_iff_left g).mpr hlt⟩

/-- Positive witness: `Multiplicative ℤ` with its standard order is a Conradian order. -/
theorem isConradianOrder_multiplicative_int : IsConradianOrder (Multiplicative ℤ) :=
  IsConradianOrder.of_biOrdered

/-- Positive witness: `Multiplicative ℤ` is Conradian-orderable. -/
theorem isConradianOrderable_multiplicative_int : IsConradianOrderable (Multiplicative ℤ) :=
  isBiOrderable_multiplicative_int.isConradianOrderable

/-- Negative witness: `ℤˣ` is not Conradian-orderable. -/
theorem not_isConradianOrderable_units_int : ¬ IsConradianOrderable ℤˣ :=
  fun h ↦ not_isLeftOrderable_units_int h.isLeftOrderable

/-- **Conjugation-Swap Obstruction** (normal subgroup form). If `g : G` swaps two distinct elements
`x ≠ y` of a normal subgroup `H` under conjugation (`g * x * g⁻¹ = y` and `g * y * g⁻¹ = x`), then
conjugation by `g` cannot be strictly monotone under any linear order on `H`. -/
theorem not_conjNormal_strictMono_of_swap {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    [LinearOrder H] (g : G) {x y : H} (hxy : x ≠ y)
    (hx : g * (x : G) * g⁻¹ = y) (hy : g * (y : G) * g⁻¹ = x) :
    ¬ StrictMono (MulAut.conjNormal g : H → H) := fun hsm ↦ by
  have hgx : MulAut.conjNormal g x = y := Subtype.ext hx
  have hgy : MulAut.conjNormal g y = x := Subtype.ext hy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact lt_asymm hlt (by simpa only [hgx, hgy] using hsm hlt)
  · exact lt_asymm hgt (by simpa only [hgy, hgx] using hsm hgt)

/-- **Conjugation-Swap Obstruction to Bi-Orderability.** If `g : G` swaps two distinct elements
`x ≠ y` of `G` under conjugation, then `G` is not bi-orderable. -/
theorem not_isBiOrderable_of_conj_swap {G : Type*} [Group G] (g : G) {x y : G} (hxy : x ≠ y)
    (hx : g * x * g⁻¹ = y) (hy : g * y * g⁻¹ = x) : ¬ IsBiOrderable G := by
  rintro ⟨l, hL, hR⟩
  let _ := l; have _ := mulLeftMono_of_strictMono l hL; have _ := mulRightMono_of_strictMono l hR
  have hsm := (OrderMonoidIso.conj g).strictMono
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact lt_asymm hlt (by simpa only [OrderMonoidIso.conj_apply, hx, hy] using hsm hlt)
  · exact lt_asymm hgt (by simpa only [OrderMonoidIso.conj_apply, hy, hx] using hsm hgt)
end Conradian

section BurnsHale
universe u

variable {G : Type u} [Group G]

/-- **Finite-Subset Subsemigroup Criterion.** A group `G` is left-orderable if and only if for
every finite subset `F` of `G` avoiding `1`, there exists a subsemigroup `S` of `G` avoiding `1`
such that every `g ∈ F` satisfies `g ∈ S ∨ g⁻¹ ∈ S`. -/
theorem isLeftOrderable_iff_finset_subsemigroup :
    IsLeftOrderable G ↔
      ∀ F : Finset G, (1 : G) ∉ F →
        ∃ S : Subsemigroup G, (1 : G) ∉ S ∧ ∀ g ∈ F, g ∈ S ∨ g⁻¹ ∈ S := by
  classical
  refine ⟨fun hLO F h1F ↦ ?_, fun hFin ↦ ?_⟩
  · obtain ⟨P, hP⟩ := isLeftOrderable_iff_exists_leftPositiveCone.mp hLO
    exact ⟨{ carrier := P, mul_mem' := fun ha hb ↦ hP.mul_mem ha hb }, hP.one_notMem,
      fun g hgF ↦ (hP.trichotomy g).resolve_left fun h ↦ h1F (h ▸ hgF)⟩
  · have hErase : ∀ F : Finset G,
        ∃ S : Subsemigroup G, (1 : G) ∉ S ∧ ∀ g ∈ F, g ≠ 1 → g ∈ S ∨ g⁻¹ ∈ S := fun F ↦ by
      obtain ⟨S, h1S, hFS⟩ := hFin (F.erase 1) (Finset.notMem_erase 1 F)
      exact ⟨S, h1S, fun g hgF hg1 ↦ hFS g (Finset.mem_erase.mpr ⟨hg1, hgF⟩)⟩
    choose S h1S hFS using hErase
    let U : Ultrafilter (Finset G) := Ultrafilter.of Filter.atTop
    have hU : (U : Filter (Finset G)) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
    refine isLeftOrderable_iff_exists_leftPositiveCone.mpr
      ⟨{g : G | {F : Finset G | g ∈ S F} ∈ U},
        fun {a b} ha hb ↦
          Filter.mem_of_superset (Filter.inter_mem ha hb) fun F ⟨haF, hbF⟩ ↦ (S F).mul_mem haF hbF,
        fun h1 ↦ let ⟨F, hF⟩ := U.neBot.nonempty_of_mem h1; h1S F hF,
        fun g ↦ ?_⟩
    by_cases hg1 : g = 1; · exact Or.inl hg1
    refine Or.inr (Ultrafilter.union_mem_iff.mp (hU ?_))
    rw [Filter.mem_atTop_sets]
    exact ⟨{g}, fun F hF ↦ hFS F g (hF (Finset.mem_singleton_self g)) hg1⟩

private def lexLiftSubsemigroup {Q : Type*} [Group Q] (H : Subgroup G) (f : H →* Q)
    {P : Set Q} (hP : IsLeftPositiveCone P) (S₀ : Subsemigroup G) : Subsemigroup G where
  carrier := {g : G | ∃ hg : g ∈ H, f ⟨g, hg⟩ ∈ P ∨ (f ⟨g, hg⟩ = 1 ∧ g ∈ S₀)}
  mul_mem' := fun {a b} ⟨haH, ha⟩ ⟨hbH, hb⟩ ↦ ⟨H.mul_mem haH hbH, by
    have hmul : f ⟨a * b, H.mul_mem haH hbH⟩ = f ⟨a, haH⟩ * f ⟨b, hbH⟩ :=
      map_mul f ⟨a, haH⟩ ⟨b, hbH⟩
    rcases ha with haP | ⟨ha1, haS₀⟩ <;> rcases hb with hbP | ⟨hb1, hbS₀⟩
    · exact Or.inl (hmul ▸ hP.mul_mem haP hbP)
    · exact Or.inl (by rwa [hmul, hb1, mul_one])
    · exact Or.inl (by rwa [hmul, ha1, one_mul])
    · exact Or.inr ⟨by rw [hmul, ha1, hb1, mul_one], S₀.mul_mem haS₀ hbS₀⟩⟩

/-- **Burns–Hale Theorem.** A group `G` is left-orderable if and only if every finitely generated
nontrivial subgroup `H ≤ G` admits a nontrivial homomorphism to some left-orderable group `Q`. -/
theorem isLeftOrderable_iff_fg_quotient :
    IsLeftOrderable G ↔
      ∀ H : Subgroup G, H.FG → H ≠ ⊥ →
        ∃ (Q : Type u) (_ : Group Q) (f : H →* Q), IsLeftOrderable Q ∧ ∃ x : H, f x ≠ 1 := by
  classical
  refine ⟨fun hG H _ hH_ne ↦ ?_, fun hBH ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH_ne
    exact ⟨H, inferInstance, MonoidHom.id H, hG.subgroup H, x, hx⟩
  · rw [isLeftOrderable_iff_finset_subsemigroup]
    intro F
    induction F using Finset.strongInduction with
    | H F ih =>
      intro h1F
      rcases F.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀F⟩
      · exact ⟨{ carrier := ∅, mul_mem' := fun ha _ ↦ False.elim ha }, id, by simp⟩
      · let H : Subgroup G := Subgroup.closure (F : Set G)
        have hH_ne : H ≠ ⊥ := fun hbot ↦ h1F ((by
          have hg₀H : g₀ ∈ H := Subgroup.subset_closure hg₀F
          rwa [hbot, Subgroup.mem_bot] at hg₀H : g₀ = 1) ▸ hg₀F)
        obtain ⟨Q, _, f, hQ, x₀, hx₀⟩ := hBH H inferInstance hH_ne
        obtain ⟨P, hP⟩ := isLeftOrderable_iff_exists_leftPositiveCone.mp hQ
        have hex_F : ∃ g₁ : G, ∃ hg₁F : g₁ ∈ F, f ⟨g₁, Subgroup.subset_closure hg₁F⟩ ≠ 1 := by
          by_contra! hall
          obtain ⟨y, hy_ker, hy_eq⟩ := ((Subgroup.closure_le _).mpr fun g hgF ↦
            ⟨⟨g, Subgroup.subset_closure hgF⟩, hall g hgF, rfl⟩ : H ≤
                f.ker.map H.subtype) x₀.property
          exact hx₀ (Subtype.ext hy_eq ▸ hy_ker)
        obtain ⟨g₁, hg₁F, hg₁_ne⟩ := hex_F
        let F₀ : Finset G := F.filter fun g ↦ ∃ hg : g ∈ H, f ⟨g, hg⟩ = 1
        have hF₀_ssub : F₀ ⊂ F :=
          Finset.filter_ssubset.mpr ⟨g₁, hg₁F, fun ⟨_, hg₁_eq⟩ ↦ hg₁_ne hg₁_eq⟩
        obtain ⟨S₀, h1S₀, hF₀S₀⟩ := ih F₀ hF₀_ssub fun h ↦ h1F (Finset.mem_of_mem_filter 1 h)
        refine ⟨lexLiftSubsemigroup H f hP S₀, ?_, fun g hgF ↦ ?_⟩
        · rintro ⟨h1H, h1P | ⟨_, h1inS₀⟩⟩
          · exact hP.one_notMem (f.map_one ▸ h1P)
          · exact h1S₀ h1inS₀
        · have hgH : g ∈ H := Subgroup.subset_closure hgF
          have hinv_eq : (⟨g⁻¹, H.inv_mem hgH⟩ : H) = ⟨g, hgH⟩⁻¹ := rfl
          rcases hP.trichotomy (f ⟨g, hgH⟩) with hfg1 | hfgP | hfginvP
          · rcases hF₀S₀ g (Finset.mem_filter.mpr ⟨hgF, ⟨hgH, hfg1⟩⟩) with hgS₀ | hginvS₀
            · exact Or.inl ⟨hgH, Or.inr ⟨hfg1, hgS₀⟩⟩
            · exact Or.inr ⟨H.inv_mem hgH,
                Or.inr ⟨by rw [hinv_eq, map_inv, hfg1, inv_one], hginvS₀⟩⟩
          · exact Or.inl ⟨hgH, Or.inl hfgP⟩
          · exact Or.inr ⟨H.inv_mem hgH, Or.inl (by rwa [hinv_eq, map_inv])⟩
end BurnsHale

/-- A group `G` is **indicable** if it admits a surjective homomorphism onto `Multiplicative ℤ`. -/
def IsIndicable (G : Type*) [Group G] : Prop :=
  ∃ f : G →* Multiplicative ℤ, Function.Surjective f

/-- Definitional unfolding of `Group.IsIndicable`. -/
theorem isIndicable_def (G : Type*) [Group G] :
    IsIndicable G = ∃ f : G →* Multiplicative ℤ, Function.Surjective f := rfl

/-- Unfolding characterization of `Group.IsIndicable`. -/
@[simp, grind =] theorem isIndicable_iff {G : Type*} [Group G] :
    IsIndicable G ↔ ∃ f : G →* Multiplicative ℤ, Function.Surjective f := Iff.rfl

/-- A group `G` is **locally indicable** if every finitely generated nontrivial subgroup of `G` is
indicable. -/
def IsLocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → IsIndicable H

/-- Definitional unfolding of `Group.IsLocallyIndicable`. -/
theorem isLocallyIndicable_def (G : Type*) [Group G] :
    IsLocallyIndicable G = ∀ H : Subgroup G, H.FG → H ≠ ⊥ → IsIndicable H := rfl

/-- Unfolding characterization of `Group.IsLocallyIndicable`. -/
@[simp, grind =] theorem isLocallyIndicable_iff {G : Type*} [Group G] :
    IsLocallyIndicable G ↔ ∀ H : Subgroup G, H.FG → H ≠ ⊥ → IsIndicable H := Iff.rfl

section IndicabilityTheorems
universe u
variable {G : Type u} [Group G]

/-- Every locally indicable group is left-orderable (by the Burns–Hale theorem). -/
theorem IsLocallyIndicable.isLeftOrderable (hLI : IsLocallyIndicable G) : IsLeftOrderable G := by
  rw [isLeftOrderable_iff_fg_quotient]
  intro H hHFG hH_ne
  obtain ⟨f, hf_surj⟩ := hLI H hHFG hH_ne
  obtain ⟨x, hx⟩ := hf_surj (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨ULift.{u} (Multiplicative ℤ), inferInstance, (MulEquiv.ulift.symm.toMonoidHom).comp f,
    isLeftOrderable_multiplicative_int.of_injective
      (MulEquiv.ulift (α := Multiplicative ℤ)).toMonoidHom MulEquiv.ulift.injective, x, fun h1 ↦ ?_⟩
  have hfx : f x = 1 := by simpa using congrArg MulEquiv.ulift h1
  exact one_ne_zero (Multiplicative.ofAdd.injective (hx ▸ hfx))

/-- Every finitely generated nontrivial bi-ordered group is indicable. -/
theorem IsIndicable.of_biOrdered_fg (H : Type*) [Group H] [LinearOrder H] [MulLeftMono H]
    [MulRightMono H] [Group.FG H] [Nontrivial H] : IsIndicable H := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG H
  obtain ⟨c₀, hc₀⟩ := exists_ne (1 : H)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : H, 1 < g₀ := (lt_trichotomy 1 c₀).elim3 (fun h ↦ ⟨c₀, h⟩)
    (fun h ↦ False.elim (hc₀ h.symm)) (fun h ↦ ⟨c₀⁻¹, Left.one_lt_inv_iff.mpr h⟩)
  let F : Finset H := S ∪ S.image (·⁻¹) ∪ {g₀}
  let g_max : H := F.max' ⟨g₀, by simp [F]⟩
  have hg_max_pos : 1 < g_max := hg₀.trans_le (Finset.le_max' F g₀ (by simp [F]))
  have htop_of_mem : ∀ C : TauCeti.ConvexSubgroup H, g_max ∈ C → C = ⊤ := fun C hgC ↦ by
    apply TauCeti.ConvexSubgroup.toSubgroup_injective
    rw [TauCeti.ConvexSubgroup.top_toSubgroup, ← top_le_iff, ← hS, Subgroup.closure_le]
    intro s hsS
    have hs_fin : s ∈ S := Finset.mem_coe.mp hsS
    have hsinv_le : s⁻¹ ≤ g_max := Finset.le_max' F s⁻¹
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs_fin)))
    exact C.convex (inv_mem hgC) hgC ((inv_le_inv_iff.mpr hsinv_le).trans_eq (inv_inv s))
      (Finset.le_max' F s (by simp [F, hs_fin]))
  let N : TauCeti.ConvexSubgroup H := sSup {C : TauCeti.ConvexSubgroup H | g_max ∉ C}
  have hg_max_notMem : g_max ∉ N := fun hmem ↦
    (TauCeti.ConvexSubgroup.mem_sSup_iff.mp hmem).elim hg_max_pos.ne' fun ⟨_, hC, hgC⟩ ↦ hC hgC
  have hle_N : ∀ C : TauCeti.ConvexSubgroup H, C ≠ ⊤ → C ≤ N :=
    fun C hne ↦ le_sSup fun hgC ↦ hne (htop_of_mem C hgC)
  have _ : N.toSubgroup.Normal := ⟨fun m hmN h ↦ by
    let C := N.comap (OrderMonoidIso.conj h⁻¹)
    have hC_ne : C ≠ ⊤ := fun htop ↦ hg_max_notMem <|
      (by group : h⁻¹ * (h * g_max * h⁻¹) * (h⁻¹)⁻¹ = g_max) ▸
        (TauCeti.ConvexSubgroup.mem_comap.mp (htop ▸ TauCeti.ConvexSubgroup.mem_top :
          h * g_max * h⁻¹ ∈ C))
    exact TauCeti.ConvexSubgroup.mem_toSubgroup.mpr <| hle_N C hC_ne <|
      TauCeti.ConvexSubgroup.mem_comap.mpr <| (OrderMonoidIso.conj_apply h⁻¹ _).symm ▸
        (by group : h⁻¹ * (h * m * h⁻¹) * (h⁻¹)⁻¹ = m).symm ▸
          TauCeti.ConvexSubgroup.mem_toSubgroup.mp hmN⟩
  let _ : LinearOrder (H ⧸ N.toSubgroup) := N.normalQuotientLinearOrder
  have _ : MulLeftMono (H ⧸ N.toSubgroup) := N.normalQuotientMulLeftMono
  have _ : MulRightMono (H ⧸ N.toSubgroup) := N.normalQuotientMulRightMono
  have _ : IsArchimedeanGroup (H ⧸ N.toSubgroup) := by
    rw [isArchimedeanGroup_iff_forall_convexSubgroup_eq_bot_or_eq_top]
    intro K
    by_cases hK : K = ⊥; · exact Or.inl hK
    refine Or.inr ?_
    let q : H →*o H ⧸ N.toSubgroup := ⟨QuotientGroup.mk' N.toSubgroup, N.normalQuotientMk_monotone⟩
    let L : TauCeti.ConvexSubgroup H := K.comap q
    have hL_not_le : ¬ L ≤ N := fun hLN ↦ hK <| TauCeti.ConvexSubgroup.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup z
      rw [TauCeti.ConvexSubgroup.mem_bot]
      exact ⟨fun hz ↦ (QuotientGroup.eq_one_iff x).mpr (TauCeti.ConvexSubgroup.mem_toSubgroup.mpr
          (hLN ((TauCeti.ConvexSubgroup.mem_comap (f := q)).mpr hz))),
        fun hz ↦ by change q x = 1 at hz; exact hz ▸ one_mem K⟩
    have hL_top : L = ⊤ := by_contra fun hne ↦ hL_not_le (hle_N L hne)
    refine TauCeti.ConvexSubgroup.ext fun z ↦ ⟨fun _ ↦ TauCeti.ConvexSubgroup.mem_top, fun _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup z
    exact (TauCeti.ConvexSubgroup.mem_comap (f := q)).mp
      (hL_top ▸ TauCeti.ConvexSubgroup.mem_top : x ∈ L)
  let _ : CommGroup (H ⧸ N.toSubgroup) := CommGroup.ofIsArchimedeanGroup (H ⧸ N.toSubgroup)
  have _ : Group.FG (H ⧸ N.toSubgroup) := QuotientGroup.fg N.toSubgroup
  have _ : Nontrivial (H ⧸ N.toSubgroup) :=
    ⟨⟨(g_max : H ⧸ N.toSubgroup), 1, fun h ↦ hg_max_notMem <|
      TauCeti.ConvexSubgroup.mem_toSubgroup.mp <| (QuotientGroup.eq_one_iff g_max).mp h⟩⟩
  have _ : HasUniqueRoots (H ⧸ N.toSubgroup) :=
    @IsMulTorsionFree.hasUniqueRoots _ _ isMulTorsionFree_of_mulLeftMono
  have _ : Module.Finite ℤ (Additive (H ⧸ N.toSubgroup)) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have _ : Module.Free ℤ (Additive (H ⧸ N.toSubgroup)) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (Additive (H ⧸ N.toSubgroup))
  obtain ⟨i⟩ := b.index_nonempty
  let φ : H ⧸ N.toSubgroup →* Multiplicative ℤ :=
    ⟨⟨fun a ↦ Multiplicative.ofAdd (b.coord i (Additive.ofMul a)), by simp⟩,
      fun x y ↦ by simp [ofAdd_add]⟩
  have hφ : Function.Surjective φ := fun k ↦
    ⟨Additive.toMul (Multiplicative.toAdd k • b i), by simp [φ]⟩
  exact ⟨φ.comp (QuotientGroup.mk' N.toSubgroup), hφ.comp (QuotientGroup.mk'_surjective _)⟩

/-- **Rhemtulla–Rolfsen / Brodskii–Levi Theorem.** Every bi-orderable group is locally indicable. -/
theorem IsBiOrderable.isLocallyIndicable (hG : IsBiOrderable G) : IsLocallyIndicable G := by
  intro H hHFG hH_ne
  obtain ⟨l, hL, hR⟩ := isBiOrderable_iff_exists_mulMono.mp (hG.subgroup H)
  let _ := l; have _ := hL; have _ := hR; have _ : Group.FG H := hHFG
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH_ne
  have _ : Nontrivial H := ⟨⟨1, x, hx.symm⟩⟩
  exact IsIndicable.of_biOrdered_fg H

/-- Positive witness: `Multiplicative ℤ` is indicable. -/
theorem isIndicable_multiplicative_int : IsIndicable (Multiplicative ℤ) :=
  ⟨MonoidHom.id (Multiplicative ℤ), Function.surjective_id⟩

/-- Positive witness: `Multiplicative ℤ` is locally indicable. -/
theorem isLocallyIndicable_multiplicative_int : IsLocallyIndicable (Multiplicative ℤ) :=
  isBiOrderable_multiplicative_int.isLocallyIndicable

/-- Negative witness: `ℤˣ` is not locally indicable. -/
theorem not_isLocallyIndicable_units_int : ¬ IsLocallyIndicable ℤˣ :=
  fun h ↦ not_isLeftOrderable_units_int h.isLeftOrderable

/-- Negative witness: `ℤˣ` is not indicable. -/
theorem not_isIndicable_units_int : ¬ IsIndicable ℤˣ := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd (1 : ℤ))
  have hall : ∀ y : ℤˣ, y ^ 2 = 1 := by decide
  exact (by decide : Multiplicative.ofAdd (1 : ℤ) ^ 2 ≠ 1) (hx ▸ (map_pow f x 2).symm.trans
    (by rw [hall x, map_one]))

@[ext]
private structure AffRat (c : ℚ) where
  exp : ℤ
  shift : ℚ

private instance instGroupAffRat {c : ℚ} [Fact (c ≠ 0)] : Group (AffRat c) where
  mul f g := ⟨f.exp + g.exp, f.shift + c ^ f.exp * g.shift⟩
  one := ⟨0, 0⟩
  inv f := ⟨-f.exp, -(c ^ (-f.exp) * f.shift)⟩
  mul_assoc f g h := AffRat.ext (add_assoc _ _ _) <| by
    change f.shift + c ^ f.exp * g.shift + c ^ (f.exp + g.exp) * h.shift =
      f.shift + c ^ f.exp * (g.shift + c ^ g.exp * h.shift)
    rw [zpow_add₀ Fact.out]; ring
  one_mul f := AffRat.ext (zero_add _) <| by change (0 : ℚ) + c ^ (0 : ℤ) * f.shift = f.shift; simp
  mul_one f := AffRat.ext (add_zero _) <| by change f.shift + c ^ f.exp * 0 = f.shift; simp
  inv_mul_cancel f := AffRat.ext (neg_add_cancel _) <| by
    change -(c ^ (-f.exp) * f.shift) + c ^ (-f.exp) * f.shift = 0; ring

@[simp] private lemma AffRat.mul_exp {c : ℚ} [Fact (c ≠ 0)] (f g : AffRat c) :
    (f * g).exp = f.exp + g.exp := rfl

@[simp] private lemma AffRat.mul_shift {c : ℚ} [Fact (c ≠ 0)] (f g : AffRat c) :
    (f * g).shift = f.shift + c ^ f.exp * g.shift := rfl

@[simp] private lemma AffRat.one_exp {c : ℚ} [Fact (c ≠ 0)] : (1 : AffRat c).exp = 0 := rfl

@[simp] private lemma AffRat.one_shift {c : ℚ} [Fact (c ≠ 0)] : (1 : AffRat c).shift = 0 := rfl

@[simp] private lemma AffRat.inv_exp {c : ℚ} [Fact (c ≠ 0)] (f : AffRat c) : f⁻¹.exp = -f.exp := rfl

@[simp] private lemma AffRat.inv_shift {c : ℚ} [Fact (c ≠ 0)] (f : AffRat c) :
    f⁻¹.shift = -(c ^ (-f.exp) * f.shift) := rfl

private instance instNontrivialAffRat {c : ℚ} : Nontrivial (AffRat c) :=
  ⟨⟨⟨0, 0⟩, ⟨0, 1⟩, fun h ↦ zero_ne_one (congrArg AffRat.shift h)⟩⟩

private lemma affRat_isLocallyIndicable {c : ℚ} [Fact (c ≠ 0)] : IsLocallyIndicable (AffRat c) := by
  intro H hHFG hH_ne
  have _ : IsMulFG H := hHFG
  let expHom : AffRat c →* Multiplicative ℤ :=
    ⟨⟨fun f ↦ Multiplicative.ofAdd f.exp, rfl⟩, fun _ _ ↦ ofAdd_add _ _⟩
  let π := expHom.comp H.subtype
  by_cases hker : π.range = ⊥
  · have hexp : ∀ x : H, x.val.exp = 0 := fun x ↦ Multiplicative.ofAdd.injective
      (Subgroup.mem_bot.mp (hker ▸ MonoidHom.mem_range.mpr ⟨x, rfl⟩))
    let ψ : H →* Multiplicative ℚ :=
      { toFun := fun x ↦ Multiplicative.ofAdd x.val.shift, map_one' := rfl
        map_mul' := fun x y ↦ by simp [hexp x, ofAdd_add] }
    have hψ_inj : Function.Injective ψ := fun x y hxy ↦
      Subtype.ext (AffRat.ext ((hexp x).trans (hexp y).symm) (Multiplicative.ofAdd.injective hxy))
    have hQ : IsBiOrderable (Multiplicative ℚ) := ⟨inferInstance, inferInstance, inferInstance⟩
    obtain ⟨l, hL, hR⟩ := isBiOrderable_iff_exists_mulMono.mp (hQ.of_injective ψ hψ_inj)
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH_ne
    let _ := l; have _ := hL; have _ := hR; have _ : Nontrivial H := ⟨⟨1, x, hx.symm⟩⟩
    exact IsIndicable.of_biOrdered_fg H
  · obtain ⟨q, hq⟩ := isLocallyIndicable_multiplicative_int π.range inferInstance hker
    exact ⟨q.comp π.rangeRestrict, hq.comp π.rangeRestrict_surjective⟩

private lemma affRat_isConradianOrderable {c : ℚ} [Fact (c ≠ 0)] :
    IsConradianOrderable (AffRat c) := by
  have hP : IsLeftPositiveCone {f : AffRat c | 0 < f.exp ∨ (f.exp = 0 ∧ 0 < f.shift)} := by
    refine ⟨fun {f g} hf hg ↦ ?_, by simp, fun f ↦ ?_⟩
    · rcases hf with hfe | ⟨hfe, hfs⟩ <;> rcases hg with hge | ⟨hge, hgs⟩
      · exact Or.inl (add_pos hfe hge)
      · exact Or.inl (by simp [hfe, hge])
      · exact Or.inl (by simp [hfe, hge])
      · exact Or.inr ⟨by simp [hfe, hge], by simpa [hfe] using add_pos hfs hgs⟩
    · exact (lt_trichotomy 0 f.exp).elim3 (Or.inr ∘ Or.inl ∘ Or.inl)
        (fun he ↦ (lt_trichotomy 0 f.shift).elim3 (fun hs ↦ Or.inr (Or.inl (Or.inr ⟨he.symm, hs⟩)))
          (fun hs ↦ Or.inl (AffRat.ext he.symm hs.symm))
          fun hs ↦ Or.inr (Or.inr (Or.inr ⟨by simp [← he], by simpa [← he] using hs⟩)))
        fun he ↦ Or.inr (Or.inr (Or.inl (by simpa using he)))
  refine ⟨hP.linearOrder, hP.mulLeftStrictMono, ?_⟩
  let _ := hP.linearOrder; have _ := hP.mulLeftMono
  refine isConradianOrder_iff_sq.mpr fun g h hg hh ↦ ?_
  rw [IsLeftPositiveCone.linearOrder_lt_iff, inv_one, one_mul] at hg hh
  rw [IsLeftPositiveCone.linearOrder_lt_iff]
  rcases hg with hge | ⟨hge, hgs⟩ <;> rcases hh with hhe | ⟨hhe, hhs⟩
  · exact Or.inl (by simp only [sq, AffRat.mul_exp, AffRat.inv_exp]; omega)
  · exact Or.inl (by simp only [sq, AffRat.mul_exp, AffRat.inv_exp]; omega)
  · exact Or.inl (by simp only [sq, AffRat.mul_exp, AffRat.inv_exp]; omega)
  · refine Or.inr ⟨by simp [sq, hge, hhe], ?_⟩
    simp only [sq, AffRat.mul_shift, AffRat.inv_exp, AffRat.inv_shift, hge, hhe, neg_zero,
      zpow_zero, one_mul]
    exact (by ring : -h.shift + (g.shift + (h.shift + h.shift)) = g.shift + h.shift).symm ▸
      add_pos hgs hhs

/-- **Non-Conradian Left-Order Witness.** The dyadic affine rational group $\mathbb{Z} \ltimes_2
\mathbb{Q}$ admits a left-invariant linear order that is not Conradian. -/
theorem exists_not_isConradianOrder :
    ∃ (G : Type) (_ : Group G) (l : LinearOrder G) (_ : @MulLeftStrictMono G _ l.toLT)
      (_ : Nontrivial G), ¬ @IsConradianOrder G _ l := by
  have _ : Fact ((2 : ℚ) ≠ 0) := ⟨by norm_num⟩
  have hP : IsLeftPositiveCone {f : AffRat 2 | 0 < f.shift ∨ (f.shift = 0 ∧ 0 < f.exp)} := by
    refine ⟨fun {f g} hf hg ↦ ?_, by simp, fun f ↦ ?_⟩
    · have h2 : (0 : ℚ) < (2 : ℚ) ^ f.exp := zpow_pos (by norm_num) f.exp
      rcases hf with hfs | ⟨hfs, hfe⟩ <;> rcases hg with hgs | ⟨hgs, hge⟩
      · exact Or.inl (by simp only [AffRat.mul_shift]; exact add_pos hfs (mul_pos h2 hgs))
      · exact Or.inl (by simp [hgs, hfs])
      · exact Or.inl (by simpa [hfs] using mul_pos h2 hgs)
      · exact Or.inr ⟨by simp [hfs, hgs], add_pos hfe hge⟩
    · have h2 : (0 : ℚ) < (2 : ℚ) ^ (-f.exp) := zpow_pos (by norm_num) (-f.exp)
      exact (lt_trichotomy 0 f.shift).elim3 (Or.inr ∘ Or.inl ∘ Or.inl)
        (fun hs ↦ (lt_trichotomy 0 f.exp).elim3 (fun he ↦ Or.inr (Or.inl (Or.inr ⟨hs.symm, he⟩)))
          (fun he ↦ Or.inl (AffRat.ext he.symm hs.symm))
          fun he ↦ Or.inr (Or.inr (Or.inr ⟨by simp [← hs], by simp [he]⟩)))
        fun hs ↦ Or.inr (Or.inr (Or.inl (by
          simp only [AffRat.inv_shift, Left.neg_pos_iff]; exact mul_neg_of_pos_of_neg h2 hs)))
  refine ⟨AffRat 2, inferInstance, hP.linearOrder, hP.mulLeftStrictMono, inferInstance, fun hC ↦ ?_⟩
  let _ := hP.linearOrder; have _ := hP.mulLeftMono
  have hg : (1 : AffRat 2) < ⟨-1, 1 / 4⟩ := by
    rw [IsLeftPositiveCone.linearOrder_lt_iff, inv_one, one_mul]; exact Or.inl (by norm_num)
  have hh : (1 : AffRat 2) < ⟨-2, 1⟩ := by
    rw [IsLeftPositiveCone.linearOrder_lt_iff, inv_one, one_mul]; exact Or.inl (by norm_num)
  rcases IsLeftPositiveCone.linearOrder_lt_iff hP _ _ |>.mp ((isConradianOrder_iff_sq.mp hC) hg hh)
    with hpos | ⟨hzero, _⟩
  · simp only [sq, AffRat.mul_shift, AffRat.inv_shift] at hpos; norm_num at hpos
  · simp only [sq, AffRat.mul_shift, AffRat.inv_shift] at hzero; norm_num at hzero

/-- **Dyadic & Signed Affine Separation Witness.** There exists a nontrivial group that is locally
indicable, Conradian-orderable, and left-orderable, yet not bi-orderable. -/
theorem exists_isLocallyIndicable_and_not_isBiOrderable :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
      IsLocallyIndicable G ∧ IsConradianOrderable G ∧ IsLeftOrderable G ∧ ¬ IsBiOrderable G := by
  have _ : Fact ((-1 : ℚ) ≠ 0) := ⟨by norm_num⟩
  have hnotBi : ¬ IsBiOrderable (AffRat (-1)) :=
    not_isBiOrderable_of_conj_swap ⟨1, 0⟩ (x := ⟨0, 1⟩) (y := ⟨0, -1⟩)
      (fun h ↦ (by norm_num : (1 : ℚ) ≠ -1) (congrArg AffRat.shift h))
      (by ext <;> simp) (by ext <;> simp)
  exact ⟨AffRat (-1), inferInstance, inferInstance, affRat_isLocallyIndicable,
    affRat_isConradianOrderable, affRat_isLocallyIndicable.isLeftOrderable, hnotBi⟩

/-- Separation witness between left and bi-positive cones: there exists a nontrivial group with a
left positive cone that is not a bi-positive cone. -/
theorem exists_isLeftPositiveCone_and_not_isBiPositiveCone :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (P : Set G),
      IsLeftPositiveCone P ∧ ¬ IsBiPositiveCone P := by
  obtain ⟨G, _, _, _, _, hLO, hnotBi⟩ := exists_isLocallyIndicable_and_not_isBiOrderable
  obtain ⟨P, hP⟩ := isLeftOrderable_iff_exists_leftPositiveCone.mp hLO
  exact ⟨G, inferInstance, inferInstance, P, hP, fun hBi ↦
    hnotBi (isBiOrderable_iff_exists_biPositiveCone.mpr ⟨P, hBi⟩)⟩
end IndicabilityTheorems
end Group
