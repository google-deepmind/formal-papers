module

public import Mathlib.Order.Completion

/-!
# Dedekind–MacNeille Closure, Normal Cuts, and Completion Density

This module develops the Dedekind–MacNeille closure operator
$\mathrm{cl}(S) = (S^\uparrow)^\downarrow$ on subsets of a preordered or partially ordered set $P$,
characterizes normal cuts as closed sets of
$\mathrm{cl}$ and as lower-bound polars $T^\downarrow$, establishes the canonical order isomorphism
between Mathlib's `DedekindCut P` and the subtype of normal cuts ordered by inclusion, and proves
that the principal cut embedding `DedekindCut.principal` is join-dense and meet-dense and preserves
all existing suprema, infima, binary meets/joins, and top/bottom bounds.

## Main declarations

- `Order.dmClosure`: the Dedekind–MacNeille `ClosureOperator (Set P)` sending `S` to
  `lowerBounds (upperBounds S)`.
- `Order.IsNormalCut`: predicate asserting `lowerBounds (upperBounds S) = S` on subsets of a
  partial order, with characterizations via `ClosureOperator.Closeds` and `lowerBounds`.
- `DedekindCut.normalCutOrderIso`: canonical order isomorphism
  `DedekindCut P ≃o {S : Set P // Order.IsNormalCut S}` sending `A` to `⟨A.left, ...⟩`.
- `DedekindCut.biSup_left_principal`, `DedekindCut.biInf_right_principal`: join-density and
  meet-density of `DedekindCut.principal` in `DedekindCut P`.
- `DedekindCut.isLUB_image_principal`, `DedekindCut.isGLB_image_principal`,
  `DedekindCut.principal_inf`, `DedekindCut.principal_sup`, `DedekindCut.principal_bot`,
  `DedekindCut.principal_top`: preservation of all existing suprema, infima, and lattice bounds by
  `DedekindCut.principal`.

## References

* Sándor Jenei, *Densification in classes of involutive commutative residuated lattices*,
  arXiv:2312.05845 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Order

section Preorder

variable {P : Type*} [Preorder P]

variable (P) in
/-- The Dedekind–MacNeille closure operator $\mathrm{cl}(S) = (S^\uparrow)^\downarrow$ on subsets
of a preordered set `P`, sending `S` to `lowerBounds (upperBounds S)`. -/
def dmClosure : ClosureOperator (Set P) where
  toFun S := lowerBounds (upperBounds S)
  monotone' _ _ h := lowerBounds_mono_set (upperBounds_mono_set h)
  le_closure' _ := subset_lowerBounds_upperBounds _
  idempotent' S := Set.Subset.antisymm
    (lowerBounds_mono_set (subset_upperBounds_lowerBounds (upperBounds S)))
    (subset_lowerBounds_upperBounds _)

variable (P) in
/-- Definitional unfolding of `Order.dmClosure`. -/
lemma dmClosure_def : ⇑(dmClosure P) = fun S : Set P ↦ lowerBounds (upperBounds S) := rfl

/-- Evaluation of `Order.dmClosure P` on a subset `S : Set P`. -/
@[grind =]
lemma dmClosure_apply (S : Set P) : dmClosure P S = lowerBounds (upperBounds S) := rfl

/-- Membership characterization for `Order.dmClosure P S`: `x` lies in `dmClosure P S` if and only
if `x` is at most every upper bound of `S`. -/
@[simp, grind =]
lemma mem_dmClosure_iff {S : Set P} {x : P} :
    x ∈ dmClosure P S ↔ ∀ b ∈ upperBounds S, x ≤ b := Iff.rfl

/-- Extensiveness of the Dedekind–MacNeille closure: $S \subseteq \mathrm{cl}(S)$. -/
theorem subset_dmClosure (S : Set P) : S ⊆ dmClosure P S :=
  (dmClosure P).le_closure S

/-- Monotonicity of the Dedekind–MacNeille closure:
$S \subseteq T \implies \mathrm{cl}(S) \subseteq \mathrm{cl}(T)$. -/
theorem dmClosure_mono {S T : Set P} (h : S ⊆ T) : dmClosure P S ⊆ dmClosure P T :=
  (dmClosure P).monotone h

/-- Triple polarity identity: $\mathrm{cl}(S)^\uparrow = S^\uparrow$. -/
@[simp, grind =]
theorem upperBounds_dmClosure (S : Set P) : upperBounds (dmClosure P S) = upperBounds S :=
  Set.Subset.antisymm (upperBounds_mono_set (subset_dmClosure S))
    (subset_upperBounds_lowerBounds (upperBounds S))

/-- Idempotence of the Dedekind–MacNeille closure:
$\mathrm{cl}(\mathrm{cl}(S)) = \mathrm{cl}(S)$. -/
@[grind =]
theorem dmClosure_dmClosure (S : Set P) : dmClosure P (dmClosure P S) = dmClosure P S :=
  (dmClosure P).idempotent S

/-- The Dedekind–MacNeille closure of `∅` is the set of elements below all elements of `P`. -/
@[simp, grind =]
lemma dmClosure_empty : dmClosure P (∅ : Set P) = lowerBounds Set.univ := by
  rw [dmClosure_apply, upperBounds_empty]

/-- The Dedekind–MacNeille closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
lemma dmClosure_univ : dmClosure P (Set.univ : Set P) = Set.univ :=
  (dmClosure P).closure_top

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- The Dedekind–MacNeille closure of a singleton `{x}` in a partially ordered set `P` is the
principal lower set `Set.Iic x`. -/
@[simp, grind =]
lemma dmClosure_singleton (x : P) : dmClosure P ({x} : Set P) = Set.Iic x := by
  rw [dmClosure_apply, upperBounds_singleton, isLeast_Ici.lowerBounds_eq]

/-- A subset `S : Set P` of a partially ordered set `P` is a normal cut (or Dedekind–MacNeille
closed ideal) if `lowerBounds (upperBounds S) = S`. -/
def IsNormalCut (S : Set P) : Prop := lowerBounds (upperBounds S) = S

/-- Definitional unfolding of `Order.IsNormalCut`. -/
@[simp, grind =]
lemma isNormalCut_iff {S : Set P} : IsNormalCut S ↔ lowerBounds (upperBounds S) = S := Iff.rfl

/-- Characterization of `Order.IsNormalCut S` as fixed points `dmClosure P S = S`. -/
lemma isNormalCut_iff_dmClosure_eq {S : Set P} : IsNormalCut S ↔ dmClosure P S = S := Iff.rfl

/-- Characterization of `Order.IsNormalCut S` as closed sets `(dmClosure P).IsClosed S`. -/
lemma isNormalCut_iff_isClosed {S : Set P} : IsNormalCut S ↔ (dmClosure P).IsClosed S :=
  (dmClosure P).isClosed_iff.symm

/-- A subset `S : Set P` is a normal cut if and only if it belongs to the closed sets
`(dmClosure P).Closeds` of the Dedekind–MacNeille closure operator. -/
theorem isNormalCut_iff_mem_closeds {S : Set P} :
    IsNormalCut S ↔ S ∈ Set.range ((↑) : (dmClosure P).Closeds → Set P) :=
  ⟨fun h ↦ ⟨⟨S, isNormalCut_iff_isClosed.mp h⟩, rfl⟩,
   by rintro ⟨C, rfl⟩; exact isNormalCut_iff_isClosed.mpr C.property⟩

/-- A subset `S : Set P` is a normal cut if and only if `S = lowerBounds T` for some `T : Set P`. -/
theorem isNormalCut_iff_exists_lowerBounds {S : Set P} :
    IsNormalCut S ↔ ∃ T : Set P, S = lowerBounds T := by
  refine ⟨fun h ↦ ⟨upperBounds S, h.symm⟩, ?_⟩
  rintro ⟨T, rfl⟩
  exact Set.Subset.antisymm (lowerBounds_mono_set (subset_upperBounds_lowerBounds T))
    (subset_lowerBounds_upperBounds (lowerBounds T))

/-- The Dedekind–MacNeille closure `dmClosure P S` of any subset `S : Set P` is a normal cut. -/
lemma isNormalCut_dmClosure (S : Set P) : IsNormalCut (dmClosure P S) :=
  dmClosure_dmClosure S

/-- The universal set `Set.univ` is a normal cut in `P`. -/
lemma isNormalCut_univ : IsNormalCut (Set.univ : Set P) :=
  dmClosure_univ

/-- Every principal lower set `Set.Iic x` in a partially ordered set `P` is a normal cut. -/
lemma isNormalCut_Iic (x : P) : IsNormalCut (Set.Iic x) :=
  isNormalCut_iff_exists_lowerBounds.mpr ⟨{x}, (lowerBounds_singleton (a := x)).symm⟩

/-- Normal cuts are closed under binary intersection. -/
lemma IsNormalCut.inter {S T : Set P} (hS : IsNormalCut S) (hT : IsNormalCut T) :
    IsNormalCut (S ∩ T) :=
  Set.Subset.antisymm
    (fun _ hx ↦ ⟨(isNormalCut_iff_dmClosure_eq.mp hS ▸ dmClosure_mono Set.inter_subset_left) hx,
      (isNormalCut_iff_dmClosure_eq.mp hT ▸ dmClosure_mono Set.inter_subset_right) hx⟩)
    (subset_dmClosure _)

end PartialOrder

end Order

namespace DedekindCut

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- The left set `A.left` of any `A : DedekindCut P` is a normal cut. -/
lemma isNormalCut_left (A : DedekindCut P) : Order.IsNormalCut A.left := by
  rw [Order.isNormalCut_iff, A.upperBounds_left, A.lowerBounds_right]

variable (P) in
/-- Canonical order isomorphism between `DedekindCut P` and the subtype of normal cuts of `P`
ordered by set inclusion, sending `A` to `⟨A.left, A.isNormalCut_left⟩`. -/
def normalCutOrderIso : DedekindCut P ≃o {S : Set P // Order.IsNormalCut S} where
  toFun A := ⟨A.left, A.isNormalCut_left⟩
  invFun S :=
    { extent := S.val
      intent := upperBounds S.val
      upperPolar_extent := rfl
      lowerPolar_intent := S.property }
  left_inv _ := ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := left_subset_left_iff

variable (P) in
/-- Definitional unfolding of `DedekindCut.normalCutOrderIso`. -/
lemma normalCutOrderIso_def (A : DedekindCut P) :
    normalCutOrderIso P A = ⟨A.left, A.isNormalCut_left⟩ := rfl

/-- Coercing `DedekindCut.normalCutOrderIso P A` to `Set P` yields `A.left`. -/
@[simp, grind =]
lemma coe_normalCutOrderIso_apply (A : DedekindCut P) :
    (normalCutOrderIso P A : Set P) = A.left := rfl

/-- The left set of `(DedekindCut.normalCutOrderIso P).symm S` is `(S : Set P)`. -/
@[simp, grind =]
lemma left_normalCutOrderIso_symm_apply (S : {S : Set P // Order.IsNormalCut S}) :
    ((normalCutOrderIso P).symm S).left = (S : Set P) := rfl

/-- The right set of `(DedekindCut.normalCutOrderIso P).symm S` is `upperBounds (S : Set P)`. -/
@[simp, grind =]
lemma right_normalCutOrderIso_symm_apply (S : {S : Set P // Order.IsNormalCut S}) :
    ((normalCutOrderIso P).symm S).right = upperBounds (S : Set P) := rfl

/-- Join-density of principal cuts in `DedekindCut P`: every Dedekind cut is the supremum of the
principal cuts of elements in its left set. -/
theorem biSup_left_principal (A : DedekindCut P) :
    (⨆ a ∈ A.left, DedekindCut.principal a) = A :=
  le_antisymm (iSup₂_le fun _ ha ↦ principal_le_iff.mpr ha)
    (left_subset_left_iff.mp fun a ha ↦ principal_le_iff.mp (le_iSup₂_of_le a ha le_rfl))

/-- Meet-density of principal cuts in `DedekindCut P`: every Dedekind cut is the infimum of the
principal cuts of elements in its right set. -/
theorem biInf_right_principal (A : DedekindCut P) :
    (⨅ b ∈ A.right, DedekindCut.principal b) = A :=
  le_antisymm
    (right_subset_right_iff.mp fun b hb ↦ le_principal_iff.mp (iInf₂_le_of_le b hb le_rfl))
    (le_iInf₂ fun _ hb ↦ le_principal_iff.mpr hb)

/-- The principal cut embedding preserves all existing suprema (`IsLUB`) in `P`. -/
theorem isLUB_image_principal {S : Set P} {x : P} (h : IsLUB S x) :
    IsLUB (DedekindCut.principal '' S) (DedekindCut.principal x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact principal_le_principal.mpr (h.1 hs)
  · intro A hA
    rw [principal_le_iff, ← A.lowerBounds_right]
    intro b hb
    rw [← A.upperBounds_left] at hb
    exact h.2 fun s hs ↦ hb (principal_le_iff.mp (hA (Set.mem_image_of_mem _ hs)))

/-- The principal cut embedding preserves all existing infima (`IsGLB`) in `P`. -/
theorem isGLB_image_principal {S : Set P} {x : P} (h : IsGLB S x) :
    IsGLB (DedekindCut.principal '' S) (DedekindCut.principal x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact principal_le_principal.mpr (h.1 hs)
  · intro A hA
    rw [le_principal_iff, ← A.upperBounds_left]
    intro a ha
    refine h.2 fun s hs ↦ ?_
    have hsA : s ∈ A.right := le_principal_iff.mp (hA (Set.mem_image_of_mem _ hs))
    rw [← A.upperBounds_left] at hsA
    exact hsA ha

/-- When `P` is nontrivial, `DedekindCut P` is nontrivial. -/
instance instNontrivial [Nontrivial P] : Nontrivial (DedekindCut P) :=
  principalEmbedding.injective.nontrivial

end PartialOrder

section LatticeBounds

/-- In a meet-semilattice `L`, `DedekindCut.principal` preserves binary meets. -/
@[simp, grind =]
theorem principal_inf {L : Type*} [SemilatticeInf L] (x y : L) :
    DedekindCut.principal (x ⊓ y) = DedekindCut.principal x ⊓ DedekindCut.principal y :=
  ext (Set.ext fun _ ↦ le_inf_iff)

/-- In a join-semilattice `L`, `DedekindCut.principal` preserves binary joins. -/
@[simp, grind =]
theorem principal_sup {L : Type*} [SemilatticeSup L] (x y : L) :
    DedekindCut.principal (x ⊔ y) = DedekindCut.principal x ⊔ DedekindCut.principal y :=
  ext' (Set.ext fun _ ↦ sup_le_iff)

/-- In a partial order with bottom, `DedekindCut.principal` preserves `⊥`. -/
@[simp, grind =]
theorem principal_bot {P : Type*} [PartialOrder P] [OrderBot P] :
    DedekindCut.principal (⊥ : P) = ⊥ :=
  ext' Set.Ici_bot

/-- In a partial order with top, `DedekindCut.principal` preserves `⊤`. -/
@[simp, grind =]
theorem principal_top {P : Type*} [PartialOrder P] [OrderTop P] :
    DedekindCut.principal (⊤ : P) = ⊤ :=
  ext Set.Iic_top

end LatticeBounds

end DedekindCut

section MacNeilleCompletionWitnesses

/-- Positive witness: `Set.Iic (0 : ℤ)` is a normal cut in `ℤ`. -/
lemma isNormalCut_Iic_zero_int : Order.IsNormalCut (Set.Iic (0 : ℤ)) :=
  Order.isNormalCut_Iic 0

/-- Negative witness: `{1}` is not a normal cut in `ℤ`. -/
lemma not_isNormalCut_singleton_one_int : ¬ Order.IsNormalCut ({1} : Set ℤ) := by
  rw [Order.isNormalCut_iff_dmClosure_eq, Order.dmClosure_singleton]
  intro h
  have h0 : (0 : ℤ) ∈ ({1} : Set ℤ) := h ▸ (by decide : (0 : ℤ) ∈ Set.Iic 1)
  exact absurd (Set.mem_singleton_iff.mp h0) (by decide)

end MacNeilleCompletionWitnesses
