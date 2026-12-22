module

public import PaperLib.Order.LinearOrder.Scattered.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Basic

import PaperLib.Order.LinearOrder.Condensation.Basic
import PaperLib.Topology.Order.SuslinLine.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Rat.Encodable
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# $\Gamma$-Free, $\sigma$-Well-Ordered, and $\sigma$-Scattered Linear Orders

This module develops $\Gamma$-freeness (`PaperLib.Order.IsOrderTypeFree`), $\sigma$-well-ordered
linear orders (`PaperLib.Order.IsSigmaWellOrdered`, `PaperLib.Order.IsSigmaWellOrderedSet`),
$\sigma$-scattered linear orders (`PaperLib.Order.IsSigmaScattered`,
`PaperLib.Order.IsSigmaScatteredSet`), and **Todorčević's 1985 Characterization Theorem**
($X \not\rightarrow (\omega^*)_\omega^1$ iff $X$ is $\sigma$-scattered and
$\omega_1^{\mathrm{op}}$-free):

1. **$\Gamma$-freeness (`PaperLib.Order.IsOrderTypeFree`)**: absence of an order embedding
   `Γ ↪o X`, with unfolding API, pullback along order embeddings, invariance under order
   isomorphisms, and order duality.
2. **$\sigma$-well-ordered and $\sigma$-scattered linear orders**: countable unions of well-ordered
   or scattered subsets, with ambient union characterizations, hereditary monotonicity, finite and
   countable union closure, well-order and countability sufficiency, order-isomorphism invariance,
   and inclusion of $\sigma$-well-ordered chains in $\sigma$-scattered chains.
3. **Todorčević's 1985 Characterization Theorem**:
   - Forward direction: every $\sigma$-well-ordered chain is $\sigma$-scattered and admits no
     order embedding of $\omega_1^{\mathrm{op}}$.
   - Backward direction: for a scattered, $\omega_1^{\mathrm{op}}$-free linear order `Y`, the
     condensation `c.r x y ↔ IsSigmaWellOrderedSet (Set.uIcc x y)` has $\sigma$-well-ordered
     upper and lower class rays (using Hausdorff cofinal and coinitial sequences), forcing its
     quotient `c.Quotient` to be densely ordered and hence a subsingleton.
   - Consequences: universe-polymorphic characterization
     `PaperLib.Order.isSigmaWellOrdered_iff_isSigmaScattered_and_omega1DualFree_univ` and the
     countable / $\sigma$-well-ordered / $\sigma$-scattered `List.TFAE` equivalence
     `PaperLib.Order.countable_tfae_of_omega1Free_omega1DualFree` for $\omega_1$-free and
     $\omega_1^{\mathrm{op}}$-free linear orders.
4. **Concrete witnesses**: positive witnesses on `ℕ`, `ℕᵒᵈ`, `ℚ`, and `ω₁`, and negative
   witnesses on `ℝ` and `ω₁ᵒᵈ`.

## Main declarations

- `PaperLib.Order.IsOrderTypeFree`, `PaperLib.Order.isOrderTypeFree_def`,
  `PaperLib.Order.isOrderTypeFree_iff`, `PaperLib.Order.IsOrderTypeFree.of_orderEmbedding`,
  `PaperLib.Order.OrderIso.isOrderTypeFree_iff`,
  `PaperLib.Order.OrderIso.isOrderTypeFree_left_iff`,
  `PaperLib.Order.isOrderTypeFree_orderDual_iff`,
  `PaperLib.Order.isOrderTypeFree_orderDual_right_iff`
- `PaperLib.Order.IsSigmaWellOrdered`, `PaperLib.Order.isSigmaWellOrdered_def`,
  `PaperLib.Order.isSigmaWellOrdered_iff`, `PaperLib.Order.IsSigmaWellOrderedSet`,
  `PaperLib.Order.isSigmaWellOrderedSet_def`, `PaperLib.Order.isSigmaWellOrderedSet_iff`
- `PaperLib.Order.IsSigmaScattered`, `PaperLib.Order.isSigmaScattered_def`,
  `PaperLib.Order.isSigmaScattered_iff`, `PaperLib.Order.IsSigmaScatteredSet`,
  `PaperLib.Order.isSigmaScatteredSet_def`, `PaperLib.Order.isSigmaScatteredSet_iff`
- `PaperLib.Order.IsSigmaWellOrdered.of_orderEmbedding`,
  `PaperLib.Order.IsSigmaWellOrderedSet.mono`, `PaperLib.Order.IsSigmaWellOrderedSet.union`,
  `PaperLib.Order.IsSigmaWellOrderedSet.iUnion_nat`,
  `PaperLib.Order.IsSigmaWellOrdered.of_wellFoundedLT`,
  `PaperLib.Order.IsSigmaWellOrdered.of_countable`,
  `PaperLib.Order.IsSigmaWellOrderedSet.of_countable`,
  `PaperLib.Order.OrderIso.isSigmaWellOrdered_iff`
- `PaperLib.Order.IsSigmaScattered.of_orderEmbedding`,
  `PaperLib.Order.IsSigmaScatteredSet.mono`, `PaperLib.Order.IsSigmaScatteredSet.union`,
  `PaperLib.Order.IsSigmaScatteredSet.iUnion_nat`,
  `PaperLib.Order.IsSigmaScattered.of_isScattered`,
  `PaperLib.Order.IsSigmaScattered.of_isSigmaWellOrdered`,
  `PaperLib.Order.OrderIso.isSigmaScattered_iff`
- `PaperLib.Order.IsSigmaWellOrdered.isSigmaScattered`,
  `PaperLib.Order.IsSigmaWellOrdered.isOrderTypeFree_omega1Dual`,
  `PaperLib.Order.isSigmaWellOrdered_of_isScattered_of_omega1DualFree`,
  `PaperLib.Order.isSigmaWellOrdered_iff_isSigmaScattered_and_omega1DualFree`,
  `PaperLib.Order.isSigmaWellOrdered_iff_isSigmaScattered_and_omega1DualFree_univ`,
  `PaperLib.Order.countable_tfae_of_omega1Free_omega1DualFree`
- `PaperLib.Order.isSigmaWellOrdered_nat`, `PaperLib.Order.isSigmaWellOrdered_natDual`,
  `PaperLib.Order.isSigmaWellOrdered_rat`, `PaperLib.Order.not_isSigmaWellOrdered_real`,
  `PaperLib.Order.isSigmaWellOrdered_omega1`, `PaperLib.Order.not_isSigmaWellOrdered_omega1Dual`

## References

- S. Todorčević, *Partition relations for partially ordered sets*, 1985,
  doi:10.1007/bf02392535.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press, New York,
  1982, ISBN 978-0-12-597680-0.
- T. Jech, *Set Theory*, The Third Millennium Edition, Springer Monographs in Mathematics,
  Springer, Berlin, 2003, doi:10.1007/3-540-44761-x.
-/

public section

universe u v

open Cardinal Ordinal OrderDual Set

namespace PaperLib.Order

/-! ### $\Gamma$-freeness, $\sigma$-well-ordered, and $\sigma$-scattered linear orders -/

section Definitions

/-- A linear order `X` is `Γ`-free (`PaperLib.Order.IsOrderTypeFree Γ X`) if there exists no order
embedding `Γ ↪o X`. -/
@[expose] def IsOrderTypeFree (Γ X : Type*) [LinearOrder Γ] [LinearOrder X] : Prop :=
  IsEmpty (Γ ↪o X)

/-- Definitional expansion of `PaperLib.Order.IsOrderTypeFree`. -/
theorem isOrderTypeFree_def (Γ X : Type*) [LinearOrder Γ] [LinearOrder X] :
    IsOrderTypeFree Γ X ↔ IsEmpty (Γ ↪o X) := Iff.rfl

/-- A linear order `X` is `Γ`-free if and only if `Γ ↪o X` is empty. -/
@[simp, grind =]
theorem isOrderTypeFree_iff {Γ X : Type*} [LinearOrder Γ] [LinearOrder X] :
    IsOrderTypeFree Γ X ↔ IsEmpty (Γ ↪o X) := Iff.rfl

/-- `Γ`-freeness pulls back along any order embedding. -/
theorem IsOrderTypeFree.of_orderEmbedding {Γ X Y : Type*} [LinearOrder Γ] [LinearOrder X]
    [LinearOrder Y] (hY : IsOrderTypeFree Γ Y) (f : X ↪o Y) : IsOrderTypeFree Γ X :=
  ⟨fun g ↦ hY.false (g.trans f)⟩

/-- Order-isomorphic linear orders are simultaneously `Γ`-free or not `Γ`-free. -/
theorem OrderIso.isOrderTypeFree_iff {Γ X Y : Type*} [LinearOrder Γ] [LinearOrder X]
    [LinearOrder Y] (e : X ≃o Y) : IsOrderTypeFree Γ X ↔ IsOrderTypeFree Γ Y :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

/-- Order-isomorphic pattern linear orders define equivalent freeness predicates. -/
theorem OrderIso.isOrderTypeFree_left_iff {Γ₁ Γ₂ X : Type*} [LinearOrder Γ₁]
    [LinearOrder Γ₂] [LinearOrder X] (e : Γ₁ ≃o Γ₂) :
    IsOrderTypeFree Γ₁ X ↔ IsOrderTypeFree Γ₂ X :=
  ⟨fun h ↦ ⟨fun f ↦ h.false (e.toOrderEmbedding.trans f)⟩,
    fun h ↦ ⟨fun f ↦ h.false (e.symm.toOrderEmbedding.trans f)⟩⟩

/-- Order reversal preserves pattern freeness when dualizing both the pattern and the host. -/
theorem isOrderTypeFree_orderDual_iff (Γ X : Type*) [LinearOrder Γ] [LinearOrder X] :
    IsOrderTypeFree Γᵒᵈ Xᵒᵈ ↔ IsOrderTypeFree Γ X :=
  ⟨fun h ↦ ⟨fun f ↦ h.false f.dual⟩, fun h ↦ ⟨fun f ↦ h.false f.dual⟩⟩

/-- A dual linear order `Xᵒᵈ` is `Γ`-free if and only if `X` is `Γᵒᵈ`-free. -/
theorem isOrderTypeFree_orderDual_right_iff (Γ X : Type*) [LinearOrder Γ] [LinearOrder X] :
    IsOrderTypeFree Γ Xᵒᵈ ↔ IsOrderTypeFree Γᵒᵈ X :=
  ⟨fun h ↦ ⟨fun f ↦ h.false (OrderEmbedding.ofStrictMono
      (fun a ↦ OrderDual.toDual (f (OrderDual.toDual a))) fun _ _ hab ↦ f.strictMono hab)⟩,
   fun h ↦ ⟨fun f ↦ h.false (OrderEmbedding.ofStrictMono
      (fun a ↦ OrderDual.ofDual (f (OrderDual.ofDual a))) fun _ _ hab ↦ f.strictMono hab)⟩⟩

/-- A linear order `X` is *σ-well-ordered* if `X` can be covered by countably many well-ordered
subsets. -/
@[expose] def IsSigmaWellOrdered (X : Type*) [LinearOrder X] : Prop :=
  ∃ A : ℕ → Set X, (⋃ n, A n) = Set.univ ∧ ∀ n, WellFoundedLT ↥(A n)

/-- Definitional expansion of `PaperLib.Order.IsSigmaWellOrdered`. -/
theorem isSigmaWellOrdered_def (X : Type*) [LinearOrder X] :
    IsSigmaWellOrdered X ↔
      ∃ A : ℕ → Set X, (⋃ n, A n) = Set.univ ∧ ∀ n, WellFoundedLT ↥(A n) := Iff.rfl

/-- A linear order `X` is σ-well-ordered iff `Set.univ` is a countable union of well-ordered
subsets. -/
@[grind =]
theorem isSigmaWellOrdered_iff {X : Type*} [LinearOrder X] :
    IsSigmaWellOrdered X ↔
      ∃ A : ℕ → Set X, (⋃ n, A n) = Set.univ ∧ ∀ n, WellFoundedLT ↥(A n) := Iff.rfl

/-- A subset `S : Set X` of a linear order is *σ-well-ordered* if `↥S` is σ-well-ordered in its
induced linear order. -/
@[expose] def IsSigmaWellOrderedSet {X : Type*} [LinearOrder X] (S : Set X) : Prop :=
  IsSigmaWellOrdered ↥S

/-- Definitional expansion of `PaperLib.Order.IsSigmaWellOrderedSet`. -/
theorem isSigmaWellOrderedSet_def {X : Type*} [LinearOrder X] (S : Set X) :
    IsSigmaWellOrderedSet S ↔ IsSigmaWellOrdered ↥S := Iff.rfl

/-- A subset `S : Set X` is σ-well-ordered iff `↥S` is σ-well-ordered. -/
@[simp, grind =]
theorem isSigmaWellOrderedSet_iff {X : Type*} [LinearOrder X] {S : Set X} :
    IsSigmaWellOrderedSet S ↔ IsSigmaWellOrdered ↥S := Iff.rfl

/-- A linear order `X` is *σ-scattered* if `X` can be covered by countably many scattered
subsets. -/
@[expose] def IsSigmaScattered (X : Type*) [LinearOrder X] : Prop :=
  ∃ S : ℕ → Set X, (⋃ n, S n) = Set.univ ∧ ∀ n, IsScattered ↥(S n)

/-- Definitional expansion of `PaperLib.Order.IsSigmaScattered`. -/
theorem isSigmaScattered_def (X : Type*) [LinearOrder X] :
    IsSigmaScattered X ↔
      ∃ S : ℕ → Set X, (⋃ n, S n) = Set.univ ∧ ∀ n, IsScattered ↥(S n) := Iff.rfl

/-- A linear order `X` is σ-scattered iff `Set.univ` is a countable union of scattered subsets. -/
@[grind =]
theorem isSigmaScattered_iff {X : Type*} [LinearOrder X] :
    IsSigmaScattered X ↔
      ∃ S : ℕ → Set X, (⋃ n, S n) = Set.univ ∧ ∀ n, IsScattered ↥(S n) := Iff.rfl

/-- A subset `S : Set X` of a linear order is *σ-scattered* if `↥S` is σ-scattered in its induced
linear order. -/
@[expose] def IsSigmaScatteredSet {X : Type*} [LinearOrder X] (S : Set X) : Prop :=
  IsSigmaScattered ↥S

/-- Definitional expansion of `PaperLib.Order.IsSigmaScatteredSet`. -/
theorem isSigmaScatteredSet_def {X : Type*} [LinearOrder X] (S : Set X) :
    IsSigmaScatteredSet S ↔ IsSigmaScattered ↥S := Iff.rfl

/-- A subset `S : Set X` is σ-scattered iff `↥S` is σ-scattered. -/
@[simp, grind =]
theorem isSigmaScatteredSet_iff {X : Type*} [LinearOrder X] {S : Set X} :
    IsSigmaScatteredSet S ↔ IsSigmaScattered ↥S := Iff.rfl

end Definitions

/-! ### Private ambient-cover and well-foundedness helpers -/

section PrivateHelpers

private def univOrderIso (X : Type*) [LE X] : X ≃o ↥(Set.univ : Set X) where
  toFun x := ⟨x, trivial⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma wellFoundedLT_of_orderEmbedding {α β : Type*} [Preorder α] [Preorder β]
    [WellFoundedLT β] (f : α ↪o β) : WellFoundedLT α :=
  f.ltEmbedding.wellFounded wellFounded_lt

private lemma wellFoundedLT_empty_set {X : Type*} [LT X] : WellFoundedLT ↥(∅ : Set X) :=
  ⟨fun x ↦ False.elim (Set.notMem_empty x.val x.property)⟩

private lemma isSigmaWellOrderedSet_iff_exists_subset {X : Type*} [LinearOrder X] {S : Set X} :
    IsSigmaWellOrderedSet S ↔
      ∃ B : ℕ → Set X, S ⊆ (⋃ n, B n) ∧ ∀ n, WellFoundedLT ↥(B n) := by
  refine ⟨fun ⟨A, hcov, hwf⟩ ↦ ⟨fun n ↦ Subtype.val '' A n, ?_, fun n ↦ ?_⟩,
    fun ⟨B, hsub, hwf⟩ ↦ ⟨fun n ↦ Subtype.val ⁻¹' B n, ?_, fun n ↦ ?_⟩⟩
  · intro x hx
    have hmem : (⟨x, hx⟩ : ↥S) ∈ ⋃ n, A n := hcov ▸ Set.mem_univ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨n, ⟨x, hx⟩, hn, rfl⟩
  · have hwf_n := hwf n
    exact wellFoundedLT_of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun x : ↥(Subtype.val '' A n) ↦
        (⟨x.property.choose, x.property.choose_spec.1⟩ : ↥(A n)))
        fun x y hlt ↦ by
          change x.property.choose.val < y.property.choose.val
          rw [x.property.choose_spec.2, y.property.choose_spec.2]
          exact hlt)
  · ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hsub hx)
  · have hwf_n := hwf n
    exact wellFoundedLT_of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun x : ↥(Subtype.val ⁻¹' B n) ↦
          (⟨x.val.val, x.property⟩ : ↥(B n)))
        fun _ _ hlt ↦ hlt)

private lemma isSigmaScatteredSet_iff_exists_subset {X : Type*} [LinearOrder X] {S : Set X} :
    IsSigmaScatteredSet S ↔
      ∃ B : ℕ → Set X, S ⊆ (⋃ n, B n) ∧ ∀ n, IsScattered ↥(B n) := by
  refine ⟨fun ⟨A, hcov, hsc⟩ ↦ ⟨fun n ↦ Subtype.val '' A n, ?_, fun n ↦ ?_⟩,
    fun ⟨B, hsub, hsc⟩ ↦ ⟨fun n ↦ Subtype.val ⁻¹' B n, ?_, fun n ↦ ?_⟩⟩
  · intro x hx
    have hmem : (⟨x, hx⟩ : ↥S) ∈ ⋃ n, A n := hcov ▸ Set.mem_univ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨n, ⟨x, hx⟩, hn, rfl⟩
  · have hsc_n := hsc n
    exact IsScattered.of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun x : ↥(Subtype.val '' A n) ↦
        (⟨x.property.choose, x.property.choose_spec.1⟩ : ↥(A n)))
        fun x y hlt ↦ by
          change x.property.choose.val < y.property.choose.val
          rw [x.property.choose_spec.2, y.property.choose_spec.2]
          exact hlt)
  · ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hsub hx)
  · have hsc_n := hsc n
    exact IsScattered.of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun x : ↥(Subtype.val ⁻¹' B n) ↦
          (⟨x.val.val, x.property⟩ : ↥(B n)))
        fun _ _ hlt ↦ hlt)

private lemma exists_strictMono_of_wellFoundedLT_infinite {W : Type*} [LinearOrder W]
    [WellFoundedLT W] [Infinite W] : ∃ g : ℕ → W, StrictMono g := by
  classical
  let recFun : (k : ℕ) → (∀ j < k, W) → W := fun k ih ↦
    have hne : {w : W | ∀ j : Fin k, w ≠ ih j.val j.isLt}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : (Set.univ : Set W) ⊆ Set.range (fun j : Fin k ↦ ih j.val j.isLt) := fun w _ ↦ by
        by_contra hmem
        have hw : w ∈ {w : W | ∀ j : Fin k, w ≠ ih j.val j.isLt} := fun j heq ↦
          hmem ⟨j, heq.symm⟩
        exact (Set.eq_empty_iff_forall_notMem.mp hemp w) hw
      exact Set.infinite_univ ((Set.finite_range _).subset hsub)
    WellFounded.min wellFounded_lt {w : W | ∀ j : Fin k, w ≠ ih j.val j.isLt} hne
  let g : ℕ → W := WellFounded.fix Nat.lt_wfRel.wf recFun
  have hg_spec : ∀ k : ℕ, ∃ hne : {w : W | ∀ j : Fin k, w ≠ g j}.Nonempty,
      g k = WellFounded.min wellFounded_lt {w : W | ∀ j : Fin k, w ≠ g j} hne := fun k ↦ by
    have hfix : g k = recFun k (fun j _ ↦ g j) := WellFounded.fix_eq Nat.lt_wfRel.wf recFun k
    refine ⟨?_, hfix⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : (Set.univ : Set W) ⊆ Set.range (fun j : Fin k ↦ g j.val) := fun w _ ↦ by
      by_contra hmem
      have hw : w ∈ {w : W | ∀ j : Fin k, w ≠ g j.val} := fun j heq ↦ hmem ⟨j, heq.symm⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hemp w) hw
    exact Set.infinite_univ ((Set.finite_range _).subset hsub)
  refine ⟨g, fun a b hab ↦ ?_⟩
  obtain ⟨hne_a, ha⟩ := hg_spec a
  obtain ⟨hne_b, hb⟩ := hg_spec b
  have hmem_b : g b ∈ {w : W | ∀ j : Fin b, w ≠ g j} :=
    hb ▸ WellFounded.min_mem wellFounded_lt _ hne_b
  have hne : g b ≠ g a := hmem_b ⟨a, hab⟩
  have hmem_a : g b ∈ {w : W | ∀ j : Fin a, w ≠ g j} := fun j ↦ hmem_b ⟨j.val, j.isLt.trans hab⟩
  have hnot_lt : ¬ (g b < g a) := by
    rw [ha]
    exact WellFounded.not_lt_min wellFounded_lt _ hmem_a
  exact lt_of_le_of_ne (le_of_not_gt hnot_lt) hne.symm

private lemma not_wellFoundedLT_of_strictAnti {W : Type*} [Preorder W]
    {f : ℕ → W} (hf : ∀ k : ℕ, f (k + 1) < f k) : ¬ WellFoundedLT W := by
  intro hwf
  obtain ⟨m, ⟨k, rfl⟩, hk⟩ := hwf.has_min (Set.range f) ⟨f 0, 0, rfl⟩
  exact hk (f (k + 1)) ⟨k + 1, rfl⟩ (hf k)

private lemma exists_strictAnti_of_not_wellFoundedLT {W : Type*} [LT W]
    (h : ¬ WellFoundedLT W) : ∃ f : ℕ → W, ∀ k : ℕ, f (k + 1) < f k := by
  classical
  have hne : {x : W | ¬ Acc (· < ·) x}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine h (WellFounded.intro fun x ↦ ?_)
    by_contra hnacc
    exact (Set.eq_empty_iff_forall_notMem.mp hemp x) hnacc
  have hstep : ∀ x : {x : W | ¬ Acc (· < ·) x},
      ∃ y : {x : W | ¬ Acc (· < ·) x}, y.val < x.val := fun ⟨x, hx⟩ ↦ by
    by_contra! hacc
    exact hx (Acc.intro x fun y hyx ↦ by_contra fun hy ↦ hacc ⟨y, hy⟩ hyx)
  choose step hstep using hstep
  refine ⟨fun k ↦ (Nat.iterate step k ⟨hne.some, hne.some_mem⟩).val, fun k ↦ ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hstep _

private noncomputable def toTypeOrderEmbeddingOfLe {o₁ o₂ : Ordinal.{u}} (h : o₁ ≤ o₂) :
    o₁.ToType ↪o o₂.ToType :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ ToType.mk ⟨a.toOrd.val, a.toOrd.property.trans_le h⟩)
    fun _ _ hab ↦ ToType.mk.strictMono (ToType.mk.symm.strictMono hab)

end PrivateHelpers

/-! ### Closure properties of $\sigma$-well-ordered and $\sigma$-scattered linear orders -/

section ClosureAPI

/-- $\sigma$-well-orderedness pulls back along any order embedding. -/
theorem IsSigmaWellOrdered.of_orderEmbedding {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (hY : IsSigmaWellOrdered Y) (f : X ↪o Y) : IsSigmaWellOrdered X := by
  obtain ⟨A, hcov, hwf⟩ := hY
  refine ⟨fun n ↦ f ⁻¹' A n, ?_, fun n ↦ ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (f x))
  · have hwf_n := hwf n
    exact wellFoundedLT_of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun x : ↥(f ⁻¹' A n) ↦ (⟨f x.val, x.property⟩ : ↥(A n)))
        fun _ _ hlt ↦ f.strictMono hlt)

/-- Order-isomorphic linear orders are simultaneously $\sigma$-well-ordered or not. -/
theorem OrderIso.isSigmaWellOrdered_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) : IsSigmaWellOrdered X ↔ IsSigmaWellOrdered Y :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

/-- Hereditary monotonicity of `PaperLib.Order.IsSigmaWellOrderedSet` under subset inclusion. -/
theorem IsSigmaWellOrderedSet.mono {X : Type*} [LinearOrder X] {S T : Set X}
    (hT : IsSigmaWellOrderedSet T) (hST : S ⊆ T) : IsSigmaWellOrderedSet S :=
  hT.of_orderEmbedding (OrderEmbedding.ofStrictMono (Set.inclusion hST) fun _ _ h ↦ h)

/-- Countable (`ℕ`-indexed) union closure of `PaperLib.Order.IsSigmaWellOrderedSet`. -/
theorem IsSigmaWellOrderedSet.iUnion_nat {X : Type*} [LinearOrder X] {S : ℕ → Set X}
    (hS : ∀ n, IsSigmaWellOrderedSet (S n)) : IsSigmaWellOrderedSet (⋃ n, S n) := by
  classical
  choose A hAsub hAwf using fun n ↦ isSigmaWellOrderedSet_iff_exists_subset.mp (hS n)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  refine isSigmaWellOrderedSet_iff_exists_subset.mpr
    ⟨fun n ↦ A (e n).1 (e n).2, ?_, fun n ↦ hAwf (e n).1 (e n).2⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hAsub i hi)
  obtain ⟨n, hn⟩ := he (i, j)
  exact Set.mem_iUnion.mpr ⟨n, hn ▸ hj⟩

/-- Binary union closure of `PaperLib.Order.IsSigmaWellOrderedSet`. -/
theorem IsSigmaWellOrderedSet.union {X : Type*} [LinearOrder X] {S T : Set X}
    (hS : IsSigmaWellOrderedSet S) (hT : IsSigmaWellOrderedSet T) :
    IsSigmaWellOrderedSet (S ∪ T) := by
  let F : ℕ → Set X := fun n ↦ if n = 0 then S else T
  have hF : ∀ n : ℕ, IsSigmaWellOrderedSet (F n) := fun n ↦ by
    rcases n with _ | _
    · exact hS
    · exact hT
  have hsub : S ∪ T ⊆ ⋃ n : ℕ, F n := by
    rintro x (hx | hx)
    · exact Set.mem_iUnion.mpr ⟨0, hx⟩
    · exact Set.mem_iUnion.mpr ⟨1, hx⟩
  exact (IsSigmaWellOrderedSet.iUnion_nat hF).mono hsub

private lemma isSigmaWellOrderedSet_iUnion_countable {X ι : Type*} [LinearOrder X] [Countable ι]
    {S : ι → Set X} (hS : ∀ i, IsSigmaWellOrderedSet (S i)) :
    IsSigmaWellOrderedSet (⋃ i, S i) := by
  rcases isEmpty_or_nonempty ι with hne | hne
  · have hemp : (⋃ i, S i) = ∅ := Set.iUnion_of_empty S
    rw [hemp]
    exact isSigmaWellOrderedSet_iff_exists_subset.mpr
      ⟨fun _ ↦ ∅, fun _ h ↦ False.elim h, fun _ ↦ wellFoundedLT_empty_set⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have heq : (⋃ i, S i) = ⋃ n : ℕ, S (f n) := by
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ let ⟨n, hn⟩ := hf i; ⟨n, hn ▸ hi⟩, fun ⟨n, hn⟩ ↦ ⟨f n, hn⟩⟩
    rw [heq]
    exact IsSigmaWellOrderedSet.iUnion_nat fun n ↦ hS (f n)

/-- Every well-ordered linear order is $\sigma$-well-ordered. -/
theorem IsSigmaWellOrdered.of_wellFoundedLT (X : Type*) [LinearOrder X] [WellFoundedLT X] :
    IsSigmaWellOrdered X :=
  ⟨fun _ ↦ Set.univ, Set.iUnion_const _, fun _ ↦
    wellFoundedLT_of_orderEmbedding (OrderEmbedding.subtype (· ∈ (Set.univ : Set X)))⟩

/-- Every countable linear order is $\sigma$-well-ordered. -/
theorem IsSigmaWellOrdered.of_countable (X : Type*) [LinearOrder X] [Countable X] :
    IsSigmaWellOrdered X := by
  rcases isEmpty_or_nonempty X with hne | hne
  · refine ⟨fun _ ↦ ∅, ?_, fun _ ↦ wellFoundedLT_empty_set⟩
    ext x
    exact isEmptyElim x
  · obtain ⟨f, hf⟩ := exists_surjective_nat X
    refine ⟨fun n ↦ {f n}, ?_, fun n ↦ ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      obtain ⟨n, rfl⟩ := hf x
      exact ⟨n, rfl⟩
    · exact ⟨fun x ↦ Acc.intro x fun y hy ↦
        False.elim (ne_of_lt hy (Subtype.ext (y.property.trans x.property.symm)))⟩

/-- Every countable subset of a linear order is $\sigma$-well-ordered. -/
theorem IsSigmaWellOrderedSet.of_countable {X : Type*} [LinearOrder X] {S : Set X}
    (hS : S.Countable) : IsSigmaWellOrderedSet S :=
  have : Countable ↥S := hS.to_subtype
  IsSigmaWellOrdered.of_countable ↥S

/-- $\sigma$-scatteredness pulls back along any order embedding. -/
theorem IsSigmaScattered.of_orderEmbedding {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (hY : IsSigmaScattered Y) (f : X ↪o Y) : IsSigmaScattered X := by
  obtain ⟨S, hcov, hsc⟩ := hY
  refine ⟨fun n ↦ f ⁻¹' S n, ?_, fun n ↦ ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (f x))
  · have hsc_n := hsc n
    exact IsScattered.of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun x : ↥(f ⁻¹' S n) ↦ (⟨f x.val, x.property⟩ : ↥(S n)))
        fun _ _ hlt ↦ f.strictMono hlt)

/-- Order-isomorphic linear orders are simultaneously $\sigma$-scattered or not. -/
theorem OrderIso.isSigmaScattered_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) : IsSigmaScattered X ↔ IsSigmaScattered Y :=
  ⟨fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding,
    fun h ↦ h.of_orderEmbedding e.toOrderEmbedding⟩

/-- Hereditary monotonicity of `PaperLib.Order.IsSigmaScatteredSet` under subset inclusion. -/
theorem IsSigmaScatteredSet.mono {X : Type*} [LinearOrder X] {S T : Set X}
    (hT : IsSigmaScatteredSet T) (hST : S ⊆ T) : IsSigmaScatteredSet S :=
  hT.of_orderEmbedding (OrderEmbedding.ofStrictMono (Set.inclusion hST) fun _ _ h ↦ h)

/-- Countable (`ℕ`-indexed) union closure of `PaperLib.Order.IsSigmaScatteredSet`. -/
theorem IsSigmaScatteredSet.iUnion_nat {X : Type*} [LinearOrder X] {S : ℕ → Set X}
    (hS : ∀ n, IsSigmaScatteredSet (S n)) : IsSigmaScatteredSet (⋃ n, S n) := by
  classical
  choose A hAsub hAsc using fun n ↦ isSigmaScatteredSet_iff_exists_subset.mp (hS n)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  refine isSigmaScatteredSet_iff_exists_subset.mpr
    ⟨fun n ↦ A (e n).1 (e n).2, ?_, fun n ↦ hAsc (e n).1 (e n).2⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hAsub i hi)
  obtain ⟨n, hn⟩ := he (i, j)
  exact Set.mem_iUnion.mpr ⟨n, hn ▸ hj⟩

/-- Binary union closure of `PaperLib.Order.IsSigmaScatteredSet`. -/
theorem IsSigmaScatteredSet.union {X : Type*} [LinearOrder X] {S T : Set X}
    (hS : IsSigmaScatteredSet S) (hT : IsSigmaScatteredSet T) :
    IsSigmaScatteredSet (S ∪ T) := by
  let F : ℕ → Set X := fun n ↦ if n = 0 then S else T
  have hF : ∀ n : ℕ, IsSigmaScatteredSet (F n) := fun n ↦ by
    rcases n with _ | _
    · exact hS
    · exact hT
  have hsub : S ∪ T ⊆ ⋃ n : ℕ, F n := by
    rintro x (hx | hx)
    · exact Set.mem_iUnion.mpr ⟨0, hx⟩
    · exact Set.mem_iUnion.mpr ⟨1, hx⟩
  exact (IsSigmaScatteredSet.iUnion_nat hF).mono hsub

/-- Every scattered linear order is $\sigma$-scattered. -/
theorem IsSigmaScattered.of_isScattered (X : Type*) [LinearOrder X]
    [IsScattered X] : IsSigmaScattered X :=
  ⟨fun _ ↦ Set.univ, Set.iUnion_const _, fun _ ↦ inferInstance⟩

/-- Every $\sigma$-well-ordered linear order is $\sigma$-scattered. -/
theorem IsSigmaScattered.of_isSigmaWellOrdered {X : Type*} [LinearOrder X]
    (h : IsSigmaWellOrdered X) : IsSigmaScattered X :=
  let ⟨A, hcov, hwf⟩ := h
  ⟨A, hcov, fun n ↦ @instIsScatteredOfWellFoundedLT ↥(A n) _ (hwf n)⟩

private lemma isSigmaScattered_orderDual_of {Y : Type*} [LinearOrder Y]
    (h : IsSigmaScattered Y) : IsSigmaScattered Yᵒᵈ := by
  obtain ⟨S, hcov, hsc⟩ := h
  refine ⟨fun n ↦ OrderDual.ofDual ⁻¹' S n, ?_, fun n ↦ ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (OrderDual.ofDual x))
  · have hsc_n := hsc n
    let e : ↥(OrderDual.ofDual ⁻¹' S n) ≃o (↥(S n))ᵒᵈ :=
      { toFun := fun x ↦ OrderDual.toDual ⟨OrderDual.ofDual x.val, x.property⟩
        invFun := fun x ↦ ⟨OrderDual.toDual (OrderDual.ofDual x).val, (OrderDual.ofDual x).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (OrderIso.isScattered_iff e.symm).mp inferInstance

/-- Order reversal preserves $\sigma$-scatteredness. -/
theorem isSigmaScattered_orderDual_iff (X : Type*) [LinearOrder X] :
    IsSigmaScattered Xᵒᵈ ↔ IsSigmaScattered X :=
  ⟨fun h ↦ (OrderIso.isSigmaScattered_iff (_root_.OrderIso.dualDual X)).mp
      (isSigmaScattered_orderDual_of h),
    isSigmaScattered_orderDual_of⟩

end ClosureAPI

/-! ### Todorčević's 1985 Characterization Theorem -/

section TodorcevicTheorem

/-- Forward direction of Todorčević's theorem: every $\sigma$-well-ordered linear order is
$\sigma$-scattered. -/
theorem IsSigmaWellOrdered.isSigmaScattered {X : Type*} [LinearOrder X]
    (h : IsSigmaWellOrdered X) : IsSigmaScattered X :=
  IsSigmaScattered.of_isSigmaWellOrdered h

/-- Forward direction of Todorčević's theorem: every $\sigma$-well-ordered linear order is
$\omega_1^{\mathrm{op}}$-free. -/
theorem IsSigmaWellOrdered.isOrderTypeFree_omega1Dual {X : Type*} [LinearOrder X]
    (h : IsSigmaWellOrdered X) :
    IsOrderTypeFree ((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ X := by
  obtain ⟨A, hcov, hwf⟩ := h
  refine Ordinal.isEmpty_omega1_dual_embedding_iff.{v}.mp ⟨fun f ↦ ?_⟩
  have hunc : Uncountable ((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_congr OrderDual.ofDual, Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_lt_aleph_one
  have hex : ∃ n : ℕ, ¬ (f ⁻¹' A n).Countable := by
    by_contra! hcnt
    have huniv : (Set.univ : Set ((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ).Countable := by
      have heq : (Set.univ : Set ((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ) = ⋃ n, f ⁻¹' A n := by
        ext x
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, true_iff]
        exact Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (f x))
      rw [heq]
      exact Set.countable_iUnion hcnt
    exact (not_countable_iff.mpr hunc) (Set.countable_univ_iff.mp huniv)
  obtain ⟨n, hn⟩ := hex
  let S : Set (Cardinal.aleph.{0} 1).ord.ToType := OrderDual.ofDual ⁻¹' (f ⁻¹' A n)
  have hSinf_set : S.Infinite := fun hfin ↦ by
    have himg : OrderDual.toDual '' S = f ⁻¹' A n :=
      Set.image_preimage_eq (f ⁻¹' A n) OrderDual.toDual.surjective
    exact hn (himg ▸ hfin.countable.image OrderDual.toDual)
  have : Infinite ↥S := hSinf_set.to_subtype
  obtain ⟨g, hg⟩ := exists_strictMono_of_wellFoundedLT_infinite (W := ↥S)
  have hwf_n := hwf n
  refine not_wellFoundedLT_of_strictAnti (W := ↥(A n))
    (f := fun k ↦ ⟨f (OrderDual.toDual (g k).val), (g k).property⟩) (fun k ↦ ?_) hwf_n
  change f (OrderDual.toDual (g (k + 1)).val) < f (OrderDual.toDual (g k).val)
  exact f.strictMono
    (OrderDual.toDual_lt_toDual.mpr (Subtype.coe_lt_coe.mpr (hg (Nat.lt_succ_self k))))

private lemma isSigmaWellOrderedSet_upper_class_ray {Y : Type u} [LinearOrder Y]
    (x : Y) (C : Set Y) (hC : C = {y : Y | IsSigmaWellOrderedSet (Set.uIcc x y)}) :
    IsSigmaWellOrderedSet {y ∈ C | x ≤ y} := by
  classical
  let U : Set Y := {y ∈ C | x ≤ y}
  obtain ⟨f, hf⟩ := PaperLib.Order.exists_strictMono_isCofinal_range ↥U
  let I : (_root_.Order.cof ↥U).ord.ToType → Set Y := fun α ↦
    {y : Y | y ∈ U ∧ y ≤ (f α).val ∧ ∀ β < α, (f β).val < y}
  have hI_swo : ∀ α, IsSigmaWellOrderedSet (I α) := fun α ↦ by
    have hsub : I α ⊆ Set.uIcc x (f α).val := fun y hy ↦
      Set.Icc_subset_uIcc ⟨hy.1.2, hy.2.1⟩
    have hfC : (f α).val ∈ C := (f α).property.1
    rw [hC] at hfC
    exact hfC.mono hsub
  choose A hAcov hAwf using fun α ↦ isSigmaWellOrderedSet_iff_exists_subset.mp (hI_swo α)
  let A' : (_root_.Order.cof ↥U).ord.ToType → ℕ → Set Y := fun α n ↦ I α ∩ A α n
  have hA'_sub : ∀ α, I α ⊆ ⋃ n, A' α n := fun α y hy ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hAcov α hy)
    exact Set.mem_iUnion.mpr ⟨n, hy, hn⟩
  have hA'_wf : ∀ α n, WellFoundedLT ↥(A' α n) := fun α n ↦ by
    have hwf_n := hAwf α n
    exact wellFoundedLT_of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun z : ↥(A' α n) ↦ (⟨z.val, z.property.2⟩ : ↥(A α n)))
        fun _ _ hlt ↦ hlt)
  have hsep : ∀ {α β n} {u v : Y}, α < β → u ∈ A' α n → v ∈ A' β n → u < v :=
    fun {α β n u v} hab hu hv ↦ hu.1.2.1.trans_lt (hv.1.2.2 α hab)
  refine isSigmaWellOrderedSet_iff_exists_subset.mpr ⟨fun n ↦ ⋃ α, A' α n, ?_, fun n ↦ ?_⟩
  · intro y hy
    have hne : {α : (_root_.Order.cof ↥U).ord.ToType | y ≤ (f α).val}.Nonempty := by
      obtain ⟨⟨z, hz⟩, ⟨α, hα⟩, hyz⟩ := hf ⟨y, hy⟩
      exact ⟨α, by simpa [hα] using hyz⟩
    let α₀ := WellFounded.min wellFounded_lt
      {α : (_root_.Order.cof ↥U).ord.ToType | y ≤ (f α).val} hne
    have hα₀ : y ≤ (f α₀).val := WellFounded.min_mem wellFounded_lt _ hne
    have hmin : ∀ β < α₀, (f β).val < y := fun β hβα ↦ lt_of_not_ge fun hyβ ↦
      WellFounded.not_lt_min wellFounded_lt
        {α : (_root_.Order.cof ↥U).ord.ToType | y ≤ (f α).val} hyβ hβα
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hA'_sub α₀ ⟨hy, hα₀, hmin⟩)
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨α₀, hm⟩⟩
  · by_contra hnot
    obtain ⟨s, hs⟩ := exists_strictAnti_of_not_wellFoundedLT hnot
    choose α hα using fun k : ℕ ↦ Set.mem_iUnion.mp (s k).property
    have hanti : ∀ k : ℕ, α (k + 1) ≤ α k := fun k ↦ by
      by_contra! hlt
      have huv : (s k).val < (s (k + 1)).val := hsep hlt (hα k) (hα (k + 1))
      exact huv.not_gt (hs k)
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ :=
      wellFounded_lt.has_min (Set.range α) ⟨α 0, 0, rfl⟩
    have hstab : ∀ m : ℕ, α (k₀ + m) = α k₀ := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hle : α (k₀ + (m + 1)) ≤ α k₀ := ih ▸ hanti (k₀ + m)
        exact le_antisymm hle (le_of_not_gt fun hlt ↦ hk₀ (α (k₀ + (m + 1))) ⟨_, rfl⟩ hlt)
    refine not_wellFoundedLT_of_strictAnti (W := ↥(A' (α k₀) n))
      (f := fun m ↦ ⟨(s (k₀ + m)).val, hstab m ▸ hα (k₀ + m)⟩) (fun m ↦ ?_) (hA'_wf (α k₀) n)
    change (s (k₀ + (m + 1))).val < (s (k₀ + m)).val
    exact hs (k₀ + m)

private lemma isSigmaWellOrderedSet_lower_class_ray {Y : Type u} [LinearOrder Y]
    (hfree : IsOrderTypeFree ((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ Y)
    (x : Y) (C : Set Y) (hC : C = {y : Y | IsSigmaWellOrderedSet (Set.uIcc x y)}) :
    IsSigmaWellOrderedSet {y ∈ C | y ≤ x} := by
  let L : Set Y := {y ∈ C | y ≤ x}
  obtain ⟨g, hg⟩ := PaperLib.Order.exists_strictAnti_isCoinitial_range ↥L
  have hcof_lt : _root_.Order.cof (↥L)ᵒᵈ < Cardinal.aleph.{u} 1 := by
    by_contra! hge
    have hord : (Cardinal.aleph.{u} 1).ord ≤ (_root_.Order.cof (↥L)ᵒᵈ).ord :=
      Cardinal.ord_le_ord.mpr hge
    let emb : ((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o Y :=
      (toTypeOrderEmbeddingOfLe hord).dual.trans (g.trans (OrderEmbedding.subtype (· ∈ L)))
    exact hfree.false emb
  have hcnt : Countable ((_root_.Order.cof (↥L)ᵒᵈ).ord.ToType)ᵒᵈ := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_congr OrderDual.ofDual, Cardinal.mk_ord_toType]
    exact _root_.Order.le_of_lt_succ (Cardinal.succ_aleph0.{u}.symm ▸ hcof_lt)
  have hsub : L ⊆ ⋃ α : ((_root_.Order.cof (↥L)ᵒᵈ).ord.ToType)ᵒᵈ, Set.uIcc (g α).val x :=
    fun y hy ↦ by
      obtain ⟨⟨z, hz⟩, ⟨α, hα⟩, hzy⟩ := hg ⟨y, hy⟩
      have hle : (g α).val ≤ y := by simpa [hα] using hzy
      exact Set.mem_iUnion.mpr ⟨α, Set.Icc_subset_uIcc ⟨hle, hy.2⟩⟩
  refine (isSigmaWellOrderedSet_iUnion_countable fun α ↦ ?_).mono hsub
  have hgC : (g α).val ∈ C := (g α).property.1
  rw [hC] at hgC
  simpa [Set.uIcc_comm] using hgC

/-- Backward direction of Todorčević's theorem: every scattered, $\omega_1^{\mathrm{op}}$-free
linear order is $\sigma$-well-ordered. -/
theorem isSigmaWellOrdered_of_isScattered_of_omega1DualFree {Y : Type u} [LinearOrder Y]
    (hscat : IsScattered Y)
    (hfree : IsOrderTypeFree ((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ Y) :
    IsSigmaWellOrdered Y := by
  have hrefl : ∀ x : Y, IsSigmaWellOrderedSet (Set.uIcc x x) := fun x ↦ by
    rw [Set.uIcc_self]
    exact IsSigmaWellOrderedSet.of_countable (Set.countable_singleton x)
  have hsymm : ∀ {x y : Y}, IsSigmaWellOrderedSet (Set.uIcc x y) →
      IsSigmaWellOrderedSet (Set.uIcc y x) := fun {x y} h ↦ by
    rwa [Set.uIcc_comm]
  have htrans : ∀ {x y z : Y}, IsSigmaWellOrderedSet (Set.uIcc x y) →
      IsSigmaWellOrderedSet (Set.uIcc y z) → IsSigmaWellOrderedSet (Set.uIcc x z) :=
    fun hxy hyz ↦ (hxy.union hyz).mono Set.uIcc_subset_uIcc_union_uIcc
  let c : PaperLib.Order.Condensation Y :=
    { r := fun x y ↦ IsSigmaWellOrderedSet (Set.uIcc x y)
      iseqv := ⟨hrefl, hsymm, htrans⟩
      ordConnected_class' := fun x ↦ ⟨fun a ha b hb z hz ↦ by
        have hab := htrans (hsymm ha) hb
        have haz := hab.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hz))
        exact htrans ha haz⟩ }
  have hclass_ray_ge : ∀ x : Y, IsSigmaWellOrderedSet {y ∈ c.classOf x | x ≤ y} := fun x ↦
    isSigmaWellOrderedSet_upper_class_ray x (c.classOf x) (c.classOf_def x)
  have hclass_ray_le : ∀ x : Y, IsSigmaWellOrderedSet {y ∈ c.classOf x | y ≤ x} := fun x ↦
    isSigmaWellOrderedSet_lower_class_ray hfree x (c.classOf x) (c.classOf_def x)
  have hclass_swo : ∀ x : Y, IsSigmaWellOrderedSet (c.classOf x) := fun x ↦ by
    have heq : c.classOf x = {y ∈ c.classOf x | y ≤ x} ∪ {y ∈ c.classOf x | x ≤ y} := by
      ext y
      simp only [Set.mem_union, Set.mem_sep_iff]
      exact ⟨fun hy ↦ (le_total y x).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    rw [heq]
    exact (hclass_ray_le x).union (hclass_ray_ge x)
  have hdqs : DenselyOrdered c.Quotient := ⟨fun q₁ q₂ ↦ c.ind₂ (fun x y hlt ↦ by
    obtain ⟨hxy, hn⟩ := c.mk_lt_mk_iff.mp hlt
    by_contra! hno
    have hsub : Set.uIcc x y ⊆ {w ∈ c.classOf x | x ≤ w} ∪ {w ∈ c.classOf y | w ≤ y} :=
      fun w hw ↦ by
        rw [Set.uIcc_of_le hxy.le] at hw
        have hle1 : c.mk x ≤ c.mk w := c.quotientOrderHom.monotone hw.1
        have hle2 : c.mk w ≤ c.mk y := c.quotientOrderHom.monotone hw.2
        rcases eq_or_lt_of_le hle1 with hxw | hxw
        · exact Or.inl ⟨c.mem_classOf_iff.mpr (c.mk_eq_mk_iff.mp hxw), hw.1⟩
        · have hwy : c.mk w = c.mk y := le_antisymm hle2 (hno (c.mk w) hxw)
          exact Or.inr ⟨c.mem_classOf_iff.mpr (c.mk_eq_mk_iff.mp hwy.symm), hw.2⟩
    exact hn ((hclass_ray_ge x).union (hclass_ray_le y) |>.mono hsub)) q₁ q₂⟩
  have hsub_q : Subsingleton c.Quotient := by
    by_contra hnot
    rw [not_subsingleton_iff_nontrivial] at hnot
    have hscat_q : IsScattered c.Quotient := IsScattered.of_orderEmbedding c.outEmbedding
    have hnot_dense := isScattered_iff_forall_nontrivial_not_denselyOrdered.mp
      hscat_q Set.univ Set.nontrivial_univ
    refine hnot_dense ⟨fun a b hab ↦ ?_⟩
    obtain ⟨z, haz, hzb⟩ := exists_between (Subtype.coe_lt_coe.mpr hab)
    exact ⟨⟨z, trivial⟩, haz, hzb⟩
  rcases isEmpty_or_nonempty Y with hne | hne
  · exact IsSigmaWellOrdered.of_countable Y
  · obtain ⟨x₀⟩ := hne
    have huniv : (Set.univ : Set Y) ⊆ c.classOf x₀ := fun y _ ↦
      c.mem_classOf_iff.mpr (c.mk_eq_mk_iff.mp (Subsingleton.elim (c.mk x₀) (c.mk y)))
    exact (OrderIso.isSigmaWellOrdered_iff (univOrderIso Y)).mpr
      ((hclass_swo x₀).mono huniv)

/-- **Todorčević's 1985 Characterization Theorem**: a linear order `X` is $\sigma$-well-ordered if
and only if `X` is $\sigma$-scattered and $\omega_1^{\mathrm{op}}$-free. -/
theorem isSigmaWellOrdered_iff_isSigmaScattered_and_omega1DualFree {X : Type u} [LinearOrder X] :
    IsSigmaWellOrdered X ↔
      IsSigmaScattered X ∧ IsOrderTypeFree ((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ X := by
  refine ⟨fun h ↦ ⟨h.isSigmaScattered, h.isOrderTypeFree_omega1Dual⟩,
    fun ⟨⟨S, hcov, hsc⟩, hfree⟩ ↦ ?_⟩
  have hfree_u : IsOrderTypeFree ((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ X :=
    Ordinal.isEmpty_omega1_dual_embedding_iff.{u}.mp
      (Ordinal.isEmpty_omega1_dual_embedding_iff.{v}.mpr hfree)
  have hS_swo : ∀ n : ℕ, IsSigmaWellOrderedSet (S n) := fun n ↦
    isSigmaWellOrdered_of_isScattered_of_omega1DualFree (hsc n)
      (hfree_u.of_orderEmbedding (OrderEmbedding.subtype (· ∈ S n)))
  have huniv : IsSigmaWellOrderedSet (Set.univ : Set X) :=
    hcov ▸ IsSigmaWellOrderedSet.iUnion_nat hS_swo
  exact (OrderIso.isSigmaWellOrdered_iff (univOrderIso X)).mpr huniv

/-- Universe-polymorphic form of Todorčević's characterization theorem: the
$\omega_1^{\mathrm{op}}$-freeness clause may be stated in any universe `v`. -/
theorem isSigmaWellOrdered_iff_isSigmaScattered_and_omega1DualFree_univ {X : Type u}
    [LinearOrder X] :
    IsSigmaWellOrdered X ↔
      IsSigmaScattered X ∧ IsOrderTypeFree ((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ X :=
  isSigmaWellOrdered_iff_isSigmaScattered_and_omega1DualFree

/-- In any linear order `X` that is both $\omega_1$-free and $\omega_1^{\mathrm{op}}$-free,
countability, $\sigma$-well-orderedness, and $\sigma$-scatteredness are equivalent for every
subset `S : Set X`. -/
theorem countable_tfae_of_omega1Free_omega1DualFree {X : Type u} [LinearOrder X]
    (h1 : IsOrderTypeFree (Cardinal.aleph.{v} 1).ord.ToType X)
    (h2 : IsOrderTypeFree ((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ X)
    (S : Set X) :
    List.TFAE [S.Countable, IsSigmaWellOrderedSet S, IsSigmaScatteredSet S] := by
  have h1₀ : IsOrderTypeFree (Cardinal.aleph.{0} 1).ord.ToType X :=
    Ordinal.isEmpty_omega1_embedding_iff.{v}.mpr h1
  have h2₀ : IsOrderTypeFree ((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ X :=
    Ordinal.isEmpty_omega1_dual_embedding_iff.{v}.mpr h2
  tfae_have 1 → 2 := IsSigmaWellOrderedSet.of_countable
  tfae_have 2 → 3 := fun h ↦ h.isSigmaScattered
  tfae_have 3 → 1 := fun hscat ↦ by
    have h2S : IsOrderTypeFree ((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↥S :=
      h2₀.of_orderEmbedding (OrderEmbedding.subtype (· ∈ S))
    obtain ⟨A, hcov, hwf⟩ := isSigmaWellOrdered_iff_isSigmaScattered_and_omega1DualFree.mpr
      ⟨hscat, h2S⟩
    have hAcnt : ∀ n : ℕ, (A n).Countable := fun n ↦ by
      by_contra hunc
      have hunc' : Uncountable ↥(A n) := not_countable_iff.mp hunc
      have hwf_n := hwf n
      have hle : (Cardinal.aleph.{u} 1).ord ≤ typeLT ↥(A n) := by
        rw [Cardinal.ord_le, Ordinal.card_type, Cardinal.aleph_one_le_iff]
        exact Cardinal.aleph0_lt_mk_iff.mpr hunc'
      obtain ⟨iso⟩ := Ordinal.type_eq.mp (Ordinal.type_toType (typeLT ↥(A n)))
      let emb : (Cardinal.aleph.{0} 1).ord.ToType ↪o X :=
        Ordinal.omega1ToTypeIso.{u}.toOrderEmbedding.trans
          ((toTypeOrderEmbeddingOfLe hle).trans
            ((_root_.OrderIso.ofRelIsoLT iso).toOrderEmbedding.trans
              ((OrderEmbedding.subtype (· ∈ A n)).trans (OrderEmbedding.subtype (· ∈ S)))))
      exact h1₀.false emb
    have huniv : (Set.univ : Set ↥S).Countable := hcov ▸ Set.countable_iUnion hAcnt
    exact Set.countable_univ_iff.mp huniv
  tfae_finish

end TodorcevicTheorem

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: `ℕ` is well-ordered and hence $\sigma$-well-ordered. -/
theorem isSigmaWellOrdered_nat : IsSigmaWellOrdered ℕ :=
  IsSigmaWellOrdered.of_wellFoundedLT ℕ

/-- Positive witness: `ℕᵒᵈ` is countable and hence $\sigma$-well-ordered (though not
well-ordered). -/
theorem isSigmaWellOrdered_natDual : IsSigmaWellOrdered ℕᵒᵈ :=
  IsSigmaWellOrdered.of_countable ℕᵒᵈ

/-- Positive witness: `ℚ` is countable and hence $\sigma$-well-ordered (though neither well-ordered
nor scattered). -/
theorem isSigmaWellOrdered_rat : IsSigmaWellOrdered ℚ :=
  IsSigmaWellOrdered.of_countable ℚ

/-- Negative witness: `ℝ` is uncountable while $\omega_1$-free and $\omega_1^{\mathrm{op}}$-free,
hence not $\sigma$-well-ordered. -/
theorem not_isSigmaWellOrdered_real : ¬ IsSigmaWellOrdered ℝ := by
  intro hswo
  have htfae := countable_tfae_of_omega1Free_omega1DualFree
    OrderTopology.isEmpty_omega1_embedding_real
    OrderTopology.isEmpty_omega1_dual_embedding_real Set.univ
  have hcnt : (Set.univ : Set ℝ).Countable :=
    (htfae.out 2 1).mp ((OrderIso.isSigmaWellOrdered_iff (univOrderIso ℝ)).mp hswo)
  have hIcc : (Set.Icc (0 : ℝ) 1).Countable := hcnt.mono (Set.subset_univ _)
  rw [Cardinal.Real.Icc_countable_iff] at hIcc
  exact not_le_of_gt zero_lt_one hIcc

/-- Positive witness: $\omega_1$ is well-ordered and hence $\sigma$-well-ordered (though
uncountable). -/
theorem isSigmaWellOrdered_omega1 : IsSigmaWellOrdered (Cardinal.aleph.{u} 1).ord.ToType :=
  IsSigmaWellOrdered.of_wellFoundedLT _

/-- Negative witness: $\omega_1^{\mathrm{op}}$ embeds itself and hence is not
$\sigma$-well-ordered. -/
theorem not_isSigmaWellOrdered_omega1Dual :
    ¬ IsSigmaWellOrdered ((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ := fun h ↦
  (Ordinal.isEmpty_omega1_dual_embedding_iff.{u}.mp h.isOrderTypeFree_omega1Dual).false
    (_root_.OrderIso.refl _).toOrderEmbedding

end Witnesses

end PaperLib.Order
