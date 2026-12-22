module

public import PaperLib.GroupTheory.VerbalConciseness.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Normal Subsets, Bounded-Length Product Powers, and Commutator Linearity

This module develops conjugation-invariant subsets of a group (`Group.IsNormalSubset`), symmetric
bounded-length product powers (`Group.subsetPow`), the normal-subset commutator calculus
(`Group.commutatorSubset` and `Subgroup.commutator_closure_eq_closure_commutatorSubset`), Schur-type
finiteness and cardinality bounds for the derived subgroup of the closure of a finite normal subset,
linearity of commutators modulo a normal subgroup under homomorphisms modulo a lower normal
subgroup (`Subgroup.commutatorLeftModHom`, `Subgroup.commutatorRightModHom`), and concrete
`[Nontrivial]` witnesses on `Equiv.Perm (Fin 3)` and `DihedralGroup 8`.

## Main declarations

* **Normal subsets**:
  `Group.IsNormalSubset`, `Group.isNormalSubset_def`, `Group.isNormalSubset_iff`,
  `Group.isNormalSubset_empty`, `Group.isNormalSubset_singleton_one`, `Group.isNormalSubset_univ`,
  `Group.IsNormalSubset.inv`, `Group.IsNormalSubset.mul`, `Group.IsNormalSubset.union`,
  `Group.IsNormalSubset.insert_one`, `Group.IsNormalSubset.sInter`, `Group.IsNormalSubset.iInter`,
  `Group.IsNormalSubset.conjugatesOf_subset`, `Group.IsNormalSubset.conjugatesOfSet_eq`,
  `Group.isNormalSubset_conjugatesOf`, `Group.isNormalSubset_conjugatesOfSet`,
  `Group.IsNormalSubset.normalClosure_eq_closure`, `Group.IsNormalSubset.normal_closure`,
  `Group.isNormalSubset_of_normal`, `Group.isNormalSubset_wordValues`.
* **Symmetric bounded-length product powers**:
  `Group.subsetPow`, `Group.subsetPow_zero`, `Group.subsetPow_succ`, `Group.subsetPow_eq_pow`,
  `Group.subsetPow_one`, `Group.one_mem_subsetPow`, `Group.subset_subsetPow_one`,
  `Group.inv_subset_subsetPow_one`, `Group.subsetPow_mono`, `Group.subset_subsetPow`,
  `Group.mul_subsetPow`, `Group.mul_mem_subsetPow`, `Group.inv_mem_subsetPow`,
  `Group.inv_subsetPow`, `Group.subsetPow_subsetPow`, `Group.IsNormalSubset.subsetPow`,
  `Group.subsetPow_subset_closure`, `Group.finite_subsetPow`, `Group.ncard_subsetPow_le`,
  `Group.card_subsetPow_le`.
* **Normal-subset commutator calculus and derived-subgroup bounds**:
  `Group.commutatorSubset`, `Group.commutatorSubset_def`, `Group.mem_commutatorSubset_iff`,
  `Group.IsNormalSubset.commutatorSubset`,
  `Subgroup.commutator_closure_eq_closure_commutatorSubset`,
  `Group.IsNormalSubset.commutatorElement_mem_subsetPow_two_left`,
  `Group.IsNormalSubset.commutatorElement_mem_subsetPow_two_right`,
  `Group.IsNormalSubset.commutatorElement_mem_subsetPow_two_mul_left`,
  `Group.IsNormalSubset.commutatorElement_mem_subsetPow_two_mul_right`,
  `Group.IsNormalSubset.commutatorElement_mem_commutatorSubset_subsetPow`,
  `Subgroup.finite_commutator_closure_of_isNormalSubset`,
  `Subgroup.card_commutator_closure_le_of_isNormalSubset`.
* **Commutator linearity modulo a normal subgroup**:
  `Subgroup.commutator_left_isMultiplicative_mod`, `Subgroup.commutator_left_one_mod`,
  `Subgroup.commutatorLeftModHom`, `Subgroup.commutatorLeftModHom_def`,
  `Subgroup.commutatorLeftModHom_apply`, `Subgroup.commutatorLeftModHom_zpow`,
  `Subgroup.commutator_right_isMultiplicative_mod`, `Subgroup.commutator_right_one_mod`,
  `Subgroup.commutatorRightModHom`, `Subgroup.commutatorRightModHom_def`,
  `Subgroup.commutatorRightModHom_apply`, `Subgroup.commutatorRightModHom_zpow`.
* **Concrete `[Nontrivial]` witnesses**:
  `Group.perm_fin_three_normalSubset_subsetPow_witness`,
  `Group.dihedral_eight_commutatorLeftModHom_witness`.

## References

* Gustavo A. Fernández-Alcober, Matteo Pintonello, *Conciseness on normal subgroups and new
  concise words from outer commutator words*, arXiv:2404.00023 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open scoped commutatorElement Pointwise

namespace Group

/-! ### 1. Normal Subsets -/

section NormalSubsets

variable {G : Type*} [Group G]

/-- A subset `S : Set G` of a group `G` is a *normal subset* if it is invariant under conjugation
by every element `g : G`. -/
@[expose] def IsNormalSubset (S : Set G) : Prop :=
  ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S

/-- Definitional unfolding of `Group.IsNormalSubset`. -/
theorem isNormalSubset_def (S : Set G) :
    IsNormalSubset S = (∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) :=
  rfl

/-- Characterization of `Group.IsNormalSubset`. -/
@[simp, grind =]
theorem isNormalSubset_iff {S : Set G} :
    IsNormalSubset S ↔ ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S :=
  Iff.rfl

/-- The empty subset of `G` is a normal subset. -/
theorem isNormalSubset_empty : IsNormalSubset (∅ : Set G) := by
  intro g s hs
  exact hs.elim

/-- The singleton `{1}` is a normal subset of `G`. -/
theorem isNormalSubset_singleton_one : IsNormalSubset ({(1 : G)} : Set G) := by
  rintro g s rfl
  simp

/-- The whole group `Set.univ` is a normal subset of `G`. -/
theorem isNormalSubset_univ : IsNormalSubset (Set.univ : Set G) := by
  intro _ _ _
  exact Set.mem_univ _

/-- Pointwise inversion preserves `Group.IsNormalSubset`. -/
theorem IsNormalSubset.inv {S : Set G} (hS : IsNormalSubset S) : IsNormalSubset S⁻¹ := by
  intro g s hs
  change (g * s * g⁻¹)⁻¹ ∈ S
  have hinv : (g * s * g⁻¹)⁻¹ = g * s⁻¹ * g⁻¹ := by group
  rw [hinv]
  exact hS g s⁻¹ hs

/-- Pointwise multiplication preserves `Group.IsNormalSubset`. -/
theorem IsNormalSubset.mul {S T : Set G} (hS : IsNormalSubset S) (hT : IsNormalSubset T) :
    IsNormalSubset (S * T) := by
  rintro g _ ⟨a, ha, b, hb, rfl⟩
  have hconj : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
  rw [hconj]
  exact Set.mul_mem_mul (hS g a ha) (hT g b hb)

/-- Binary union preserves `Group.IsNormalSubset`. -/
theorem IsNormalSubset.union {S T : Set G} (hS : IsNormalSubset S) (hT : IsNormalSubset T) :
    IsNormalSubset (S ∪ T) := by
  rintro g s (hs | hs)
  · exact Or.inl (hS g s hs)
  · exact Or.inr (hT g s hs)

/-- Inserting `1` preserves `Group.IsNormalSubset`. -/
theorem IsNormalSubset.insert_one {S : Set G} (hS : IsNormalSubset S) :
    IsNormalSubset (insert (1 : G) S) := by
  rintro g s (rfl | hs)
  · left; group
  · exact Or.inr (hS g s hs)

/-- Arbitrary set intersections preserve `Group.IsNormalSubset`. -/
theorem IsNormalSubset.sInter {ℱ : Set (Set G)} (hℱ : ∀ S ∈ ℱ, IsNormalSubset S) :
    IsNormalSubset (⋂₀ ℱ) :=
  fun g s hs S hS ↦ hℱ S hS g s (hs S hS)

/-- Arbitrary indexed intersections preserve `Group.IsNormalSubset`. -/
theorem IsNormalSubset.iInter {ι : Sort*} {S : ι → Set G} (hS : ∀ i, IsNormalSubset (S i)) :
    IsNormalSubset (⋂ i, S i) := by
  intro g s hs
  rw [Set.mem_iInter] at hs ⊢
  exact fun i ↦ hS i g s (hs i)

/-- Every conjugacy class of an element `s ∈ S` of a normal subset `S` is contained in `S`. -/
theorem IsNormalSubset.conjugatesOf_subset {S : Set G} (hS : IsNormalSubset S) {s : G}
    (hs : s ∈ S) : conjugatesOf s ⊆ S := by
  intro y hy
  obtain ⟨c, rfl⟩ := isConj_iff.mp hy
  exact hS c s hs

/-- For any normal subset `S`, `conjugatesOfSet S = S`. -/
theorem IsNormalSubset.conjugatesOfSet_eq {S : Set G} (hS : IsNormalSubset S) :
    conjugatesOfSet S = S :=
  Set.Subset.antisymm (Set.iUnion₂_subset fun _ hs ↦ hS.conjugatesOf_subset hs)
    subset_conjugatesOfSet

/-- Every conjugacy class `conjugatesOf s` is a normal subset of `G`. -/
theorem isNormalSubset_conjugatesOf (s : G) : IsNormalSubset (conjugatesOf s) := by
  intro g y hy
  obtain ⟨c, rfl⟩ := isConj_iff.mp hy
  exact isConj_iff.mpr ⟨g * c, by group⟩

/-- For any `S : Set G`, `conjugatesOfSet S` is a normal subset of `G`. -/
theorem isNormalSubset_conjugatesOfSet (S : Set G) : IsNormalSubset (conjugatesOfSet S) :=
  fun _ _ hx ↦ conj_mem_conjugatesOfSet hx

/-- For any normal subset `S`, `Subgroup.normalClosure S = Subgroup.closure S`. -/
theorem IsNormalSubset.normalClosure_eq_closure {S : Set G} (hS : IsNormalSubset S) :
    Subgroup.normalClosure S = Subgroup.closure S := by
  rw [Subgroup.normalClosure, hS.conjugatesOfSet_eq]

/-- The subgroup generated by a normal subset is normal in `G`. -/
theorem IsNormalSubset.normal_closure {S : Set G} (hS : IsNormalSubset S) :
    (Subgroup.closure S).Normal := by
  rw [← hS.normalClosure_eq_closure]
  infer_instance

/-- The carrier of any normal subgroup is a normal subset. -/
theorem isNormalSubset_of_normal (N : Subgroup G) [N.Normal] : IsNormalSubset (N : Set G) :=
  fun g s hs ↦ ‹N.Normal›.conj_mem s hs g

/-- For every word `w : FreeGroup α`, the value set `Group.wordValues G w` is a normal subset of
`G`. -/
theorem isNormalSubset_wordValues {α : Type*} (w : FreeGroup α) :
    IsNormalSubset (wordValues G w) :=
  fun g _ hx ↦ conj_mem_wordValues hx g

end NormalSubsets

/-! ### 2. Symmetric Bounded-Length Product Powers -/

section SubsetPow

variable {G : Type*} [Group G]

/-- Symmetric bounded-length product power `subsetPow S n` consisting of all products of length at
most `n` of elements of `S ∪ S⁻¹`. -/
@[expose] def subsetPow (S : Set G) : ℕ → Set G
  | 0 => {(1 : G)}
  | n + 1 => insert (1 : G) (S ∪ S⁻¹) * subsetPow S n

/-- Base case of `Group.subsetPow` at `0`. -/
@[simp, grind =]
theorem subsetPow_zero (S : Set G) : subsetPow S 0 = {(1 : G)} :=
  rfl

/-- Recursive unfolding of `Group.subsetPow` at `n + 1`. -/
theorem subsetPow_succ (S : Set G) (n : ℕ) :
    subsetPow S (n + 1) = insert (1 : G) (S ∪ S⁻¹) * subsetPow S n :=
  rfl

/-- `Group.subsetPow S n` coincides with the `n`-th pointwise set power of
`insert (1 : G) (S ∪ S⁻¹)`. -/
theorem subsetPow_eq_pow (S : Set G) (n : ℕ) :
    subsetPow S n = (insert (1 : G) (S ∪ S⁻¹)) ^ n := by
  induction n with
  | zero =>
    rw [subsetPow_zero, pow_zero, Set.singleton_one]
  | succ n ih =>
    rw [subsetPow_succ, ih, pow_succ']

/-- `Group.subsetPow S 1` equals `insert (1 : G) (S ∪ S⁻¹)`. -/
theorem subsetPow_one (S : Set G) : subsetPow S 1 = insert (1 : G) (S ∪ S⁻¹) := by
  rw [subsetPow_eq_pow, pow_one]

/-- The identity `1 : G` lies in `Group.subsetPow S n` for every `S : Set G` and `n : ℕ`. -/
theorem one_mem_subsetPow (S : Set G) (n : ℕ) : (1 : G) ∈ subsetPow S n := by
  rw [subsetPow_eq_pow]
  exact Set.one_mem_pow (Set.mem_insert 1 _)

/-- Every element of `S` lies in `Group.subsetPow S 1`. -/
theorem subset_subsetPow_one (S : Set G) : S ⊆ subsetPow S 1 := by
  rw [subsetPow_one]
  exact Set.subset_union_left.trans (Set.subset_insert 1 _)

/-- Every inverse of an element of `S` lies in `Group.subsetPow S 1`. -/
theorem inv_subset_subsetPow_one (S : Set G) : S⁻¹ ⊆ subsetPow S 1 := by
  rw [subsetPow_one]
  exact Set.subset_union_right.trans (Set.subset_insert 1 _)

/-- Monotonicity of `Group.subsetPow` in the length bound `n`. -/
theorem subsetPow_mono {S : Set G} {m n : ℕ} (h : m ≤ n) : subsetPow S m ⊆ subsetPow S n := by
  rw [subsetPow_eq_pow, subsetPow_eq_pow]
  exact Set.pow_subset_pow_right (Set.mem_insert 1 _) h

/-- Every element of `S` lies in `Group.subsetPow S n` whenever `1 ≤ n`. -/
theorem subset_subsetPow {S : Set G} {n : ℕ} (hn : 1 ≤ n) : S ⊆ subsetPow S n :=
  (subset_subsetPow_one S).trans (subsetPow_mono hn)

/-- Pointwise product of bounded-length powers adds lengths:
`subsetPow S m * subsetPow S n = subsetPow S (m + n)`. -/
theorem mul_subsetPow (S : Set G) (m n : ℕ) :
    subsetPow S m * subsetPow S n = subsetPow S (m + n) := by
  rw [subsetPow_eq_pow, subsetPow_eq_pow, subsetPow_eq_pow, ← pow_add]

/-- Closure of `Group.subsetPow` under multiplication with length addition. -/
theorem mul_mem_subsetPow {S : Set G} {m n : ℕ} {x y : G}
    (hx : x ∈ subsetPow S m) (hy : y ∈ subsetPow S n) : x * y ∈ subsetPow S (m + n) := by
  rw [← mul_subsetPow]
  exact Set.mul_mem_mul hx hy

/-- Inversion preserves `Group.subsetPow S n`. -/
theorem inv_mem_subsetPow {S : Set G} {n : ℕ} {x : G} (hx : x ∈ subsetPow S n) :
    x⁻¹ ∈ subsetPow S n := by
  induction n generalizing x with
  | zero =>
    rw [subsetPow_zero, Set.mem_singleton_iff] at hx
    simp [hx]
  | succ n ih =>
    rw [subsetPow_succ] at hx
    rcases hx with ⟨u, hu, y, hy, rfl⟩
    have hu_inv : u⁻¹ ∈ subsetPow S 1 := by
      rcases hu with rfl | hu | hu
      · simp [one_mem_subsetPow]
      · exact inv_subset_subsetPow_one S (Set.inv_mem_inv.mpr hu)
      · exact subset_subsetPow_one S (by simpa using hu)
    have hy_inv : y⁻¹ ∈ subsetPow S n := ih hy
    simpa [mul_inv_rev] using mul_mem_subsetPow hy_inv hu_inv

/-- Every symmetric bounded-length power equals its own pointwise inverse. -/
theorem inv_subsetPow (S : Set G) (n : ℕ) : (subsetPow S n)⁻¹ = subsetPow S n := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ inv_mem_subsetPow hx⟩
  simpa using inv_mem_subsetPow (show x⁻¹ ∈ subsetPow S n from hx)

/-- Nesting `Group.subsetPow`: `subsetPow (subsetPow S m) k = subsetPow S (k * m)`. -/
theorem subsetPow_subsetPow (S : Set G) (m k : ℕ) :
    subsetPow (subsetPow S m) k = subsetPow S (k * m) := by
  have hunit : insert (1 : G) (subsetPow S m ∪ (subsetPow S m)⁻¹) = subsetPow S m := by
    rw [inv_subsetPow, Set.union_self, Set.insert_eq_of_mem (one_mem_subsetPow S m)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [subsetPow_succ, hunit, ih, mul_subsetPow, Nat.succ_mul, add_comm m (k * m)]

/-- `Group.subsetPow S n` is a normal subset whenever `S` is a normal subset. -/
theorem IsNormalSubset.subsetPow {S : Set G} (hS : IsNormalSubset S) (n : ℕ) :
    IsNormalSubset (subsetPow S n) := by
  have hU : IsNormalSubset (insert (1 : G) (S ∪ S⁻¹)) := (hS.union hS.inv).insert_one
  induction n with
  | zero => exact isNormalSubset_singleton_one
  | succ n ih =>
    rw [subsetPow_succ]
    exact hU.mul ih

/-- Every symmetric bounded-length power `subsetPow S n` is contained in `Subgroup.closure S`. -/
theorem subsetPow_subset_closure (S : Set G) (n : ℕ) :
    subsetPow S n ⊆ (Subgroup.closure S : Set G) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [subsetPow_succ]
    refine Set.mul_subset_iff.mpr fun u hu y hy ↦ ?_
    have hu_mem : u ∈ Subgroup.closure S := by
      rcases hu with rfl | hu | hu
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure hu
      · simpa using (Subgroup.closure S).inv_mem (Subgroup.subset_closure hu)
    exact (Subgroup.closure S).mul_mem hu_mem (ih hy)

/-- If `S : Set G` is finite, then `Group.subsetPow S n` is finite for every `n : ℕ`. -/
theorem finite_subsetPow {S : Set G} (hS : S.Finite) (n : ℕ) : (subsetPow S n).Finite := by
  have hU : (insert (1 : G) (S ∪ S⁻¹)).Finite := (hS.union hS.inv).insert 1
  induction n with
  | zero => exact Set.finite_singleton 1
  | succ n ih =>
    rw [subsetPow_succ]
    exact hU.mul ih

/-- `Set.ncard` bound on `Group.subsetPow S n`: `(subsetPow S n).ncard ≤ (2 * S.ncard + 1) ^ n`. -/
theorem ncard_subsetPow_le (S : Set G) (n : ℕ) :
    (subsetPow S n).ncard ≤ (2 * S.ncard + 1) ^ n := by
  have hU_le : (insert (1 : G) (S ∪ S⁻¹)).ncard ≤ 2 * S.ncard + 1 := by
    calc
      (insert (1 : G) (S ∪ S⁻¹)).ncard ≤ (S ∪ S⁻¹).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ (S.ncard + (S⁻¹).ncard) + 1 := Nat.add_le_add_right (Set.ncard_union_le _ _) 1
      _ = 2 * S.ncard + 1 := by rw [Set.ncard_inv, two_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [subsetPow_succ, pow_succ']
    calc
      (insert (1 : G) (S ∪ S⁻¹) * subsetPow S n).ncard
          = Nat.card ↥(insert (1 : G) (S ∪ S⁻¹) * subsetPow S n) :=
        (Nat.card_coe_set_eq _).symm
      _ ≤ Nat.card ↥(insert (1 : G) (S ∪ S⁻¹)) * Nat.card ↥(subsetPow S n) :=
        Set.natCard_mul_le
      _ = (insert (1 : G) (S ∪ S⁻¹)).ncard * (subsetPow S n).ncard := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      _ ≤ (2 * S.ncard + 1) * (2 * S.ncard + 1) ^ n := Nat.mul_le_mul hU_le ih

/-- Explicit growth bound `Nat.card (subsetPow S n) ≤ (2 * Nat.card S + 1) ^ n`. -/
theorem card_subsetPow_le (S : Set G) (n : ℕ) :
    Nat.card (subsetPow S n) ≤ (2 * Nat.card S + 1) ^ n := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact ncard_subsetPow_le S n

end SubsetPow

/-! ### 3. Normal-Subset Commutator Calculus and Derived-Subgroup Bounds -/

section CommutatorSubset

variable {G : Type*} [Group G]

/-- The set of simple commutators `⁅a, b⁆` with `a ∈ A` and `b ∈ B`. -/
@[expose] def commutatorSubset (A B : Set G) : Set G :=
  { c : G | ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = c }

/-- Definitional unfolding of `Group.commutatorSubset`. -/
theorem commutatorSubset_def (A B : Set G) :
    commutatorSubset A B = { c : G | ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = c } :=
  rfl

/-- Membership characterization for `Group.commutatorSubset`. -/
@[simp, grind =]
theorem mem_commutatorSubset_iff {A B : Set G} {c : G} :
    c ∈ commutatorSubset A B ↔ ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = c :=
  Iff.rfl

/-- The commutator subset `Group.commutatorSubset A B` of two normal subsets is a normal subset. -/
theorem IsNormalSubset.commutatorSubset {A B : Set G} (hA : IsNormalSubset A)
    (hB : IsNormalSubset B) : IsNormalSubset (commutatorSubset A B) := by
  rintro g _ ⟨a, ha, b, hb, rfl⟩
  rw [conjugate_commutatorElement]
  exact ⟨g * a * g⁻¹, hA g a ha, g * b * g⁻¹, hB g b hb, rfl⟩

/-- If `A` is a normal subset and `a ∈ A`, then `⁅a, b⁆ ∈ subsetPow A 2` for every `b : G`. -/
theorem IsNormalSubset.commutatorElement_mem_subsetPow_two_left {A : Set G} (hA : IsNormalSubset A)
    {a : G} (ha : a ∈ A) (b : G) : ⁅a, b⁆ ∈ Group.subsetPow A 2 := by
  have ha1 : a ∈ Group.subsetPow A 1 := subset_subsetPow_one A ha
  have hconj : b * a⁻¹ * b⁻¹ ∈ Group.subsetPow A 1 :=
    inv_subset_subsetPow_one A (hA.inv b a⁻¹ (by simpa using ha))
  have hid : ⁅a, b⁆ = a * (b * a⁻¹ * b⁻¹) := by
    rw [commutatorElement_def]
    group
  rw [hid]
  exact mul_mem_subsetPow ha1 hconj

/-- If `B` is a normal subset and `b ∈ B`, then `⁅a, b⁆ ∈ subsetPow B 2` for every `a : G`. -/
theorem IsNormalSubset.commutatorElement_mem_subsetPow_two_right {B : Set G} (hB : IsNormalSubset B)
    {b : G} (hb : b ∈ B) (a : G) : ⁅a, b⁆ ∈ Group.subsetPow B 2 := by
  have hconj : a * b * a⁻¹ ∈ Group.subsetPow B 1 := subset_subsetPow_one B (hB a b hb)
  have hb1 : b⁻¹ ∈ Group.subsetPow B 1 := inv_subset_subsetPow_one B (by simpa using hb)
  have hid : ⁅a, b⁆ = (a * b * a⁻¹) * b⁻¹ := commutatorElement_def a b
  rw [hid]
  exact mul_mem_subsetPow hconj hb1

/-- If `A` is a normal subset and `a ∈ subsetPow A m`, then `⁅a, b⁆ ∈ subsetPow A (2 * m)` for
every `b : G`. -/
theorem IsNormalSubset.commutatorElement_mem_subsetPow_two_mul_left {A : Set G}
    (hA : IsNormalSubset A) {m : ℕ} {a : G} (ha : a ∈ Group.subsetPow A m) (b : G) :
    ⁅a, b⁆ ∈ Group.subsetPow A (2 * m) := by
  have hmem := (hA.subsetPow m).commutatorElement_mem_subsetPow_two_left ha b
  rwa [subsetPow_subsetPow] at hmem

/-- If `B` is a normal subset and `b ∈ subsetPow B n`, then `⁅a, b⁆ ∈ subsetPow B (2 * n)` for
every `a : G`. -/
theorem IsNormalSubset.commutatorElement_mem_subsetPow_two_mul_right {B : Set G}
    (hB : IsNormalSubset B) {n : ℕ} {b : G} (hb : b ∈ Group.subsetPow B n) (a : G) :
    ⁅a, b⁆ ∈ Group.subsetPow B (2 * n) := by
  have hmem := (hB.subsetPow n).commutatorElement_mem_subsetPow_two_right hb a
  rwa [subsetPow_subsetPow] at hmem

/-- Auxiliary length-`1` absorption into `subsetPow (commutatorSubset A B) 1` for generators in
`subsetPow A 1` and `B`. -/
private theorem commutatorElement_mem_commutatorSubset_subsetPow_one_left {A B : Set G}
    (hAB : IsNormalSubset (commutatorSubset A B)) {a b : G} (ha : a ∈ subsetPow A 1) (hb : b ∈ B) :
    ⁅a, b⁆ ∈ subsetPow (commutatorSubset A B) 1 := by
  rw [subsetPow_one] at ha
  rcases ha with rfl | ha | ha
  · simp [one_mem_subsetPow]
  · exact subset_subsetPow_one _ ⟨a, ha, b, hb, rfl⟩
  · have hid : ⁅a, b⁆ = a * ⁅a⁻¹, b⁆⁻¹ * a⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    have hinv : ⁅a⁻¹, b⁆⁻¹ ∈ subsetPow (commutatorSubset A B) 1 :=
      inv_subset_subsetPow_one _ (by simpa using (⟨a⁻¹, ha, b, hb, rfl⟩ : ⁅a⁻¹, b⁆ ∈
        commutatorSubset A B))
    rw [hid]
    exact (hAB.subsetPow 1) a _ hinv

/-- Auxiliary length-`(1, 1)` absorption into `subsetPow (commutatorSubset A B) 1`. -/
private theorem commutatorElement_mem_commutatorSubset_subsetPow_one_one {A B : Set G}
    (hAB : IsNormalSubset (commutatorSubset A B)) {a b : G} (ha : a ∈ subsetPow A 1)
    (hb : b ∈ subsetPow B 1) : ⁅a, b⁆ ∈ subsetPow (commutatorSubset A B) 1 := by
  rw [subsetPow_one] at hb
  rcases hb with rfl | hb | hb
  · simp [one_mem_subsetPow]
  · exact commutatorElement_mem_commutatorSubset_subsetPow_one_left hAB ha hb
  · have hid : ⁅a, b⁆ = b * ⁅a, b⁻¹⁆⁻¹ * b⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    have hmem : ⁅a, b⁻¹⁆ ∈ subsetPow (commutatorSubset A B) 1 :=
      commutatorElement_mem_commutatorSubset_subsetPow_one_left hAB ha hb
    rw [hid]
    exact (hAB.subsetPow 1) b _ (inv_mem_subsetPow hmem)

/-- Auxiliary length-`(1, n)` absorption into `subsetPow (commutatorSubset A B) n`. -/
private theorem commutatorElement_mem_commutatorSubset_subsetPow_one_mul {A B : Set G}
    (hAB : IsNormalSubset (commutatorSubset A B)) {a : G} (ha : a ∈ subsetPow A 1) :
    ∀ {n : ℕ} {b : G}, b ∈ subsetPow B n → ⁅a, b⁆ ∈ subsetPow (commutatorSubset A B) n
  | 0, b, hb => by
    rw [subsetPow_zero, Set.mem_singleton_iff] at hb
    subst hb
    simp
  | n + 1, b, hb => by
    rw [subsetPow_succ, ← subsetPow_one] at hb
    rcases hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc]
    have h1 : ⁅a, b₁⁆ ∈ subsetPow (commutatorSubset A B) 1 :=
      commutatorElement_mem_commutatorSubset_subsetPow_one_one hAB ha hb₁
    have h2 : b₁ * ⁅a, b₂⁆ * b₁⁻¹ ∈ subsetPow (commutatorSubset A B) n :=
      (hAB.subsetPow n) b₁ _ (commutatorElement_mem_commutatorSubset_subsetPow_one_mul hAB ha hb₂)
    simpa [mul_assoc, add_comm] using mul_mem_subsetPow h1 h2

/-- Bilinear commutator-power absorption: if `A` and `B` are normal subsets of `G` with
`a ∈ subsetPow A m` and `b ∈ subsetPow B n`, then
`⁅a, b⁆ ∈ subsetPow (commutatorSubset A B) (m * n)`. -/
theorem IsNormalSubset.commutatorElement_mem_commutatorSubset_subsetPow {A B : Set G}
    (hA : IsNormalSubset A) (hB : IsNormalSubset B) {m n : ℕ} {a b : G}
    (ha : a ∈ Group.subsetPow A m) (hb : b ∈ Group.subsetPow B n) :
    ⁅a, b⁆ ∈ Group.subsetPow (Group.commutatorSubset A B) (m * n) := by
  have hAB : IsNormalSubset (Group.commutatorSubset A B) := hA.commutatorSubset hB
  induction m generalizing a with
  | zero =>
    rw [subsetPow_zero, Set.mem_singleton_iff] at ha
    subst ha
    simp
  | succ m ih =>
    rw [subsetPow_succ, ← subsetPow_one] at ha
    rcases ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rw [commutatorElement_mul_left_eq_conj_mul, Nat.succ_mul]
    have h2 : a₁ * ⁅a₂, b⁆ * a₁⁻¹ ∈ Group.subsetPow (Group.commutatorSubset A B) (m * n) :=
      (hAB.subsetPow (m * n)) a₁ _ (ih ha₂)
    have h1 : ⁅a₁, b⁆ ∈ Group.subsetPow (Group.commutatorSubset A B) n :=
      commutatorElement_mem_commutatorSubset_subsetPow_one_mul hAB ha₁ hb
    exact mul_mem_subsetPow h2 h1

end CommutatorSubset

end Group

namespace Subgroup

section NormalSubsetSubgroupCommutator

variable {G : Type*} [Group G]

/-- If `A` and `B` are normal subsets of `G`, then the commutator of their generated subgroups
coincides with the subgroup generated by `Group.commutatorSubset A B`. -/
theorem commutator_closure_eq_closure_commutatorSubset {A B : Set G}
    (hA : Group.IsNormalSubset A) (hB : Group.IsNormalSubset B) :
    ⁅closure A, closure B⁆ = closure (Group.commutatorSubset A B) := by
  have _ : (closure (Group.commutatorSubset A B)).Normal := (hA.commutatorSubset hB).normal_closure
  refine le_antisymm ?_ ?_
  · refine TauCeti.commutator_closure_closure_le le_normalizer_of_normal le_normalizer_of_normal
      fun a ha b hb ↦ subset_closure ⟨a, ha, b, hb, rfl⟩
  · rw [closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact commutator_mem_commutator (subset_closure ha) (subset_closure hb)

/-- The center of any subgroup `K ≤ G` equals the restriction of `Subgroup.centralizer K` to `K`. -/
private theorem center_eq_centralizer_subgroupOf (K : Subgroup G) :
    center K = (centralizer (K : Set G)).subgroupOf K := by
  ext x
  simp only [mem_center_iff, mem_subgroupOf, mem_centralizer_iff, SetLike.mem_coe]
  exact ⟨fun h y hy ↦ congrArg Subtype.val (h ⟨y, hy⟩), fun h y ↦ Subtype.ext (h y.val y.property)⟩

/-- When `W` is a finite normal subset of cardinality at most `m`, the centralizer of any
`s ∈ W` has finite index at most `m` in `G`. -/
private theorem index_centralizer_singleton_le_of_isNormalSubset {W : Set G}
    (hW : Group.IsNormalSubset W) (hfin : W.Finite) {m : ℕ} (hm : Nat.card W ≤ m)
    {s : G} (hs : s ∈ W) :
    (centralizer {s}).FiniteIndex ∧ (centralizer {s}).index ≤ m := by
  have hsub : conjugatesOf s ⊆ W := hW.conjugatesOf_subset hs
  have hconj_fin : (conjugatesOf s).Finite := hfin.subset hsub
  have hpos : 0 < (conjugatesOf s).ncard :=
    (Set.ncard_pos hconj_fin).mpr ⟨s, mem_conjugatesOf_self⟩
  have hidx_eq : (centralizer {s}).index = (conjugatesOf s).ncard :=
    index_centralizer_eq_ncard s
  refine ⟨⟨hidx_eq ▸ hpos.ne'⟩, ?_⟩
  calc
    (centralizer {s}).index = (conjugatesOf s).ncard := hidx_eq
    _ ≤ W.ncard := Set.ncard_le_ncard hsub hfin
    _ = Nat.card W := (Nat.card_coe_set_eq W).symm
    _ ≤ m := hm

/-- If `W` is a finite normal subset of `G`, then the center of `Subgroup.closure W` has finite
index in `Subgroup.closure W`. -/
private theorem finiteIndex_center_closure_of_isNormalSubset {W : Set G}
    (hW : Group.IsNormalSubset W) (hfin : W.Finite) :
    (center (closure W)).FiniteIndex := by
  let K := closure W
  let C := centralizer (K : Set G)
  have _ : Finite W := hfin.to_subtype
  have hC_eq : C = ⨅ s : W, centralizer {(s : G)} := by
    rw [show C = centralizer (closure W : Set G) from rfl, centralizer_closure,
      centralizer_eq_iInf, iInf_subtype']
  have hC_fi : C.FiniteIndex := by
    rw [hC_eq]
    exact finiteIndex_iInf fun s ↦
      (index_centralizer_singleton_le_of_isNormalSubset hW hfin le_rfl s.property).1
  rw [center_eq_centralizer_subgroupOf K]
  infer_instance

/-- If `W` is a finite normal subset of `G`, then the derived subgroup
`_root_.commutator (Subgroup.closure W)` is finite. -/
theorem finite_commutator_closure_of_isNormalSubset {W : Set G} (hW : Group.IsNormalSubset W)
    (hfin : W.Finite) : Finite (_root_.commutator (closure W)) := by
  have _ : (center (closure W)).FiniteIndex :=
    finiteIndex_center_closure_of_isNormalSubset hW hfin
  have _ : Finite (closure W ⧸ center (closure W)) := finite_quotient_of_finiteIndex
  infer_instance

/-- If `W` is a finite normal subset of `G` with `Nat.card W ≤ m`, then the derived subgroup
`_root_.commutator (Subgroup.closure W)` has cardinality at most `Group.verbalDerivedBound m`. -/
theorem card_commutator_closure_le_of_isNormalSubset {W : Set G} (hW : Group.IsNormalSubset W)
    (hfin : W.Finite) {m : ℕ} (hm : Nat.card W ≤ m) :
    Nat.card (_root_.commutator (closure W)) ≤ Group.verbalDerivedBound m := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hne
  · rw [closure_empty, _root_.commutator_eq_bot, card_bot, Group.verbalDerivedBound_def]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hm_pos)
  · let K := closure W
    let C := centralizer (K : Set G)
    have _ : Fintype W := hfin.fintype
    have hpos_card : 0 < Nat.card W := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_pos hfin).mpr hne
    have hm_pos : 0 < m := hpos_card.trans_le hm
    have hC_eq : C = ⨅ s : W, centralizer {(s : G)} := by
      rw [show C = centralizer (closure W : Set G) from rfl, centralizer_closure,
        centralizer_eq_iInf, iInf_subtype']
    have hC_fi : C.FiniteIndex := by
      rw [hC_eq]
      exact finiteIndex_iInf fun s ↦
        (index_centralizer_singleton_le_of_isNormalSubset hW hfin hm s.property).1
    have hC_le : C.index ≤ m ^ m := by
      rw [hC_eq]
      calc
        (⨅ s : W, centralizer {(s : G)}).index
            ≤ ∏ s : W, (centralizer {(s : G)}).index := index_iInf_le _
        _ ≤ ∏ _s : W, m :=
          Finset.prod_le_prod fun s _ ↦
            (index_centralizer_singleton_le_of_isNormalSubset hW hfin hm s.property).2
        _ = m ^ Nat.card W := by
          rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
        _ ≤ m ^ m := Nat.pow_le_pow_right hm_pos hm
    have hZ_le : (center K).index ≤ m ^ m := by
      rw [center_eq_centralizer_subgroupOf K]
      change C.relIndex K ≤ m ^ m
      have hC_rel : C.relIndex ⊤ ≠ 0 := by
        rw [relIndex_top_right]
        exact hC_fi.index_ne_zero
      calc
        C.relIndex K ≤ C.relIndex ⊤ := relIndex_le_of_le_right le_top hC_rel
        _ = C.index := relIndex_top_right C
        _ ≤ m ^ m := hC_le
    have _ : (center K).FiniteIndex := finiteIndex_center_closure_of_isNormalSubset hW hfin
    have hd_pos : 0 < (center K).index := index_pos
    have hdvd : Nat.card (_root_.commutator K) ∣
        (center K).index ^ ((center K).index ^ 3 + 1) :=
      card_commutator_dvd_index_center_pow_cube_add_one
    calc
      Nat.card (_root_.commutator K)
          ≤ (center K).index ^ ((center K).index ^ 3 + 1) :=
        Nat.le_of_dvd (pow_pos hd_pos _) hdvd
      _ ≤ (m ^ m) ^ ((center K).index ^ 3 + 1) := Nat.pow_le_pow_left hZ_le _
      _ ≤ (m ^ m) ^ ((m ^ m) ^ 3 + 1) :=
        Nat.pow_le_pow_right (pow_pos hm_pos m)
          (Nat.add_le_add_right (Nat.pow_le_pow_left hZ_le 3) 1)
      _ = Group.verbalDerivedBound m := rfl

end NormalSubsetSubgroupCommutator

/-! ### 4. Commutator Linearity Modulo a Normal Subgroup -/

section CommutatorLinearityMod

variable {G M : Type*} [Group G] [Group M]

/-- Left commutator linearity modulo a normal subgroup `K`: if `f : M → G` takes values in `A₁`
with `A₁ ≤ N_A`, acts as a homomorphism modulo `A₀`, and satisfies `⁅A₀, B⁆ ≤ K`,
`⁅N_A, ⁅N_A, B⁆⁆ ≤ K`, and `⁅⁅N_A, B⁆, ⁅N_A, B⁆⁆ ≤ K` (where `K` is normal in `G`), then
`x ↦ ⁅f x, b⁆` is multiplicative modulo `K` for every `b ∈ B`. -/
theorem commutator_left_isMultiplicative_mod
    {A₀ A₁ N_A B K : Subgroup G} [K.Normal]
    (hA₁N : A₁ ≤ N_A) (hA₀B : ⁅A₀, B⁆ ≤ K)
    (hNANAB : ⁅N_A, ⁅N_A, B⁆⁆ ≤ K) (hNAB_comm : ⁅⁅N_A, B⁆, ⁅N_A, B⁆⁆ ≤ K)
    (f : M → G) (hfA : ∀ x, f x ∈ A₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ A₀) = QuotientGroup.mk (f x * f y))
    {b : G} (hb : b ∈ B) (x y : M) :
    (QuotientGroup.mk ⁅f (x * y), b⁆ : G ⧸ K) = QuotientGroup.mk (⁅f x, b⁆ * ⁅f y, b⁆) := by
  let a₀ : G := (f x * f y)⁻¹ * f (x * y)
  have ha₀ : a₀ ∈ A₀ := by
    have heq := (hfhom x y).symm
    exact QuotientGroup.eq.mp heq
  have hfxy : f (x * y) = f x * f y * a₀ := (mul_inv_cancel_left (f x * f y) (f (x * y))).symm
  let u : G := f x * f y
  have ha₀b : ⁅a₀, b⁆ ∈ K := hA₀B (commutator_mem_commutator ha₀ hb)
  have hconj_a₀ : u * ⁅a₀, b⁆ * u⁻¹ ∈ K := ‹K.Normal›.conj_mem _ ha₀b u
  have hstep1 : (QuotientGroup.mk ⁅f (x * y), b⁆ : G ⧸ K) = QuotientGroup.mk ⁅u, b⁆ := by
    rw [hfxy, commutatorElement_mul_left_eq_conj_mul]
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hconj_a₀, one_mul]
  have hfxN : f x ∈ N_A := hA₁N (hfA x)
  have hfyN : f y ∈ N_A := hA₁N (hfA y)
  have hcy_NAB : ⁅f y, b⁆ ∈ ⁅N_A, B⁆ := commutator_mem_commutator hfyN hb
  have hcx_NAB : ⁅f x, b⁆ ∈ ⁅N_A, B⁆ := commutator_mem_commutator hfxN hb
  have hconj_cy : f x * ⁅f y, b⁆ * (f x)⁻¹ = ⁅f x, ⁅f y, b⁆⁆ * ⁅f y, b⁆ := by
    rw [commutatorElement_def]
    group
  have hiter : ⁅f x, ⁅f y, b⁆⁆ ∈ K := hNANAB (commutator_mem_commutator hfxN hcy_NAB)
  have hstep2 : (QuotientGroup.mk ⁅u, b⁆ : G ⧸ K) = QuotientGroup.mk (⁅f y, b⁆ * ⁅f x, b⁆) := by
    change (QuotientGroup.mk ⁅f x * f y, b⁆ : G ⧸ K) = _
    rw [commutatorElement_mul_left_eq_conj_mul, hconj_cy, mul_assoc, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).mpr hiter, one_mul, QuotientGroup.mk_mul]
  have hcomm_cy_cx : Commute (QuotientGroup.mk ⁅f y, b⁆ : G ⧸ K) (QuotientGroup.mk ⁅f x, b⁆) :=
    QuotientGroup.commute_mk_iff.mpr (hNAB_comm (commutator_mem_commutator hcy_NAB hcx_NAB))
  rw [hstep1, hstep2, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hcomm_cy_cx.eq]

/-- Under the hypotheses of `Subgroup.commutator_left_isMultiplicative_mod`, `⁅f 1, b⁆` is trivial
modulo `K`. -/
theorem commutator_left_one_mod
    {A₀ A₁ N_A B K : Subgroup G} [K.Normal]
    (hA₁N : A₁ ≤ N_A) (hA₀B : ⁅A₀, B⁆ ≤ K)
    (hNANAB : ⁅N_A, ⁅N_A, B⁆⁆ ≤ K) (hNAB_comm : ⁅⁅N_A, B⁆, ⁅N_A, B⁆⁆ ≤ K)
    (f : M → G) (hfA : ∀ x, f x ∈ A₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ A₀) = QuotientGroup.mk (f x * f y))
    {b : G} (hb : b ∈ B) :
    (QuotientGroup.mk ⁅f 1, b⁆ : G ⧸ K) = 1 := by
  have hmul :=
    commutator_left_isMultiplicative_mod hA₁N hA₀B hNANAB hNAB_comm f hfA hfhom hb 1 1
  rw [one_mul, QuotientGroup.mk_mul] at hmul
  have hid : (1 : G ⧸ K) * QuotientGroup.mk ⁅f 1, b⁆ =
      QuotientGroup.mk ⁅f 1, b⁆ * QuotientGroup.mk ⁅f 1, b⁆ := by
    simpa only [one_mul] using hmul
  exact (mul_right_cancel hid).symm

/-- Bundled group homomorphism `M →* G ⧸ K` sending `x ↦ ⁅f x, b⁆ mod K` constructed from
`Subgroup.commutator_left_isMultiplicative_mod`. -/
@[expose] def commutatorLeftModHom
    {A₀ A₁ N_A B K : Subgroup G} [K.Normal]
    (hA₁N : A₁ ≤ N_A) (hA₀B : ⁅A₀, B⁆ ≤ K)
    (hNANAB : ⁅N_A, ⁅N_A, B⁆⁆ ≤ K) (hNAB_comm : ⁅⁅N_A, B⁆, ⁅N_A, B⁆⁆ ≤ K)
    (f : M → G) (hfA : ∀ x, f x ∈ A₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ A₀) = QuotientGroup.mk (f x * f y))
    {b : G} (hb : b ∈ B) : M →* G ⧸ K :=
  MonoidHom.mk' (fun x ↦ (QuotientGroup.mk ⁅f x, b⁆ : G ⧸ K)) fun x y ↦ by
    rw [commutator_left_isMultiplicative_mod hA₁N hA₀B hNANAB hNAB_comm f hfA hfhom hb x y,
      QuotientGroup.mk_mul]

/-- Definitional unfolding of `Subgroup.commutatorLeftModHom`. -/
theorem commutatorLeftModHom_def
    {A₀ A₁ N_A B K : Subgroup G} [K.Normal]
    (hA₁N : A₁ ≤ N_A) (hA₀B : ⁅A₀, B⁆ ≤ K)
    (hNANAB : ⁅N_A, ⁅N_A, B⁆⁆ ≤ K) (hNAB_comm : ⁅⁅N_A, B⁆, ⁅N_A, B⁆⁆ ≤ K)
    (f : M → G) (hfA : ∀ x, f x ∈ A₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ A₀) = QuotientGroup.mk (f x * f y))
    {b : G} (hb : b ∈ B) :
    (commutatorLeftModHom hA₁N hA₀B hNANAB hNAB_comm f hfA hfhom hb : M → G ⧸ K) =
      fun x ↦ (QuotientGroup.mk ⁅f x, b⁆ : G ⧸ K) :=
  rfl

/-- Evaluation of `Subgroup.commutatorLeftModHom` on `x : M`. -/
@[simp, grind =]
theorem commutatorLeftModHom_apply
    {A₀ A₁ N_A B K : Subgroup G} [K.Normal]
    (hA₁N : A₁ ≤ N_A) (hA₀B : ⁅A₀, B⁆ ≤ K)
    (hNANAB : ⁅N_A, ⁅N_A, B⁆⁆ ≤ K) (hNAB_comm : ⁅⁅N_A, B⁆, ⁅N_A, B⁆⁆ ≤ K)
    (f : M → G) (hfA : ∀ x, f x ∈ A₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ A₀) = QuotientGroup.mk (f x * f y))
    {b : G} (hb : b ∈ B) (x : M) :
    commutatorLeftModHom hA₁N hA₀B hNANAB hNAB_comm f hfA hfhom hb x =
      (QuotientGroup.mk ⁅f x, b⁆ : G ⧸ K) :=
  rfl

/-- Integer-power linearity of `Subgroup.commutatorLeftModHom`:
`⁅f (x ^ k), b⁆ ≡ ⁅f x, b⁆ ^ k (mod K)` for every `k : ℤ`. -/
theorem commutatorLeftModHom_zpow
    {A₀ A₁ N_A B K : Subgroup G} [K.Normal]
    (hA₁N : A₁ ≤ N_A) (hA₀B : ⁅A₀, B⁆ ≤ K)
    (hNANAB : ⁅N_A, ⁅N_A, B⁆⁆ ≤ K) (hNAB_comm : ⁅⁅N_A, B⁆, ⁅N_A, B⁆⁆ ≤ K)
    (f : M → G) (hfA : ∀ x, f x ∈ A₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ A₀) = QuotientGroup.mk (f x * f y))
    {b : G} (hb : b ∈ B) (x : M) (k : ℤ) :
    (QuotientGroup.mk ⁅f (x ^ k), b⁆ : G ⧸ K) = QuotientGroup.mk (⁅f x, b⁆ ^ k) := by
  simpa only [commutatorLeftModHom_apply, QuotientGroup.mk_zpow] using
    map_zpow (commutatorLeftModHom hA₁N hA₀B hNANAB hNAB_comm f hfA hfhom hb) x k

/-- Right commutator linearity modulo a normal subgroup `K`: if `f : M → G` takes values in `B₁`
with `B₁ ≤ N_B`, acts as a homomorphism modulo `B₀`, and satisfies `⁅A, B₀⁆ ≤ K`,
`⁅N_B, ⁅A, N_B⁆⁆ ≤ K`, and `⁅⁅A, N_B⁆, ⁅A, N_B⁆⁆ ≤ K` (where `K` is normal in `G`), then
`x ↦ ⁅a, f x⁆` is multiplicative modulo `K` for every `a ∈ A`. -/
theorem commutator_right_isMultiplicative_mod
    {A B₀ B₁ N_B K : Subgroup G} [K.Normal]
    (hB₁N : B₁ ≤ N_B) (hAB₀ : ⁅A, B₀⁆ ≤ K)
    (hNBANB : ⁅N_B, ⁅A, N_B⁆⁆ ≤ K) (hANB_comm : ⁅⁅A, N_B⁆, ⁅A, N_B⁆⁆ ≤ K)
    (f : M → G) (hfB : ∀ x, f x ∈ B₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ B₀) = QuotientGroup.mk (f x * f y))
    {a : G} (ha : a ∈ A) (x y : M) :
    (QuotientGroup.mk ⁅a, f (x * y)⁆ : G ⧸ K) = QuotientGroup.mk (⁅a, f x⁆ * ⁅a, f y⁆) := by
  have hB₀A : ⁅B₀, A⁆ ≤ K := by rwa [commutator_comm]
  have hNBNBA : ⁅N_B, ⁅N_B, A⁆⁆ ≤ K := by rwa [commutator_comm N_B A]
  have hNBA_comm : ⁅⁅N_B, A⁆, ⁅N_B, A⁆⁆ ≤ K := by rwa [commutator_comm N_B A]
  have hleft :=
    commutator_left_isMultiplicative_mod hB₁N hB₀A hNBNBA hNBA_comm f hfB hfhom ha x y
  have hinv := congrArg Inv.inv hleft
  simp only [← QuotientGroup.mk_inv, commutatorElement_inv, mul_inv_rev] at hinv
  have hcomm : Commute (QuotientGroup.mk ⁅a, f y⁆ : G ⧸ K) (QuotientGroup.mk ⁅a, f x⁆) :=
    QuotientGroup.commute_mk_iff.mpr <|
      hANB_comm (commutator_mem_commutator (commutator_mem_commutator ha (hB₁N (hfB y)))
        (commutator_mem_commutator ha (hB₁N (hfB x))))
  simpa only [QuotientGroup.mk_mul, hcomm.eq] using hinv

/-- Under the hypotheses of `Subgroup.commutator_right_isMultiplicative_mod`, `⁅a, f 1⁆` is
trivial modulo `K`. -/
theorem commutator_right_one_mod
    {A B₀ B₁ N_B K : Subgroup G} [K.Normal]
    (hB₁N : B₁ ≤ N_B) (hAB₀ : ⁅A, B₀⁆ ≤ K)
    (hNBANB : ⁅N_B, ⁅A, N_B⁆⁆ ≤ K) (hANB_comm : ⁅⁅A, N_B⁆, ⁅A, N_B⁆⁆ ≤ K)
    (f : M → G) (hfB : ∀ x, f x ∈ B₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ B₀) = QuotientGroup.mk (f x * f y))
    {a : G} (ha : a ∈ A) :
    (QuotientGroup.mk ⁅a, f 1⁆ : G ⧸ K) = 1 := by
  have hmul :=
    commutator_right_isMultiplicative_mod hB₁N hAB₀ hNBANB hANB_comm f hfB hfhom ha 1 1
  rw [one_mul, QuotientGroup.mk_mul] at hmul
  have hid : (1 : G ⧸ K) * QuotientGroup.mk ⁅a, f 1⁆ =
      QuotientGroup.mk ⁅a, f 1⁆ * QuotientGroup.mk ⁅a, f 1⁆ := by
    simpa only [one_mul] using hmul
  exact (mul_right_cancel hid).symm

/-- Bundled group homomorphism `M →* G ⧸ K` sending `x ↦ ⁅a, f x⁆ mod K` constructed from
`Subgroup.commutator_right_isMultiplicative_mod`. -/
@[expose] def commutatorRightModHom
    {A B₀ B₁ N_B K : Subgroup G} [K.Normal]
    (hB₁N : B₁ ≤ N_B) (hAB₀ : ⁅A, B₀⁆ ≤ K)
    (hNBANB : ⁅N_B, ⁅A, N_B⁆⁆ ≤ K) (hANB_comm : ⁅⁅A, N_B⁆, ⁅A, N_B⁆⁆ ≤ K)
    (f : M → G) (hfB : ∀ x, f x ∈ B₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ B₀) = QuotientGroup.mk (f x * f y))
    {a : G} (ha : a ∈ A) : M →* G ⧸ K :=
  MonoidHom.mk' (fun x ↦ (QuotientGroup.mk ⁅a, f x⁆ : G ⧸ K)) fun x y ↦ by
    rw [commutator_right_isMultiplicative_mod hB₁N hAB₀ hNBANB hANB_comm f hfB hfhom ha x y,
      QuotientGroup.mk_mul]

/-- Definitional unfolding of `Subgroup.commutatorRightModHom`. -/
theorem commutatorRightModHom_def
    {A B₀ B₁ N_B K : Subgroup G} [K.Normal]
    (hB₁N : B₁ ≤ N_B) (hAB₀ : ⁅A, B₀⁆ ≤ K)
    (hNBANB : ⁅N_B, ⁅A, N_B⁆⁆ ≤ K) (hANB_comm : ⁅⁅A, N_B⁆, ⁅A, N_B⁆⁆ ≤ K)
    (f : M → G) (hfB : ∀ x, f x ∈ B₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ B₀) = QuotientGroup.mk (f x * f y))
    {a : G} (ha : a ∈ A) :
    (commutatorRightModHom hB₁N hAB₀ hNBANB hANB_comm f hfB hfhom ha : M → G ⧸ K) =
      fun x ↦ (QuotientGroup.mk ⁅a, f x⁆ : G ⧸ K) :=
  rfl

/-- Evaluation of `Subgroup.commutatorRightModHom` on `x : M`. -/
@[simp, grind =]
theorem commutatorRightModHom_apply
    {A B₀ B₁ N_B K : Subgroup G} [K.Normal]
    (hB₁N : B₁ ≤ N_B) (hAB₀ : ⁅A, B₀⁆ ≤ K)
    (hNBANB : ⁅N_B, ⁅A, N_B⁆⁆ ≤ K) (hANB_comm : ⁅⁅A, N_B⁆, ⁅A, N_B⁆⁆ ≤ K)
    (f : M → G) (hfB : ∀ x, f x ∈ B₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ B₀) = QuotientGroup.mk (f x * f y))
    {a : G} (ha : a ∈ A) (x : M) :
    commutatorRightModHom hB₁N hAB₀ hNBANB hANB_comm f hfB hfhom ha x =
      (QuotientGroup.mk ⁅a, f x⁆ : G ⧸ K) :=
  rfl

/-- Integer-power linearity of `Subgroup.commutatorRightModHom`:
`⁅a, f (x ^ k)⁆ ≡ ⁅a, f x⁆ ^ k (mod K)` for every `k : ℤ`. -/
theorem commutatorRightModHom_zpow
    {A B₀ B₁ N_B K : Subgroup G} [K.Normal]
    (hB₁N : B₁ ≤ N_B) (hAB₀ : ⁅A, B₀⁆ ≤ K)
    (hNBANB : ⁅N_B, ⁅A, N_B⁆⁆ ≤ K) (hANB_comm : ⁅⁅A, N_B⁆, ⁅A, N_B⁆⁆ ≤ K)
    (f : M → G) (hfB : ∀ x, f x ∈ B₁)
    (hfhom : ∀ x y, (QuotientGroup.mk (f (x * y)) : G ⧸ B₀) = QuotientGroup.mk (f x * f y))
    {a : G} (ha : a ∈ A) (x : M) (k : ℤ) :
    (QuotientGroup.mk ⁅a, f (x ^ k)⁆ : G ⧸ K) = QuotientGroup.mk (⁅a, f x⁆ ^ k) := by
  simpa only [commutatorRightModHom_apply, QuotientGroup.mk_zpow] using
    map_zpow (commutatorRightModHom hB₁N hAB₀ hNBANB hANB_comm f hfB hfhom ha) x k

end CommutatorLinearityMod

end Subgroup

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

namespace Group

section Witnesses

/-- `[Nontrivial]` normal-subset and `subsetPow` sharpness witness on `Equiv.Perm (Fin 3)`:
the conjugacy class `T = conjugatesOf (Equiv.swap 0 1)` of transpositions is a normal subset
generating all of `Equiv.Perm (Fin 3)`; `⁅Equiv.swap 0 1, Equiv.swap 1 2⁆` lies in `subsetPow T 2`
while lying outside `subsetPow T 1`; and `⁅Subgroup.closure T, Subgroup.closure T⁆` coincides
with `Subgroup.closure (commutatorSubset T T)` and has cardinality `3 ≤ verbalDerivedBound 3`. -/
theorem perm_fin_three_normalSubset_subsetPow_witness :
    let T : Set (Equiv.Perm (Fin 3)) := conjugatesOf (Equiv.swap 0 1)
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsNormalSubset T ∧
      Subgroup.normalClosure T = Subgroup.closure T ∧
      Subgroup.closure T = ⊤ ∧
      ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ ∈ subsetPow T 2 ∧
      ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ ∉ subsetPow T 1 ∧
      ⁅Subgroup.closure T, Subgroup.closure T⁆ = Subgroup.closure (commutatorSubset T T) ∧
      Nat.card (_root_.commutator (Subgroup.closure T)) = 3 ∧
      Nat.card (_root_.commutator (Subgroup.closure T)) ≤ verbalDerivedBound 3 := by
  intro T
  have hT_norm : IsNormalSubset T := isNormalSubset_conjugatesOf _
  have hswap01 : Equiv.swap (0 : Fin 3) 1 ∈ T := mem_conjugatesOf_self
  have hclosure_top : Subgroup.closure T = ⊤ := by
    refine eq_top_iff.mpr fun σ _ ↦ ?_
    have hmem01 : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.closure T := Subgroup.subset_closure hswap01
    have hmem12 : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.closure T := by
      refine Subgroup.subset_closure (isConj_iff.mpr ⟨Equiv.swap 0 2, ?_⟩)
      decide
    have hmem02 : Equiv.swap (0 : Fin 3) 2 ∈ Subgroup.closure T := by
      refine Subgroup.subset_closure (isConj_iff.mpr ⟨Equiv.swap 1 2, ?_⟩)
      decide
    have hrot : finRotate 3 ∈ Subgroup.closure T := by
      have hid : finRotate 3 = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by decide
      rw [hid]
      exact (Subgroup.closure T).mul_mem hmem01 hmem12
    rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Subgroup.closure T).one_mem
    · exact hmem01
    · exact hmem12
    · exact hmem02
    · exact hrot
    · exact (Subgroup.closure T).inv_mem hrot
  have hnot1 : ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ ∉ subsetPow T 1 := by
    rw [subsetPow_one]
    rintro (h | h | h)
    · revert h; decide
    · obtain ⟨c, hc⟩ := isConj_iff.mp h
      revert c hc; decide
    · obtain ⟨c, hc⟩ := isConj_iff.mp (show ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆⁻¹ ∈ T from h)
      revert c hc; decide
  have hcard3 : Nat.card (_root_.commutator (Subgroup.closure T)) = 3 := by
    rw [hclosure_top]
    have htop : Subgroup.map (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype
        (_root_.commutator (⊤ : Subgroup (Equiv.Perm (Fin 3)))) =
        alternatingGroup (Fin 3) := by
      rw [Subgroup.map_subtype_commutator, ← _root_.commutator_def]
      exact TauCeti.commutator_perm_fin_three_eq_alternatingGroup
    have heq := (_root_.commutator (⊤ : Subgroup (Equiv.Perm (Fin 3)))).equivMapOfInjective
      (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype Subtype.coe_injective
    rw [Nat.card_congr heq.toEquiv, htop, Nat.card_eq_fintype_card]
    decide
  refine ⟨inferInstance, hT_norm, hT_norm.normalClosure_eq_closure, hclosure_top, ?_, hnot1,
    Subgroup.commutator_closure_eq_closure_commutatorSubset hT_norm hT_norm, hcard3, ?_⟩
  · exact hT_norm.commutatorElement_mem_subsetPow_two_left hswap01 (Equiv.swap 1 2)
  · rw [hcard3, verbalDerivedBound_def]
    have h3 : 3 ≤ (3 ^ 3 : ℕ) := by norm_num
    exact h3.trans (Nat.le_self_pow (by positivity) _)

/-- `[Nontrivial]` witness for `Subgroup.commutatorLeftModHom` on the order-`8` dihedral group
`DihedralGroup 4`: taking `A₀ = _root_.commutator (DihedralGroup 4)`, `A₁ = N_A = B = ⊤`,
`K = ⊥`, `f = id`, and `b = DihedralGroup.sr 0`, the map `x ↦ ⁅x, sr 0⁆ mod ⊥` is a
non-trivial group homomorphism `DihedralGroup 4 →* DihedralGroup 4 ⧸ ⊥` sending `r 1` to a
non-identity element. -/
theorem dihedral_eight_commutatorLeftModHom_witness :
    let G := DihedralGroup 4
    let A₀ : Subgroup G := _root_.commutator G
    let K : Subgroup G := ⊥
    have hcomm_Z : A₀ ≤ Subgroup.center G := by
      rw [show A₀ = ⁅(⊤ : Subgroup G), ⊤⁆ from rfl, Subgroup.commutator_le]
      intro a _ b _
      rw [DihedralGroup.center_four_eq_ker_toKleinFourHom, MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
    have hA₀B : ⁅A₀, (⊤ : Subgroup G)⁆ ≤ K := by
      rw [Subgroup.commutator_le]
      intro a ha b _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp (hcomm_Z ha) b).symm
    have hNANAB : ⁅(⊤ : Subgroup G), ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆ ≤ K := by
      rw [Subgroup.commutator_le]
      intro a _ c hc
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact Subgroup.mem_center_iff.mp (hcomm_Z hc) a
    have hNAB_comm : ⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆,
        ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆ ≤ K := by
      rw [Subgroup.commutator_le]
      intro a ha b _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp (hcomm_Z ha) b).symm
    Nontrivial G ∧
      Subgroup.commutatorLeftModHom (le_rfl : (⊤ : Subgroup G) ≤ ⊤)
        hA₀B hNANAB hNAB_comm id (fun _ ↦ Subgroup.mem_top _) (fun _ _ ↦ rfl)
        (Subgroup.mem_top (DihedralGroup.sr 0)) (DihedralGroup.r 1) ≠ 1 := by
  intro G A₀ K hcomm_Z hA₀B hNANAB hNAB_comm
  refine ⟨inferInstance, ?_⟩
  rw [Subgroup.commutatorLeftModHom_apply, id_eq, ne_eq, QuotientGroup.eq_one_iff, Subgroup.mem_bot]
  decide

end Witnesses

end Group

end
