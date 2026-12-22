/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Sequenceable.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Subset Sequenceability, Group Bridges, and Canonical Open Conjectures

Foundational theory for distinct-partial-product orderings and sequenceability of finite subsets
of groups, connections to sequenceable and R-sequenceable groups, cyclic even-order sequencings,
and canonical statements of Graham's / Alspach's subset sequenceability conjecture and the
Costa–Morini–Pasotti–Pellegrini (CMPP) conjecture.

## Main declarations

- `HasDistinctPartialProd`, `HasDistinctPartialSum`, `IsSubsetSequencing`,
  `IsAddSubsetSequencing`, `IsSubsetSequenceable`, `IsAddSubsetSequenceable`: definitions,
  `@[simp, grind =]` unfolding lemmas, finiteness, length, `MulEquiv`/`AddEquiv` transport, and
  `Multiplicative` bridges.
- `isSubsetSequencing_iff_forall_subinterval_prod_ne_one`,
  `isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero`: interval-product/sum
  characterization of subset sequencings.
- `isSubsetSequenceable_empty`, `isSubsetSequenceable_singleton`, `isSubsetSequenceable_pair`,
  `isAddSubsetSequenceable_empty`, `isAddSubsetSequenceable_singleton`,
  `isAddSubsetSequenceable_pair`, `not_isAddSubsetSequenceable_pair_zero`: base-case subset
  sequenceability and zero-exclusion sharpness.
- `IsSequencing.isSubsetSequencing_tail`, `IsSequenceable.isSubsetSequenceable_compl_one`,
  `IsRSequencing.isSubsetSequencing_rConsecutiveQuotient`,
  `IsRSequenceable.isSubsetSequenceable_compl_one`, `Subgroup.isSubsetSequenceable_sdiff_one`
  (and additive/multiplicative counterparts): bridges from group sequenceability and
  R-sequenceability to `H \ {1}` / `H \ {0}`.
- `isAddSequenceable_zmod_two_mul`, `isAddSubsetSequenceable_zmod_five_compl`,
  `grahamSubsetConjectureFor_zmod_three`: infinite even-cyclic family and small-group witnesses.
- `GrahamSubsetConjectureFor`, `GrahamSubsetConjecture`, `GrahamPrimeSubsetConjecture`,
  `CmppConjectureFor`, `CmppConjecture`: canonical `Prop` formulations of Graham's / Alspach's
  conjecture and the CMPP conjecture.

## References

* Simone Costa, Stefano Della Fiore, Mattia Fontana, Lluís Vena, *Graham conjecture on small
  sets in abelian groups*, arXiv:2603.20961 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

/-! ### 1. Distinct-Partial-Product Orderings and Subset Sequencings -/

section SubsetDefs

variable {G H : Type*} [Group G] [Group H]

/-- An injective finite sequence `a : Fin n → G` has distinct partial products
(`HasDistinctPartialProd a`) if `partialProd a` is injective. -/
@[to_additive /-- An injective finite sequence `a : Fin n → G` has distinct partial sums
(`HasDistinctPartialSum a`) if `partialSum a` is injective. -/]
def HasDistinctPartialProd {n : ℕ} (a : Fin n → G) : Prop :=
  Function.Injective a ∧ Function.Injective (partialProd a)

@[to_additive (attr := simp, grind =)]
lemma hasDistinctPartialProd_iff {n : ℕ} (a : Fin n → G) :
    HasDistinctPartialProd a ↔ Function.Injective a ∧ Function.Injective (partialProd a) := Iff.rfl

@[to_additive]
lemma HasDistinctPartialProd.injective {n : ℕ} {a : Fin n → G} (ha : HasDistinctPartialProd a) :
    Function.Injective a := ha.1

@[to_additive]
lemma HasDistinctPartialProd.partialProd_injective {n : ℕ} {a : Fin n → G}
    (ha : HasDistinctPartialProd a) : Function.Injective (partialProd a) := ha.2

@[to_additive]
lemma HasDistinctPartialProd.finite_range {n : ℕ} {a : Fin n → G}
    (_ : HasDistinctPartialProd a) : (Set.range a).Finite := Set.finite_range a

/-- A finite sequence `a : Fin n → G` is a sequencing of `A : Set G` (`IsSubsetSequencing A a`) if
`a` is an injective enumeration of `A` with pairwise distinct partial products and
`partialProd a i ≠ 1` for all `i` with `i.1 + 1 < n`. -/
@[to_additive IsAddSubsetSequencing /-- A finite sequence `a : Fin n → G` is an additive
sequencing of `A : Set G` (`IsAddSubsetSequencing A a`) if `a` is an injective enumeration of `A`
with pairwise distinct partial sums and `partialSum a i ≠ 0` for all `i` with `i.1 + 1 < n`. -/]
def IsSubsetSequencing (A : Set G) {n : ℕ} (a : Fin n → G) : Prop :=
  Function.Injective a ∧ Set.range a = A ∧ Function.Injective (partialProd a) ∧
    ∀ i : Fin n, i.val + 1 < n → partialProd a i ≠ 1

/-- A subset `A : Set G` is sequenceable (`IsSubsetSequenceable A`) if it admits a subset
sequencing `a : Fin n → G`. -/
@[to_additive IsAddSubsetSequenceable /-- A subset `A : Set G` is additively sequenceable
(`IsAddSubsetSequenceable A`) if it admits an additive subset sequencing `a : Fin n → G`. -/]
def IsSubsetSequenceable (A : Set G) : Prop :=
  ∃ (n : ℕ) (a : Fin n → G), IsSubsetSequencing A a

@[to_additive (attr := simp, grind =) isAddSubsetSequencing_iff]
lemma isSubsetSequencing_iff (A : Set G) {n : ℕ} (a : Fin n → G) :
    IsSubsetSequencing A a ↔ Function.Injective a ∧ Set.range a = A ∧
      Function.Injective (partialProd a) ∧ ∀ i : Fin n, i.val + 1 < n → partialProd a i ≠ 1 :=
  Iff.rfl

@[to_additive]
lemma IsSubsetSequencing.injective {A : Set G} {n : ℕ} {a : Fin n → G}
    (ha : IsSubsetSequencing A a) : Function.Injective a := ha.1

@[to_additive]
lemma IsSubsetSequencing.range_eq {A : Set G} {n : ℕ} {a : Fin n → G}
    (ha : IsSubsetSequencing A a) : Set.range a = A := ha.2.1

@[to_additive]
lemma IsSubsetSequencing.partialProd_injective {A : Set G} {n : ℕ} {a : Fin n → G}
    (ha : IsSubsetSequencing A a) : Function.Injective (partialProd a) := ha.2.2.1

@[to_additive]
lemma IsSubsetSequencing.partialProd_ne_one {A : Set G} {n : ℕ} {a : Fin n → G}
    (ha : IsSubsetSequencing A a) {i : Fin n} (hi : i.val + 1 < n) : partialProd a i ≠ 1 :=
  ha.2.2.2 i hi

@[to_additive]
lemma IsSubsetSequencing.hasDistinctPartialProd {A : Set G} {n : ℕ} {a : Fin n → G}
    (ha : IsSubsetSequencing A a) : HasDistinctPartialProd a :=
  ⟨ha.injective, ha.partialProd_injective⟩

@[to_additive]
lemma IsSubsetSequencing.finite {A : Set G} {n : ℕ} {a : Fin n → G}
    (ha : IsSubsetSequencing A a) : A.Finite := ha.range_eq ▸ Set.finite_range a

@[to_additive]
lemma IsSubsetSequencing.card_eq {A : Set G} {n : ℕ} {a : Fin n → G}
    (ha : IsSubsetSequencing A a) : n = A.ncard := by
  rw [← ha.range_eq, Set.ncard_range_of_injective ha.injective, Nat.card_fin]

@[to_additive (attr := simp, grind =) isAddSubsetSequenceable_iff]
lemma isSubsetSequenceable_iff (A : Set G) :
    IsSubsetSequenceable A ↔ ∃ (n : ℕ) (a : Fin n → G), IsSubsetSequencing A a := Iff.rfl

@[to_additive]
lemma IsSubsetSequenceable.finite {A : Set G} (hA : IsSubsetSequenceable A) : A.Finite :=
  let ⟨_, _, ha⟩ := hA; ha.finite

@[to_additive isAddSubsetSequenceable_iff_exists_fin_ncard]
theorem isSubsetSequenceable_iff_exists_fin_ncard (A : Set G) :
    IsSubsetSequenceable A ↔ ∃ a : Fin A.ncard → G, IsSubsetSequencing A a :=
  ⟨fun ⟨_, a, ha⟩ ↦ ha.card_eq ▸ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨A.ncard, a, ha⟩⟩

@[to_additive isAddSubsetSequenceable_coe_finset_iff]
theorem isSubsetSequenceable_coe_finset_iff (A : Finset G) :
    IsSubsetSequenceable (A : Set G) ↔ ∃ a : Fin A.card → G, IsSubsetSequencing (A : Set G) a := by
  rw [isSubsetSequenceable_iff_exists_fin_ncard, Set.ncard_coe_finset]

@[to_additive]
private lemma partialProd_comp_hom (f : G →* H) {n : ℕ} (a : Fin n → G) (i : Fin n) :
    partialProd (f ∘ a) i = f (partialProd a i) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialProd_mk_succ, Function.comp_apply, ih (Nat.lt_of_succ_lt hk), partialProd_mk_succ,
      map_mul]

@[to_additive]
private lemma partialProd_comp_mulEquiv (e : G ≃* H) {n : ℕ} (a : Fin n → G) (i : Fin n) :
    partialProd (e ∘ a) i = e (partialProd a i) :=
  partialProd_comp_hom e.toMonoidHom a i

@[to_additive]
theorem MulEquiv.hasDistinctPartialProd_comp (e : G ≃* H) {n : ℕ} {a : Fin n → G}
    (ha : HasDistinctPartialProd a) : HasDistinctPartialProd (e ∘ a) := by
  refine ⟨e.injective.comp ha.injective, fun i j hij ↦ ha.partialProd_injective ?_⟩
  rw [partialProd_comp_mulEquiv, partialProd_comp_mulEquiv] at hij
  exact e.injective hij

@[to_additive AddEquiv.isAddSubsetSequencing_comp]
theorem MulEquiv.isSubsetSequencing_comp (e : G ≃* H) {A : Set G} {n : ℕ} {a : Fin n → G}
    (ha : IsSubsetSequencing A a) : IsSubsetSequencing (e '' A) (e ∘ a) := by
  refine ⟨e.injective.comp ha.injective, ?_, fun i j hij ↦ ha.partialProd_injective ?_,
    fun i hi h0 ↦ ?_⟩
  · rw [Set.range_comp, ha.range_eq]
  · rw [partialProd_comp_mulEquiv, partialProd_comp_mulEquiv] at hij
    exact e.injective hij
  · rw [partialProd_comp_mulEquiv, ← map_one e] at h0
    exact ha.partialProd_ne_one hi (e.injective h0)

@[to_additive AddEquiv.isAddSubsetSequenceable_image]
theorem MulEquiv.isSubsetSequenceable_image (e : G ≃* H) (A : Set G) :
    IsSubsetSequenceable (e '' A) ↔ IsSubsetSequenceable A := by
  refine ⟨fun ⟨n, b, hb⟩ ↦ ⟨n, e.symm ∘ b, ?_⟩,
    fun ⟨n, a, ha⟩ ↦ ⟨n, e ∘ a, e.isSubsetSequencing_comp ha⟩⟩
  have heq : e.symm '' (e '' A) = A := by ext x; simp
  exact heq ▸ e.symm.isSubsetSequencing_comp hb

private lemma partialProd_ofAdd {A : Type*} [AddGroup A] {n : ℕ} (a : Fin n → A) (i : Fin n) :
    partialProd (Multiplicative.ofAdd ∘ a) i = Multiplicative.ofAdd (partialSum a i) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialProd_mk_succ, Function.comp_apply, ih (Nat.lt_of_succ_lt hk), partialSum_mk_succ,
      ofAdd_add]

private lemma isSubsetSequencing_ofAdd_iff {A : Type*} [AddGroup A] (S : Set A) {n : ℕ}
    (a : Fin n → A) :
    IsSubsetSequencing (Multiplicative.ofAdd '' S) (Multiplicative.ofAdd ∘ a) ↔
      IsAddSubsetSequencing S a := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ h.injective (congrArg Multiplicative.ofAdd hij), ?_,
      fun i j hij ↦ ?_, fun i hi h0 ↦ ?_⟩,
    fun h ↦ ⟨Multiplicative.ofAdd.injective.comp h.injective, ?_, fun i j hij ↦ ?_,
      fun i hi h0 ↦ ?_⟩⟩
  · have himg := h.range_eq
    rw [Set.range_comp] at himg
    exact Multiplicative.ofAdd.injective.image_injective himg
  · exact h.partialProd_injective (by simpa only [partialProd_ofAdd] using congrArg _ hij)
  · apply h.partialProd_ne_one hi
    rw [partialProd_ofAdd, h0]
    rfl
  · rw [Set.range_comp, h.range_eq]
  · simp only [partialProd_ofAdd] at hij
    exact h.partialSum_injective (Multiplicative.ofAdd.injective hij)
  · simp only [partialProd_ofAdd] at h0
    exact h.partialSum_ne_zero hi (Multiplicative.ofAdd.injective h0)

/-- `Multiplicative.ofAdd '' S` is subset-sequenceable iff `S` is additively sequenceable. -/
theorem isSubsetSequenceable_multiplicative_iff {A : Type*} [AddGroup A] (S : Set A) :
    IsSubsetSequenceable (Multiplicative.ofAdd '' S) ↔ IsAddSubsetSequenceable S := by
  constructor
  · rintro ⟨n, b, hb⟩
    refine ⟨n, Multiplicative.toAdd ∘ b, ?_⟩
    have hb' : Multiplicative.ofAdd ∘ (Multiplicative.toAdd ∘ b) = b := rfl
    exact (isSubsetSequencing_ofAdd_iff S (Multiplicative.toAdd ∘ b)).mp (hb' ▸ hb)
  · rintro ⟨n, a, ha⟩
    exact ⟨n, Multiplicative.ofAdd ∘ a, (isSubsetSequencing_ofAdd_iff S a).mpr ha⟩

end SubsetDefs

/-! ### 2. Interval Characterization and Base Cases -/

section IntervalAndBase

@[to_additive]
private lemma partialProd_eq_prod_Icc {G : Type*} [CommGroup G] {n : ℕ} (a : Fin n → G)
    (j : Fin n) :
    partialProd a j = ∏ l ∈ Finset.Icc (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin n) j, a l := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
    have hsingleton : Finset.Icc (⟨0, hk⟩ : Fin n) ⟨0, hk⟩ = {⟨0, hk⟩} := by
      ext l; simp [Fin.ext_iff]
    rw [partialProd_mk_zero, hsingleton, Finset.prod_singleton]
  | succ k ih =>
    have hsplit : Finset.Icc (⟨0, Nat.zero_lt_of_lt hk⟩ : Fin n) ⟨k + 1, hk⟩ =
        insert ⟨k + 1, hk⟩
          (Finset.Icc (⟨0, Nat.zero_lt_of_lt hk⟩ : Fin n) ⟨k, Nat.lt_of_succ_lt hk⟩) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have hnotmem : (⟨k + 1, hk⟩ : Fin n) ∉
        Finset.Icc (⟨0, Nat.zero_lt_of_lt hk⟩ : Fin n) ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      simp [Fin.le_def]
    rw [partialProd_mk_succ, ih (Nat.lt_of_succ_lt hk), hsplit,
      Finset.prod_insert hnotmem, mul_comm]

@[to_additive]
private lemma partialProd_pred_mul_Icc {G : Type*} [CommGroup G] {n : ℕ} (a : Fin n → G)
    {i j : Fin n} (hi : 0 < i.val) (hij : i ≤ j) :
    partialProd a ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ *
        (∏ l ∈ Finset.Icc i j, a l) = partialProd a j := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [partialProd_eq_prod_Icc, partialProd_eq_prod_Icc]
  have hunion : Finset.Icc (⟨0, hn⟩ : Fin n)
        ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ∪
      Finset.Icc i j = Finset.Icc (⟨0, hn⟩ : Fin n) j := by
    ext l
    simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def]
    have hle : i.val ≤ j.val := hij
    omega
  have hdisj : Disjoint
      (Finset.Icc (⟨0, hn⟩ : Fin n) ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
      (Finset.Icc i j) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_Icc, Fin.le_def] at hl1 hl2
    omega
  rw [← hunion, Finset.prod_union hdisj]

/-- In a commutative group `G`, `a : Fin n → G` has pairwise distinct partial products and
`partialProd a i ≠ 1` for `i.1 + 1 < n` iff every proper subinterval `[i, j]` (`i ≤ j`,
`(i.1, j.1) ≠ (0, n - 1)`) has product `≠ 1`. -/
@[to_additive isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero
  /-- In an additive commutative group `G`, `a : Fin n → G` has pairwise distinct partial sums and
  `partialSum a i ≠ 0` for `i.1 + 1 < n` iff every proper subinterval `[i, j]` (`i ≤ j`,
  `(i.1, j.1) ≠ (0, n - 1)`) has sum `≠ 0`. -/]
theorem isSubsetSequencing_iff_forall_subinterval_prod_ne_one {G : Type*} [CommGroup G]
    {n : ℕ} (a : Fin n → G) :
    (Function.Injective (partialProd a) ∧ ∀ i : Fin n, i.val + 1 < n → partialProd a i ≠ 1) ↔
      ∀ i j : Fin n, i ≤ j → ¬(i.val = 0 ∧ j.val + 1 = n) → ∏ l ∈ Finset.Icc i j, a l ≠ 1 := by
  constructor
  · rintro ⟨hinj, hne⟩ i j hij hnot hprod
    by_cases hi0 : i.val = 0
    · have hjlt : j.val + 1 < n := by
        have := j.isLt
        omega
      have hi_eq : i = ⟨0, Nat.zero_lt_of_lt j.isLt⟩ := Fin.ext hi0
      apply hne j hjlt
      rw [partialProd_eq_prod_Icc, ← hi_eq, hprod]
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hmul := partialProd_pred_mul_Icc a hipos hij
      rw [hprod, mul_one] at hmul
      have heq := hinj hmul
      have h1 : i.val - 1 = j.val := congrArg Fin.val heq
      have h2 : i.val ≤ j.val := hij
      omega
  · intro hsub
    refine ⟨fun i' j hij ↦ ?_, fun j hj ↦ ?_⟩
    · wlog hle : i' ≤ j
      · exact (this a hsub j i' hij.symm (le_of_not_ge hle)).symm
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exfalso
        let i : Fin n := ⟨i'.val + 1, lt_of_le_of_lt hlt j.isLt⟩
        have hipos : 0 < i.val := Nat.succ_pos i'.val
        have hij_le : i ≤ j := hlt
        have hnot : ¬(i.val = 0 ∧ j.val + 1 = n) := by simp [i]
        apply hsub i j hij_le hnot
        have hmul := partialProd_pred_mul_Icc a hipos hij_le
        have hpred : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) = i' :=
          Fin.ext rfl
        rw [hpred, hij] at hmul
        exact mul_left_cancel (by rw [hmul, mul_one])
    · have hi0 : (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin n) ≤ j := Fin.le_def.mpr (Nat.zero_le j.val)
      have hnot : ¬((⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin n).val = 0 ∧ j.val + 1 = n) := by omega
      rw [partialProd_eq_prod_Icc]
      exact hsub ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j hi0 hnot

section BaseCases

variable {G : Type*} [Group G]

/-- The empty set `∅ : Set G` is subset-sequenceable. -/
@[to_additive isAddSubsetSequenceable_empty /-- The empty set `∅ : Set G` is additively
subset-sequenceable. -/]
theorem isSubsetSequenceable_empty : IsSubsetSequenceable (∅ : Set G) :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by ext x; simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Any singleton `{x} : Set G` is subset-sequenceable. -/
@[to_additive isAddSubsetSequenceable_singleton /-- Any singleton `{x} : Set G` is additively
subset-sequenceable. -/]
theorem isSubsetSequenceable_singleton (x : G) : IsSubsetSequenceable ({x} : Set G) := by
  refine ⟨1, fun _ ↦ x, fun i j _ ↦ Subsingleton.elim i j, by ext y; simp,
    fun i j _ ↦ Subsingleton.elim i j, fun i hi ↦ ?_⟩
  omega

/-- Any two-element subset `{x, y} ⊆ G \ {1}` is subset-sequenceable. -/
@[to_additive isAddSubsetSequenceable_pair /-- Any two-element subset `{x, y} ⊆ G \ {0}` is
additively subset-sequenceable. -/]
theorem isSubsetSequenceable_pair {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    IsSubsetSequenceable ({x, y} : Set G) := by
  refine ⟨2, ![x, y], fun i j hij ↦ ?_, ?_, fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (left_eq_mul.mp hij) hy
    · exact absurd (mul_eq_left.mp hij) hy
    · rfl
  · have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    simpa [partialProd_zero] using hx

/-- Sharpness of zero-exclusion: for `a ≠ 0`, `{0, a} : Set G` is not additively sequenceable. -/
theorem not_isAddSubsetSequenceable_pair_zero {G : Type*} [AddGroup G] {a : G} (ha : a ≠ 0) :
    ¬ IsAddSubsetSequenceable ({(0 : G), a} : Set G) := by
  rintro ⟨n, f, hfinj, hfrng, hp_inj, hp_ne⟩
  have hn : n = 2 := by
    have hcard : n = ({(0 : G), a} : Set G).ncard := by
      rw [← hfrng, Set.ncard_range_of_injective hfinj, Nat.card_fin]
    rw [Set.ncard_pair ha.symm] at hcard
    exact hcard
  subst hn
  have hmem0 : (0 : G) ∈ Set.range f := hfrng ▸ Set.mem_insert 0 {a}
  rcases hmem0 with ⟨i, hi⟩
  fin_cases i
  · exact hp_ne 0 (by decide) (by simpa [partialSum_zero] using hi)
  · have heq : partialSum f ⟨0, by decide⟩ = partialSum f ⟨1, by decide⟩ := by
      rw [partialSum_mk_zero f (by decide), partialSum_mk_succ f (by decide)]
      change f 0 = f 0 + f ⟨1, by decide⟩
      rw [hi, add_zero]
    exact absurd (hp_inj heq) (by decide)

end BaseCases

end IntervalAndBase

/-! ### 3. Bridges from Sequenceable and R-Sequenceable Groups -/

section GroupBridges

/-- The tail `i ↦ consecutiveQuotient g i.succ` of any group sequencing `g : Fin (m + 1) → G`
is a subset sequencing of `G \ {1}`. -/
@[to_additive IsAddSequencing.isAddSubsetSequencing_tail
  /-- The tail `i ↦ addConsecutiveDiff g i.succ` of any additive group sequencing
  `g : Fin (m + 1) → G` is an additive subset sequencing of `G \ {0}`. -/]
theorem IsSequencing.isSubsetSequencing_tail {G : Type*} [Group G] {m : ℕ}
    {g : Fin (m + 1) → G} (hg : IsSequencing g) :
    IsSubsetSequencing {x : G | x ≠ 1} (fun i : Fin m ↦ consecutiveQuotient g i.succ) := by
  let a : Fin m → G := fun i ↦ consecutiveQuotient g i.succ
  have hpart : ∀ i : Fin m, partialProd a i = g i.succ := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      rw [partialProd_mk_zero]
      change consecutiveQuotient g ⟨1, Nat.succ_lt_succ hk⟩ = g ⟨1, Nat.succ_lt_succ hk⟩
      rw [consecutiveQuotient_mk_succ, show (⟨0, Nat.lt_of_succ_lt (Nat.succ_lt_succ hk)⟩ :
        Fin (m + 1)) = ⟨0, hg.pos⟩ from rfl, hg.apply_zero, inv_one, one_mul]
    | succ k ih =>
      rw [partialProd_mk_succ, ih (Nat.lt_of_succ_lt hk)]
      change g ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_succ_lt hk)⟩ *
        consecutiveQuotient g ⟨k + 2, Nat.succ_lt_succ hk⟩ =
        g ⟨k + 2, Nat.succ_lt_succ hk⟩
      rw [consecutiveQuotient_mk_succ, mul_inv_cancel_left]
  refine ⟨fun i j hij ↦ Fin.succ_injective m (hg.consecutiveQuotient_bijective.1 hij), ?_,
    fun i j hij ↦ ?_, fun i _ h1 ↦ ?_⟩
  · ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, ne_eq]
    constructor
    · rintro ⟨i, rfl⟩ h1
      have h0 : consecutiveQuotient g ⟨0, hg.pos⟩ = 1 := consecutiveQuotient_mk_zero g hg.pos
      have heq := hg.consecutiveQuotient_bijective.1 (h1.trans h0.symm)
      exact Fin.succ_ne_zero i heq
    · intro hx
      obtain ⟨j, hj⟩ := hg.consecutiveQuotient_bijective.2 x
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · exfalso
        apply hx
        rw [← hj]
        exact consecutiveQuotient_mk_zero g hg.pos
      · exact ⟨i, hj⟩
  · rw [hpart, hpart] at hij
    exact Fin.succ_injective m (hg.bijective.1 hij)
  · rw [hpart] at h1
    have heq := hg.bijective.1 (h1.trans hg.apply_zero.symm)
    exact Fin.succ_ne_zero i heq

/-- If a group `G` is sequenceable, then `{x : G | x ≠ 1}` is subset-sequenceable. -/
@[to_additive IsAddSequenceable.isAddSubsetSequenceable_compl_zero
  /-- If an additive group `G` is additively sequenceable, then `{x : G | x ≠ 0}` is additively
  subset-sequenceable. -/]
theorem IsSequenceable.isSubsetSequenceable_compl_one {G : Type*} [Group G]
    (hG : IsSequenceable G) : IsSubsetSequenceable {x : G | x ≠ 1} := by
  obtain ⟨n, g, hg⟩ := hG
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.pos.ne'
  exact ⟨m, _, hg.isSubsetSequencing_tail⟩

/-- If `g : Fin m → G` is an R-sequencing of `G`, then `rConsecutiveQuotient g` is a subset
sequencing of `{x : G | x ≠ 1}`. -/
@[to_additive IsAddRSequencing.isAddSubsetSequencing_addRConsecutiveDiff
  /-- If `g : Fin m → G` is an additive R-sequencing of `G`, then `addRConsecutiveDiff g` is an
  additive subset sequencing of `{x : G | x ≠ 0}`. -/]
theorem IsRSequencing.isSubsetSequencing_rConsecutiveQuotient {G : Type*} [Group G] {m : ℕ}
    {g : Fin m → G} (hg : IsRSequencing g) :
    IsSubsetSequencing {x : G | x ≠ 1} (rConsecutiveQuotient g) := by
  have hpart : ∀ (k : ℕ) (hk : k < m) (hk1 : k + 1 < m),
      partialProd (rConsecutiveQuotient g) ⟨k, hk⟩ =
        (g ⟨0, Nat.zero_lt_of_lt hk⟩)⁻¹ * g ⟨k + 1, hk1⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk hk1
      rw [partialProd_mk_zero, rConsecutiveQuotient_apply]
      exact congrArg (fun idx ↦ (g ⟨0, Nat.zero_lt_of_lt hk⟩)⁻¹ * g idx)
        (Fin.ext (Nat.mod_eq_of_lt hk1))
    | succ k ih =>
      intro hk hk1
      rw [partialProd_mk_succ, ih (Nat.lt_of_succ_lt hk) hk, rConsecutiveQuotient_apply,
        mul_assoc, mul_inv_cancel_left]
      exact congrArg (fun idx ↦ (g ⟨0, Nat.zero_lt_of_lt hk⟩)⁻¹ * g idx)
        (Fin.ext (Nat.mod_eq_of_lt hk1))
  have hlast : ∀ (hm : 0 < m), partialProd (rConsecutiveQuotient g) ⟨m - 1, Nat.sub_lt hm one_pos⟩ =
      1 := by
    intro hm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm1
    · have hm_eq : m = 1 := hm1.symm
      subst hm_eq
      change partialProd (rConsecutiveQuotient g) ⟨0, one_pos⟩ = 1
      rw [partialProd_mk_zero, rConsecutiveQuotient_apply]
      have hidx : (⟨((⟨0, one_pos⟩ : Fin 1).val + 1) % 1, Nat.mod_lt _ Nat.one_pos⟩ : Fin 1) =
          ⟨0, one_pos⟩ := Subsingleton.elim _ _
      rw [hidx, inv_mul_cancel]
    · have hm_pred : (m - 2) + 1 < m := by omega
      have hprev := hpart (m - 2) (by omega) hm_pred
      have hsub1 : (m - 2) + 1 = m - 1 := by omega
      have hmk : (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m) =
          ⟨(m - 2) + 1, by omega⟩ := Fin.ext hsub1.symm
      rw [hmk, partialProd_mk_succ, hprev, rConsecutiveQuotient_apply, mul_assoc,
        mul_inv_cancel_left]
      have hmod : (⟨((⟨(m - 2) + 1, by omega⟩ : Fin m).val + 1) % m,
          Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := by
        ext
        change ((m - 2) + 1 + 1) % m = 0
        rw [show (m - 2) + 1 + 1 = m by omega, Nat.mod_self]
      rw [hmod, inv_mul_cancel]
  refine ⟨hg.rConsecutiveQuotient_injective, hg.range_rConsecutiveQuotient_eq, ?_, ?_⟩
  · intro ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hij
    by_cases hi : i + 1 < m <;> by_cases hj : j + 1 < m
    · rw [hpart i hi_lt hi, hpart j hj_lt hj] at hij
      have hval : i + 1 = j + 1 := by
        simpa using congrArg Fin.val (hg.injective (mul_left_cancel hij))
      exact Fin.ext (show i = j by omega)
    · have hm : 0 < m := Nat.zero_lt_of_lt hj_lt
      have hj_last : (⟨j, hj_lt⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm one_pos⟩ :=
        Fin.ext (show j = m - 1 by omega)
      rw [hpart i hi_lt hi, hj_last, hlast hm] at hij
      have hgi : g ⟨0, Nat.zero_lt_of_lt hi_lt⟩ = g ⟨i + 1, hi⟩ := inv_mul_eq_one.mp hij
      have h0 : 0 = i + 1 := by simpa using congrArg Fin.val (hg.injective hgi)
      omega
    · have hm : 0 < m := Nat.zero_lt_of_lt hi_lt
      have hi_last : (⟨i, hi_lt⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm one_pos⟩ :=
        Fin.ext (show i = m - 1 by omega)
      rw [hi_last, hlast hm, hpart j hj_lt hj] at hij
      have hgj : g ⟨0, Nat.zero_lt_of_lt hj_lt⟩ = g ⟨j + 1, hj⟩ := inv_mul_eq_one.mp hij.symm
      have h0 : 0 = j + 1 := by simpa using congrArg Fin.val (hg.injective hgj)
      omega
    · exact Fin.ext (show i = j by omega)
  · intro ⟨i, hi_lt⟩ hi h1
    rw [hpart i hi_lt hi] at h1
    have hgi : g ⟨0, Nat.zero_lt_of_lt hi_lt⟩ = g ⟨i + 1, hi⟩ := inv_mul_eq_one.mp h1
    have h0 : 0 = i + 1 := by simpa using congrArg Fin.val (hg.injective hgi)
    omega

/-- If a group `G` is R-sequenceable, then `{x : G | x ≠ 1}` is subset-sequenceable. -/
@[to_additive IsAddRSequenceable.isAddSubsetSequenceable_compl_zero
  /-- If an additive group `G` is additively R-sequenceable, then `{x : G | x ≠ 0}` is additively
  subset-sequenceable. -/]
theorem IsRSequenceable.isSubsetSequenceable_compl_one {G : Type*} [Group G]
    (hG : IsRSequenceable G) : IsSubsetSequenceable {x : G | x ≠ 1} := by
  obtain ⟨m, g, hg⟩ := hG
  exact ⟨m, _, hg.isSubsetSequencing_rConsecutiveQuotient⟩

/-- If a subgroup `H : Subgroup G` is sequenceable or R-sequenceable, then `(H : Set G) \ {1}` is
subset-sequenceable in `G`. -/
@[to_additive AddSubgroup.isAddSubsetSequenceable_sdiff_zero
  /-- If an additive subgroup `H : AddSubgroup G` is additively sequenceable or additively
  R-sequenceable, then `(H : Set G) \ {0}` is additively subset-sequenceable in `G`. -/]
theorem Subgroup.isSubsetSequenceable_sdiff_one {G : Type*} [Group G] (H : Subgroup G)
    (hH : IsSequenceable H ∨ IsRSequenceable H) : IsSubsetSequenceable ((H : Set G) \ {1}) := by
  have hsub : IsSubsetSequenceable {x : H | x ≠ 1} :=
    hH.elim IsSequenceable.isSubsetSequenceable_compl_one
      IsRSequenceable.isSubsetSequenceable_compl_one
  obtain ⟨n, a, ha⟩ := hsub
  refine ⟨n, H.subtype ∘ a, fun i j hij ↦ ha.injective (Subtype.ext hij), ?_,
    fun i j hij ↦ ha.partialProd_injective (Subtype.ext ?_),
    fun i hi h1 ↦ ha.partialProd_ne_one hi (Subtype.ext ?_)⟩
  · ext x
    simp only [Set.mem_range, Function.comp_apply, Subgroup.coe_subtype, Set.mem_sdiff,
      SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(a i).property, fun h1 ↦ ?_⟩
      have hmem : a i ∈ Set.range a := ⟨i, rfl⟩
      rw [ha.range_eq] at hmem
      exact hmem (Subtype.ext h1)
    · rintro ⟨hxH, hx1⟩
      have hmem : (⟨x, hxH⟩ : H) ∈ {y : H | y ≠ 1} := fun h ↦ hx1 (congrArg Subtype.val h)
      rw [← ha.range_eq] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, congrArg Subtype.val hi⟩
  · rw [partialProd_comp_hom H.subtype, partialProd_comp_hom H.subtype] at hij
    exact hij
  · rw [partialProd_comp_hom H.subtype] at h1
    exact h1

end GroupBridges

/-! ### 4. Infinite Even-Cyclic Sequencings and Small-Group Witnesses -/

section EvenCyclicAndWitnesses

/-- Every nonzero even cyclic group `ZMod (2 * k)` (`0 < k`) is additively sequenceable via the
zigzag partial-sum sequence `0, 1, -1, 2, -2, ..., -(k - 1), k`. -/
theorem isAddSequenceable_zmod_two_mul {k : ℕ} (hk : 0 < k) : IsAddSequenceable (ZMod (2 * k)) := by
  have _ : NeZero (2 * k) := ⟨by omega⟩
  let g : Fin (2 * k) → ZMod (2 * k) := fun i ↦
    if i.val % 2 =
        0 then -((i.val / 2 : ℕ) : ZMod (2 * k)) else ((i.val / 2 + 1 : ℕ) : ZMod (2 * k))
  have hg_inj : Function.Injective g := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hij
    by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0
    · simp only [g, hae, hbe, ite_true, neg_inj] at hij
      have hval := congrArg ZMod.val hij
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      have hab : a = b := by omega
      exact Fin.ext hab
    · exfalso
      simp only [g, hae, hbe, ite_true, ite_false] at hij
      have hsum : ((a / 2 + (b / 2 + 1) : ℕ) : ZMod (2 * k)) = 0 := by
        rw [Nat.cast_add]
        exact neg_eq_iff_add_eq_zero.mp hij
      have hval := congrArg ZMod.val hsum
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · exfalso
      simp only [g, hae, hbe, ite_true, ite_false] at hij
      have hsum : ((b / 2 + (a / 2 + 1) : ℕ) : ZMod (2 * k)) = 0 := by
        rw [Nat.cast_add]
        exact neg_eq_iff_add_eq_zero.mp hij.symm
      have hval := congrArg ZMod.val hsum
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · simp only [g, hae, hbe, ite_false] at hij
      have hval := congrArg ZMod.val hij
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      have hab : a = b := by omega
      exact Fin.ext hab
  have hd_val : ∀ (m : ℕ) (hm : m < 2 * k),
      addConsecutiveDiff g ⟨m, hm⟩ =
        if m = 0 then (0 : ZMod (2 * k))
        else if m % 2 = 0 then -((m : ℕ) : ZMod (2 * k))
        else ((m : ℕ) : ZMod (2 * k)) := by
    intro m hm
    rcases m with _ | m
    · rfl
    · rw [addConsecutiveDiff_mk_succ]
      change -g ⟨m, Nat.lt_of_succ_lt hm⟩ + g ⟨m + 1, hm⟩ = _
      by_cases hme : (m + 1) % 2 = 0
      · have hmo : m % 2 ≠ 0 := by omega
        simp only [g, hme, hmo, ite_true, ite_false, Nat.succ_ne_zero]
        have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
        have hm2 : m / 2 + (m / 2 + 1) = m := by omega
        rw [hdiv]
        nth_rw 3 [← hm2]
        push_cast
        ring
      · have hmo : m % 2 = 0 := by omega
        simp only [g, hme, hmo, ite_true, ite_false, neg_neg, Nat.succ_ne_zero]
        have hdiv : (m + 1) / 2 = m / 2 := by omega
        have hm2 : m / 2 + m / 2 = m := by omega
        rw [hdiv]
        nth_rw 3 [← hm2]
        push_cast
        ring
  have hd_inj : Function.Injective (addConsecutiveDiff g) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hij
    rw [hd_val a ha, hd_val b hb] at hij
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · have hab : a = b := by omega
      exact Fin.ext hab
    · exfalso
      simp only [ha0, hb0, ite_true, ite_false] at hij
      split_ifs at hij with hbe
      · have hval := congrArg ZMod.val (neg_eq_zero.mp hij.symm)
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hb] at hval
        exact hb0 hval
      · have hval := congrArg ZMod.val hij.symm
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hb] at hval
        exact hb0 hval
    · exfalso
      simp only [ha0, hb0, ite_true, ite_false] at hij
      split_ifs at hij with hae
      · have hval := congrArg ZMod.val (neg_eq_zero.mp hij)
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt ha] at hval
        exact ha0 hval
      · have hval := congrArg ZMod.val hij
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt ha] at hval
        exact ha0 hval
    · simp only [ha0, hb0, ite_false] at hij
      by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0
      · simp only [hae, hbe, ite_true, neg_inj] at hij
        have hval := congrArg ZMod.val hij
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
        exact Fin.ext hval
      · exfalso
        simp only [hae, hbe, ite_true, ite_false] at hij
        have hsum : ((a + b : ℕ) : ZMod (2 * k)) = 0 := by
          push_cast
          exact neg_eq_iff_add_eq_zero.mp hij
        have hdvd : 2 ∣ a + b :=
          dvd_trans ⟨k, rfl⟩ ((ZMod.natCast_eq_zero_iff (a + b) (2 * k)).mp hsum)
        omega
      · exfalso
        simp only [hae, hbe, ite_true, ite_false] at hij
        have hsum : ((b + a : ℕ) : ZMod (2 * k)) = 0 := by
          push_cast
          exact neg_eq_iff_add_eq_zero.mp hij.symm
        have hdvd : 2 ∣ b + a :=
          dvd_trans ⟨k, rfl⟩ ((ZMod.natCast_eq_zero_iff (b + a) (2 * k)).mp hsum)
        omega
      · simp only [hae, hbe, ite_false] at hij
        have hval := congrArg ZMod.val hij
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
        exact Fin.ext hval
  refine ⟨2 * k, g, by omega, ?_, ?_, ?_⟩
  · simp [g]
  · exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩
  · exact (Fintype.bijective_iff_injective_and_card (addConsecutiveDiff g)).mpr ⟨hd_inj, by simp⟩

/-- `ZMod 5 \ {0}` is additively subset-sequenceable (via an R-sequencing of `ZMod 5`). -/
theorem isAddSubsetSequenceable_zmod_five_compl :
    IsAddSubsetSequenceable {x : ZMod 5 | x ≠ 0} := by
  have hr : IsAddRSequenceable (ZMod 5) := by
    refine ⟨4, ![1, 2, 4, 3], (isAddRSequencing_iff_of_card_eq (by decide) _).mpr
      ⟨by decide, by decide, by decide, by decide⟩⟩
  exact hr.isAddSubsetSequenceable_compl_zero

/-- Graham's subset conjecture holds unconditionally for `ZMod 3`. -/
theorem grahamSubsetConjectureFor_zmod_three :
    ∀ A : Finset (ZMod 3), (0 : ZMod 3) ∉ A → IsAddSubsetSequenceable (A : Set (ZMod 3)) := by
  intro A h0
  have hsub : A ⊆ Finset.univ.erase (0 : ZMod 3) := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hx0 ↦ h0 (hx0 ▸ hx), Finset.mem_univ x⟩
  have hle : A.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
  interval_cases hc : A.card
  · rw [Finset.card_eq_zero.mp hc, Finset.coe_empty]
    exact isAddSubsetSequenceable_empty
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    rw [hx, Finset.coe_singleton]
    exact isAddSubsetSequenceable_singleton x
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    simp only [Finset.coe_insert, Finset.coe_singleton]
    exact isAddSubsetSequenceable_pair (fun hx0 ↦ h0 (hx0 ▸ Finset.mem_insert_self x _))
      (fun hy0 ↦ h0 (hy0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) hxy

end EvenCyclicAndWitnesses

/-! ### 5. Canonical Open Conjectures -/

section OpenConjectures

/-- Per-group statement of the Graham–Alspach subset sequenceability conjecture: every finite
subset `A ⊆ G \ {0}` is additively sequenceable. -/
def GrahamSubsetConjectureFor (G : Type u) [AddCommGroup G] : Prop :=
  ∀ A : Finset G, (0 : G) ∉ A → IsAddSubsetSequenceable (A : Set G)

lemma grahamSubsetConjectureFor_def (G : Type u) [AddCommGroup G] :
    GrahamSubsetConjectureFor G ↔
      ∀ A : Finset G, (0 : G) ∉ A → IsAddSubsetSequenceable (A : Set G) := Iff.rfl

@[simp, grind =]
lemma grahamSubsetConjectureFor_iff (G : Type u) [AddCommGroup G] :
    GrahamSubsetConjectureFor G ↔
      ∀ A : Finset G, (0 : G) ∉ A → IsAddSubsetSequenceable (A : Set G) := Iff.rfl

/-- **Graham–Alspach conjecture** (Graham 1971; Erdős–Graham 1980; Alspach–Liversidge 2020):
for every abelian group `G` and every finite subset `A ⊆ G \ {0}`, `A` is additively sequenceable.
-/
def GrahamSubsetConjecture : Prop :=
  ∀ (G : Type u) [AddCommGroup G], GrahamSubsetConjectureFor G

lemma grahamSubsetConjecture_def :
    GrahamSubsetConjecture.{u} ↔
      ∀ (G : Type u) [AddCommGroup G], GrahamSubsetConjectureFor G := Iff.rfl

@[simp, grind =]
lemma grahamSubsetConjecture_iff :
    GrahamSubsetConjecture.{u} ↔
      ∀ (G : Type u) [AddCommGroup G], GrahamSubsetConjectureFor G := Iff.rfl

/-- **Graham's prime cyclic conjecture** (Graham 1971): for every prime `p`, every subset
`A ⊆ ZMod p \ {0}` is additively sequenceable. -/
def GrahamPrimeSubsetConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], GrahamSubsetConjectureFor (ZMod p)

lemma grahamPrimeSubsetConjecture_def :
    GrahamPrimeSubsetConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], GrahamSubsetConjectureFor (ZMod p) := Iff.rfl

@[simp, grind =]
lemma grahamPrimeSubsetConjecture_iff :
    GrahamPrimeSubsetConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], GrahamSubsetConjectureFor (ZMod p) := Iff.rfl

/-- Per-group statement of the Costa–Morini–Pasotti–Pellegrini (CMPP) conjecture: every finite
zero-sum subset `A ⊆ G \ {0}` containing no inverse pair `{x, -x}` is additively sequenceable. -/
def CmppConjectureFor (G : Type u) [AddCommGroup G] : Prop :=
  ∀ A : Finset G, (0 : G) ∉ A → ∑ x ∈ A, x = 0 → (∀ x : G, ¬(x ∈ A ∧ -x ∈ A)) →
    IsAddSubsetSequenceable (A : Set G)

lemma cmppConjectureFor_def (G : Type u) [AddCommGroup G] :
    CmppConjectureFor G ↔
      ∀ A : Finset G, (0 : G) ∉ A → ∑ x ∈ A, x = 0 → (∀ x : G, ¬(x ∈ A ∧ -x ∈ A)) →
        IsAddSubsetSequenceable (A : Set G) := Iff.rfl

@[simp, grind =]
lemma cmppConjectureFor_iff (G : Type u) [AddCommGroup G] :
    CmppConjectureFor G ↔
      ∀ A : Finset G, (0 : G) ∉ A → ∑ x ∈ A, x = 0 → (∀ x : G, ¬(x ∈ A ∧ -x ∈ A)) →
        IsAddSubsetSequenceable (A : Set G) := Iff.rfl

/-- **CMPP conjecture** (Costa–Morini–Pasotti–Pellegrini 2018): for every abelian group `G`,
every finite zero-sum subset `A ⊆ G \ {0}` containing no inverse pair `{x, -x}` is additively
sequenceable. -/
def CmppConjecture : Prop :=
  ∀ (G : Type u) [AddCommGroup G], CmppConjectureFor G

lemma cmppConjecture_def :
    CmppConjecture.{u} ↔ ∀ (G : Type u) [AddCommGroup G], CmppConjectureFor G := Iff.rfl

@[simp, grind =]
lemma cmppConjecture_iff :
    CmppConjecture.{u} ↔ ∀ (G : Type u) [AddCommGroup G], CmppConjectureFor G := Iff.rfl

end OpenConjectures
