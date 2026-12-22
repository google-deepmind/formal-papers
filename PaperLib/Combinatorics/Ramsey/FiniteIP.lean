module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Set Families, the Ramsey Property, Finite Unions Ramsey, and Finite IP-Sets

This module develops general Ramsey set-family duality, the Finite Unions Ramsey theorem via
Hales--Jewett, and the Ramsey property of the family of sets containing arbitrarily long finite
IP-sets in `ℤ` (`[HSY16, Lemma 8.1.6]`):

1. **General set families and dual filters (`SetFamily`)**: Upward-closed families
   (`SetFamily.IsUpward`), proper families (`SetFamily.IsProper`), the dual family
   (`SetFamily.dual`), the Ramsey (partition-regularity) property (`SetFamily.HasRamseyProperty`),
   finite-union splitting (`SetFamily.HasRamseyProperty.biUnion_finset`), the dual-filter
   equivalence (`SetFamily.isFilter_dual_iff_hasRamseyProperty`), and the canonical dual filter
   (`SetFamily.dualFilter`).
2. **Finite Unions Ramsey theorem (`Combinatorics.exists_finiteUnions_ramsey`)**: Pure-proof under
   standard Lean axioms
   by strong induction on the sum of target counts using
   `Combinatorics.Line.exists_mono_in_high_dimension`.
3. **Finite IP-sets in `ℤ` and `[HSY16, Lemma 8.1.6]`**: Nonzero subset-sum sets
   (`Combinatorics.finiteIPSet`), the family of sets containing arbitrarily large finite IP-sets
   (`Combinatorics.finiteIPFamily`), greedy extraction of subsets with injective subset sums
   (`Finset.exists_subset_injective_sum_int`), the Ramsey property of `Combinatorics.finiteIPFamily`
   (`Combinatorics.hasRamseyProperty_finiteIPFamily_int`), and its proper dual filter
   (`Combinatorics.finiteIPDualFilter`).
4. **Nontrivial positive and negative sharpness witnesses**: Separation of `finiteIPFamily` and
   `finiteIPDualFilter` via positive integers, negative integers, cofinite sets, and even/odd
   integers.

## Main declarations

- `SetFamily.IsUpward`, `SetFamily.IsProper`, `SetFamily.dual`, `SetFamily.HasRamseyProperty`,
  `SetFamily.isFilter_dual_iff_hasRamseyProperty`, `SetFamily.dualFilter`,
  `SetFamily.neBot_dualFilter`: general set-family duality and Ramsey-to-filter bridge.
- `Combinatorics.exists_finiteUnions_ramsey`: multicolor Finite Unions Ramsey theorem.
- `Combinatorics.finiteIPSet`, `Combinatorics.finiteIPFamily`,
  `Finset.exists_subset_injective_sum_int`, `Combinatorics.hasRamseyProperty_finiteIPFamily_int`,
  `Combinatorics.biUnion_mem_finiteIPFamily_finset`, `Combinatorics.finiteIPDualFilter`,
  `Combinatorics.finiteIPDualFilter_neBot`: finite IP-sets in `ℤ`, `[HSY16, Lemma 8.1.6]`, and the
  dual filter.
- `Combinatorics.pos_mem_finiteIPFamily`, `Combinatorics.compl_finite_mem_finiteIPDualFilter`,
  `Combinatorics.even_mem_finiteIPFamily`, `Combinatorics.odd_notMem_finiteIPFamily`,
  `Combinatorics.exists_mem_finiteIPFamily_notMem_finiteIPDualFilter`: positive and negative
  sharpness witnesses.

## References

* Jiahao Qiu, *Polynomial orbits in totally minimal systems*, arXiv:2202.08782 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. General set families, duals, and the Ramsey property -/

namespace SetFamily

section Basic

variable {α : Type*}

/-- A family of sets `ℱ : Set (Set α)` is *upward closed* if every superset of a member of `ℱ`
belongs to `ℱ`. -/
def IsUpward (ℱ : Set (Set α)) : Prop :=
  ∀ ⦃A B : Set α⦄, A ⊆ B → A ∈ ℱ → B ∈ ℱ

/-- Definitional equality for `SetFamily.IsUpward`. -/
theorem isUpward_def (ℱ : Set (Set α)) :
    IsUpward ℱ = (∀ ⦃A B : Set α⦄, A ⊆ B → A ∈ ℱ → B ∈ ℱ) := rfl

/-- Unfolding equivalence for `SetFamily.IsUpward`. -/
@[simp, grind =] theorem isUpward_iff {ℱ : Set (Set α)} :
    IsUpward ℱ ↔ ∀ ⦃A B : Set α⦄, A ⊆ B → A ∈ ℱ → B ∈ ℱ := Iff.rfl

/-- Upward-closed families are closed under taking supersets. -/
theorem IsUpward.mono {ℱ : Set (Set α)} (hU : IsUpward ℱ) {A B : Set α}
    (hAB : A ⊆ B) (hA : A ∈ ℱ) : B ∈ ℱ :=
  hU hAB hA

/-- A family of sets `ℱ : Set (Set α)` is *proper* if `Set.univ ∈ ℱ` and `∅ ∉ ℱ`. -/
def IsProper (ℱ : Set (Set α)) : Prop :=
  Set.univ ∈ ℱ ∧ ∅ ∉ ℱ

/-- Definitional equality for `SetFamily.IsProper`. -/
theorem isProper_def (ℱ : Set (Set α)) :
    IsProper ℱ = (Set.univ ∈ ℱ ∧ ∅ ∉ ℱ) := rfl

/-- Unfolding equivalence for `SetFamily.IsProper`. -/
@[simp, grind =] theorem isProper_iff {ℱ : Set (Set α)} :
    IsProper ℱ ↔ Set.univ ∈ ℱ ∧ ∅ ∉ ℱ := Iff.rfl

/-- An upward-closed family is proper if and only if it is nonempty and not the entire power set. -/
theorem isProper_iff_nonempty_ne_univ_of_isUpward {ℱ : Set (Set α)} (hU : IsUpward ℱ) :
    IsProper ℱ ↔ ℱ.Nonempty ∧ ℱ ≠ Set.univ := by
  constructor
  · rintro ⟨huniv, hempty⟩
    exact ⟨⟨Set.univ, huniv⟩, fun h ↦ hempty (h ▸ Set.mem_univ ∅)⟩
  · rintro ⟨⟨A, hA⟩, hne⟩
    refine ⟨hU (Set.subset_univ A) hA, fun hempty ↦ hne ?_⟩
    exact Set.eq_univ_iff_forall.mpr fun B ↦ hU (Set.empty_subset B) hempty

/-- The *dual family* `ℱ*` of `ℱ : Set (Set α)` consists of all sets intersecting every member
of `ℱ`. -/
def dual (ℱ : Set (Set α)) : Set (Set α) :=
  {A : Set α | ∀ B ∈ ℱ, (A ∩ B).Nonempty}

/-- Definitional equality for `SetFamily.dual`. -/
theorem dual_def (ℱ : Set (Set α)) :
    dual ℱ = {A : Set α | ∀ B ∈ ℱ, (A ∩ B).Nonempty} := rfl

/-- Membership characterization for `SetFamily.dual`. -/
@[simp, grind =] theorem mem_dual_iff {ℱ : Set (Set α)} {A : Set α} :
    A ∈ dual ℱ ↔ ∀ B ∈ ℱ, (A ∩ B).Nonempty := Iff.rfl

/-- For an upward-closed family `ℱ`, `A ∈ dual ℱ` if and only if `Aᶜ ∉ ℱ`. -/
theorem mem_dual_iff_compl_notMem {ℱ : Set (Set α)} (hU : IsUpward ℱ) {A : Set α} :
    A ∈ dual ℱ ↔ Aᶜ ∉ ℱ := by
  constructor
  · intro hA hAc
    obtain ⟨x, hxA, hxAc⟩ := hA Aᶜ hAc
    exact hxAc hxA
  · intro hAc B hB
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : B ⊆ Aᶜ := Set.subset_compl_iff_disjoint_left.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hempty)
    exact hAc (hU hsub hB)

/-- The dual of any set family is upward closed. -/
theorem isUpward_dual (ℱ : Set (Set α)) : IsUpward (dual ℱ) := by
  intro A B hAB hA C hC
  exact (hA C hC).mono (Set.inter_subset_inter_left C hAB)

/-- The dual of a proper set family is proper. -/
theorem isProper_dual {ℱ : Set (Set α)} (hP : IsProper ℱ) : IsProper (dual ℱ) := by
  refine ⟨fun B hB ↦ ?_, fun hempty ↦ ?_⟩
  · rw [Set.univ_inter]
    exact Set.ne_empty_iff_nonempty.mp fun h ↦ hP.2 (h ▸ hB)
  · obtain ⟨x, hx, _⟩ := hempty Set.univ hP.1
    exact Set.notMem_empty x hx

/-- Taking the dual twice recovers any upward-closed set family. -/
theorem dual_dual_of_isUpward {ℱ : Set (Set α)} (hU : IsUpward ℱ) : dual (dual ℱ) = ℱ := by
  ext A
  rw [mem_dual_iff_compl_notMem (isUpward_dual ℱ), mem_dual_iff_compl_notMem hU]
  simp

/-- A family of sets `ℱ : Set (Set α)` has the *Ramsey property* (partition regularity) if
whenever `A ∪ B ∈ ℱ`, at least one of `A` or `B` lies in `ℱ`. -/
def HasRamseyProperty (ℱ : Set (Set α)) : Prop :=
  ∀ ⦃A B : Set α⦄, A ∪ B ∈ ℱ → A ∈ ℱ ∨ B ∈ ℱ

/-- Definitional equality for `SetFamily.HasRamseyProperty`. -/
theorem hasRamseyProperty_def (ℱ : Set (Set α)) :
    HasRamseyProperty ℱ = (∀ ⦃A B : Set α⦄, A ∪ B ∈ ℱ → A ∈ ℱ ∨ B ∈ ℱ) := rfl

/-- Unfolding equivalence for `SetFamily.HasRamseyProperty`. -/
@[simp, grind =] theorem hasRamseyProperty_iff {ℱ : Set (Set α)} :
    HasRamseyProperty ℱ ↔ ∀ ⦃A B : Set α⦄, A ∪ B ∈ ℱ → A ∈ ℱ ∨ B ∈ ℱ := Iff.rfl

/-- Finite-union splitting for families with the Ramsey property not containing `∅`: if a finite
indexed union belongs to `ℱ`, then some term belongs to `ℱ`. -/
theorem HasRamseyProperty.biUnion_finset {ι : Type*} {ℱ : Set (Set α)}
    (hR : HasRamseyProperty ℱ) (h0 : ∅ ∉ ℱ) {s : Finset ι} {f : ι → Set α}
    (hs : (⋃ i ∈ s, f i) ∈ ℱ) : ∃ i ∈ s, f i ∈ ℱ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hs
    exact absurd hs h0
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at hs
    rcases hR hs with hfa | hrest
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hrest
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- For an upward-closed family `ℱ`, `dual ℱ` is closed under binary intersections if and only if
`ℱ` has the Ramsey property. -/
theorem isFilter_dual_iff_hasRamseyProperty {ℱ : Set (Set α)} (hU : IsUpward ℱ) :
    (∀ ⦃A B : Set α⦄, A ∈ dual ℱ → B ∈ dual ℱ → A ∩ B ∈ dual ℱ) ↔ HasRamseyProperty ℱ := by
  simp only [mem_dual_iff_compl_notMem hU, Set.compl_inter, hasRamseyProperty_iff]
  constructor
  · intro h A B hAB
    by_contra! hnot
    have hA : Aᶜᶜ ∉ ℱ := fun hmem ↦ hnot.1 (by simpa using hmem)
    have hB : Bᶜᶜ ∉ ℱ := fun hmem ↦ hnot.2 (by simpa using hmem)
    have hU' := h hA hB
    simp only [compl_compl] at hU'
    exact hU' hAB
  · intro h A B hA hB hAB
    rcases h hAB with hAc | hBc
    · exact hA hAc
    · exact hB hBc

/-- The canonical filter `dualFilter ℱ` on `α` associated to an upward-closed, proper family `ℱ`
with the Ramsey property. -/
def dualFilter (ℱ : Set (Set α)) (hU : IsUpward ℱ) (hP : IsProper ℱ)
    (hR : HasRamseyProperty ℱ) : Filter α where
  sets := dual ℱ
  univ_sets := (isProper_dual hP).1
  sets_of_superset hA hAB := isUpward_dual ℱ hAB hA
  inter_sets hA hB := (isFilter_dual_iff_hasRamseyProperty hU).mpr hR hA hB

/-- Membership characterization for `SetFamily.dualFilter`. -/
@[simp, grind =] theorem mem_dualFilter_iff {ℱ : Set (Set α)} {hU : IsUpward ℱ}
    {hP : IsProper ℱ} {hR : HasRamseyProperty ℱ} {A : Set α} :
    A ∈ dualFilter ℱ hU hP hR ↔ A ∈ dual ℱ := Iff.rfl

/-- The dual filter of an upward-closed, proper Ramsey family is non-trivial (`NeBot`). -/
theorem neBot_dualFilter {ℱ : Set (Set α)} (hU : IsUpward ℱ) (hP : IsProper ℱ)
    (hR : HasRamseyProperty ℱ) : (dualFilter ℱ hU hP hR).NeBot :=
  ⟨fun hbot ↦ (isProper_dual hP).2 (Filter.empty_mem_iff_bot.mpr hbot)⟩

end Basic

end SetFamily

/-! ### 2. The Finite Unions Ramsey Theorem -/

namespace Combinatorics

private lemma exists_finiteUnions_ramsey_aux (r : ℕ) :
    ∀ S : ℕ, ∀ k : Fin r → ℕ, (∑ i : Fin r, k i) = S →
      ∃ N : ℕ, ∀ c : Finset (Fin N) → Fin r,
        ∃ i : Fin r, ∃ D : Fin (k i) → Finset (Fin N),
          (∀ j, (D j).Nonempty) ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂)) ∧
          ∀ s : Finset (Fin (k i)), s.Nonempty → c (s.biUnion D) = i := by
  classical
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro k hkS
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨0, fun c ↦ Fin.elim0 (c ∅)⟩
    · by_cases hzero : ∃ i₀ : Fin r, k i₀ = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        refine ⟨0, fun _ ↦ ⟨i₀, ?_⟩⟩
        rw [hi₀]
        refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, ?_, ?_⟩
        · intro j₁ j₂ _
          exact Fin.elim0 j₁
        · intro s hs
          obtain ⟨j, _⟩ := hs
          exact Fin.elim0 j
      · push Not at hzero
        have hk_pos : ∀ i : Fin r, 0 < k i := fun i ↦ Nat.pos_of_ne_zero (hzero i)
        have hlt : ∀ i₀ : Fin r, (∑ i : Fin r, Function.update k i₀ (k i₀ - 1) i) < S := by
          intro i₀
          have hsum_upd : (∑ i : Fin r, Function.update k i₀ (k i₀ - 1) i) + k i₀ =
              (∑ i : Fin r, k i) + (k i₀ - 1) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ k (Finset.mem_univ i₀)]
            have herase : ∑ i ∈ Finset.univ.erase i₀, Function.update k i₀ (k i₀ - 1) i =
                ∑ i ∈ Finset.univ.erase i₀, k i :=
              Finset.sum_congr rfl fun i hi ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hi) _ k
            rw [Function.update_self, herase]
            omega
          have := hk_pos i₀
          omega
        choose N_rec hN_rec using fun i₀ : Fin r ↦
          ih (∑ i : Fin r, Function.update k i₀ (k i₀ - 1) i) (hlt i₀)
            (Function.update k i₀ (k i₀ - 1)) rfl
        let M : ℕ := Finset.univ.sup N_rec
        have hN_le : ∀ i₀ : Fin r, N_rec i₀ ≤ M := fun i₀ ↦
          Finset.le_sup (Finset.mem_univ i₀)
        obtain ⟨ι, hfin, hHJ⟩ :=
          Combinatorics.Line.exists_mono_in_high_dimension (Finset (Fin (M + 1))) (Fin r)
        let e : ι × Fin (M + 1) ≃ Fin (Fintype.card (ι × Fin (M + 1))) :=
          Fintype.equivFin (ι × Fin (M + 1))
        refine ⟨Fintype.card (ι × Fin (M + 1)), fun c ↦ ?_⟩
        let toFinset : (ι → Finset (Fin (M + 1))) → Finset (Fin (Fintype.card (ι × Fin (M + 1)))) :=
          fun w ↦ (Finset.univ.filter fun p : ι × Fin (M + 1) ↦ p.2 ∈ w p.1).map e.toEmbedding
        obtain ⟨L, i₀, hL⟩ := hHJ (fun w ↦ c (toFinset w))
        let I : Finset ι := Finset.univ.filter fun u : ι ↦ L.idxFun u = none
        have hI_ne : I.Nonempty := by
          obtain ⟨u, hu⟩ := L.proper
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
        let A₀ : Finset (ι × Fin (M + 1)) :=
          Finset.univ.filter fun p : ι × Fin (M + 1) ↦ p.1 ∉ I ∧ p.2 ∈ L ∅ p.1
        let toFinset_eq_union : ∀ X : Finset (Fin (M + 1)),
            toFinset (L X) = (A₀ ∪ (I ×ˢ X)).map e.toEmbedding := by
          intro X
          rw [Finset.map_union]
          change (Finset.univ.filter fun p : ι × Fin (M + 1) ↦ p.2 ∈ L X p.1).map e.toEmbedding =
            A₀.map e.toEmbedding ∪ (I ×ˢ X).map e.toEmbedding
          rw [← Finset.map_union]
          congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_product, A₀, I]
          by_cases hu : L.idxFun p.1 = none
          · simp only [hu, not_true_eq_false, false_and, true_and, false_or]
            rw [Combinatorics.Line.apply_none L X p.1 hu]
          · obtain ⟨w₀, hw₀⟩ := Option.ne_none_iff_exists'.mp hu
            simp only [hu, not_false_eq_true, true_and, false_and, or_false]
            rw [Combinatorics.Line.apply_some hw₀, Combinatorics.Line.apply_some hw₀]
        let B₀ : Finset (Fin (Fintype.card (ι × Fin (M + 1)))) := (A₀ ∪ I ×ˢ {0}).map e.toEmbedding
        have hB₀_ne : B₀.Nonempty := by
          obtain ⟨u, hu⟩ := hI_ne
          exact ⟨e (u, 0), Finset.mem_map.mpr
            ⟨(u, 0), Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨hu, Finset.mem_singleton_self 0⟩), rfl⟩⟩
        let E : Fin M → Finset (Fin (Fintype.card (ι × Fin (M + 1)))) :=
          fun j ↦ (I ×ˢ {j.succ}).map e.toEmbedding
        have hE_ne : ∀ j : Fin M, (E j).Nonempty := by
          intro j
          obtain ⟨u, hu⟩ := hI_ne
          exact ⟨e (u, j.succ), Finset.mem_map.mpr
            ⟨(u, j.succ), Finset.mem_product.mpr ⟨hu, Finset.mem_singleton_self j.succ⟩, rfl⟩⟩
        have hB₀_disj_E : ∀ j : Fin M, Disjoint B₀ (E j) := by
          intro j
          rw [Finset.disjoint_map]
          refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
          · rw [Finset.disjoint_left]
            intro p hpA hpE
            simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
            simp only [Finset.mem_product, Finset.mem_singleton] at hpE
            exact hpA.1 hpE.1
          · rw [Finset.disjoint_left]
            intro p hp0 hpE
            simp only [Finset.mem_product, Finset.mem_singleton] at hp0 hpE
            exact Fin.succ_ne_zero j (hpE.2.symm.trans hp0.2)
        have hE_disj : Pairwise fun j₁ j₂ : Fin M ↦ Disjoint (E j₁) (E j₂) := by
          intro j₁ j₂ hne
          rw [Finset.disjoint_map, Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_product, Finset.mem_singleton] at hp1 hp2
          exact hne (Fin.succ_injective M (hp1.2.symm.trans hp2.2))
        have hc_union : ∀ J : Finset (Fin M), c (B₀ ∪ J.biUnion E) = i₀ := by
          intro J
          have hset : B₀ ∪ J.biUnion E = toFinset (L ({0} ∪ J.map (Fin.succEmb M))) := by
            rw [toFinset_eq_union]
            have hbi : J.biUnion E = (I ×ˢ J.map (Fin.succEmb M)).map e.toEmbedding := by
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_product, E,
                Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨j, hj, ⟨u, b⟩, ⟨hu, hb⟩, rfl⟩
                rw [Finset.mem_singleton] at hb
                exact ⟨(u, b), ⟨hu, j, hj, hb.symm⟩, rfl⟩
              · rintro ⟨⟨u, b⟩, ⟨hu, j, hj, rfl⟩, rfl⟩
                exact ⟨j, hj, (u, j.succ), ⟨hu, Finset.mem_singleton_self _⟩, rfl⟩
            rw [hbi]
            change (A₀ ∪ I ×ˢ {0}).map e.toEmbedding ∪
              (I ×ˢ J.map (Fin.succEmb M)).map e.toEmbedding =
              (A₀ ∪ I ×ˢ ({0} ∪ J.map (Fin.succEmb M))).map e.toEmbedding
            rw [← Finset.map_union, Finset.union_assoc, Finset.product_union]
          rw [hset]
          exact hL ({0} ∪ J.map (Fin.succEmb M))
        let N' : ℕ := N_rec i₀
        have hN' : N' ≤ M := hN_le i₀
        let E' : Fin N' → Finset (Fin (Fintype.card (ι × Fin (M + 1)))) :=
          fun m ↦ E (Fin.castLE hN' m)
        obtain ⟨i, D', hD'_ne, hD'_disj, hD'_col⟩ :=
          hN_rec i₀ (fun S' ↦ c (S'.biUnion E'))
        let F : Fin (Function.update k i₀ (k i₀ - 1) i) →
            Finset (Fin (Fintype.card (ι × Fin (M + 1)))) :=
          fun j ↦ (D' j).biUnion E'
        have hF_ne : ∀ j, (F j).Nonempty := by
          intro j
          obtain ⟨m, hm⟩ := hD'_ne j
          obtain ⟨x, hx⟩ := hE_ne (Fin.castLE hN' m)
          exact ⟨x, Finset.mem_biUnion.mpr ⟨m, hm, hx⟩⟩
        have hF_disj : Pairwise fun j₁ j₂ ↦ Disjoint (F j₁) (F j₂) := by
          intro j₁ j₂ hne
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨m₁, hm₁, hxm₁⟩ := Finset.mem_biUnion.mp hx₁
          obtain ⟨m₂, hm₂, hxm₂⟩ := Finset.mem_biUnion.mp hx₂
          have hm_eq : m₁ = m₂ := by
            by_contra hm_ne
            have hdisj := hE_disj (Fin.castLE_injective hN' |>.ne hm_ne)
            exact Finset.disjoint_left.mp hdisj hxm₁ hxm₂
          subst hm_eq
          exact Finset.disjoint_left.mp (hD'_disj hne) hm₁ hm₂
        have hF_col : ∀ s : Finset (Fin (Function.update k i₀ (k i₀ - 1) i)), s.Nonempty →
            c (s.biUnion F) = i := by
          intro s hs
          have hs_eq : s.biUnion F = (s.biUnion D').biUnion E' := by
            ext x
            simp only [Finset.mem_biUnion, F]
            exact ⟨fun ⟨j, hj, m, hm, hxm⟩ ↦ ⟨m, ⟨j, hj, hm⟩, hxm⟩,
              fun ⟨m, ⟨j, hj, hm⟩, hxm⟩ ↦ ⟨j, hj, m, hm, hxm⟩⟩
          rw [hs_eq]
          exact hD'_col s hs
        by_cases hii₀ : i = i₀
        · subst hii₀
          have hk_eq : Function.update k i (k i - 1) i + 1 = k i := by
            rw [Function.update_self]
            have := hk_pos i
            omega
          let k' := Function.update k i (k i - 1) i
          let D : Fin (k i) → Finset (Fin (Fintype.card (ι × Fin (M + 1)))) :=
            fun j ↦ (@Fin.cons k' (fun _ ↦ Finset (Fin (Fintype.card (ι × Fin (M + 1)))))
              B₀ F) (j.cast hk_eq.symm)
          refine ⟨i, D, ?_, ?_, ?_⟩
          · intro j
            rcases Fin.eq_zero_or_eq_succ (j.cast hk_eq.symm) with h0 | ⟨j', hj'⟩
            · simp [D, h0, hB₀_ne]
            · simp [D, hj', hF_ne]
          · intro j₁ j₂ hne
            have hne' : j₁.cast hk_eq.symm ≠ j₂.cast hk_eq.symm := fun h ↦
              hne ((Fin.castOrderIso hk_eq.symm).injective h)
            rcases Fin.eq_zero_or_eq_succ (j₁.cast hk_eq.symm) with h1 | ⟨a₁, ha₁⟩ <;>
              rcases Fin.eq_zero_or_eq_succ (j₂.cast hk_eq.symm) with h2 | ⟨a₂, ha₂⟩
            · exact absurd (h1.trans h2.symm) hne'
            · simp only [D, h1, ha₂, Fin.cons_zero, Fin.cons_succ]
              rw [Finset.disjoint_left]
              intro x hxB hxF
              obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hxF
              exact Finset.disjoint_left.mp (hB₀_disj_E (Fin.castLE hN' m)) hxB hxm
            · simp only [D, ha₁, h2, Fin.cons_succ, Fin.cons_zero]
              rw [Finset.disjoint_right]
              intro x hxB hxF
              obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hxF
              exact Finset.disjoint_left.mp (hB₀_disj_E (Fin.castLE hN' m)) hxB hxm
            · simp only [D, ha₁, ha₂, Fin.cons_succ]
              exact hF_disj fun h ↦ hne' (ha₁.trans (congrArg Fin.succ h |>.trans ha₂.symm))
          · intro s hs
            let s₀ : Finset (Fin (k' + 1)) := s.map (Fin.castOrderIso hk_eq.symm).toEmbedding
            have hs_eq : s.biUnion D = s₀.biUnion (Fin.cons B₀ F) := by
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_map, RelIso.coe_fn_toEquiv,
                Equiv.toEmbedding_apply, Fin.castOrderIso_apply, s₀, D]
              exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j.cast hk_eq.symm, ⟨j, hj, rfl⟩, hx⟩,
                fun ⟨_, ⟨j, hj, rfl⟩, hx⟩ ↦ ⟨j, hj, hx⟩⟩
            rw [hs_eq]
            have hs₀_ne : s₀.Nonempty := hs.map
            let s' : Finset (Fin k') := Finset.univ.filter fun j' : Fin k' ↦ j'.succ ∈ s₀
            by_cases h0 : (0 : Fin (k' + 1)) ∈ s₀
            · have hs₀_bi : s₀.biUnion (Fin.cons B₀ F) = B₀ ∪ s'.biUnion F := by
                ext x
                simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter,
                  Finset.mem_univ, true_and, s']
                constructor
                · rintro ⟨j, hj, hxj⟩
                  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                  · exact Or.inl (by simpa using hxj)
                  · exact Or.inr ⟨j', hj, by simpa using hxj⟩
                · rintro (hxB | ⟨j', hj', hxj'⟩)
                  · exact ⟨0, h0, by simpa using hxB⟩
                  · exact ⟨j'.succ, hj', by simpa using hxj'⟩
              have hF_bi : s'.biUnion F =
                  ((s'.biUnion D').map (Fin.castLEEmb hN')).biUnion E := by
                ext x
                simp only [Finset.mem_biUnion, Finset.mem_map, Fin.coe_castLEEmb, F, E']
                exact ⟨fun ⟨j', hj', m, hm, hxm⟩ ↦ ⟨Fin.castLE hN' m, ⟨m, ⟨j', hj', hm⟩, rfl⟩, hxm⟩,
                  fun ⟨_, ⟨m, ⟨j', hj', hm⟩, rfl⟩, hxm⟩ ↦ ⟨j', hj', m, hm, hxm⟩⟩
              rw [hs₀_bi, hF_bi]
              exact hc_union ((s'.biUnion D').map (Fin.castLEEmb hN'))
            · have hs'_ne : s'.Nonempty := by
                obtain ⟨j, hj⟩ := hs₀_ne
                rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                · exact absurd hj h0
                · exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj⟩⟩
              have hs₀_bi : s₀.biUnion (Fin.cons B₀ F) = s'.biUnion F := by
                ext x
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, s']
                constructor
                · rintro ⟨j, hj, hxj⟩
                  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                  · exact absurd hj h0
                  · exact ⟨j', hj, by simpa using hxj⟩
                · rintro ⟨j', hj', hxj'⟩
                  exact ⟨j'.succ, hj', by simpa using hxj'⟩
              rw [hs₀_bi]
              exact hF_col s' hs'_ne
        · have hk_eq : Function.update k i₀ (k i₀ - 1) i = k i :=
            Function.update_of_ne hii₀ _ k
          let D : Fin (k i) → Finset (Fin (Fintype.card (ι × Fin (M + 1)))) :=
            fun j ↦ F (j.cast hk_eq.symm)
          refine ⟨i, D, fun j ↦ hF_ne (j.cast hk_eq.symm), ?_, ?_⟩
          · intro j₁ j₂ hne
            exact hF_disj fun h ↦ hne ((Fin.castOrderIso hk_eq.symm).injective h)
          · intro s hs
            let s₀ : Finset (Fin (Function.update k i₀ (k i₀ - 1) i)) :=
              s.map (Fin.castOrderIso hk_eq.symm).toEmbedding
            have hs_eq : s.biUnion D = s₀.biUnion F := by
              ext x
              simp only [Finset.mem_biUnion, Finset.mem_map, RelIso.coe_fn_toEquiv,
                Equiv.toEmbedding_apply, Fin.castOrderIso_apply, s₀, D]
              constructor
              · rintro ⟨j, hj, hx⟩
                exact ⟨j.cast hk_eq.symm, ⟨j, hj, rfl⟩, hx⟩
              · rintro ⟨_, ⟨j, hj, rfl⟩, hx⟩
                exact ⟨j, hj, hx⟩
            have hs₀_ne : s₀.Nonempty := by
              obtain ⟨j, hj⟩ := hs
              exact ⟨j.cast hk_eq.symm, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩
            rw [hs_eq]
            exact hF_col s₀ hs₀_ne

/-- **Finite Unions Ramsey Theorem**: for any `r : ℕ` and target block counts `k : Fin r → ℕ`,
there exists `N : ℕ` such that every `r`-coloring of `Finset (Fin N)` admits a color `i : Fin r`
and `k i` nonempty pairwise disjoint subsets `D : Fin (k i) → Finset (Fin N)` all of whose
nonempty unions receive color `i`. -/
theorem exists_finiteUnions_ramsey (r : ℕ) (k : Fin r → ℕ) :
    ∃ N : ℕ, ∀ c : Finset (Fin N) → Fin r,
      ∃ i : Fin r, ∃ D : Fin (k i) → Finset (Fin N),
        (∀ j, (D j).Nonempty) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂)) ∧
        ∀ s : Finset (Fin (k i)), s.Nonempty → c (s.biUnion D) = i :=
  exists_finiteUnions_ramsey_aux r (∑ i : Fin r, k i) k rfl

end Combinatorics

/-! ### 3. Finite IP-sets in `ℤ` and `[HSY16, Lemma 8.1.6]` -/

namespace Finset

/-- Greedy extraction of a `k`-element subset `Q ⊆ P` with injective subset sums from any finite
integer set `P` of cardinality at least `2 * 4 ^ k + 1`. -/
theorem exists_subset_injective_sum_int (k : ℕ) (P : Finset ℤ)
    (hcard : 2 * (4 ^ k) + 1 ≤ P.card) :
    ∃ Q ⊆ P, Q.card = k ∧ Function.Injective (fun s : ↥Q.powerset ↦ ∑ x ∈ s.val, x) := by
  classical
  have step : ∀ m ≤ k, ∃ Q ⊆ P, Q.card = m ∧
      Function.Injective (fun s : ↥Q.powerset ↦ ∑ x ∈ s.val, x) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨∅, Finset.empty_subset P, Finset.card_empty, ?_⟩
      intro s₁ s₂ _
      ext x
      have hs₁ := Finset.mem_powerset.mp s₁.property
      have hs₂ := Finset.mem_powerset.mp s₂.property
      simp only [Finset.subset_empty] at hs₁ hs₂
      rw [hs₁, hs₂]
    | succ m ih =>
      obtain ⟨Q, hQP, hQcard, hQinj⟩ := ih (Nat.le_of_succ_le hm)
      let bad : Finset ℤ :=
        (Q.powerset ×ˢ Q.powerset).image fun p ↦ (∑ x ∈ p.1, x) - (∑ x ∈ p.2, x)
      have hbad_card : bad.card ≤ 4 ^ m := by
        calc bad.card
            ≤ (Q.powerset ×ˢ Q.powerset).card := Finset.card_image_le
          _ = Q.powerset.card * Q.powerset.card := Finset.card_product _ _
          _ = 2 ^ m * 2 ^ m := by simp [Finset.card_powerset, hQcard]
          _ = 4 ^ m := by
            rw [← Nat.mul_pow]
      have hpow_lt : 4 ^ m < 2 * (4 ^ k) + 1 := by
        have hle : 4 ^ m ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hm)
        have hpos : 0 < 4 ^ k := Nat.pow_pos (by omega)
        omega
      have hsub_ne : (P \ bad).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hdiff
        have hP_le : P.card ≤ bad.card := by
          have hsub : P ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hdiff
          exact Finset.card_le_card hsub
        omega
      obtain ⟨p, hp⟩ := hsub_ne
      obtain ⟨hpP, hpbad⟩ := Finset.mem_sdiff.mp hp
      have hpQ : p ∉ Q := by
        intro hpQ
        apply hpbad
        refine Finset.mem_image.mpr ⟨({p}, ∅), Finset.mem_product.mpr ?_, ?_⟩
        · exact ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hpQ),
            Finset.mem_powerset.mpr (Finset.empty_subset Q)⟩
        · simp
      refine ⟨insert p Q, Finset.insert_subset_iff.mpr ⟨hpP, hQP⟩,
        Finset.card_insert_of_notMem hpQ ▸ congrArg (· + 1) hQcard, ?_⟩
      intro t₁ t₂ hsum
      dsimp only at hsum
      have ht₁ := Finset.mem_powerset.mp t₁.property
      have ht₂ := Finset.mem_powerset.mp t₂.property
      have hsub_Q : ∀ t : Finset ℤ, t ⊆ insert p Q → p ∉ t → t ⊆ Q := by
        intro t ht hpt x hx
        rcases Finset.mem_insert.mp (ht hx) with rfl | hxQ
        · exact absurd hx hpt
        · exact hxQ
      have herase_Q : ∀ t : Finset ℤ, t ⊆ insert p Q → t.erase p ⊆ Q := by
        intro t ht x hx
        obtain ⟨hxne, hxt⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (ht hxt) with rfl | hxQ
        · exact absurd rfl hxne
        · exact hxQ
      by_cases hp1 : p ∈ t₁.val <;> by_cases hp2 : p ∈ t₂.val
      · have hsum_er : ∑ x ∈ t₁.val.erase p, x = ∑ x ∈ t₂.val.erase p, x :=
          Int.add_left_cancel (by
            have hs1 := Finset.add_sum_erase t₁.val id hp1
            have hs2 := Finset.add_sum_erase t₂.val id hp2
            simp only [id_eq] at hs1 hs2
            rw [hs1, hs2, hsum])
        have heq_er := congrArg (Subtype.val : ↥Q.powerset → Finset ℤ)
          (hQinj (a₁ := ⟨t₁.val.erase p, Finset.mem_powerset.mpr (herase_Q t₁.val ht₁)⟩)
            (a₂ := ⟨t₂.val.erase p, Finset.mem_powerset.mpr (herase_Q t₂.val ht₂)⟩) hsum_er)
        ext x
        by_cases hxp : x = p
        · subst hxp; simp [hp1, hp2]
        · simpa [Finset.mem_erase, hxp] using Finset.ext_iff.mp heq_er x
      · exfalso
        have hs1 := Finset.add_sum_erase t₁.val id hp1
        simp only [id_eq] at hs1
        exact hpbad (Finset.mem_image.mpr ⟨(t₂.val, t₁.val.erase p), Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (hsub_Q t₂.val ht₂ hp2),
            Finset.mem_powerset.mpr (herase_Q t₁.val ht₁)⟩,
          eq_sub_of_add_eq (hs1.trans hsum) |>.symm⟩)
      · exfalso
        have hs2 := Finset.add_sum_erase t₂.val id hp2
        simp only [id_eq] at hs2
        exact hpbad (Finset.mem_image.mpr ⟨(t₁.val, t₂.val.erase p), Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (hsub_Q t₁.val ht₁ hp1),
            Finset.mem_powerset.mpr (herase_Q t₂.val ht₂)⟩,
          eq_sub_of_add_eq (hs2.trans hsum.symm) |>.symm⟩)
      · have heq := congrArg (Subtype.val : ↥Q.powerset → Finset ℤ)
          (hQinj (a₁ := ⟨t₁.val, Finset.mem_powerset.mpr (hsub_Q t₁.val ht₁ hp1)⟩)
            (a₂ := ⟨t₂.val, Finset.mem_powerset.mpr (hsub_Q t₂.val ht₂ hp2)⟩) hsum)
        exact Subtype.ext heq
  exact step k le_rfl

end Finset

namespace Combinatorics

/-- The finite IP-set `finiteIPSet P` generated by `P : Finset ℤ` is the set of all nonzero
subset sums of `P`. -/
def finiteIPSet (P : Finset ℤ) : Set ℤ :=
  {n : ℤ | ∃ s ⊆ P, n = ∑ x ∈ s, x} \ {0}

/-- Definitional equality for `Combinatorics.finiteIPSet`. -/
theorem finiteIPSet_def (P : Finset ℤ) :
    finiteIPSet P = {n : ℤ | ∃ s ⊆ P, n = ∑ x ∈ s, x} \ {0} := rfl

/-- Membership characterization for `Combinatorics.finiteIPSet`. -/
@[simp, grind =] theorem mem_finiteIPSet_iff {P : Finset ℤ} {n : ℤ} :
    n ∈ finiteIPSet P ↔ (∃ s ⊆ P, n = ∑ x ∈ s, x) ∧ n ≠ 0 := Iff.rfl

/-- Inclusion monotonicity for `Combinatorics.finiteIPSet`. -/
theorem finiteIPSet_mono {P Q : Finset ℤ} (hPQ : P ⊆ Q) :
    finiteIPSet P ⊆ finiteIPSet Q := by
  rintro n ⟨⟨s, hsP, rfl⟩, hne⟩
  exact ⟨⟨s, hsP.trans hPQ, rfl⟩, hne⟩

/-- The finite IP-set generated by the empty finset is empty. -/
@[simp] theorem finiteIPSet_empty : finiteIPSet (∅ : Finset ℤ) = ∅ := by
  ext n
  simp only [mem_finiteIPSet_iff, Finset.subset_empty, exists_eq_left, Finset.sum_empty,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  exact not_not.mpr rfl

/-- Zero never belongs to `Combinatorics.finiteIPSet P`. -/
theorem zero_notMem_finiteIPSet (P : Finset ℤ) : (0 : ℤ) ∉ finiteIPSet P :=
  fun h ↦ h.2 rfl

/-- Every finite set of integers of cardinality at least `2` generates a nonempty finite IP-set. -/
theorem nonempty_finiteIPSet_of_two_le_card {P : Finset ℤ} (hP : 2 ≤ P.card) :
    (finiteIPSet P).Nonempty := by
  have herase : 1 ≤ (P.erase 0).card := by
    have := Finset.card_erase_le (a := (0 : ℤ)) (s := P)
    have := Finset.pred_card_le_card_erase (a := (0 : ℤ)) (s := P)
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp herase
  obtain ⟨hx0, hxP⟩ := Finset.mem_erase.mp hx
  exact ⟨x, ⟨{x}, Finset.singleton_subset_iff.mpr hxP, by simp⟩, hx0⟩

/-- The family `finiteIPFamily` of sets of integers containing `finiteIPSet P` for arbitrarily
large finite sets `P : Finset ℤ`. -/
def finiteIPFamily : Set (Set ℤ) :=
  {A : Set ℤ | ∀ j : ℕ, ∃ P : Finset ℤ, P.card = j ∧ finiteIPSet P ⊆ A}

/-- Definitional equality for `Combinatorics.finiteIPFamily`. -/
theorem finiteIPFamily_def :
    finiteIPFamily = {A : Set ℤ | ∀ j : ℕ, ∃ P : Finset ℤ, P.card = j ∧ finiteIPSet P ⊆ A} := rfl

/-- Membership characterization for `Combinatorics.finiteIPFamily`. -/
@[simp, grind =] theorem mem_finiteIPFamily_iff {A : Set ℤ} :
    A ∈ finiteIPFamily ↔ ∀ j : ℕ, ∃ P : Finset ℤ, P.card = j ∧ finiteIPSet P ⊆ A := Iff.rfl

/-- `Combinatorics.finiteIPFamily` is upward closed. -/
theorem isUpward_finiteIPFamily : SetFamily.IsUpward finiteIPFamily := by
  intro A B hAB hA j
  obtain ⟨P, hPcard, hPA⟩ := hA j
  exact ⟨P, hPcard, hPA.trans hAB⟩

/-- `Combinatorics.finiteIPFamily` is proper. -/
theorem isProper_finiteIPFamily : SetFamily.IsProper finiteIPFamily := by
  refine ⟨fun j ↦ ?_, fun hempty ↦ ?_⟩
  · refine ⟨(Finset.range j).map ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩, ?_, Set.subset_univ _⟩
    simp
  · obtain ⟨P, hPcard, hPsub⟩ := hempty 2
    obtain ⟨n, hn⟩ := nonempty_finiteIPSet_of_two_le_card (le_of_eq hPcard.symm)
    exact Set.notMem_empty n (hPsub hn)

/-- The finite-IP family `Combinatorics.finiteIPFamily` has the Ramsey property: whenever a union
of two sets belongs to it, at least one of the two sets belongs to it. -/
theorem hasRamseyProperty_finiteIPFamily_int : SetFamily.HasRamseyProperty finiteIPFamily := by
  classical
  intro A B hAB
  by_contra! hnot
  obtain ⟨hA, hB⟩ := hnot
  rw [mem_finiteIPFamily_iff] at hA hB
  push Not at hA hB
  obtain ⟨j₀, hj₀⟩ := hA
  obtain ⟨j₁, hj₁⟩ := hB
  let k : Fin 2 → ℕ := fun i ↦ if i = 0 then j₀ else j₁
  obtain ⟨N, hN⟩ := exists_finiteUnions_ramsey 2 k
  obtain ⟨P, hPcard, hPsub⟩ := hAB (2 * (4 ^ N) + 1)
  obtain ⟨Q, hQP, hQcard, hQinj⟩ :=
    Finset.exists_subset_injective_sum_int N P (le_of_eq hPcard.symm)
  have hQsub : finiteIPSet Q ⊆ A ∪ B := (finiteIPSet_mono hQP).trans hPsub
  let e : Fin N ≃ Q := (Q.equivFin.trans (Fin.castOrderIso hQcard).toEquiv).symm
  let sumSet : Finset (Fin N) → ℤ := fun S ↦ ∑ u ∈ S, (e u : ℤ)
  let toQ : Finset (Fin N) → ↥Q.powerset := fun S ↦
    ⟨S.image (fun u ↦ (e u : ℤ)), Finset.mem_powerset.mpr fun x hx ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e u).property⟩
  have hsum_eq : ∀ S : Finset (Fin N), sumSet S = ∑ x ∈ (toQ S).val, x := fun S ↦ by
    dsimp only [sumSet, toQ]
    rw [Finset.sum_image]
    intro u₁ _ u₂ _ hu
    exact e.injective (Subtype.ext hu)
  have htoQ_inj : Function.Injective toQ := fun S₁ S₂ h ↦ by
    have h12 : S₁.image (fun u ↦ (e u : ℤ)) = S₂.image (fun u ↦ (e u : ℤ)) :=
      congrArg Subtype.val h
    ext u
    have hmem : (e u : ℤ) ∈ S₁.image (fun u ↦ (e u : ℤ)) ↔
        (e u : ℤ) ∈ S₂.image (fun u ↦ (e u : ℤ)) := by rw [h12]
    simp only [Finset.mem_image] at hmem
    constructor
    · intro hu; obtain ⟨v, _, hev⟩ := hmem.mp ⟨u, hu, rfl⟩
      exact e.injective (Subtype.ext hev.symm) ▸ ‹_›
    · intro hu; obtain ⟨v, _, hev⟩ := hmem.mpr ⟨u, hu, rfl⟩
      exact e.injective (Subtype.ext hev.symm) ▸ ‹_›
  have hsumSet_inj : Function.Injective sumSet := fun S₁ S₂ h ↦ by
    rw [hsum_eq S₁, hsum_eq S₂] at h
    exact htoQ_inj (hQinj h)
  have hsumSet_ne_zero : ∀ {S : Finset (Fin N)}, S.Nonempty → sumSet S ≠ 0 := by
    intro S hS hzero
    have h0 : sumSet ∅ = 0 := by simp [sumSet]
    exact hS.ne_empty (hsumSet_inj (hzero.trans h0.symm))
  have hsumSet_mem : ∀ {S : Finset (Fin N)}, S.Nonempty → sumSet S ∈ A ∪ B := fun hS ↦
    hQsub ⟨⟨(toQ _).val, Finset.mem_powerset.mp (toQ _).property, hsum_eq _⟩, hsumSet_ne_zero hS⟩
  let c : Finset (Fin N) → Fin 2 := fun S ↦ if sumSet S ∈ A then 0 else 1
  obtain ⟨i, D, hD_ne, hD_disj, hD_col⟩ := hN c
  let fD : Fin (k i) → ℤ := fun m ↦ sumSet (D m)
  have hfD_inj : Function.Injective fD := fun m₁ m₂ hm ↦ by
    have hDeq : D m₁ = D m₂ := hsumSet_inj hm
    by_contra hne
    obtain ⟨x, hx⟩ := hD_ne m₁
    exact Finset.disjoint_left.mp (hD_disj hne) hx (hDeq ▸ hx)
  let R : Finset ℤ := Finset.univ.image fD
  have hR_card : R.card = k i := by
    rw [Finset.card_image_of_injective _ hfD_inj, Finset.card_fin]
  have hR_sub : ∀ n ∈ finiteIPSet R, ∃ S : Finset (Fin N), S.Nonempty ∧ n = sumSet S ∧ c S = i := by
    rintro n ⟨⟨T, hTR, rfl⟩, hne⟩
    have hT_ne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ hne (by rw [h]; simp)
    let s : Finset (Fin (k i)) := Finset.univ.filter fun m ↦ fD m ∈ T
    have hs_ne : s.Nonempty := by
      obtain ⟨y, hy⟩ := hT_ne
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (hTR hy)
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm.symm ▸ hy⟩⟩
    have hT_eq : s.image fD = T := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, s]
      exact ⟨fun ⟨m, hm, hmy⟩ ↦ hmy ▸ hm, fun hy ↦ by
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (hTR hy); exact ⟨m, hm.symm ▸ hy, hm⟩⟩
    have hsum_T : ∑ y ∈ T, y = sumSet (s.biUnion D) := by
      rw [← hT_eq, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hfD_inj h)]
      dsimp only [fD, sumSet]
      rw [Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ hD_disj hne]
    obtain ⟨m₀, hm₀⟩ := hs_ne
    obtain ⟨u₀, hu₀⟩ := hD_ne m₀
    exact ⟨s.biUnion D, ⟨u₀, Finset.mem_biUnion.mpr ⟨m₀, hm₀, hu₀⟩⟩, hsum_T,
      hD_col s ⟨m₀, hm₀⟩⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · apply hj₀ R (by simpa [k] using hR_card)
    intro n hn
    obtain ⟨S, _, rfl, hcS⟩ := hR_sub n hn
    by_cases hA' : sumSet S ∈ A
    · exact hA'
    · simp [c, hA'] at hcS
  · have hi1 : i'.succ = 1 := by simp [Subsingleton.elim i' 0]
    rw [hi1] at hR_card hR_sub
    apply hj₁ R (by simpa [k] using hR_card)
    intro n hn
    obtain ⟨S, hS, rfl, hcS⟩ := hR_sub n hn
    by_cases hA' : sumSet S ∈ A
    · simp [c, hA'] at hcS
    · exact (hsumSet_mem hS).resolve_left hA'

/-- Finite-union splitting for `Combinatorics.finiteIPFamily`: if a finite indexed union of sets
belongs to `finiteIPFamily`, then at least one term belongs to `finiteIPFamily`. -/
theorem biUnion_mem_finiteIPFamily_finset {ι : Type*} {s : Finset ι} {f : ι → Set ℤ}
    (hs : (⋃ i ∈ s, f i) ∈ finiteIPFamily) : ∃ i ∈ s, f i ∈ finiteIPFamily :=
  hasRamseyProperty_finiteIPFamily_int.biUnion_finset isProper_finiteIPFamily.2 hs

/-- The dual filter `finiteIPDualFilter := (finiteIPFamily)*` on `ℤ`. -/
def finiteIPDualFilter : Filter ℤ :=
  SetFamily.dualFilter finiteIPFamily isUpward_finiteIPFamily
    isProper_finiteIPFamily hasRamseyProperty_finiteIPFamily_int

/-- Membership characterization for `Combinatorics.finiteIPDualFilter`. -/
@[simp, grind =] theorem mem_finiteIPDualFilter_iff {A : Set ℤ} :
    A ∈ finiteIPDualFilter ↔ A ∈ SetFamily.dual finiteIPFamily := Iff.rfl

/-- `Combinatorics.finiteIPDualFilter` is non-trivial (`NeBot`). -/
theorem finiteIPDualFilter_neBot : finiteIPDualFilter.NeBot :=
  SetFamily.neBot_dualFilter isUpward_finiteIPFamily isProper_finiteIPFamily
    hasRamseyProperty_finiteIPFamily_int

/-! ### 4. Nontrivial positive and negative sharpness witnesses -/

/-- `Set.univ` belongs to `Combinatorics.finiteIPFamily`. -/
theorem univ_mem_finiteIPFamily : (Set.univ : Set ℤ) ∈ finiteIPFamily :=
  isProper_finiteIPFamily.1

/-- The set `{n : ℤ | 0 < n}` of positive integers belongs to `Combinatorics.finiteIPFamily`. -/
theorem pos_mem_finiteIPFamily : {n : ℤ | 0 < n} ∈ finiteIPFamily := by
  intro j
  refine ⟨(Finset.range j).map ⟨fun n : ℕ ↦ (n : ℤ) + 1,
    fun _ _ h ↦ Int.ofNat.inj (add_right_cancel h)⟩, by simp, ?_⟩
  rintro n ⟨⟨s, hsP, rfl⟩, hne⟩
  have hs_ne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ hne (by rw [h]; simp)
  obtain ⟨x₀, hx₀⟩ := hs_ne
  have hpos : ∀ x ∈ s, 0 < x := fun x hx ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp (hsP hx)
    change 0 < (m : ℤ) + 1
    omega
  change 0 < ∑ x ∈ s, x
  rw [← Finset.add_sum_erase s (fun x ↦ x) hx₀]
  have hrest : 0 ≤ ∑ x ∈ s.erase x₀, x :=
    Finset.sum_nonneg fun x hx ↦ le_of_lt (hpos x (Finset.mem_of_mem_erase hx))
  have hx0_pos : 0 < x₀ := hpos x₀ hx₀
  omega

/-- The set `{n : ℤ | n < 0}` of negative integers belongs to `Combinatorics.finiteIPFamily`. -/
theorem neg_mem_finiteIPFamily : {n : ℤ | n < 0} ∈ finiteIPFamily := by
  intro j
  refine ⟨(Finset.range j).map ⟨fun n : ℕ ↦ -((n : ℤ) + 1),
    fun _ _ h ↦ Int.ofNat.inj (add_right_cancel (Int.neg_inj.mp h))⟩, by simp, ?_⟩
  rintro n ⟨⟨s, hsP, rfl⟩, hne⟩
  have hs_ne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ hne (by rw [h]; simp)
  obtain ⟨x₀, hx₀⟩ := hs_ne
  have hneg : ∀ x ∈ s, x < 0 := fun x hx ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp (hsP hx)
    change -((m : ℤ) + 1) < 0
    omega
  change ∑ x ∈ s, x < 0
  rw [← Finset.add_sum_erase s (fun x ↦ x) hx₀]
  have hrest : ∑ x ∈ s.erase x₀, x ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ le_of_lt (hneg x (Finset.mem_of_mem_erase hx))
  have hx0_neg : x₀ < 0 := hneg x₀ hx₀
  omega

/-- No finite set of integers belongs to `Combinatorics.finiteIPFamily`. -/
theorem finite_notMem_finiteIPFamily (F : Finset ℤ) : (F : Set ℤ) ∉ finiteIPFamily := by
  intro hF
  obtain ⟨P, hPcard, hPsub⟩ := hF (F.card + 2)
  have herase : F.card + 1 ≤ (P.erase 0).card := by
    have := Finset.pred_card_le_card_erase (a := (0 : ℤ)) (s := P)
    omega
  have hdiff : ((P.erase 0) \ F).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have hle : (P.erase 0).card ≤ F.card :=
      Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
    omega
  obtain ⟨x, hx⟩ := hdiff
  obtain ⟨hxP0, hxF⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hx0, hxP⟩ := Finset.mem_erase.mp hxP0
  exact hxF (hPsub ⟨⟨{x}, Finset.singleton_subset_iff.mpr hxP, by simp⟩, hx0⟩)

/-- The complement of every finite set of integers belongs to `Combinatorics.finiteIPDualFilter`. -/
theorem compl_finite_mem_finiteIPDualFilter (F : Finset ℤ) :
    (F : Set ℤ)ᶜ ∈ finiteIPDualFilter := by
  rw [mem_finiteIPDualFilter_iff, SetFamily.mem_dual_iff_compl_notMem isUpward_finiteIPFamily,
    compl_compl]
  exact finite_notMem_finiteIPFamily F

/-- The set `{n : ℤ | 2 ∣ n}` of even integers belongs to `Combinatorics.finiteIPFamily`. -/
theorem even_mem_finiteIPFamily : {n : ℤ | 2 ∣ n} ∈ finiteIPFamily := by
  intro j
  refine ⟨(Finset.range j).map ⟨fun n : ℕ ↦ 2 * ((n : ℤ) + 1),
    fun _ _ h ↦ Int.ofNat.inj (add_right_cancel
      (Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) h))⟩, by simp, ?_⟩
  rintro n ⟨⟨s, hsP, rfl⟩, _⟩
  change 2 ∣ ∑ x ∈ s, x
  refine Finset.sum_induction (fun x ↦ x) (fun y ↦ 2 ∣ y)
    (fun _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by rw [hk₁, hk₂, Int.mul_add]⟩) ⟨0, rfl⟩
    fun x hx ↦ ?_
  obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp (hsP hx)
  exact ⟨(m : ℤ) + 1, rfl⟩

/-- The set `{n : ℤ | ¬ 2 ∣ n}` of odd integers does not belong to
`Combinatorics.finiteIPFamily`. -/
theorem odd_notMem_finiteIPFamily : {n : ℤ | ¬ 2 ∣ n} ∉ finiteIPFamily := by
  intro hodd
  obtain ⟨P, hPcard, hPsub⟩ := hodd 4
  have herase : 3 ≤ (P.erase 0).card := by
    have := Finset.pred_card_le_card_erase (a := (0 : ℤ)) (s := P)
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (P.erase 0).card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega :
    0 < ((P.erase 0).erase a).card)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
      0 < (((P.erase 0).erase a).erase b).card)
  obtain ⟨ha0, haP⟩ := Finset.mem_erase.mp ha
  obtain ⟨hba, hb'⟩ := Finset.mem_erase.mp hb
  obtain ⟨hb0, hbP⟩ := Finset.mem_erase.mp hb'
  obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hc
  obtain ⟨hca, hc''⟩ := Finset.mem_erase.mp hc'
  obtain ⟨hc0, hcP⟩ := Finset.mem_erase.mp hc''
  have hodd_elem : ∀ z ∈ P, z ≠ 0 → ¬ 2 ∣ z := fun z hzP hz0 ↦
    hPsub ⟨⟨{z}, Finset.singleton_subset_iff.mpr hzP, by simp⟩, hz0⟩
  have hna := hodd_elem a haP ha0
  have hnb := hodd_elem b hbP hb0
  have hnc := hodd_elem c hcP hc0
  rw [Int.dvd_iff_emod_eq_zero] at hna hnb hnc
  by_cases hab : a + b = 0
  · have hmem : a + c ∈ finiteIPSet P :=
      ⟨⟨{a, c}, Finset.insert_subset_iff.mpr ⟨haP, Finset.singleton_subset_iff.mpr hcP⟩,
        by rw [Finset.sum_pair hca.symm]⟩,
        fun h ↦ hcb (add_left_cancel (h.trans hab.symm))⟩
    exact hPsub hmem (by rw [Int.dvd_iff_emod_eq_zero]; omega)
  · have hmem : a + b ∈ finiteIPSet P :=
      ⟨⟨{a, b}, Finset.insert_subset_iff.mpr ⟨haP, Finset.singleton_subset_iff.mpr hbP⟩,
        by rw [Finset.sum_pair hba.symm]⟩, hab⟩
    exact hPsub hmem (by rw [Int.dvd_iff_emod_eq_zero]; omega)

/-- The set `{n : ℤ | 2 ∣ n}` of even integers belongs to `Combinatorics.finiteIPDualFilter`. -/
theorem even_mem_finiteIPDualFilter : {n : ℤ | 2 ∣ n} ∈ finiteIPDualFilter := by
  rw [mem_finiteIPDualFilter_iff, SetFamily.mem_dual_iff_compl_notMem isUpward_finiteIPFamily]
  exact odd_notMem_finiteIPFamily

/-- The set `{n : ℤ | 0 < n}` of positive integers does not belong to
`Combinatorics.finiteIPDualFilter`. -/
theorem pos_notMem_finiteIPDualFilter : {n : ℤ | 0 < n} ∉ finiteIPDualFilter := by
  rw [mem_finiteIPDualFilter_iff, SetFamily.mem_dual_iff_compl_notMem isUpward_finiteIPFamily,
    not_not]
  refine isUpward_finiteIPFamily (fun n hn ↦ ?_) neg_mem_finiteIPFamily
  change n < 0 at hn
  change ¬ (0 < n)
  omega

/-- There exists a set of integers lying in `Combinatorics.finiteIPFamily` but outside
`Combinatorics.finiteIPDualFilter`. -/
theorem exists_mem_finiteIPFamily_notMem_finiteIPDualFilter :
    ∃ A : Set ℤ, A ∈ finiteIPFamily ∧ A ∉ finiteIPDualFilter :=
  ⟨{n : ℤ | 0 < n}, pos_mem_finiteIPFamily, pos_notMem_finiteIPDualFilter⟩

end Combinatorics
