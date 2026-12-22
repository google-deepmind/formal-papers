module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Atanassov Intuitionistic Fuzzy Sets, Complete Lattice Order, and Fuzzy Embedding

This module develops the foundational theory of Atanassov intuitionistic fuzzy sets (AIFSs) over
an arbitrary universe `U`:

1. **Carriers and basic bounds** (`IntuitionisticFuzzy.AIFS`): pairing membership `mem : U → ℝ`
   and non-membership `nonMem : U → ℝ` satisfying `0 ≤ mem u`, `0 ≤ nonMem u`, and
   `mem u + nonMem u ≤ 1`, together with the hesitancy margin `AIFS.hesitancy`, the involutive
   complement `AIFS.compl`, and the crisp-hesitancy fuzzy predicate `AIFS.IsFuzzy`.
2. **Complete lattice structure** (`AIFS.instCompleteLattice`): pointwise Atanassov inclusion order
   `A ≤ B ↔ ∀ u, A.mem u ≤ B.mem u ∧ B.nonMem u ≤ A.nonMem u`, bottom `(0, 1)`, top `(1, 0)`,
   coordinatewise joins and meets, arbitrary suprema and infima, order-reversing involution
   `AIFS.compl_le_compl_iff`, and nontriviality on nonempty universes.
3. **Embedding of Zadeh fuzzy sets** (`AIFS.ofFuzzy`, `AIFS.ofFuzzyOrderEmbedding`): canonical
   order embedding of unit-interval fuzzy sets `U → unitInterval` onto the zero-hesitancy locus
   `AIFS.IsFuzzy`.

## Main declarations

- `IntuitionisticFuzzy.AIFS`, `IntuitionisticFuzzy.AIFS.mem_le_one`,
  `IntuitionisticFuzzy.AIFS.nonMem_le_one`, `IntuitionisticFuzzy.AIFS.mem_mem_Icc`,
  `IntuitionisticFuzzy.AIFS.nonMem_mem_Icc`.
- `IntuitionisticFuzzy.AIFS.hesitancy`, `IntuitionisticFuzzy.AIFS.hesitancy_nonneg`,
  `IntuitionisticFuzzy.AIFS.hesitancy_le_one`,
  `IntuitionisticFuzzy.AIFS.mem_add_nonMem_add_hesitancy`.
- `IntuitionisticFuzzy.AIFS.compl`, `IntuitionisticFuzzy.AIFS.compl_compl`,
  `IntuitionisticFuzzy.AIFS.hesitancy_compl`, `IntuitionisticFuzzy.AIFS.compl_le_compl_iff`.
- `IntuitionisticFuzzy.AIFS.IsFuzzy`, `IntuitionisticFuzzy.AIFS.isFuzzy_iff_hesitancy_eq_zero`,
  `IntuitionisticFuzzy.AIFS.exists_isFuzzy`, `IntuitionisticFuzzy.AIFS.exists_not_isFuzzy`.
- `IntuitionisticFuzzy.AIFS.ofFuzzy`, `IntuitionisticFuzzy.AIFS.isFuzzy_ofFuzzy`,
  `IntuitionisticFuzzy.AIFS.ofFuzzy_injective`, `IntuitionisticFuzzy.AIFS.ofFuzzy_le_iff`,
  `IntuitionisticFuzzy.AIFS.exists_ofFuzzy_eq_of_isFuzzy`,
  `IntuitionisticFuzzy.AIFS.ofFuzzyOrderEmbedding`.
- `IntuitionisticFuzzy.AIFS.instCompleteLattice`, `IntuitionisticFuzzy.AIFS.instInhabited`,
  `IntuitionisticFuzzy.AIFS.instNontrivial`.

## References

* Q. M. Danish Lohani, Ashutosh Tiwari, Mohd Shoaib Khan, *Spatial Metric Space for Pattern
  Recognition Problems*, arXiv:2312.12020 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace IntuitionisticFuzzy

/-- An Atanassov intuitionistic fuzzy set (AIFS) on a universe `U`, pairing a membership grade
`mem : U → ℝ` and a non-membership grade `nonMem : U → ℝ` satisfying `0 ≤ mem u`, `0 ≤ nonMem u`,
and `mem u + nonMem u ≤ 1` for every `u : U`. -/
@[ext]
structure AIFS (U : Type*) where
  /-- The membership grade function `μ : U → ℝ`. -/
  mem : U → ℝ
  /-- The non-membership grade function `ν : U → ℝ`. -/
  nonMem : U → ℝ
  /-- Every membership grade is nonnegative. -/
  mem_nonneg : ∀ u, 0 ≤ mem u
  /-- Every non-membership grade is nonnegative. -/
  nonMem_nonneg : ∀ u, 0 ≤ nonMem u
  /-- The sum of membership and non-membership grades is at most `1` at every point. -/
  mem_add_nonMem_le_one : ∀ u, mem u + nonMem u ≤ 1

namespace AIFS

variable {U : Type*}

/-- Every membership grade of an AIFS is at most `1`. -/
theorem mem_le_one (A : AIFS U) (u : U) : A.mem u ≤ 1 := by
  linarith [A.nonMem_nonneg u, A.mem_add_nonMem_le_one u]

/-- Every non-membership grade of an AIFS is at most `1`. -/
theorem nonMem_le_one (A : AIFS U) (u : U) : A.nonMem u ≤ 1 := by
  linarith [A.mem_nonneg u, A.mem_add_nonMem_le_one u]

/-- Every membership grade of an AIFS lies in `[0, 1]`. -/
theorem mem_mem_Icc (A : AIFS U) (u : U) : A.mem u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨A.mem_nonneg u, A.mem_le_one u⟩

/-- Every non-membership grade of an AIFS lies in `[0, 1]`. -/
theorem nonMem_mem_Icc (A : AIFS U) (u : U) : A.nonMem u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨A.nonMem_nonneg u, A.nonMem_le_one u⟩

/-- The hesitancy (indeterminacy) margin `π_A(u) = 1 - (μ_A(u) + ν_A(u))` of an AIFS `A` at
`u : U`. -/
def hesitancy (A : AIFS U) (u : U) : ℝ := 1 - (A.mem u + A.nonMem u)

/-- Definitional unfolding of `AIFS.hesitancy`. -/
lemma hesitancy_def (A : AIFS U) (u : U) : A.hesitancy u = 1 - (A.mem u + A.nonMem u) := rfl

/-- Evaluation of `AIFS.hesitancy` at a point. -/
@[simp, grind =] lemma hesitancy_apply (A : AIFS U) (u : U) :
    A.hesitancy u = 1 - (A.mem u + A.nonMem u) := rfl

/-- The hesitancy margin of an AIFS is nonnegative at every point. -/
theorem hesitancy_nonneg (A : AIFS U) (u : U) : 0 ≤ A.hesitancy u := by
  rw [hesitancy_apply]
  linarith [A.mem_add_nonMem_le_one u]

/-- The hesitancy margin of an AIFS is at most `1` at every point. -/
theorem hesitancy_le_one (A : AIFS U) (u : U) : A.hesitancy u ≤ 1 := by
  rw [hesitancy_apply]
  linarith [A.mem_nonneg u, A.nonMem_nonneg u]

/-- Membership, non-membership, and hesitancy sum to `1` at every point. -/
theorem mem_add_nonMem_add_hesitancy (A : AIFS U) (u : U) :
    A.mem u + A.nonMem u + A.hesitancy u = 1 := by
  rw [hesitancy_apply]
  ring

/-- The Atanassov complement `Aᶜ` obtained by swapping membership and non-membership grades. -/
def compl (A : AIFS U) : AIFS U where
  mem := A.nonMem
  nonMem := A.mem
  mem_nonneg := A.nonMem_nonneg
  nonMem_nonneg := A.mem_nonneg
  mem_add_nonMem_le_one u := by
    rw [add_comm]
    exact A.mem_add_nonMem_le_one u

/-- The membership grade of `A.compl` is `A.nonMem`. -/
@[simp, grind =] lemma mem_compl (A : AIFS U) (u : U) : A.compl.mem u = A.nonMem u := rfl

/-- The non-membership grade of `A.compl` is `A.mem`. -/
@[simp, grind =] lemma nonMem_compl (A : AIFS U) (u : U) : A.compl.nonMem u = A.mem u := rfl

/-- Atanassov complement is an involution. -/
@[simp, grind =] theorem compl_compl (A : AIFS U) : A.compl.compl = A := by
  ext u <;> rfl

/-- Atanassov complement preserves hesitancy pointwise. -/
theorem hesitancy_compl (A : AIFS U) (u : U) :
    A.compl.hesitancy u = A.hesitancy u := by
  simp only [hesitancy_apply, mem_compl, nonMem_compl, add_comm]

/-- An AIFS `A` is (Zadeh) fuzzy if `μ_A(u) + ν_A(u) = 1` at every point `u : U`. -/
def IsFuzzy (A : AIFS U) : Prop := ∀ u, A.mem u + A.nonMem u = 1

/-- Unfolding characterization of `AIFS.IsFuzzy`. -/
@[simp, grind =] lemma isFuzzy_iff {A : AIFS U} :
    A.IsFuzzy ↔ ∀ u, A.mem u + A.nonMem u = 1 := Iff.rfl

/-- An AIFS is fuzzy if and only if its hesitancy vanishes identically. -/
theorem isFuzzy_iff_hesitancy_eq_zero {A : AIFS U} :
    A.IsFuzzy ↔ ∀ u, A.hesitancy u = 0 := by
  simp only [isFuzzy_iff, hesitancy_apply, sub_eq_zero]
  exact ⟨fun h u ↦ (h u).symm, fun h u ↦ (h u).symm⟩

/-- Every universe admits a fuzzy AIFS (for instance `(1, 0)`). -/
theorem exists_isFuzzy : ∃ A : AIFS U, A.IsFuzzy :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ zero_le_one, fun _ ↦ le_refl 0, fun _ ↦ by norm_num⟩,
    fun _ ↦ by norm_num⟩

/-- Every nonempty universe admits a non-fuzzy AIFS (for instance `(0, 0)`). -/
theorem exists_not_isFuzzy [Nonempty U] : ∃ A : AIFS U, ¬ A.IsFuzzy := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_refl 0, fun _ ↦ le_refl 0, fun _ ↦ by norm_num⟩, ?_⟩
  intro h
  have h0 := h u₀
  norm_num at h0

/-- The canonical embedding of a unit-interval Zadeh fuzzy set `f : U → unitInterval` into
`AIFS U` sending `u ↦ (f u, 1 - f u)`. -/
def ofFuzzy (f : U → unitInterval) : AIFS U where
  mem u := (f u : ℝ)
  nonMem u := 1 - (f u : ℝ)
  mem_nonneg u := (f u).property.1
  nonMem_nonneg u := sub_nonneg.mpr (f u).property.2
  mem_add_nonMem_le_one u := by linarith

/-- The membership grade of `ofFuzzy f` at `u` is `(f u : ℝ)`. -/
@[simp, grind =] lemma mem_ofFuzzy (f : U → unitInterval) (u : U) :
    (ofFuzzy f).mem u = (f u : ℝ) := rfl

/-- The non-membership grade of `ofFuzzy f` at `u` is `1 - (f u : ℝ)`. -/
@[simp, grind =] lemma nonMem_ofFuzzy (f : U → unitInterval) (u : U) :
    (ofFuzzy f).nonMem u = 1 - (f u : ℝ) := rfl

/-- Every embedded Zadeh fuzzy set `ofFuzzy f` is fuzzy in `AIFS U`. -/
theorem isFuzzy_ofFuzzy (f : U → unitInterval) : (ofFuzzy f).IsFuzzy := by
  intro u
  simp only [mem_ofFuzzy, nonMem_ofFuzzy, add_sub_cancel]

/-- The embedding `ofFuzzy` of Zadeh fuzzy sets into `AIFS U` is injective. -/
theorem ofFuzzy_injective : Function.Injective (ofFuzzy (U := U)) := by
  intro f g hfg
  funext u
  apply Subtype.ext
  have h := congr_arg (fun A : AIFS U ↦ A.mem u) hfg
  simpa only [mem_ofFuzzy] using h

/-- Every fuzzy AIFS lies in the image of `ofFuzzy`. -/
theorem exists_ofFuzzy_eq_of_isFuzzy {A : AIFS U} (hA : A.IsFuzzy) :
    ∃ f : U → unitInterval, ofFuzzy f = A := by
  refine ⟨fun u ↦ ⟨A.mem u, A.mem_mem_Icc u⟩, ?_⟩
  ext u
  · rfl
  · simp only [nonMem_ofFuzzy]
    linarith [hA u]

private lemma bddAbove_mem_image (S : Set (AIFS U)) (u : U) :
    BddAbove ((fun A : AIFS U ↦ A.mem u) '' S) :=
  ⟨1, by rintro _ ⟨A, -, rfl⟩; exact A.mem_le_one u⟩

private lemma bddBelow_mem_image (S : Set (AIFS U)) (u : U) :
    BddBelow ((fun A : AIFS U ↦ A.mem u) '' S) :=
  ⟨0, by rintro _ ⟨A, -, rfl⟩; exact A.mem_nonneg u⟩

private lemma bddAbove_nonMem_image (S : Set (AIFS U)) (u : U) :
    BddAbove ((fun A : AIFS U ↦ A.nonMem u) '' S) :=
  ⟨1, by rintro _ ⟨A, -, rfl⟩; exact A.nonMem_le_one u⟩

private lemma bddBelow_nonMem_image (S : Set (AIFS U)) (u : U) :
    BddBelow ((fun A : AIFS U ↦ A.nonMem u) '' S) :=
  ⟨0, by rintro _ ⟨A, -, rfl⟩; exact A.nonMem_nonneg u⟩

/-- The pointwise Atanassov inclusion complete lattice structure on `AIFS U`. -/
noncomputable instance instCompleteLattice : CompleteLattice (AIFS U) where
  le A B := ∀ u, A.mem u ≤ B.mem u ∧ B.nonMem u ≤ A.nonMem u
  le_refl A u := ⟨le_refl (A.mem u), le_refl (A.nonMem u)⟩
  le_trans _ _ _ hAB hBC u := ⟨(hAB u).1.trans (hBC u).1, (hBC u).2.trans (hAB u).2⟩
  le_antisymm _ _ hAB hBA := by
    ext u
    · exact le_antisymm (hAB u).1 (hBA u).1
    · exact le_antisymm (hBA u).2 (hAB u).2
  sup A B :=
    { mem := fun u ↦ A.mem u ⊔ B.mem u
      nonMem := fun u ↦ A.nonMem u ⊓ B.nonMem u
      mem_nonneg := fun u ↦ (A.mem_nonneg u).trans le_sup_left
      nonMem_nonneg := fun u ↦ le_inf (A.nonMem_nonneg u) (B.nonMem_nonneg u)
      mem_add_nonMem_le_one := fun u ↦ by
        rcases le_total (A.mem u) (B.mem u) with h | h
        · rw [sup_eq_right.mpr h]
          linarith [inf_le_right (a := A.nonMem u) (b := B.nonMem u), B.mem_add_nonMem_le_one u]
        · rw [sup_eq_left.mpr h]
          linarith [inf_le_left (a := A.nonMem u) (b := B.nonMem u), A.mem_add_nonMem_le_one u] }
  le_sup_left _ _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ hA hB u := ⟨sup_le (hA u).1 (hB u).1, le_inf (hA u).2 (hB u).2⟩
  inf A B :=
    { mem := fun u ↦ A.mem u ⊓ B.mem u
      nonMem := fun u ↦ A.nonMem u ⊔ B.nonMem u
      mem_nonneg := fun u ↦ le_inf (A.mem_nonneg u) (B.mem_nonneg u)
      nonMem_nonneg := fun u ↦ (A.nonMem_nonneg u).trans le_sup_left
      mem_add_nonMem_le_one := fun u ↦ by
        rcases le_total (A.nonMem u) (B.nonMem u) with h | h
        · rw [sup_eq_right.mpr h]
          linarith [inf_le_right (a := A.mem u) (b := B.mem u), B.mem_add_nonMem_le_one u]
        · rw [sup_eq_left.mpr h]
          linarith [inf_le_left (a := A.mem u) (b := B.mem u), A.mem_add_nonMem_le_one u] }
  inf_le_left _ _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ hA hB u := ⟨le_inf (hA u).1 (hB u).1, sup_le (hA u).2 (hB u).2⟩
  sSup S :=
    { mem := fun u ↦ by
        classical exact if S.Nonempty then sSup ((fun A : AIFS U ↦ A.mem u) '' S) else 0
      nonMem := fun u ↦ by
        classical exact if S.Nonempty then sInf ((fun A : AIFS U ↦ A.nonMem u) '' S) else 1
      mem_nonneg := fun u ↦ by
        classical
        split_ifs with hS
        · obtain ⟨A, hA⟩ := hS
          exact (A.mem_nonneg u).trans (le_csSup (bddAbove_mem_image S u) ⟨A, hA, rfl⟩)
        · exact le_refl 0
      nonMem_nonneg := fun u ↦ by
        classical
        split_ifs with hS
        · exact le_csInf (hS.image _) (by rintro _ ⟨A, -, rfl⟩; exact A.nonMem_nonneg u)
        · exact zero_le_one
      mem_add_nonMem_le_one := fun u ↦ by
        classical
        split_ifs with hS
        · have hle : sSup ((fun A : AIFS U ↦ A.mem u) '' S) ≤
              1 - sInf ((fun A : AIFS U ↦ A.nonMem u) '' S) := by
            refine csSup_le (hS.image _) ?_
            rintro _ ⟨A, hA, rfl⟩
            have hinf : sInf ((fun B : AIFS U ↦ B.nonMem u) '' S) ≤ A.nonMem u :=
              csInf_le (bddBelow_nonMem_image S u) ⟨A, hA, rfl⟩
            linarith [A.mem_add_nonMem_le_one u]
          linarith
        · norm_num }
  isLUB_sSup S := by
    refine ⟨?_, ?_⟩
    · intro A hA u
      classical
      have hS : S.Nonempty := ⟨A, hA⟩
      refine ⟨?_, ?_⟩
      · change A.mem u ≤ if S.Nonempty then sSup ((fun B : AIFS U ↦ B.mem u) '' S) else 0
        rw [ite_eq_left hS]
        exact le_csSup (bddAbove_mem_image S u) ⟨A, hA, rfl⟩
      · change (if S.Nonempty then sInf ((fun B : AIFS U ↦ B.nonMem u) '' S) else 1) ≤ A.nonMem u
        rw [ite_eq_left hS]
        exact csInf_le (bddBelow_nonMem_image S u) ⟨A, hA, rfl⟩
    · intro B hB u
      classical
      change (if S.Nonempty then sSup ((fun A : AIFS U ↦ A.mem u) '' S) else 0) ≤ B.mem u ∧
        B.nonMem u ≤ (if S.Nonempty then sInf ((fun A : AIFS U ↦ A.nonMem u) '' S) else 1)
      split_ifs with hS
      · refine ⟨csSup_le (hS.image _) ?_, le_csInf (hS.image _) ?_⟩
        · rintro _ ⟨A, hA, rfl⟩
          exact (hB hA u).1
        · rintro _ ⟨A, hA, rfl⟩
          exact (hB hA u).2
      · exact ⟨B.mem_nonneg u, B.nonMem_le_one u⟩
  sInf S :=
    { mem := fun u ↦ by
        classical exact if S.Nonempty then sInf ((fun A : AIFS U ↦ A.mem u) '' S) else 1
      nonMem := fun u ↦ by
        classical exact if S.Nonempty then sSup ((fun A : AIFS U ↦ A.nonMem u) '' S) else 0
      mem_nonneg := fun u ↦ by
        classical
        split_ifs with hS
        · exact le_csInf (hS.image _) (by rintro _ ⟨A, -, rfl⟩; exact A.mem_nonneg u)
        · exact zero_le_one
      nonMem_nonneg := fun u ↦ by
        classical
        split_ifs with hS
        · obtain ⟨A, hA⟩ := hS
          exact (A.nonMem_nonneg u).trans (le_csSup (bddAbove_nonMem_image S u) ⟨A, hA, rfl⟩)
        · exact le_refl 0
      mem_add_nonMem_le_one := fun u ↦ by
        classical
        split_ifs with hS
        · have hle : sSup ((fun A : AIFS U ↦ A.nonMem u) '' S) ≤
              1 - sInf ((fun A : AIFS U ↦ A.mem u) '' S) := by
            refine csSup_le (hS.image _) ?_
            rintro _ ⟨A, hA, rfl⟩
            have hinf : sInf ((fun B : AIFS U ↦ B.mem u) '' S) ≤ A.mem u :=
              csInf_le (bddBelow_mem_image S u) ⟨A, hA, rfl⟩
            linarith [A.mem_add_nonMem_le_one u]
          linarith
        · norm_num }
  isGLB_sInf S := by
    refine ⟨?_, ?_⟩
    · intro A hA u
      classical
      have hS : S.Nonempty := ⟨A, hA⟩
      refine ⟨?_, ?_⟩
      · change (if S.Nonempty then sInf ((fun B : AIFS U ↦ B.mem u) '' S) else 1) ≤ A.mem u
        rw [ite_eq_left hS]
        exact csInf_le (bddBelow_mem_image S u) ⟨A, hA, rfl⟩
      · change A.nonMem u ≤ if S.Nonempty then sSup ((fun B : AIFS U ↦ B.nonMem u) '' S) else 0
        rw [ite_eq_left hS]
        exact le_csSup (bddAbove_nonMem_image S u) ⟨A, hA, rfl⟩
    · intro B hB u
      classical
      change B.mem u ≤ (if S.Nonempty then sInf ((fun A : AIFS U ↦ A.mem u) '' S) else 1) ∧
        (if S.Nonempty then sSup ((fun A : AIFS U ↦ A.nonMem u) '' S) else 0) ≤ B.nonMem u
      split_ifs with hS
      · refine ⟨le_csInf (hS.image _) ?_, csSup_le (hS.image _) ?_⟩
        · rintro _ ⟨A, hA, rfl⟩
          exact (hB hA u).1
        · rintro _ ⟨A, hA, rfl⟩
          exact (hB hA u).2
      · exact ⟨B.mem_le_one u, B.nonMem_nonneg u⟩
  top :=
    { mem := fun _ ↦ 1
      nonMem := fun _ ↦ 0
      mem_nonneg := fun _ ↦ zero_le_one
      nonMem_nonneg := fun _ ↦ le_refl 0
      mem_add_nonMem_le_one := fun _ ↦ by norm_num }
  le_top A u := ⟨A.mem_le_one u, A.nonMem_nonneg u⟩
  bot :=
    { mem := fun _ ↦ 0
      nonMem := fun _ ↦ 1
      mem_nonneg := fun _ ↦ le_refl 0
      nonMem_nonneg := fun _ ↦ zero_le_one
      mem_add_nonMem_le_one := fun _ ↦ by norm_num }
  bot_le A u := ⟨A.mem_nonneg u, A.nonMem_le_one u⟩

/-- Default inhabitant `⊥` of `AIFS U`. -/
noncomputable instance instInhabited : Inhabited (AIFS U) := ⟨⊥⟩

/-- Over a nonempty universe `U`, `AIFS U` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty U] : Nontrivial (AIFS U) :=
  let ⟨u₀⟩ := ‹Nonempty U›
  ⟨⊥, ⊤, fun h ↦ by
    have hmem := congr_arg (fun A : AIFS U ↦ A.mem u₀) h
    norm_num [show (⊥ : AIFS U).mem u₀ = 0 from rfl,
      show (⊤ : AIFS U).mem u₀ = 1 from rfl] at hmem⟩

/-- Pointwise characterization of the Atanassov inclusion order on `AIFS U`. -/
@[simp, grind =] lemma le_iff {A B : AIFS U} :
    A ≤ B ↔ ∀ u, A.mem u ≤ B.mem u ∧ B.nonMem u ≤ A.nonMem u := Iff.rfl

/-- The membership grade of `⊥ : AIFS U` is identically `0`. -/
@[simp, grind =] lemma bot_mem (u : U) : (⊥ : AIFS U).mem u = 0 := rfl

/-- The non-membership grade of `⊥ : AIFS U` is identically `1`. -/
@[simp, grind =] lemma bot_nonMem (u : U) : (⊥ : AIFS U).nonMem u = 1 := rfl

/-- The membership grade of `⊤ : AIFS U` is identically `1`. -/
@[simp, grind =] lemma top_mem (u : U) : (⊤ : AIFS U).mem u = 1 := rfl

/-- The non-membership grade of `⊤ : AIFS U` is identically `0`. -/
@[simp, grind =] lemma top_nonMem (u : U) : (⊤ : AIFS U).nonMem u = 0 := rfl

/-- The membership grade of `A ⊔ B` is `A.mem u ⊔ B.mem u`. -/
@[simp, grind =] lemma sup_mem (A B : AIFS U) (u : U) :
    (A ⊔ B).mem u = A.mem u ⊔ B.mem u := rfl

/-- The non-membership grade of `A ⊔ B` is `A.nonMem u ⊓ B.nonMem u`. -/
@[simp, grind =] lemma sup_nonMem (A B : AIFS U) (u : U) :
    (A ⊔ B).nonMem u = A.nonMem u ⊓ B.nonMem u := rfl

/-- The membership grade of `A ⊓ B` is `A.mem u ⊓ B.mem u`. -/
@[simp, grind =] lemma inf_mem (A B : AIFS U) (u : U) :
    (A ⊓ B).mem u = A.mem u ⊓ B.mem u := rfl

/-- The non-membership grade of `A ⊓ B` is `A.nonMem u ⊔ B.nonMem u`. -/
@[simp, grind =] lemma inf_nonMem (A B : AIFS U) (u : U) :
    (A ⊓ B).nonMem u = A.nonMem u ⊔ B.nonMem u := rfl

/-- The membership grade of `sSup S` for a nonempty family `S` is the pointwise supremum of
membership grades. -/
theorem sSup_mem_of_nonempty {S : Set (AIFS U)} (hS : S.Nonempty) (u : U) :
    (sSup S).mem u = sSup ((fun A : AIFS U ↦ A.mem u) '' S) := by
  classical
  change (if S.Nonempty then sSup ((fun A : AIFS U ↦ A.mem u) '' S) else 0) = _
  exact ite_eq_left hS

/-- The non-membership grade of `sSup S` for a nonempty family `S` is the pointwise infimum of
non-membership grades. -/
theorem sSup_nonMem_of_nonempty {S : Set (AIFS U)} (hS : S.Nonempty) (u : U) :
    (sSup S).nonMem u = sInf ((fun A : AIFS U ↦ A.nonMem u) '' S) := by
  classical
  change (if S.Nonempty then sInf ((fun A : AIFS U ↦ A.nonMem u) '' S) else 1) = _
  exact ite_eq_left hS

/-- The membership grade of `sInf S` for a nonempty family `S` is the pointwise infimum of
membership grades. -/
theorem sInf_mem_of_nonempty {S : Set (AIFS U)} (hS : S.Nonempty) (u : U) :
    (sInf S).mem u = sInf ((fun A : AIFS U ↦ A.mem u) '' S) := by
  classical
  change (if S.Nonempty then sInf ((fun A : AIFS U ↦ A.mem u) '' S) else 1) = _
  exact ite_eq_left hS

/-- The non-membership grade of `sInf S` for a nonempty family `S` is the pointwise supremum of
non-membership grades. -/
theorem sInf_nonMem_of_nonempty {S : Set (AIFS U)} (hS : S.Nonempty) (u : U) :
    (sInf S).nonMem u = sSup ((fun A : AIFS U ↦ A.nonMem u) '' S) := by
  classical
  change (if S.Nonempty then sSup ((fun A : AIFS U ↦ A.nonMem u) '' S) else 0) = _
  exact ite_eq_left hS

/-- Atanassov complement reverses the inclusion order. -/
theorem compl_le_compl_iff {A B : AIFS U} :
    A.compl ≤ B.compl ↔ B ≤ A := by
  simp only [le_iff, mem_compl, nonMem_compl]
  exact ⟨fun h u ↦ ⟨(h u).2, (h u).1⟩, fun h u ↦ ⟨(h u).2, (h u).1⟩⟩

/-- Order-reflection characterization for the fuzzy embedding `ofFuzzy`. -/
theorem ofFuzzy_le_iff {f g : U → unitInterval} :
    ofFuzzy f ≤ ofFuzzy g ↔ f ≤ g := by
  simp only [le_iff, mem_ofFuzzy, nonMem_ofFuzzy, sub_le_sub_iff_left, and_self]
  rfl

/-- The canonical order embedding of unit-interval Zadeh fuzzy sets `U → unitInterval` into
`AIFS U`. -/
def ofFuzzyOrderEmbedding : (U → unitInterval) ↪o AIFS U where
  toFun := ofFuzzy
  inj' := ofFuzzy_injective
  map_rel_iff' := ofFuzzy_le_iff

/-- Evaluation of `ofFuzzyOrderEmbedding` coincides with `ofFuzzy`. -/
@[simp, grind =] lemma ofFuzzyOrderEmbedding_apply (f : U → unitInterval) :
    ofFuzzyOrderEmbedding f = ofFuzzy f := rfl

end AIFS

end IntuitionisticFuzzy
