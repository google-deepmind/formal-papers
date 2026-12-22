module

public import PaperLib.Combinatorics.Matroid.Rank

import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Matroid Intersection, Matroid Union, and Covering Theorems

This module develops Edmonds' matroid intersection min–max theorem, the submodular rank-axiom
constructor for finite matroids, binary and `k`-fold matroid unions together with the
Edmonds–Nash-Williams rank formulas, and Edmonds' matroid covering and base packing theorems.

## Main declarations
- `Matroid.Indep.ncard_le_rk_add_rk_sdiff`, `Matroid.Indep.ncard_le_rk_add_rk_compl`,
  `Matroid.exists_common_indep_ncard_eq_rk_add_rk_compl`,
  `Matroid.exists_isGreatest_common_indep_isLeast_rk_add_rk_compl`,
  `Matroid.sSup_common_indep_ncard_eq_sInf_rk_add_rk_compl`,
  `Matroid.exists_common_indep_ncard_eq_iff`: Edmonds' matroid intersection min–max theorem.
- `Matroid.IsMatroidRankOn`, `Matroid.ofSubmodularRank`, `Matroid.ofSubmodularRank_rk_eq`,
  `Matroid.eq_ofSubmodularRank`: finite matroid rank axioms and submodular rank constructor.
- `Matroid.matroidUnion`, `Matroid.matroidUnion_indep_iff`,
  `Matroid.matroidUnion_indep_iff_disjoint`, `Matroid.matroidUnion_rk_le`,
  `Matroid.exists_matroidUnion_rk_eq`, `Matroid.matroidUnion_rk_eq_sInf`: binary matroid union and
  the Nash-Williams subset-rank formula.
- `Matroid.mulUnion`, `Matroid.mulUnion_indep_iff`, `Matroid.mulUnion_indep_iff_pairwiseDisjoint`,
  `Matroid.mulUnion_rk_le`, `Matroid.exists_mulUnion_rk_eq`, `Matroid.mulUnion_rk_eq_sInf`:
  `k`-fold matroid union and its subset-rank formula.
- `Matroid.exists_indep_iUnion_eq_ground_iff`, `Matroid.exists_pairwiseDisjoint_isBase_iff`:
  Edmonds' matroid covering theorem and base packing theorem.

## References

* Mateja Šajna, Andrew Wagner, *Covering hypergraphs are eulerian*, arXiv:2101.04561 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function
open scoped Function

namespace Matroid

/-! ### 1. Edmonds' Matroid Intersection Min–Max Theorem -/

section Intersection

variable {α : Type*} {M₁ M₂ : Matroid α} {I X : Set α}

/-- Weak duality for matroid intersection under setwise finite-rank assumptions: if `I` is
independent in both `M₁` and `M₂`, `X` has finite rank in `M₁`, and `M₁.E \ X` has finite rank in
`M₂`, then `I.ncard ≤ M₁.rk X + M₂.rk (M₁.E \ X)`. -/
lemma Indep.ncard_le_rk_add_rk_sdiff (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    (hX₁ : M₁.IsRkFinite X) (hX₂ : M₂.IsRkFinite (M₁.E \ X)) :
    I.ncard ≤ M₁.rk X + M₂.rk (M₁.E \ X) := by
  have hIX_ind : M₁.Indep (I ∩ X) := hI₁.inter_right X
  have hIsdiff_ind : M₂.Indep (I \ X) := hI₂.sdiff X
  have hIsdiff_sub : I \ X ⊆ M₁.E \ X := sdiff_subset_sdiff_left hI₁.subset_ground
  have hIfin : I.Finite := sdiff_union_inter I X ▸
    (hIsdiff_ind.finite_of_isRkFinite (hX₂.subset hIsdiff_sub)).union
      (hIX_ind.finite_of_isRkFinite (hX₁.subset inter_subset_right))
  rw [← ncard_inter_add_ncard_sdiff_eq_ncard I X hIfin,
    ← hIX_ind.rk_eq_ncard, ← hIsdiff_ind.rk_eq_ncard]
  exact add_le_add (rk_mono_of_isRkFinite hX₁ inter_subset_right)
    (rk_mono_of_isRkFinite hX₂ hIsdiff_sub)

/-- Weak duality for matroid intersection when `M₁` is finite (`M₂` and `X` arbitrary): every
common independent set `I` of `M₁` and `M₂` satisfies `I.ncard ≤ M₁.rk X + M₂.rk (M₁.E \ X)`. -/
lemma Indep.ncard_le_rk_add_rk_compl [M₁.Finite] (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    (X : Set α) : I.ncard ≤ M₁.rk X + M₂.rk (M₁.E \ X) :=
  hI₁.ncard_le_rk_add_rk_sdiff hI₂ (M₁.isRkFinite_set X)
    (M₂.isRkFinite_of_finite M₁.ground_finite.sdiff)

private lemma rk_eq_zero_of_forall_not_isNonloop {M : Matroid α} {S : Set α}
    (h : ∀ e ∈ S, ¬ M.IsNonloop e) : M.rk S = 0 := by
  obtain ⟨J, hJ⟩ := M.exists_isBasis' S
  have hJempty : J = ∅ := eq_empty_iff_forall_notMem.mpr fun e heJ ↦
    h e (hJ.subset heJ) (indep_singleton.mp (hJ.indep.subset (singleton_subset_iff.mpr heJ)))
  rw [hJ.rk_eq_ncard, hJempty, ncard_empty]

private lemma exists_common_indep_ge_of_forall_le_rk_add_rk :
    ∀ n : ℕ, ∀ (M₁ M₂ : Matroid α) [M₁.Finite], M₁.E.ncard = n →
      ∀ k : ℕ, (∀ X ⊆ M₁.E, k ≤ M₁.rk X + M₂.rk (M₁.E \ X)) →
        ∃ I, M₁.Indep I ∧ M₂.Indep I ∧ k ≤ I.ncard := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M₁ M₂ _ hn k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨∅, M₁.empty_indep, M₂.empty_indep, Nat.zero_le _⟩
    have hex_nonloop : ∃ e ∈ M₁.E, M₁.IsNonloop e ∧ M₂.IsNonloop e := by
      by_contra! hloop
      let X₀ : Set α := {e ∈ M₁.E | ¬ M₁.IsNonloop e}
      have hr₁ : M₁.rk X₀ = 0 := rk_eq_zero_of_forall_not_isNonloop fun _ h ↦ h.2
      have hr₂ : M₂.rk (M₁.E \ X₀) = 0 := rk_eq_zero_of_forall_not_isNonloop fun e he ↦
        hloop e he.1 (by_contra fun hnot ↦ he.2 ⟨he.1, hnot⟩)
      have hle := hk X₀ fun _ h ↦ h.1
      omega
    obtain ⟨e, heE, he₁, he₂⟩ := hex_nonloop
    have hn_lt : (M₁.E \ {e}).ncard < n := hn ▸ ncard_sdiff_singleton_lt_of_mem heE M₁.ground_finite
    by_cases hdel : ∀ X ⊆ (M₁ ＼ {e}).E,
        k ≤ (M₁ ＼ {e}).rk X + (M₂ ＼ {e}).rk ((M₁ ＼ {e}).E \ X)
    · obtain ⟨I, hI₁, hI₂, hIk⟩ := ih _ hn_lt (M₁ ＼ {e}) (M₂ ＼ {e}) (by rw [delete_ground]) k hdel
      exact ⟨I, hI₁.of_delete, hI₂.of_delete, hIk⟩
    push Not at hdel
    obtain ⟨X, hXE', hXlt⟩ := hdel
    rw [delete_ground] at hXE' hXlt
    have heX : e ∉ X := fun h ↦ (hXE' h).2 rfl
    have hX_compl : ((M₁.E \ {e}) \ X) \ {e} = M₁.E \ insert e X := by
      ext z; simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]; tauto
    rw [delete_rk_eq, delete_rk_eq, sdiff_singleton_eq_self heX, hX_compl] at hXlt
    have hcon : ∀ Y ⊆ (M₁ ／ {e}).E,
        k - 1 ≤ (M₁ ／ {e}).rk Y + (M₂ ／ {e}).rk ((M₁ ／ {e}).E \ Y) := by
      intro Y hYE'
      rw [contract_ground] at hYE' ⊢
      have heY : e ∉ Y := fun h ↦ (hYE' h).2 rfl
      have hY_compl_union : ((M₁.E \ {e}) \ Y) ∪ {e} = M₁.E \ Y := by
        ext z; simp only [mem_union, mem_sdiff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h' ↦ ⟨h'.1.1, h'.2⟩) (fun hze ↦ ⟨hze ▸ heE, hze ▸ heY⟩),
          fun h ↦ (eq_or_ne z e).elim Or.inr fun hne ↦ Or.inl ⟨⟨h.1, hne⟩, h.2⟩⟩
      have hc₁ : (M₁ ／ {e}).rk Y + 1 = M₁.rk (insert e Y) := by
        have hrk₁ : M₁.rk {e} = 1 := by rw [he₁.indep.rk_eq_ncard, ncard_singleton]
        rw [← hrk₁, ← union_singleton]; exact M₁.contract_rk_add_rk_eq {e} Y
      have hc₂ : (M₂ ／ {e}).rk ((M₁.E \ {e}) \ Y) + 1 = M₂.rk (M₁.E \ Y) := by
        have hrk₂ : M₂.rk {e} = 1 := by rw [he₂.indep.rk_eq_ncard, ncard_singleton]
        rw [← hrk₂, ← hY_compl_union]
        exact contract_rk_add_rk (M₂.isRkFinite_of_finite (finite_singleton e))
          (M₂.isRkFinite_of_finite M₁.ground_finite.sdiff.sdiff)
      have hsub₁ : M₁.rk (X ∩ Y) + M₁.rk (insert e (X ∪ Y)) ≤ M₁.rk X + M₁.rk (insert e Y) := by
        have hinter : X ∩ insert e Y = X ∩ Y := by
          ext z; simp only [mem_inter_iff, mem_insert_iff]
          exact ⟨fun ⟨hzX, h⟩ ↦ ⟨hzX, h.elim (fun hze ↦ (heX (hze ▸ hzX)).elim) id⟩,
            fun ⟨hzX, hzY⟩ ↦ ⟨hzX, Or.inr hzY⟩⟩
        rw [← hinter, ← union_insert]; exact M₁.rk_submod X (insert e Y)
      have hsub₂ : M₂.rk (M₁.E \ insert e (X ∪ Y)) + M₂.rk (M₁.E \ (X ∩ Y)) ≤
          M₂.rk (M₁.E \ insert e X) + M₂.rk (M₁.E \ Y) := by
        have hinter : (M₁.E \ insert e X) ∩ (M₁.E \ Y) = M₁.E \ insert e (X ∪ Y) := by
          ext z; simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]; tauto
        have hunion : (M₁.E \ insert e X) ∪ (M₁.E \ Y) = M₁.E \ (X ∩ Y) := by
          ext z; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff]
          exact ⟨fun h ↦ h.elim (fun h₁ ↦ ⟨h₁.1, fun h₂ ↦ h₁.2 (Or.inr h₂.1)⟩)
              (fun h₁ ↦ ⟨h₁.1, fun h₂ ↦ h₁.2 h₂.2⟩),
            fun ⟨hzE, hnot⟩ ↦ (em (z ∈ Y)).elim
              (fun hzY ↦ Or.inl ⟨hzE, fun h ↦ h.elim (fun hze ↦ heY (hze ▸ hzY))
                fun hzX ↦ hnot ⟨hzX, hzY⟩⟩) (fun hzY ↦ Or.inr ⟨hzE, hzY⟩)⟩
        rw [← hinter, ← hunion]
        exact rk_inter_add_rk_union_le (M₂.isRkFinite_of_finite M₁.ground_finite.sdiff)
          (M₂.isRkFinite_of_finite M₁.ground_finite.sdiff)
      have hcut₁ := hk (X ∩ Y) (inter_subset_left.trans (hXE'.trans sdiff_subset))
      have hcut₂ := hk (insert e (X ∪ Y))
        (insert_subset heE (union_subset (hXE'.trans sdiff_subset) (hYE'.trans sdiff_subset)))
      omega
    obtain ⟨J, hJ₁, hJ₂, hJk⟩ := ih _ hn_lt (M₁ ／ {e}) (M₂ ／ {e})
      (by rw [contract_ground]) (k - 1) hcon
    obtain ⟨heJ, hJ₁_ins⟩ := he₁.contractElem_indep_iff.mp hJ₁
    refine ⟨insert e J, hJ₁_ins, (he₂.contractElem_indep_iff.mp hJ₂).2, ?_⟩
    rw [ncard_insert_of_notMem heJ ((M₁ ／ {e}).set_finite J hJ₁.subset_ground)]; omega

/-- **Edmonds' Matroid Intersection Min–Max Theorem**: for any finite matroid `M₁` and any matroid
`M₂` on `α`, there exist a common independent set `I` of `M₁` and `M₂` and a subset `X ⊆ M₁.E`
such that `I.ncard = M₁.rk X + M₂.rk (M₁.E \ X)`. -/
theorem exists_common_indep_ncard_eq_rk_add_rk_compl (M₁ M₂ : Matroid α) [M₁.Finite] :
    ∃ I X, M₁.Indep I ∧ M₂.Indep I ∧ X ⊆ M₁.E ∧ I.ncard = M₁.rk X + M₂.rk (M₁.E \ X) := by
  let S : Set ℕ := (fun X ↦ M₁.rk X + M₂.rk (M₁.E \ X)) '' {X | X ⊆ M₁.E}
  obtain ⟨X₀, hX₀E, hX₀_eq⟩ := Nat.sInf_mem (⟨_, ∅, empty_subset _, rfl⟩ : S.Nonempty)
  obtain ⟨I, hI₁, hI₂, hIk⟩ := exists_common_indep_ge_of_forall_le_rk_add_rk M₁.E.ncard M₁ M₂ rfl
    (sInf S) fun X hXE ↦ Nat.sInf_le ⟨X, hXE, rfl⟩
  exact ⟨I, X₀, hI₁, hI₂, hX₀E, le_antisymm (hI₁.ncard_le_rk_add_rk_compl hI₂ X₀)
    (hX₀_eq.trans_le hIk)⟩

/-- Attainment form of Edmonds' matroid intersection theorem via `IsGreatest` and `IsLeast`. -/
theorem exists_isGreatest_common_indep_isLeast_rk_add_rk_compl (M₁ M₂ : Matroid α) [M₁.Finite] :
    ∃ k, IsGreatest (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) k ∧
      IsLeast ((fun X ↦ M₁.rk X + M₂.rk (M₁.E \ X)) '' {X | X ⊆ M₁.E}) k := by
  obtain ⟨I, X, hI₁, hI₂, hXE, heq⟩ := exists_common_indep_ncard_eq_rk_add_rk_compl M₁ M₂
  refine ⟨I.ncard, ⟨⟨I, ⟨hI₁, hI₂⟩, rfl⟩, ?_⟩, ⟨⟨X, hXE, heq.symm⟩, ?_⟩⟩
  · rintro _ ⟨J, ⟨hJ₁, hJ₂⟩, rfl⟩; exact (hJ₁.ncard_le_rk_add_rk_compl hJ₂ X).trans_eq heq.symm
  · rintro _ ⟨Y, _, rfl⟩; exact hI₁.ncard_le_rk_add_rk_compl hI₂ Y

/-- Extremal `sSup = sInf` form of Edmonds' matroid intersection min–max theorem. -/
theorem sSup_common_indep_ncard_eq_sInf_rk_add_rk_compl (M₁ M₂ : Matroid α) [M₁.Finite] :
    sSup (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) =
      sInf ((fun X ↦ M₁.rk X + M₂.rk (M₁.E \ X)) '' {X | X ⊆ M₁.E}) := by
  obtain ⟨k, hmax, hmin⟩ := exists_isGreatest_common_indep_isLeast_rk_add_rk_compl M₁ M₂
  rw [hmax.csSup_eq, hmin.csInf_eq]

/-- Necessary and sufficient condition for two matroids (with `M₁` finite) to admit a common
independent set of cardinality `k`. -/
theorem exists_common_indep_ncard_eq_iff (M₁ M₂ : Matroid α) [M₁.Finite] (k : ℕ) :
    (∃ I, M₁.Indep I ∧ M₂.Indep I ∧ I.ncard = k) ↔
      ∀ X ⊆ M₁.E, k ≤ M₁.rk X + M₂.rk (M₁.E \ X) := by
  refine ⟨fun ⟨I, hI₁, hI₂, hIk⟩ X _ ↦ hIk ▸ hI₁.ncard_le_rk_add_rk_compl hI₂ X, fun hk ↦ ?_⟩
  obtain ⟨J, hJ₁, hJ₂, hJk⟩ := exists_common_indep_ge_of_forall_le_rk_add_rk M₁.E.ncard M₁ M₂ rfl
    k hk
  obtain ⟨I, hIJ, hIk⟩ := exists_subset_card_eq hJk
  exact ⟨I, hJ₁.subset hIJ, hJ₂.subset hIJ, hIk⟩

end Intersection

/-! ### 2. Submodular Rank Construction -/

section SubmodularRank

variable {α : Type*} {E X Y : Set α} {g : Set α → ℕ} {e : α}

/-- Predicate asserting that `g : Set α → ℕ` satisfies the finite matroid rank axioms on `E`:
normalization (`g ∅ = 0`), monotonicity and unit increase under single-element insertion inside `E`
(`g X ≤ g (insert e X) ≤ g X + 1` for `X ⊆ E` and `e ∈ E`), and submodularity on subsets of `E`
(`g (X ∩ Y) + g (X ∪ Y) ≤ g X + g Y` for `X, Y ⊆ E`). -/
def IsMatroidRankOn (E : Set α) (g : Set α → ℕ) : Prop :=
  g ∅ = 0 ∧
    (∀ X ⊆ E, ∀ e ∈ E, g X ≤ g (insert e X) ∧ g (insert e X) ≤ g X + 1) ∧
    ∀ X ⊆ E, ∀ Y ⊆ E, g (X ∩ Y) + g (X ∪ Y) ≤ g X + g Y

/-- Unfolded definition of `Matroid.IsMatroidRankOn`. -/
lemma isMatroidRankOn_def (E : Set α) (g : Set α → ℕ) :
    IsMatroidRankOn E g ↔
      g ∅ = 0 ∧
        (∀ X ⊆ E, ∀ e ∈ E, g X ≤ g (insert e X) ∧ g (insert e X) ≤ g X + 1) ∧
        ∀ X ⊆ E, ∀ Y ⊆ E, g (X ∩ Y) + g (X ∪ Y) ≤ g X + g Y := Iff.rfl

/-- Normalization `g ∅ = 0` for a matroid rank function on `E`. -/
lemma IsMatroidRankOn.empty (hg : IsMatroidRankOn E g) : g ∅ = 0 := hg.1

/-- Single-element insertion monotonicity `g X ≤ g (insert e X)` on `E`. -/
lemma IsMatroidRankOn.le_insert (hg : IsMatroidRankOn E g) (hX : X ⊆ E) (he : e ∈ E) :
    g X ≤ g (insert e X) := (hg.2.1 X hX e he).1

/-- Unit-increase bound `g (insert e X) ≤ g X + 1` on `E`. -/
lemma IsMatroidRankOn.insert_le (hg : IsMatroidRankOn E g) (hX : X ⊆ E) (he : e ∈ E) :
    g (insert e X) ≤ g X + 1 := (hg.2.1 X hX e he).2

/-- Submodular inequality `g (X ∩ Y) + g (X ∪ Y) ≤ g X + g Y` on subsets of `E`. -/
lemma IsMatroidRankOn.submod (hg : IsMatroidRankOn E g) (hX : X ⊆ E) (hY : Y ⊆ E) :
    g (X ∩ Y) + g (X ∪ Y) ≤ g X + g Y := hg.2.2 X hX Y hY

private lemma IsMatroidRankOn.union_bounds_of_finite (hg : IsMatroidRankOn E g) (hX : X ⊆ E)
    {D : Set α} (hD : D.Finite) :
    D ⊆ E → g X ≤ g (X ∪ D) ∧ g (X ∪ D) ≤ g X + D.ncard := by
  induction D, hD using Set.Finite.induction_on with
  | empty => intro _; simp
  | @insert a s has hs ih =>
    intro haE
    have hsE : s ⊆ E := (subset_insert a s).trans haE
    have ha_mem : a ∈ E := haE (mem_insert a s)
    obtain ⟨hle, hadd⟩ := ih hsE
    have hXuE : X ∪ s ⊆ E := union_subset hX hsE
    rw [union_insert, ncard_insert_of_notMem has hs]
    have hins := hg.insert_le hXuE ha_mem
    exact ⟨hle.trans (hg.le_insert hXuE ha_mem), by omega⟩

/-- Monotonicity of `g` along `X ⊆ Y ⊆ E` when `Y \ X` is finite. -/
lemma IsMatroidRankOn.mono (hg : IsMatroidRankOn E g) (hXY : X ⊆ Y) (hYE : Y ⊆ E)
    (hfin : (Y \ X).Finite) : g X ≤ g Y := by
  have h := (hg.union_bounds_of_finite (hXY.trans hYE) hfin (sdiff_subset.trans hYE)).1
  rwa [union_sdiff_cancel hXY] at h

/-- Subadditivity bound `g Y ≤ g X + (Y \ X).ncard` along `X ⊆ Y ⊆ E` when `Y \ X` is finite. -/
lemma IsMatroidRankOn.le_add_ncard_sdiff (hg : IsMatroidRankOn E g) (hXY : X ⊆ Y) (hYE : Y ⊆ E)
    (hfin : (Y \ X).Finite) : g Y ≤ g X + (Y \ X).ncard := by
  have h := (hg.union_bounds_of_finite (hXY.trans hYE) hfin (sdiff_subset.trans hYE)).2
  rwa [union_sdiff_cancel hXY] at h

/-- Cardinality upper bound `g X ≤ X.ncard` for every finite subset `X ⊆ E`. -/
lemma IsMatroidRankOn.le_ncard (hg : IsMatroidRankOn E g) (hXE : X ⊆ E) (hfin : X.Finite) :
    g X ≤ X.ncard := by
  simpa [hg.empty] using hg.le_add_ncard_sdiff (empty_subset X) hXE (by simpa using hfin)

/-- The identically zero function satisfies `IsMatroidRankOn E` on every set `E`. -/
@[simp] lemma isMatroidRankOn_zero (E : Set α) : IsMatroidRankOn E (fun _ ↦ 0) :=
  ⟨rfl, fun _ _ _ _ ↦ ⟨le_rfl, Nat.zero_le 1⟩, fun _ _ _ _ ↦ le_rfl⟩

/-- The natural-number subset rank `M.rk` of any finite-rank matroid `M` satisfies
`IsMatroidRankOn M.E M.rk`. -/
theorem isMatroidRankOn_rk (M : Matroid α) [RankFinite M] : IsMatroidRankOn M.E M.rk :=
  ⟨M.rk_empty,
    fun X _ e _ ↦ ⟨M.rk_mono (subset_insert e X), rk_insert_le (M.isRkFinite_set X) e⟩,
    fun X _ Y _ ↦ M.rk_submod X Y⟩

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exist a finite nonempty ground set
`E` and a rank function `g` with `g E ≠ 0` satisfying `IsMatroidRankOn E g`. -/
theorem exists_isMatroidRankOn_nonempty (α : Type*) [Nontrivial α] :
    ∃ (E : Set α) (g : Set α → ℕ), E.Nonempty ∧ E.Finite ∧ g E ≠ 0 ∧ IsMatroidRankOn E g := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := freeOn {a, b}
  have hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let _ : M.Finite := ⟨hfin⟩
  refine ⟨{a, b}, M.rk, ⟨a, mem_insert a {b}⟩, hfin, ?_, isMatroidRankOn_rk M⟩
  rw [(freeOn_indep Subset.rfl).rk_eq_ncard, ncard_pair hab]; omega

/-- Non-tautology witness: on any nontrivial carrier `α`, there exist a finite nonempty ground set
`E` and a normalized function `g` (`g ∅ = 0`) failing `IsMatroidRankOn E g`. -/
theorem exists_not_isMatroidRankOn (α : Type*) [Nontrivial α] :
    ∃ (E : Set α) (g : Set α → ℕ), E.Nonempty ∧ E.Finite ∧ g ∅ = 0 ∧ ¬ IsMatroidRankOn E g := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let g : Set α → ℕ := fun X ↦ if a ∈ X ∧ b ∈ X then 2 else 0
  refine ⟨{a, b}, g, ⟨a, mem_insert a {b}⟩, (finite_singleton b).insert a, by simp [g], fun hg ↦ ?_⟩
  have hsub := hg.submod (singleton_subset_iff.mpr (mem_insert a {b}))
    (singleton_subset_iff.mpr (mem_insert_of_mem a (mem_singleton b)))
  have ha : g {a} = 0 := by simp [g, hab.symm]
  have hb : g {b} = 0 := by simp [g, hab]
  have hab_eq : g ({a} ∪ {b}) = 2 := by simp [g]
  omega

private lemma IsMatroidRankOn.union_eq_of_forall_insert_eq (hE : E.Finite)
    (hg : IsMatroidRankOn E g) {I S : Set α} (hIE : I ⊆ E) (hSE : S ⊆ E)
    (hins : ∀ e ∈ S, g (insert e I) = g I) : g (I ∪ S) = g I := by
  have hSfin : S.Finite := hE.subset hSE
  induction S, hSfin using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    have hsE : s ⊆ E := (subset_insert a s).trans hSE
    have h_ih : g (I ∪ s) = g I := ih hsE (fun e he ↦ hins e (mem_insert_of_mem a he))
    have ha_eq : g (insert a I) = g I := hins a (mem_insert a s)
    have hIsE : I ∪ s ⊆ E := union_subset hIE hsE
    have hsub := hg.submod hIsE (insert_subset (hSE (mem_insert a s)) hIE)
    have h_inter_ge : g I ≤ g ((I ∪ s) ∩ insert a I) :=
      hg.mono (subset_inter subset_union_left (subset_insert a I))
        (inter_subset_left.trans hIsE) ((hE.subset (inter_subset_left.trans hIsE)).sdiff)
    have h_union_eq : (I ∪ s) ∪ insert a I = I ∪ insert a s := by
      ext z; simp only [mem_union, mem_insert_iff]; tauto
    rw [h_union_eq] at hsub
    have h_union_ge : g I ≤ g (I ∪ insert a s) :=
      hg.mono subset_union_left (union_subset hIE hSE) ((hE.subset (union_subset hIE hSE)).sdiff)
    omega

/-- Construct the finite matroid on `E` induced by a normalized, monotone, unit-increase submodular
function `g : Set α → ℕ`, whose independent sets are `{I ⊆ E | g I = I.ncard}`. -/
def ofSubmodularRank {E : Set α} (hE : E.Finite) (g : Set α → ℕ) (hg : IsMatroidRankOn E g) :
    Matroid α :=
  (IndepMatroid.ofFinite hE (fun I ↦ I ⊆ E ∧ g I = I.ncard)
    ⟨empty_subset E, by rw [hg.empty, ncard_empty]⟩
    (fun {I J} ⟨hJE, hJeq⟩ hIJ ↦ by
      have hIE : I ⊆ E := hIJ.trans hJE
      have hJfin : J.Finite := hE.subset hJE
      have h_le := hg.le_ncard hIE (hE.subset hIE)
      have h_sdiff := hg.le_add_ncard_sdiff hIJ hJE hJfin.sdiff
      have h_card := ncard_sdiff_add_ncard_of_subset hIJ hJfin
      exact ⟨hIE, by omega⟩)
    (fun {I J} ⟨hIE, hIeq⟩ ⟨hJE, hJeq⟩ hlt ↦ by
      by_contra! hno
      have hins : ∀ e ∈ J, g (insert e I) = g I := fun e heJ ↦ by
        by_cases heI : e ∈ I
        · rw [insert_eq_of_mem heI]
        · have heE : e ∈ E := hJE heJ
          have h_not_eq := hno e heJ heI (insert_subset heE hIE)
          rw [ncard_insert_of_notMem heI (hE.subset hIE)] at h_not_eq
          have h₁ := hg.le_insert hIE heE
          have h₂ := hg.insert_le hIE heE
          omega
      have hunion := hg.union_eq_of_forall_insert_eq hE hIE hJE hins
      have hJ_le :=
        hg.mono subset_union_right (union_subset hIE hJE) ((hE.subset (union_subset hIE hJE)).sdiff)
      omega)
    (fun _ hI ↦ hI.1)).matroid

/-- Ground set of `ofSubmodularRank hE g hg`. -/
@[simp, grind =] theorem ofSubmodularRank_ground {E : Set α} (hE : E.Finite) (g : Set α → ℕ)
    (hg : IsMatroidRankOn E g) : (ofSubmodularRank hE g hg).E = E := by rfl

/-- The matroid constructed via `ofSubmodularRank` on a finite set `E` is finite. -/
instance instFiniteOfSubmodularRank {E : Set α} (hE : E.Finite) (g : Set α → ℕ)
    (hg : IsMatroidRankOn E g) : (ofSubmodularRank hE g hg).Finite := ⟨hE⟩

/-- Independence characterization of `ofSubmodularRank hE g hg`. -/
@[simp, grind =] theorem ofSubmodularRank_indep_iff {E : Set α} {hE : E.Finite} {g : Set α → ℕ}
    {hg : IsMatroidRankOn E g} {I : Set α} :
    (ofSubmodularRank hE g hg).Indep I ↔ I ⊆ E ∧ g I = I.ncard := Iff.rfl

/-- The natural-number subset rank of `ofSubmodularRank hE g hg` agrees with `g` on all subsets
`X ⊆ E`. -/
@[simp] theorem ofSubmodularRank_rk_eq {E : Set α} {hE : E.Finite} {g : Set α → ℕ}
    {hg : IsMatroidRankOn E g} {X : Set α} (hX : X ⊆ E) :
    (ofSubmodularRank hE g hg).rk X = g X := by
  let M := ofSubmodularRank hE g hg
  obtain ⟨I, hI⟩ := M.exists_isBasis X
  obtain ⟨hIE, hIeq⟩ := ofSubmodularRank_indep_iff.mp hI.indep
  have hins : ∀ e ∈ X, g (insert e I) = g I := fun e heX ↦ by
    by_cases heI : e ∈ I
    · rw [insert_eq_of_mem heI]
    · have hnot_indep : ¬ M.Indep (insert e I) := fun hind ↦
        heI (hI.mem_of_insert_indep heX hind)
      rw [ofSubmodularRank_indep_iff, and_iff_right (insert_subset (hX heX) hIE),
        ncard_insert_of_notMem heI (hE.subset hIE)] at hnot_indep
      have h₁ := hg.le_insert hIE (hX heX)
      have h₂ := hg.insert_le hIE (hX heX)
      omega
  have hunion := hg.union_eq_of_forall_insert_eq hE hIE hX hins
  rw [union_eq_self_of_subset_left hI.subset] at hunion
  rw [hI.rk_eq_ncard, ← hIeq, ← hunion]

/-- For an arbitrary set `X : Set α`, `(ofSubmodularRank hE g hg).rk X = g (X ∩ E)`. -/
theorem ofSubmodularRank_rk_eq' {E : Set α} (hE : E.Finite) (g : Set α → ℕ)
    (hg : IsMatroidRankOn E g) (X : Set α) :
    (ofSubmodularRank hE g hg).rk X = g (X ∩ E) := by
  rw [← rk_inter_ground, ofSubmodularRank_ground, ofSubmodularRank_rk_eq inter_subset_right]

/-- The ambient natural-number rank of `ofSubmodularRank hE g hg` equals `g E`. -/
@[simp] theorem ofSubmodularRank_rank_eq {E : Set α} (hE : E.Finite) (g : Set α → ℕ)
    (hg : IsMatroidRankOn E g) : (ofSubmodularRank hE g hg).rank = g E := by
  rw [← rk_ground, ofSubmodularRank_ground, ofSubmodularRank_rk_eq Subset.rfl]

/-- Every finite matroid `M` is uniquely recovered from its natural-number subset-rank function
`M.rk` via `ofSubmodularRank`. -/
theorem eq_ofSubmodularRank (M : Matroid α) [M.Finite] :
    M = ofSubmodularRank M.ground_finite M.rk (isMatroidRankOn_rk M) := by
  refine ext_indep rfl fun I (hIE : I ⊆ M.E) ↦ ?_
  rw [ofSubmodularRank_indep_iff, and_iff_right hIE]
  refine ⟨Indep.rk_eq_ncard, fun heq ↦ ?_⟩
  obtain ⟨J, hJ⟩ := M.exists_isBasis I
  exact (eq_of_subset_of_ncard_le hJ.subset
    (by rw [← hJ.rk_eq_ncard, heq]) (M.set_finite I hIE)) ▸ hJ.indep

end SubmodularRank

/-! ### 3. Binary Matroid Union and the Nash-Williams Rank Formula -/

section MatroidUnion

variable {α : Type*}

private noncomputable def unionRankFun (M₁ M₂ : Matroid α) (Y : Set α) : ℕ :=
  sInf ((fun A ↦ M₁.rk A + M₂.rk A + (Y \ A).ncard) '' {A | A ⊆ Y})

private lemma unionRankFun_le (M₁ M₂ : Matroid α) {Y A : Set α} (hA : A ⊆ Y) :
    unionRankFun M₁ M₂ Y ≤ M₁.rk A + M₂.rk A + (Y \ A).ncard := Nat.sInf_le ⟨A, hA, rfl⟩

private lemma exists_unionRankFun_eq (M₁ M₂ : Matroid α) (Y : Set α) :
    ∃ A ⊆ Y, unionRankFun M₁ M₂ Y = M₁.rk A + M₂.rk A + (Y \ A).ncard := by
  obtain ⟨A, hAY, hAeq⟩ := Nat.sInf_mem
    (⟨_, ∅, empty_subset Y, rfl⟩ :
      ((fun A ↦ M₁.rk A + M₂.rk A + (Y \ A).ncard) '' {A | A ⊆ Y}).Nonempty)
  exact ⟨A, hAY, hAeq.symm⟩

private lemma isMatroidRankOn_unionRankFun (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] :
    IsMatroidRankOn (M₁.E ∪ M₂.E) (unionRankFun M₁ M₂) := by
  have hE : (M₁.E ∪ M₂.E).Finite := M₁.ground_finite.union M₂.ground_finite
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.eq_zero_of_le_zero ((unionRankFun_le M₁ M₂ (empty_subset ∅)).trans_eq ?_)
    rw [M₁.rk_empty, M₂.rk_empty, sdiff_self, ncard_empty]
  · intro Y hYE e _
    have hYfin : Y.Finite := hE.subset hYE
    constructor
    · obtain ⟨B, _, hBeq⟩ := exists_unionRankFun_eq M₁ M₂ (insert e Y)
      have hle := unionRankFun_le M₁ M₂ (inter_subset_right : B ∩ Y ⊆ Y)
      have hsdiff : Y \ (B ∩ Y) = Y \ B := by ext z; simp only [mem_sdiff, mem_inter_iff]; tauto
      rw [hsdiff] at hle
      have hr₁ := M₁.rk_mono (inter_subset_left : B ∩ Y ⊆ B)
      have hr₂ := M₂.rk_mono (inter_subset_left : B ∩ Y ⊆ B)
      have hcard := ncard_le_ncard (sdiff_subset_sdiff_left (subset_insert e Y))
        (hYfin.insert e).sdiff (s := Y \ B)
      omega
    · obtain ⟨A, hAY, hAeq⟩ := exists_unionRankFun_eq M₁ M₂ Y
      have hle := unionRankFun_le M₁ M₂ (hAY.trans (subset_insert e Y))
      have hsdiff_sub : insert e Y \ A ⊆ insert e (Y \ A) := fun z hz ↦
        hz.1.elim (fun h ↦ h ▸ mem_insert e (Y \ A)) (fun hzY ↦ mem_insert_of_mem e ⟨hzY, hz.2⟩)
      have hcard := (ncard_le_ncard hsdiff_sub (hYfin.sdiff.insert e)).trans
        (ncard_insert_le e (Y \ A))
      omega
  · intro Y₁ hY₁E Y₂ hY₂E
    obtain ⟨A₁, hA₁, hA₁eq⟩ := exists_unionRankFun_eq M₁ M₂ Y₁
    obtain ⟨A₂, hA₂, hA₂eq⟩ := exists_unionRankFun_eq M₁ M₂ Y₂
    have hle₁ := unionRankFun_le M₁ M₂ (inter_subset_inter hA₁ hA₂)
    have hle₂ := unionRankFun_le M₁ M₂ (union_subset_union hA₁ hA₂)
    have hsub₁ := M₁.rk_submod A₁ A₂
    have hsub₂ := M₂.rk_submod A₁ A₂
    have hD₁fin : (Y₁ \ A₁).Finite := (hE.subset hY₁E).sdiff
    have hD₂fin : (Y₂ \ A₂).Finite := (hE.subset hY₂E).sdiff
    have hU_sub : (Y₁ ∩ Y₂) \ (A₁ ∩ A₂) ⊆ (Y₁ \ A₁) ∪ (Y₂ \ A₂) := fun z hz ↦ by
      by_cases hzA₁ : z ∈ A₁
      · exact Or.inr ⟨hz.1.2, fun hzA₂ ↦ hz.2 ⟨hzA₁, hzA₂⟩⟩
      · exact Or.inl ⟨hz.1.1, hzA₁⟩
    have hV_sub : (Y₁ ∪ Y₂) \ (A₁ ∪ A₂) ⊆ (Y₁ \ A₁) ∪ (Y₂ \ A₂) := fun z hz ↦
      hz.1.elim (fun h ↦ Or.inl ⟨h, fun hA ↦ hz.2 (Or.inl hA)⟩)
        (fun h ↦ Or.inr ⟨h, fun hA ↦ hz.2 (Or.inr hA)⟩)
    have hUV_inter :
        ((Y₁ ∩ Y₂) \ (A₁ ∩ A₂)) ∩ ((Y₁ ∪ Y₂) \ (A₁ ∪ A₂)) ⊆ (Y₁ \ A₁) ∩ (Y₂ \ A₂) :=
      fun z hz ↦ ⟨⟨hz.1.1.1, fun h ↦ hz.2.2 (Or.inl h)⟩, ⟨hz.1.1.2, fun h ↦ hz.2.2 (Or.inr h)⟩⟩
    have hcard_UV :
        ((Y₁ ∩ Y₂) \ (A₁ ∩ A₂)).ncard + ((Y₁ ∪ Y₂) \ (A₁ ∪ A₂)).ncard ≤
          (Y₁ \ A₁).ncard + (Y₂ \ A₂).ncard := by
      rw [← ncard_inter_add_ncard_union _ _
          ((hD₁fin.union hD₂fin).subset hU_sub) ((hD₁fin.union hD₂fin).subset hV_sub),
        ← ncard_inter_add_ncard_union (Y₁ \ A₁) (Y₂ \ A₂) hD₁fin hD₂fin]
      exact add_le_add (ncard_le_ncard hUV_inter (hD₁fin.inter_of_left _))
        (ncard_le_ncard (union_subset hU_sub hV_sub) (hD₁fin.union hD₂fin))
    omega

/-- Binary **matroid union** `M₁.matroidUnion M₂` of two finite matroids `M₁` and `M₂` on `α`,
constructed on ground set `M₁.E ∪ M₂.E` via the Nash-Williams submodular rank function. -/
noncomputable def matroidUnion (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] : Matroid α :=
  ofSubmodularRank (M₁.ground_finite.union M₂.ground_finite)
    (fun Y ↦ sInf ((fun A ↦ M₁.rk A + M₂.rk A + (Y \ A).ncard) '' {A | A ⊆ Y}))
    (by exact isMatroidRankOn_unionRankFun M₁ M₂)

/-- Ground set of `M₁.matroidUnion M₂`. -/
@[simp, grind =] theorem matroidUnion_ground (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] :
    (M₁.matroidUnion M₂).E = M₁.E ∪ M₂.E := by rfl

/-- The union of two finite matroids is finite. -/
instance instFiniteMatroidUnion (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] :
    (M₁.matroidUnion M₂).Finite := ⟨M₁.ground_finite.union M₂.ground_finite⟩

/-- **Nash-Williams upper bound** for the subset rank of `M₁.matroidUnion M₂`. -/
theorem matroidUnion_rk_le (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] (X A : Set α)
    (hA : A ⊆ X ∩ (M₁.E ∪ M₂.E)) :
    (M₁.matroidUnion M₂).rk X ≤ M₁.rk A + M₂.rk A + ((X ∩ (M₁.E ∪ M₂.E)) \ A).ncard := by
  rw [matroidUnion, ofSubmodularRank_rk_eq']; exact unionRankFun_le M₁ M₂ hA

/-- **Nash-Williams attainment theorem** for the subset rank of `M₁.matroidUnion M₂`. -/
theorem exists_matroidUnion_rk_eq (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] (X : Set α) :
    ∃ A ⊆ X ∩ (M₁.E ∪ M₂.E),
      (M₁.matroidUnion M₂).rk X = M₁.rk A + M₂.rk A + ((X ∩ (M₁.E ∪ M₂.E)) \ A).ncard := by
  rw [matroidUnion, ofSubmodularRank_rk_eq']
  exact exists_unionRankFun_eq M₁ M₂ (X ∩ (M₁.E ∪ M₂.E))

/-- **Nash-Williams rank formula (`sInf` form)** for `M₁.matroidUnion M₂`. -/
theorem matroidUnion_rk_eq_sInf (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] (X : Set α) :
    (M₁.matroidUnion M₂).rk X =
      sInf ((fun A ↦ M₁.rk A + M₂.rk A + ((X ∩ (M₁.E ∪ M₂.E)) \ A).ncard) ''
        {A | A ⊆ X ∩ (M₁.E ∪ M₂.E)}) := by
  rw [matroidUnion, ofSubmodularRank_rk_eq']

private lemma exists_disjoint_indep_union_of_unionRankFun_eq (M₁ M₂ : Matroid α)
    [M₁.Finite] [M₂.Finite] {I : Set α} (hIE : I ⊆ M₁.E ∪ M₂.E)
    (hg : unionRankFun M₁ M₂ I = I.ncard) :
    ∃ I₁ I₂, M₁.Indep I₁ ∧ M₂.Indep I₂ ∧ Disjoint I₁ I₂ ∧ I = I₁ ∪ I₂ := by
  classical
  have hIfin : I.Finite := (M₁.ground_finite.union M₂.ground_finite).subset hIE
  let _ : (M₁ ↾ I).Finite := ⟨hIfin⟩
  let _ : (M₂ ↾ I).Finite := ⟨hIfin⟩
  let N₁ : Matroid (α ⊕ α) := (M₁ ↾ I).sum (M₂ ↾ I)
  let E' : Set (α ⊕ α) := (Sum.inl '' I) ∪ (Sum.inr '' I)
  have hN₁E : N₁.E = E' := by simp [N₁, E']
  have hE'fin : E'.Finite := (hIfin.image Sum.inl).union (hIfin.image Sum.inr)
  let _ : N₁.Finite := ⟨hN₁E ▸ hE'fin⟩
  let P : α → Set (α ⊕ α) := fun a ↦ {Sum.inl a, Sum.inr a}
  have hP : Pairwise (Disjoint on P) := fun a b hab ↦ disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
    · exact hab (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h.symm
    · exact hab (Sum.inr.inj h)
  have hcov : E' ⊆ ⋃ a, P a := by
    rintro _ (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact mem_iUnion.mpr ⟨a, by simp [P]⟩
  let N₂ : Matroid (α ⊕ α) := partitionMatroid E' P (fun _ ↦ 1) hP
  obtain ⟨J, Z, hJ₁, hJ₂, _, hJZ⟩ := exists_common_indep_ncard_eq_rk_add_rk_compl N₁ N₂
  have hZ_lb : I.ncard ≤ N₁.rk Z + N₂.rk (N₁.E \ Z) := by
    let A : Set α := {a ∈ I | Sum.inl a ∈ Z ∧ Sum.inr a ∈ Z}
    have hAI : A ⊆ I := fun _ h ↦ h.1
    have hN₁rk : M₁.rk A + M₂.rk A ≤ N₁.rk Z := by
      obtain ⟨B, hB⟩ := N₁.exists_isBasis Z
      have hB_iff := sum_isBasis_iff.mp hB
      have hBinl_fin : (Sum.inl ⁻¹' B).Finite := hIfin.subset hB_iff.1.indep.subset_ground
      have hBinr_fin : (Sum.inr ⁻¹' B).Finite := hIfin.subset hB_iff.2.indep.subset_ground
      have hB_eq : B = (Sum.inl '' (Sum.inl ⁻¹' B)) ∪ (Sum.inr '' (Sum.inr ⁻¹' B)) := by
        ext x; cases x <;> simp
      have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' B)) (Sum.inr '' (Sum.inr ⁻¹' B)) :=
        disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)
      have hN₁B : N₁.rk Z = (M₁ ↾ I).rk (Sum.inl ⁻¹' Z) + (M₂ ↾ I).rk (Sum.inr ⁻¹' Z) := by
        rw [hB.rk_eq_ncard, hB_iff.1.rk_eq_ncard, hB_iff.2.rk_eq_ncard]
        conv_lhs => rw [hB_eq]
        rw [ncard_union_eq hdisj (hBinl_fin.image Sum.inl) (hBinr_fin.image Sum.inr),
          ncard_image_of_injective _ Sum.inl_injective,
          ncard_image_of_injective _ Sum.inr_injective]
      rw [hN₁B, ← restrict_rk_eq M₁ hAI, ← restrict_rk_eq M₂ hAI]
      exact add_le_add ((M₁ ↾ I).rk_mono fun a ha ↦ ha.2.1) ((M₂ ↾ I).rk_mono fun a ha ↦ ha.2.2)
    have hN₂rk : (I \ A).ncard ≤ N₂.rk (N₁.E \ Z) := by
      let f : α → α ⊕ α := fun a ↦ if Sum.inl a ∈ Z then Sum.inr a else Sum.inl a
      have hfinj : Injective f := LeftInverse.injective (g := Sum.elim id id) fun a ↦ by
        dsimp [f]; split_ifs <;> rfl
      let K : Set (α ⊕ α) := f '' (I \ A)
      have hK_sub : K ⊆ N₁.E \ Z := by
        rintro _ ⟨a, ⟨haI, haA⟩, rfl⟩; rw [hN₁E]; dsimp [f]
        split_ifs with hinl
        · exact ⟨Or.inr ⟨a, haI, rfl⟩, fun hinr ↦ haA ⟨haI, hinl, hinr⟩⟩
        · exact ⟨Or.inl ⟨a, haI, rfl⟩, hinl⟩
      have hK_indep : N₂.Indep K := by
        rw [partitionMatroid_indep_iff_of_subset hcov]
        refine ⟨hK_sub.trans (hN₁E ▸ sdiff_subset), fun x ↦ ?_⟩
        rw [Nat.cast_one, encard_le_one_iff]
        rintro u v ⟨⟨a, _, rfl⟩, huP⟩ ⟨⟨b, _, rfl⟩, hvP⟩
        have ha_eq : a = x := by
          have h1 : Sum.elim id id (f a) = a := by dsimp [f]; split_ifs <;> rfl
          rcases huP with h | h <;> · rw [h] at h1; exact h1.symm
        have hb_eq : b = x := by
          have h1 : Sum.elim id id (f b) = b := by dsimp [f]; split_ifs <;> rfl
          rcases hvP with h | h <;> · rw [h] at h1; exact h1.symm
        rw [ha_eq, hb_eq]
      rw [← ncard_image_of_injective (I \ A) hfinj, ← hK_indep.rk_eq_ncard]
      exact rk_mono_of_isRkFinite (N₂.isRkFinite_of_finite (hN₁E ▸ hE'fin).sdiff) hK_sub
    have hle_g := unionRankFun_le M₁ M₂ hAI
    omega
  have hIJ_le : I.ncard ≤ J.ncard := hZ_lb.trans_eq hJZ.symm
  let I₁ : Set α := Sum.inl ⁻¹' J
  let I₂ : Set α := Sum.inr ⁻¹' J
  obtain ⟨⟨hI₁_ind, hI₁I⟩, ⟨hI₂_ind, hI₂I⟩⟩ :
      (M₁.Indep I₁ ∧ I₁ ⊆ I) ∧ (M₂.Indep I₂ ∧ I₂ ⊆ I) := by
    simpa [N₁, I₁, I₂, sum_indep_iff, restrict_indep_iff] using hJ₁
  obtain ⟨_, _, hJcap⟩ := partitionMatroid_indep_iff.mp hJ₂
  let π : α ⊕ α → α := Sum.elim id id
  have hπ_inj : InjOn π J := fun u hu v hv huv ↦ by
    have hle1 : (J ∩ P (π u)).encard ≤ 1 := Nat.cast_one (R := ℕ∞) ▸ hJcap (π u)
    exact encard_le_one_iff.mp hle1 u v
      ⟨hu, by cases u <;> simp [P, π]⟩ ⟨hv, by rw [huv]; cases v <;> simp [P, π]⟩
  have hπ_img : π '' J = I₁ ∪ I₂ := by
    ext a; simp only [π, I₁, I₂, mem_image, mem_union, mem_preimage]
    refine ⟨?_, fun h ↦ h.elim (fun ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun ha ↦ ⟨Sum.inr a, ha, rfl⟩)⟩
    rintro ⟨w, hw, rfl⟩; cases w <;> [exact Or.inl hw; exact Or.inr hw]
  have hdisj : Disjoint I₁ I₂ :=
    disjoint_left.mpr fun a h₁ h₂ ↦ Sum.inl_ne_inr (hπ_inj h₁ h₂ rfl)
  have hunion_eq : I₁ ∪ I₂ = I := eq_of_subset_of_ncard_le (union_subset hI₁I hI₂I)
    (by rw [← hπ_img, hπ_inj.ncard_image]; exact hIJ_le) hIfin
  exact ⟨I₁, I₂, hI₁_ind, hI₂_ind, hdisj, hunion_eq.symm⟩

/-- **Disjoint-union independence characterization of `M₁.matroidUnion M₂`**: `I` is independent in
`M₁.matroidUnion M₂` if and only if `I = I₁ ∪ I₂` for disjoint subsets `I₁, I₂` independent in
`M₁` and `M₂` respectively. -/
theorem matroidUnion_indep_iff_disjoint (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] {I : Set α} :
    (M₁.matroidUnion M₂).Indep I ↔
      ∃ I₁ I₂, M₁.Indep I₁ ∧ M₂.Indep I₂ ∧ Disjoint I₁ I₂ ∧ I = I₁ ∪ I₂ := by
  rw [matroidUnion, ofSubmodularRank_indep_iff]
  refine ⟨fun ⟨hIE, hg⟩ ↦ exists_disjoint_indep_union_of_unionRankFun_eq M₁ M₂ hIE hg, ?_⟩
  rintro ⟨I₁, I₂, hI₁, hI₂, -, rfl⟩
  have hIE : I₁ ∪ I₂ ⊆ M₁.E ∪ M₂.E := union_subset_union hI₁.subset_ground hI₂.subset_ground
  have hIfin : (I₁ ∪ I₂).Finite := (M₁.ground_finite.union M₂.ground_finite).subset hIE
  refine ⟨hIE, le_antisymm ((isMatroidRankOn_unionRankFun M₁ M₂).le_ncard hIE hIfin) ?_⟩
  obtain ⟨A, _, hAeq⟩ := exists_unionRankFun_eq M₁ M₂ (I₁ ∪ I₂)
  dsimp only [unionRankFun] at hAeq
  have h₁ : (I₁ ∩ A).ncard ≤ M₁.rk A :=
    (hI₁.inter_right A).rk_eq_ncard ▸ M₁.rk_mono inter_subset_right
  have h₂ : (I₂ ∩ A).ncard ≤ M₂.rk A :=
    (hI₂.inter_right A).rk_eq_ncard ▸ M₂.rk_mono inter_subset_right
  have hinter_le : ((I₁ ∪ I₂) ∩ A).ncard ≤ M₁.rk A + M₂.rk A := by
    rw [union_inter_distrib_right]; exact (ncard_union_le _ _).trans (add_le_add h₁ h₂)
  have hsum := ncard_inter_add_ncard_sdiff_eq_ncard (I₁ ∪ I₂) A hIfin
  omega

/-- **Edmonds–Nash-Williams independence characterization of `M₁.matroidUnion M₂`**: `I` is
independent in `M₁.matroidUnion M₂` if and only if `I = I₁ ∪ I₂` with `M₁.Indep I₁` and
`M₂.Indep I₂`. -/
@[simp, grind =]
theorem matroidUnion_indep_iff (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] {I : Set α} :
    (M₁.matroidUnion M₂).Indep I ↔ ∃ I₁ I₂, M₁.Indep I₁ ∧ M₂.Indep I₂ ∧ I = I₁ ∪ I₂ := by
  rw [matroidUnion_indep_iff_disjoint]
  exact ⟨fun ⟨I₁, I₂, h₁, h₂, _, h⟩ ↦ ⟨I₁, I₂, h₁, h₂, h⟩,
    fun ⟨I₁, I₂, h₁, h₂, h⟩ ↦ ⟨I₁, I₂ \ I₁, h₁, h₂.sdiff I₁, disjoint_sdiff_right,
      h.trans union_sdiff_self.symm⟩⟩

/-- Commutativity of binary matroid union. -/
theorem matroidUnion_comm (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite] :
    M₁.matroidUnion M₂ = M₂.matroidUnion M₁ := by
  refine ext_indep (by simp [union_comm]) fun I _ ↦ ?_
  simp only [matroidUnion_indep_iff]
  exact ⟨fun ⟨I₁, I₂, h₁, h₂, h⟩ ↦ ⟨I₂, I₁, h₂, h₁, h.trans (union_comm I₁ I₂)⟩,
    fun ⟨I₂, I₁, h₂, h₁, h⟩ ↦ ⟨I₁, I₂, h₁, h₂, h.trans (union_comm I₂ I₁)⟩⟩

/-- Associativity of binary matroid union. -/
theorem matroidUnion_assoc (M₁ M₂ M₃ : Matroid α) [M₁.Finite] [M₂.Finite] [M₃.Finite] :
    (M₁.matroidUnion M₂).matroidUnion M₃ = M₁.matroidUnion (M₂.matroidUnion M₃) := by
  refine ext_indep (by simp [union_assoc]) fun I _ ↦ ?_
  simp only [matroidUnion_indep_iff]
  constructor
  · rintro ⟨_, I₃, ⟨I₁, I₂, h₁, h₂, rfl⟩, h₃, rfl⟩
    exact ⟨I₁, I₂ ∪ I₃, h₁, ⟨I₂, I₃, h₂, h₃, rfl⟩, union_assoc I₁ I₂ I₃⟩
  · rintro ⟨I₁, _, h₁, ⟨I₂, I₃, h₂, h₃, rfl⟩, rfl⟩
    exact ⟨I₁ ∪ I₂, I₃, ⟨I₁, I₂, h₁, h₂, rfl⟩, h₃, (union_assoc I₁ I₂ I₃).symm⟩

/-- Union with `loopyOn E` on the left is the identity whenever `E ⊆ M.E`. -/
theorem loopyOn_matroidUnion {E : Set α} (M : Matroid α) [M.Finite] [(loopyOn E).Finite]
    (hE : E ⊆ M.E) : (loopyOn E).matroidUnion M = M := by
  refine ext_indep (by simp [union_eq_self_of_subset_left hE]) fun I _ ↦ ?_
  simp only [matroidUnion_indep_iff, loopyOn_indep_iff]
  exact ⟨fun ⟨_, I₂, rfl, h₂, h⟩ ↦ by simpa [h] using h₂, fun hI ↦ ⟨∅, I, rfl, hI, by simp⟩⟩

/-- Union with `loopyOn E` on the right is the identity whenever `E ⊆ M.E`. -/
theorem matroidUnion_loopyOn {E : Set α} (M : Matroid α) [M.Finite] [(loopyOn E).Finite]
    (hE : E ⊆ M.E) : M.matroidUnion (loopyOn E) = M := by
  rw [matroidUnion_comm, loopyOn_matroidUnion M hE]

end MatroidUnion

/-! ### 4. `k`-Fold Matroid Union, Covering, and Base Packing Theorems -/

section MulUnion

variable {α : Type*}

/-- The `k`-fold matroid union `M.mulUnion k` of a finite matroid `M` on `M.E`, with
`M.mulUnion 0 = loopyOn M.E` and `M.mulUnion (k + 1) = M.matroidUnion (M.mulUnion k)`. -/
noncomputable def mulUnion (M : Matroid α) [M.Finite] (k : ℕ) : Matroid α :=
  (Nat.rec (motive := fun _ ↦ { N : Matroid α // N.E = M.E })
    ⟨loopyOn M.E, loopyOn_ground M.E⟩
    (fun _ prev ↦
      let _ : prev.val.Finite := ⟨by rw [prev.property]; exact M.ground_finite⟩
      ⟨M.matroidUnion prev.val, by rw [matroidUnion_ground, prev.property, union_self]⟩)
    k).val

/-- Ground set of `M.mulUnion k`. -/
@[simp, grind =]
theorem mulUnion_ground (M : Matroid α) [M.Finite] (k : ℕ) : (M.mulUnion k).E = M.E :=
  (Nat.rec (motive := fun _ ↦ { N : Matroid α // N.E = M.E })
    ⟨loopyOn M.E, loopyOn_ground M.E⟩
    (fun _ prev ↦
      let _ : prev.val.Finite := ⟨by rw [prev.property]; exact M.ground_finite⟩
      ⟨M.matroidUnion prev.val, by rw [matroidUnion_ground, prev.property, union_self]⟩)
    k).property

/-- Every `k`-fold matroid union `M.mulUnion k` of a finite matroid `M` is finite. -/
instance instFiniteMulUnion (M : Matroid α) [M.Finite] (k : ℕ) :
    (M.mulUnion k).Finite := ⟨by rw [mulUnion_ground]; exact M.ground_finite⟩

/-- The `0`-fold matroid union of `M` is `loopyOn M.E`. -/
@[simp, grind =]
theorem mulUnion_zero (M : Matroid α) [M.Finite] : M.mulUnion 0 = loopyOn M.E := rfl

/-- Step equation `(k + 1)`-fold matroid union of `M`. -/
@[simp, grind =] theorem mulUnion_succ (M : Matroid α) [M.Finite] (k : ℕ) :
    M.mulUnion (k + 1) = M.matroidUnion (M.mulUnion k) := rfl

/-- Pairwise-disjoint independence characterization of `M.mulUnion k`: `I` is independent in
`M.mulUnion k` if and only if `I` is the union of `k` pairwise disjoint `M`-independent sets. -/
theorem mulUnion_indep_iff_pairwiseDisjoint (M : Matroid α) [M.Finite] {k : ℕ} {I : Set α} :
    (M.mulUnion k).Indep I ↔
      ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ I = ⋃ i, Is i := by
  induction k generalizing I with
  | zero =>
    simp only [mulUnion_zero, loopyOn_indep_iff, iUnion_of_empty]
    exact ⟨fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
  | succ k ih =>
    rw [mulUnion_succ, matroidUnion_indep_iff_disjoint]
    constructor
    · rintro ⟨I₀, J, hI₀, hJ, hdisj₀, rfl⟩
      obtain ⟨Is, hIs, hdisj, rfl⟩ := ih.mp hJ
      refine ⟨Fin.cons I₀ Is, Fin.cons hI₀ hIs, fun i j ↦ ?_, ?_⟩
      · refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim)
            fun j' _ ↦ hdisj₀.mono_right (subset_iUnion Is j'))
          (fun i' ↦ Fin.cases (fun _ ↦ (hdisj₀.mono_right (subset_iUnion Is i')).symm)
            fun j' hij' ↦ hdisj fun h ↦ hij' (congr_arg Fin.succ h)) i j
      · ext x; simp only [mem_union, mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    · rintro ⟨Is, hIs, hdisj, rfl⟩
      refine ⟨Is 0, ⋃ i : Fin k, Is i.succ, hIs 0, ih.mpr ⟨fun i ↦ Is i.succ,
        fun i ↦ hIs i.succ, fun i j hij ↦ hdisj (Fin.succ_injective _ |>.ne hij), rfl⟩, ?_, ?_⟩
      · rw [disjoint_iUnion_right]; exact fun i ↦ hdisj (Fin.succ_ne_zero i).symm
      · ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]

/-- Independence characterization of `M.mulUnion k`: `I` is independent in `M.mulUnion k` if and
only if `I = ⋃ i : Fin k, Is i` with each `Is i` independent in `M`. -/
@[simp, grind =] theorem mulUnion_indep_iff (M : Matroid α) [M.Finite] {k : ℕ} {I : Set α} :
    (M.mulUnion k).Indep I ↔ ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧ I = ⋃ i, Is i := by
  refine ⟨fun h ↦ let ⟨Is, hIs, _, hEq⟩ := (mulUnion_indep_iff_pairwiseDisjoint M).mp h
    ⟨Is, hIs, hEq⟩, ?_⟩
  induction k generalizing I with
  | zero => rintro ⟨_, _, rfl⟩; simp [mulUnion_zero]
  | succ k ih =>
    rintro ⟨Is, hIs, rfl⟩
    rw [mulUnion_succ, matroidUnion_indep_iff]
    refine ⟨Is 0, ⋃ i : Fin k, Is i.succ, hIs 0, ih ⟨_, fun i ↦ hIs i.succ, rfl⟩, ?_⟩
    ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]

/-- The `1`-fold matroid union of a finite matroid `M` coincides with `M`. -/
theorem mulUnion_one (M : Matroid α) [M.Finite] : M.mulUnion 1 = M := by
  refine ext_indep (mulUnion_ground M 1) fun I _ ↦ ?_
  rw [mulUnion_indep_iff]
  refine ⟨fun ⟨Is, hIs, h⟩ ↦ ?_, fun hI ↦ ⟨fun _ ↦ I, fun _ ↦ hI, ?_⟩⟩
  · have hi : (⋃ i : Fin 1, Is i) = Is 0 := by ext x; simp
    rw [h, hi]; exact hIs 0
  · ext x; simp only [mem_iUnion]; exact ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩

/-- Upper bound for the subset rank of `M.mulUnion k`. -/
theorem mulUnion_rk_le (M : Matroid α) [M.Finite] (k : ℕ) {X A : Set α} (hA : A ⊆ X ∩ M.E) :
    (M.mulUnion k).rk X ≤ k * M.rk A + ((X ∩ M.E) \ A).ncard := by
  induction k generalizing X A with
  | zero =>
    have hrk0 : (loopyOn M.E).rk X = 0 := rk_eq_zero_of_forall_not_isNonloop fun e _ hnl ↦
      (singleton_nonempty e).ne_empty (loopyOn_indep_iff.mp hnl.indep)
    rw [mulUnion_zero, hrk0, zero_mul, zero_add]; exact Nat.zero_le _
  | succ k ih =>
    rw [mulUnion_succ]
    have hE_eq : M.E ∪ (M.mulUnion k).E = M.E := by rw [mulUnion_ground, union_self]
    have hle := matroidUnion_rk_le M (M.mulUnion k) X A (hE_eq.symm ▸ hA)
    rw [hE_eq] at hle
    have h_ih := ih (subset_inter Subset.rfl (hA.trans inter_subset_right))
    rw [inter_eq_self_of_subset_left (hA.trans inter_subset_right), Set.sdiff_self, ncard_empty,
      add_zero] at h_ih
    rw [add_mul, one_mul]; omega

/-- Attainment of the Nash-Williams subset-rank formula for `M.mulUnion k`. -/
theorem exists_mulUnion_rk_eq (M : Matroid α) [M.Finite] (k : ℕ) (X : Set α) :
    ∃ A ⊆ X ∩ M.E, (M.mulUnion k).rk X = k * M.rk A + ((X ∩ M.E) \ A).ncard := by
  induction k generalizing X with
  | zero =>
    have hrk0 : (loopyOn M.E).rk X = 0 := rk_eq_zero_of_forall_not_isNonloop fun e _ hnl ↦
      (singleton_nonempty e).ne_empty (loopyOn_indep_iff.mp hnl.indep)
    exact ⟨X ∩ M.E, Subset.rfl, by rw [mulUnion_zero, hrk0, zero_mul, Set.sdiff_self, ncard_empty]⟩
  | succ k ih =>
    rw [mulUnion_succ]
    obtain ⟨B, hB, hBeq⟩ := exists_matroidUnion_rk_eq M (M.mulUnion k) X
    have hE_eq : M.E ∪ (M.mulUnion k).E = M.E := by rw [mulUnion_ground, union_self]
    rw [hE_eq] at hB hBeq
    have hBE : B ⊆ M.E := hB.trans inter_subset_right
    obtain ⟨A, hAB, hAeq⟩ := ih B
    rw [inter_eq_self_of_subset_left hBE] at hAB hAeq
    have hAX : A ⊆ X ∩ M.E := hAB.trans hB
    refine ⟨A, hAX, le_antisymm (mulUnion_succ M k ▸ mulUnion_rk_le M (k + 1) hAX) ?_⟩
    have hrk_mono : M.rk A ≤ M.rk B := M.rk_mono hAB
    have hsdiff_union : (B \ A) ∪ ((X ∩ M.E) \ B) = (X ∩ M.E) \ A := by
      ext z; simp only [mem_union, mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun h₁ ↦ ⟨hB h₁.1, h₁.2⟩) (fun h₂ ↦ ⟨h₂.1, fun hzA ↦ h₂.2 (hAB hzA)⟩),
        fun ⟨hzX, hzA⟩ ↦
          (em (z ∈ B)).elim (fun hzB ↦ Or.inl ⟨hzB, hzA⟩) fun hzB ↦ Or.inr ⟨hzX, hzB⟩⟩
    have hcard_add : (B \ A).ncard + ((X ∩ M.E) \ B).ncard = ((X ∩ M.E) \ A).ncard := by
      rw [← ncard_union_eq (disjoint_of_subset_left sdiff_subset disjoint_sdiff_right)
        (M.set_finite B hBE).sdiff (M.ground_finite.subset inter_subset_right).sdiff, hsdiff_union]
    rw [add_mul, one_mul, hBeq, hAeq]; omega

/-- Subset-rank formula (`sInf` form) for `M.mulUnion k`. -/
theorem mulUnion_rk_eq_sInf (M : Matroid α) [M.Finite] (k : ℕ) (X : Set α) :
    (M.mulUnion k).rk X =
      sInf ((fun A ↦ k * M.rk A + ((X ∩ M.E) \ A).ncard) '' {A | A ⊆ X ∩ M.E}) := by
  let S : Set ℕ := (fun A ↦ k * M.rk A + ((X ∩ M.E) \ A).ncard) '' {A | A ⊆ X ∩ M.E}
  obtain ⟨A₁, hA₁, hA₁eq⟩ := Nat.sInf_mem (⟨_, ∅, empty_subset _, rfl⟩ : S.Nonempty)
  obtain ⟨A₂, hA₂, hA₂eq⟩ := exists_mulUnion_rk_eq M k X
  exact le_antisymm ((mulUnion_rk_le M k hA₁).trans_eq hA₁eq)
    ((Nat.sInf_le (s := S) ⟨A₂, hA₂, rfl⟩).trans_eq hA₂eq.symm)

/-- **Edmonds' Matroid Covering Theorem**: for a finite matroid `M` and `k : ℕ`, the ground set
`M.E` is the union of `k` independent sets of `M` if and only if `X.ncard ≤ k * M.rk X` for every
subset `X ⊆ M.E`. -/
theorem exists_indep_iUnion_eq_ground_iff (M : Matroid α) [M.Finite] (k : ℕ) :
    (∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧ ⋃ i, Is i = M.E) ↔
      ∀ X ⊆ M.E, X.ncard ≤ k * M.rk X := by
  have hindep_iff : (M.mulUnion k).Indep M.E ↔
      ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧ ⋃ i, Is i = M.E := by
    rw [mulUnion_indep_iff]; exact exists_congr fun Is ↦ and_congr_right fun _ ↦ eq_comm
  rw [← hindep_iff]
  refine ⟨fun hE_ind X hXE ↦ ?_, fun hall ↦ ?_⟩
  · have hle := mulUnion_rk_le M k (X := M.E) (A := X) (by rwa [inter_self])
    rw [inter_self, hE_ind.rk_eq_ncard] at hle
    have hcard := ncard_sdiff_add_ncard_of_subset hXE M.ground_finite
    omega
  · obtain ⟨A, hAE, hAeq⟩ := exists_mulUnion_rk_eq M k M.E
    rw [inter_self] at hAE hAeq
    have hcard := ncard_sdiff_add_ncard_of_subset hAE M.ground_finite
    have hAll := hall A hAE
    obtain ⟨B, hB⟩ := (M.mulUnion k).exists_isBasis M.E
    exact (eq_of_subset_of_ncard_le hB.subset (hB.rk_eq_ncard ▸ by omega) M.ground_finite) ▸
      hB.indep

private lemma mul_le_ncard_iUnion_of_pairwiseDisjoint {k m : ℕ} {S : Fin k → Set α}
    (hfin : ∀ i, (S i).Finite) (hdisj : Pairwise (Disjoint on S))
    (hle : ∀ i, m ≤ (S i).ncard) : k * m ≤ (⋃ i, S i).ncard := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hiUnion : (⋃ i : Fin (k + 1), S i) = S 0 ∪ ⋃ i : Fin k, S i.succ := by
      ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
    have hdisj₀ : Disjoint (S 0) (⋃ i : Fin k, S i.succ) :=
      disjoint_iUnion_right.mpr fun i ↦ hdisj (Fin.succ_ne_zero i).symm
    rw [hiUnion, ncard_union_eq hdisj₀ (hfin 0) (finite_iUnion fun i ↦ hfin i.succ),
      add_mul, one_mul]
    have h₀ := hle 0
    have htail := ih (fun i ↦ hfin i.succ)
      (fun i j hij ↦ hdisj (Fin.succ_injective _ |>.ne hij)) (fun i ↦ hle i.succ)
    omega

private lemma ncard_iUnion_le_mul {k r : ℕ} {S : Fin k → Set α}
    (hfin : ∀ i, (S i).Finite) (hle : ∀ i, (S i).ncard ≤ r) :
    (⋃ i, S i).ncard ≤ k * r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hiUnion : (⋃ i : Fin (k + 1), S i) = S 0 ∪ ⋃ i : Fin k, S i.succ := by
      ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
    rw [hiUnion, add_mul, one_mul]
    have h₀ := hle 0
    have htail := ih (fun i ↦ hfin i.succ) (fun i ↦ hle i.succ)
    have hunion := ncard_union_le (S 0) (⋃ i : Fin k, S i.succ)
    omega

private lemma forall_ncard_eq_of_mul_le_ncard_iUnion {k r : ℕ} {S : Fin k → Set α}
    (hfin : ∀ i, (S i).Finite) (hdisj : Pairwise (Disjoint on S))
    (hle : ∀ i, (S i).ncard ≤ r) (hge : k * r ≤ (⋃ i, S i).ncard) :
    ∀ i, (S i).ncard = r := by
  induction k with
  | zero => exact fun i ↦ i.elim0
  | succ k ih =>
    have hiUnion : (⋃ i : Fin (k + 1), S i) = S 0 ∪ ⋃ i : Fin k, S i.succ := by
      ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
    have hdisj₀ : Disjoint (S 0) (⋃ i : Fin k, S i.succ) :=
      disjoint_iUnion_right.mpr fun i ↦ hdisj (Fin.succ_ne_zero i).symm
    rw [hiUnion, ncard_union_eq hdisj₀ (hfin 0) (finite_iUnion fun i ↦ hfin i.succ),
      add_mul, one_mul] at hge
    have h₀ := hle 0
    have htail_ub := ncard_iUnion_le_mul (fun i ↦ hfin i.succ) (fun i ↦ hle i.succ)
    intro i
    refine Fin.cases (by omega) (fun j ↦ ih (fun i ↦ hfin i.succ)
      (fun a b hab ↦ hdisj (Fin.succ_injective _ |>.ne hab)) (fun i ↦ hle i.succ) (by omega) j) i

/-- **Edmonds' Matroid Base Packing Theorem**: for a finite matroid `M` and `k : ℕ`, `M` contains
`k` pairwise disjoint bases if and only if `k * (M.rank - M.rk X) ≤ (M.E \ X).ncard` for every
subset `X ⊆ M.E`. -/
theorem exists_pairwiseDisjoint_isBase_iff (M : Matroid α) [M.Finite] (k : ℕ) :
    (∃ Bs : Fin k → Set α, (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)) ↔
      ∀ X ⊆ M.E, k * (M.rank - M.rk X) ≤ (M.E \ X).ncard := by
  refine ⟨fun ⟨Bs, hBs, hdisj⟩ X _ ↦ ?_, fun hall ↦ ?_⟩
  · let S : Fin k → Set α := fun i ↦ Bs i \ X
    have hsub : (⋃ i, S i) ⊆ M.E \ X :=
      iUnion_subset fun i ↦ sdiff_subset_sdiff_left (hBs i).subset_ground
    have hterm : ∀ i : Fin k, M.rank - M.rk X ≤ (S i).ncard := fun i ↦ by
      have hcard := ncard_inter_add_ncard_sdiff_eq_ncard (Bs i) X (hBs i).finite
      have hinter_le : (Bs i ∩ X).ncard ≤ M.rk X :=
        ((hBs i).indep.inter_right X).rk_eq_ncard ▸ M.rk_mono inter_subset_right
      have hBi_card : (Bs i).ncard = M.rank := (hBs i).ncard_eq_rank
      change M.rank - M.rk X ≤ (Bs i \ X).ncard
      omega
    exact (mul_le_ncard_iUnion_of_pairwiseDisjoint (fun i ↦ (hBs i).finite.sdiff)
      (fun i j hij ↦ (hdisj hij).mono sdiff_subset sdiff_subset) hterm).trans
      (ncard_le_ncard hsub M.ground_finite.sdiff)
  · obtain ⟨A, hAE, hAeq⟩ := exists_mulUnion_rk_eq M k M.E
    rw [inter_self] at hAE hAeq
    have hrkA_le : M.rk A ≤ M.rank := M.rk_le_rank A
    have hA_pack := hall A hAE
    rw [Nat.mul_sub_left_distrib] at hA_pack
    obtain ⟨J, hJ⟩ := (M.mulUnion k).exists_isBasis M.E
    have hJ_card : k * M.rank ≤ J.ncard := hJ.rk_eq_ncard ▸ by omega
    obtain ⟨Bs, hBs_ind, hBs_disj, rfl⟩ := (mulUnion_indep_iff_pairwiseDisjoint M).mp hJ.indep
    have hBs_le : ∀ i : Fin k, (Bs i).ncard ≤ M.rank := fun i ↦
      (hBs_ind i).rk_eq_ncard ▸ M.rk_le_rank (Bs i)
    have hBs_eq := forall_ncard_eq_of_mul_le_ncard_iUnion
      (fun i ↦ (hBs_ind i).finite) hBs_disj hBs_le hJ_card
    refine ⟨Bs, fun i ↦ ?_, hBs_disj⟩
    obtain ⟨B', hB', hsub⟩ := (hBs_ind i).exists_isBase_superset
    exact (eq_of_subset_of_ncard_le hsub (by rw [hB'.ncard_eq_rank, hBs_eq i]) hB'.finite) ▸ hB'

/-- Non-vacuity witness on any nontrivial carrier `α`: the rank-`1` uniform matroid on a two-element
ground set admits two disjoint bases whose union covers the ground set. -/
theorem exists_pairwiseDisjoint_isBase_iUnion_eq_ground (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (_ : M.Finite) (Bs : Fin 2 → Set α),
      M.E.Nonempty ∧ (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) ∧ ⋃ i, Bs i = M.E := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  have hEfin : E.Finite := (finite_singleton b).insert a
  let M : Matroid α := unifOn E 1
  have hk_le : (1 : ℕ∞) ≤ E.encard := by rw [encard_pair hab]; exact one_le_two
  let Bs : Fin 2 → Set α := fun i ↦ if i = 0 then {a} else {b}
  refine ⟨M, ⟨hEfin⟩, Bs, ⟨a, mem_insert a {b}⟩, ?_, ?_, ?_⟩
  · intro i; dsimp [M, Bs]
    split_ifs <;> rw [unifOn_isBase_iff_of_le hk_le]
    · exact ⟨singleton_subset_iff.mpr (mem_insert a {b}), encard_singleton a⟩
    · exact ⟨singleton_subset_iff.mpr (mem_insert_of_mem a (mem_singleton b)), encard_singleton b⟩
  · intro i j hij; dsimp [Bs, Function.onFun]
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact disjoint_singleton.mpr hab
    · exact disjoint_singleton.mpr hab.symm
    · exact (hij (by omega : i = j)).elim
  · ext x; simp only [M, E, Bs, unifOn_ground, mem_iUnion, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun hxa ↦ ⟨0, by simp [hxa]⟩)
      (fun hxb ↦ ⟨1, by simp [hxb]⟩)⟩
    split_ifs at hi <;> [exact Or.inl (mem_singleton_iff.mp hi);
      exact Or.inr (mem_singleton_iff.mp hi)]

end MulUnion

end Matroid
