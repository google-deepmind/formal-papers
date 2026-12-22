module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Intersection

import Mathlib.Tactic.FinCases

/-!
# Matroid Amalgams, Modular Matroids, and Proper Amalgams

This module develops matroid amalgams, modular matroids, and Oxley's proper amalgam construction
for arbitrary finite matroids whose common restriction is modular, together with the flat-union
dependence reductions (`exists_isFlat_amalgamRank_eq_union`,
`properAmalgam_dep_iff_exists_isFlat_union_xi_lt`) and restriction helpers for simple matroids
that underpin rank-$2$ dependence criteria.

## Main declarations

* `Matroid.IsAmalgam`: amalgam predicate (`M.E = M₁.E ∪ M₂.E`, `M ↾ M₁.E = M₁`, `M ↾ M₂.E = M₂`),
  symmetry, restriction agreement, finiteness transfer, submodular rank bounds (`eRk_add_le`,
  `rk_add_le`, `rk_le_xi`), and `disjointSum_isAmalgam`.
* `Matroid.IsModularMatroid`: `Prop` typeclass asserting `M.eRk (F₁ ∪ F₂) + M.eRk (F₁ ∩ F₂) =
  M.eRk F₁ + M.eRk F₂` on flats, with `isModularMatroid_iff_rk`, `isModularMatroid_of_eRank_le_two`,
  `isModularMatroid_of_rank_le_two`, `isModularMatroid_restrict_of_rk_le_two`,
  `isModularMatroid_freeOn`, and `unif 3 4` counterexample.
* `Matroid.amalgamXi`, `Matroid.amalgamRank`: auxiliary function
  `ξ(X) = M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E) - M₁.rk (X ∩ (M₁.E ∩ M₂.E))` (with un-truncated
  `amalgamXi_add_eq`) and its upper-minimization `η(X)`, proved submodular
  (`isMatroidRankOn_amalgamRank`).
* `Matroid.properAmalgam`: Oxley's proper amalgam on `M₁.E ∪ M₂.E`, with `properAmalgam_E`,
  `properAmalgam_rk_eq`, `properAmalgam_rk_eq_sInf`, `properAmalgam_restrict_left`/`right`,
  `isAmalgam_properAmalgam`, freest-amalgam property (`IsAmalgam.rk_le_properAmalgam_rk`,
  `IsAmalgam.indep_properAmalgam`), independence/dependence criteria
  (`properAmalgam_indep_iff_forall_le_xi`, `properAmalgam_indep_iff_forall_add_le`,
  `properAmalgam_indep_iff_forall_isFlat_le_xi`, `properAmalgam_dep_iff_exists_xi_lt`,
  `properAmalgam_dep_iff_exists_isFlat_union_xi_lt`, `properAmalgam_dep_of_dep_left`,
  `properAmalgam_dep_of_dep_right`), `properAmalgam_comm`, `properAmalgam_eq_disjointSum`, and
  `Simple.restrict`.
* Positive and negative `[Nontrivial]` witnesses: `exists_isAmalgam_nonempty`,
  `exists_not_isAmalgam_disagree`, `exists_isModularMatroid_nonempty`,
  `exists_not_isModularMatroid`, `exists_properAmalgam_nontrivial`.
-/

@[expose] public section

open Set Function

namespace Matroid

private lemma indep_of_rk_eq_ncard {α : Type*} {M : Matroid α} {I : Set α}
    (hIfin : I.Finite) (hIE : I ⊆ M.E) (heq : M.rk I = I.ncard) : M.Indep I := by
  obtain ⟨B, hB⟩ := M.exists_isBasis I
  exact (eq_of_subset_of_ncard_le hB.subset (by rw [← hB.rk_eq_ncard, heq]) hIfin) ▸ hB.indep

/-! ### 1. Amalgams of Matroids -/

section IsAmalgam
variable {α : Type*} {M M₁ M₂ : Matroid α} {I X : Set α}

/-- A matroid `M` is an **amalgam** of `M₁` and `M₂` if `M.E = M₁.E ∪ M₂.E`, `M ↾ M₁.E = M₁`,
and `M ↾ M₂.E = M₂`. -/
def IsAmalgam (M M₁ M₂ : Matroid α) : Prop :=
  M.E = M₁.E ∪ M₂.E ∧ M ↾ M₁.E = M₁ ∧ M ↾ M₂.E = M₂

@[simp, grind =] lemma isAmalgam_iff :
    M.IsAmalgam M₁ M₂ ↔ M.E = M₁.E ∪ M₂.E ∧ M ↾ M₁.E = M₁ ∧ M ↾ M₂.E = M₂ := Iff.rfl

lemma IsAmalgam.ground_eq (h : M.IsAmalgam M₁ M₂) : M.E = M₁.E ∪ M₂.E := h.1

lemma IsAmalgam.restrict_left (h : M.IsAmalgam M₁ M₂) : M ↾ M₁.E = M₁ := h.2.1

lemma IsAmalgam.restrict_right (h : M.IsAmalgam M₁ M₂) : M ↾ M₂.E = M₂ := h.2.2

/-- Symmetry of the amalgam relation in the two component matroids. -/
lemma IsAmalgam.symm (h : M.IsAmalgam M₁ M₂) : M.IsAmalgam M₂ M₁ :=
  ⟨h.ground_eq.trans (union_comm M₁.E M₂.E), h.restrict_right, h.restrict_left⟩

lemma isAmalgam_comm : M.IsAmalgam M₁ M₂ ↔ M.IsAmalgam M₂ M₁ := ⟨IsAmalgam.symm, IsAmalgam.symm⟩

/-- Necessary condition for an amalgam: `M₁` and `M₂` must agree on `M₁.E ∩ M₂.E`. -/
lemma IsAmalgam.restrict_inter_eq (h : M.IsAmalgam M₁ M₂) :
    M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E) :=
  calc M₁ ↾ (M₁.E ∩ M₂.E) = (M ↾ M₁.E) ↾ (M₁.E ∩ M₂.E) := by rw [h.restrict_left]
    _ = M ↾ (M₁.E ∩ M₂.E) := restrict_restrict_eq M inter_subset_left
    _ = (M ↾ M₂.E) ↾ (M₁.E ∩ M₂.E) := (restrict_restrict_eq M inter_subset_right).symm
    _ = M₂ ↾ (M₁.E ∩ M₂.E) := by rw [h.restrict_right]

lemma IsAmalgam.finite [M₁.Finite] [M₂.Finite] (h : M.IsAmalgam M₁ M₂) : M.Finite :=
  ⟨h.ground_eq ▸ M₁.ground_finite.union M₂.ground_finite⟩

lemma IsAmalgam.rankFinite [M₁.RankFinite] [M₂.RankFinite] (h : M.IsAmalgam M₁ M₂) :
    M.RankFinite := by
  rw [← eRank_ne_top_iff]
  have hle : M.eRank ≤ M₁.eRank + M₂.eRank := calc
    M.eRank = M.eRk (M₁.E ∪ M₂.E) := by rw [← h.ground_eq, eRk_ground]
    _ ≤ M.eRk M₁.E + M.eRk M₂.E := M.eRk_union_le_eRk_add_eRk M₁.E M₂.E
    _ = M₁.eRank + M₂.eRank := by
          rw [← restrict_eRk_eq M Subset.rfl, ← restrict_eRk_eq M Subset.rfl,
            h.restrict_left, h.restrict_right, eRk_ground, eRk_ground]
  exact ne_top_of_le_ne_top (WithTop.add_ne_top.mpr
    ⟨M₁.eRank_ne_top_iff.mpr inferInstance, M₂.eRank_ne_top_iff.mpr inferInstance⟩) hle

lemma IsAmalgam.eRk_of_subset_left (h : M.IsAmalgam M₁ M₂) (hX : X ⊆ M₁.E) :
    M.eRk X = M₁.eRk X := by rw [← h.restrict_left, restrict_eRk_eq _ hX]

lemma IsAmalgam.eRk_of_subset_right (h : M.IsAmalgam M₁ M₂) (hX : X ⊆ M₂.E) :
    M.eRk X = M₂.eRk X := h.symm.eRk_of_subset_left hX

lemma IsAmalgam.rk_restrict_left (h : M.IsAmalgam M₁ M₂) (hX : X ⊆ M₁.E) :
    M.rk X = M₁.rk X := by rw [rk_def, h.eRk_of_subset_left hX, rk_def]

lemma IsAmalgam.rk_restrict_right (h : M.IsAmalgam M₁ M₂) (hX : X ⊆ M₂.E) :
    M.rk X = M₂.rk X := h.symm.rk_restrict_left hX

lemma IsAmalgam.indep_inter_left (h : M.IsAmalgam M₁ M₂) (hI : M.Indep I) :
    M₁.Indep (I ∩ M₁.E) := by
  rw [← h.restrict_left, restrict_indep_iff]; exact ⟨hI.inter_right M₁.E, inter_subset_right⟩

lemma IsAmalgam.indep_inter_right (h : M.IsAmalgam M₁ M₂) (hI : M.Indep I) :
    M₂.Indep (I ∩ M₂.E) := h.symm.indep_inter_left hI

/-- Unconditional extended-rank submodular bound for any amalgam `M` of `M₁` and `M₂`. -/
theorem IsAmalgam.eRk_add_le (h : M.IsAmalgam M₁ M₂) (X : Set α) :
    M.eRk X + M₁.eRk (X ∩ (M₁.E ∩ M₂.E)) ≤ M₁.eRk (X ∩ M₁.E) + M₂.eRk (X ∩ M₂.E) := by
  have hu : (X ∩ M₁.E) ∪ (X ∩ M₂.E) = X ∩ M.E := by rw [h.ground_eq, inter_union_distrib_left]
  have hi : (X ∩ M₁.E) ∩ (X ∩ M₂.E) = X ∩ (M₁.E ∩ M₂.E) := by
    ext x; simp only [mem_inter_iff]; tauto
  have hsub := M.eRk_inter_add_eRk_union_le (X ∩ M₁.E) (X ∩ M₂.E)
  rwa [hi, hu, eRk_inter_ground, add_comm,
    h.eRk_of_subset_left (inter_subset_right.trans inter_subset_left),
    h.eRk_of_subset_left inter_subset_right, h.eRk_of_subset_right inter_subset_right] at hsub

/-- Un-truncated natural-number rank bound for any amalgam of two finite-rank matroids. -/
theorem IsAmalgam.rk_add_le [M₁.RankFinite] [M₂.RankFinite] (h : M.IsAmalgam M₁ M₂) (X : Set α) :
    M.rk X + M₁.rk (X ∩ (M₁.E ∩ M₂.E)) ≤ M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E) := by
  have _ : M.RankFinite := h.rankFinite
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_add, cast_rk_eq (M.isRkFinite_set _),
    cast_rk_eq (M₁.isRkFinite_set _), cast_rk_eq (M₁.isRkFinite_set _),
    cast_rk_eq (M₂.isRkFinite_set _)]
  exact h.eRk_add_le X

/-- When `M₁` and `M₂` have disjoint ground sets, their disjoint sum is an amalgam. -/
theorem disjointSum_isAmalgam (M₁ M₂ : Matroid α) (h : Disjoint M₁.E M₂.E) :
    (M₁.disjointSum M₂ h).IsAmalgam M₁ M₂ := by
  have hleft : ∀ {A B : Matroid α} (hdj : Disjoint A.E B.E), (A.disjointSum B hdj) ↾ A.E = A :=
    fun {A B} hdj ↦ ext_indep rfl fun I hI ↦ by
      rw [restrict_ground_eq] at hI
      rw [restrict_indep_iff, disjointSum_indep_iff, and_iff_left hI,
        and_iff_left (hI.trans subset_union_left), inter_eq_self_of_subset_left hI,
        (hdj.mono_left hI).inter_eq]
      exact and_iff_left B.empty_indep
  exact ⟨disjointSum_ground_eq, hleft h, by rw [disjointSum_comm]; exact hleft h.symm⟩

/-- Non-vacuity witness for `Matroid.IsAmalgam` on any nontrivial carrier `α`. -/
theorem exists_isAmalgam_nonempty (α : Type*) [Nontrivial α] :
    ∃ M M₁ M₂ : Matroid α, M₁.Finite ∧ M₂.Finite ∧ M₁.Nonempty ∧ M₂.Nonempty ∧
      M.IsAmalgam M₁ M₂ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hdj : Disjoint ({a} : Set α) {b} := disjoint_singleton.mpr hab
  exact ⟨(freeOn {a}).disjointSum (freeOn {b}) hdj, freeOn {a}, freeOn {b},
    ⟨finite_singleton a⟩, ⟨finite_singleton b⟩, ⟨⟨a, mem_singleton a⟩⟩, ⟨⟨b, mem_singleton b⟩⟩,
    disjointSum_isAmalgam (freeOn {a}) (freeOn {b}) hdj⟩

/-- Non-tautology witness for `Matroid.IsAmalgam`: two nonempty finite matroids on `{a, b}` whose
restrictions disagree admit no amalgam. -/
theorem exists_not_isAmalgam_disagree (α : Type*) [Nontrivial α] :
    ∃ M₁ M₂ : Matroid α, M₁.Finite ∧ M₂.Finite ∧ M₁.Nonempty ∧ M₂.Nonempty ∧
      ∀ M : Matroid α, ¬ M.IsAmalgam M₁ M₂ := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  refine ⟨freeOn {a, b}, loopyOn {a, b}, ⟨(finite_singleton b).insert a⟩,
    ⟨(finite_singleton b).insert a⟩, ⟨⟨a, mem_insert a {b}⟩⟩, ⟨⟨a, mem_insert a {b}⟩⟩,
    fun M hM ↦ ?_⟩
  have hagree := congrArg (fun N : Matroid α ↦ N.Indep {a}) hM.restrict_inter_eq
  simp only [freeOn_ground, loopyOn_ground, inter_self, restrict_indep_iff, freeOn_indep_iff,
    loopyOn_indep_iff, singleton_subset_iff, mem_insert_iff, true_or, and_self,
    (singleton_nonempty a).ne_empty, false_and, eq_iff_iff, true_iff] at hagree

end IsAmalgam

/-! ### 2. Modular Matroids -/

section IsModularMatroid
variable {α : Type*} {M : Matroid α}

/-- A matroid `M` is **modular** if every pair of flats `F₁, F₂` satisfies
`M.eRk (F₁ ∪ F₂) + M.eRk (F₁ ∩ F₂) = M.eRk F₁ + M.eRk F₂` in `ℕ∞`. -/
class IsModularMatroid (M : Matroid α) : Prop where
  /-- Modularity of the extended rank function on pairs of flats. -/
  eRk_union_add_eRk_inter_eq :
    ∀ ⦃F₁ F₂ : Set α⦄, M.IsFlat F₁ → M.IsFlat F₂ →
      M.eRk (F₁ ∪ F₂) + M.eRk (F₁ ∩ F₂) = M.eRk F₁ + M.eRk F₂

@[simp, grind =] lemma isModularMatroid_iff :
    M.IsModularMatroid ↔ ∀ ⦃F₁ F₂ : Set α⦄, M.IsFlat F₁ → M.IsFlat F₂ →
      M.eRk (F₁ ∪ F₂) + M.eRk (F₁ ∩ F₂) = M.eRk F₁ + M.eRk F₂ :=
  ⟨fun h ↦ h.eRk_union_add_eRk_inter_eq, fun h ↦ ⟨h⟩⟩

lemma isModularMatroid_iff_rk [M.RankFinite] :
    M.IsModularMatroid ↔ ∀ ⦃F₁ F₂ : Set α⦄, M.IsFlat F₁ → M.IsFlat F₂ →
      M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) = M.rk F₁ + M.rk F₂ := by
  rw [isModularMatroid_iff]
  refine forall₄_congr fun F₁ F₂ _ _ ↦ ?_
  rw [← cast_rk_eq (M.isRkFinite_set (F₁ ∪ F₂)), ← cast_rk_eq (M.isRkFinite_set (F₁ ∩ F₂)),
    ← cast_rk_eq (M.isRkFinite_set F₁), ← cast_rk_eq (M.isRkFinite_set F₂),
    ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj]

lemma IsModularMatroid.rk_union_add_rk_inter [M.RankFinite] [M.IsModularMatroid]
    {F₁ F₂ : Set α} (hF₁ : M.IsFlat F₁) (hF₂ : M.IsFlat F₂) :
    M.rk (F₁ ∪ F₂) + M.rk (F₁ ∩ F₂) = M.rk F₁ + M.rk F₂ :=
  isModularMatroid_iff_rk.mp ‹M.IsModularMatroid› hF₁ hF₂

lemma IsModularMatroid.eRk_sup_add_eRk_inf [M.IsModularMatroid] (F₁ F₂ : M.Flat) :
    M.eRk ((F₁ ⊔ F₂ : M.Flat) : Set α) + M.eRk ((F₁ ⊓ F₂ : M.Flat) : Set α) =
      M.eRk (F₁ : Set α) + M.eRk (F₂ : Set α) := by
  rw [Flat.coe_sup, Flat.coe_inf, eRk_closure_eq]
  exact IsModularMatroid.eRk_union_add_eRk_inter_eq F₁.isFlat F₂.isFlat

/-- Every free matroid `freeOn E` is modular. -/
theorem isModularMatroid_freeOn (E : Set α) : (freeOn E).IsModularMatroid := by
  rw [isModularMatroid_iff]; intro F₁ F₂ hF₁ hF₂
  have h1 : F₁ ⊆ E := hF₁.subset_ground; have h2 : F₂ ⊆ E := hF₂.subset_ground
  rw [(freeOn_indep (union_subset h1 h2)).eRk_eq_encard,
    (freeOn_indep (inter_subset_left.trans h1)).eRk_eq_encard,
    (freeOn_indep h1).eRk_eq_encard, (freeOn_indep h2).eRk_eq_encard]
  exact encard_union_add_encard_inter F₁ F₂

/-- Every matroid of extended rank at most `2` is modular. -/
theorem isModularMatroid_of_eRank_le_two (h2 : M.eRank ≤ 2) : M.IsModularMatroid := by
  have _ : M.RankFinite := M.eRank_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) h2)
  have hrank : M.rank ≤ 2 := by rw [← Nat.cast_le (α := ℕ∞), cast_rank_eq]; exact h2
  rw [isModularMatroid_iff_rk]; intro F₁ F₂ hF₁ hF₂
  by_cases h12 : F₁ ⊆ F₂
  · rw [union_eq_right.mpr h12, inter_eq_left.mpr h12, add_comm]
  by_cases h21 : F₂ ⊆ F₁
  · rw [union_eq_left.mpr h21, inter_eq_right.mpr h21]
  have hlt : ∀ {A B : Set α}, M.IsFlat A → A ⊆ B → ¬ B ⊆ A → B ⊆ M.E → M.rk A + 1 ≤ M.rk B := by
    intro A B hA hAB hBA hBE; obtain ⟨x, hxB, hxA⟩ := not_subset.mp hBA
    have : M.rk (insert x A) ≠ M.rk A := fun heq ↦
      hxA (hA.closure ▸ (mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) (hBE hxB)).mpr heq)
    have := M.rk_mono (subset_insert x A); have := M.rk_mono (insert_subset hxB hAB); omega
  have := hlt (hF₁.inter hF₂) inter_subset_left
    (fun h ↦ h12 (h.trans inter_subset_right)) hF₁.subset_ground
  have := hlt (hF₁.inter hF₂) inter_subset_right
    (fun h ↦ h21 (h.trans inter_subset_left)) hF₂.subset_ground
  have := hlt hF₁ subset_union_left (fun h ↦ h21 (subset_union_right.trans h))
    (union_subset hF₁.subset_ground hF₂.subset_ground)
  have := hlt hF₂ subset_union_right (fun h ↦ h12 (subset_union_left.trans h))
    (union_subset hF₁.subset_ground hF₂.subset_ground)
  have := M.rk_le_rank (F₁ ∪ F₂); omega

/-- Every finite-rank matroid with `M.rank ≤ 2` is modular. -/
theorem isModularMatroid_of_rank_le_two [M.RankFinite] (h : M.rank ≤ 2) : M.IsModularMatroid :=
  isModularMatroid_of_eRank_le_two (by rw [← cast_rank_eq]; exact_mod_cast h)

/-- Restricting a finite-rank matroid `M` to any `T` with `M.rk T ≤ 2` yields a modular matroid. -/
theorem isModularMatroid_restrict_of_rk_le_two [M.RankFinite] {T : Set α} (h : M.rk T ≤ 2) :
    (M ↾ T).IsModularMatroid :=
  isModularMatroid_of_eRank_le_two <| by
    rw [eRank_def, restrict_ground_eq, restrict_eRk_eq _ Subset.rfl,
      ← cast_rk_eq (M.isRkFinite_set T)]
    exact_mod_cast h

/-- Restricting any matroid to the empty set yields a modular matroid (rank `0`). -/
theorem isModularMatroid_restrict_empty (M : Matroid α) : (M ↾ ∅).IsModularMatroid :=
  isModularMatroid_of_eRank_le_two (by simp)

/-- The uniform matroid `U_{3,4}` is not modular: `{0, 1}` and `{2, 3}` are disjoint rank-`2`
flats whose union has rank `3 ≠ 2 + 2`. -/
theorem not_isModularMatroid_unif_three_four : ¬ (unif 3 4).IsModularMatroid := by
  rw [isModularMatroid_iff_rk]; intro hmod
  let F₁ : Set (Fin 4) := {0, 1}; let F₂ : Set (Fin 4) := {2, 3}
  have hF₁c : F₁.ncard = 2 := ncard_pair (by decide : (0 : Fin 4) ≠ 1)
  have hF₂c : F₂.ncard = 2 := ncard_pair (by decide : (2 : Fin 4) ≠ 3)
  have hflat : ∀ F : Set (Fin 4), F.ncard = 2 → (unif 3 4).IsFlat F := fun F hFc ↦ by
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ by_contra fun hxF ↦ ?_)
      ((unif 3 4).subset_closure F (subset_univ F))
    have hcl := (mem_closure_iff_rk_insert_eq ((unif 3 4).isRkFinite_set F) (mem_univ x)).mp hx
    rw [unif_rk_eq, unif_rk_eq, ncard_insert_of_notMem hxF (toFinite F), hFc] at hcl; omega
  have heq := hmod (hflat F₁ hF₁c) (hflat F₂ hF₂c)
  have hu : F₁ ∪ F₂ = univ := by ext x; fin_cases x <;> simp [F₁, F₂]
  have hi : F₁ ∩ F₂ = ∅ := by ext x; fin_cases x <;> simp [F₁, F₂]
  rw [hu, hi, rk_empty, unif_rk_eq, unif_rk_eq, unif_rk_eq, hF₁c, hF₂c, ncard_univ,
    Nat.card_fin] at heq; omega

/-- Non-vacuity witness for `Matroid.IsModularMatroid` on any nontrivial carrier `α`. -/
theorem exists_isModularMatroid_nonempty (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.Finite ∧ M.Nonempty ∧ M.IsModularMatroid := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  exact ⟨freeOn {a, b}, ⟨(finite_singleton b).insert a⟩, ⟨⟨a, mem_insert a {b}⟩⟩,
    isModularMatroid_freeOn {a, b}⟩

/-- Non-tautology witness for `Matroid.IsModularMatroid` on `Fin 4`. -/
theorem exists_not_isModularMatroid :
    ∃ M : Matroid (Fin 4), M.Finite ∧ M.Nonempty ∧ ¬ M.IsModularMatroid :=
  ⟨unif 3 4, inferInstance, ⟨⟨0, mem_univ 0⟩⟩, not_isModularMatroid_unif_three_four⟩

end IsModularMatroid

/-! ### 3. Auxiliary Functions `amalgamXi` and `amalgamRank` -/

section AmalgamRank
variable {α : Type*} {M₁ M₂ : Matroid α} {X Y : Set α}

/-- Auxiliary function `ξ(X) = M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E) - M₁.rk (X ∩ (M₁.E ∩ M₂.E))`.
See `amalgamXi_add_eq` for the un-truncated addition form avoiding `ℕ`-subtraction hazards. -/
noncomputable def amalgamXi (M₁ M₂ : Matroid α) (X : Set α) : ℕ :=
  M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E) - M₁.rk (X ∩ (M₁.E ∩ M₂.E))

lemma amalgamXi_def (M₁ M₂ : Matroid α) (X : Set α) :
    amalgamXi M₁ M₂ X =
      M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E) - M₁.rk (X ∩ (M₁.E ∩ M₂.E)) := rfl

lemma rk_inter_inter_le_left [M₁.RankFinite] (X : Set α) :
    M₁.rk (X ∩ (M₁.E ∩ M₂.E)) ≤ M₁.rk (X ∩ M₁.E) :=
  M₁.rk_mono (inter_subset_inter_right X inter_subset_left)

lemma rk_inter_inter_le_right [M₂.RankFinite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)) (X : Set α) :
    M₁.rk (X ∩ (M₁.E ∩ M₂.E)) ≤ M₂.rk (X ∩ M₂.E) := by
  rw [← restrict_rk_eq' M₁, hagree, restrict_rk_eq' M₂]
  exact M₂.rk_mono (inter_subset_inter_right X inter_subset_right)

/-- Un-truncated addition identity guarding `amalgamXi` against `ℕ`-subtraction clamping. -/
lemma amalgamXi_add_eq [M₁.RankFinite] (X : Set α) :
    amalgamXi M₁ M₂ X + M₁.rk (X ∩ (M₁.E ∩ M₂.E)) =
      M₁.rk (X ∩ M₁.E) + M₂.rk (X ∩ M₂.E) :=
  Nat.sub_add_cancel ((rk_inter_inter_le_left X).trans (Nat.le_add_right _ _))

@[simp] lemma amalgamXi_empty (M₁ M₂ : Matroid α) : amalgamXi M₁ M₂ ∅ = 0 := by
  simp [amalgamXi_def]

@[simp] lemma amalgamXi_inter_union (M₁ M₂ : Matroid α) (X : Set α) :
    amalgamXi M₁ M₂ (X ∩ (M₁.E ∪ M₂.E)) = amalgamXi M₁ M₂ X := by
  rw [amalgamXi_def, amalgamXi_def, inter_assoc, inter_eq_right.mpr subset_union_left,
    inter_assoc, inter_eq_right.mpr subset_union_right,
    inter_assoc, inter_eq_right.mpr (inter_subset_left.trans subset_union_left)]

lemma amalgamXi_comm (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)) (X : Set α) :
    amalgamXi M₁ M₂ X = amalgamXi M₂ M₁ X := by
  have hT : M₁.rk (X ∩ (M₁.E ∩ M₂.E)) = M₂.rk (X ∩ (M₂.E ∩ M₁.E)) := by
    rw [← restrict_rk_eq' M₁, hagree, restrict_rk_eq' M₂, inter_comm M₁.E M₂.E]
  rw [amalgamXi_def, amalgamXi_def, hT, add_comm]

lemma amalgamXi_of_subset_left (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hX : X ⊆ M₁.E) : amalgamXi M₁ M₂ X = M₁.rk X := by
  have h1 : X ∩ M₁.E = X := inter_eq_self_of_subset_left hX
  have hT : M₂.rk (X ∩ (M₁.E ∩ M₂.E)) = M₁.rk (X ∩ (M₁.E ∩ M₂.E)) := by
    rw [← restrict_rk_eq' M₂, ← hagree, restrict_rk_eq' M₁]
  rw [amalgamXi_def, h1, show X ∩ M₂.E = X ∩ (M₁.E ∩ M₂.E) by rw [← inter_assoc, h1],
    hT, Nat.add_sub_cancel]

lemma amalgamXi_of_subset_right (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hX : X ⊆ M₂.E) : amalgamXi M₁ M₂ X = M₂.rk X := by
  rw [amalgamXi_comm hagree]
  exact amalgamXi_of_subset_left (by rw [inter_comm]; exact hagree.symm) hX

lemma rk_le_amalgamXi_left [M₁.RankFinite] [M₂.RankFinite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)) (X : Set α) :
    M₁.rk (X ∩ M₁.E) ≤ amalgamXi M₁ M₂ X := by
  have := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) X; have := rk_inter_inter_le_right hagree X; omega

lemma rk_le_amalgamXi_right [M₁.RankFinite] (X : Set α) :
    M₂.rk (X ∩ M₂.E) ≤ amalgamXi M₁ M₂ X := by
  have := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) X
  have := rk_inter_inter_le_left (M₁ := M₁) (M₂ := M₂) X; omega

/-- For any amalgam `M` of two finite-rank matroids `M₁, M₂`, `M.rk X ≤ amalgamXi M₁ M₂ X`. -/
lemma IsAmalgam.rk_le_xi {M : Matroid α} [M₁.RankFinite] [M₂.RankFinite]
    (h : M.IsAmalgam M₁ M₂) (X : Set α) : M.rk X ≤ amalgamXi M₁ M₂ X := by
  have := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) X; have := h.rk_add_le X; omega

private lemma rk_submod_insert_of_subset {M : Matroid α} [M.RankFinite] {T : Set α} {e : α}
    (hTM : T ⊆ M.E) (heX : e ∉ X) :
    M.rk (X ∩ T) + M.rk (insert e (X ∩ M.E)) ≤ M.rk (X ∩ M.E) + M.rk (insert e (X ∩ T)) := by
  have hi : (X ∩ M.E) ∩ insert e (X ∩ T) = X ∩ T := ext fun z ↦ by
    simp only [mem_inter_iff, mem_insert_iff]
    exact ⟨fun ⟨⟨hzX, _⟩, h⟩ ↦ h.elim (fun hze ↦ (heX (hze ▸ hzX)).elim) id,
      fun h ↦ ⟨⟨h.1, hTM h.2⟩, Or.inr h⟩⟩
  have hu : (X ∩ M.E) ∪ insert e (X ∩ T) = insert e (X ∩ M.E) := by
    rw [union_insert, union_eq_left.mpr (inter_subset_inter_right X hTM)]
  have hsub := M.rk_submod (X ∩ M.E) (insert e (X ∩ T))
  rwa [hi, hu] at hsub

/-- Inserting a single element increases `amalgamXi M₁ M₂ X` by at most `1`. -/
lemma amalgamXi_insert_le [M₁.RankFinite] [M₂.RankFinite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)) (X : Set α) (e : α) :
    amalgamXi M₁ M₂ (insert e X) ≤ amalgamXi M₁ M₂ X + 1 := by
  by_cases heX : e ∈ X
  · rw [insert_eq_of_mem heX]; exact Nat.le_succ _
  have haddX := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) X
  have haddI := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) (insert e X)
  by_cases he₁ : e ∈ M₁.E <;> by_cases he₂ : e ∈ M₂.E
  · rw [insert_inter_of_mem he₁, insert_inter_of_mem he₂,
      insert_inter_of_mem (show e ∈ M₁.E ∩ M₂.E from ⟨he₁, he₂⟩)] at haddI
    have := rk_submod_insert_of_subset (M := M₁) (T := M₁.E ∩ M₂.E) inter_subset_left heX
    have h2 := rk_submod_insert_of_subset (M := M₂) (T := M₁.E ∩ M₂.E) inter_subset_right heX
    have hsub : insert e (X ∩ (M₁.E ∩ M₂.E)) ⊆ M₁.E ∩ M₂.E :=
      insert_subset ⟨he₁, he₂⟩ inter_subset_right
    rw [← restrict_rk_eq M₂ hsub, ← restrict_rk_eq M₂ inter_subset_right, ← hagree,
      restrict_rk_eq M₁ hsub, restrict_rk_eq M₁ inter_subset_right] at h2
    have := rk_insert_le (M₁.isRkFinite_set (X ∩ (M₁.E ∩ M₂.E))) e; omega
  · rw [insert_inter_of_mem he₁, insert_inter_of_notMem he₂,
      insert_inter_of_notMem (show e ∉ M₁.E ∩ M₂.E from fun h ↦ he₂ h.2)] at haddI
    have := rk_insert_le (M₁.isRkFinite_set (X ∩ M₁.E)) e; omega
  · rw [insert_inter_of_notMem he₁, insert_inter_of_mem he₂,
      insert_inter_of_notMem (show e ∉ M₁.E ∩ M₂.E from fun h ↦ he₁ h.1)] at haddI
    have := rk_insert_le (M₂.isRkFinite_set (X ∩ M₂.E)) e; omega
  · rw [insert_inter_of_notMem he₁, insert_inter_of_notMem he₂,
      insert_inter_of_notMem (show e ∉ M₁.E ∩ M₂.E from fun h ↦ he₁ h.1)] at haddI; omega

private lemma rk_union_restrict_closure {M : Matroid α} [M.RankFinite] {T Y : Set α}
    (hTM : T ⊆ M.E) : M.rk ((Y ∪ (M ↾ T).closure (Y ∩ T)) ∩ M.E) = M.rk (Y ∩ M.E) := by
  have hFT : (M ↾ T).closure (Y ∩ T) ⊆ T := (M ↾ T).closure_subset_ground (Y ∩ T)
  have hcl : (M ↾ T).closure (Y ∩ T) ⊆ M.closure (Y ∩ M.E) := by
    rw [M.restrict_closure_eq inter_subset_right hTM]
    exact inter_subset_left.trans (M.closure_subset_closure (inter_subset_inter_right Y hTM))
  refine le_antisymm ((M.rk_mono (by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left (hFT.trans hTM)]
    exact union_subset (M.subset_closure _ inter_subset_right) hcl)).trans_eq (M.rk_closure_eq _))
    (M.rk_mono (inter_subset_inter_left M.E subset_union_left))

private lemma amalgamXi_union_restrict_closure [M₁.RankFinite] [M₂.RankFinite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)) (Y : Set α) :
    let T := M₁.E ∩ M₂.E; let F := (M₁ ↾ T).closure (Y ∩ T)
    (Y ∪ F) ∩ T = F ∧ amalgamXi M₁ M₂ (Y ∪ F) = amalgamXi M₁ M₂ Y := by
  intro T F
  have hFT : F ⊆ T := (M₁ ↾ T).closure_subset_ground (Y ∩ T)
  have hinterT : (Y ∪ F) ∩ T = F := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hFT,
      union_eq_right.mpr ((M₁ ↾ T).subset_closure (Y ∩ T) inter_subset_right)]
  refine ⟨hinterT, ?_⟩
  have hrk₁ : M₁.rk ((Y ∪ F) ∩ M₁.E) = M₁.rk (Y ∩ M₁.E) :=
    rk_union_restrict_closure inter_subset_left
  have hrk₂ : M₂.rk ((Y ∪ F) ∩ M₂.E) = M₂.rk (Y ∩ M₂.E) := by
    have : F = (M₂ ↾ T).closure (Y ∩ T) := by rw [← hagree]
    rw [this]; exact rk_union_restrict_closure inter_subset_right
  have hrkT : M₁.rk ((Y ∪ F) ∩ T) = M₁.rk (Y ∩ T) := by
    rw [hinterT, ← restrict_rk_eq M₁ hFT]
    change (M₁ ↾ T).rk ((M₁ ↾ T).closure (Y ∩ T)) = M₁.rk (Y ∩ T)
    rw [rk_closure_eq, restrict_rk_eq M₁ inter_subset_right]
  rw [amalgamXi_def, amalgamXi_def, hrk₁, hrk₂, hrkT]

/-- Upper-minimization rank candidate `η(X)` for the proper amalgam of `M₁` and `M₂`. Intersecting
`X` with `M₁.E ∪ M₂.E` keeps the feasible set nonempty (preventing `sInf ∅ = 0`). -/
noncomputable def amalgamRank (M₁ M₂ : Matroid α) (X : Set α) : ℕ :=
  sInf (amalgamXi M₁ M₂ '' {Y : Set α | X ∩ (M₁.E ∪ M₂.E) ⊆ Y ∧ Y ⊆ M₁.E ∪ M₂.E})

lemma amalgamRank_def (M₁ M₂ : Matroid α) (X : Set α) :
    amalgamRank M₁ M₂ X =
      sInf (amalgamXi M₁ M₂ '' {Y : Set α | X ∩ (M₁.E ∪ M₂.E) ⊆ Y ∧ Y ⊆ M₁.E ∪ M₂.E}) := rfl

@[simp] lemma amalgamRank_inter_union (M₁ M₂ : Matroid α) (X : Set α) :
    amalgamRank M₁ M₂ (X ∩ (M₁.E ∪ M₂.E)) = amalgamRank M₁ M₂ X := by
  rw [amalgamRank_def, amalgamRank_def, inter_assoc, inter_self]

/-- On `X ⊆ M₁.E ∪ M₂.E`, `amalgamRank M₁ M₂ X` takes the standard textbook `sInf` form. -/
theorem amalgamRank_eq_sInf (M₁ M₂ : Matroid α) (hX : X ⊆ M₁.E ∪ M₂.E) :
    amalgamRank M₁ M₂ X = sInf (amalgamXi M₁ M₂ '' {Y : Set α | X ⊆ Y ∧ Y ⊆ M₁.E ∪ M₂.E}) := by
  rw [amalgamRank_def, inter_eq_self_of_subset_left hX]

lemma amalgamRank_le_xi (hXY : X ∩ (M₁.E ∪ M₂.E) ⊆ Y) (hYE : Y ⊆ M₁.E ∪ M₂.E) :
    amalgamRank M₁ M₂ X ≤ amalgamXi M₁ M₂ Y := Nat.sInf_le ⟨Y, ⟨hXY, hYE⟩, rfl⟩

/-- `amalgamRank M₁ M₂ X` is attained by some `Y` with `X ∩ (M₁.E ∪ M₂.E) ⊆ Y ⊆ M₁.E ∪ M₂.E`. -/
theorem exists_amalgamRank_eq_xi (M₁ M₂ : Matroid α) (X : Set α) :
    ∃ Y, X ∩ (M₁.E ∪ M₂.E) ⊆ Y ∧ Y ⊆ M₁.E ∪ M₂.E ∧ amalgamRank M₁ M₂ X = amalgamXi M₁ M₂ Y := by
  obtain ⟨Y, ⟨hXY, hYE⟩, hYeq⟩ := Nat.sInf_mem (⟨_, X ∩ (M₁.E ∪ M₂.E),
    ⟨Subset.rfl, inter_subset_right⟩, rfl⟩ : (amalgamXi M₁ M₂ ''
      {Y : Set α | X ∩ (M₁.E ∪ M₂.E) ⊆ Y ∧ Y ⊆ M₁.E ∪ M₂.E}).Nonempty)
  exact ⟨Y, hXY, hYE, hYeq.symm⟩

lemma amalgamRank_mono (M₁ M₂ : Matroid α) : Monotone (amalgamRank M₁ M₂) := fun _ X₂ hX ↦ by
  obtain ⟨Y, hX₂Y, hYE, hYeq⟩ := exists_amalgamRank_eq_xi M₁ M₂ X₂
  exact hYeq ▸ amalgamRank_le_xi ((inter_subset_inter_left _ hX).trans hX₂Y) hYE

lemma amalgamRank_comm (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)) (X : Set α) :
    amalgamRank M₁ M₂ X = amalgamRank M₂ M₁ X := by
  rw [amalgamRank_def, amalgamRank_def, union_comm M₁.E M₂.E]
  congr 1; ext k; simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨Y, hY, hk⟩ ↦ ⟨Y, hY, (amalgamXi_comm hagree Y) ▸ hk⟩,
    fun ⟨Y, hY, hk⟩ ↦ ⟨Y, hY, (amalgamXi_comm hagree Y).symm ▸ hk⟩⟩

section RankFinite
variable [M₁.RankFinite] [M₂.RankFinite]

/-- Flat-closure minimization: `amalgamRank M₁ M₂ X` is attained by a superset `Y` whose
intersection `Y ∩ (M₁.E ∩ M₂.E)` is a flat of `M₁ ↾ (M₁.E ∩ M₂.E)`. -/
theorem exists_isFlat_amalgamRank_eq_xi
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)) (X : Set α) :
    ∃ Y, X ∩ (M₁.E ∪ M₂.E) ⊆ Y ∧ Y ⊆ M₁.E ∪ M₂.E ∧
      (M₁ ↾ (M₁.E ∩ M₂.E)).IsFlat (Y ∩ (M₁.E ∩ M₂.E)) ∧
      amalgamRank M₁ M₂ X = amalgamXi M₁ M₂ Y := by
  obtain ⟨Y, hXY, hYE, hYeq⟩ := exists_amalgamRank_eq_xi M₁ M₂ X
  set T := M₁.E ∩ M₂.E; set F := (M₁ ↾ T).closure (Y ∩ T)
  have hcl := amalgamXi_union_restrict_closure hagree Y
  exact ⟨Y ∪ F, hXY.trans subset_union_left,
    union_subset hYE (((M₁ ↾ T).closure_subset_ground (Y ∩ T)).trans
      (inter_subset_left.trans subset_union_left)),
    hcl.1.symm ▸ (M₁ ↾ T).isFlat_closure (Y ∩ T), hYeq.trans hcl.2.symm⟩

/-- Tight flat-union minimization: for `X ⊆ M₁.E ∪ M₂.E`, `amalgamRank M₁ M₂ X` is attained at
`X ∪ F` for some flat `F` of `M₁ ↾ (M₁.E ∩ M₂.E)` containing `X ∩ (M₁.E ∩ M₂.E)`. -/
theorem exists_isFlat_amalgamRank_eq_union
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)) (hX : X ⊆ M₁.E ∪ M₂.E) :
    ∃ F, (M₁ ↾ (M₁.E ∩ M₂.E)).IsFlat F ∧ X ∩ (M₁.E ∩ M₂.E) ⊆ F ∧
      amalgamRank M₁ M₂ X = amalgamXi M₁ M₂ (X ∪ F) := by
  obtain ⟨Y, hXY, hYE, hflat, hYeq⟩ := exists_isFlat_amalgamRank_eq_xi hagree X
  rw [inter_eq_self_of_subset_left hX] at hXY
  have hXF_sub : X ∪ (Y ∩ (M₁.E ∩ M₂.E)) ⊆ Y := union_subset hXY inter_subset_left
  have hXFT_sub : X ∩ (M₁.E ∩ M₂.E) ⊆ Y ∩ (M₁.E ∩ M₂.E) := inter_subset_inter_left _ hXY
  have hxi_le : amalgamXi M₁ M₂ (X ∪ (Y ∩ (M₁.E ∩ M₂.E))) ≤ amalgamXi M₁ M₂ Y := by
    have hadd₁ := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) (X ∪ (Y ∩ (M₁.E ∩ M₂.E)))
    have := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) Y
    have := M₁.rk_mono (inter_subset_inter_left M₁.E hXF_sub)
    have := M₂.rk_mono (inter_subset_inter_left M₂.E hXF_sub)
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left inter_subset_right,
      union_eq_right.mpr hXFT_sub] at hadd₁; omega
  exact ⟨Y ∩ (M₁.E ∩ M₂.E), hflat, hXFT_sub, le_antisymm
    (amalgamRank_le_xi (inter_subset_left.trans subset_union_left) (hXF_sub.trans hYE))
    (hYeq ▸ hxi_le)⟩

lemma amalgamRank_of_subset_left (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hX : X ⊆ M₁.E) : amalgamRank M₁ M₂ X = M₁.rk X := by
  refine le_antisymm ((amalgamRank_le_xi inter_subset_left (hX.trans subset_union_left)).trans_eq
    (amalgamXi_of_subset_left hagree hX)) ?_
  obtain ⟨Y, hXY, _, hYeq⟩ := exists_amalgamRank_eq_xi M₁ M₂ X
  rw [inter_eq_self_of_subset_left (hX.trans subset_union_left)] at hXY
  rw [hYeq, ← inter_eq_self_of_subset_left hX]
  exact (M₁.rk_mono (inter_subset_inter_left M₁.E hXY)).trans (rk_le_amalgamXi_left hagree Y)

lemma amalgamRank_of_subset_right (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hX : X ⊆ M₂.E) : amalgamRank M₁ M₂ X = M₂.rk X := by
  rw [amalgamRank_comm hagree]
  exact amalgamRank_of_subset_left (by rw [inter_comm]; exact hagree.symm) hX

/-- **Proper-amalgam rank-axiom theorem**: if `M₁, M₂` are finite-rank matroids agreeing on
`T = M₁.E ∩ M₂.E` with `M₁ ↾ T` modular, then `amalgamRank M₁ M₂` satisfies `IsMatroidRankOn` on
`M₁.E ∪ M₂.E`. -/
theorem isMatroidRankOn_amalgamRank (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) :
    IsMatroidRankOn (M₁.E ∪ M₂.E) (amalgamRank M₁ M₂) := by
  refine ⟨Nat.eq_zero_of_le_zero ((amalgamRank_le_xi (by simp) (empty_subset _)).trans_eq
    (amalgamXi_empty M₁ M₂)), ?_, ?_⟩
  · intro X hXE e heE
    refine ⟨amalgamRank_mono M₁ M₂ (subset_insert e X), ?_⟩
    obtain ⟨Y, hXY, hYE, hYeq⟩ := exists_amalgamRank_eq_xi M₁ M₂ X
    rw [inter_eq_self_of_subset_left hXE] at hXY
    have := amalgamRank_le_xi (M₁ := M₁) (M₂ := M₂) (X := insert e X) (Y := insert e Y)
      (inter_subset_left.trans (insert_subset_insert hXY)) (insert_subset heE hYE)
    have := amalgamXi_insert_le hagree Y e; omega
  · intro X₁ hX₁E X₂ hX₂E
    obtain ⟨Y₁, hX₁Y, hY₁E, hF₁, _⟩ := exists_isFlat_amalgamRank_eq_xi hagree X₁
    obtain ⟨Y₂, hX₂Y, hY₂E, hF₂, _⟩ := exists_isFlat_amalgamRank_eq_xi hagree X₂
    rw [inter_eq_self_of_subset_left hX₁E] at hX₁Y; rw [inter_eq_self_of_subset_left hX₂E] at hX₂Y
    have := amalgamRank_le_xi (M₁ := M₁) (M₂ := M₂)
      (inter_subset_left.trans (inter_subset_inter hX₁Y hX₂Y)) (inter_subset_left.trans hY₁E)
    have := amalgamRank_le_xi (M₁ := M₁) (M₂ := M₂)
      (inter_subset_left.trans (union_subset_union hX₁Y hX₂Y)) (union_subset hY₁E hY₂E)
    have hmod_rk := hmod.rk_union_add_rk_inter hF₁ hF₂
    rw [restrict_rk_eq M₁ (union_subset inter_subset_right inter_subset_right),
      restrict_rk_eq M₁ (inter_subset_left.trans inter_subset_right),
      restrict_rk_eq M₁ inter_subset_right, restrict_rk_eq M₁ inter_subset_right] at hmod_rk
    have hi_dist : ∀ (S : Set α), (Y₁ ∩ Y₂) ∩ S = (Y₁ ∩ S) ∩ (Y₂ ∩ S) := fun S ↦ by
      ext z; simp only [mem_inter_iff]; tauto
    have := M₁.rk_submod (Y₁ ∩ M₁.E) (Y₂ ∩ M₁.E); have := M₂.rk_submod (Y₁ ∩ M₂.E) (Y₂ ∩ M₂.E)
    have := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) Y₁
    have := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) Y₂
    have hai := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) (Y₁ ∩ Y₂)
    have hau := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) (Y₁ ∪ Y₂)
    rw [union_inter_distrib_right, union_inter_distrib_right, union_inter_distrib_right] at hau
    rw [hi_dist (M₁.E ∩ M₂.E), hi_dist M₁.E, hi_dist M₂.E] at hai; omega

end RankFinite
end AmalgamRank

/-! ### 4. Proper Amalgam Construction and Universal Property -/

section ProperAmalgam
variable {α : Type*} {M₁ M₂ : Matroid α} {I X : Set α}

/-- **Oxley's proper amalgam** of two finite matroids `M₁` and `M₂` agreeing on a modular common
restriction `M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)`. It is the freest amalgam of `M₁` and `M₂`,
constructed on `M₁.E ∪ M₂.E` via `Matroid.ofSubmodularRank`. -/
noncomputable def properAmalgam (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) : Matroid α :=
  ofSubmodularRank (M₁.ground_finite.union M₂.ground_finite) (amalgamRank M₁ M₂)
    (isMatroidRankOn_amalgamRank hagree hmod)

/-- Ground set of `properAmalgam M₁ M₂ hagree hmod`. -/
@[simp, grind =] theorem properAmalgam_E (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) :
    (properAmalgam M₁ M₂ hagree hmod).E = M₁.E ∪ M₂.E := rfl

/-- The proper amalgam of two finite matroids is finite. -/
instance instFiniteProperAmalgam (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) :
    (properAmalgam M₁ M₂ hagree hmod).Finite := ⟨M₁.ground_finite.union M₂.ground_finite⟩

section BasicAPI
variable [M₁.Finite] [M₂.Finite]

section ImplicitArgs
variable {hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)}
  {hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid}

/-- Subset rank of `properAmalgam` agrees with `amalgamRank` on every set `X : Set α`. -/
@[simp] theorem properAmalgam_rk_eq (X : Set α) :
    (properAmalgam M₁ M₂ hagree hmod).rk X = amalgamRank M₁ M₂ X := by
  rw [properAmalgam, ofSubmodularRank_rk_eq', amalgamRank_inter_union]

/-- Textbook `sInf` rank formula for `properAmalgam` on any subset `X ⊆ M₁.E ∪ M₂.E`. -/
theorem properAmalgam_rk_eq_sInf (hX : X ⊆ M₁.E ∪ M₂.E) :
    (properAmalgam M₁ M₂ hagree hmod).rk X =
      sInf (amalgamXi M₁ M₂ '' {Y : Set α | X ⊆ Y ∧ Y ⊆ M₁.E ∪ M₂.E}) := by
  rw [properAmalgam_rk_eq, amalgamRank_eq_sInf M₁ M₂ hX]

/-- Independence characterization of `properAmalgam` via `amalgamRank`. -/
theorem properAmalgam_indep_iff :
    (properAmalgam M₁ M₂ hagree hmod).Indep I ↔
      I ⊆ M₁.E ∪ M₂.E ∧ amalgamRank M₁ M₂ I = I.ncard := Iff.rfl

/-- Independence criterion: `I` is independent in `properAmalgam` iff `I ⊆ M₁.E ∪ M₂.E` and
`I.ncard ≤ amalgamXi M₁ M₂ Y` for all `I ⊆ Y ⊆ M₁.E ∪ M₂.E`. -/
theorem properAmalgam_indep_iff_forall_le_xi :
    (properAmalgam M₁ M₂ hagree hmod).Indep I ↔
      I ⊆ M₁.E ∪ M₂.E ∧ ∀ Y, I ⊆ Y → Y ⊆ M₁.E ∪ M₂.E → I.ncard ≤ amalgamXi M₁ M₂ Y := by
  rw [properAmalgam_indep_iff]
  refine and_congr_right fun hIE ↦ ⟨fun heq Y hIY hYE ↦
    heq ▸ amalgamRank_le_xi (inter_subset_left.trans hIY) hYE, fun hall ↦ ?_⟩
  obtain ⟨Y, hIY, hYE, hYeq⟩ := exists_amalgamRank_eq_xi M₁ M₂ I
  rw [inter_eq_self_of_subset_left hIE] at hIY
  exact le_antisymm ((isMatroidRankOn_amalgamRank hagree hmod).le_ncard hIE
    ((M₁.ground_finite.union M₂.ground_finite).subset hIE)) (hYeq ▸ hall Y hIY hYE)

/-- Un-truncated addition-form independence criterion for `properAmalgam`. -/
theorem properAmalgam_indep_iff_forall_add_le :
    (properAmalgam M₁ M₂ hagree hmod).Indep I ↔
      I ⊆ M₁.E ∪ M₂.E ∧ ∀ Y, I ⊆ Y → Y ⊆ M₁.E ∪ M₂.E →
        I.ncard + M₁.rk (Y ∩ (M₁.E ∩ M₂.E)) ≤ M₁.rk (Y ∩ M₁.E) + M₂.rk (Y ∩ M₂.E) := by
  rw [properAmalgam_indep_iff_forall_le_xi]
  refine and_congr_right fun _ ↦ forall₃_congr fun Y _ _ ↦ ?_
  have := amalgamXi_add_eq (M₁ := M₁) (M₂ := M₂) Y; omega

/-- Flat-restricted independence criterion for `properAmalgam`. -/
theorem properAmalgam_indep_iff_forall_isFlat_le_xi :
    (properAmalgam M₁ M₂ hagree hmod).Indep I ↔
      I ⊆ M₁.E ∪ M₂.E ∧ ∀ Y, I ⊆ Y → Y ⊆ M₁.E ∪ M₂.E →
        (M₁ ↾ (M₁.E ∩ M₂.E)).IsFlat (Y ∩ (M₁.E ∩ M₂.E)) → I.ncard ≤ amalgamXi M₁ M₂ Y := by
  rw [properAmalgam_indep_iff_forall_le_xi]
  refine and_congr_right fun hIE ↦ ⟨fun h Y hIY hYE _ ↦ h Y hIY hYE, fun hall Y hIY hYE ↦ ?_⟩
  obtain ⟨Z, hIZ, hZE, hflat, hZeq⟩ := exists_isFlat_amalgamRank_eq_xi hagree I
  rw [inter_eq_self_of_subset_left hIE] at hIZ
  exact (hall Z hIZ hZE hflat).trans (hZeq ▸ amalgamRank_le_xi (inter_subset_left.trans hIY) hYE)

/-- Dependence criterion for `properAmalgam` on `X ⊆ M₁.E ∪ M₂.E`. -/
theorem properAmalgam_dep_iff_exists_xi_lt (hX : X ⊆ M₁.E ∪ M₂.E) :
    (properAmalgam M₁ M₂ hagree hmod).Dep X ↔
      ∃ Y, X ⊆ Y ∧ Y ⊆ M₁.E ∪ M₂.E ∧ amalgamXi M₁ M₂ Y < X.ncard := by
  rw [Dep, properAmalgam_E, and_iff_left hX, properAmalgam_indep_iff_forall_le_xi]
  simp only [hX, true_and, not_forall, not_le, exists_prop]

/-- Tight flat-union dependence criterion for `properAmalgam` on `X ⊆ M₁.E ∪ M₂.E`. -/
theorem properAmalgam_dep_iff_exists_isFlat_union_xi_lt (hX : X ⊆ M₁.E ∪ M₂.E) :
    (properAmalgam M₁ M₂ hagree hmod).Dep X ↔
      ∃ F, (M₁ ↾ (M₁.E ∩ M₂.E)).IsFlat F ∧ X ∩ (M₁.E ∩ M₂.E) ⊆ F ∧
        amalgamXi M₁ M₂ (X ∪ F) < X.ncard := by
  rw [Dep, properAmalgam_E, and_iff_left hX, properAmalgam_indep_iff]
  have hle := (isMatroidRankOn_amalgamRank hagree hmod).le_ncard hX
    ((M₁.ground_finite.union M₂.ground_finite).subset hX)
  refine ⟨fun hnot ↦ ?_, fun ⟨F, hflat, _, hlt⟩ ⟨_, heq⟩ ↦ ?_⟩
  · obtain ⟨F, hflat, hXF, hFeq⟩ := exists_isFlat_amalgamRank_eq_union hagree hX
    exact ⟨F, hflat, hXF, hFeq ▸ lt_of_le_of_ne hle fun heq ↦ hnot ⟨hX, heq⟩⟩
  · have : amalgamRank M₁ M₂ X ≤ amalgamXi M₁ M₂ (X ∪ F) :=
      amalgamRank_le_xi (inter_subset_left.trans subset_union_left)
        (union_subset hX (hflat.subset_ground.trans (inter_subset_left.trans subset_union_left)))
    omega

end ImplicitArgs

/-- Restricting `properAmalgam M₁ M₂ hagree hmod` to `M₁.E` recovers `M₁`. -/
@[simp] theorem properAmalgam_restrict_left
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) :
    (properAmalgam M₁ M₂ hagree hmod) ↾ M₁.E = M₁ := by
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [restrict_ground_eq] at hIE
  rw [restrict_indep_iff, and_iff_left hIE, properAmalgam_indep_iff,
    and_iff_right (hIE.trans subset_union_left), amalgamRank_of_subset_left hagree hIE]
  exact ⟨indep_of_rk_eq_ncard (M₁.set_finite I hIE) hIE, Indep.rk_eq_ncard⟩

/-- **Freest-amalgam universal property (rank form)**: for any amalgam `N` of finite matroids
`M₁, M₂` with modular common restriction, `N.rk X ≤ (properAmalgam ...).rk X` for every `X`. -/
theorem IsAmalgam.rk_le_properAmalgam_rk {N : Matroid α}
    (hN : N.IsAmalgam M₁ M₂) (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) (X : Set α) :
    N.rk X ≤ (properAmalgam M₁ M₂ hN.restrict_inter_eq hmod).rk X := by
  have _ : N.Finite := hN.finite; rw [properAmalgam_rk_eq]
  obtain ⟨Y, hXY, _, hYeq⟩ := exists_amalgamRank_eq_xi M₁ M₂ X; rw [hYeq]
  calc N.rk X = N.rk (X ∩ (M₁.E ∪ M₂.E)) := by rw [← hN.ground_eq, rk_inter_ground]
    _ ≤ N.rk Y := N.rk_mono hXY
    _ ≤ amalgamXi M₁ M₂ Y := hN.rk_le_xi Y

/-- **Freest-amalgam universal property (independence form)**: every set independent in any amalgam
`N` of `M₁` and `M₂` is independent in `properAmalgam M₁ M₂`. -/
theorem IsAmalgam.indep_properAmalgam {N : Matroid α}
    (hN : N.IsAmalgam M₁ M₂) (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) (hI : N.Indep I) :
    (properAmalgam M₁ M₂ hN.restrict_inter_eq hmod).Indep I := by
  have hIE : I ⊆ M₁.E ∪ M₂.E := hN.ground_eq ▸ hI.subset_ground
  have hle₁ : I.ncard ≤ amalgamRank M₁ M₂ I := by
    rw [← hI.rk_eq_ncard, ← properAmalgam_rk_eq (hagree := hN.restrict_inter_eq) (hmod := hmod)]
    exact hN.rk_le_properAmalgam_rk hmod I
  exact ⟨hIE, le_antisymm ((isMatroidRankOn_amalgamRank hN.restrict_inter_eq hmod).le_ncard hIE
    ((M₁.ground_finite.union M₂.ground_finite).subset hIE)) hle₁⟩

end BasicAPI

/-- Commutativity of `properAmalgam` in the two component matroids. -/
theorem properAmalgam_comm (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) :
    properAmalgam M₁ M₂ hagree hmod =
      properAmalgam M₂ M₁ (by rw [inter_comm]; exact hagree.symm)
        (by rw [inter_comm, ← hagree]; exact hmod) := by
  refine ext_indep (by rw [properAmalgam_E, properAmalgam_E, union_comm]) fun I hIE ↦ ?_
  rw [properAmalgam_E] at hIE
  have hIE' : I ⊆ M₂.E ∪ M₁.E := by rwa [union_comm] at hIE
  rw [properAmalgam_indep_iff, properAmalgam_indep_iff,
    and_iff_right hIE, and_iff_right hIE', amalgamRank_comm hagree]

/-- Restricting `properAmalgam M₁ M₂ hagree hmod` to `M₂.E` recovers `M₂`. -/
@[simp] theorem properAmalgam_restrict_right [M₁.Finite] [M₂.Finite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) :
    (properAmalgam M₁ M₂ hagree hmod) ↾ M₂.E = M₂ := by
  rw [properAmalgam_comm M₁ M₂ hagree hmod]; exact properAmalgam_restrict_left _ _

/-- **Proper-amalgam existence**: `properAmalgam M₁ M₂ hagree hmod` is an amalgam of `M₁` and
`M₂`. -/
theorem isAmalgam_properAmalgam (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid) :
    (properAmalgam M₁ M₂ hagree hmod).IsAmalgam M₁ M₂ :=
  ⟨properAmalgam_E M₁ M₂ hagree hmod, properAmalgam_restrict_left hagree hmod,
    properAmalgam_restrict_right hagree hmod⟩

/-- If `X ∩ M₁.E` is dependent in `M₁`, then `X` is dependent in `properAmalgam M₁ M₂`. -/
theorem properAmalgam_dep_of_dep_left [M₁.Finite] [M₂.Finite]
    {hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)}
    {hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid}
    (hX : X ⊆ M₁.E ∪ M₂.E) (hdep : M₁.Dep (X ∩ M₁.E)) :
    (properAmalgam M₁ M₂ hagree hmod).Dep X :=
  ⟨fun hI ↦ hdep.not_indep ((isAmalgam_properAmalgam M₁ M₂ hagree hmod).indep_inter_left hI),
    by rw [properAmalgam_E]; exact hX⟩

/-- If `X ∩ M₂.E` is dependent in `M₂`, then `X` is dependent in `properAmalgam M₁ M₂`. -/
theorem properAmalgam_dep_of_dep_right [M₁.Finite] [M₂.Finite]
    {hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E)}
    {hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid}
    (hX : X ⊆ M₁.E ∪ M₂.E) (hdep : M₂.Dep (X ∩ M₂.E)) :
    (properAmalgam M₁ M₂ hagree hmod).Dep X :=
  ⟨fun hI ↦ hdep.not_indep ((isAmalgam_properAmalgam M₁ M₂ hagree hmod).indep_inter_right hI),
    by rw [properAmalgam_E]; exact hX⟩

/-- When `M₁` and `M₂` have disjoint ground sets, `properAmalgam` equals `M₁.disjointSum M₂`. -/
theorem properAmalgam_eq_disjointSum (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hdj : Disjoint M₁.E M₂.E)
    (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E) := by rw [hdj.inter_eq]; simp)
    (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid := by
      rw [hdj.inter_eq]; exact isModularMatroid_restrict_empty M₁) :
    properAmalgam M₁ M₂ hagree hmod = M₁.disjointSum M₂ hdj := by
  have hD := disjointSum_isAmalgam M₁ M₂ hdj
  refine ext_indep (by rw [properAmalgam_E, disjointSum_ground_eq]) fun I hIE ↦ ?_
  rw [properAmalgam_E] at hIE
  refine ⟨fun hI ↦ ?_, fun hI ↦ hD.indep_properAmalgam hmod hI⟩
  have hIfin : I.Finite := (M₁.ground_finite.union M₂.ground_finite).subset hIE
  have : I.ncard = amalgamRank M₁ M₂ I := hI.2.symm
  have hxi : amalgamXi M₁ M₂ I = M₁.rk (I ∩ M₁.E) + M₂.rk (I ∩ M₂.E) := by
    rw [amalgamXi_def, hdj.inter_eq, inter_empty, rk_empty, Nat.sub_zero]
  have : amalgamRank M₁ M₂ I ≤ M₁.rk (I ∩ M₁.E) + M₂.rk (I ∩ M₂.E) :=
    hxi ▸ amalgamRank_le_xi inter_subset_left hIE
  have : (I ∩ M₁.E).ncard + (I ∩ M₂.E).ncard = I.ncard := by
    rw [← ncard_union_eq (hdj.mono inter_subset_right inter_subset_right)
      (hIfin.inter_of_left M₁.E) (hIfin.inter_of_left M₂.E),
      ← inter_union_distrib_left, inter_eq_self_of_subset_left hIE]
  have := rk_le_ncard (M := M₁) (hIfin.inter_of_left M₁.E)
  have := rk_le_ncard (M := M₂) (hIfin.inter_of_left M₂.E)
  exact disjointSum_indep_iff.mpr
    ⟨indep_of_rk_eq_ncard (hIfin.inter_of_left M₁.E) inter_subset_right (by omega),
      indep_of_rk_eq_ncard (hIfin.inter_of_left M₂.E) inter_subset_right (by omega), hIE⟩

/-- Nontrivial glued witness: two copies of `U_{2,3}` on `{0, 1, 2}` and `{0, 1, 3}` in `Fin 4`
agree on `{0, 1}`, and their proper amalgam is `U_{2,4}` (`rank = 2`, `{2, 3}` independent,
`{0, 2, 3}` dependent). -/
theorem exists_properAmalgam_nontrivial :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (_ : M₁.Finite) (_ : M₂.Finite)
      (hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E))
      (hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid),
      (M₁.E ∩ M₂.E).ncard = 2 ∧ (properAmalgam M₁ M₂ hagree hmod).IsAmalgam M₁ M₂ ∧
      (properAmalgam M₁ M₂ hagree hmod).rank = 2 ∧
      (properAmalgam M₁ M₂ hagree hmod).Indep ({2, 3} : Set (Fin 4)) ∧
      (properAmalgam M₁ M₂ hagree hmod).Dep ({0, 2, 3} : Set (Fin 4)) := by
  let E₁ : Set (Fin 4) := {0, 1, 2}; let E₂ : Set (Fin 4) := {0, 1, 3}
  let M₁ : Matroid (Fin 4) := unifOn E₁ 2; let M₂ : Matroid (Fin 4) := unifOn E₂ 2
  have hT : M₁.E ∩ M₂.E = ({0, 1} : Set (Fin 4)) := by ext x; fin_cases x <;> simp [M₁, M₂, E₁, E₂]
  have hU : M₁.E ∪ M₂.E = (univ : Set (Fin 4)) := by ext x; fin_cases x <;> simp [M₁, M₂, E₁, E₂]
  have hagree : M₁ ↾ (M₁.E ∩ M₂.E) = M₂ ↾ (M₁.E ∩ M₂.E) := ext_indep rfl fun I hI ↦ by
    rw [restrict_ground_eq] at hI
    have hI₁ : I ⊆ E₁ := hI.trans inter_subset_left
    have hI₂ : I ⊆ E₂ := hI.trans inter_subset_right
    rw [restrict_indep_iff, restrict_indep_iff, and_iff_left hI, and_iff_left hI,
      unifOn_indep_iff, unifOn_indep_iff, and_iff_right hI₁, and_iff_right hI₂]
  have hmod : (M₁ ↾ (M₁.E ∩ M₂.E)).IsModularMatroid :=
    isModularMatroid_restrict_of_rk_le_two <| by
      rw [unifOn_rk_eq (toFinite E₁)]; exact min_le_right _ _
  have hTcard : (M₁.E ∩ M₂.E).ncard = 2 := by rw [hT, ncard_pair (by decide : (0 : Fin 4) ≠ 1)]
  have hres : ∀ E : Set (Fin 4), (unif 2 4) ↾ E = unifOn E 2 := fun E ↦
    ext_indep rfl fun I hI ↦ by
      rw [restrict_ground_eq] at hI
      rw [restrict_indep_iff, unif_indep_iff, unifOn_indep_iff, and_iff_left hI, and_iff_right hI]
  have hU24 : (unif 2 4).IsAmalgam M₁ M₂ := ⟨by rw [unif_ground, hU], hres E₁, hres E₂⟩
  have hPeq : properAmalgam M₁ M₂ hagree hmod = unif 2 4 := by
    refine ext_indep (by rw [properAmalgam_E, hU, unif_ground]) fun I _ ↦
      ⟨fun hI ↦ ?_, fun hI ↦ hU24.indep_properAmalgam hmod hI⟩
    have h3 : ∀ {a b c : Fin 4}, a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Set (Fin 4)).ncard = 3 :=
      fun hab hac hbc ↦ by
        rw [ncard_insert_of_notMem (by simp [hab, hac]) (toFinite _), ncard_pair hbc]
    have hxi_univ : amalgamXi M₁ M₂ univ = 2 := by
      have hTE : (M₁.E ∩ M₂.E) ∩ E₁ = M₁.E ∩ M₂.E :=
        inter_eq_self_of_subset_left (show M₁.E ∩ M₂.E ⊆ E₁ from inter_subset_left)
      rw [amalgamXi_def, univ_inter, univ_inter, univ_inter,
        unifOn_rk_eq (toFinite E₁), unifOn_rk_eq (toFinite E₂), unifOn_rk_eq (toFinite E₁)]
      change min (E₁ ∩ E₁).ncard 2 + min (E₂ ∩ E₂).ncard 2 - min ((M₁.E ∩ M₂.E) ∩ E₁).ncard 2 = 2
      rw [inter_self, inter_self, hTE, h3 (by decide) (by decide) (by decide),
        h3 (by decide) (by decide) (by decide), hTcard]; rfl
    have hle : I.ncard ≤ 2 :=
      hxi_univ ▸ (properAmalgam_indep_iff_forall_le_xi.mp hI).2 univ (subset_univ I) (by rw [hU])
    rw [unif_indep_iff, ← (toFinite I).cast_ncard_eq]; exact_mod_cast hle
  refine ⟨M₁, M₂, inferInstance, inferInstance, hagree, hmod, hTcard,
    isAmalgam_properAmalgam M₁ M₂ hagree hmod, by rw [hPeq, unif_rank_eq]; decide, ?_, ?_⟩
  · rw [hPeq, unif_indep_iff, ← (toFinite _).cast_ncard_eq,
      ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
  · rw [hPeq, Dep, unif_ground, and_iff_left (subset_univ _), unif_indep_iff,
      ← (toFinite _).cast_ncard_eq,
      ncard_insert_of_notMem (by simp : (0 : Fin 4) ∉ ({2, 3} : Set (Fin 4))) (toFinite _),
      ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
    decide

end ProperAmalgam

/-! ### 5. Simplicity Transfer to Restrictions -/

section SimpleRestrict
variable {α : Type*} {M M₁ M₂ : Matroid α}

/-- Restricting a simple matroid `M` to any subset `R ⊆ M.E` yields a simple matroid. -/
lemma Simple.restrict [M.Simple] {R : Set α} (hR : R ⊆ M.E) : (M ↾ R).Simple where
  indep_of_encard_le_two _ hIR hcard :=
    restrict_indep_iff.mpr ⟨M.indep_of_encard_le_two (hIR.trans hR) hcard, hIR⟩

/-- If `M₁` is simple, its restriction to `M₁.E ∩ M₂.E` is simple. -/
instance instSimpleRestrictInterLeft [M₁.Simple] : (M₁ ↾ (M₁.E ∩ M₂.E)).Simple :=
  Simple.restrict inter_subset_left

end SimpleRestrict

end Matroid
