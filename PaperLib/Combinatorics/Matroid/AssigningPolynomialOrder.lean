/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.AssigningPolynomial
public import PaperLib.Combinatorics.Matroid.TuttePolynomial

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Order-Compatible Subsets and Kochol's Expansion of the Assigning Polynomial

Develops $(M, \prec)$-compatible and dual-order-compatible subsets (`Matroid.IsOrderCompatible`,
`Matroid.IsDualOrderCompatible`) on linearly ordered matroids, proves Kochol's (2024) expansion
of the homogeneous $\alpha$-assigning polynomial over dual-order-compatible subsets
(`Matroid.IsHomogeneousAssigning.assigningPoly_eq_sum_isDualOrderCompatible`) and its integer
evaluation formula
(`Matroid.IsHomogeneousAssigning.assigningPoly_eval_eq_sum_isDualOrderCompatible`), and provides
concrete non-vacuity and sharpness witnesses.

## Main declarations

- Order-compatible and dual-order-compatible subsets: `Matroid.IsOrderCompatible`,
  `Matroid.isOrderCompatible_def`, `Matroid.isOrderCompatible_iff`,
  `Matroid.IsOrderCompatible.subset_ground`, `Matroid.isOrderCompatible_empty`,
  `Matroid.isOrderCompatible_emptyOn`, `Matroid.IsDualOrderCompatible`,
  `Matroid.isDualOrderCompatible_def`, `Matroid.isDualOrderCompatible_iff`,
  `Matroid.IsDualOrderCompatible.subset_ground`, `Matroid.isDualOrderCompatible_empty`,
  `Matroid.isDualOrderCompatible_emptyOn`.
- Dual-order-compatible expansion (Kochol 2024):
  `Matroid.IsHomogeneousAssigning.assigningPoly_eq_sum_isDualOrderCompatible`,
  `Matroid.IsHomogeneousAssigning.assigningPoly_eval_eq_sum_isDualOrderCompatible`.
- Non-vacuity and sharpness witnesses: `Matroid.exists_proper_nontrivial_assigningPoly_witness`,
  `Matroid.exists_improper_loop_vanishing_witness`,
  `Matroid.exists_nonHomogeneous_deletionContraction_failure_witness`.

## References

* Houshan Fu, *Polynomials counting group colorings in graphs*, arXiv:2409.12404 (2026) (source
  licensed under CC BY 4.0).
-/

public section

universe u

open Set Function

namespace Matroid

/-! ### 1. Order-Compatible and Dual-Order-Compatible Subsets -/

section OrderCompatible

variable {α : Type u}

/-- A subset `X : Set α` is `(M, ≺)`-compatible (`IsOrderCompatible`) if `X ⊆ M.E` and `X ∩ C ≠ {m}`
for every circuit `C` of `M` with minimum element `m`. -/
def IsOrderCompatible (M : Matroid α) [LinearOrder α] (X : Set α) : Prop :=
  X ⊆ M.E ∧ ∀ C : Set α, ∀ m : α, M.IsCircuit C → IsLeast C m → X ∩ C ≠ {m}

/-- Unfolded definition of `Matroid.IsOrderCompatible`. -/
theorem isOrderCompatible_def (M : Matroid α) [LinearOrder α] (X : Set α) :
    M.IsOrderCompatible X =
      (X ⊆ M.E ∧ ∀ C : Set α, ∀ m : α, M.IsCircuit C → IsLeast C m → X ∩ C ≠ {m}) := by
  rfl

/-- Characterization of `Matroid.IsOrderCompatible`. -/
theorem isOrderCompatible_iff {M : Matroid α} [LinearOrder α] {X : Set α} :
    M.IsOrderCompatible X ↔
      X ⊆ M.E ∧ ∀ C : Set α, ∀ m : α, M.IsCircuit C → IsLeast C m → X ∩ C ≠ {m} :=
  Iff.rfl

/-- Every `(M, ≺)`-compatible subset lies in the ground set `M.E`. -/
theorem IsOrderCompatible.subset_ground {M : Matroid α} [LinearOrder α] {X : Set α}
    (hX : M.IsOrderCompatible X) : X ⊆ M.E := hX.1

/-- The empty set is `(M, ≺)`-compatible in every matroid `M`. -/
@[simp]
theorem isOrderCompatible_empty (M : Matroid α) [LinearOrder α] : M.IsOrderCompatible ∅ :=
  ⟨empty_subset M.E, fun _ m _ _ h ↦ (singleton_nonempty m).ne_empty (h.symm.trans (empty_inter _))⟩

/-- On the empty matroid `emptyOn α`, only `∅` is order-compatible. -/
@[simp]
theorem isOrderCompatible_emptyOn [LinearOrder α] {X : Set α} :
    (emptyOn α).IsOrderCompatible X ↔ X = ∅ :=
  ⟨fun h ↦ subset_empty_iff.mp h.1, fun h ↦ h ▸ isOrderCompatible_empty (emptyOn α)⟩

/-- A subset `X : Set α` is dual-order-compatible (`X ∈ ℰ(M, ≺)`) if it is `(M✶, ≺)`-compatible
in the dual matroid `M✶`. -/
def IsDualOrderCompatible (M : Matroid α) [LinearOrder α] (X : Set α) : Prop :=
  M✶.IsOrderCompatible X

/-- Unfolded definition of `Matroid.IsDualOrderCompatible`. -/
theorem isDualOrderCompatible_def (M : Matroid α) [LinearOrder α] (X : Set α) :
    M.IsDualOrderCompatible X = M✶.IsOrderCompatible X := by
  rfl

/-- Characterization of `Matroid.IsDualOrderCompatible`. -/
theorem isDualOrderCompatible_iff {M : Matroid α} [LinearOrder α] {X : Set α} :
    M.IsDualOrderCompatible X ↔ M✶.IsOrderCompatible X :=
  Iff.rfl

/-- Every dual-order-compatible subset of `M` lies in the ground set `M.E`. -/
theorem IsDualOrderCompatible.subset_ground {M : Matroid α} [LinearOrder α] {X : Set α}
    (hX : M.IsDualOrderCompatible X) : X ⊆ M.E := by
  simpa [dual_ground] using hX.1

/-- The empty set is dual-order-compatible in every matroid `M`. -/
@[simp]
theorem isDualOrderCompatible_empty (M : Matroid α) [LinearOrder α] :
    M.IsDualOrderCompatible ∅ :=
  isOrderCompatible_empty M✶

/-- On the empty matroid `emptyOn α`, only `∅` is dual-order-compatible. -/
@[simp]
theorem isDualOrderCompatible_emptyOn [LinearOrder α] {X : Set α} :
    (emptyOn α).IsDualOrderCompatible X ↔ X = ∅ := by
  rw [isDualOrderCompatible_iff, emptyOn_dual_eq, isOrderCompatible_emptyOn]

end OrderCompatible

/-! ### 2. Kochol's Dual-Order-Compatible Expansion -/

section DualOrderExpansion

variable {α : Type u}

private lemma induction_ncard_ground (P : ∀ M : Matroid α, [M.Finite] → Prop)
    (hbase : ∀ M : Matroid α, [M.Finite] → M.E = ∅ → P M)
    (hstep : ∀ M : Matroid α, [M.Finite] → M.E.Nonempty →
      (∀ N : Matroid α, [N.Finite] → N.E.ncard < M.E.ncard → P N) → P M)
    (M : Matroid α) [M.Finite] : P M := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n → P M from
    this M.E.ncard M le_rfl
  intro n; induction n with
  | zero => intro M _ h0; exact hbase M ((ncard_eq_zero M.ground_finite).mp (by omega))
  | succ n ih =>
    intro M _ hle; rcases eq_or_lt_of_le hle with _ | hlt
    · exact hstep M (nonempty_of_ncard_ne_zero (by omega)) fun N _ _ ↦ ih N (by omega)
    · exact ih M (Nat.lt_succ_iff.mp hlt)

private lemma deleteElem_ncard_lt {M : Matroid α} [M.Finite] {e : α} (he : e ∈ M.E) :
    (M ＼ {e}).E.ncard < M.E.ncard := by
  have h := ncard_sdiff_singleton_add_one he M.ground_finite; rw [delete_ground]; omega

private lemma contractElem_ncard_lt {M : Matroid α} [M.Finite] {e : α} (he : e ∈ M.E) :
    (M ／ {e}).E.ncard < M.E.ncard := by
  have h := ncard_sdiff_singleton_add_one he M.ground_finite; rw [contract_ground]; omega

private lemma exists_isGreatest_of_finite [LinearOrder α] {s : Set α} (hs : s.Finite)
    (hne : s.Nonempty) : ∃ x, IsGreatest s x :=
  ⟨hs.toFinset.max' (hs.toFinset_nonempty.mpr hne), by
    simpa [hs.coe_toFinset] using Finset.isGreatest_max' hs.toFinset (hs.toFinset_nonempty.mpr hne)⟩

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma finsum_subtype_split_elem {M : Matroid α} [M.Finite] {e : α}
    (P Q₀ Q₁ : Set α → Prop) (hP : ∀ X, P X → X ⊆ M.E)
    (hQ₀ : ∀ S, Q₀ S → S ⊆ M.E \ {e}) (hQ₁ : ∀ S, Q₁ S → S ⊆ M.E \ {e})
    (hiff₀ : ∀ S, S ⊆ M.E \ {e} → (P S ↔ Q₀ S))
    (hiff₁ : ∀ S, S ⊆ M.E \ {e} → (P (insert e S) ↔ Q₁ S))
    {R : Type*} [AddCommMonoid R] (f : Set α → R) :
    (∑ᶠ X : {X : Set α // P X}, f X.val) =
      (∑ᶠ S : {S : Set α // Q₀ S}, f S.val) +
        (∑ᶠ S : {S : Set α // Q₁ S}, f (insert e S.val)) := by
  rw [finsum_subtype_eq_finsum_cond (f := f) P, finsum_subtype_eq_finsum_cond (f := f) Q₀,
    finsum_subtype_eq_finsum_cond (f := fun S ↦ f (insert e S)) Q₁]
  have hpart : {X : Set α | P X} = {S : Set α | Q₀ S} ∪ (insert e '' {S : Set α | Q₁ S}) := by
    ext X; simp only [Set.mem_ofPred_eq, mem_union, mem_image]
    constructor
    · intro hPX
      by_cases heX : e ∈ X
      · refine Or.inr ⟨X \ {e}, ?_, by rw [insert_sdiff_singleton, insert_eq_of_mem heX]⟩
        have hsub : X \ {e} ⊆ M.E \ {e} := sdiff_subset_sdiff_left (hP X hPX)
        exact (hiff₁ (X \ {e}) hsub).mp (by rwa [insert_sdiff_singleton, insert_eq_of_mem heX])
      · exact Or.inl ((hiff₀ X (subset_sdiff_singleton (hP X hPX) heX)).mp hPX)
    · rintro (h0 | ⟨S, h1, rfl⟩)
      · exact (hiff₀ X (hQ₀ X h0)).mpr h0
      · exact (hiff₁ S (hQ₁ S h1)).mpr h1
  have hdisj : Disjoint {S : Set α | Q₀ S} (insert e '' {S : Set α | Q₁ S}) :=
    disjoint_iff_forall_ne.mpr fun S hS _ ⟨T, _, hT⟩ hEq ↦
      (hQ₀ S hS (hEq ▸ hT ▸ mem_insert e T)).2 rfl
  have hinj : InjOn (insert e) {S : Set α | Q₁ S} := fun S₁ hS₁ S₂ hS₂ hEq ↦ by
    simpa [insert_sdiff_self_of_notMem (fun h ↦ (hQ₁ S₁ hS₁ h).2 rfl),
      insert_sdiff_self_of_notMem (fun h ↦ (hQ₁ S₂ hS₂ h).2 rfl)] using
      congr_arg (· \ {e}) hEq
  have hfin₀ : {S : Set α | Q₀ S}.Finite :=
    M.ground_finite.powerset.subset fun S hS ↦ (hQ₀ S hS).trans sdiff_subset
  have hfin₁ : {S : Set α | Q₁ S}.Finite :=
    M.ground_finite.powerset.subset fun S hS ↦ (hQ₁ S hS).trans sdiff_subset
  change (∑ᶠ X ∈ {X : Set α | P X}, f X) =
    (∑ᶠ S ∈ {S : Set α | Q₀ S}, f S) + (∑ᶠ S ∈ {S : Set α | Q₁ S}, f (insert e S))
  rw [hpart, finsum_mem_union hdisj hfin₀ (hfin₁.image (insert e)), finsum_mem_image hinj]

private lemma notMem_of_isColoop_of_isDualOrderCompatible [LinearOrder α] {M : Matroid α}
    {e : α} (he : M.IsColoop e) {X : Set α} (hX : M.IsDualOrderCompatible X) : e ∉ X := by
  intro heX
  exact hX.2 {e} e (singleton_isCircuit.mpr he.dual_isLoop)
    ⟨mem_singleton e, fun _ hy ↦ hy.ge⟩
    (inter_eq_self_of_subset_right (singleton_subset_iff.mpr heX))

private lemma isDualOrderCompatible_iff_deleteElem_of_isColoop [LinearOrder α] {M : Matroid α}
    {e : α} (he : M.IsColoop e) {S : Set α} (hS : S ⊆ M.E \ {e}) :
    M.IsDualOrderCompatible S ↔ (M ＼ {e}).IsDualOrderCompatible S := by
  have hdual : (M ＼ {e})✶ = M✶ ＼ {e} := by
    rw [dual_delete, contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr he.dual_isLoop)]
  rw [isDualOrderCompatible_iff, isDualOrderCompatible_iff, isOrderCompatible_iff,
    isOrderCompatible_iff, hdual, delete_ground, dual_ground,
    and_iff_right (hS.trans sdiff_subset), and_iff_right hS]
  refine ⟨fun h C m hC hm ↦ h C m hC.of_delete hm, fun h C m hC hm ↦ ?_⟩
  by_cases heC : e ∈ C
  · have hCeq : C = {e} :=
      ((singleton_isCircuit.mpr he.dual_isLoop).eq_of_subset_isCircuit hC
        (singleton_subset_iff.mpr heC)).symm
    have hme : m = e := mem_singleton_iff.mp (hCeq ▸ hm.1)
    rw [hCeq, hme]
    intro heq
    exact (hS (heq.symm ▸ mem_singleton e : e ∈ S ∩ {e}).1).2 rfl
  · exact h C m (delete_isCircuit_iff.mpr ⟨hC, disjoint_singleton_right.mpr heC⟩) hm

private lemma isDualOrderCompatible_iff_deleteElem_of_isLoop [LinearOrder α] {M : Matroid α}
    {e : α} (he : M.IsLoop e) {S : Set α} (hS : S ⊆ M.E \ {e}) :
    M.IsDualOrderCompatible S ↔ (M ＼ {e}).IsDualOrderCompatible S := by
  have hdual : (M ＼ {e})✶ = M✶ ＼ {e} := by
    rw [dual_delete,
      contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr he.dual_isColoop)]
  rw [isDualOrderCompatible_iff, isDualOrderCompatible_iff, isOrderCompatible_iff,
    isOrderCompatible_iff, hdual, delete_ground, dual_ground,
    and_iff_right (hS.trans sdiff_subset), and_iff_right hS]
  refine ⟨fun h C m hC hm ↦ h C m hC.of_delete hm, fun h C m hC hm ↦ ?_⟩
  have heC : e ∉ C := he.dual_isColoop.notMem_isCircuit hC
  exact h C m (delete_isCircuit_iff.mpr ⟨hC, disjoint_singleton_right.mpr heC⟩) hm

private lemma isDualOrderCompatible_insert_iff_deleteElem_of_isLoop [LinearOrder α]
    {M : Matroid α} {e : α} (he : M.IsLoop e) {S : Set α} (hS : S ⊆ M.E \ {e}) :
    M.IsDualOrderCompatible (insert e S) ↔ (M ＼ {e}).IsDualOrderCompatible S := by
  have hdual : (M ＼ {e})✶ = M✶ ＼ {e} := by
    rw [dual_delete,
      contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr he.dual_isColoop)]
  rw [isDualOrderCompatible_iff, isDualOrderCompatible_iff, isOrderCompatible_iff,
    isOrderCompatible_iff, hdual, delete_ground, dual_ground,
    and_iff_right (insert_subset he.mem_ground (hS.trans sdiff_subset)), and_iff_right hS]
  refine ⟨fun h C m hC hm ↦ ?_, fun h C m hC hm ↦ ?_⟩
  · have heC : e ∉ C := he.dual_isColoop.notMem_isCircuit hC.of_delete
    have hinter : insert e S ∩ C = S ∩ C := by
      ext x; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hx, hxC⟩ ↦ ⟨hx.resolve_left fun hxe ↦ heC (hxe ▸ hxC), hxC⟩,
        fun ⟨hxS, hxC⟩ ↦ ⟨Or.inr hxS, hxC⟩⟩
    rw [← hinter]; exact h C m hC.of_delete hm
  · have heC : e ∉ C := he.dual_isColoop.notMem_isCircuit hC
    have hinter : insert e S ∩ C = S ∩ C := by
      ext x; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hx, hxC⟩ ↦ ⟨hx.resolve_left fun hxe ↦ heC (hxe ▸ hxC), hxC⟩,
        fun ⟨hxS, hxC⟩ ↦ ⟨Or.inr hxS, hxC⟩⟩
    rw [hinter]
    exact h C m (delete_isCircuit_iff.mpr ⟨hC, disjoint_singleton_right.mpr heC⟩) hm

private lemma isDualOrderCompatible_iff_deleteElem_of_isGreatest [LinearOrder α]
    {M : Matroid α} {e : α} (he : IsGreatest M.E e) (hnc : ¬ M.IsColoop e)
    {S : Set α} (hS : S ⊆ M.E \ {e}) :
    M.IsDualOrderCompatible S ↔ (M ＼ {e}).IsDualOrderCompatible S := by
  have heS : e ∉ S := fun h ↦ (hS h).2 rfl
  rw [isDualOrderCompatible_iff, isDualOrderCompatible_iff, isOrderCompatible_iff,
    isOrderCompatible_iff, dual_delete, contract_ground, dual_ground,
    and_iff_right (hS.trans sdiff_subset), and_iff_right hS]
  constructor
  · intro h D m hD hmD
    obtain ⟨C, hC, hDC, hCDu⟩ := hD.exists_subset_isCircuit_of_contract
    have heD : e ∉ D := fun h ↦ (hD.subset_ground h).2 rfl
    by_cases heC : e ∈ C
    · have hm_lt_e : m < e :=
        lt_of_le_of_ne (he.2 (hC.subset_ground (hDC hmD.1))) fun h ↦ heD (h ▸ hmD.1)
      have hmC : IsLeast C m := ⟨hDC hmD.1, fun x hxC ↦ by
        rcases eq_or_ne x e with rfl | hxe
        · exact hm_lt_e.le
        · exact hmD.2 ((hCDu hxC).resolve_right hxe)⟩
      have hinter : S ∩ D = S ∩ C := by
        ext x; simp only [mem_inter_iff]
        exact ⟨fun ⟨hxS, hxD⟩ ↦ ⟨hxS, hDC hxD⟩,
          fun ⟨hxS, hxC⟩ ↦ ⟨hxS, (hCDu hxC).resolve_right fun hxe ↦ heS (hxe ▸ hxS)⟩⟩
      rw [hinter]; exact h C m hC hmC
    · obtain rfl : C = D :=
        Subset.antisymm (fun x hxC ↦ (hCDu hxC).resolve_right fun hxe ↦ heC (hxe ▸ hxC)) hDC
      exact h C m hC hmD
  · intro h C m hC hmC
    by_cases heC : e ∈ C
    · have hC_ne : C ≠ {e} := fun hCeq ↦ hnc (dual_isLoop_iff_isColoop.mp
        (singleton_isCircuit.mp (hCeq ▸ hC)))
      have hssub : {e} ⊂ C := ssubset_of_ne_of_subset hC_ne.symm (singleton_subset_iff.mpr heC)
      have hD : (M✶ ／ {e}).IsCircuit (C \ {e}) := hC.contract_isCircuit hssub
      have hm_ne : m ≠ e := fun hme ↦ hC_ne <| Subset.antisymm
        (fun x hxC ↦ le_antisymm (he.2 (hC.subset_ground hxC)) (hme ▸ hmC.2 hxC))
        (singleton_subset_iff.mpr heC)
      have hmD : IsLeast (C \ {e}) m :=
        ⟨⟨hmC.1, hm_ne⟩, fun x hx ↦ hmC.2 hx.1⟩
      have hinter : S ∩ C = S ∩ (C \ {e}) := by
        ext x; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨hxS, hxC⟩ ↦ ⟨hxS, hxC, fun hxe ↦ heS (hxe ▸ hxS)⟩,
          fun ⟨hxS, hxC, _⟩ ↦ ⟨hxS, hxC⟩⟩
      rw [hinter]; exact h (C \ {e}) m hD hmD
    · intro h_eq
      have hm_ne : m ≠ e := fun hme ↦ heC (hme ▸ hmC.1)
      have hmS : m ∈ S := (h_eq.symm ▸ mem_singleton m : m ∈ S ∩ C).1
      have hCm_sub : C \ {m} ⊆ (M✶ ／ {e}).E := by
        rw [contract_ground, dual_ground]
        exact fun x ⟨hxC, _⟩ ↦ ⟨hC.subset_ground hxC, fun hxe ↦ heC (hxe ▸ hxC)⟩
      have hm_cl : m ∈ (M✶ ／ {e}).closure (C \ {m}) := by
        rw [contract_closure_eq]
        exact ⟨M✶.closure_mono subset_union_left (hC.mem_closure_sdiff_singleton_of_mem hmC.1),
          hm_ne⟩
      obtain ⟨I, hI⟩ := (M✶ ／ {e}).exists_isBasis (C \ {m}) hCm_sub
      have hm_clI : m ∈ (M✶ ／ {e}).closure I := hI.closure_eq_closure.symm ▸ hm_cl
      have hmI : m ∉ I := fun hmI ↦ (hI.subset hmI).2 rfl
      have hm_mem_E : m ∈ (M✶ ／ {e}).E := by
        rw [contract_ground, dual_ground]
        exact ⟨hC.subset_ground hmC.1, hm_ne⟩
      have hdep : (M✶ ／ {e}).Dep (insert m I) := by
        rw [dep_iff, insert_subset_iff]
        refine ⟨fun hind ↦ ?_, hm_mem_E, hI.indep.subset_ground⟩
        exact ((hI.indep.insert_indep_iff_of_notMem hmI).mp hind).2 hm_clI
      obtain ⟨D, hDI, hD⟩ := hdep.exists_isCircuit_subset
      have hmD : m ∈ D := by
        by_contra hm_not
        exact hD.not_indep (hI.indep.subset fun x hx ↦
          (hDI hx).resolve_left fun hxm ↦ hm_not (hxm ▸ hx))
      have hDC : D ⊆ C := hDI.trans (insert_subset hmC.1 (hI.subset.trans sdiff_subset))
      have hmD_least : IsLeast D m := ⟨hmD, fun x hxD ↦ hmC.2 (hDC hxD)⟩
      have hinter : S ∩ D = {m} := by
        ext x; simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun ⟨hxS, hxD⟩ ↦ ?_, ?_⟩
        · exact mem_singleton_iff.mp (h_eq ▸ ⟨hxS, hDC hxD⟩)
        · rintro rfl; exact ⟨hmS, hmD⟩
      exact h D m hD hmD_least hinter

private lemma isDualOrderCompatible_insert_iff_contractElem_of_isGreatest [LinearOrder α]
    {M : Matroid α} {e : α} (he : IsGreatest M.E e) (hnc : ¬ M.IsColoop e)
    {S : Set α} (hS : S ⊆ M.E \ {e}) :
    M.IsDualOrderCompatible (insert e S) ↔ (M ／ {e}).IsDualOrderCompatible S := by
  rw [isDualOrderCompatible_iff, isDualOrderCompatible_iff, isOrderCompatible_iff,
    isOrderCompatible_iff, dual_contract, delete_ground, dual_ground,
    and_iff_right (insert_subset he.1 (hS.trans sdiff_subset)), and_iff_right hS]
  refine ⟨fun h C m hC hm ↦ ?_, fun h C m hC hm ↦ ?_⟩
  · have heC : e ∉ C := (delete_isCircuit_iff.mp hC).2.symm.notMem_of_mem_left (mem_singleton e)
    have hinter : insert e S ∩ C = S ∩ C := by
      ext x; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hx, hxC⟩ ↦ ⟨hx.resolve_left fun hxe ↦ heC (hxe ▸ hxC), hxC⟩,
        fun ⟨hxS, hxC⟩ ↦ ⟨Or.inr hxS, hxC⟩⟩
    rw [← hinter]; exact h C m hC.of_delete hm
  · by_cases heC : e ∈ C
    · intro h_eq
      have hme : e = m := mem_singleton_iff.mp (h_eq ▸ ⟨mem_insert e S, heC⟩)
      have hC_eq : C = {e} := Subset.antisymm
        (fun x hxC ↦ le_antisymm (he.2 (hC.subset_ground hxC)) (hme ▸ hm.2 hxC))
        (singleton_subset_iff.mpr heC)
      exact hnc (dual_isLoop_iff_isColoop.mp (singleton_isCircuit.mp (hC_eq ▸ hC)))
    · have hinter : insert e S ∩ C = S ∩ C := by
        ext x; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨hx, hxC⟩ ↦ ⟨hx.resolve_left fun hxe ↦ heC (hxe ▸ hxC), hxC⟩,
          fun ⟨hxS, hxC⟩ ↦ ⟨Or.inr hxS, hxC⟩⟩
      rw [hinter]
      exact h C m (delete_isCircuit_iff.mpr ⟨hC, disjoint_singleton_right.mpr heC⟩) hm

private lemma rank_contract_eq_deleteElem_add_one_of_isColoop {M : Matroid α} [M.Finite]
    {e : α} (he : M.IsColoop e) {S : Set α} (heS : e ∉ S) :
    (M ／ S).rank = ((M ＼ {e}) ／ S).rank + 1 := by
  have hcol : (M ／ S).IsColoop e := contract_isColoop_iff.mpr ⟨he, heS⟩
  rw [← hcol.deleteElem_rank_add_one_eq, delete_contract_comm', sdiff_singleton_eq_self heS]

private lemma rank_contract_eq_deleteElem_of_not_isColoop {M : Matroid α}
    {e : α} (hnc : ¬ M.IsColoop e) {S : Set α} (heS : e ∉ S) :
    (M ／ S).rank = ((M ＼ {e}) ／ S).rank := by
  have hnc' : ¬ (M ／ S).IsColoop e := fun h ↦ hnc (contract_isColoop_iff.mp h).1
  rw [← deleteElem_rank_eq_of_not_isColoop hnc', delete_contract_comm',
    sdiff_singleton_eq_self heS]

private lemma rank_contract_insert_eq_deleteElem_of_isLoop {M : Matroid α}
    {e : α} (he : M.IsLoop e) (S : Set α) :
    (M ／ insert e S).rank = ((M ＼ {e}) ／ S).rank := by
  rw [← singleton_union, ← contract_contract,
    contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr he)]

private lemma compatIndicator_insert_eq_of_loop_zero {M : Matroid α} {α₀ : CircuitAssigning M}
    {e : α} (he : M.IsLoop e) (h0 : α₀ ⟨{e}, singleton_isCircuit.mpr he⟩ = 0) (S : Set α) :
    compatIndicator M α₀ (insert e S) = compatIndicator M α₀ S := by
  rcases compatIndicator_eq_zero_or_one M α₀ S with hs0 | hs1
  · obtain ⟨C, hCS, hne⟩ := (compatIndicator_eq_zero_iff M α₀ S).mp hs0
    rw [hs0, (compatIndicator_eq_zero_iff M α₀ (insert e S)).mpr
      ⟨C, hCS.trans (subset_insert e S), hne⟩]
  · rw [hs1, (compatIndicator_eq_one_iff M α₀ (insert e S)).mpr fun C hCS ↦ ?_]
    by_cases heC : e ∈ C.val
    · rw [show C = ⟨{e}, singleton_isCircuit.mpr he⟩ from Subtype.ext
        ((singleton_isCircuit.mpr he).eq_of_subset_isCircuit C.property
          (singleton_subset_iff.mpr heC)).symm, h0]
    · exact (compatIndicator_eq_one_iff M α₀ S).mp hs1 C fun x hx ↦
        (hCS hx).resolve_left fun hxe ↦ heC (hxe ▸ hx)

private lemma finite_isDualOrderCompatible (M : Matroid α) [M.Finite] [LinearOrder α] :
    Finite {X : Set α // M.IsDualOrderCompatible X} := by
  let _ : Finite ↥(𝒫 M.E) := M.ground_finite.powerset.to_subtype
  let f : {X : Set α // M.IsDualOrderCompatible X} → ↥(𝒫 M.E) :=
    fun X ↦ ⟨X.val, X.property.subset_ground⟩
  exact Finite.of_injective f fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- **Kochol's Dual-Order-Compatible Expansion**: for any homogeneous circuit assigning `α₀` on a
finite linearly ordered matroid `M`, `assigningPoly M α₀` expands as an alternating sum over
dual-order-compatible subsets `X` weighted by `compatIndicator M α₀ X` and
`(X - 1) ^ (M ／ X).rank`. -/
theorem IsHomogeneousAssigning.assigningPoly_eq_sum_isDualOrderCompatible
    {M : Matroid α} [M.Finite] [LinearOrder α] {α₀ : CircuitAssigning M}
    (hα : IsHomogeneousAssigning M α₀) :
    assigningPoly M α₀ =
      ∑ᶠ X : {X : Set α // M.IsDualOrderCompatible X},
        compatIndicator M α₀ X.val • (-1 : Polynomial ℤ) ^ X.val.ncard *
          (Polynomial.X - 1) ^ (M ／ X.val).rank := by
  classical
  revert α₀
  refine induction_ncard_ground
    (fun M _ ↦ ∀ {α₀ : CircuitAssigning M}, IsHomogeneousAssigning M α₀ →
      assigningPoly M α₀ =
        ∑ᶠ X : {X : Set α // M.IsDualOrderCompatible X},
          compatIndicator M α₀ X.val • (-1 : Polynomial ℤ) ^ X.val.ncard *
            (Polynomial.X - 1) ^ (M ／ X.val).rank)
    (fun M _ hE α₀ _ ↦ ?_) (fun M _ hne ih α₀ hα ↦ ?_) M
  · rw [assigningPoly_eq_one_of_ground_empty hE α₀]
    have hrk : M.rank = 0 := by rw [← rk_ground, hE, rk_empty]
    rw [finsum_eq_single _ ⟨∅, isDualOrderCompatible_empty M⟩
      (fun X hne ↦ (hne (Subtype.ext (subset_empty_iff.mp (hE ▸ X.property.subset_ground)))).elim)]
    simp [hrk]
  · obtain ⟨e, he⟩ := exists_isGreatest_of_finite M.ground_finite hne
    let term : Set α → Polynomial ℤ := fun X ↦
      compatIndicator M α₀ X • (-1 : Polynomial ℤ) ^ X.ncard * (Polynomial.X - 1) ^ (M ／ X).rank
    by_cases hc : M.IsColoop e
    · have ih_del := ih (M ＼ {e}) (deleteElem_ncard_lt he.1) (hα.deleteElem e)
      rw [hc.assigningPoly_eq α₀, ih_del,
        finsum_subtype_split_elem M.IsDualOrderCompatible (M ＼ {e}).IsDualOrderCompatible
          (fun _ ↦ False) (fun _ h ↦ h.subset_ground)
          (fun _ h ↦ by simpa [delete_ground] using h.subset_ground) (fun _ h ↦ h.elim)
          (fun S hS ↦ isDualOrderCompatible_iff_deleteElem_of_isColoop hc hS)
          (fun S _ ↦ ⟨fun h ↦ notMem_of_isColoop_of_isDualOrderCompatible hc h (mem_insert e S),
            False.elim⟩) term]
      rw [@finsum_of_isEmpty _ _ _ ⟨fun x : {S : Set α // False} ↦ x.property⟩, add_zero]
      have hfin := finite_isDualOrderCompatible (M ＼ {e})
      let _ := Fintype.ofFinite {S : Set α // (M ＼ {e}).IsDualOrderCompatible S}
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hSsub : S.val ⊆ M.E \ {e} := by simpa [delete_ground] using S.property.subset_ground
      have heS : e ∉ S.val := fun h ↦ (hSsub h).2 rfl
      dsimp only [term]
      rw [compatIndicator_deleteElem_eq M e α₀ heS,
        rank_contract_eq_deleteElem_add_one_of_isColoop hc heS, pow_succ]
      simp only [zsmul_eq_mul]; ring
    · by_cases hl : M.IsLoop e
      · rw [finsum_subtype_split_elem M.IsDualOrderCompatible (M ＼ {e}).IsDualOrderCompatible
          (M ＼ {e}).IsDualOrderCompatible (fun _ h ↦ h.subset_ground)
          (fun _ h ↦ by simpa [delete_ground] using h.subset_ground)
          (fun _ h ↦ by simpa [delete_ground] using h.subset_ground)
          (fun S hS ↦ isDualOrderCompatible_iff_deleteElem_of_isLoop hl hS)
          (fun S hS ↦ isDualOrderCompatible_insert_iff_deleteElem_of_isLoop hl hS) term]
        have hfin := finite_isDualOrderCompatible (M ＼ {e})
        let _ := Fintype.ofFinite {S : Set α // (M ＼ {e}).IsDualOrderCompatible S}
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
        rcases fin2_eq_zero_or_one (α₀ ⟨{e}, singleton_isCircuit.mpr hl⟩) with h0 | h1
        · rw [hl.assigningPoly_eq_zero h0]
          symm
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          have hSsub : S.val ⊆ M.E \ {e} := by simpa [delete_ground] using S.property.subset_ground
          have heS : e ∉ S.val := fun h ↦ (hSsub h).2 rfl
          dsimp only [term]
          rw [compatIndicator_insert_eq_of_loop_zero hl h0 S.val,
            ncard_insert_of_notMem heS (M.ground_finite.subset (hSsub.trans sdiff_subset)),
            pow_succ', rank_contract_insert_eq_deleteElem_of_isLoop hl S.val,
            rank_contract_eq_deleteElem_of_not_isColoop hc heS]
          simp only [zsmul_eq_mul]; ring
        · have ih_del := ih (M ＼ {e}) (deleteElem_ncard_lt he.1) (hα.deleteElem e)
          rw [hl.assigningPoly_eq α₀, h1]
          simp only [Fin.val_one, Nat.cast_one, one_zsmul]
          rw [ih_del, finsum_eq_sum_of_fintype]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hSsub : S.val ⊆ M.E \ {e} := by simpa [delete_ground] using S.property.subset_ground
          have heS : e ∉ S.val := fun h ↦ (hSsub h).2 rfl
          have hci0 : compatIndicator M α₀ (insert e S.val) = 0 :=
            (compatIndicator_eq_zero_iff M α₀ (insert e S.val)).mpr
              ⟨⟨{e}, singleton_isCircuit.mpr hl⟩, singleton_subset_iff.mpr (mem_insert e S.val),
                by simp [h1]⟩
          dsimp only [term]
          rw [hci0, zero_zsmul, zero_mul, add_zero, compatIndicator_deleteElem_eq M e α₀ heS,
            rank_contract_eq_deleteElem_of_not_isColoop hc heS]
      · have ih_del := ih (M ＼ {e}) (deleteElem_ncard_lt he.1) (hα.deleteElem e)
        have ih_con := ih (M ／ {e}) (contractElem_ncard_lt he.1) (hα.contractElem e)
        rw [hα.assigningPoly_eq_delete_sub_contract he.1 hl hc, ih_del, ih_con, sub_eq_add_neg,
          finsum_subtype_split_elem M.IsDualOrderCompatible (M ＼ {e}).IsDualOrderCompatible
            (M ／ {e}).IsDualOrderCompatible (fun _ h ↦ h.subset_ground)
            (fun _ h ↦ by simpa [delete_ground] using h.subset_ground)
            (fun _ h ↦ by simpa [contract_ground] using h.subset_ground)
            (fun S hS ↦ isDualOrderCompatible_iff_deleteElem_of_isGreatest he hc hS)
            (fun S hS ↦ isDualOrderCompatible_insert_iff_contractElem_of_isGreatest he hc hS) term]
        refine congr_arg₂ (· + ·) ?_ ?_
        · have hfin := finite_isDualOrderCompatible (M ＼ {e})
          let _ := Fintype.ofFinite {S : Set α // (M ＼ {e}).IsDualOrderCompatible S}
          rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hSsub : S.val ⊆ M.E \ {e} := by simpa [delete_ground] using S.property.subset_ground
          have heS : e ∉ S.val := fun h ↦ (hSsub h).2 rfl
          dsimp only [term]
          rw [compatIndicator_deleteElem_eq M e α₀ heS,
            rank_contract_eq_deleteElem_of_not_isColoop hc heS]
        · have hfin := finite_isDualOrderCompatible (M ／ {e})
          let _ := Fintype.ofFinite {S : Set α // (M ／ {e}).IsDualOrderCompatible S}
          rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← neg_one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hSsub : S.val ⊆ M.E \ {e} := by
            simpa [contract_ground] using S.property.subset_ground
          have heS : e ∉ S.val := fun h ↦ (hSsub h).2 rfl
          dsimp only [term]
          rw [compatIndicator_insert_eq_contractElem hl hα hSsub,
            ncard_insert_of_notMem heS (M.ground_finite.subset (hSsub.trans sdiff_subset)),
            pow_succ', ← singleton_union, ← contract_contract]
          simp only [zsmul_eq_mul]; ring

/-- Integer evaluation of Kochol's dual-order-compatible expansion at any `k : ℤ`. -/
theorem IsHomogeneousAssigning.assigningPoly_eval_eq_sum_isDualOrderCompatible
    {M : Matroid α} [M.Finite] [LinearOrder α] {α₀ : CircuitAssigning M}
    (hα : IsHomogeneousAssigning M α₀) (k : ℤ) :
    (assigningPoly M α₀).eval k =
      ∑ᶠ X : {X : Set α // M.IsDualOrderCompatible X},
        compatIndicator M α₀ X.val * (-1 : ℤ) ^ X.val.ncard *
          (k - 1) ^ (M ／ X.val).rank := by
  have hfin := finite_isDualOrderCompatible M
  let _ := Fintype.ofFinite {X : Set α // M.IsDualOrderCompatible X}
  rw [hα.assigningPoly_eq_sum_isDualOrderCompatible,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  change Polynomial.evalRingHom k _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  simp [zsmul_eq_mul]

end DualOrderExpansion

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma finsum_powerset_fin3 {R : Type*} [AddCommMonoid R] (f : Set (Fin 3) → R) :
    (∑ᶠ S : {S : Set (Fin 3) // S ⊆ Set.univ}, f S.val) =
      f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f Set.univ := by
  classical
  let φ : (Bool × Bool × Bool) ≃ {S : Set (Fin 3) // S ⊆ Set.univ} :=
    { toFun := fun b ↦
        ⟨{x : Fin 3 | (x = 0 ∧ b.1 = true) ∨ (x = 1 ∧ b.2.1 = true) ∨ (x = 2 ∧ b.2.2 = true)},
          subset_univ _⟩
      invFun := fun S ↦ (decide ((0 : Fin 3) ∈ S.val), decide ((1 : Fin 3) ∈ S.val),
        decide ((2 : Fin 3) ∈ S.val))
      left_inv := fun ⟨b₀, b₁, b₂⟩ ↦ by ext <;> simp
      right_inv := fun S ↦ Subtype.ext <| Set.ext fun x ↦ by
        fin_cases x <;> simp }
  rw [finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv φ (fun b ↦ f (φ b).val) (fun S ↦ f S.val) (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have httt : (φ (true, true, true)).val = Set.univ := by ext x; fin_cases x <;> simp [φ]
  have httf : (φ (true, true, false)).val = {0, 1} := by ext x; fin_cases x <;> simp [φ]
  have htft : (φ (true, false, true)).val = {0, 2} := by ext x; fin_cases x <;> simp [φ]
  have htff : (φ (true, false, false)).val = {0} := by ext x; fin_cases x <;> simp [φ]
  have hftt : (φ (false, true, true)).val = {1, 2} := by ext x; fin_cases x <;> simp [φ]
  have hftf : (φ (false, true, false)).val = {1} := by ext x; fin_cases x <;> simp [φ]
  have hfft : (φ (false, false, true)).val = {2} := by ext x; fin_cases x <;> simp [φ]
  have hfff : (φ (false, false, false)).val = ∅ := by ext x; fin_cases x <;> simp [φ]
  rw [httt, httf, htft, htff, hftt, hftf, hfft, hfff]
  ac_rfl

private lemma finsum_powerset_fin3_sdiff_zero {R : Type*} [AddCommMonoid R]
    (f : Set (Fin 3) → R) :
    (∑ᶠ S : {S : Set (Fin 3) // S ⊆ Set.univ \ {0}}, f S.val) =
      f ∅ + f {1} + f {2} + f {1, 2} := by
  classical
  let φ : (Bool × Bool) ≃ {S : Set (Fin 3) // S ⊆ Set.univ \ {0}} :=
    { toFun := fun b ↦
        ⟨{x : Fin 3 | (x = 1 ∧ b.1 = true) ∨ (x = 2 ∧ b.2 = true)}, fun x hx ↦ by
          fin_cases x <;> simp_all⟩
      invFun := fun S ↦ (decide ((1 : Fin 3) ∈ S.val), decide ((2 : Fin 3) ∈ S.val))
      left_inv := fun ⟨b₁, b₂⟩ ↦ by ext <;> simp
      right_inv := fun S ↦ Subtype.ext <| Set.ext fun x ↦ by
        fin_cases x
        · simp only [Set.mem_ofPred_eq, Fin.zero_eta, zero_ne_one, false_and,
            Fin.reduceEq, or_self, false_iff]
          exact fun h ↦ (S.property h).2 rfl
        · simp
        · simp }
  rw [finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv φ (fun b ↦ f (φ b).val) (fun S ↦ f S.val) (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have htt : (φ (true, true)).val = {1, 2} := by ext x; fin_cases x <;> simp [φ]
  have htf : (φ (true, false)).val = {1} := by ext x; fin_cases x <;> simp [φ]
  have hft : (φ (false, true)).val = {2} := by ext x; fin_cases x <;> simp [φ]
  have hff : (φ (false, false)).val = ∅ := by ext x; fin_cases x <;> simp [φ]
  rw [htt, htf, hft, hff]
  ac_rfl

/-- **Non-vacuity witness**: on the rank-`2` regular matroid of $K_3$ over `Fin 3`, there exists a
nontrivial homomorphism `ψ : N →+ ZMod 2` inducing a proper circuit assigning `α₀ ≠ 0` whose
assigning polynomial is monic of degree `2` and differs from `M.charPoly`. -/
theorem exists_proper_nontrivial_assigningPoly_witness :
    ∃ (N : AddSubgroup (Fin 3 → ℤ)) (hN : IsRegularChainGroup Set.univ N)
      (ψ : N →+ ZMod 2),
      let M := chainGroupMatroid Set.univ N
      let α₀ := homCircuitAssigning hN Set.finite_univ ψ
      α₀ ≠ 0 ∧
      IsProperAssigning M α₀ ∧
      (assigningPoly M α₀).natDegree = 2 ∧
      (assigningPoly M α₀).leadingCoeff = 1 ∧
      assigningPoly M α₀ ≠ M.charPoly := by
  obtain ⟨N, c, B, _, hN, hc, hsupp, hcirc, hB, hBcard, _, _⟩ :=
    exists_nontrivial_regularChainGroup_witness
  let M := chainGroupMatroid Set.univ N
  let ψ : N →+ ZMod 2 :=
    { toFun := fun f ↦ (f.val 0 : ZMod 2)
      map_zero' := by simp
      map_add' := fun f g ↦ by simp }
  let α₀ := homCircuitAssigning hN Set.finite_univ ψ
  have hc_mem : c ∈ N := (isElementaryChain_iff.mp (isPrimitiveChain_iff.mp hc).1).1
  have hc0_ne : c 0 ≠ 0 := Function.mem_support.mp (hsupp.symm ▸ mem_univ 0)
  have hψc : ψ ⟨c, hc_mem⟩ = 1 := by
    change ((c 0 : ℤ) : ZMod 2) = 1
    rcases (isPrimitiveChain_iff.mp hc).2 0 with h0 | h1 | hm1
    · exact (hc0_ne h0).elim
    · simp [h1]
    · rw [hm1]; decide
  have hα_univ : α₀ ⟨Set.univ, hcirc⟩ = 1 :=
    (homCircuitAssigning_eq_one_iff hN Set.finite_univ ψ ⟨Set.univ, hcirc⟩ hc hsupp).mpr
      (by rw [hψc]; exact one_ne_zero)
  have hα_ne : α₀ ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 ⟨Set.univ, hcirc⟩
    rw [hα_univ] at this
    exact one_ne_zero this
  have hloopless : ∀ x : Fin 3, ¬ M.IsLoop x := fun x hl ↦ by
    have hxeq : ({x} : Set (Fin 3)) = Set.univ :=
      (singleton_isCircuit.mpr hl).eq_of_subset_isCircuit hcirc (subset_univ _)
    have h1 : (1 : Fin 3) ∈ ({x} : Set (Fin 3)) := hxeq.symm ▸ mem_univ 1
    have h0 : (0 : Fin 3) ∈ ({x} : Set (Fin 3)) := hxeq.symm ▸ mem_univ 0
    rw [mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hproper : IsProperAssigning M α₀ :=
    isProperAssigning_iff.mpr
      ⟨IsHomogeneousAssigning.of_hom hN Set.finite_univ ψ, fun x hl ↦ (hloopless x hl).elim⟩
  have hrank : M.rank = 2 := by rw [← hB.ncard_eq_rank, hBcard]
  have hdeg : (assigningPoly M α₀).natDegree = 2 :=
    hproper.natDegree_assigningPoly.trans hrank
  have hlead : (assigningPoly M α₀).leadingCoeff = 1 :=
    hproper.leadingCoeff_assigningPoly
  have hne_char : assigningPoly M α₀ ≠ M.charPoly := by
    intro heq
    have hev := congr_arg (Polynomial.eval (2 : ℤ)) heq
    have hcard2 : (Nat.card (ZMod 2) : ℤ) = 2 := by simp
    rw [← hcard2, assigningPoly_eval_eq_ncard_properHomChainSet hN Set.finite_univ ψ,
      ← assigningPoly_zero_eq_charPoly, ← homCircuitAssigning_zero hN Set.finite_univ (ZMod 2),
      assigningPoly_eval_eq_ncard_properHomChainSet hN Set.finite_univ (0 : N →+ ZMod 2)]
      at hev
    have hc_sum : (∑ e : Fin 3, c e • (1 : ZMod 2)) = 1 := by
      rw [Fin.sum_univ_three]
      have hsign : ∀ i : Fin 3, c i • (1 : ZMod 2) = 1 := fun i ↦ by
        have hci_ne : c i ≠ 0 := Function.mem_support.mp (hsupp.symm ▸ mem_univ i)
        rcases (isPrimitiveChain_iff.mp hc).2 i with h0 | h1 | hm1
        · exact (hci_ne h0).elim
        · simp [h1]
        · rw [hm1]; decide
      rw [hsign 0, hsign 1, hsign 2]; decide
    have hg_mem : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ properHomChainSet Set.univ N ψ := by
      rw [mem_properHomChainSet_iff]
      refine ⟨Set.ext fun x ↦ by simp, fun f ↦ ?_⟩
      obtain ⟨k, hk⟩ := hN.eq_smul_of_isCircuit_of_support_subset hcirc hc hsupp f.property
        (hN.support_subset f.property)
      have hfk : f = k • ⟨c, hc_mem⟩ := Subtype.ext hk
      rw [hfk, map_zsmul, hψc, finsum_eq_sum_of_fintype]
      simp_rw [AddSubgroup.coe_zsmul, Pi.smul_apply, smul_eq_mul, mul_smul]
      rw [← Finset.smul_sum, hc_sum]
    have hemp : properHomChainSet Set.univ N (0 : N →+ ZMod 2) = ∅ := by
      ext g; simp only [mem_properHomChainSet_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hgsupp, hg0⟩
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have hg1 : g = fun _ : Fin 3 ↦ (1 : ZMod 2) := funext fun x ↦ by
        have hx : g x ≠ 0 := Function.mem_support.mp (hgsupp.symm ▸ mem_univ x)
        exact (hz2 (g x)).resolve_left hx
      have h0 := hg0 ⟨c, hc_mem⟩
      rw [finsum_eq_sum_of_fintype, hg1, hc_sum] at h0
      exact one_ne_zero h0
    rw [hemp, ncard_empty, Nat.cast_zero] at hev
    have hfin : (properHomChainSet Set.univ N ψ).Finite :=
      (Set.toFinite _).subset (subset_univ _)
    have hpos : 0 < (properHomChainSet Set.univ N ψ).ncard :=
      (ncard_pos hfin).mpr ⟨_, hg_mem⟩
    omega
  exact ⟨N, hN, ψ, hα_ne, hproper, hdeg, hlead, hne_char⟩

/-- **Improper loop-vanishing witness**: on a regular matroid with a loop, the zero assigning is
homogeneous (`IsHomogeneousAssigning M 0`) yet fails `IsProperAssigning M 0`, so both
`assigningPoly M 0` and `properHomChainSet` vanish. -/
theorem exists_improper_loop_vanishing_witness :
    ∃ (N : AddSubgroup (Fin 1 → ℤ)) (hN : IsRegularChainGroup Set.univ N)
      (ψ : N →+ ZMod 2) (e : Fin 1),
      (chainGroupMatroid Set.univ N).IsLoop e ∧
      homCircuitAssigning hN Set.finite_univ ψ = 0 ∧
      IsHomogeneousAssigning (chainGroupMatroid Set.univ N) 0 ∧
      ¬ IsProperAssigning (chainGroupMatroid Set.univ N) 0 ∧
      assigningPoly (chainGroupMatroid Set.univ N) 0 = 0 ∧
      properHomChainSet Set.univ N ψ = ∅ := by
  let U : Matrix (Fin 0) (Fin 1) ℤ := 0
  have hU : U.IsTotallyUnimodular := by
    intro k f _ _ _
    cases k with
    | zero => exact ⟨1, by simp⟩
    | succ k => exact Fin.elim0 (f 0)
  let N := U.chainGroup Set.univ
  have hN : IsRegularChainGroup Set.univ N :=
    isRegularChainGroup_of_isTotallyUnimodular hU Set.univ
  let M := chainGroupMatroid Set.univ N
  let ψ : N →+ ZMod 2 := 0
  have hc_mem : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ N := by
    rw [Matrix.mem_chainGroup_iff_of_finite U Set.finite_univ]
    exact ⟨subset_univ _, fun i ↦ Fin.elim0 i⟩
  have hl : M.IsLoop (0 : Fin 1) := by
    by_contra hnl
    have hind : M.Indep {(0 : Fin 1)} :=
      ((M.not_isLoop_iff (by simp [M])).mp hnl).indep
    have h0 := congr_fun (((chainGroupMatroid_indep_iff hN {0}).mp hind).2
      (fun _ ↦ 1) hc_mem (fun x _ ↦ mem_singleton_iff.mpr (Subsingleton.elim x 0))) 0
    simp at h0
  have hhom0 : homCircuitAssigning hN Set.finite_univ ψ = 0 :=
    homCircuitAssigning_zero hN Set.finite_univ (ZMod 2)
  have hhom : IsHomogeneousAssigning M 0 :=
    hN.isHomogeneousAssigning_zero Set.finite_univ
  have hnot_proper : ¬ IsProperAssigning M 0 := fun hp ↦
    zero_ne_one ((isProperAssigning_iff.mp hp).2 0 hl)
  have hpoly0 : assigningPoly M 0 = 0 :=
    assigningPoly_eq_zero_of_not_isProperAssigning hhom hnot_proper
  have hemp : properHomChainSet Set.univ N ψ = ∅ :=
    properHomChainSet_eq_empty_of_not_isProperAssigning hN Set.finite_univ ψ
      (by simpa [hhom0] using hnot_proper)
  exact ⟨N, hN, ψ, 0, hl, hhom0, hhom, hnot_proper, hpoly0, hemp⟩

private lemma unif13_circuit_of_subset_pair {A : Set (Fin 3)} (hA : A.ncard = 2)
    {C : Set (Fin 3)} (hC : (unif 1 3).IsCircuit C) (hCA : C ⊆ A) : C = A := by
  have hCenc : C.encard = 2 := (unif_isCircuit_iff.mp hC).trans (by norm_num)
  have hAfin : A.Finite := Set.toFinite A
  have hCnc : C.ncard = 2 := by
    rw [ncard_def, hCenc]; rfl
  exact eq_of_subset_of_ncard_le hCA (by omega) hAfin

/-- **Sharpness witness (deletion--contraction requires homogeneity)**: on `U_{1, 3}` over `Fin 3`,
assigning `1` to `{1, 2}` and `0` to `{0, 1}` and `{0, 2}` yields a non-homogeneous circuit
assigning for which the deletion--contraction identity fails at `e = 0`. -/
theorem exists_nonHomogeneous_deletionContraction_failure_witness :
    ∃ (M : Matroid (Fin 3)) (α₀ : CircuitAssigning M) (e : Fin 3),
      M.Finite ∧ e ∈ M.E ∧ ¬ M.IsLoop e ∧ ¬ M.IsColoop e ∧
      ¬ IsHomogeneousAssigning M α₀ ∧
      assigningPoly M α₀ ≠
        assigningPoly (M ＼ {e}) (deleteElemAssigning M e α₀) -
          assigningPoly (M ／ {e}) (contractElemAssigning M e α₀) := by
  classical
  let M : Matroid (Fin 3) := unif 1 3
  let α₀ : CircuitAssigning M := fun C ↦ if (0 : Fin 3) ∉ C.val then 1 else 0
  have hE : M.E = Set.univ := unif_ground 1 3
  have hrank : M.rank = 1 := by simp [M, unif_rank_eq]
  have hnl : ¬ M.IsLoop (0 : Fin 3) := by
    rw [not_isLoop_iff (by simp [M]), ← indep_singleton, unif_indep_iff]
    simp
  have hnc : ¬ M.IsColoop (0 : Fin 3) := by
    rw [isColoop_iff_forall_mem_isBase]; push Not
    refine ⟨{1}, (unif_isBase_iff (by omega)).mpr (by simp), by simp⟩
  have h01_circ : M.IsCircuit ({0, 1} : Set (Fin 3)) :=
    unif_isCircuit_iff.mpr (by rw [encard_pair (by decide)]; norm_num)
  have h12_circ : M.IsCircuit ({1, 2} : Set (Fin 3)) :=
    unif_isCircuit_iff.mpr (by rw [encard_pair (by decide)]; norm_num)
  have hci_empty : compatIndicator M α₀ ∅ = 1 := compatIndicator_empty M α₀
  have hci_sing : ∀ x : Fin 3, compatIndicator M α₀ {x} = 1 := fun x ↦
    (compatIndicator_eq_one_iff M α₀ {x}).mpr fun C hCx ↦ by
      have hCcirc : (unif 1 3).IsCircuit C.val := C.property
      have hCenc : C.val.encard = 2 := (unif_isCircuit_iff.mp hCcirc).trans (by norm_num)
      have hle := encard_le_encard hCx
      rw [hCenc, encard_singleton] at hle
      exact absurd hle (by decide)
  have hci_01 : compatIndicator M α₀ {0, 1} = 1 :=
    (compatIndicator_eq_one_iff M α₀ {0, 1}).mpr fun C hC ↦ by
      have hcard : ({0, 1} : Set (Fin 3)).ncard = 2 := by
        rw [ncard_pair (by decide)]
      have hCeq : C.val = {0, 1} := unif13_circuit_of_subset_pair hcard C.property hC
      simp [α₀, hCeq]
  have hci_02 : compatIndicator M α₀ {0, 2} = 1 :=
    (compatIndicator_eq_one_iff M α₀ {0, 2}).mpr fun C hC ↦ by
      have hcard : ({0, 2} : Set (Fin 3)).ncard = 2 := by
        rw [ncard_pair (by decide)]
      have hCeq : C.val = {0, 2} := unif13_circuit_of_subset_pair hcard C.property hC
      simp [α₀, hCeq]
  have hci_12 : compatIndicator M α₀ {1, 2} = 0 :=
    (compatIndicator_eq_zero_iff M α₀ {1, 2}).mpr
      ⟨⟨{1, 2}, h12_circ⟩, Subset.rfl, by simp [α₀]⟩
  have hci_univ : compatIndicator M α₀ Set.univ = 0 :=
    (compatIndicator_eq_zero_iff M α₀ Set.univ).mpr
      ⟨⟨{1, 2}, h12_circ⟩, subset_univ _, by simp [α₀]⟩
  have hcr_empty : M.corank ∅ = 1 := by rw [corank_empty, hrank]
  have hcr_sing : ∀ x : Fin 3, M.corank {x} = 0 := fun x ↦ by
    rw [corank_def, hrank, unif_rk_eq]; simp
  have hcr_01 : M.corank {0, 1} = 0 := by
    rw [corank_def, hrank, unif_rk_eq, ncard_pair (by decide)]; simp
  have hcr_02 : M.corank {0, 2} = 0 := by
    rw [corank_def, hrank, unif_rk_eq, ncard_pair (by decide)]; simp
  have hpM : assigningPoly M α₀ = Polynomial.X - 1 := by
    rw [assigningPoly_def]
    have hE' : ∀ (g : Set (Fin 3) → Polynomial ℤ),
        (∑ᶠ S : {S : Set (Fin 3) // S ⊆ M.E}, g S.val) =
          ∑ᶠ S : {S : Set (Fin 3) // S ⊆ Set.univ}, g S.val := fun g ↦ by
      rw [finsum_subtype_eq_finsum_cond (f := g) (· ⊆ M.E),
        finsum_subtype_eq_finsum_cond (f := g) (· ⊆ Set.univ), hE]
    let g : Set (Fin 3) → Polynomial ℤ := fun S ↦
      compatIndicator M α₀ S • (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ M.corank S
    rw [hE' g, finsum_powerset_fin3 g]
    dsimp only [g]
    simp only [hci_empty, hci_sing, hci_01, hci_02, hci_12, hci_univ,
      hcr_empty, hcr_sing, hcr_01, hcr_02,
      ncard_empty, ncard_singleton, ncard_pair (by decide : (0 : Fin 3) ≠ 1),
      ncard_pair (by decide : (0 : Fin 3) ≠ 2),
      pow_zero, pow_one, one_zsmul, zero_zsmul, zero_mul, add_zero]
    ring
  have hdel_rank : (M ＼ {(0 : Fin 3)}).rank = 1 := by
    rw [deleteElem_rank_eq_of_not_isColoop hnc, hrank]
  have hdel_cr_empty : (M ＼ {(0 : Fin 3)}).corank ∅ = 1 := by
    rw [corank_empty, hdel_rank]
  have hdel_cr_1 : (M ＼ {(0 : Fin 3)}).corank {1} = 0 := by
    rw [corank_def, hdel_rank, delete_rk_eq, sdiff_singleton_eq_self (by simp), unif_rk_eq]
    simp
  have hdel_cr_2 : (M ＼ {(0 : Fin 3)}).corank {2} = 0 := by
    rw [corank_def, hdel_rank, delete_rk_eq, sdiff_singleton_eq_self (by simp), unif_rk_eq]
    simp
  have hpDel : assigningPoly (M ＼ {0}) (deleteElemAssigning M 0 α₀) = Polynomial.X - 2 := by
    rw [assigningPoly_def]
    have hEdel : (M ＼ {(0 : Fin 3)}).E = Set.univ \ {0} := by rw [delete_ground, hE]
    have hE' : ∀ (g : Set (Fin 3) → Polynomial ℤ),
        (∑ᶠ S : {S : Set (Fin 3) // S ⊆ (M ＼ {(0 : Fin 3)}).E}, g S.val) =
          ∑ᶠ S : {S : Set (Fin 3) // S ⊆ Set.univ \ {0}}, g S.val := fun g ↦ by
      rw [finsum_subtype_eq_finsum_cond (f := g) (· ⊆ (M ＼ {(0 : Fin 3)}).E),
        finsum_subtype_eq_finsum_cond (f := g) (· ⊆ Set.univ \ {0}), hEdel]
    let g : Set (Fin 3) → Polynomial ℤ := fun S ↦
      compatIndicator (M ＼ {0}) (deleteElemAssigning M 0 α₀) S •
        (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ (M ＼ {0}).corank S
    rw [hE' g, finsum_powerset_fin3_sdiff_zero g]
    dsimp only [g]
    simp only [compatIndicator_empty (M ＼ {0}) (deleteElemAssigning M 0 α₀),
      compatIndicator_deleteElem_eq M 0 α₀ (by simp : (0 : Fin 3) ∉ ({1} : Set (Fin 3))),
      compatIndicator_deleteElem_eq M 0 α₀ (by simp : (0 : Fin 3) ∉ ({2} : Set (Fin 3))),
      compatIndicator_deleteElem_eq M 0 α₀ (by simp : (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3))),
      hci_sing, hci_12, hdel_cr_empty, hdel_cr_1, hdel_cr_2,
      ncard_empty, ncard_singleton, pow_zero, pow_one, one_zsmul, zero_zsmul, zero_mul, add_zero]
    ring
  have hcon_loop1 : (M ／ {(0 : Fin 3)}).IsLoop (1 : Fin 3) := by
    rw [← singleton_isCircuit]
    have hssub : ({0} : Set (Fin 3)) ⊂ {0, 1} := by
      refine ssubset_of_ne_of_subset ?_ (singleton_subset_iff.mpr (mem_insert 0 {1}))
      intro h; have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ mem_insert_of_mem 0 (mem_singleton 1)
      simp at this
    simpa [pair_sdiff_left (by decide : (0 : Fin 3) ≠ 1)] using h01_circ.contract_isCircuit hssub
  have hcon_α1 : contractElemAssigning M 0 α₀ ⟨{1}, singleton_isCircuit.mpr hcon_loop1⟩ = 0 := by
    rw [contractElemAssigning_of_insert_isCircuit M 0 α₀ (by simpa using h01_circ)]
    simp [α₀]
  have hpCon : assigningPoly (M ／ {0}) (contractElemAssigning M 0 α₀) = 0 :=
    hcon_loop1.assigningPoly_eq_zero hcon_α1
  have hneq : assigningPoly M α₀ ≠
      assigningPoly (M ＼ {0}) (deleteElemAssigning M 0 α₀) -
        assigningPoly (M ／ {0}) (contractElemAssigning M 0 α₀) := by
    rw [hpM, hpDel, hpCon, sub_zero]
    intro heq
    have := congr_arg (Polynomial.eval (0 : ℤ)) heq
    simp at this
  have hnot_hom : ¬ IsHomogeneousAssigning M α₀ := fun hhom ↦
    hneq (hhom.assigningPoly_eq_delete_sub_contract (by simp [M]) hnl hnc)
  exact ⟨M, α₀, 0, inferInstance, by simp [M], hnl, hnc, hnot_hom, hneq⟩

end Witnesses

end Matroid
