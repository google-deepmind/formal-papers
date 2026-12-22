module

public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.Enumerative.PlanarMatching.DyckWord

import Mathlib.Data.List.TakeWhile

/-!
# Crapo's Basis-Activities Expansion, Dyck-Word Statistics, and Ardila's Catalan Matroid

This module proves Crapo's basis-activities expansion of `Matroid.tuttePoly` for finite matroids
on a linearly ordered ground type, develops the `firstPeakHeight`, `lastDescentHeight`, and
`returnCount` statistics on Mathlib's `DyckWord`, constructs Ardila's Catalan matroid
`Matroid.catalanMatroid n` as the transversal matroid of `Matroid.catalanStaircase n`, proves
its explicit basis bijection with Dyck words of semilength `n` and its self-duality under
`Fin.revPerm`, and proves Ardila's bivariate Tutte polynomial theorem.

## Main declarations

- `Matroid.IsInternallyActive`, `Matroid.IsExternallyActive`, `Matroid.internalActivity`,
  `Matroid.externalActivity`: internal and external basis activities, fundamental
  circuit/cocircuit characterizations, duality, and nontrivial witnesses.
- `Matroid.tuttePoly_eq_finsum_activities`, `Matroid.tuttePoly_eq_sum_activities`: Crapo's
  basis-activities expansion of `Matroid.tuttePoly`.
- `DyckWord.firstPeakHeight`, `DyckWord.lastDescentHeight`, `DyckWord.returnCount`: initial
  `U`-run, trailing `D`-run, and positive-return statistics on `DyckWord`, with formulas under
  `0`, `nest`, `+`, and `DyckWord.reflect`.
- `Matroid.catalanStaircase`, `Matroid.catalanMatroid`, `Matroid.catalanMatroid_rank`,
  `Matroid.catalanMatroid_isBase_iff_isFullTransversal`, `Matrix.colMatroid_eq_catalanMatroid`:
  Ardila's Catalan matroid, rank, full-transversal characterization, and generic matrix realization.
- `Matroid.catalanMatroid_isBase_iff_staircase`, `Matroid.catalanMatroid_isBase_iff_prefix`,
  `Matroid.catalanBasesEquivDyckWord`, `Matroid.card_catalanBases_eq_catalan`,
  `Matroid.catalanMatroid_isColoop_zero`, `Matroid.catalanMatroid_isLoop_last`,
  `Matroid.catalanMatroidDualIso`: Dyck-word basis bijection, Catalan basis count, boundary
  coloop/loop, and self-duality via `Fin.revPerm` and `DyckWord.reflect`.
- `Matroid.catalanMatroid_internalActivity`, `Matroid.catalanMatroid_externalActivity`,
  `Matroid.firstPeakHeight_catalanBasesEquivDyckWord`,
  `Matroid.returnCount_catalanBasesEquivDyckWord`, `Matroid.catalanMatroid_tuttePoly`,
  `Matroid.catalanMatroid_aeval_tuttePoly`, `Matroid.catalanMatroid_eval_tuttePoly`: Ardila's
  bivariate Tutte polynomial theorem.
-/

@[expose] public section

open Set Function

/-! ### 1. Basis Activities and Crapo's Expansion of the Tutte Polynomial -/

namespace Matroid

section BasisActivityAux

variable {α : Type*} {M : Matroid α} {B : Set α} {e f : α}

private lemma induction_ncard_ground_act (P : ∀ M : Matroid α, [M.Finite] → Prop)
    (hbase : ∀ M : Matroid α, [M.Finite] → M.E = ∅ → P M)
    (hstep : ∀ M : Matroid α, [M.Finite] → M.E.Nonempty →
      (∀ N : Matroid α, [N.Finite] → N.E.ncard < M.E.ncard → P N) → P M)
    (M : Matroid α) [M.Finite] : P M := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard = n → P M from this _ M rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M _ rfl; rcases M.E.eq_empty_or_nonempty with hE | hne
    · exact hbase M hE
    · exact hstep M hne fun N _ hlt ↦ ih N.E.ncard hlt N rfl

private lemma deleteElem_isBase_iff_of_not_isColoop (he : e ∈ M.E) (hc : ¬ M.IsColoop e) :
    (M ＼ {e}).IsBase B ↔ M.IsBase B ∧ e ∉ B := by
  have hco : M.Coindep {e} := by
    rw [coindep_iff_subset_compl_isBase]
    by_contra hall; push Not at hall
    exact hc (isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
      by_contra heB; exact hall B hB (singleton_subset_iff.mpr ⟨he, heB⟩))
  rw [hco.delete_isBase_iff, disjoint_singleton_right]

private lemma contractElem_isBase_iff_of_not_isLoop (he : e ∈ M.E) (hl : ¬ M.IsLoop e) :
    (M ／ {e}).IsBase B ↔ M.IsBase (insert e B) ∧ e ∉ B := by
  rw [(isNonloop_of_not_isLoop he hl).indep.contract_isBase_iff, union_singleton,
    disjoint_singleton_right]

private lemma isBase_insert_sdiff_iff_mem_fundCircuit (hB : M.IsBase B) (heB : e ∈ B)
    (hfE : f ∈ M.E) (hfB : f ∉ B) :
    M.IsBase (insert f (B \ {e})) ↔ e ∈ M.fundCircuit f B := by
  have hfe : f ≠ e := fun h ↦ hfB (h ▸ heB)
  have hfcl : f ∈ M.closure B := hB.closure_eq ▸ hfE
  rw [hB.indep.mem_fundCircuit_iff hfcl hfB, insert_sdiff_singleton_comm hfe]
  exact ⟨fun h ↦ h.indep, hB.exchange_isBase_of_indep' heB hfB⟩

private lemma compl_insert_sdiff_eq (hB : B ⊆ M.E) (heB : e ∈ B) (hfE : f ∈ M.E) (hfB : f ∉ B) :
    M.E \ insert e ((M.E \ B) \ {f}) = insert f (B \ {e}) := by
  ext x; by_cases hxe : x = e <;> by_cases hxf : x = f
  · subst hxe hxf; exact (hfB heB).elim
  · subst hxe; simp [hxf]
  · subst hxf; simp [hxe, hfE]
  · have hxE := @hB x; by_cases hxB : x ∈ B <;> simp [hxe, hxf, hxB, hxE]

end BasisActivityAux

section BasisActivities

variable {α : Type*} [LinearOrder α] {M : Matroid α} {B : Set α} {e f : α}

/-- An element `e` is *internally active* with respect to `B` in `M` if `e ∈ B` and no strictly
smaller ground element `f < e` can replace `e` in `B` to form a base of `M`. -/
def IsInternallyActive (M : Matroid α) (B : Set α) (e : α) : Prop :=
  e ∈ B ∧ ∀ f ∈ M.E, f < e → ¬ M.IsBase (insert f (B \ {e}))

/-- Definitional unfolding of `Matroid.IsInternallyActive`. -/
theorem isInternallyActive_def (M : Matroid α) (B : Set α) (e : α) :
    M.IsInternallyActive B e ↔ e ∈ B ∧ ∀ f ∈ M.E, f < e → ¬ M.IsBase (insert f (B \ {e})) := Iff.rfl

@[grind =] theorem isInternallyActive_iff :
    M.IsInternallyActive B e ↔ e ∈ B ∧ ∀ f ∈ M.E, f < e → ¬ M.IsBase (insert f (B \ {e})) := Iff.rfl

/-- An element `f` is *externally active* with respect to `B` in `M` if `f ∈ M.E \ B` and no
strictly smaller `e ∈ B` (`e < f`) can be replaced by `f` in `B` to form a base of `M`. -/
def IsExternallyActive (M : Matroid α) (B : Set α) (f : α) : Prop :=
  f ∈ M.E \ B ∧ ∀ e ∈ B, e < f → ¬ M.IsBase (insert f (B \ {e}))

/-- Definitional unfolding of `Matroid.IsExternallyActive`. -/
theorem isExternallyActive_def (M : Matroid α) (B : Set α) (f : α) :
    M.IsExternallyActive B f ↔ f ∈ M.E \ B ∧ ∀ e ∈ B, e < f → ¬ M.IsBase (insert f (B \ {e})) :=
  Iff.rfl

@[grind =] theorem isExternallyActive_iff :
    M.IsExternallyActive B f ↔ f ∈ M.E \ B ∧ ∀ e ∈ B, e < f → ¬ M.IsBase (insert f (B \ {e})) :=
  Iff.rfl

/-- The *internal activity* of `B` in `M`: number of internally active elements for `B`. -/
noncomputable def internalActivity (M : Matroid α) (B : Set α) : ℕ :=
  {e | M.IsInternallyActive B e}.ncard

/-- Definitional unfolding of `Matroid.internalActivity`. -/
theorem internalActivity_def (M : Matroid α) (B : Set α) :
    M.internalActivity B = {e | M.IsInternallyActive B e}.ncard := rfl

/-- The *external activity* of `B` in `M`: number of externally active elements for `B`. -/
noncomputable def externalActivity (M : Matroid α) (B : Set α) : ℕ :=
  {f | M.IsExternallyActive B f}.ncard

/-- Definitional unfolding of `Matroid.externalActivity`. -/
theorem externalActivity_def (M : Matroid α) (B : Set α) :
    M.externalActivity B = {f | M.IsExternallyActive B f}.ncard := rfl

/-- For a base `B` and `e ∈ B`, `e` is internally active iff minimal in `M.fundCocircuit e B`. -/
theorem IsBase.isInternallyActive_iff_isLeast_fundCocircuit (hB : M.IsBase B) (he : e ∈ B) :
    M.IsInternallyActive B e ↔ IsLeast (M.fundCocircuit e B) e := by
  rw [isInternallyActive_iff, and_iff_right he]
  refine ⟨fun h ↦ ⟨M.mem_fundCocircuit e B, fun f hf ↦ ?_⟩, fun h f hfE hfe hB' ↦ ?_⟩
  · rcases eq_or_ne f e with rfl | hne
    · exact le_rfl
    · have hf_c := (M.fundCocircuit_subset_insert_compl e B hf).resolve_left hne
      have hbase := (isBase_insert_sdiff_iff_mem_fundCircuit hB he hf_c.1 hf_c.2).mpr
        (hB.mem_fundCocircuit_iff_mem_fundCircuit.mp hf)
      exact le_of_not_gt fun hlt ↦ h f hf_c.1 hlt hbase
  · by_cases hfB : f ∈ B
    · have heq := hB'.eq_of_subset_isBase hB (insert_subset hfB sdiff_subset)
      exact (heq.symm ▸ he : e ∈ insert f (B \ {e})).elim hfe.ne' fun h2 ↦ h2.2 rfl
    · exact hfe.not_ge (h.2 (hB.mem_fundCocircuit_iff_mem_fundCircuit.mpr
        ((isBase_insert_sdiff_iff_mem_fundCircuit hB he hfE hfB).mp hB')))

/-- For a base `B` and `f ∈ M.E \ B`, `f` is externally active iff minimal in `fundCircuit f B`. -/
theorem IsBase.isExternallyActive_iff_isLeast_fundCircuit (hB : M.IsBase B) (hf : f ∈ M.E \ B) :
    M.IsExternallyActive B f ↔ IsLeast (M.fundCircuit f B) f := by
  rw [isExternallyActive_iff, and_iff_right hf]
  refine ⟨fun h ↦ ⟨M.mem_fundCircuit f B, fun e he ↦ ?_⟩, fun h e heB hef hB' ↦ ?_⟩
  · rcases eq_or_ne e f with rfl | hne
    · exact le_rfl
    · have heB := (M.fundCircuit_subset_insert f B he).resolve_left hne
      exact le_of_not_gt fun hlt ↦
        h e heB hlt ((isBase_insert_sdiff_iff_mem_fundCircuit hB heB hf.1 hf.2).mpr he)
  · exact hef.not_ge (h.2 ((isBase_insert_sdiff_iff_mem_fundCircuit hB heB hf.1 hf.2).mp hB'))

/-- Duality exchanges internal and external activity on `M.E \ B` in `M✶`. -/
theorem IsBase.dual_isInternallyActive_iff (hB : M.IsBase B) :
    M✶.IsInternallyActive (M.E \ B) f ↔ M.IsExternallyActive B f := by
  rw [isInternallyActive_iff, isExternallyActive_iff, dual_ground]
  refine and_congr_right fun hf ↦ ⟨fun h e heB hef hbase ↦ ?_, fun h e heE hef hbase ↦ ?_⟩
  · refine h e (hB.subset_ground heB) hef ?_
    rwa [dual_isBase_iff (insert_subset (hB.subset_ground heB) (sdiff_subset.trans sdiff_subset)),
      compl_insert_sdiff_eq hB.subset_ground heB hf.1 hf.2]
  · by_cases heB : e ∈ B
    · refine h e heB hef ?_
      have hcomp := (dual_isBase_iff (insert_subset heE (sdiff_subset.trans sdiff_subset))).mp hbase
      rwa [compl_insert_sdiff_eq hB.subset_ground heB hf.1 hf.2] at hcomp
    · have heq := hbase.eq_of_subset_isBase hB.compl_isBase_dual
        (insert_subset ⟨heE, heB⟩ sdiff_subset)
      exact (heq.symm ▸ hf : f ∈ insert e ((M.E \ B) \ {f})).elim hef.ne' fun h2 ↦ h2.2 rfl

/-- Duality exchanges external and internal activity on `M.E \ B` in `M✶`. -/
theorem IsBase.dual_isExternallyActive_iff (hB : M.IsBase B) :
    M✶.IsExternallyActive (M.E \ B) e ↔ M.IsInternallyActive B e := by
  have h := hB.compl_isBase_dual.dual_isInternallyActive_iff (f := e)
  rw [dual_dual, dual_ground, sdiff_sdiff_cancel_left hB.subset_ground] at h; exact h.symm

/-- For a base `B` of `M`, `M✶.internalActivity (M.E \ B) = M.externalActivity B`. -/
theorem IsBase.dual_internalActivity_eq (hB : M.IsBase B) :
    M✶.internalActivity (M.E \ B) = M.externalActivity B := by
  rw [internalActivity_def, externalActivity_def]; congr 1; ext f
  exact hB.dual_isInternallyActive_iff

/-- For a base `B` of `M`, `M✶.externalActivity (M.E \ B) = M.internalActivity B`. -/
theorem IsBase.dual_externalActivity_eq (hB : M.IsBase B) :
    M✶.externalActivity (M.E \ B) = M.internalActivity B := by
  rw [externalActivity_def, internalActivity_def]; congr 1; ext e
  exact hB.dual_isExternallyActive_iff

/-! #### Crapo's Basis-Activities Theorem -/

private lemma exists_isGreatest_of_finite_act {s : Set α} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ x, IsGreatest s x :=
  ⟨hs.toFinset.max' (hs.toFinset_nonempty.mpr hne), by
    simpa [hs.coe_toFinset] using Finset.isGreatest_max' hs.toFinset (hs.toFinset_nonempty.mpr hne)⟩

private lemma deleteElem_internalActivity_eq (he : IsGreatest M.E e) (hc : ¬ M.IsColoop e)
    {B : Set α} (hB : (M ＼ {e}).IsBase B) :
    M.internalActivity B = (M ＼ {e}).internalActivity B := by
  obtain ⟨hBM, heB⟩ := (deleteElem_isBase_iff_of_not_isColoop he.1 hc).mp hB
  rw [internalActivity_def, internalActivity_def]; congr 1; ext x
  simp only [mem_ofPred_eq, isInternallyActive_iff, delete_ground]
  refine and_congr_right fun hxB ↦ ⟨fun h f hf hfx hb ↦
      h f hf.1 hfx ((deleteElem_isBase_iff_of_not_isColoop he.1 hc).mp hb).1,
    fun h f hfE hfx hb ↦ ?_⟩
  have hxe : x < e := lt_of_le_of_ne (he.2 (hBM.subset_ground hxB)) fun h1 ↦ heB (h1 ▸ hxB)
  have hfe : f ≠ e := (hfx.trans hxe).ne
  refine h f ⟨hfE, hfe⟩ hfx ((deleteElem_isBase_iff_of_not_isColoop he.1 hc).mpr ⟨hb, ?_⟩)
  rintro (rfl | hmem); exacts [hfe rfl, heB hmem.1]

private lemma deleteElem_isExternallyActive_iff_of_ne (he : IsGreatest M.E e)
    (hc : ¬ M.IsColoop e) {B : Set α} (hB : (M ＼ {e}).IsBase B) {y : α} (hye : y ≠ e) :
    M.IsExternallyActive B y ↔ (M ＼ {e}).IsExternallyActive B y := by
  have heB : e ∉ B := ((deleteElem_isBase_iff_of_not_isColoop he.1 hc).mp hB).2
  simp only [isExternallyActive_iff, delete_ground,
    show y ∈ M.E \ B ↔ y ∈ (M.E \ {e}) \ B by simp [hye]]
  refine and_congr_right fun _ ↦ ⟨fun h x hxB hxy hb ↦
      h x hxB hxy ((deleteElem_isBase_iff_of_not_isColoop he.1 hc).mp hb).1,
    fun h x hxB hxy hb ↦ ?_⟩
  refine h x hxB hxy ((deleteElem_isBase_iff_of_not_isColoop he.1 hc).mpr ⟨hb, ?_⟩)
  rintro (rfl | hmem); exacts [hye rfl, heB hmem.1]

private lemma deleteElem_externalActivity_eq_of_not_isLoop (he : IsGreatest M.E e)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) {B : Set α} (hB : (M ＼ {e}).IsBase B) :
    M.externalActivity B = (M ＼ {e}).externalActivity B := by
  rw [externalActivity_def, externalActivity_def]; congr 1; ext y
  rcases eq_or_ne y e with rfl | hye
  · refine iff_of_false ?_ (by simp [isExternallyActive_iff])
    intro hact
    obtain ⟨B₀, hB₀, heB₀⟩ := (isNonloop_of_not_isLoop he.1 hl).exists_mem_isBase
    obtain ⟨hBM, heB⟩ := (deleteElem_isBase_iff_of_not_isColoop he.1 hc).mp hB
    obtain ⟨x, hx, -, hb⟩ := hB₀.symmetric_exchange hBM ⟨heB₀, heB⟩
    exact hact.2 x hx.1 (lt_of_le_of_ne (he.2 (hBM.subset_ground hx.1)) fun h1 ↦ heB (h1 ▸ hx.1)) hb
  · exact deleteElem_isExternallyActive_iff_of_ne he hc hB hye

private lemma contractElem_externalActivity_eq (he : IsGreatest M.E e) (hl : ¬ M.IsLoop e)
    {B : Set α} (hB' : (M ／ {e}).IsBase B) :
    M.externalActivity (insert e B) = (M ／ {e}).externalActivity B := by
  have heB : e ∉ B := ((contractElem_isBase_iff_of_not_isLoop he.1 hl).mp hB').2
  rw [externalActivity_def, externalActivity_def]; congr 1; ext y
  simp only [mem_ofPred_eq, isExternallyActive_iff, contract_ground,
    show y ∈ M.E \ insert e B ↔ y ∈ (M.E \ {e}) \ B by simp [mem_sdiff, mem_insert_iff]; tauto]
  refine and_congr_right fun hy ↦ ⟨fun h x hxB hxy hb ↦ ?_, fun h x hxB hxy hb ↦ ?_⟩
  · have hxe : x ≠ e := fun h1 ↦ heB (h1 ▸ hxB)
    have hcomm : insert e (insert y (B \ {x})) = insert y (insert e B \ {x}) := by
      rw [insert_sdiff_of_notMem _ (by simpa using hxe.symm), insert_comm]
    exact h x (mem_insert_of_mem e hxB) hxy
      (hcomm ▸ ((contractElem_isBase_iff_of_not_isLoop he.1 hl).mp hb).1)
  · have hxe : x ≠ e := (hxy.trans (lt_of_le_of_ne (he.2 hy.1.1) hy.1.2)).ne
    have hcomm : insert e (insert y (B \ {x})) = insert y (insert e B \ {x}) := by
      rw [insert_sdiff_of_notMem _ (by simpa using hxe.symm), insert_comm]
    refine h x (hxB.resolve_left hxe) hxy
      ((contractElem_isBase_iff_of_not_isLoop he.1 hl).mpr ⟨hcomm.symm ▸ hb, ?_⟩)
    rintro (rfl | hmem); exacts [hy.1.2 rfl, heB hmem.1]

private lemma contractElem_isInternallyActive_iff_of_ne (he : IsGreatest M.E e) (hl : ¬ M.IsLoop e)
    (hB' : (M ／ {e}).IsBase B) {x : α} (hxe : x ≠ e) :
    M.IsInternallyActive (insert e B) x ↔ (M ／ {e}).IsInternallyActive B x := by
  have heB : e ∉ B := ((contractElem_isBase_iff_of_not_isLoop he.1 hl).mp hB').2
  have hcomm (y : α) : insert e (insert y (B \ {x})) = insert y (insert e B \ {x}) := by
    rw [insert_sdiff_of_notMem _ (by simpa using hxe.symm), insert_comm]
  simp only [isInternallyActive_iff, contract_ground, mem_insert_iff, or_iff_right hxe]
  refine and_congr_right fun hxB ↦ ⟨fun h y hy hyx hb ↦
      h y hy.1 hyx (hcomm y ▸ ((contractElem_isBase_iff_of_not_isLoop he.1 hl).mp hb).1),
    fun h y hyE hyx hb ↦ ?_⟩
  have hye : y ≠ e := (hyx.trans (lt_of_le_of_ne (he.2 (hB'.subset_ground hxB).1) hxe)).ne
  refine h y ⟨hyE, hye⟩ hyx
    ((contractElem_isBase_iff_of_not_isLoop he.1 hl).mpr ⟨(hcomm y).symm ▸ hb, ?_⟩)
  rintro (rfl | hmem); exacts [hye rfl, heB hmem.1]

private lemma contractElem_internalActivity_eq_of_not_isColoop (he : IsGreatest M.E e)
    (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) {B' : Set α} (hB' : (M ／ {e}).IsBase B') :
    M.internalActivity (insert e B') = (M ／ {e}).internalActivity B' := by
  rw [internalActivity_def, internalActivity_def]; congr 1; ext x
  rcases eq_or_ne x e with rfl | hxe
  · refine iff_of_false ?_ fun h ↦
      ((contractElem_isBase_iff_of_not_isLoop he.1 hl).mp hB').2 (mem_ofPred_eq.mp h).1
    intro hact
    have hex : ∃ B₀, M.IsBase B₀ ∧ x ∉ B₀ := by
      by_contra hall; push Not at hall; exact hc (isColoop_iff_forall_mem_isBase.mpr hall)
    obtain ⟨B₀, hB₀, hxB₀⟩ := hex
    have hBM := ((contractElem_isBase_iff_of_not_isLoop he.1 hl).mp hB').1
    obtain ⟨f, hf, hb, -⟩ := hBM.symmetric_exchange hB₀ ⟨mem_insert x B', hxB₀⟩
    exact hact.2 f (hB₀.subset_ground hf.1)
      (lt_of_le_of_ne (he.2 (hB₀.subset_ground hf.1)) fun h1 ↦ hxB₀ (h1 ▸ hf.1)) hb
  · exact contractElem_isInternallyActive_iff_of_ne he hl hB' hxe

private lemma finsum_activities_eq_finsum_mem (N : Matroid α) :
    (∑ᶠ B : {B : Set α // N.IsBase B},
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ N.internalActivity B *
        MvPolynomial.X 1 ^ N.externalActivity B) =
    ∑ᶠ B ∈ {B | N.IsBase B},
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ N.internalActivity B *
        MvPolynomial.X 1 ^ N.externalActivity B :=
  finsum_subtype_eq_finsum_cond
    (f := fun B ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ N.internalActivity B *
      MvPolynomial.X 1 ^ N.externalActivity B) N.IsBase

/-- **Crapo's Basis-Activities Theorem**: for any finite matroid `M` on a linearly ordered ground
type `α`, its Tutte polynomial equals the bivariate generating function of internal and external
activities over all bases of `M`. -/
theorem tuttePoly_eq_finsum_activities (M : Matroid α) [M.Finite] :
    M.tuttePoly = ∑ᶠ B : {B : Set α // M.IsBase B},
      MvPolynomial.X 0 ^ M.internalActivity B * MvPolynomial.X 1 ^ M.externalActivity B := by
  refine induction_ncard_ground_act
    (fun M _ ↦ M.tuttePoly = ∑ᶠ B : {B : Set α // M.IsBase B},
      MvPolynomial.X 0 ^ M.internalActivity B * MvPolynomial.X 1 ^ M.externalActivity B)
    (fun M _ hE ↦ ?_) (fun M _ hne ih ↦ ?_) M
  · rw [ground_eq_empty_iff.mp hE, emptyOn_tuttePoly, finsum_activities_eq_finsum_mem,
      show {B : Set α | (emptyOn α).IsBase B} = {∅} by ext; simp, finsum_mem_singleton,
      internalActivity_def, externalActivity_def,
      show {e : α | (emptyOn α).IsInternallyActive ∅ e} = ∅ by ext; simp [isInternallyActive_iff],
      show {f : α | (emptyOn α).IsExternallyActive ∅ f} = ∅ by ext; simp [isExternallyActive_iff],
      ncard_empty, pow_zero, pow_zero, mul_one]
  · obtain ⟨e, he⟩ := exists_isGreatest_of_finite_act M.ground_finite hne
    have hnc := ncard_sdiff_singleton_add_one he.1 M.ground_finite
    have ih_del := ih (M ＼ {e}) (by rw [delete_ground]; omega)
    have ih_con := ih (M ／ {e}) (by rw [contract_ground]; omega)
    rw [finsum_activities_eq_finsum_mem] at ih_del ih_con ⊢
    by_cases hloop : M.IsLoop e
    · have hhc := hloop.not_isColoop
      have hbases : {B | M.IsBase B} = {B | (M ＼ {e}).IsBase B} := by
        ext B; simp only [mem_ofPred_eq, deleteElem_isBase_iff_of_not_isColoop he.1 hhc]
        exact ⟨fun hB ↦ ⟨hB, hloop.notMem_of_indep hB.indep⟩, And.left⟩
      rw [hloop.tuttePoly_eq, ih_del, hbases, mul_finsum_mem]
      refine finsum_mem_congr rfl fun B hB ↦ ?_
      change (M ＼ {e}).IsBase B at hB
      have heB : e ∉ B := ((deleteElem_isBase_iff_of_not_isColoop he.1 hhc).mp hB).2
      have hea_set : {f | M.IsExternallyActive B f} =
          insert e {f | (M ＼ {e}).IsExternallyActive B f} := by
        ext y; simp only [mem_ofPred_eq, mem_insert_iff]
        rcases eq_or_ne y e with rfl | hye
        · exact iff_of_true ⟨⟨he.1, heB⟩,
            fun x _ _ hb ↦ hloop.notMem_of_indep hb.indep (mem_insert y _)⟩ (Or.inl rfl)
        · rw [or_iff_right hye]; exact deleteElem_isExternallyActive_iff_of_ne he hhc hB hye
      have hea : M.externalActivity B = (M ＼ {e}).externalActivity B + 1 := by
        rw [externalActivity_def, externalActivity_def, hea_set,
          ncard_insert_of_notMem (by simp [isExternallyActive_iff])
            ((M ＼ {e}).ground_finite.subset fun _ hf ↦ (mem_ofPred_eq.mp hf).1.1)]
      rw [deleteElem_internalActivity_eq he hhc hB, hea, pow_succ]; ring
    · have hinj : InjOn (insert e) {B' | (M ／ {e}).IsBase B'} := fun B₁ hB₁ B₂ hB₂ hEq ↦ by
        have h1 := ((contractElem_isBase_iff_of_not_isLoop he.1 hloop).mp hB₁).2
        have h2 := ((contractElem_isBase_iff_of_not_isLoop he.1 hloop).mp hB₂).2
        simpa [insert_sdiff_self_of_notMem h1, insert_sdiff_self_of_notMem h2] using
          congr_arg (· \ {e}) hEq
      by_cases hcoloop : M.IsColoop e
      · have hbases : {B | M.IsBase B} = insert e '' {B' | (M ／ {e}).IsBase B'} := by
          ext B; simp only [mem_ofPred_eq, mem_image,
            contractElem_isBase_iff_of_not_isLoop he.1 hloop]
          exact ⟨fun hB ↦ ⟨B \ {e}, ⟨by rwa [insert_sdiff_self_of_mem (hcoloop.mem_of_isBase hB)],
            fun h ↦ h.2 rfl⟩, insert_sdiff_self_of_mem (hcoloop.mem_of_isBase hB)⟩,
            fun ⟨_, ⟨hB', _⟩, hEq⟩ ↦ hEq ▸ hB'⟩
        rw [hcoloop.tuttePoly_eq, ih_con, hbases, finsum_mem_image hinj, mul_finsum_mem]
        refine finsum_mem_congr rfl fun B' hB' ↦ ?_
        change (M ／ {e}).IsBase B' at hB'
        have hia_set : {x | M.IsInternallyActive (insert e B') x} =
            insert e {x | (M ／ {e}).IsInternallyActive B' x} := by
          ext x; simp only [mem_ofPred_eq, mem_insert_iff]
          rcases eq_or_ne x e with rfl | hxe
          · exact iff_of_true ⟨mem_insert x B', fun y _ hyx hb ↦
              (hcoloop.mem_of_isBase hb).elim (fun h1 ↦ hyx.ne h1.symm) fun h2 ↦ h2.2 rfl⟩
              (Or.inl rfl)
          · rw [or_iff_right hxe]; exact contractElem_isInternallyActive_iff_of_ne he hloop hB' hxe
        have hia : M.internalActivity (insert e B') = (M ／ {e}).internalActivity B' + 1 := by
          rw [internalActivity_def, internalActivity_def, hia_set, ncard_insert_of_notMem
            (fun h ↦ ((contractElem_isBase_iff_of_not_isLoop he.1 hloop).mp hB').2
              (mem_ofPred_eq.mp h).1)
            ((M ／ {e}).ground_finite.subset fun _ hx ↦ hB'.subset_ground (mem_ofPred_eq.mp hx).1)]
        rw [hia, contractElem_externalActivity_eq he hloop hB', pow_succ]; ring
      · have hpart : {B | M.IsBase B} =
            {B | (M ＼ {e}).IsBase B} ∪ insert e '' {B' | (M ／ {e}).IsBase B'} := by
          ext B; simp only [mem_ofPred_eq, mem_union, mem_image,
            deleteElem_isBase_iff_of_not_isColoop he.1 hcoloop,
            contractElem_isBase_iff_of_not_isLoop he.1 hloop]
          by_cases heB : e ∈ B
          · exact ⟨fun hB ↦ Or.inr ⟨B \ {e}, ⟨by rwa [insert_sdiff_self_of_mem heB],
              fun h ↦ h.2 rfl⟩, insert_sdiff_self_of_mem heB⟩,
              fun h ↦ h.elim (fun h1 ↦ (h1.2 heB).elim) fun ⟨_, ⟨hB', _⟩, hEq⟩ ↦ hEq ▸ hB'⟩
          · exact ⟨fun hB ↦ Or.inl ⟨hB, heB⟩,
              fun h ↦ h.elim And.left fun ⟨B', _, hEq⟩ ↦ (heB (hEq ▸ mem_insert e B')).elim⟩
        have hdisj : Disjoint {B | (M ＼ {e}).IsBase B} (insert e '' {B' | (M ／ {e}).IsBase B'}) :=
          disjoint_iff_forall_ne.mpr fun _ hA _ ⟨B', _, hB'⟩ hEq ↦
            ((deleteElem_isBase_iff_of_not_isColoop he.1 hcoloop).mp hA).2
              (hEq ▸ hB' ▸ mem_insert e B')
        rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he.1 hloop hcoloop, ih_del, ih_con,
          hpart, finsum_mem_union hdisj
            ((M ＼ {e}).ground_finite.powerset.subset fun _ hB ↦
              (mem_ofPred_eq.mp hB).subset_ground)
            (((M ／ {e}).ground_finite.powerset.subset fun _ hB' ↦
              (mem_ofPred_eq.mp hB').subset_ground).image _),
          finsum_mem_image hinj]
        exact congr_arg₂ (· + ·)
          (finsum_mem_congr rfl fun B hB ↦ by
            change (M ＼ {e}).IsBase B at hB
            rw [deleteElem_internalActivity_eq he hcoloop hB,
              deleteElem_externalActivity_eq_of_not_isLoop he hloop hcoloop hB])
          (finsum_mem_congr rfl fun B' hB' ↦ by
            change (M ／ {e}).IsBase B' at hB'
            rw [contractElem_internalActivity_eq_of_not_isColoop he hloop hcoloop hB',
              contractElem_externalActivity_eq he hloop hB'])

/-- Finite-sum form of Crapo's basis-activities theorem on a `[Finite α]` ground type, summing
over finset bases `B : Finset α`. -/
theorem tuttePoly_eq_sum_activities [Finite α] (M : Matroid α)
    [Fintype {B : Finset α // M.IsBase (B : Set α)}] :
    M.tuttePoly =
      ∑ B : {B : Finset α // M.IsBase (B : Set α)},
        MvPolynomial.X 0 ^ M.internalActivity (B : Set α) *
          MvPolynomial.X 1 ^ M.externalActivity (B : Set α) := by
  classical
  have : M.Finite := ⟨Set.toFinite M.E⟩
  rw [M.tuttePoly_eq_finsum_activities]
  let e : {B : Finset α // M.IsBase (B : Set α)} ≃ {B : Set α // M.IsBase B} :=
    { toFun := fun B ↦ ⟨(B.val : Set α), B.property⟩
      invFun := fun B ↦ ⟨(Set.toFinite B.val).toFinset, by simpa using B.property⟩
      left_inv := fun B ↦ Subtype.ext (by ext x; simp)
      right_inv := fun B ↦ Subtype.ext (by ext x; simp) }
  rw [← finsum_comp_equiv e]; exact finsum_eq_sum_of_fintype _

end BasisActivities

section BasisActivityWitnesses

private lemma exists_unif_pair_witness (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ x y : α, x < y ∧ (unifOn {x, y} 1).IsBase {x} ∧ (unifOn {x, y} 1).IsBase {y} := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm (lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm)
  have h12 : (1 : ℕ∞) ≤ ({x, y} : Set α).encard := by rw [encard_pair hxy]; norm_num
  exact ⟨x, y, hlt,
    (unifOn_isBase_iff_of_le h12).mpr
      ⟨singleton_subset_iff.mpr (mem_insert x {y}), encard_singleton x⟩,
    (unifOn_isBase_iff_of_le h12).mpr
      ⟨singleton_subset_iff.mpr (mem_insert_of_mem x rfl), encard_singleton y⟩⟩

/-- Positive witness for `Matroid.IsInternallyActive` on any nontrivial linear order. -/
theorem exists_isInternallyActive (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ (M : Matroid α) (B : Set α) (e : α), M.IsBase B ∧ M.IsInternallyActive B e := by
  obtain ⟨x, y, hlt, -, -⟩ := exists_unif_pair_witness α
  refine ⟨freeOn {x, y}, {x, y}, x, freeOn_isBase_iff.mpr rfl, mem_insert x {y},
    fun f hf hfx _ ↦ ?_⟩
  rcases hf with rfl | rfl
  · exact hfx.false
  · exact (hlt.trans hfx).false

/-- Negative witness for `Matroid.IsInternallyActive` on any nontrivial linear order. -/
theorem exists_not_isInternallyActive (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ (M : Matroid α) (B : Set α) (e : α), M.IsBase B ∧ e ∈ B ∧ ¬ M.IsInternallyActive B e := by
  obtain ⟨x, y, hlt, hBx, hBy⟩ := exists_unif_pair_witness α
  exact ⟨unifOn {x, y} 1, {y}, y, hBy, mem_singleton y,
    fun h ↦ h.2 x (mem_insert x {y}) hlt (by simpa [Set.sdiff_self] using hBx)⟩

/-- Positive witness for `Matroid.IsExternallyActive` on any nontrivial linear order. -/
theorem exists_isExternallyActive (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ (M : Matroid α) (B : Set α) (f : α), M.IsBase B ∧ M.IsExternallyActive B f := by
  obtain ⟨x, y, hlt, -, hBy⟩ := exists_unif_pair_witness α
  refine ⟨unifOn {x, y} 1, {y}, x, hBy,
    ⟨mem_insert x {y}, fun h ↦ hlt.ne (mem_singleton_iff.mp h)⟩, fun e he hex _ ↦ ?_⟩
  rw [mem_singleton_iff.mp he] at hex; exact (hlt.trans hex).false

/-- Negative witness for `Matroid.IsExternallyActive` on any nontrivial linear order. -/
theorem exists_not_isExternallyActive (α : Type*) [LinearOrder α] [Nontrivial α] :
    ∃ (M : Matroid α) (B : Set α) (f : α),
      M.IsBase B ∧ f ∈ M.E \ B ∧ ¬ M.IsExternallyActive B f := by
  obtain ⟨x, y, hlt, hBx, hBy⟩ := exists_unif_pair_witness α
  exact ⟨unifOn {x, y} 1, {x}, y, hBx,
    ⟨mem_insert_of_mem x rfl, fun h ↦ hlt.ne' (mem_singleton_iff.mp h)⟩,
    fun h ↦ h.2 x (mem_singleton x) hlt (by simpa [Set.sdiff_self] using hBy)⟩

end BasisActivityWitnesses

end Matroid

/-! ### 2. First-Peak-Height and Return-Count Statistics on Dyck Words -/

namespace DyckWord

open DyckStep

private lemma count_U_add_count_D_eq_length (l : List DyckStep) :
    l.count U + l.count D = l.length := by
  induction l with
  | nil => rfl
  | cons s t ih => cases s <;> simp <;> omega

/-- The *first peak height* of a Dyck word `p`: the length of the initial contiguous run of `U`
steps in `p.toList`. Equals `0` when `p = 0`. -/
def firstPeakHeight (p : DyckWord) : ℕ :=
  (p.toList.takeWhile (· == U)).length

/-- Definitional unfolding of `DyckWord.firstPeakHeight`. -/
theorem firstPeakHeight_def (p : DyckWord) :
    p.firstPeakHeight = (p.toList.takeWhile (· == U)).length := rfl

/-- The empty Dyck word has first peak height `0`. -/
@[simp, grind =]
theorem firstPeakHeight_zero : (0 : DyckWord).firstPeakHeight = 0 := rfl

private lemma exists_D_mem_of_ne_zero {p : DyckWord} (hp : p ≠ 0) : D ∈ p.toList := by
  refine List.count_pos_iff.mp ?_
  have hlen : 0 < p.toList.length := List.length_pos_iff.mpr (toList_ne_nil.mpr hp)
  have h2 := p.two_mul_semilength_eq_length; have hd := p.semilength_eq_count_D; omega

private lemma takeWhile_append_of_exists_false {α : Type*} (f : α → Bool) {l₁ l₂ : List α}
    (h : ∃ x ∈ l₁, f x = false) : (l₁ ++ l₂).takeWhile f = l₁.takeWhile f := by
  induction l₁ with
  | nil => rcases h with ⟨_, hx, _⟩; exact (List.not_mem_nil hx).elim
  | cons a t ih =>
    rcases h with ⟨x, hx, hfx⟩; cases hfa : f a
    · simp [hfa]
    · simp only [List.cons_append, List.takeWhile_cons, hfa, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hxt
      · rw [hfa] at hfx; exact absurd hfx (by decide)
      · rw [ih ⟨x, hxt, hfx⟩]

/-- Nesting a Dyck word increases its first peak height by `1`. -/
@[simp, grind =]
theorem firstPeakHeight_nest (p : DyckWord) : p.nest.firstPeakHeight = p.firstPeakHeight + 1 := by
  have hnest : p.nest.toList = U :: (p.toList ++ [D]) := rfl
  rw [firstPeakHeight_def, firstPeakHeight_def, hnest, List.takeWhile_cons]
  simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
  by_cases hp : p = 0
  · subst hp; have hnil : (0 : DyckWord).toList = [] := toList_eq_nil.mpr rfl; simp [hnil]
  · rw [takeWhile_append_of_exists_false (· == U) ⟨D, exists_D_mem_of_ne_zero hp, by decide⟩]

/-- First peak height of `p + q`: `q.firstPeakHeight` if `p = 0`, else `p.firstPeakHeight`. -/
@[simp, grind =]
theorem firstPeakHeight_add (p q : DyckWord) :
    (p + q).firstPeakHeight = if p = 0 then q.firstPeakHeight else p.firstPeakHeight := by
  split_ifs with hp
  · simp [hp]
  · have hadd : (p + q).toList = p.toList ++ q.toList := rfl
    rw [firstPeakHeight_def, firstPeakHeight_def, hadd,
      takeWhile_append_of_exists_false (· == U) ⟨D, exists_D_mem_of_ne_zero hp, by decide⟩]

/-- The first peak height of `p` never exceeds its semilength. -/
theorem firstPeakHeight_le_semilength (p : DyckWord) : p.firstPeakHeight ≤ p.semilength := by
  rw [firstPeakHeight_def, semilength]
  obtain ⟨r, hr⟩ := List.takeWhile_prefix (p := (· == U)) (l := p.toList)
  have hcnt : (p.toList.takeWhile (· == U)).count U = (p.toList.takeWhile (· == U)).length :=
    List.count_eq_length.mpr fun x hx ↦
      (beq_iff_eq.mp (List.mem_takeWhile_imp (p := (· == U)) hx)).symm
  conv_rhs => rw [← hr, List.count_append, hcnt]
  exact Nat.le_add_right _ _

/-- Every nonempty Dyck word has first peak height at least `1`. -/
theorem one_le_firstPeakHeight {p : DyckWord} (hp : p ≠ 0) : 1 ≤ p.firstPeakHeight := by
  rw [← nest_insidePart_add_outsidePart hp, firstPeakHeight_add, ite_eq_right nest_ne_zero,
    firstPeakHeight_nest]; omega

/-- Every index strictly below `p.firstPeakHeight` carries step `U`. -/
theorem getElem_eq_U_of_lt_firstPeakHeight (p : DyckWord) {i : ℕ} (hi : i < p.firstPeakHeight) :
    p.toList[i]'(lt_of_lt_of_le hi (List.takeWhile_prefix (p := (· == U))).length_le) = U := by
  rw [← (List.takeWhile_prefix (p := (· == U))).getElem hi]
  exact beq_iff_eq.mp (List.mem_takeWhile_imp (p := (· == U)) (List.getElem_mem hi))

/-- When `p ≠ 0`, the step immediately following the initial `U`-run is `D`. -/
theorem getElem_firstPeakHeight_eq_D {p : DyckWord} (hp : p ≠ 0) :
    p.toList[p.firstPeakHeight]'(by
      have := p.firstPeakHeight_le_semilength; have := p.two_mul_semilength_eq_length
      have : 0 < p.toList.length := List.length_pos_iff.mpr (toList_ne_nil.mpr hp); omega) = D := by
  have hsplit := List.takeWhile_append_dropWhile (p := (· == U)) (l := p.toList)
  have hlt : p.firstPeakHeight < p.toList.length := by
    have := p.firstPeakHeight_le_semilength; have := p.two_mul_semilength_eq_length
    have : 0 < p.toList.length := List.length_pos_iff.mpr (toList_ne_nil.mpr hp); omega
  have hdrop_pos : 0 < (p.toList.dropWhile (· == U)).length := by
    have hlen := congr_arg List.length hsplit
    rw [List.length_append, ← firstPeakHeight_def] at hlen; omega
  have hnot := List.dropWhile_get_zero_not (p := (· == U)) p.toList hdrop_pos
  have hget : p.toList[p.firstPeakHeight]'hlt = (p.toList.dropWhile (· == U))[0]'hdrop_pos := by
    have h1 : (p.toList.takeWhile (· == U) ++ p.toList.dropWhile (· == U))[
        (p.toList.takeWhile (· == U)).length]'(by rw [hsplit]; exact hlt) =
        (p.toList.dropWhile (· == U))[0]'hdrop_pos := by rw [List.getElem_append_right le_rfl]; simp
    simpa [hsplit, firstPeakHeight_def] using h1
  rw [hget]; exact (DyckStep.dichotomy _).resolve_left fun hU ↦ hnot (by simp [hU])

/-- An index `i < p.toList.length` lies in the initial `U`-run iff every `j ≤ i` has step `U`. -/
theorem lt_firstPeakHeight_iff_forall_le_eq_U {p : DyckWord} {i : ℕ} (hi : i < p.toList.length) :
    i < p.firstPeakHeight ↔ ∀ j (hj : j ≤ i), p.toList[j]'(lt_of_le_of_lt hj hi) = U := by
  refine ⟨fun hlt j hj ↦ p.getElem_eq_U_of_lt_firstPeakHeight (lt_of_le_of_lt hj hlt),
    fun hall ↦ by_contra fun hge ↦ ?_⟩
  have hp : p ≠ 0 := toList_ne_nil.mp (List.ne_nil_of_length_pos (by omega))
  have hD := getElem_firstPeakHeight_eq_D hp
  rw [hall p.firstPeakHeight (Nat.le_of_not_lt hge)] at hD; exact absurd hD (by decide)

/-- The *return count* of a Dyck word `p`: the number of positive prefix lengths
`k ∈ {1, ..., p.toList.length}` at which the path returns to height `0`. -/
def returnCount (p : DyckWord) : ℕ :=
  ((Finset.Icc 1 p.toList.length).filter
    fun k ↦ (p.toList.take k).count U = (p.toList.take k).count D).card

/-- Definitional unfolding of `DyckWord.returnCount`. -/
theorem returnCount_def (p : DyckWord) :
    p.returnCount =
      ((Finset.Icc 1 p.toList.length).filter
        fun k ↦ (p.toList.take k).count U = (p.toList.take k).count D).card := rfl

/-- The empty Dyck word has return count `0`. -/
@[simp, grind =]
theorem returnCount_zero : (0 : DyckWord).returnCount = 0 := by
  have hnil : (0 : DyckWord).toList = [] := toList_eq_nil.mpr rfl; simp [returnCount_def, hnil]

/-- Every nested Dyck word `p.nest` returns to height `0` only at its final position. -/
@[simp, grind =]
theorem returnCount_nest (p : DyckWord) : p.nest.returnCount = 1 := by
  rw [returnCount_def]
  have hset : (Finset.Icc 1 p.nest.toList.length).filter
      (fun k ↦ (p.nest.toList.take k).count U = (p.nest.toList.take k).count D) =
      {p.nest.toList.length} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨h1, h2⟩, heq⟩ ↦ by_contra fun hne ↦
        (IsNested.nest.2 (by omega) (lt_of_le_of_ne h2 hne)).ne heq.symm, ?_⟩
    rintro rfl
    exact ⟨⟨List.length_pos_iff.mpr (toList_ne_nil.mpr nest_ne_zero), le_rfl⟩,
      by rw [List.take_length]; exact p.nest.count_U_eq_count_D⟩
  rw [hset, Finset.card_singleton]

/-- Return count is additive under concatenation of Dyck words. -/
@[simp, grind =]
theorem returnCount_add (p q : DyckWord) : (p + q).returnCount = p.returnCount + q.returnCount := by
  rw [returnCount_def, returnCount_def, returnCount_def]
  have hadd : (p + q).toList = p.toList ++ q.toList := rfl
  have hlen : (p + q).toList.length = p.toList.length + q.toList.length := by
    rw [hadd, List.length_append]
  set Lp := p.toList.length
  set Sp := (Finset.Icc 1 Lp).filter (fun k ↦ (p.toList.take k).count U = (p.toList.take k).count D)
  set Sq := (Finset.Icc 1 q.toList.length).filter
    (fun k ↦ (q.toList.take k).count U = (q.toList.take k).count D)
  have hsplit : ((Finset.Icc 1 (p + q).toList.length).filter
      fun k ↦ ((p + q).toList.take k).count U = ((p + q).toList.take k).count D) =
      Sp ∪ Sq.image (Lp + ·) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
      Sp, Sq, hlen]
    by_cases hkle : k ≤ Lp
    · rw [show (p + q).toList.take k = p.toList.take k by
        rw [hadd, List.take_append_of_le_length hkle]]
      exact ⟨fun ⟨⟨h1, _⟩, heq⟩ ↦ Or.inl ⟨⟨h1, hkle⟩, heq⟩,
        fun h ↦ h.elim (fun ⟨⟨h1, _⟩, heq⟩ ↦ ⟨⟨h1, le_trans hkle (Nat.le_add_right _ _)⟩, heq⟩)
          fun ⟨j, ⟨⟨h1, _⟩, _⟩, hkj⟩ ↦ by omega⟩
    · push Not at hkle
      rw [show (p + q).toList.take k = p.toList ++ q.toList.take (k - Lp) by
          rw [hadd, List.take_append, List.take_of_length_le hkle.le],
        List.count_append, List.count_append, p.count_U_eq_count_D, Nat.add_left_cancel_iff]
      refine ⟨fun ⟨⟨_, h2⟩, heq⟩ ↦ Or.inr ⟨k - Lp, ⟨⟨by omega, by omega⟩, heq⟩, by omega⟩, ?_⟩
      rintro (⟨⟨_, h2⟩, _⟩ | ⟨j, ⟨⟨h1, h2⟩, heq⟩, rfl⟩)
      · omega
      · exact ⟨⟨by omega, by omega⟩, by simpa [Nat.add_sub_cancel_left] using heq⟩
  have hdisj : Disjoint Sp (Sq.image (Lp + ·)) := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Sp, Sq] at hk₁ hk₂
    rcases hk₂ with ⟨j, ⟨⟨h1, _⟩, _⟩, rfl⟩; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_right_injective Lp)]

/-- Reversing a Dyck word via `PaperLib.DyckWord.reflect` preserves its return count. -/
@[simp, grind =]
theorem returnCount_reflect (p : DyckWord) :
    (PaperLib.DyckWord.reflect p).returnCount = p.returnCount := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [← nest_insidePart_add_outsidePart hp, PaperLib.DyckWord.reflect_add,
      PaperLib.DyckWord.reflect_nest, returnCount_add, returnCount_add, returnCount_nest,
      returnCount_nest, returnCount_reflect p.outsidePart, add_comm]
termination_by p.semilength
decreasing_by exact semilength_outsidePart_lt hp

/-- The *last descent height* of a Dyck word `p`: the length of the trailing contiguous run of `D`
steps in `p.toList` (dual to `firstPeakHeight` under `PaperLib.DyckWord.reflect`). -/
def lastDescentHeight (p : DyckWord) : ℕ :=
  (p.toList.reverse.takeWhile (· == D)).length

/-- Definitional unfolding of `DyckWord.lastDescentHeight`. -/
theorem lastDescentHeight_def (p : DyckWord) :
    p.lastDescentHeight = (p.toList.reverse.takeWhile (· == D)).length := rfl

/-- The empty Dyck word has last descent height `0`. -/
@[simp, grind =]
theorem lastDescentHeight_zero : (0 : DyckWord).lastDescentHeight = 0 := rfl

private lemma takeWhile_map_flip {f₁ f₂ : DyckStep → Bool}
    (h : ∀ s, f₁ (PaperLib.DyckStep.flip s) = f₂ s) (l : List DyckStep) :
    (l.map PaperLib.DyckStep.flip).takeWhile f₁ =
      (l.takeWhile f₂).map PaperLib.DyckStep.flip := by
  induction l with
  | nil => rfl
  | cons s t ih => simp only [List.map_cons, List.takeWhile_cons, h s]; cases f₂ s <;> simp [ih]

/-- Reflecting a Dyck word via `PaperLib.DyckWord.reflect` maps `firstPeakHeight` to
`lastDescentHeight`. -/
@[simp, grind =]
theorem firstPeakHeight_reflect (p : DyckWord) :
    (PaperLib.DyckWord.reflect p).firstPeakHeight = p.lastDescentHeight := by
  rw [firstPeakHeight_def, lastDescentHeight_def, PaperLib.DyckWord.toList_reflect,
    takeWhile_map_flip (f₂ := (· == D)) (fun s ↦ by cases s <;> simp), List.length_map]

/-- Reflecting a Dyck word via `PaperLib.DyckWord.reflect` maps `lastDescentHeight` to
`firstPeakHeight`. -/
@[simp, grind =]
theorem lastDescentHeight_reflect (p : DyckWord) :
    (PaperLib.DyckWord.reflect p).lastDescentHeight = p.firstPeakHeight := by
  simpa using (firstPeakHeight_reflect (PaperLib.DyckWord.reflect p)).symm

/-- Nesting a Dyck word increases its last descent height by `1`. -/
@[simp, grind =]
theorem lastDescentHeight_nest (p : DyckWord) :
    p.nest.lastDescentHeight = p.lastDescentHeight + 1 := by
  rw [← firstPeakHeight_reflect, PaperLib.DyckWord.reflect_nest, firstPeakHeight_nest,
    firstPeakHeight_reflect]

/-- Last descent height of `p + q`: `p.lastDescentHeight` if `q = 0`, else `q.lastDescentHeight`. -/
@[simp, grind =]
theorem lastDescentHeight_add (p q : DyckWord) :
    (p + q).lastDescentHeight = if q = 0 then p.lastDescentHeight else q.lastDescentHeight := by
  rw [← firstPeakHeight_reflect, PaperLib.DyckWord.reflect_add, firstPeakHeight_add,
    firstPeakHeight_reflect, firstPeakHeight_reflect]
  have hq0 : PaperLib.DyckWord.reflect q = 0 ↔ q = 0 := by
    calc PaperLib.DyckWord.reflect q = 0 ↔
          PaperLib.DyckWord.reflect q = PaperLib.DyckWord.reflect 0 := by
            rw [PaperLib.DyckWord.reflect_zero]
      _ ↔ q = 0 := PaperLib.DyckWord.reflect.injective.eq_iff
  by_cases hq : q = 0
  · simp [hq]
  · rw [ite_eq_right hq, ite_eq_right (hq0.not.mpr hq)]

/-- Every positive return occurs at an even prefix length `2 * j` (`1 ≤ j ≤ p.semilength`). -/
theorem returnCount_eq_card_even (p : DyckWord) :
    p.returnCount =
      ((Finset.Icc 1 p.semilength).filter
        fun j ↦ (p.toList.take (2 * j)).count U = (p.toList.take (2 * j)).count D).card := by
  rw [returnCount_def]; have h2s := p.two_mul_semilength_eq_length
  refine Finset.card_bij (fun k _ ↦ k / 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ _ ↦ ?_) fun j hj ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    have hsum := count_U_add_count_D_eq_length (p.toList.take k)
    rw [List.length_take_of_le hk.1.2] at hsum
    exact ⟨⟨by omega, by omega⟩, by rw [show 2 * (k / 2) = k by omega]; exact hk.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hs1 := count_U_add_count_D_eq_length (p.toList.take k₁)
    have hs2 := count_U_add_count_D_eq_length (p.toList.take k₂)
    rw [List.length_take_of_le hk₁.1.2] at hs1; rw [List.length_take_of_le hk₂.1.2] at hs2; omega
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hj.2⟩, by omega⟩

/-- Every nonempty Dyck word has return count at least `1`. -/
theorem one_le_returnCount {p : DyckWord} (hp : p ≠ 0) : 1 ≤ p.returnCount := by
  rw [← nest_insidePart_add_outsidePart hp, returnCount_add, returnCount_nest]; omega

/-- The return count of `p` never exceeds its semilength. -/
theorem returnCount_le_semilength (p : DyckWord) : p.returnCount ≤ p.semilength :=
  (returnCount_eq_card_even p ▸ Finset.card_filter_le _ _).trans (by simp)

end DyckWord

/-! ### 3. Ardila's Catalan Matroid, Basis Bijection, and Self-Duality -/

namespace Matroid

/-- The 0-indexed Catalan staircase support pattern: row `i` is `{0, ..., 2 * i}`. -/
def catalanStaircase (n : ℕ) : Fin n → Set (Fin (2 * n)) :=
  fun i ↦ {j : Fin (2 * n) | j.val ≤ 2 * i.val}

/-- Definitional unfolding of `Matroid.catalanStaircase`. -/
theorem catalanStaircase_def (n : ℕ) :
    catalanStaircase n = fun i ↦ {j : Fin (2 * n) | j.val ≤ 2 * i.val} := rfl

/-- Membership characterization for `Matroid.catalanStaircase`. -/
@[simp, grind =]
theorem mem_catalanStaircase_iff {n : ℕ} {i : Fin n} {j : Fin (2 * n)} :
    j ∈ catalanStaircase n i ↔ j.val ≤ 2 * i.val := Iff.rfl

/-- Decidable membership in `Matroid.catalanStaircase n i`. -/
instance instDecidablePredCatalanStaircase (n : ℕ) (i : Fin n) :
    DecidablePred (· ∈ catalanStaircase n i) :=
  fun j ↦ inferInstanceAs (Decidable (j.val ≤ 2 * i.val))

/-- **Ardila's Catalan matroid** `M_n` on `Fin (2 * n)`: the transversal matroid of
`Matroid.catalanStaircase n`. -/
def catalanMatroid (n : ℕ) : Matroid (Fin (2 * n)) :=
  transversalMatroid Set.univ (catalanStaircase n)

/-- Definitional unfolding of `Matroid.catalanMatroid`. -/
theorem catalanMatroid_def (n : ℕ) :
    catalanMatroid n = transversalMatroid Set.univ (catalanStaircase n) := rfl

/-- The ground set of `catalanMatroid n` is `Set.univ`. -/
@[simp, grind =]
theorem catalanMatroid_ground (n : ℕ) : (catalanMatroid n).E = Set.univ := rfl

/-- Independence characterization for `catalanMatroid n`. -/
@[simp, grind =]
theorem catalanMatroid_indep_iff (n : ℕ) {I : Set (Fin (2 * n))} :
    (catalanMatroid n).Indep I ↔ IsPartialTransversal (catalanStaircase n) I := by
  rw [catalanMatroid_def, transversalMatroid_indep_iff, and_iff_right (subset_univ I)]

/-- Every Catalan matroid `catalanMatroid n` is finite. -/
instance instFiniteCatalanMatroid (n : ℕ) : (catalanMatroid n).Finite :=
  ⟨Set.finite_univ⟩

/-- The `ℕ∞`-rank of `catalanMatroid n` is `n`. -/
@[simp, grind =]
theorem catalanMatroid_eRank (n : ℕ) : (catalanMatroid n).eRank = n := by
  refine le_antisymm
    ((transversalMatroid_eRank_le (Set.univ : Set (Fin (2 * n))) (catalanStaircase n)).trans_eq
      (by simp)) ?_
  let f : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * i.val, by omega⟩
  have hf : Injective f := fun i j hij ↦ Fin.ext (by
    have hv : 2 * i.val = 2 * j.val := congr_arg Fin.val hij; omega)
  have hind : (catalanMatroid n).Indep (Set.range f) := by
    rw [catalanMatroid_indep_iff]; let e := (Equiv.ofInjective f hf).symm
    refine ⟨e, e.injective, fun x ↦ ?_⟩
    have hx : f (e x) = x.val := Subtype.ext_iff.mp ((Equiv.ofInjective f hf).apply_symm_apply x)
    rw [mem_catalanStaircase_iff, ← hx]
  have hle := hind.encard_le_eRank
  rwa [← (Set.finite_range f).cast_ncard_eq, Set.ncard_range_of_injective hf,
    Nat.card_eq_fintype_card, Fintype.card_fin] at hle

/-- The rank of `catalanMatroid n` is `n`. -/
@[simp, grind =]
theorem catalanMatroid_rank (n : ℕ) : (catalanMatroid n).rank = n := by
  rw [← Nat.cast_inj (R := ℕ∞), cast_rank_eq, catalanMatroid_eRank]

/-- A subset `B : Finset (Fin (2 * n))` is a base of `catalanMatroid n` iff it is a full
transversal of `catalanStaircase n`. -/
theorem catalanMatroid_isBase_iff_isFullTransversal (n : ℕ) (B : Finset (Fin (2 * n))) :
    (catalanMatroid n).IsBase (B : Set (Fin (2 * n))) ↔
      IsFullTransversal (catalanStaircase n) (B : Set (Fin (2 * n))) := by
  rw [isFullTransversal_iff_isPartialTransversal, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨fun hB ↦ ⟨?_, (catalanMatroid_indep_iff n).mp hB.indep⟩, fun ⟨hcard, hpt⟩ ↦ ?_⟩
  · have hnc := hB.ncard_eq_rank; rwa [Set.ncard_coe_finset, catalanMatroid_rank] at hnc
  · have hind := (catalanMatroid_indep_iff n).mpr hpt
    refine Matroid.Indep.isBase_of_eRk_ge hind B.finite_toSet ?_
    rw [Matroid.Indep.eRk_eq_encard hind, Set.encard_coe_eq_coe_finsetCard, hcard,
      catalanMatroid_eRank]

/-- **Generic matrix realization of the Catalan matroid**: the column matroid of any `k`-generic
matrix `M : Matrix (Fin n) (Fin (2 * n)) F` with support `catalanStaircase n` is
`catalanMatroid n`. -/
theorem _root_.Matrix.colMatroid_eq_catalanMatroid {k F : Type*} [CommRing k] [Nontrivial k]
    [Field F] [Algebra k F] {n : ℕ} {M : Matrix (Fin n) (Fin (2 * n)) F}
    (hM : M.IsGenericForSupport k (catalanStaircase n)) :
    M.colMatroid = catalanMatroid n :=
  hM.colMatroid_eq_transversalMatroid

/-! #### Staircase, Prefix-Balance, and Dyck-Word Basis Characterizations -/

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = m := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = (Finset.range m).card :=
    Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- **Staircase basis characterization**: `B : Finset (Fin (2 * n))` is a base of
`catalanMatroid n` iff `B.card = n` and every `j : Fin n` has `j.val + 1 ≤ #(B ∩ {0, ..., 2j})`. -/
theorem catalanMatroid_isBase_iff_staircase (n : ℕ) (B : Finset (Fin (2 * n))) :
    (catalanMatroid n).IsBase (B : Set (Fin (2 * n))) ↔
      B.card = n ∧ ∀ j : Fin n, j.val + 1 ≤ (B.filter fun x ↦ x.val ≤ 2 * j.val).card := by
  rw [catalanMatroid_isBase_iff_isFullTransversal]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨by simpa [Fintype.card_coe] using (Fintype.card_congr e).symm,
    fun j ↦ ?_⟩, fun ⟨hcard, hall⟩ ↦ ?_⟩
  · let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < j.val + 1
    have hsub : S.image (fun i ↦ (e i : Fin (2 * n))) ⊆ B.filter (fun x ↦ x.val ≤ 2 * j.val) := by
      intro x hx; obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hx
      have hi : i.val < j.val + 1 := (Finset.mem_filter.mp hiS).2
      have hei : (e i : Fin (2 * n)).val ≤ 2 * i.val := he i
      exact Finset.mem_filter.mpr ⟨(e i).property, by omega⟩
    calc j.val + 1 = S.card := (card_fin_filter_lt (Nat.succ_le_of_lt j.isLt)).symm
      _ = (S.image fun i ↦ (e i : Fin (2 * n))).card :=
          (Finset.card_image_of_injective S (Subtype.val_injective.comp e.injective)).symm
      _ ≤ (B.filter fun x ↦ x.val ≤ 2 * j.val).card := Finset.card_le_card hsub
  · let emb := B.orderIsoOfFin hcard; refine ⟨emb.toEquiv, fun j ↦ ?_⟩
    rw [mem_catalanStaircase_iff]; by_contra hlt; push Not at hlt
    have hle : (B.filter fun x ↦ x.val ≤ 2 * j.val).card ≤
        (Finset.univ.filter fun i : Fin n ↦ i.val < j.val).card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦ if hx : x ∈ B then emb.symm ⟨x, hx⟩ else j) (fun x hx ↦ ?_) fun x hx y hy hEq ↦ ?_
      · have hxB := (Finset.mem_filter.mp hx).1; have hxle := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hxB, ↓reduceDIte]
        have hxl : (⟨x, hxB⟩ : B) < emb j := Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr (by
          change x.val < (emb.toEquiv j : Fin (2 * n)).val; omega))
        exact Fin.lt_def.mp (emb.lt_iff_lt.mp (by rwa [emb.apply_symm_apply]))
      · have hxB := (Finset.mem_filter.mp hx).1; have hyB := (Finset.mem_filter.mp hy).1
        simp only [hxB, hyB, ↓reduceDIte] at hEq
        exact congr_arg Subtype.val (emb.symm.injective hEq)
    rw [card_fin_filter_lt j.isLt.le] at hle; have hge := hall j; omega

/-- **Dyck-prefix basis characterization**: `B : Finset (Fin (2 * n))` is a base of
`catalanMatroid n` iff `B.card = n` and every `k ≤ 2 * n` has `k ≤ 2 * #(B.filter (· < k))`. -/
theorem catalanMatroid_isBase_iff_prefix (n : ℕ) (B : Finset (Fin (2 * n))) :
    (catalanMatroid n).IsBase (B : Set (Fin (2 * n))) ↔
      B.card = n ∧ ∀ k ≤ 2 * n, k ≤ 2 * (B.filter fun x ↦ x.val < k).card := by
  rw [catalanMatroid_isBase_iff_staircase]
  refine and_congr_right fun hcard ↦ ⟨fun hall k hk ↦ ?_, fun hpre j ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · omega
    · rcases eq_or_lt_of_le hk with rfl | hklt
      · rw [Finset.filter_true_of_mem fun x _ ↦ x.isLt, hcard]
      · let j : Fin n := ⟨(k - 1) / 2, by omega⟩
        have hsub : B.filter (fun x ↦ x.val ≤ 2 * j.val) ⊆ B.filter (fun x ↦ x.val < k) := by
          intro x hx; simp only [Finset.mem_filter] at hx ⊢
          have : x.val ≤ 2 * ((k - 1) / 2) := hx.2; exact ⟨hx.1, by omega⟩
        have hle := hall j; have hle' := Finset.card_le_card hsub
        change (k - 1) / 2 + 1 ≤ _ at hle; omega
  · have h := hpre (2 * j.val + 1) (by omega)
    have hfilt : (B.filter fun x ↦ x.val < 2 * j.val + 1) = B.filter fun x ↦ x.val ≤ 2 * j.val := by
      ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
    rw [hfilt] at h; omega

private lemma count_take_ofFn_U_eq_card {n : ℕ} (B : Finset (Fin (2 * n))) (k : ℕ) :
    ((List.ofFn fun i : Fin (2 * n) ↦ if i ∈ B then DyckStep.U else DyckStep.D).take k).count
      DyckStep.U = (B.filter fun x ↦ x.val < k).card := by
  let f : Fin (2 * n) → DyckStep := fun i ↦ if i ∈ B then DyckStep.U else DyckStep.D
  rw [show (List.ofFn f).take k = ((List.finRange (2 * n)).take k).map f by
      rw [List.ofFn_eq_map, List.map_take], List.count, List.countP_map]
  have hmem : ∀ i : Fin (2 * n), i ∈ (List.finRange (2 * n)).take k ↔ i.val < k := fun i ↦ by
    rw [List.mem_iff_getElem]
    simp only [List.length_take, List.length_finRange, List.getElem_take, List.getElem_finRange]
    exact ⟨fun ⟨m, hm, hmi⟩ ↦ hmi ▸ (lt_min_iff.mp hm).1,
      fun hik ↦ ⟨i.val, lt_min hik i.isLt, Fin.ext rfl⟩⟩
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange (2 * n)).take.filter _)]
  congr 1; ext i
  simp only [List.mem_toFinset, List.mem_filter, hmem, Finset.mem_filter, Function.comp_apply,
    beq_iff_eq, f]
  by_cases hiB : i ∈ B <;> simp [hiB]

private lemma dyckWord_count_take_U_eq_card {n : ℕ} (D : {D : DyckWord // D.semilength = n})
    (k : ℕ) :
    (D.val.toList.take k).count DyckStep.U =
      ((Finset.univ.filter fun i : Fin (2 * n) ↦
          D.val.toList[i.val]'(by have := D.val.two_mul_semilength_eq_length; omega) =
            DyckStep.U).filter fun x ↦ x.val < k).card := by
  have hlen : D.val.toList.length = 2 * n := by
      rw [← D.val.two_mul_semilength_eq_length, D.property]
  set B := Finset.univ.filter fun i : Fin (2 * n) ↦ D.val.toList[i.val]'(by omega) = DyckStep.U
  have hof : D.val.toList = List.ofFn fun i : Fin (2 * n) ↦
      if i ∈ B then DyckStep.U else DyckStep.D := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_
    rw [List.getElem_ofFn]; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases DyckStep.dichotomy (D.val.toList[i]'hi₁) with hU | hD
    · simp [hU]
    · simp [hD]
  conv_lhs => rw [hof]; exact count_take_ofFn_U_eq_card B k

/-- **Explicit equivalence between bases of `catalanMatroid n` and Dyck words of semilength `n`**,
identifying a basis `B : Finset (Fin (2 * n))` with the unique Dyck word whose `U`-step positions
are `B`. -/
def catalanBasesEquivDyckWord (n : ℕ) :
    {B : Finset (Fin (2 * n)) // (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))} ≃
      {D : DyckWord // D.semilength = n} where
  toFun B :=
    let hpre := (catalanMatroid_isBase_iff_prefix n B.val).mp B.property
    let l : List DyckStep := List.ofFn fun i : Fin (2 * n) ↦
      if i ∈ B.val then DyckStep.U else DyckStep.D
    have hcntU : l.count DyckStep.U = n := by
      have h := count_take_ofFn_U_eq_card B.val (2 * n)
      rw [List.take_of_length_le (by simp), Finset.filter_true_of_mem fun x _ ↦ x.isLt, hpre.1] at h
      exact h
    ⟨⟨l, by
      have hsum := DyckWord.count_U_add_count_D_eq_length l
      have hlen : l.length = 2 * n := by simp [l]
      omega,
      fun k ↦ by
        have hsum := DyckWord.count_U_add_count_D_eq_length (l.take k)
        have hU : (l.take k).count DyckStep.U = (B.val.filter fun x ↦ x.val < k).card :=
          count_take_ofFn_U_eq_card B.val k
        by_cases hkle : k ≤ 2 * n
        · have hlen : (l.take k).length = k := by simp [l, hkle]
          have hk := hpre.2 k hkle; omega
        · have hlen : (l.take k).length = 2 * n := by simp [l]; omega
          have hk := hpre.2 (2 * n) le_rfl
          have hfilt : B.val.filter (fun x ↦ x.val < k) = B.val.filter (fun x ↦ x.val < 2 * n) := by
            ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
          rw [hfilt] at hU; omega⟩, hcntU⟩
  invFun D :=
    have hlen : D.val.toList.length = 2 * n := by
        rw [← D.val.two_mul_semilength_eq_length, D.property]
    let B : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦
      D.val.toList[i.val]'(by omega) = DyckStep.U
    ⟨B, (catalanMatroid_isBase_iff_prefix n B).mpr ⟨by
      have h := dyckWord_count_take_U_eq_card D (2 * n)
      rw [List.take_of_length_le (by omega)] at h
      rw [← Finset.filter_true_of_mem (s := B) (fun x _ ↦ x.isLt), ← h]; exact D.property,
      fun k hk ↦ by
        have h := dyckWord_count_take_U_eq_card D k
        have hsum := DyckWord.count_U_add_count_D_eq_length (D.val.toList.take k)
        have hlen' : (D.val.toList.take k).length = k := List.length_take_of_le (by omega)
        have hle := D.val.count_D_le_count_U k
        change k ≤ 2 * (B.filter fun x ↦ x.val < k).card; rw [← h]; omega⟩⟩
  left_inv B := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn]
    by_cases hi : i ∈ B.val <;> simp [hi]
  right_inv D := by
    have hlen : D.val.toList.length = 2 * n := by
        rw [← D.val.two_mul_semilength_eq_length, D.property]
    ext1; ext1
    refine List.ext_getElem (by simp [hlen]) fun i _ hi₂ ↦ ?_
    simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases DyckStep.dichotomy (D.val.toList[i]'hi₂) with hU | hD
    · simp [hU]
    · simp [hD]

/-- Canonical `Fintype` instance on finset bases of `catalanMatroid n`, transported from Dyck words
of semilength `n`. -/
instance instFintypeCatalanBases (n : ℕ) :
    Fintype {B : Finset (Fin (2 * n)) // (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))} :=
  Fintype.ofEquiv _ (catalanBasesEquivDyckWord n).symm

/-- Membership in `(catalanBasesEquivDyckWord n).symm D` holds iff the corresponding step is `U`. -/
@[simp, grind =]
theorem mem_catalanBasesEquivDyckWord_symm_iff {n : ℕ}
    (D : {D : DyckWord // D.semilength = n}) (i : Fin (2 * n)) :
    i ∈ ((catalanBasesEquivDyckWord n).symm D).val ↔
      D.val.toList[i.val]'(by have := D.val.two_mul_semilength_eq_length; omega) = DyckStep.U := by
  simp [catalanBasesEquivDyckWord]

/-- Step `i` of `catalanBasesEquivDyckWord n B` equals `DyckStep.U` iff `i ∈ B.1`. -/
@[simp, grind =]
theorem getElem_catalanBasesEquivDyckWord_eq_U_iff {n : ℕ}
    (B : {B : Finset (Fin (2 * n)) // (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))})
    (i : Fin (2 * n)) :
    (catalanBasesEquivDyckWord n B).val.toList[i.val]'(by
      have := (catalanBasesEquivDyckWord n B).val.two_mul_semilength_eq_length
      have := (catalanBasesEquivDyckWord n B).property; omega) = DyckStep.U ↔ i ∈ B.val := by
  have h := mem_catalanBasesEquivDyckWord_symm_iff (catalanBasesEquivDyckWord n B) i
  rwa [Equiv.symm_apply_apply (catalanBasesEquivDyckWord n) B, iff_comm] at h

/-- The number of bases of `catalanMatroid n` equals the `n`-th Catalan number `catalan n`. -/
theorem card_catalanBases_eq_catalan (n : ℕ) :
    Fintype.card {B : Finset (Fin (2 * n)) // (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))} =
      catalan n :=
  (Fintype.card_congr (catalanBasesEquivDyckWord n)).trans
    (DyckWord.card_dyckWord_semilength_eq_catalan n)

/-- Set-cardinality form: `{B : Set (Fin (2 * n)) | (catalanMatroid n).IsBase B}.ncard = catalan n`.
-/
theorem ncard_catalanBases_eq_catalan (n : ℕ) :
    {B : Set (Fin (2 * n)) | (catalanMatroid n).IsBase B}.ncard = catalan n := by
  classical
  let e : {B : Finset (Fin (2 * n)) // (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))} ≃
      {B : Set (Fin (2 * n)) // (catalanMatroid n).IsBase B} :=
    { toFun := fun B ↦ ⟨(B.val : Set (Fin (2 * n))), B.property⟩
      invFun := fun B ↦ ⟨(Set.toFinite B.val).toFinset, by simpa using B.property⟩
      left_inv := fun B ↦ Subtype.ext (by ext x; simp)
      right_inv := fun B ↦ Subtype.ext (by ext x; simp) }
  rw [← card_catalanBases_eq_catalan n, Fintype.card_congr e,
    Set.ncard_eq_toFinset_card' {B : Set (Fin (2 * n)) | (catalanMatroid n).IsBase B},
    Set.toFinset_card]; rfl

/-- For `n ≥ 1`, the first element `0` is a coloop of `catalanMatroid n`. -/
theorem catalanMatroid_isColoop_zero {n : ℕ} (hn : 0 < n) :
    (catalanMatroid n).IsColoop ⟨0, by omega⟩ := by
  rw [isColoop_iff_forall_mem_isBase]; intro B hB
  let Bf : Finset (Fin (2 * n)) := (Set.toFinite B).toFinset
  have hBf : (Bf : Set (Fin (2 * n))) = B := (Set.toFinite B).coe_toFinset
  have h1 := ((catalanMatroid_isBase_iff_staircase n Bf).mp (hBf.symm ▸ hB)).2 ⟨0, hn⟩
  change 0 + 1 ≤ (Bf.filter fun x ↦ x.val ≤ 2 * 0).card at h1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Bf.filter fun x ↦ x.val ≤ 2 * 0).card)
  have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by
    have := (Finset.mem_filter.mp hx).2; change x.val = 0; omega)
  exact hBf ▸ Finset.mem_coe.mpr (hx0 ▸ (Finset.mem_filter.mp hx).1)

/-- For `n ≥ 1`, the last element `2 * n - 1` (`Fin.rev 0`) is a loop of `catalanMatroid n`. -/
theorem catalanMatroid_isLoop_last {n : ℕ} (hn : 0 < n) :
    (catalanMatroid n).IsLoop ⟨2 * n - 1, by omega⟩ := by
  rw [← singleton_not_indep (mem_univ _), catalanMatroid_indep_iff,
    isPartialTransversal_singleton_iff]
  rintro ⟨i, hi⟩; rw [mem_catalanStaircase_iff] at hi; dsimp only at hi; omega

/-- **Self-duality of the Catalan matroid**: transporting `(catalanMatroid n)✶` along `Fin.revPerm`
recovers `catalanMatroid n`. -/
theorem catalanMatroid_dual_mapEquiv_rev (n : ℕ) :
    (catalanMatroid n)✶.mapEquiv Fin.revPerm = catalanMatroid n := by
  have hcompl_base : ∀ B : Finset (Fin (2 * n)),
      (catalanMatroid n).IsBase (B : Set (Fin (2 * n))) →
        (catalanMatroid n).IsBase ((Finset.univ \ B.image Fin.rev : Finset (Fin (2 * n))) :
          Set (Fin (2 * n))) := by
    intro B hB
    let D := catalanBasesEquivDyckWord n ⟨B, hB⟩
    let D' : {D : DyckWord // D.semilength = n} :=
      ⟨PaperLib.DyckWord.reflect D.val, by rw [PaperLib.DyckWord.semilength_reflect, D.property]⟩
    convert ((catalanBasesEquivDyckWord n).symm D').property using 2; ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
      mem_catalanBasesEquivDyckWord_symm_iff, D']
    have hlen : D.val.toList.length = 2 * n := by
        rw [← D.val.two_mul_semilength_eq_length, D.property]
    have hget : (PaperLib.DyckWord.reflect D.val).toList[i.val]'(by
        rw [PaperLib.DyckWord.toList_reflect, List.length_map, List.length_reverse, hlen]
        exact i.isLt) =
        PaperLib.DyckStep.flip (D.val.toList[(Fin.rev i).val]'(by omega)) := by
      simp only [PaperLib.DyckWord.toList_reflect, List.getElem_map, List.getElem_reverse]
      congr 2; simp only [Fin.val_rev, hlen]; omega
    have hsymm := fun j : Fin (2 * n) ↦ getElem_catalanBasesEquivDyckWord_eq_U_iff ⟨B, hB⟩ j
    rw [hget, PaperLib.DyckStep.flip_eq_U_iff]
    refine ⟨fun hnot ↦ (DyckStep.dichotomy _).resolve_left fun hU ↦
        hnot ⟨Fin.rev i, (hsymm (Fin.rev i)).mp hU, Fin.rev_rev i⟩,
      fun hD ⟨j, hjB, hji⟩ ↦ ?_⟩
    have hj : j = Fin.rev i := by rw [← hji, Fin.rev_rev]
    rw [hj, ← hsymm] at hjB; rw [hjB] at hD; exact absurd hD (by decide)
  refine ext_isBase (by simp) fun B _ ↦ ?_
  rw [mapEquiv_isBase_iff, dual_isBase_iff (subset_univ _), catalanMatroid_ground]
  let Bf : Finset (Fin (2 * n)) := (Set.toFinite B).toFinset
  have hBf : (Bf : Set (Fin (2 * n))) = B := (Set.toFinite B).coe_toFinset
  have hset : Set.univ \ (Fin.revPerm.symm '' B) =
      ((Finset.univ \ Bf.image Fin.rev : Finset (Fin (2 * n))) : Set (Fin (2 * n))) := by
    ext i; simp only [mem_sdiff, mem_univ, true_and, mem_image, Fin.revPerm_symm,
      Fin.revPerm_apply, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, ← hBf]
  rw [hset]
  refine ⟨fun h ↦ ?_, fun h ↦ hcompl_base Bf (hBf ▸ h)⟩
  have h2 := hcompl_base (Finset.univ \ Bf.image Fin.rev) h
  have hinv : Finset.univ \ (Finset.univ \ Bf.image Fin.rev).image Fin.rev = Bf := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hnot ↦ by_contra fun hiB ↦ hnot ⟨Fin.rev i, fun ⟨j, hjB, hji⟩ ↦ ?_,
      Fin.rev_rev i⟩, fun hiB ⟨j, hjnot, hji⟩ ↦ hjnot ⟨i, hiB, by rw [← hji, Fin.rev_rev]⟩⟩
    exact hiB ((show j = i by rw [← Fin.rev_rev j, hji, Fin.rev_rev]) ▸ hjB)
  rwa [hinv, hBf] at h2

/-- Bundled self-duality isomorphism `(catalanMatroid n)✶.Iso (catalanMatroid n)`. -/
def catalanMatroidDualIso (n : ℕ) : (catalanMatroid n)✶.Iso (catalanMatroid n) :=
  Iso.ofEquiv (catalanMatroid_dual_mapEquiv_rev n)

/-- The underlying map of `catalanMatroidDualIso n` acts as `Fin.rev` on elements. -/
theorem catalanMatroidDualIso_toEquiv_val (n : ℕ) (x : (catalanMatroid n)✶.E) :
    ((catalanMatroidDualIso n).toEquiv x : Fin (2 * n)) = Fin.rev x.val := rfl

/-- By self-duality, the Tutte polynomial of `catalanMatroid n` is symmetric in `x` and `y`. -/
theorem catalanMatroid_tuttePoly_swap (n : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (catalanMatroid n).tuttePoly =
      (catalanMatroid n).tuttePoly := by
  rw [← dual_tuttePoly, (catalanMatroidDualIso n).tuttePoly_eq]

/-! ### 4. Ardila's Bivariate Tutte Polynomial Theorem -/

private lemma card_filter_insert_erase_lt {n : ℕ} {B : Finset (Fin (2 * n))}
    {a b : Fin (2 * n)} (haB : a ∈ B) (hbB : b ∉ B) (k : ℕ) :
    ((insert b (B.erase a)).filter fun x ↦ x.val < k).card =
      (B.filter fun x ↦ x.val < k).card + (if b.val < k then 1 else 0) -
        (if a.val < k then 1 else 0) := by
  have h1 : (insert b (B.erase a)).filter (fun x ↦ x.val < k) =
      if b.val < k then insert b ((B.filter fun x ↦ x.val < k).erase a)
      else (B.filter fun x ↦ x.val < k).erase a := by
    split_ifs with hbk <;> ext x <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    · exact ⟨fun ⟨h, hxk⟩ ↦ h.elim Or.inl fun ⟨hxa, hxB⟩ ↦ Or.inr ⟨hxa, hxB, hxk⟩,
        fun h ↦ h.elim (fun hxb ↦ ⟨Or.inl hxb, hxb ▸ hbk⟩)
          fun ⟨hxa, hxB, hxk⟩ ↦ ⟨Or.inr ⟨hxa, hxB⟩, hxk⟩⟩
    · exact ⟨fun ⟨h, hxk⟩ ↦ h.elim (fun hxb ↦ (hbk (hxb ▸ hxk)).elim)
          fun ⟨hxa, hxB⟩ ↦ ⟨hxa, hxB, hxk⟩,
        fun ⟨hxa, hxB, hxk⟩ ↦ ⟨Or.inr ⟨hxa, hxB⟩, hxk⟩⟩
  have hbnot : b ∉ (B.filter fun x ↦ x.val < k).erase a :=
    fun h ↦ hbB (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
  rw [h1]
  split_ifs with hbk hak hak
  · have hamem : a ∈ B.filter fun x ↦ x.val < k := Finset.mem_filter.mpr ⟨haB, hak⟩
    rw [Finset.card_insert_of_notMem hbnot, Finset.card_erase_of_mem hamem]
    have := Finset.card_pos.mpr ⟨a, hamem⟩; omega
  · have hanot : a ∉ B.filter fun x ↦ x.val < k := fun h ↦ hak (Finset.mem_filter.mp h).2
    rw [Finset.card_insert_of_notMem hbnot, Finset.erase_eq_of_notMem hanot]; omega
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨haB, hak⟩)]; omega
  · have hanot : a ∉ B.filter fun x ↦ x.val < k := fun h ↦ hak (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hanot]; omega

private lemma catalanMatroid_isBase_insert_sdiff_of_lt {n : ℕ} {B : Finset (Fin (2 * n))}
    (hB : (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))) {a b : Fin (2 * n)}
    (ha : a ∈ B) (hb : b ∉ B) (hba : b < a) :
    (catalanMatroid n).IsBase (insert b ((B : Set (Fin (2 * n))) \ {a})) := by
  have hpre := (catalanMatroid_isBase_iff_prefix n B).mp hB
  rw [show insert b ((B : Set (Fin (2 * n))) \ {a}) =
      ((insert b (B.erase a) : Finset (Fin (2 * n))) : Set (Fin (2 * n))) by ext; simp,
    catalanMatroid_isBase_iff_prefix]
  refine ⟨by rw [Finset.card_insert_of_notMem fun h ↦ hb (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem ha]; have := Finset.card_pos.mpr ⟨a, ha⟩; omega, fun k hk ↦ ?_⟩
  rw [card_filter_insert_erase_lt ha hb k]
  have hkB := hpre.2 k hk; have hlt : b.val < a.val := Fin.lt_def.mp hba; split_ifs <;> omega

private lemma catalanMatroid_isBase_insert_sdiff_iff_of_lt {n : ℕ} {B : Finset (Fin (2 * n))}
    (hB : (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))) {a b : Fin (2 * n)}
    (ha : a ∈ B) (hb : b ∉ B) (hab : a < b) :
    (catalanMatroid n).IsBase (insert b ((B : Set (Fin (2 * n))) \ {a})) ↔
      ∀ k, a.val < k → k ≤ b.val → k + 2 ≤ 2 * (B.filter fun x ↦ x.val < k).card := by
  have hpre := (catalanMatroid_isBase_iff_prefix n B).mp hB
  rw [show insert b ((B : Set (Fin (2 * n))) \ {a}) =
      ((insert b (B.erase a) : Finset (Fin (2 * n))) : Set (Fin (2 * n))) by ext; simp,
    catalanMatroid_isBase_iff_prefix,
    and_iff_right (by rw [Finset.card_insert_of_notMem fun h ↦ hb (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem ha]; have := Finset.card_pos.mpr ⟨a, ha⟩; omega)]
  refine ⟨fun h k hk1 hk2 ↦ ?_, fun h k hk ↦ ?_⟩
  · have hkf := h k (by have := b.isLt; omega)
    rw [card_filter_insert_erase_lt ha hb k, ite_eq_right (not_lt.mpr hk2), ite_eq_left hk1] at hkf
    have hpos : 0 < (B.filter fun x ↦ x.val < k).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hk1⟩⟩; omega
  · rw [card_filter_insert_erase_lt ha hb k]; have hkB := hpre.2 k hk
    split_ifs with hbk hak hak
    · omega
    · omega
    · have := h k hak (le_of_not_gt hbk); omega
    · omega

/-- **Internal activity in `catalanMatroid n`**: for a Dyck word `D` of semilength `n` and its
corresponding basis `B`, an element `e : Fin (2 * n)` is internally active with respect to `B` iff
`e.val < D.1.firstPeakHeight`. -/
theorem catalanMatroid_isInternallyActive_iff {n : ℕ}
    (D : {D : DyckWord // D.semilength = n}) (e : Fin (2 * n)) :
    (catalanMatroid n).IsInternallyActive (((catalanBasesEquivDyckWord n).symm D).val :
        Set (Fin (2 * n))) e ↔ e.val < D.val.firstPeakHeight := by
  set B := ((catalanBasesEquivDyckWord n).symm D).val
  have hB : (catalanMatroid n).IsBase (B : Set (Fin (2 * n))) :=
    ((catalanBasesEquivDyckWord n).symm D).property
  have hlen : D.val.toList.length = 2 * n := by
      rw [← D.val.two_mul_semilength_eq_length, D.property]
  constructor
  · intro hact; have heB : e ∈ B := Finset.mem_coe.mp hact.1
    by_contra hge; push Not at hge
    have hD0 : D.val ≠ 0 := fun h0 ↦ by
      have : D.val.semilength = 0 := by rw [h0, DyckWord.semilength_zero]
      have := D.property; have := e.isLt; omega
    let f : Fin (2 * n) := ⟨D.val.firstPeakHeight, by
      have := D.val.firstPeakHeight_le_semilength; have := D.property; omega⟩
    have hfB : f ∉ B := by
      rw [mem_catalanBasesEquivDyckWord_symm_iff]; intro hU
      have hD : D.val.toList[f.val]'(by omega) = DyckStep.D :=
        DyckWord.getElem_firstPeakHeight_eq_D hD0
      rw [hU] at hD; exact absurd hD (by decide)
    have hfe : f < e := lt_of_le_of_ne (Fin.le_def.mpr hge) fun hEq ↦ hfB (hEq ▸ heB)
    exact hact.2 f (mem_univ f) hfe (catalanMatroid_isBase_insert_sdiff_of_lt hB heB hfB hfe)
  · intro he_lt
    have heB : e ∈ B := (mem_catalanBasesEquivDyckWord_symm_iff D e).mpr
      (DyckWord.getElem_eq_U_of_lt_firstPeakHeight D.val he_lt)
    refine ⟨Finset.mem_coe.mpr heB, fun f _ hfe hbase' ↦ ?_⟩
    have hfB : f ∈ B := (mem_catalanBasesEquivDyckWord_symm_iff D f).mpr
      (DyckWord.getElem_eq_U_of_lt_firstPeakHeight D.val (lt_trans (Fin.lt_def.mp hfe) he_lt))
    have heq := hbase'.eq_of_subset_isBase hB (insert_subset (Finset.mem_coe.mpr hfB) sdiff_subset)
    exact (heq.symm ▸ Finset.mem_coe.mpr heB :
      e ∈ insert f ((B : Set (Fin (2 * n))) \ {e})).elim hfe.ne' fun h2 ↦ h2.2 rfl

/-- The internal activity of the basis corresponding to `D` in `catalanMatroid n` equals
`D.1.firstPeakHeight`. -/
theorem catalanMatroid_internalActivity {n : ℕ}
    (D : {D : DyckWord // D.semilength = n}) :
    (catalanMatroid n).internalActivity (((catalanBasesEquivDyckWord n).symm D).val :
        Set (Fin (2 * n))) = D.val.firstPeakHeight := by
  rw [internalActivity_def,
    show {e : Fin (2 * n) | (catalanMatroid n).IsInternallyActive
      (((catalanBasesEquivDyckWord n).symm D).val : Set (Fin (2 * n))) e} =
      ((Finset.univ.filter fun e : Fin (2 * n) ↦ e.val < D.val.firstPeakHeight :
        Finset (Fin (2 * n))) : Set (Fin (2 * n))) by
      ext e; simp [catalanMatroid_isInternallyActive_iff], Set.ncard_coe_finset]
  have := D.val.firstPeakHeight_le_semilength; have :=
      D.property; exact card_fin_filter_lt (by omega)

/-- **External activity in `catalanMatroid n`**: for a Dyck word `D` of semilength `n` and its
corresponding basis `B`, an element `f : Fin (2 * n)` is externally active with respect to `B` iff
the Dyck path returns to height `0` after step `f` (at prefix length `f.val + 1`). -/
theorem catalanMatroid_isExternallyActive_iff {n : ℕ}
    (D : {D : DyckWord // D.semilength = n}) (f : Fin (2 * n)) :
    (catalanMatroid n).IsExternallyActive (((catalanBasesEquivDyckWord n).symm D).val :
        Set (Fin (2 * n))) f ↔
      (D.val.toList.take (f.val + 1)).count DyckStep.U =
        (D.val.toList.take (f.val + 1)).count DyckStep.D := by
  set B := ((catalanBasesEquivDyckWord n).symm D).val
  have hB : (catalanMatroid n).IsBase (B : Set (Fin (2 * n))) :=
    ((catalanBasesEquivDyckWord n).symm D).property
  have hlen : D.val.toList.length = 2 * n := by
      rw [← D.val.two_mul_semilength_eq_length, D.property]
  have hU_eq : ∀ m, (D.val.toList.take m).count DyckStep.U = (B.filter fun x ↦ x.val < m).card :=
    fun m ↦ dyckWord_count_take_U_eq_card D m
  have hstep : ∀ m : Fin (2 * n), (B.filter fun x ↦ x.val < m.val + 1).card =
      (B.filter fun x ↦ x.val < m.val).card + (if m ∈ B then 1 else 0) := by
    intro m; by_cases hm : m ∈ B
    · have heq : B.filter (fun x ↦ x.val < m.val + 1) =
          insert m (B.filter fun x ↦ x.val < m.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
        exact ⟨fun ⟨hxB, hxlt⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hxlt).elim
          (fun h ↦ Or.inr ⟨hxB, h⟩) Or.inl,
          fun h ↦ h.elim (fun h1 ↦ ⟨Fin.ext h1 ▸ hm, by omega⟩) fun ⟨hxB, h1⟩ ↦ ⟨hxB, by omega⟩⟩
      have hmnot : m ∉ B.filter fun x ↦ x.val < m.val :=
        fun h ↦ lt_irrefl m.val (Finset.mem_filter.mp h).2
      rw [heq, ite_eq_left hm, Finset.card_insert_of_notMem hmnot]
    · have heq : B.filter (fun x ↦ x.val < m.val + 1) = B.filter fun x ↦ x.val < m.val := by
        ext x; simp only [Finset.mem_filter]
        exact and_congr_right fun hx ↦ ⟨fun hlt ↦ by
          have : x.val ≠ m.val := fun hEq ↦ hm (Fin.ext hEq ▸ hx); omega, fun _ ↦ by omega⟩
      rw [heq, ite_eq_right hm, add_zero]
  constructor
  · intro hact; have hfB : f ∉ B := fun h ↦ hact.1.2 (Finset.mem_coe.mpr h)
    by_contra hne
    have hlt_c := lt_of_le_of_ne (D.val.count_D_le_count_U (f.val + 1)) (Ne.symm hne)
    have hsum_f := DyckWord.count_U_add_count_D_eq_length (D.val.toList.take (f.val + 1))
    rw [List.length_take_of_le (by omega)] at hsum_f
    have hst_f := hstep f; rw [ite_eq_right hfB, add_zero] at hst_f
    have h1 := hU_eq (f.val + 1)
    let S : Finset ℕ := (Finset.range (f.val + 1)).filter
      fun m ↦ 2 * (B.filter fun x ↦ x.val < m).card < m + 2
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos _, by rw [show B.filter (fun x ↦ x.val < 0) = ∅ by ext; simp]; simp⟩
    let e₀ := S.max' ⟨0, h0S⟩
    have he₀S : e₀ ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have he₀_le : e₀ ≤ f.val :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp he₀S).1)
    have he₀_cond : 2 * (B.filter fun x ↦ x.val < e₀).card < e₀ + 2 := (Finset.mem_filter.mp he₀S).2
    have he₀_lt : e₀ < f.val := lt_of_le_of_ne he₀_le fun hEq ↦ by rw [hEq] at he₀_cond; omega
    let e : Fin (2 * n) := ⟨e₀, by omega⟩
    have hnotS : ∀ k, e₀ < k → k ≤ f.val → k + 2 ≤ 2 * (B.filter fun x ↦ x.val < k).card := by
      intro k hk1 hk2
      have hk_not : k ∉ S := fun hkS ↦ (lt_of_le_of_lt (Finset.le_max' S k hkS) hk1).false
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hk_not
      exact hk_not (by omega)
    have heB : e ∈ B := by
      have hsucc := hnotS (e₀ + 1) (Nat.lt_succ_self e₀) (by omega); have hst := hstep e
      by_contra he_not; rw [ite_eq_right he_not, add_zero] at hst
      change (B.filter fun x ↦ x.val < e₀ + 1).card = (B.filter fun x ↦ x.val < e₀).card at hst
      omega
    exact hact.2 e (Finset.mem_coe.mpr heB) (Fin.lt_def.mpr he₀_lt)
      ((catalanMatroid_isBase_insert_sdiff_iff_of_lt hB heB hfB (Fin.lt_def.mpr he₀_lt)).mpr hnotS)
  · intro heq
    have hsum_f := DyckWord.count_U_add_count_D_eq_length (D.val.toList.take (f.val + 1))
    rw [List.length_take_of_le (by omega)] at hsum_f
    have hfB : f ∉ B := by
      intro hf_in; have hst := hstep f; rw [ite_eq_left hf_in] at hst
      have h1 := hU_eq (f.val + 1); have h2 := hU_eq f.val
      have hsum_p := DyckWord.count_U_add_count_D_eq_length (D.val.toList.take f.val)
      rw [List.length_take_of_le (by omega)] at hsum_p
      have hle_p := D.val.count_D_le_count_U f.val; omega
    refine ⟨⟨mem_univ f, fun h ↦ hfB (Finset.mem_coe.mp h)⟩, fun e heB hef hbase' ↦ ?_⟩
    have hkf := (catalanMatroid_isBase_insert_sdiff_iff_of_lt hB (Finset.mem_coe.mp heB) hfB hef).mp
      hbase' f.val (Fin.lt_def.mp hef) le_rfl
    have hst := hstep f; rw [ite_eq_right hfB, add_zero] at hst; have h1 := hU_eq (f.val + 1); omega

/-- The external activity of the basis corresponding to `D` in `catalanMatroid n` equals
`D.1.returnCount`. -/
theorem catalanMatroid_externalActivity {n : ℕ}
    (D : {D : DyckWord // D.semilength = n}) :
    (catalanMatroid n).externalActivity (((catalanBasesEquivDyckWord n).symm D).val :
        Set (Fin (2 * n))) = D.val.returnCount := by
  have hlen : D.val.toList.length = 2 * n := by
      rw [← D.val.two_mul_semilength_eq_length, D.property]
  rw [externalActivity_def, DyckWord.returnCount_def, hlen,
    show {f : Fin (2 * n) | (catalanMatroid n).IsExternallyActive
      (((catalanBasesEquivDyckWord n).symm D).val : Set (Fin (2 * n))) f} =
      ((Finset.univ.filter fun f : Fin (2 * n) ↦
          (D.val.toList.take (f.val + 1)).count DyckStep.U =
            (D.val.toList.take (f.val + 1)).count DyckStep.D : Finset (Fin (2 * n))) :
        Set (Fin (2 * n))) by ext f; simp [catalanMatroid_isExternallyActive_iff],
    Set.ncard_coe_finset]
  refine Finset.card_bij (fun f _ ↦ f.val + 1)
    (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, f.isLt⟩,
      (Finset.mem_filter.mp hf).2⟩) (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hk2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  exact ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa [Nat.sub_add_cancel hk1] using (Finset.mem_filter.mp hk).2⟩, by dsimp; omega⟩

/-- **Direct Finset formula for `firstPeakHeight`**: for any basis `B` of `catalanMatroid n`
corresponding to `D = catalanBasesEquivDyckWord n B`, `D.1.firstPeakHeight` equals the count of
elements `e ∈ B` such that every `f < e` also belongs to `B`. -/
theorem firstPeakHeight_catalanBasesEquivDyckWord {n : ℕ}
    (B : {B : Finset (Fin (2 * n)) // (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))}) :
    (catalanBasesEquivDyckWord n B).val.firstPeakHeight =
      (B.val.filter fun e ↦ ∀ f < e, f ∈ B.val).card := by
  set D := catalanBasesEquivDyckWord n B
  have hB : B = (catalanBasesEquivDyckWord n).symm D :=
    ((catalanBasesEquivDyckWord n).left_inv B).symm
  have hlen : D.val.toList.length = 2 * n := by
      rw [← D.val.two_mul_semilength_eq_length, D.property]
  rw [← catalanMatroid_internalActivity D, ← hB, internalActivity_def, ← Set.ncard_coe_finset]
  congr 1; ext e
  have h1 := catalanMatroid_isInternallyActive_iff D e; rw [← hB] at h1
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, h1,
    DyckWord.lt_firstPeakHeight_iff_forall_le_eq_U (by omega)]
  refine ⟨fun hall ↦ ⟨(getElem_catalanBasesEquivDyckWord_eq_U_iff B e).mp (hall e.val le_rfl),
      fun f hfe ↦ (getElem_catalanBasesEquivDyckWord_eq_U_iff B f).mp
        (hall f.val (Fin.lt_def.mp hfe).le)⟩, fun ⟨heB, hall⟩ j hj ↦ ?_⟩
  refine (getElem_catalanBasesEquivDyckWord_eq_U_iff B ⟨j, by omega⟩).mpr ?_
  rcases eq_or_lt_of_le hj with hEq | hlt
  · have hjeq : (⟨j, by omega⟩ : Fin (2 * n)) = e := Fin.ext hEq; rwa [hjeq]
  · exact hall ⟨j, by omega⟩ (Fin.lt_def.mpr hlt)

/-- **Direct Finset formula for `returnCount`**: for any basis `B` of `catalanMatroid n`
corresponding to `D = catalanBasesEquivDyckWord n B`, `D.1.returnCount` equals the number of
positive indices `j ∈ {1, ..., n}` with `#(B ∩ {0, ..., 2j - 1}) = j`. -/
theorem returnCount_catalanBasesEquivDyckWord {n : ℕ}
    (B : {B : Finset (Fin (2 * n)) // (catalanMatroid n).IsBase (B : Set (Fin (2 * n)))}) :
    (catalanBasesEquivDyckWord n B).val.returnCount =
      ((Finset.Icc 1 n).filter fun j ↦ (B.val.filter fun x ↦ x.val < 2 * j).card = j).card := by
  set D := catalanBasesEquivDyckWord n B
  have hB : B = (catalanBasesEquivDyckWord n).symm D :=
    ((catalanBasesEquivDyckWord n).left_inv B).symm
  rw [DyckWord.returnCount_eq_card_even, show D.val.semilength = n from D.property]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun ⟨_, hj2⟩ ↦ ?_
  have hlen : D.val.toList.length = 2 * n := by
      rw [← D.val.two_mul_semilength_eq_length, D.property]
  have hsum := DyckWord.count_U_add_count_D_eq_length (D.val.toList.take (2 * j))
  rw [List.length_take_of_le (by omega)] at hsum
  have hU := dyckWord_count_take_U_eq_card D (2 * j)
  have hBeq : Finset.univ.filter (fun i : Fin (2 * n) ↦
      D.val.toList[i.val]'(by omega) = DyckStep.U) = B.val := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mem_catalanBasesEquivDyckWord_symm_iff D i, ← hB]
  rw [hBeq] at hU
  change (D.val.toList.take (2 * j)).count DyckStep.U =
      (D.val.toList.take (2 * j)).count DyckStep.D ↔
    (B.val.filter fun x ↦ x.val < 2 * j).card = j; omega

/-- **Ardila's Bivariate Tutte Polynomial Theorem for the Catalan Matroid**: for every `n : ℕ`,
the Tutte polynomial of `catalanMatroid n` equals the sum over all Dyck words `D` of semilength `n`
of `X 0 ^ D.firstPeakHeight * X 1 ^ D.returnCount`. -/
theorem catalanMatroid_tuttePoly (n : ℕ) :
    (catalanMatroid n).tuttePoly =
      ∑ D : {D : DyckWord // D.semilength = n},
        MvPolynomial.X 0 ^ D.val.firstPeakHeight * MvPolynomial.X 1 ^ D.val.returnCount := by
  rw [(catalanMatroid n).tuttePoly_eq_sum_activities]
  refine Fintype.sum_equiv (catalanBasesEquivDyckWord n) _ _ fun B ↦ ?_
  have hcoe : (B.val : Set (Fin (2 * n))) =
      (((catalanBasesEquivDyckWord n).symm (catalanBasesEquivDyckWord n B)).val :
        Set (Fin (2 * n))) := by rw [Equiv.symm_apply_apply (catalanBasesEquivDyckWord n) B]
  rw [hcoe, catalanMatroid_internalActivity, catalanMatroid_externalActivity]

/-- Evaluation of `(catalanMatroid n).tuttePoly` over any commutative ring `R`. -/
theorem catalanMatroid_aeval_tuttePoly {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    MvPolynomial.aeval ![x, y] (catalanMatroid n).tuttePoly =
      ∑ D : {D : DyckWord // D.semilength =
          n}, x ^ D.val.firstPeakHeight * y ^ D.val.returnCount := by
  rw [catalanMatroid_tuttePoly, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Integer evaluation of `(catalanMatroid n).tuttePoly` via `MvPolynomial.eval`. -/
theorem catalanMatroid_eval_tuttePoly (n : ℕ) (x y : ℤ) :
    MvPolynomial.eval ![x, y] (catalanMatroid n).tuttePoly =
      ∑ D : {D : DyckWord // D.semilength =
          n}, x ^ D.val.firstPeakHeight * y ^ D.val.returnCount := by
  rw [catalanMatroid_tuttePoly, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

end Matroid

end
