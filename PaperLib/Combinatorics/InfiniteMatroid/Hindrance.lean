module

public import PaperLib.Combinatorics.InfiniteMatroid.Wave
public import PaperLib.Combinatorics.InfiniteMatroid.WaveReduction
public import Mathlib.Combinatorics.Matroid.Rank.Cardinal

import PaperLib.Combinatorics.InfiniteMatroid.CantorBernstein
import PaperLib.Combinatorics.InfiniteMatroid.CountableIntersection
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Matroid Intersection Hindrances and the Wasteful Hindrance Conjecture

This module develops Aharoni–Ziv wave sets (`Matroid.IsWaveSet`), matroid-intersection hindrances
(`Matroid.IsHindrance`, `Matroid.IsHindered`), their structural correspondence with
Bowler–Carmesin waves (`Matroid.IsWave`) and Aharoni's wave condition
(`Matroid.HasWaveCondition`), and the finitary wasteful matroid-intersection hindrance conjecture
(`Matroid.WastefulHindranceConjecture`) under standard Lean axioms.

Given matroids `M` and `N` on a type `α`, an `(M, N)`-wave set (Aharoni and Ziv, *J. London Math.
Soc.* (2) 58 (1998), Definition 3.2) is an `M`-independent set `I` that is also independent in the
contraction `N.contractTo (M.closure I) := N ／ (N.E \ M.closure I)`. Such a set `I` is an
`(M, N)`-hindrance if it fails to span `N.contractTo (M.closure I)`, and the pair `(M, N)` is
hindered if it admits an `(M, N)`-hindrance.

We establish monotonicity of independence in `Matroid.contractTo`, prove that `M`-closures of
`(M, N)`-waves are again `(M, N)`-waves when `M.E = N.E` (so `M.maxWave N` is a flat of `M`), and
construct the exact dictionary between `(M, N)`-waves that are flats of `M` and `(M, N)`-wave
sets. We prove that `M.HasStrongWaveCondition N` unconditionally precludes hindrances, that
failure of `M.HasWaveCondition N` unconditionally produces a hindrance spanning `M.maxWave N`,
that `M.IsHindered N ↔ ¬ M.HasWaveCondition N` whenever `[M.RankFinite]` and `M.E = N.E`, and that
for finitary or cofinitary matroids Cantor–Bernstein characterizes `M.HasWaveCondition N` by the
replaceability of every wave set by a non-hindering wave set with the same `M`-closure. Finally,
we formulate `Matroid.WastefulHindranceConjecture` and prove it unconditionally on all finite
carriers as well as for finite-contraction rank inequalities across countable finitary and mixed
cofinitary-finitary matroids, complemented by an infinite-rank finitary separation witness.

## Main declarations

- `Matroid.Indep.contractTo_of_subset`, `Matroid.IsWave.closure`, `Matroid.maxWave_isFlat`:
  monotonicity of `contractTo` independence and `M`-closure stability of `(M, N)`-waves.
- `Matroid.IsWaveSet`: Aharoni–Ziv `(M, N)`-wave sets, with `Matroid.IsWaveSet.isWave`,
  `Matroid.IsWave.isWaveSet_of_isBase`, and `Matroid.isWave_and_isFlat_iff_exists_isWaveSet`.
- `Matroid.IsHindrance`, `Matroid.IsHindered`: `(M, N)`-hindrances and hindered matroid pairs,
  with `Matroid.HasStrongWaveCondition.not_isHindered`,
  `Matroid.isHindered_of_not_hasWaveCondition`,
  `Matroid.isHindered_iff_not_hasWaveCondition_of_rankFinite`, and
  `Matroid.hasWaveCondition_iff_forall_isWaveSet_exists_not_isHindrance`.
- `Matroid.WastefulHindranceConjectureFor`, `Matroid.WastefulHindranceConjecture`: the finitary
  wasteful matroid-intersection hindrance conjecture (Joó, 2025).
- `Matroid.wastefulHindranceConjectureFor_of_finite`,
  `Matroid.HasIntersectionProperty.isHindered_of_cRank_lt`,
  `Matroid.isHindered_of_contract_cRank_lt_of_countable_finitary_of_finite`,
  `Matroid.exists_finitary_common_isBase_and_isHindered`: unconditional special cases and
  infinite-rank separation under standard Lean axioms.

## References

* Attila Joó, *Hindrance from a wasteful partial linkage*, arXiv:2410.19583 (2024) (source
  licensed under CC BY 4.0).
-/

public section

universe u

open Set Cardinal

namespace Matroid

/-! ### Closure stability of waves and Aharoni–Ziv wave sets -/

section WaveSets

variable {α : Type*} {M N : Matroid α} {X Y W I B : Set α}

/-- Independence in `M.contractTo X` is monotone in the target set `X`: enlarging `X` to `Y`
contracts fewer elements outside `X`, preserving independence of `I`. -/
theorem Indep.contractTo_of_subset (h : (M.contractTo X).Indep I) (hXY : X ⊆ Y) :
    (M.contractTo Y).Indep I := by
  rw [← contractTo_contract_sdiff hXY] at h
  exact h.of_contract

/-- When `M.E = N.E`, the `M`-closure of any `(M, N)`-wave `W` is again an `(M, N)`-wave,
witnessed by the same `(M ↾ W)`-base. -/
theorem IsWave.closure (hE : M.E = N.E) (hW : M.IsWave N W) : M.IsWave N (M.closure W) := by
  obtain ⟨B, hBM, hBN⟩ := hW.exists_isBase_indep
  have hB : M.IsBasis B W := (isBase_restrict_iff hW.subset_ground_left).1 hBM
  refine ⟨M.closure_subset_ground W, hE ▸ M.closure_subset_ground W, B, ?_, ?_⟩
  · exact (isBase_restrict_iff (M.closure_subset_ground W)).2 hB.isBasis_closure_right
  · exact hBN.contractTo_of_subset (M.subset_closure W hW.subset_ground_left)

/-- When `M.E = N.E`, the maximum `(M, N)`-wave `M.maxWave N` is a flat of `M`. -/
theorem maxWave_isFlat (hE : M.E = N.E) : M.IsFlat (M.maxWave N) := by
  rw [isFlat_iff_closure_eq]
  exact Subset.antisymm ((M.maxWave_isWave N).closure hE).subset_maxWave
    (M.subset_closure (M.maxWave N) (M.maxWave_subset_ground_left N))

/-- When `M.E = N.E`, `M.closure (M.maxWave N)` equals `M.maxWave N`. -/
theorem closure_maxWave (hE : M.E = N.E) : M.closure (M.maxWave N) = M.maxWave N :=
  (maxWave_isFlat hE).closure

/-- An **Aharoni–Ziv `(M, N)`-wave set** (Aharoni and Ziv, 1998, Definition 3.2) is an
`M`-independent set `I` that is independent in `N.contractTo (M.closure I)`. -/
def IsWaveSet (M N : Matroid α) (I : Set α) : Prop :=
  M.Indep I ∧ (N.contractTo (M.closure I)).Indep I

/-- Definitional expansion of `Matroid.IsWaveSet`. -/
lemma isWaveSet_def (M N : Matroid α) (I : Set α) :
    M.IsWaveSet N I ↔ M.Indep I ∧ (N.contractTo (M.closure I)).Indep I := Iff.rfl

/-- Simp characterization of `Matroid.IsWaveSet`. -/
@[simp, grind =] theorem isWaveSet_iff :
    M.IsWaveSet N I ↔ M.Indep I ∧ (N.contractTo (M.closure I)).Indep I := Iff.rfl

/-- Every `(M, N)`-wave set is independent in `M`. -/
theorem IsWaveSet.indep_left (h : M.IsWaveSet N I) : M.Indep I := h.1

/-- Every `(M, N)`-wave set `I` is independent in `N.contractTo (M.closure I)`. -/
theorem IsWaveSet.indep_contractTo_closure (h : M.IsWaveSet N I) :
    (N.contractTo (M.closure I)).Indep I := h.2

/-- Every `(M, N)`-wave set is independent in `N`. -/
theorem IsWaveSet.indep_right (h : M.IsWaveSet N I) : N.Indep I :=
  h.2.of_contractTo

/-- Every `(M, N)`-wave set is contained in `M.E`. -/
theorem IsWaveSet.subset_ground_left (h : M.IsWaveSet N I) : I ⊆ M.E :=
  h.1.subset_ground

/-- Every `(M, N)`-wave set is contained in `N.E`. -/
theorem IsWaveSet.subset_ground_right (h : M.IsWaveSet N I) : I ⊆ N.E :=
  h.indep_right.subset_ground

/-- Every `(M, N)`-wave set `I` is a base of `M ↾ M.closure I`. -/
theorem IsWaveSet.isBase_restrict_closure (h : M.IsWaveSet N I) :
    (M ↾ M.closure I).IsBase I :=
  (isBase_restrict_iff (M.closure_subset_ground I)).2 h.1.isBasis_closure

/-- The empty set is an `(M, N)`-wave set for any matroids `M` and `N`. -/
theorem isWaveSet_empty (M N : Matroid α) : M.IsWaveSet N ∅ :=
  ⟨M.empty_indep, empty_indep _⟩

/-- When `M.E = N.E`, the `M`-closure of any `(M, N)`-wave set `I` is an `(M, N)`-wave. -/
theorem IsWaveSet.isWave (hE : M.E = N.E) (hI : M.IsWaveSet N I) : M.IsWave N (M.closure I) :=
  ⟨M.closure_subset_ground I, hE ▸ M.closure_subset_ground I, I,
    hI.isBase_restrict_closure, hI.indep_contractTo_closure⟩

/-- Any `(N.contractTo W)`-independent base `B` of `M ↾ W` for an `(M, N)`-wave `W` is an
`(M, N)`-wave set with `M.closure B = M.closure W`. -/
theorem IsWave.isWaveSet_of_isBase (hW : M.IsWave N W) (hBM : (M ↾ W).IsBase B)
    (hBN : (N.contractTo W).Indep B) : M.IsWaveSet N B := by
  have hB : M.IsBasis B W := (isBase_restrict_iff hW.subset_ground_left).1 hBM
  refine ⟨hB.indep, ?_⟩
  rw [hB.closure_eq_closure]
  exact hBN.contractTo_of_subset (M.subset_closure W hW.subset_ground_left)

/-- Every `(M, N)`-wave `W` contains an `(M, N)`-wave set `I ⊆ W` with
`M.closure I = M.closure W`. -/
theorem IsWave.exists_isWaveSet_closure_eq (hW : M.IsWave N W) :
    ∃ I, M.IsWaveSet N I ∧ I ⊆ W ∧ M.closure I = M.closure W := by
  obtain ⟨B, hBM, hBN⟩ := hW.exists_isBase_indep
  have hB : M.IsBasis B W := (isBase_restrict_iff hW.subset_ground_left).1 hBM
  exact ⟨B, hW.isWaveSet_of_isBase hBM hBN, hB.subset, hB.closure_eq_closure⟩

/-- When `M.E = N.E`, a subset `W` is an `(M, N)`-wave and a flat of `M` if and only if
`W = M.closure I` for some `(M, N)`-wave set `I`. -/
theorem isWave_and_isFlat_iff_exists_isWaveSet (hE : M.E = N.E) :
    (M.IsWave N W ∧ M.IsFlat W) ↔ ∃ I, M.IsWaveSet N I ∧ M.closure I = W := by
  refine ⟨fun ⟨hW, hfl⟩ ↦ ?_, fun ⟨I, hI, hW⟩ ↦ hW ▸ ⟨hI.isWave hE, M.isFlat_closure I⟩⟩
  obtain ⟨I, hI, -, heq⟩ := hW.exists_isWaveSet_closure_eq
  exact ⟨I, hI, heq.trans hfl.closure⟩

/-- When `M.E = N.E`, the maximum wave `M.maxWave N` is the `M`-closure of an `(M, N)`-wave
set. -/
theorem exists_isWaveSet_closure_eq_maxWave (hE : M.E = N.E) :
    ∃ I, M.IsWaveSet N I ∧ M.closure I = M.maxWave N :=
  (isWave_and_isFlat_iff_exists_isWaveSet hE).1 ⟨M.maxWave_isWave N, maxWave_isFlat hE⟩

end WaveSets

/-! ### Matroid hindrances and wave conditions -/

section Hindrances

variable {α : Type*} {M N : Matroid α} {I : Set α}

/-- An **`(M, N)`-hindrance** (Aharoni and Ziv, 1998, Definition 3.2) is an `(M, N)`-wave set `I`
that does not span `N.contractTo (M.closure I)`. -/
def IsHindrance (M N : Matroid α) (I : Set α) : Prop :=
  M.IsWaveSet N I ∧ ¬ (N.contractTo (M.closure I)).Spanning I

/-- Definitional expansion of `Matroid.IsHindrance`. -/
lemma isHindrance_def (M N : Matroid α) (I : Set α) :
    M.IsHindrance N I ↔ M.IsWaveSet N I ∧ ¬ (N.contractTo (M.closure I)).Spanning I := Iff.rfl

/-- Simp characterization of `Matroid.IsHindrance`. -/
@[simp, grind =] theorem isHindrance_iff :
    M.IsHindrance N I ↔ M.IsWaveSet N I ∧ ¬ (N.contractTo (M.closure I)).Spanning I := Iff.rfl

/-- Every `(M, N)`-hindrance is an `(M, N)`-wave set. -/
theorem IsHindrance.isWaveSet (h : M.IsHindrance N I) : M.IsWaveSet N I := h.1

/-- An `(M, N)`-hindrance `I` does not span `N.contractTo (M.closure I)`. -/
theorem IsHindrance.not_spanning (h : M.IsHindrance N I) :
    ¬ (N.contractTo (M.closure I)).Spanning I := h.2

/-- Every `(M, N)`-hindrance is independent in `M`. -/
theorem IsHindrance.indep_left (h : M.IsHindrance N I) : M.Indep I := h.1.indep_left

/-- Every `(M, N)`-hindrance `I` is independent in `N.contractTo (M.closure I)`. -/
theorem IsHindrance.indep_contractTo_closure (h : M.IsHindrance N I) :
    (N.contractTo (M.closure I)).Indep I := h.1.indep_contractTo_closure

/-- Every `(M, N)`-hindrance is independent in `N`. -/
theorem IsHindrance.indep_right (h : M.IsHindrance N I) : N.Indep I := h.1.indep_right

/-- An `(M, N)`-hindrance `I` is not a base of `N.contractTo (M.closure I)`. -/
theorem IsHindrance.not_isBase_contractTo_closure (h : M.IsHindrance N I) :
    ¬ (N.contractTo (M.closure I)).IsBase I :=
  fun hB ↦ h.not_spanning hB.spanning

/-- A set `I` is an `(M, N)`-hindrance if and only if `I` is an `(M, N)`-wave set that is not a
base of `N.contractTo (M.closure I)`. -/
theorem isHindrance_iff_not_isBase :
    M.IsHindrance N I ↔ M.IsWaveSet N I ∧ ¬ (N.contractTo (M.closure I)).IsBase I := by
  rw [isHindrance_def]
  refine and_congr_right fun hI ↦ not_congr ?_
  exact ⟨fun hsp ↦ hI.indep_contractTo_closure.isBase_of_spanning hsp, IsBase.spanning⟩

/-- The empty set is an `(M, N)`-hindrance if and only if `∅` fails to span
`N.contractTo M.loops`. -/
theorem isHindrance_empty_iff : M.IsHindrance N ∅ ↔ ¬ (N.contractTo M.loops).Spanning ∅ := by
  rw [isHindrance_def, and_iff_right (isWaveSet_empty M N), loops]

/-- The ordered matroid pair `(M, N)` is **hindered** if there exists an `(M, N)`-hindrance. -/
def IsHindered (M N : Matroid α) : Prop :=
  ∃ I : Set α, M.IsHindrance N I

/-- Definitional expansion of `Matroid.IsHindered`. -/
lemma isHindered_def (M N : Matroid α) : M.IsHindered N ↔ ∃ I : Set α, M.IsHindrance N I :=
  Iff.rfl

/-- Characterization of `Matroid.IsHindered`. -/
theorem isHindered_iff : M.IsHindered N ↔ ∃ I : Set α, M.IsHindrance N I :=
  Iff.rfl

/-- Any `(M, N)`-hindrance witnesses `M.IsHindered N`. -/
theorem IsHindrance.isHindered (h : M.IsHindrance N I) : M.IsHindered N := ⟨I, h⟩

/-- `(M, N)` is unhindered if and only if every `(M, N)`-wave set `I` is a base of
`N.contractTo (M.closure I)`. -/
theorem not_isHindered_iff_forall_isWaveSet_isBase :
    ¬ M.IsHindered N ↔
      ∀ ⦃I : Set α⦄, M.IsWaveSet N I → (N.contractTo (M.closure I)).IsBase I := by
  simp_rw [isHindered_def, isHindrance_iff_not_isBase]
  push Not
  rfl

/-- Under the strong wave condition `M.HasStrongWaveCondition N`, `(M, N)` is never hindered. -/
theorem HasStrongWaveCondition.not_isHindered (h : M.HasStrongWaveCondition N) :
    ¬ M.IsHindered N := by
  rw [not_isHindered_iff_forall_isWaveSet_isBase]
  intro I hI
  have htriv : M.IsTrivialWave N (M.closure I) :=
    h.isTrivialWave_of_isWave (hI.isWave h.ground_eq)
  have hI_emp : I = ∅ := hI.indep_left.eq_empty_of_subset_loops
    ((M.subset_closure I hI.subset_ground_left).trans htriv.subset_loops)
  subst hI_emp
  have hLN : M.loops ⊆ N.E := M.loops_subset_ground.trans_eq h.ground_eq
  have hco : N.Coindep M.loops := h.hasWaveCondition.coindep_loops
  have hsp : (N.contractTo M.loops).Spanning ∅ := by
    rw [contractTo_spanning_iff_dual_restrict_indep hLN (empty_subset _), sdiff_empty,
      restrict_indep_iff]
    exact ⟨hco.indep, Subset.rfl⟩
  rw [show M.closure ∅ = M.loops from rfl]
  exact (empty_indep _).isBase_of_spanning hsp

/-- **Hindrance from failure of Aharoni's wave condition**: for arbitrary matroids `M` and `N` on
a common ground set `M.E = N.E`, if `¬ M.HasWaveCondition N` holds, then `(M, N)` is hindered
(witnessed by a basis of `M.maxWave N`). -/
theorem isHindered_of_not_hasWaveCondition (hE : M.E = N.E) (h : ¬ M.HasWaveCondition N) :
    M.IsHindered N := by
  obtain ⟨I, hI, hcl⟩ := exists_isWaveSet_closure_eq_maxWave hE
  refine ⟨I, isHindrance_iff_not_isBase.2 ⟨hI, fun hB ↦ h ?_⟩⟩
  rw [hasWaveCondition_iff_maxWave]
  refine ⟨hE, I, ?_, ?_⟩
  · rwa [← hcl]
  · rw [← hcl]
    exact hI.isBase_restrict_closure.indep

/-- Contrapositive of `Matroid.isHindered_of_not_hasWaveCondition`: if `M.E = N.E` and `(M, N)` is
unhindered, then `M.HasWaveCondition N` holds. -/
theorem hasWaveCondition_of_not_isHindered (hE : M.E = N.E) (h : ¬ M.IsHindered N) :
    M.HasWaveCondition N := by
  by_contra hcond
  exact h (isHindered_of_not_hasWaveCondition hE hcond)

/-- When `M` has finite rank, any `(M, N)`-hindrance refutes `M.HasWaveCondition N`. -/
theorem IsHindered.not_hasWaveCondition_of_rankFinite [M.RankFinite] (h : M.IsHindered N) :
    ¬ M.HasWaveCondition N := by
  rcases h with ⟨I, hI⟩
  intro hcond
  have hW : M.IsWave N (M.closure I) := hI.isWaveSet.isWave hcond.ground_eq
  obtain ⟨B, hBN, hBM⟩ := hcond.exists_isBase_indep hW
  have hIfin : I.Finite := hI.indep_left.finite
  have hIbase : (M ↾ M.closure I).IsBase I := hI.isWaveSet.isBase_restrict_closure
  have hcard_le : #B ≤ #I := by
    rw [hIbase.cardinalMk_eq_cRank]
    exact hBM.cardinalMk_le_cRank
  have hBfin : B.Finite :=
    mk_lt_aleph0_iff.1 (hcard_le.trans_lt (mk_lt_aleph0_iff.2 hIfin))
  have _ : (N.contractTo (M.closure I)).RankFinite := hBN.rankFinite_of_finite hBfin
  have hcrank_le : (N.contractTo (M.closure I)).cRank ≤ #I := by
    rwa [← hBN.cardinalMk_eq_cRank]
  exact hI.not_isBase_contractTo_closure
    (hI.indep_contractTo_closure.isBase_of_cRank_le hcrank_le)

/-- **Finite-rank wave-hindrance equivalence**: when `M` has finite rank and `M.E = N.E`, `(M, N)`
is hindered if and only if `M.HasWaveCondition N` fails. -/
theorem isHindered_iff_not_hasWaveCondition_of_rankFinite [M.RankFinite] (hE : M.E = N.E) :
    M.IsHindered N ↔ ¬ M.HasWaveCondition N :=
  ⟨IsHindered.not_hasWaveCondition_of_rankFinite, isHindered_of_not_hasWaveCondition hE⟩

/-- When `M` has finite rank and `M.E = N.E`, if `(M, N)` is hindered then `N` admits no
`M`-independent base. -/
theorem IsHindered.not_exists_isBase_indep_of_rankFinite [M.RankFinite] (hE : M.E = N.E)
    (h : M.IsHindered N) : ¬ ∃ B, N.IsBase B ∧ M.Indep B :=
  fun hex ↦ h.not_hasWaveCondition_of_rankFinite (hasWaveCondition_of_exists_isBase_indep hE hex)

/-- Under `M.HasIntersectionProperty N` with `[M.RankFinite]`, `N` admits an `M`-independent base
if and only if `(M, N)` is not hindered. -/
theorem HasIntersectionProperty.exists_isBase_indep_iff_not_isHindered
    [M.RankFinite] (h : M.HasIntersectionProperty N) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ ¬ M.IsHindered N := by
  rw [h.exists_isBase_indep_iff_hasWaveCondition,
    isHindered_iff_not_hasWaveCondition_of_rankFinite h.ground_eq, Classical.not_not]

/-- For finite matroids `M` and `N` on a common ground set `M.E = N.E`, `N` admits an
`M`-independent base if and only if `(M, N)` is not hindered. -/
theorem exists_isBase_indep_iff_not_isHindered_of_finite [M.Finite] (hE : M.E = N.E) :
    (∃ B, N.IsBase B ∧ M.Indep B) ↔ ¬ M.IsHindered N := by
  have _ : N.Finite := ⟨hE ▸ M.ground_finite⟩
  exact (HasIntersectionProperty.of_countable_finitary hE
    M.ground_finite.countable).exists_isBase_indep_iff_not_isHindered

/-- **Cantor–Bernstein wave-set characterization of `HasWaveCondition`**: when `M` and `N` are
each finitary or cofinitary on a common ground set `M.E = N.E`, `M.HasWaveCondition N` holds if
and only if for every `(M, N)`-wave set `I`, there exists a non-hindering `(M, N)`-wave set `B`
having the same `M`-closure `M.closure B = M.closure I`. -/
theorem hasWaveCondition_iff_forall_isWaveSet_exists_not_isHindrance
    (hM : M.Finitary ∨ M.Cofinitary) (hN : N.Finitary ∨ N.Cofinitary) (hE : M.E = N.E) :
    M.HasWaveCondition N ↔
      ∀ ⦃I : Set α⦄, M.IsWaveSet N I →
        ∃ B, M.closure B = M.closure I ∧ M.IsWaveSet N B ∧ ¬ M.IsHindrance N B := by
  refine ⟨fun hcond I hI ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨B, hBM, hBN⟩ := hcond.exists_common_isBase_of_isWave hM hN (hI.isWave hE)
    have hBasis : M.IsBasis B (M.closure I) :=
      (isBase_restrict_iff (M.closure_subset_ground I)).1 hBM
    have hcl : M.closure B = M.closure I := by
      rw [hBasis.closure_eq_closure, M.closure_closure]
    have hBW : M.IsWaveSet N B := ⟨hBasis.indep, hcl ▸ hBN.indep⟩
    exact ⟨B, hcl, hBW, fun hHind ↦ hHind.not_isBase_contractTo_closure (hcl ▸ hBN)⟩
  · obtain ⟨I, hI, hclI⟩ := exists_isWaveSet_closure_eq_maxWave hE
    obtain ⟨B, hclB, hBW, hnotH⟩ := h hI
    have hclM : M.closure B = M.maxWave N := hclB.trans hclI
    have hBN : (N.contractTo (M.maxWave N)).IsBase B := by
      rw [← hclM]
      exact hBW.indep_contractTo_closure.isBase_of_spanning
        (Classical.not_not.1 fun hns ↦ hnotH ⟨hBW, hns⟩)
    rw [hasWaveCondition_iff_maxWave]
    refine ⟨hE, B, hBN, ?_⟩
    rw [← hclM]
    exact hBW.isBase_restrict_closure.indep

end Hindrances

/-! ### The wasteful matroid-intersection hindrance conjecture and unconditional cases -/

section WastefulHindrance

/-- **Finitary Wasteful Matroid-Intersection Hindrance Conjecture on carrier `α`** (Joó, 2025):
for any finitary matroids `M` and `N` on a common ground set `M.E = N.E`, if there exists a common
independent set `I` with `(M ／ I).cRank < (N ／ I).cRank`, then `(M, N)` is hindered. -/
def WastefulHindranceConjectureFor (α : Type u) : Prop :=
  ∀ (M N : Matroid α) [M.Finitary] [N.Finitary], M.E = N.E →
    (∃ I : Set α, M.Indep I ∧ N.Indep I ∧ (M ／ I).cRank < (N ／ I).cRank) → M.IsHindered N

/-- Definitional expansion of `Matroid.WastefulHindranceConjectureFor`. -/
lemma wastefulHindranceConjectureFor_def (α : Type u) :
    WastefulHindranceConjectureFor α ↔
      ∀ (M N : Matroid α) [M.Finitary] [N.Finitary], M.E = N.E →
        (∃ I : Set α, M.Indep I ∧ N.Indep I ∧ (M ／ I).cRank < (N ／ I).cRank) →
          M.IsHindered N :=
  Iff.rfl

/-- Characterization of `Matroid.WastefulHindranceConjectureFor`. -/
theorem wastefulHindranceConjectureFor_iff (α : Type u) :
    WastefulHindranceConjectureFor α ↔
      ∀ (M N : Matroid α) [M.Finitary] [N.Finitary], M.E = N.E →
        (∃ I : Set α, M.Indep I ∧ N.Indep I ∧ (M ／ I).cRank < (N ／ I).cRank) →
          M.IsHindered N :=
  Iff.rfl

/-- **Global Finitary Wasteful Matroid-Intersection Hindrance Conjecture** in universe `u`. -/
def WastefulHindranceConjecture : Prop :=
  ∀ α : Type u, WastefulHindranceConjectureFor α

/-- Definitional expansion of `Matroid.WastefulHindranceConjecture`. -/
lemma wastefulHindranceConjecture_def :
    WastefulHindranceConjecture.{u} ↔ ∀ α : Type u, WastefulHindranceConjectureFor α := Iff.rfl

/-- Characterization of `Matroid.WastefulHindranceConjecture`. -/
theorem wastefulHindranceConjecture_iff :
    WastefulHindranceConjecture.{u} ↔
      ∀ (α : Type u) (M N : Matroid α) [M.Finitary] [N.Finitary], M.E = N.E →
        (∃ I : Set α, M.Indep I ∧ N.Indep I ∧ (M ／ I).cRank < (N ／ I).cRank) →
          M.IsHindered N :=
  Iff.rfl

/-- Adding a finite cardinal `m < ℵ₀` on the left strictly preserves cardinal `<`. -/
private lemma cardinal_add_lt_add_left_of_lt_aleph0 {m a b : Cardinal.{u}} (hm : m < ℵ₀)
    (hab : a < b) : m + a < m + b := by
  by_cases hb : b < ℵ₀
  · have ha : a < ℵ₀ := hab.trans hb
    lift m to ℕ using hm
    lift a to ℕ using ha
    lift b to ℕ using hb
    norm_cast at hab ⊢
    omega
  · push Not at hb
    rw [Cardinal.add_eq_right hb (hm.le.trans hb)]
    by_cases ha : a < ℵ₀
    · exact (Cardinal.add_lt_aleph0 hm ha).trans_le hb
    · push Not at ha
      rwa [Cardinal.add_eq_right ha (hm.le.trans ha)]

/-- For any finitary matroid `M` and `M`-independent set `I`, `#I + (M ／ I).cRank = M.cRank`. -/
theorem cRank_add_contract_cRank {α : Type*} {M : Matroid α} [M.Finitary] {I : Set α}
    (hI : M.Indep I) : #I + (M ／ I).cRank = M.cRank := by
  obtain ⟨B, hB⟩ := (M ／ I).exists_isBase
  have hI_restr : (M ↾ I).IsBase I := (isBase_restrict_iff hI.subset_ground).2 hI.isBasis_self
  have hIB : M.IsBase (I ∪ B) := hI_restr.union_of_restrict_isBase_contract hB
  have hdj : Disjoint I B :=
    disjoint_sdiff_right.mono_right (hB.subset_ground.trans_eq (M.contract_ground I))
  rw [← hIB.cardinalMk_eq_cRank, ← hB.cardinalMk_eq_cRank, Cardinal.mk_union_of_disjoint hdj]

/-- If `M` and `N` are finitary matroids and `I` is a **finite** common independent set with
`(M ／ I).cRank < (N ／ I).cRank`, then `M.cRank < N.cRank`. -/
theorem cRank_lt_of_contract_cRank_lt_of_finite {α : Type*} {M N : Matroid α} [M.Finitary]
    [N.Finitary] {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I) (hfin : I.Finite)
    (hlt : (M ／ I).cRank < (N ／ I).cRank) : M.cRank < N.cRank := by
  rw [← cRank_add_contract_cRank hIM, ← cRank_add_contract_cRank hIN]
  exact cardinal_add_lt_add_left_of_lt_aleph0 (mk_lt_aleph0_iff.2 hfin) hlt

/-- When `M.E = N.E`, `M.cRank = 0`, and `0 < N.cRank`, the empty set is unconditionally an
`(M, N)`-hindrance (hence `M.IsHindered N`). -/
theorem isHindered_of_cRank_eq_zero_of_cRank_pos {α : Type*} {M N : Matroid α} (hE : M.E = N.E)
    (hM0 : M.cRank = 0) (hNpos : 0 < N.cRank) : M.IsHindered N := by
  refine ⟨∅, isHindrance_empty_iff.2 fun hsp ↦ hNpos.ne' ?_⟩
  have hloops : M.loops = M.E := by
    refine Subset.antisymm M.loops_subset_ground fun e he ↦ ?_
    by_contra hnl
    have hind : M.Indep {e} := indep_singleton.2 ((@not_isLoop_iff _ M e he).1 hnl)
    have hle : #({e} : Set α) ≤ 0 := hM0 ▸ hind.cardinalMk_le_cRank
    simp at hle
  rw [hloops, hE, N.contractTo_ground_self] at hsp
  have hB0 : N.IsBase ∅ := N.empty_indep.isBase_of_spanning hsp
  refine le_antisymm (cRank_le_iff.2 fun B hB ↦ ?_) zero_le
  have hBeq : B = ∅ := (hB0.eq_of_subset_indep hB.indep (empty_subset B)).symm
  simp [hBeq]

/-- **Rank-inequality hindrance under `HasIntersectionProperty`**: if
`M.HasIntersectionProperty N`, `N` has invariant cardinal rank (in particular if `N` is finitary),
and `M.cRank < N.cRank`, then `(M, N)` is hindered. -/
theorem HasIntersectionProperty.isHindered_of_cRank_lt {α : Type*} {M N : Matroid α}
    [N.InvariantCardinalRank] (h : M.HasIntersectionProperty N) (hlt : M.cRank < N.cRank) :
    M.IsHindered N := by
  refine isHindered_of_not_hasWaveCondition h.ground_eq ?_
  rw [← h.exists_isBase_indep_iff_hasWaveCondition]
  rintro ⟨B, hBN, hBM⟩
  exact hlt.not_ge (hBN.cardinalMk_eq_cRank.symm.trans_le hBM.cardinalMk_le_cRank)

/-- Under `M.HasIntersectionProperty N` for finitary matroids `M` and `N`, any finite common
independent set `I` with `(M ／ I).cRank < (N ／ I).cRank` forces `M.IsHindered N`. -/
theorem HasIntersectionProperty.isHindered_of_contract_cRank_lt_of_finite {α : Type*}
    {M N : Matroid α} [M.Finitary] [N.Finitary] {I : Set α} (h : M.HasIntersectionProperty N)
    (hIM : M.Indep I) (hIN : N.Indep I) (hfin : I.Finite)
    (hlt : (M ／ I).cRank < (N ／ I).cRank) : M.IsHindered N :=
  h.isHindered_of_cRank_lt (cRank_lt_of_contract_cRank_lt_of_finite hIM hIN hfin hlt)

/-- For finitary matroids `M` and `N` on a countable common ground set `M.E = N.E`, `M.cRank <
N.cRank` unconditionally implies `M.IsHindered N`. -/
theorem isHindered_of_cRank_lt_of_countable_finitary {α : Type*} {M N : Matroid α} [M.Finitary]
    [N.Finitary] (hE : M.E = N.E) (hcnt : M.E.Countable) (hlt : M.cRank < N.cRank) :
    M.IsHindered N :=
  (HasIntersectionProperty.of_countable_finitary hE hcnt).isHindered_of_cRank_lt hlt

/-- For finitary matroids `M` and `N` on a countable common ground set `M.E = N.E`, any finite
common independent set `I` with `(M ／ I).cRank < (N ／ I).cRank` unconditionally forces
`M.IsHindered N`. -/
theorem isHindered_of_contract_cRank_lt_of_countable_finitary_of_finite {α : Type*}
    {M N : Matroid α} [M.Finitary] [N.Finitary] {I : Set α} (hE : M.E = N.E)
    (hcnt : M.E.Countable) (hIM : M.Indep I) (hIN : N.Indep I) (hfin : I.Finite)
    (hlt : (M ／ I).cRank < (N ／ I).cRank) : M.IsHindered N := by
  have hIP : M.HasIntersectionProperty N := HasIntersectionProperty.of_countable_finitary hE hcnt
  exact hIP.isHindered_of_contract_cRank_lt_of_finite hIM hIN hfin hlt

/-- For a cofinitary matroid `M` and a finitary matroid `N` on an arbitrary common ground set
`M.E = N.E`, `M.cRank < N.cRank` unconditionally implies `M.IsHindered N`. -/
theorem isHindered_of_cRank_lt_of_cofinitary_finitary {α : Type*} {M N : Matroid α} [M.Cofinitary]
    [N.Finitary] (hE : M.E = N.E) (hlt : M.cRank < N.cRank) : M.IsHindered N :=
  (HasIntersectionProperty.of_cofinitary_finitary hE).isHindered_of_cRank_lt hlt

/-- If `M` is both finitary and cofinitary and `N` is finitary on an arbitrary common ground set
`M.E = N.E`, any finite common independent set `I` with `(M ／ I).cRank < (N ／ I).cRank`
unconditionally forces `M.IsHindered N`. -/
theorem isHindered_of_contract_cRank_lt_of_cofinitary_finitary_of_finite {α : Type*}
    {M N : Matroid α} [M.Finitary] [M.Cofinitary] [N.Finitary] {I : Set α} (hE : M.E = N.E)
    (hIM : M.Indep I) (hIN : N.Indep I) (hfin : I.Finite)
    (hlt : (M ／ I).cRank < (N ／ I).cRank) : M.IsHindered N :=
  (HasIntersectionProperty.of_cofinitary_finitary hE).isHindered_of_contract_cRank_lt_of_finite
    hIM hIN hfin hlt

/-- Assuming `NashWilliamsFinitaryIntersectionConjectureFor α`, every finite common independent
set `I` with `(M ／ I).cRank < (N ／ I).cRank` in finitary matroids `M, N : Matroid α` on
`M.E = N.E` yields `M.IsHindered N`. -/
theorem NashWilliamsFinitaryIntersectionConjectureFor.isHindered_of_finite
    {α : Type u} (hconj : NashWilliamsFinitaryIntersectionConjectureFor α) {M N : Matroid α}
    [M.Finitary] [N.Finitary] {I : Set α} (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hfin : I.Finite) (hlt : (M ／ I).cRank < (N ／ I).cRank) : M.IsHindered N :=
  ((nashWilliamsFinitaryIntersectionConjectureFor_iff α).1 hconj hE
    ).isHindered_of_contract_cRank_lt_of_finite hIM hIN hfin hlt

/-- **Unconditional validity of `WastefulHindranceConjectureFor α` on finite carriers**: on every
finite type `α`, `WastefulHindranceConjectureFor α` holds under standard Lean axioms. -/
theorem wastefulHindranceConjectureFor_of_finite (α : Type u) [Finite α] :
    WastefulHindranceConjectureFor α := by
  intro M N _ _ hE ⟨I, hIM, hIN, hlt⟩
  exact isHindered_of_contract_cRank_lt_of_countable_finitary_of_finite hE (Set.to_countable M.E)
    hIM hIN (Set.toFinite I) hlt

/-- **Infinite-rank separation and non-vacuity witness**: on `ℕ × ℕ`, there exist finitary
matroids `M` and `N` on the same ground set sharing a common base `B` (hence satisfying
`M.HasWaveCondition N` and `M.cRank = N.cRank`) while simultaneously admitting a common
independent set `I` with `(M ／ I).cRank < (N ／ I).cRank` that is an `(M, N)`-hindrance. -/
theorem exists_finitary_common_isBase_and_isHindered :
    ∃ (M N : Matroid (ℕ × ℕ)) (B I : Set (ℕ × ℕ)),
      M.Finitary ∧ N.Finitary ∧ M.E = N.E ∧ M.IsBase B ∧ N.IsBase B ∧ M.HasWaveCondition N ∧
        M.Indep I ∧ N.Indep I ∧ (M ／ I).cRank < (N ／ I).cRank ∧ M.IsHindrance N I ∧
          M.IsHindered N := by
  obtain ⟨M, N, I, B₁, _, _, B, hMF, hNF, hE, hIM_base, hBN₁, hss, _, _, _, hBM, hBN⟩ :=
    exists_ssubset_isBase_common_isBase
  have hcond : M.HasWaveCondition N :=
    hasWaveCondition_of_exists_isBase_indep hE ⟨B, hBN, hBM.indep⟩
  have hIN : N.Indep I := hBN₁.indep.subset hss.subset
  have hclI : M.closure I = N.E := hIM_base.closure_eq.trans hE
  have hWaveI : M.IsWaveSet N I := by
    refine ⟨hIM_base.indep, ?_⟩
    rw [hclI, N.contractTo_ground_self]
    exact hIN
  have hHindI : M.IsHindrance N I := by
    refine isHindrance_iff_not_isBase.2 ⟨hWaveI, ?_⟩
    rw [hclI, N.contractTo_ground_self]
    intro hIN_base
    exact hss.ne (hIN_base.eq_of_subset_indep hBN₁.indep hss.subset)
  have hM_zero : (M ／ I).cRank = 0 := by
    have hB_emp : (M ／ I).IsBase ∅ :=
      hIM_base.indep.contract_isBase_iff.2 ⟨by simpa using hIM_base, empty_disjoint I⟩
    exact hB_emp.cardinalMk_eq_cRank.symm.trans (by simp)
  have hN_pos : 0 < (N ／ I).cRank := by
    obtain ⟨x, hxB₁, hxI⟩ := exists_of_ssubset hss
    have hx_ind : (N ／ I).Indep (B₁ \ I) := by
      rw [hIN.contract_indep_iff, sdiff_union_of_subset hss.subset]
      exact ⟨disjoint_sdiff_left, hBN₁.indep⟩
    have hx_single : (N ／ I).Indep {x} := hx_ind.subset (singleton_subset_iff.2 ⟨hxB₁, hxI⟩)
    have hle : #({x} : Set (ℕ × ℕ)) ≤ (N ／ I).cRank := hx_single.cardinalMk_le_cRank
    rw [Cardinal.mk_singleton] at hle
    exact zero_lt_one.trans_le hle
  exact ⟨M, N, B, I, hMF, hNF, hE, hBM, hBN, hcond, hIM_base.indep, hIN,
    hM_zero.trans_lt hN_pos, hHindI, hHindI.isHindered⟩

end WastefulHindrance

end Matroid
