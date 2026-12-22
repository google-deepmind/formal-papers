module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma

/-!
# Mortality of Nondeterministic Finite Automata and Nonnegative Matrix Families

This module develops the theory of mortal words, mortality thresholds, D1-directing words, total
and unambiguous nondeterministic finite automata (`NFA`), and the equivalence between NFA mortality
and zero products of finite families of entrywise nonnegative square matrices:

1. **Mortal words and mortality thresholds**: `NFA.IsMortalWord`, `NFA.IsMortal`, `NFA.IsComplete`,
   `NFA.mortalityThreshold`, path-emptiness and universal-acceptance characterizations, reindexing
   invariance (`NFA.reindex`), the sharp `2 ^ n - 1` state-subset upper bound of Imreh and Steinby
   (`NFA.mortalityThreshold_le_two_pow_sub_one`), and the extremal mortality threshold function
   `NFA.maxMortalityThreshold` together with its `2 ^ n - 1` upper bound and alphabet monotonicity.
2. **Total NFAs, sink states, D1-directing words, and unambiguous NFAs**: `NFA.IsTotal`,
   `NFA.IsSinkState`, `NFA.IsD1DirectingWordTo`, `NFA.IsD1DirectingWord`, and `NFA.IsUnambiguous`.
3. **Nonnegative matrix mortality correspondence**: `Matrix.supportNFA` and `NFA.indicatorMatrix`,
   establishing that a product of entrywise nonnegative matrices over a strict ordered semiring
   equals zero if and only if the indexing word is mortal for `Matrix.supportNFA`, and
   characterizing unambiguous NFAs via `{0, 1}`-valued matrix products over `ℕ`.

## Main declarations

* `NFA.IsMortalWord`, `NFA.IsMortal`, `NFA.IsComplete`, `NFA.mortalityThreshold`,
  `NFA.maxMortalityThreshold`: mortal words, mortal and complete NFAs, per-automaton mortality
  thresholds, and maximum mortality thresholds over `n`-state, `m`-letter NFAs.
* `NFA.reindex`, `NFA.mortalityThreshold_reindex`, `NFA.mortalityThreshold_le_two_pow_sub_one`,
  `NFA.maxMortalityThreshold_le_two_pow_sub_one`, `NFA.maxMortalityThreshold_mono_right`:
  equivalence invariance, the `2 ^ n - 1` upper bound, and monotonicity in alphabet size.
* `NFA.IsTotal`, `NFA.IsSinkState`, `NFA.IsD1DirectingWordTo`, `NFA.IsD1DirectingWord`,
  `NFA.IsUnambiguous`: structural classes of NFAs and directing words.
* `Matrix.supportNFA`, `Matrix.prod_map_eq_zero_iff_isMortalWord`, `NFA.indicatorMatrix`,
  `NFA.prod_map_indicatorMatrix_eq_zero_iff`, `NFA.isUnambiguous_iff_prod_indicatorMatrix_le_one`:
  bidirectional equivalence between nonnegative matrix mortality and NFA mortality, and matrix
  characterization of unambiguous NFAs.

## References

* Andrew Ryzhikov, *On shortest products for nonnegative matrix mortality*, arXiv:2405.19622
  (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v u' v' w

namespace NFA

section MortalityDefs

variable {α : Type u} {σ : Type v} (M : NFA α σ)

/-- A word `w` is mortal for an `NFA` `M` if evaluating `M` from `Set.univ` yields `∅`. -/
def IsMortalWord (w : List α) : Prop :=
  M.evalFrom Set.univ w = ∅

theorem isMortalWord_def (w : List α) : M.IsMortalWord w = (M.evalFrom Set.univ w = ∅) := by
  rfl

@[simp]
theorem isMortalWord_iff {w : List α} : M.IsMortalWord w ↔ M.evalFrom Set.univ w = ∅ := by
  rfl

/-- An `NFA` `M` is mortal if it admits at least one mortal word. -/
def IsMortal : Prop :=
  ∃ w : List α, M.IsMortalWord w

theorem isMortal_def : M.IsMortal = ∃ w : List α, M.IsMortalWord w := by
  rfl

theorem isMortal_iff : M.IsMortal ↔ ∃ w : List α, M.IsMortalWord w := by
  rfl

/-- An `NFA` `M` is complete (in the matrix-semigroup sense) if it admits no mortal word. -/
def IsComplete : Prop :=
  ¬ M.IsMortal

theorem isComplete_def : M.IsComplete = ¬ M.IsMortal := by
  rfl

theorem isComplete_iff : M.IsComplete ↔ ∀ w : List α, ¬ M.IsMortalWord w := by
  simp [IsComplete, IsMortal]

/-- The mortality threshold of an `NFA` `M` is the minimum length of a mortal word for `M`
(defaulting to `0` if `M` admits no mortal word). -/
noncomputable def mortalityThreshold : ℕ :=
  sInf {k : ℕ | ∃ w : List α, w.length = k ∧ M.IsMortalWord w}

theorem mortalityThreshold_def :
    M.mortalityThreshold = sInf {k : ℕ | ∃ w : List α, w.length = k ∧ M.IsMortalWord w} := by
  rfl

/-- An `NFA` `M` is total if every state has a nonempty image under every input symbol. -/
def IsTotal : Prop :=
  ∀ (q : σ) (a : α), (M.step q a).Nonempty

theorem isTotal_def : M.IsTotal = ∀ (q : σ) (a : α), (M.step q a).Nonempty := by
  rfl

theorem isTotal_iff : M.IsTotal ↔ ∀ (q : σ) (a : α), (M.step q a).Nonempty := by
  rfl

/-- A state `q` of an `NFA` `M` is a sink (or trap) state if `M.step q a = {q}` for every `a`. -/
def IsSinkState (q : σ) : Prop :=
  ∀ a : α, M.step q a = {q}

theorem isSinkState_def (q : σ) : M.IsSinkState q = ∀ a : α, M.step q a = {q} := by
  rfl

theorem isSinkState_iff {q : σ} : M.IsSinkState q ↔ ∀ a : α, M.step q a = {q} := by
  rfl

/-- A word `w` is D1-directing to state `q` in `M` if every state `p` satisfies
`M.evalFrom {p} w = {q}`. -/
def IsD1DirectingWordTo (w : List α) (q : σ) : Prop :=
  ∀ p : σ, M.evalFrom {p} w = {q}

theorem isD1DirectingWordTo_def (w : List α) (q : σ) :
    M.IsD1DirectingWordTo w q = ∀ p : σ, M.evalFrom {p} w = {q} := by
  rfl

theorem isD1DirectingWordTo_iff {w : List α} {q : σ} :
    M.IsD1DirectingWordTo w q ↔ ∀ p : σ, M.evalFrom {p} w = {q} := by
  rfl

/-- A word `w` is D1-directing for `M` if there exists a target state `q` to which `w`
D1-directs every state. -/
def IsD1DirectingWord (w : List α) : Prop :=
  ∃ q : σ, M.IsD1DirectingWordTo w q

theorem isD1DirectingWord_def (w : List α) :
    M.IsD1DirectingWord w = ∃ q : σ, M.IsD1DirectingWordTo w q := by
  rfl

theorem isD1DirectingWord_iff {w : List α} :
    M.IsD1DirectingWord w ↔ ∃ q : σ, M.IsD1DirectingWordTo w q := by
  rfl

/-- An `NFA` `M` is unambiguous if for all states `p, q` and every word `w`, there is at most
one `M.Path p q w`. -/
def IsUnambiguous : Prop :=
  ∀ (p q : σ) (w : List α), Subsingleton (M.Path p q w)

theorem isUnambiguous_def :
    M.IsUnambiguous = ∀ (p q : σ) (w : List α), Subsingleton (M.Path p q w) := by
  rfl

theorem isUnambiguous_iff :
    M.IsUnambiguous ↔ ∀ (p q : σ) (w : List α), Subsingleton (M.Path p q w) := by
  rfl

end MortalityDefs

section BasicProperties

variable {α : Type u} {σ : Type v} {M : NFA α σ}

private theorem stepSet_mono {S T : Set σ} (hST : S ⊆ T) (a : α) :
    M.stepSet S a ⊆ M.stepSet T a := by
  intro q hq
  rcases mem_stepSet.mp hq with ⟨p, hp, hpq⟩
  exact mem_stepSet.mpr ⟨p, hST hp, hpq⟩

/-- Monotonicity of `NFA.evalFrom` with respect to the starting state set. -/
theorem evalFrom_mono {S T : Set σ} (hST : S ⊆ T) (w : List α) :
    M.evalFrom S w ⊆ M.evalFrom T w := by
  induction w generalizing S T with
  | nil => simpa using hST
  | cons a w ih => exact ih (stepSet_mono hST a)

@[simp]
theorem evalFrom_empty (w : List α) : M.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa using ih

/-- A word is mortal iff it labels no path between any pair of states in `M`. -/
theorem isMortalWord_iff_forall_isEmpty_path {w : List α} :
    M.IsMortalWord w ↔ ∀ p q : σ, IsEmpty (M.Path p q w) := by
  rw [isMortalWord_def, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h p q
    refine ⟨fun path ↦ h q ?_⟩
    rw [mem_evalFrom_iff_exists]
    exact ⟨p, Set.mem_univ p, mem_evalFrom_iff_nonempty_path.mpr ⟨path⟩⟩
  · intro h q hq
    rw [mem_evalFrom_iff_exists] at hq
    rcases hq with ⟨p, _, hpq⟩
    obtain ⟨path⟩ := mem_evalFrom_iff_nonempty_path.mp hpq
    exact (h p q).false path

/-- When all states of `M` are both initial and accepting, mortal words are precisely the words
rejected by `M`. -/
theorem isMortalWord_iff_not_mem_accepts (hstart : M.start = Set.univ)
    (haccept : M.accept = Set.univ) {w : List α} :
    M.IsMortalWord w ↔ w ∉ M.accepts := by
  rw [isMortalWord_def, mem_accepts, hstart, haccept, Set.eq_empty_iff_forall_notMem]
  simp

/-- Appending any suffix to a mortal word preserves mortality. -/
theorem IsMortalWord.append_right {w : List α} (hw : M.IsMortalWord w) (u : List α) :
    M.IsMortalWord (w ++ u) := by
  rw [isMortalWord_def] at hw ⊢
  rw [evalFrom_append, hw, evalFrom_empty]

/-- Prepending any prefix to a mortal word preserves mortality. -/
theorem IsMortalWord.append_left {w : List α} (hw : M.IsMortalWord w) (u : List α) :
    M.IsMortalWord (u ++ w) := by
  rw [isMortalWord_def] at hw ⊢
  rw [evalFrom_append, ← Set.subset_empty_iff, ← hw]
  exact evalFrom_mono (M := M) (Set.subset_univ (M.evalFrom Set.univ u)) w

/-- The empty word is mortal iff the state space is empty. -/
theorem isMortalWord_nil_iff : M.IsMortalWord [] ↔ IsEmpty σ := by
  simp [Set.univ_eq_empty_iff]

/-- In a total `NFA`, evaluating any word from a nonempty state set yields a nonempty state set. -/
theorem IsTotal.evalFrom_nonempty (htot : M.IsTotal) {S : Set σ} (hS : S.Nonempty)
    (w : List α) : (M.evalFrom S w).Nonempty := by
  induction w generalizing S with
  | nil => exact hS
  | cons a w ih =>
    rcases hS with ⟨q, hq⟩
    rcases htot q a with ⟨q', hq'⟩
    exact ih ⟨q', mem_stepSet.mpr ⟨q, hq, hq'⟩⟩

/-- Every total `NFA` on a nonempty state space is complete (admits no mortal word). -/
theorem IsTotal.isComplete [Nonempty σ] (htot : M.IsTotal) : M.IsComplete := by
  rw [isComplete_iff]
  intro w hw
  have hne := htot.evalFrom_nonempty Set.univ_nonempty w
  rw [isMortalWord_def] at hw
  rw [hw] at hne
  exact Set.not_nonempty_empty hne

/-- Evaluating any word from a sink state `{q}` yields `{q}`. -/
theorem IsSinkState.evalFrom_singleton {q : σ} (hsink : M.IsSinkState q) (w : List α) :
    M.evalFrom {q} w = {q} := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [hsink a, ih]

end BasicProperties

section Reindex

variable {α : Type u} {σ : Type v} {α' : Type u'} {σ' : Type v'}

/-- Transport an `NFA` across equivalences of alphabets and state spaces. -/
def reindex (eα : α ≃ α') (eσ : σ ≃ σ') (M : NFA α σ) : NFA α' σ' where
  step q' a' := eσ '' M.step (eσ.symm q') (eα.symm a')
  start := eσ '' M.start
  accept := eσ '' M.accept

@[simp]
theorem reindex_step (eα : α ≃ α') (eσ : σ ≃ σ') (M : NFA α σ) (q' : σ') (a' : α') :
    (M.reindex eα eσ).step q' a' = eσ '' M.step (eσ.symm q') (eα.symm a') := by
  rfl

private theorem stepSet_reindex (eα : α ≃ α') (eσ : σ ≃ σ') (M : NFA α σ)
    (S : Set σ) (a : α) :
    (M.reindex eα eσ).stepSet (eσ '' S) (eα a) = eσ '' M.stepSet S a := by
  ext q'
  simp only [mem_stepSet, reindex_step, Set.mem_image, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, r, hr, rfl⟩
    exact ⟨r, ⟨p, hp, by simpa using hr⟩, rfl⟩
  · rintro ⟨r, ⟨p, hp, hr⟩, rfl⟩
    exact ⟨eσ p, ⟨p, hp, rfl⟩, r, by simpa using hr, rfl⟩

/-- `evalFrom` commutes with `NFA.reindex`. -/
theorem evalFrom_reindex (eα : α ≃ α') (eσ : σ ≃ σ') (M : NFA α σ)
    (S : Set σ) (w : List α) :
    (M.reindex eα eσ).evalFrom (eσ '' S) (w.map eα) = eσ '' M.evalFrom S w := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, evalFrom_cons, stepSet_reindex, ih]

/-- Mortality of a word is preserved under `NFA.reindex`. -/
theorem isMortalWord_reindex_iff (eα : α ≃ α') (eσ : σ ≃ σ') (M : NFA α σ) (w : List α) :
    (M.reindex eα eσ).IsMortalWord (w.map eα) ↔ M.IsMortalWord w := by
  have huniv : (eσ '' (Set.univ : Set σ)) = Set.univ := by
    ext q'
    exact ⟨fun _ ↦ Set.mem_univ q', fun _ ↦ ⟨eσ.symm q', Set.mem_univ _, eσ.apply_symm_apply q'⟩⟩
  rw [isMortalWord_def, ← huniv, evalFrom_reindex, Set.image_eq_empty, isMortalWord_def]

/-- Existence of a mortal word is invariant under `NFA.reindex`. -/
theorem isMortal_reindex_iff (eα : α ≃ α') (eσ : σ ≃ σ') (M : NFA α σ) :
    (M.reindex eα eσ).IsMortal ↔ M.IsMortal := by
  constructor
  · rintro ⟨w', hw'⟩
    refine ⟨w'.map eα.symm, ?_⟩
    have hmap : (w'.map eα.symm).map eα = w' := by
      simp [List.map_map, Function.comp_def]
    rwa [← isMortalWord_reindex_iff eα eσ, hmap]
  · rintro ⟨w, hw⟩
    exact ⟨w.map eα, (isMortalWord_reindex_iff eα eσ M w).mpr hw⟩

/-- The mortality threshold is invariant under `NFA.reindex`. -/
@[simp]
theorem mortalityThreshold_reindex (eα : α ≃ α') (eσ : σ ≃ σ') (M : NFA α σ) :
    (M.reindex eα eσ).mortalityThreshold = M.mortalityThreshold := by
  simp only [mortalityThreshold_def]
  congr 1
  ext k
  constructor
  · rintro ⟨w', rfl, hw'⟩
    refine ⟨w'.map eα.symm, by simp, ?_⟩
    have hmap : (w'.map eα.symm).map eα = w' := by simp [List.map_map, Function.comp_def]
    rwa [← isMortalWord_reindex_iff eα eσ, hmap]
  · rintro ⟨w, rfl, hw⟩
    exact ⟨w.map eα, by simp, (isMortalWord_reindex_iff eα eσ M w).mpr hw⟩

end Reindex

section ThresholdBounds

variable {α : Type u} {σ : Type v} {M : NFA α σ}

/-- Every mortal `NFA` admits a mortal word of length equal to `M.mortalityThreshold`. -/
theorem exists_isMortalWord_length_eq (hM : M.IsMortal) :
    ∃ w : List α, w.length = M.mortalityThreshold ∧ M.IsMortalWord w := by
  rcases hM with ⟨w₀, hw₀⟩
  exact Nat.sInf_mem (s := {k : ℕ | ∃ w : List α, w.length = k ∧ M.IsMortalWord w})
    ⟨w₀.length, w₀, rfl, hw₀⟩

/-- Every mortal word of `M` has length at least `M.mortalityThreshold`. -/
theorem mortalityThreshold_le_of_isMortalWord {w : List α} (hw : M.IsMortalWord w) :
    M.mortalityThreshold ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw⟩

/-- For a mortal `NFA`, `k ≤ M.mortalityThreshold` iff every mortal word has length at least `k`. -/
theorem le_mortalityThreshold_iff (hM : M.IsMortal) {k : ℕ} :
    k ≤ M.mortalityThreshold ↔ ∀ w : List α, M.IsMortalWord w → k ≤ w.length := by
  constructor
  · intro hk w hw
    exact hk.trans (mortalityThreshold_le_of_isMortalWord hw)
  · intro hall
    rcases exists_isMortalWord_length_eq hM with ⟨w, hlen, hw⟩
    exact hlen ▸ hall w hw

/-- **Imreh–Steinby Upper Bound**: The mortality threshold of any mortal `NFA` on a finite state
space `σ` is at most `2 ^ Fintype.card σ - 1`. -/
theorem mortalityThreshold_le_two_pow_sub_one [Fintype σ] (hM : M.IsMortal) :
    M.mortalityThreshold ≤ 2 ^ Fintype.card σ - 1 := by
  rcases exists_isMortalWord_length_eq hM with ⟨w, hlen, hw⟩
  rw [← hlen]
  by_contra! hgt
  have hcard_lt : Fintype.card (Set σ) < w.length + 1 := by
    rw [Fintype.card_set]
    have hpos : 1 ≤ 2 ^ Fintype.card σ := Nat.one_le_two_pow
    omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (w.length + 1) ↦ M.evalFrom Set.univ (w.take t.val)) (by simpa using hcard_lt)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne hij.symm))
  have hj_le : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
  let w' := w.take i.val ++ w.drop j.val
  have hw' : M.IsMortalWord w' := by
    rw [isMortalWord_def, evalFrom_append, heq, ← evalFrom_append, List.take_append_drop]
    exact hw
  have hlen' : w'.length < w.length := by
    simp [w', List.length_take, List.length_drop]
    omega
  have hmin := mortalityThreshold_le_of_isMortalWord hw'
  omega

/-- Maximum mortality threshold `mt(n, m)` over all mortal `NFA`s with `n` states and `m`
letters. -/
noncomputable def maxMortalityThreshold (n m : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ M : NFA (Fin m) (Fin n), M.IsMortal ∧ M.mortalityThreshold = t}

theorem maxMortalityThreshold_def (n m : ℕ) :
    maxMortalityThreshold n m =
      sSup {t : ℕ | ∃ M : NFA (Fin m) (Fin n), M.IsMortal ∧ M.mortalityThreshold = t} := by
  rfl

private theorem bddAbove_mortalityThreshold_set (n m : ℕ) :
    BddAbove {t : ℕ | ∃ M : NFA (Fin m) (Fin n), M.IsMortal ∧ M.mortalityThreshold = t} := by
  refine ⟨2 ^ n - 1, ?_⟩
  rintro t ⟨M, hM, rfl⟩
  simpa [Fintype.card_fin] using mortalityThreshold_le_two_pow_sub_one hM

private theorem nonempty_mortalityThreshold_set_of_pos (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    {t : ℕ | ∃ M : NFA (Fin m) (Fin n), M.IsMortal ∧ M.mortalityThreshold = t}.Nonempty := by
  let M₀ : NFA (Fin m) (Fin n) := ⟨fun _ _ ↦ ∅, Set.univ, Set.univ⟩
  have hM₀ : M₀.IsMortal := ⟨[⟨0, hm⟩], by simp [M₀, stepSet]⟩
  exact ⟨M₀.mortalityThreshold, M₀, hM₀, rfl⟩

/-- Any mortal `NFA` with `n` states and `m` letters has mortality threshold at most
`maxMortalityThreshold n m`. -/
theorem mortalityThreshold_le_maxMortalityThreshold [Fintype α] [Fintype σ]
    {n m : ℕ} (hn : Fintype.card σ = n) (hm : Fintype.card α = m)
    {M : NFA α σ} (hM : M.IsMortal) :
    M.mortalityThreshold ≤ maxMortalityThreshold n m := by
  have eα : α ≃ Fin m := Fintype.equivFinOfCardEq hm
  have eσ : σ ≃ Fin n := Fintype.equivFinOfCardEq hn
  refine le_csSup (bddAbove_mortalityThreshold_set n m) ?_
  exact ⟨M.reindex eα eσ, (isMortal_reindex_iff eα eσ M).mpr hM, mortalityThreshold_reindex eα eσ M⟩

/-- For all `n` and `m`, `maxMortalityThreshold n m ≤ 2 ^ n - 1`. -/
theorem maxMortalityThreshold_le_two_pow_sub_one (n m : ℕ) :
    maxMortalityThreshold n m ≤ 2 ^ n - 1 := by
  rw [maxMortalityThreshold_def]
  rcases Set.eq_empty_or_nonempty
      {t : ℕ | ∃ M : NFA (Fin m) (Fin n), M.IsMortal ∧ M.mortalityThreshold = t} with he | hne
  · rw [he, sSup_empty]
    exact Nat.zero_le _
  · refine csSup_le hne ?_
    rintro t ⟨M, hM, rfl⟩
    simpa [Fintype.card_fin] using mortalityThreshold_le_two_pow_sub_one hM

/-- Monotonicity of `maxMortalityThreshold n m` in the alphabet size `m` for `1 ≤ m₁ ≤ m₂`. -/
theorem maxMortalityThreshold_mono_right (n : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    maxMortalityThreshold n m₁ ≤ maxMortalityThreshold n m₂ := by
  refine csSup_le (nonempty_mortalityThreshold_set_of_pos n hm₁) ?_
  rintro t ⟨M, hM, rfl⟩
  let π : Fin m₂ → Fin m₁ := fun j ↦
    if h : j.val < m₁ then ⟨j.val, h⟩ else ⟨0, hm₁⟩
  let ι : Fin m₁ → Fin m₂ := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  have hπι : ∀ i : Fin m₁, π (ι i) = i := fun i ↦ by simp [π, ι, i.isLt]
  let M' : NFA (Fin m₂) (Fin n) := ⟨fun q b ↦ M.step q (π b), Set.univ, Set.univ⟩
  have heval : ∀ (S : Set (Fin n)) (w : List (Fin m₂)),
      M'.evalFrom S w = M.evalFrom S (w.map π) := by
    intro S w
    induction w generalizing S with
    | nil => rfl
    | cons b w ih =>
      have hstep : M'.stepSet S b = M.stepSet S (π b) := rfl
      simp [evalFrom_cons, hstep, ih]
  have hM' : M'.IsMortal := by
    rcases hM with ⟨w, hw⟩
    refine ⟨w.map ι, ?_⟩
    have hmap : (w.map ι).map π = w := by simp [List.map_map, Function.comp_def, hπι]
    rw [isMortalWord_def, heval, hmap]
    exact hw
  have hthresh : M'.mortalityThreshold = M.mortalityThreshold := by
    apply le_antisymm
    · rcases exists_isMortalWord_length_eq hM with ⟨w, hlen, hw⟩
      have hw' : M'.IsMortalWord (w.map ι) := by
        have hmap : (w.map ι).map π = w := by simp [List.map_map, Function.comp_def, hπι]
        rw [isMortalWord_def, heval, hmap]
        exact hw
      calc M'.mortalityThreshold ≤ (w.map ι).length := mortalityThreshold_le_of_isMortalWord hw'
        _ = M.mortalityThreshold := by simp [hlen]
    · rcases exists_isMortalWord_length_eq hM' with ⟨w', hlen', hw'⟩
      have hw : M.IsMortalWord (w'.map π) := by rwa [isMortalWord_def, ← heval]
      calc M.mortalityThreshold ≤ (w'.map π).length := mortalityThreshold_le_of_isMortalWord hw
        _ = M'.mortalityThreshold := by simp [hlen']
  rw [← hthresh]
  exact le_csSup (bddAbove_mortalityThreshold_set n m₂) ⟨M', hM', rfl⟩

end ThresholdBounds

end NFA

namespace Matrix

section SupportNFA

variable {α : Type u} {σ : Type v} {R : Type w}

/-- The support `NFA` associated to an `α`-indexed family of square matrices `A : α → Matrix σ σ R`,
with transition `j ∈ step i a ↔ 0 < A a i j`, all states initial, and all states accepting. -/
def supportNFA [Zero R] [LT R] (A : α → Matrix σ σ R) : NFA α σ where
  step i a := {j : σ | 0 < A a i j}
  start := Set.univ
  accept := Set.univ

@[simp]
theorem supportNFA_step [Zero R] [LT R] (A : α → Matrix σ σ R) (i : σ) (a : α) :
    (supportNFA A).step i a = {j : σ | 0 < A a i j} := by
  rfl

@[simp]
theorem supportNFA_start [Zero R] [LT R] (A : α → Matrix σ σ R) :
    (supportNFA A).start = Set.univ := by
  rfl

@[simp]
theorem supportNFA_accept [Zero R] [LT R] (A : α → Matrix σ σ R) :
    (supportNFA A).accept = Set.univ := by
  rfl

private theorem prod_map_nonneg [Fintype σ] [DecidableEq σ]
    [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {A : α → Matrix σ σ R} (hA : ∀ a i j, 0 ≤ A a i j) (w : List α) (i j : σ) :
    0 ≤ ((w.map A).prod) i j := by
  induction w generalizing i j with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA a i k) (ih k j)

/-- For a family of entrywise nonnegative matrices over a strict ordered semiring,
`j ∈ (supportNFA A).evalFrom {i} w` iff the `(i, j)`-entry of `(w.map A).prod` is strictly
positive. -/
theorem mem_evalFrom_supportNFA_iff_pos [Fintype σ] [DecidableEq σ]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : α → Matrix σ σ R} (hA : ∀ a i j, 0 ≤ A a i j) (w : List α) (i j : σ) :
    j ∈ (supportNFA A).evalFrom {i} w ↔ 0 < ((w.map A).prod) i j := by
  induction w generalizing i j with
  | nil =>
    rw [NFA.evalFrom_nil, Set.mem_singleton_iff, List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists,
      List.map_cons, List.prod_cons, Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (hA a i k) (prod_map_nonneg hA w k j))]
    simp only [Finset.mem_univ, true_and, supportNFA_step, Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ ⟨fun ⟨h₁, h₂⟩ ↦ mul_pos h₁ ((ih k j).mp h₂), fun hpos ↦ ?_⟩
    have h₁ : 0 < A a i k := by
      by_cases h0 : A a i k = 0
      · simp [h0] at hpos
      · exact lt_of_le_of_ne (hA a i k) (Ne.symm h0)
    have h₂ : 0 < ((w.map A).prod) k j := by
      by_cases h0 : ((w.map A).prod) k j = 0
      · simp [h0] at hpos
      · exact lt_of_le_of_ne (prod_map_nonneg hA w k j) (Ne.symm h0)
    exact ⟨h₁, (ih k j).mpr h₂⟩

/-- **Nonnegative Matrix Mortality Equivalence**: A product `(w.map A).prod` of entrywise
nonnegative square matrices equals `0` if and only if `w` is a mortal word of
`Matrix.supportNFA A`. -/
theorem prod_map_eq_zero_iff_isMortalWord [Fintype σ] [DecidableEq σ]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : α → Matrix σ σ R} (hA : ∀ a i j, 0 ≤ A a i j) (w : List α) :
    (w.map A).prod = 0 ↔ (supportNFA A).IsMortalWord w := by
  rw [← Matrix.ext_iff, NFA.isMortalWord_def, Set.eq_empty_iff_forall_notMem]
  simp only [Matrix.zero_apply, NFA.mem_evalFrom_iff_exists, Set.mem_univ, true_and,
    mem_evalFrom_supportNFA_iff_pos hA, not_exists]
  constructor
  · intro h0 j i
    rw [h0 i j]
    exact lt_irrefl 0
  · intro hnot i j
    by_contra hne
    exact hnot j i (lt_of_le_of_ne (prod_map_nonneg hA w i j) (Ne.symm hne))

end SupportNFA

end Matrix

namespace NFA

section IndicatorMatrix

variable {α : Type u} {σ : Type v} {R : Type w}

/-- The `{0, 1}`-valued transition matrix of an `NFA` `M` for input symbol `a`. -/
noncomputable def indicatorMatrix [Zero R] [One R] (M : NFA α σ) (a : α) : Matrix σ σ R :=
  Matrix.of fun i j ↦ by classical exact if j ∈ M.step i a then 1 else 0

theorem indicatorMatrix_apply [Zero R] [One R] (M : NFA α σ) (a : α) (i j : σ)
    [Decidable (j ∈ M.step i a)] :
    M.indicatorMatrix (R := R) a i j = if j ∈ M.step i a then 1 else 0 := by
  simp only [indicatorMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- All entries of `M.indicatorMatrix` are nonnegative in any ordered semiring with `0 ≤ 1`. -/
theorem indicatorMatrix_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (M : NFA α σ) (a : α) (i j : σ) :
    0 ≤ M.indicatorMatrix (R := R) a i j := by
  classical
  rw [indicatorMatrix_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Recovering `Matrix.supportNFA` from `M.indicatorMatrix` reproduces all transitions of `M`. -/
theorem supportNFA_indicatorMatrix [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (M : NFA α σ) (i : σ) (a : α) :
    (Matrix.supportNFA (M.indicatorMatrix (R := R))).step i a = M.step i a := by
  classical
  ext j
  simp only [Matrix.supportNFA_step, Set.mem_ofPred_eq, indicatorMatrix_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- A word `w` is mortal for `M` iff the product of `M.indicatorMatrix` along `w` is `0`. -/
theorem prod_map_indicatorMatrix_eq_zero_iff [Fintype σ] [DecidableEq σ]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (M : NFA α σ) (w : List α) :
    (w.map (M.indicatorMatrix (R := R))).prod = 0 ↔ M.IsMortalWord w := by
  rw [Matrix.prod_map_eq_zero_iff_isMortalWord (M.indicatorMatrix_nonneg (R := R))]
  have heq : ∀ S : Set σ,
      (Matrix.supportNFA (M.indicatorMatrix (R := R))).evalFrom S w = M.evalFrom S w := by
    intro S
    induction w generalizing S with
    | nil => rfl
    | cons a w ih =>
      have hstep :
          (Matrix.supportNFA (M.indicatorMatrix (R := R))).stepSet S a = M.stepSet S a := by
        ext q
        simp only [mem_stepSet, supportNFA_indicatorMatrix]
      simp [evalFrom_cons, hstep, ih]
  rw [isMortalWord_def, isMortalWord_def, heq]

private theorem finite_path [Finite σ] (M : NFA α σ) :
    ∀ (w : List α) (i j : σ), Finite (M.Path i j w)
  | [], i, j => by
    classical
    by_cases hij : i = j
    · subst hij
      exact Finite.of_equiv Unit
        { toFun := fun _ ↦ Path.nil i
          invFun := fun _ ↦ ()
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ by cases p; rfl }
    · have : IsEmpty (M.Path i j []) := ⟨fun p ↦ by cases p; exact hij rfl⟩
      infer_instance
  | a :: u, i, j => by
    classical
    let e : M.Path i j (a :: u) ≃ Σ r : {r : σ // r ∈ M.step i a}, M.Path r.val j u :=
      { toFun := fun p ↦ match p with | Path.cons r _ _ _ _ hr rest => ⟨⟨r, hr⟩, rest⟩
        invFun := fun ⟨⟨r, hr⟩, rest⟩ ↦ Path.cons r i j a u hr rest
        left_inv := fun p ↦ by cases p; rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let _ : Fintype {r : σ // r ∈ M.step i a} := Fintype.ofFinite _
    let _ (r : {r : σ // r ∈ M.step i a}) : Fintype (M.Path r.val j u) := by
      have := finite_path M u r.val j
      exact Fintype.ofFinite (M.Path r.val j u)
    exact Finite.of_equiv _ e.symm

/-- Over `ℕ`, the `(i, j)`-entry of `(w.map (M.indicatorMatrix (R := ℕ))).prod` equals the number
of `M.Path i j w` trajectories. -/
theorem prod_map_indicatorMatrix_nat_eq_card_path [Fintype σ] [DecidableEq σ]
    (M : NFA α σ) (w : List α) (i j : σ) :
    ((w.map (M.indicatorMatrix (R := ℕ))).prod) i j = Nat.card (M.Path i j w) := by
  classical
  induction w generalizing i j with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have e : M.Path i i [] ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ Path.nil i
          left_inv := fun p ↦ by cases p; rfl
          right_inv := fun _ ↦ rfl }
      simp [Nat.card_congr e]
    · have hEmpty : IsEmpty (M.Path i j []) := ⟨fun p ↦ by cases p; exact hij rfl⟩
      have : Fintype (M.Path i j []) := Fintype.ofIsEmpty
      simp [hij, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    let e : M.Path i j (a :: w) ≃ Σ k : {k : σ // k ∈ M.step i a}, M.Path k.val j w :=
      { toFun := fun p ↦ match p with
          | Path.cons k _ _ _ _ hk rest => ⟨⟨k, hk⟩, rest⟩
        invFun := fun ⟨⟨k, hk⟩, rest⟩ ↦ Path.cons k i j a w hk rest
        left_inv := fun p ↦ by cases p; rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have : ∀ k : {k : σ // k ∈ M.step i a}, Finite (M.Path k.val j w) :=
      fun k ↦ finite_path M w k.val j
    let f : σ → ℕ := fun k ↦ ((w.map (M.indicatorMatrix (R := ℕ))).prod) k j
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [← ih]
    change ∑ k : σ, M.indicatorMatrix (R := ℕ) a i k * f k =
      ∑ k : {k : σ // k ∈ M.step i a}, f k.val
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ M.step i a)) (by simp) f,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [indicatorMatrix_apply]
    split_ifs <;> simp

/-- **Unambiguous NFA Matrix Characterization**: An `NFA` `M` on a finite state space is
unambiguous if and only if every product of its `{0, 1}` transition matrices over `ℕ` has entries
in `{0, 1}` (i.e. `≤ 1`). -/
theorem isUnambiguous_iff_prod_indicatorMatrix_le_one [Fintype σ] [DecidableEq σ]
    (M : NFA α σ) :
    M.IsUnambiguous ↔
      ∀ (w : List α) (i j : σ), ((w.map (M.indicatorMatrix (R := ℕ))).prod) i j ≤ 1 := by
  simp only [isUnambiguous_def, prod_map_indicatorMatrix_nat_eq_card_path]
  constructor
  · intro hunamb w i j
    have := hunamb i j w
    have := Fintype.ofFinite (M.Path i j w)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  · intro hle i j w
    have := finite_path M w i j
    have := Fintype.ofFinite (M.Path i j w)
    have hcard : Fintype.card (M.Path i j w) ≤ 1 := by
      simpa [Nat.card_eq_fintype_card] using hle w i j
    exact Fintype.card_le_one_iff_subsingleton.mp hcard

end IndicatorMatrix

end NFA
