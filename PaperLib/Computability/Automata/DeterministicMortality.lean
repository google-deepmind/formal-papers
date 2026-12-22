/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import PaperLib.Computability.Automata.Mortality

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Deterministic Automaton Mortality, Rystsov's Bound, and Synchronizing Matrix Primitivity

This module develops the theory of mortality for partial deterministic finite automata (represented
canonically on `NFA α σ` by the single-valuedness predicate `NFA.IsDeterministic`), proves
Rystsov's tight quadratic bound `n * (n + 1) / 2` on the mortality threshold of an `n`-state
deterministic automaton via a `ℚ`-linear ascending subspace argument together with its matching
`n`-letter extremal family `NFA.rystsovNFA`, and links the reset threshold of a strongly connected
synchronizing complete `DFA` to the primitivity and exponent of its transition-sum matrix
(Ananichev–Gusev–Volkov). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Partial deterministic NFAs**: `NFA.IsDeterministic`, `NFA.ofPartialStep`, relation to
   `DFA.toNFA` and `NFA.IsUnambiguous`, and `NFA.maxDetMortalityThreshold`.
2. **Rystsov's quadratic mortality bound and tightness**:
   `NFA.mortalityThreshold_le_of_isDeterministic`, `NFA.maxDetMortalityThreshold_le`,
   `NFA.rystsovNFA`, and `NFA.maxDetMortalityThreshold_self`.
3. **Synchronizing complete DFAs and primitive matrix exponents**: `DFA.IsStronglyConnected`,
   `DFA.IsSynchronizingWordTo`, `DFA.IsSynchronizingWord`, `DFA.IsSynchronizing`,
   `DFA.resetThreshold`, `DFA.letterMatrix`, `DFA.sumMatrix`, `Matrix.primitiveExponent`,
   `DFA.isPrimitive_sumMatrix`, and `DFA.primitiveExponent_sumMatrix_le`.

## Main definitions

* `NFA.IsDeterministic`, `NFA.ofPartialStep`, `NFA.maxDetMortalityThreshold`: partial
  deterministic automata on `NFA α σ`, construction from `σ → α → Option σ`, and maximum
  deterministic mortality threshold `mt_d(n, m)`.
* `NFA.rystsovNFA`: Rystsov's `n`-state, `n`-letter extremal partial deterministic `NFA`.
* `DFA.IsStronglyConnected`, `DFA.IsSynchronizingWordTo`, `DFA.IsSynchronizingWord`,
  `DFA.IsSynchronizing`, `DFA.resetThreshold`: strong connectivity, synchronizing words, and
  reset thresholds for complete `DFA`s.
* `DFA.letterMatrix`, `DFA.sumMatrix`, `Matrix.primitiveExponent`: transition-sum matrices and
  matrix primitivity exponents.

## Main results

* `NFA.IsDeterministic.evalFrom_singleton_subsingleton`, `NFA.IsDeterministic.isUnambiguous`,
  `NFA.IsDeterministic.reindex`, `NFA.isDeterministic_toNFA`, `NFA.isTotal_toNFA`: structural
  properties of partial deterministic `NFA`s and embeddings from complete `DFA`s.
* `NFA.mortalityThreshold_le_of_isDeterministic`, `NFA.maxDetMortalityThreshold_le`,
  `NFA.mortalityThreshold_rystsovNFA`, `NFA.maxDetMortalityThreshold_self`: Rystsov's
  `n * (n + 1) / 2` upper bound and exact tightness at `m = n`.
* `DFA.exists_isSynchronizingWord_length_eq`, `DFA.isPrimitive_sumMatrix`,
  `DFA.primitiveExponent_sumMatrix_le`: attainment of `resetThreshold` and the
  Ananichev–Gusev–Volkov primitivity and exponent bound.

## References

* I. K. Rystsov, *Polynomial complete problems in automata theory*, Information Processing Letters
  **16** (1983), no. 3, 147–151, zbl:0508.68030.
* I. Rystsov, *Reset words for commutative and solvable automata*, Theoretical Computer Science
  **172** (1997), no. 1–2, 273–279, doi:10.1016/S0304-3975(96)00136-3, zbl:0903.68122.
* I. Rystsov, *Estimation of the length of reset words for automata with simple idempotents*,
  Cybernetics and Systems Analysis **36** (2000), no. 3, 339–344, doi:10.1007/bf02732984.
* D. S. Ananichev, V. V. Gusev, and M. V. Volkov, *Slowly synchronizing automata and digraphs*,
  in MFCS 2010, Lecture Notes in Comput. Sci. **6281**, Springer, 2010, pp. 55–65,
  doi:10.1007/978-3-642-15155-2_7.
* D. S. Ananichev, V. V. Gusev, and M. V. Volkov, *Primitive digraphs with large exponents and
  slowly synchronizing automata*, Journal of Mathematical Sciences **192** (2013), no. 3, 263–278,
  doi:10.1007/s10958-013-1392-8.
* Andrew Ryzhikov, *On shortest products for nonnegative matrix mortality*, arXiv:2405.19622
  (2024) (source licensed under CC BY 4.0).

## Tags

finite automata, deterministic NFA, mortality threshold, Rystsov bound, synchronizing DFA,
reset threshold, primitive matrix, matrix exponent
-/

public section

universe u v u' v'

namespace NFA

section DeterministicDefs

variable {α : Type u} {σ : Type v}

/-- An `NFA` `M` is deterministic (a partial DFA) if `|M.step q a| ≤ 1` for every state `q` and
symbol `a`. -/
def IsDeterministic (M : NFA α σ) : Prop :=
  ∀ (q : σ) (a : α), (M.step q a).Subsingleton

/-- Definitional unfolding of `NFA.IsDeterministic`. -/
theorem isDeterministic_def (M : NFA α σ) :
    M.IsDeterministic = ∀ (q : σ) (a : α), (M.step q a).Subsingleton := by
  rfl

/-- Characterization of `NFA.IsDeterministic` in terms of subsingleton step sets. -/
@[simp]
theorem isDeterministic_iff {M : NFA α σ} :
    M.IsDeterministic ↔ ∀ (q : σ) (a : α), (M.step q a).Subsingleton := by
  rfl

/-- Construct a partial deterministic `NFA` from a partial transition map `δ : σ → α → Option σ`. -/
def ofPartialStep (δ : σ → α → Option σ) : NFA α σ where
  step q a := {q' : σ | δ q a = some q'}
  start := Set.univ
  accept := Set.univ

/-- Transition set of `NFA.ofPartialStep δ` on state `q` and symbol `a`. -/
@[simp]
theorem ofPartialStep_step (δ : σ → α → Option σ) (q : σ) (a : α) :
    (ofPartialStep δ).step q a = {q' : σ | δ q a = some q'} := by
  rfl

/-- Every `NFA.ofPartialStep δ` is deterministic. -/
theorem isDeterministic_ofPartialStep (δ : σ → α → Option σ) :
    (ofPartialStep δ).IsDeterministic := by
  intro q a q₁ h₁ q₂ h₂
  simp only [ofPartialStep_step, Set.mem_ofPred_eq] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- The `NFA` induced by any complete `DFA` is deterministic. -/
theorem isDeterministic_toNFA (d : DFA α σ) : d.toNFA.IsDeterministic := by
  intro q a
  simp [DFA.toNFA]

/-- The `NFA` induced by any complete `DFA` is total. -/
theorem isTotal_toNFA (d : DFA α σ) : d.toNFA.IsTotal := by
  rw [isTotal_iff]
  intro q a
  exact ⟨d.step q a, by simp [DFA.toNFA]⟩

/-- Evaluating a deterministic `NFA` from a singleton state set along any word yields at most one
state. -/
theorem IsDeterministic.evalFrom_singleton_subsingleton {M : NFA α σ} (hdet : M.IsDeterministic)
    (q : σ) (w : List α) : (M.evalFrom {q} w).Subsingleton := by
  induction w generalizing q with
  | nil => exact Set.subsingleton_singleton
  | cons a w ih =>
    rw [evalFrom_cons, stepSet_singleton]
    rcases (M.step q a).eq_empty_or_nonempty with he | ⟨q', hq'⟩
    · simp [he]
    · rw [(hdet q a).eq_singleton_of_mem hq']
      exact ih q'

/-- Every deterministic `NFA` is unambiguous. -/
theorem IsDeterministic.isUnambiguous {M : NFA α σ} (hdet : M.IsDeterministic) :
    M.IsUnambiguous := by
  rw [isUnambiguous_iff]
  intro p q w
  refine ⟨fun π₁ π₂ ↦ ?_⟩
  induction w generalizing p with
  | nil =>
    cases π₁
    cases π₂
    rfl
  | cons a u ih =>
    cases π₁ with
    | cons r₁ _ _ _ _ hr₁ rest₁ =>
      cases π₂ with
      | cons r₂ _ _ _ _ hr₂ rest₂ =>
        have hr : r₁ = r₂ := hdet p a hr₁ hr₂
        subst hr
        exact congrArg (Path.cons r₁ p q a u hr₁) (ih r₁ rest₁ rest₂)

/-- Determinism is preserved under `NFA.reindex`. -/
theorem IsDeterministic.reindex {α' : Type u'} {σ' : Type v'} (eα : α ≃ α') (eσ : σ ≃ σ')
    {M : NFA α σ} (hdet : M.IsDeterministic) : (M.reindex eα eσ).IsDeterministic := by
  intro q' a'
  rw [reindex_step]
  exact (hdet (eσ.symm q') (eα.symm a')).image eσ

/-- Maximum mortality threshold `mt_d(n, m)` over all mortal deterministic `NFA`s with `n` states
and `m` letters. -/
noncomputable def maxDetMortalityThreshold (n m : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ M : NFA (Fin m) (Fin n),
    M.IsDeterministic ∧ M.IsMortal ∧ M.mortalityThreshold = t}

/-- Definitional unfolding of `NFA.maxDetMortalityThreshold`. -/
theorem maxDetMortalityThreshold_def (n m : ℕ) :
    maxDetMortalityThreshold n m =
      sSup {t : ℕ | ∃ M : NFA (Fin m) (Fin n),
        M.IsDeterministic ∧ M.IsMortal ∧ M.mortalityThreshold = t} := by
  rfl

end DeterministicDefs

section RystsovBound

variable {α : Type u} {σ : Type v}

private noncomputable def survVec (M : NFA α σ) (w : List α) : σ → ℚ :=
  fun p ↦ by classical exact if (M.evalFrom {p} w).Nonempty then 1 else 0

private theorem survVec_apply (M : NFA α σ) (w : List α) (p : σ)
    [Decidable (M.evalFrom {p} w).Nonempty] :
    survVec M w p = if (M.evalFrom {p} w).Nonempty then 1 else 0 := by
  simp only [survVec]
  split_ifs <;> rfl

private theorem survVec_nil (M : NFA α σ) : survVec M [] = 1 := by
  classical
  ext p
  simp [survVec_apply]

private theorem survVec_of_isMortalWord {M : NFA α σ} {w : List α} (hw : M.IsMortalWord w) :
    survVec M w = 0 := by
  classical
  rw [isMortalWord_iff] at hw
  ext p
  have hemp : M.evalFrom {p} w = ∅ := by
    rw [← Set.subset_empty_iff, ← hw]
    exact evalFrom_mono (Set.subset_univ {p}) w
  simp [survVec_apply, hemp]

private noncomputable def pullLinear (M : NFA α σ) (a : α) : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) where
  toFun f p := by classical exact if h : (M.step p a).Nonempty then f h.some else 0
  map_add' f g := by
    ext p
    dsimp
    split_ifs <;> simp
  map_smul' c f := by
    ext p
    dsimp
    split_ifs <;> simp

private theorem pullLinear_survVec {M : NFA α σ} (hdet : M.IsDeterministic) (a : α) (w : List α) :
    pullLinear M a (survVec M w) = survVec M (a :: w) := by
  classical
  ext p
  change (if h : (M.step p a).Nonempty then survVec M w h.some else 0) = survVec M (a :: w) p
  split_ifs with h
  · let q := h.some
    have hsing : M.step p a = {q} := (hdet p a).eq_singleton_of_mem h.some_mem
    change survVec M w q = survVec M (a :: w) p
    rw [survVec_apply, survVec_apply, evalFrom_cons, stepSet_singleton, hsing]
  · have hemp : M.step p a = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [survVec_apply]
    simp [evalFrom_cons, stepSet_singleton, hemp]

private theorem pullLinear_survVec_sub_one {M : NFA α σ} (hdet : M.IsDeterministic)
    (a : α) (u : List α) :
    pullLinear M a (survVec M u - 1) = (survVec M (a :: u) - 1) - (survVec M [a] - 1) := by
  have h1 : survVec M [] = (1 : σ → ℚ) := survVec_nil M
  rw [map_sub, pullLinear_survVec hdet a u, ← h1, pullLinear_survVec hdet a []]
  abel

private noncomputable def diffSpan (M : NFA α σ) (t : ℕ) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ {v : σ → ℚ | ∃ w : List α, w.length ≤ t ∧ v = survVec M w - 1}

private theorem diffSpan_zero (M : NFA α σ) : diffSpan M 0 = ⊥ := by
  rw [diffSpan, Submodule.span_eq_bot]
  rintro v ⟨w, hw, rfl⟩
  have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
  simp [hnil, survVec_nil]

private theorem diffSpan_mono (M : NFA α σ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    diffSpan M t₁ ≤ diffSpan M t₂ :=
  Submodule.span_mono fun _ ⟨w, hw, hv⟩ ↦ ⟨w, hw.trans hle, hv⟩

private theorem diffSpan_le_of_eq_succ {M : NFA α σ} (hdet : M.IsDeterministic) {t : ℕ}
    (hst : diffSpan M (t + 1) ≤ diffSpan M t) :
    ∀ m : ℕ, diffSpan M m ≤ diffSpan M t := by
  have hmap : ∀ a : α, Submodule.map (pullLinear M a) (diffSpan M t) ≤ diffSpan M t := by
    intro a
    rw [Submodule.map_le_iff_le_comap, diffSpan, Submodule.span_le]
    rintro v ⟨u, hu, rfl⟩
    change pullLinear M a (survVec M u - 1) ∈ diffSpan M t
    rw [pullLinear_survVec_sub_one hdet a u]
    apply Submodule.sub_mem
    · exact hst (Submodule.subset_span ⟨a :: u, by simp [hu], rfl⟩)
    · exact hst (Submodule.subset_span ⟨[a], by simp, rfl⟩)
  intro m
  induction m with
  | zero =>
    rw [diffSpan_zero]
    exact bot_le
  | succ k ih =>
    rw [diffSpan, Submodule.span_le]
    rintro v ⟨w, hw, rfl⟩
    cases w with
    | nil => simp [survVec_nil]
    | cons a u =>
      have hu : u.length ≤ k := by simpa using hw
      have hid : survVec M (a :: u) - 1 =
          pullLinear M a (survVec M u - 1) + (survVec M [a] - 1) := by
        rw [pullLinear_survVec_sub_one hdet a u]
        abel
      rw [hid]
      apply Submodule.add_mem
      · exact hmap a ⟨survVec M u - 1, ih (Submodule.subset_span ⟨u, hu, rfl⟩), rfl⟩
      · exact hst (Submodule.subset_span ⟨[a], by simp, rfl⟩)

private def vanishSubmodule (S : Finset σ) : Submodule ℚ (σ → ℚ) where
  carrier := {v : σ → ℚ | ∀ s ∈ S, v s = 0}
  add_mem' ha hb s hs := by simp [ha s hs, hb s hs]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha s hs := by simp [ha s hs]

private theorem finrank_vanishSubmodule [Fintype σ] (S : Finset σ) :
    Module.finrank ℚ (vanishSubmodule S) = Fintype.card σ - S.card := by
  classical
  let e : vanishSubmodule S ≃ₗ[ℚ] (↥(Sᶜ : Finset σ) → ℚ) :=
    { toFun := fun v x ↦ v.val x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦
        ⟨fun x ↦ if hx : x ∈ S then 0 else g ⟨x, Finset.mem_compl.mpr hx⟩,
          fun s hs ↦ by simp [hs]⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun x ↦ by
        by_cases hx : x ∈ S
        · simp [hx, v.property x hx]
        · simp [hx]
      right_inv := fun g ↦ funext fun ⟨x, hx⟩ ↦ by
        have hx' : x ∉ S := Finset.mem_compl.mp hx
        simp [hx'] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi (R := ℚ), Fintype.card_coe, Finset.card_compl]

private theorem exists_eq_step_of_mono_bounded {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hmono : ∀ t, f t ≤ f (t + 1)) {d : ℕ} (hbd : f (d + 1) ≤ d) :
    ∃ t ≤ d, f t = f (t + 1) := by
  induction d with
  | zero =>
    exact ⟨0, le_rfl, by omega⟩
  | succ d ih =>
    by_cases heq : f (d + 1) = f (d + 1 + 1)
    · exact ⟨d + 1, le_rfl, heq⟩
    · have hlt : f (d + 1) < f (d + 1 + 1) := lt_of_le_of_ne (hmono (d + 1)) heq
      obtain ⟨t, htd, hft⟩ := ih (by omega)
      exact ⟨t, htd.trans (Nat.le_succ d), hft⟩

private noncomputable def evalFinset [Fintype σ] (M : NFA α σ) (S : Finset σ) (w : List α) :
    Finset σ :=
  by classical exact Finset.univ.filter (· ∈ M.evalFrom (↑S : Set σ) w)

private theorem mem_evalFinset [Fintype σ] (M : NFA α σ) (S : Finset σ) (w : List α) (q : σ) :
    q ∈ evalFinset M S w ↔ q ∈ M.evalFrom (↑S : Set σ) w := by
  classical
  simp only [evalFinset]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q))

private theorem card_evalFinset_le [Fintype σ] {M : NFA α σ}
    (hdet : M.IsDeterministic) (S : Finset σ) (w : List α) :
    (evalFinset M S w).card ≤ S.card := by
  classical
  let g : {q : σ // q ∈ M.evalFrom (↑S : Set σ) w} → S := fun q ↦ by
    have hq : ∃ s ∈ (↑S : Set σ), q.val ∈ M.evalFrom {s} w := mem_evalFrom_iff_exists.mp q.property
    exact ⟨hq.choose, hq.choose_spec.1⟩
  have hinj : Function.Injective g := by
    intro q₁ q₂ h
    have hs : (g q₁).val = (g q₂).val := congrArg Subtype.val h
    have h₁ : q₁.val ∈ M.evalFrom {(g q₁).val} w :=
      (mem_evalFrom_iff_exists.mp q₁.property).choose_spec.2
    have h₂ : q₂.val ∈ M.evalFrom {(g q₁).val} w := by
      rw [hs]
      exact (mem_evalFrom_iff_exists.mp q₂.property).choose_spec.2
    exact Subtype.ext (hdet.evalFrom_singleton_subsingleton (g q₁).val w h₁ h₂)
  have hcard := Fintype.card_le_of_injective g hinj
  have hconv : Fintype.card {q : σ // q ∈ M.evalFrom (↑S : Set σ) w} =
      (evalFinset M S w).card := by
    rw [← Fintype.card_coe (evalFinset M S w)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun q ↦ (mem_evalFinset M S w q).symm)
  rw [hconv, Fintype.card_coe] at hcard
  exact hcard

private theorem exists_short_word_card_lt [Fintype σ] {M : NFA α σ}
    (hdet : M.IsDeterministic) (hM : M.IsMortal) {S : Finset σ} (hS : S.Nonempty) :
    ∃ u : List α, u.length ≤ Fintype.card σ - S.card + 1 ∧
      (evalFinset M S u).card < S.card := by
  classical
  let d := Fintype.card σ - S.card
  by_contra! hno
  -- Step 1: If no word of length ≤ d + 1 shrinks S, then every difference vector of length ≤ d + 1
  -- vanishes on S.
  have hsub : diffSpan M (d + 1) ≤ vanishSubmodule S := by
    rw [diffSpan, Submodule.span_le]
    rintro v ⟨u, hu, rfl⟩ s hs
    have hsurv : (M.evalFrom {s} u).Nonempty := by
      by_contra hemp
      have hemp' : M.evalFrom {s} u = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
      have hsub_erase : evalFinset M S u ⊆ evalFinset M (S.erase s) u := by
        intro q hq
        rw [mem_evalFinset] at hq ⊢
        rcases mem_evalFrom_iff_exists.mp hq with ⟨p, hp, hpq⟩
        have hps : p ≠ s := by
          rintro rfl
          rw [hemp'] at hpq
          exact hpq
        exact mem_evalFrom_iff_exists.mpr ⟨p, Finset.mem_erase.mpr ⟨hps, hp⟩, hpq⟩
      have hle1 : (evalFinset M S u).card ≤ (evalFinset M (S.erase s) u).card :=
        Finset.card_le_card hsub_erase
      have hle2 := card_evalFinset_le hdet (S.erase s) u
      have hlt : (S.erase s).card < S.card := Finset.card_erase_lt_of_mem hs
      have hge := hno u hu
      omega
    simp [survVec_apply, hsurv]
  -- Step 2: Because dim(vanishSubmodule S) = d, the ascending chain diffSpan M t stabilizes
  -- within t ≤ d, hence stabilizes for all lengths.
  have hf0 : Module.finrank ℚ (diffSpan M 0) = 0 := by simp [diffSpan_zero]
  have hmono : ∀ t, Module.finrank ℚ (diffSpan M t) ≤ Module.finrank ℚ (diffSpan M (t + 1)) :=
    fun t ↦ Submodule.finrank_mono (diffSpan_mono M (Nat.le_succ t))
  have hbd : Module.finrank ℚ (diffSpan M (d + 1)) ≤ d := by
    calc Module.finrank ℚ (diffSpan M (d + 1))
        ≤ Module.finrank ℚ (vanishSubmodule S) := Submodule.finrank_mono hsub
      _ = d := finrank_vanishSubmodule S
  obtain ⟨t, htd, hft⟩ := exists_eq_step_of_mono_bounded hf0 hmono hbd
  have heq : diffSpan M t = diffSpan M (t + 1) :=
    Submodule.eq_of_le_of_finrank_eq (diffSpan_mono M (Nat.le_succ t)) hft
  have hall := diffSpan_le_of_eq_succ hdet heq.symm.le
  -- Step 3: Evaluating at a mortal word w gives -1 ∈ vanishSubmodule S, contradicting S.Nonempty.
  rw [isMortal_iff] at hM
  rcases hM with ⟨w, hw⟩
  have hmem : survVec M w - 1 ∈ vanishSubmodule S :=
    ((hall w.length).trans ((diffSpan_mono M (by omega : t ≤ d + 1)).trans hsub))
      (Submodule.subset_span ⟨w, le_rfl, rfl⟩)
  rcases hS with ⟨s₀, hs₀⟩
  have hs0_zero : (survVec M w - 1) s₀ = 0 := hmem s₀ hs₀
  rw [survVec_of_isMortalWord hw] at hs0_zero
  norm_num at hs0_zero

private theorem exists_kill_subset_le [Fintype σ] {M : NFA α σ}
    (hdet : M.IsDeterministic) (hM : M.IsMortal) :
    ∀ k : ℕ, ∀ S : Finset σ, S.card ≤ k → k ≤ Fintype.card σ →
      ∃ w : List α,
        w.length ≤ ∑ j ∈ Finset.Icc 1 k, (Fintype.card σ - j + 1) ∧
        M.evalFrom (↑S : Set σ) w = ∅
  | 0, S, hSk, _ => by
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSk)
    exact ⟨[], by simp, by simp [hS0]⟩
  | k + 1, S, hSk, hkN => by
    by_cases hle : S.card ≤ k
    · obtain ⟨w, hwlen, hw⟩ := exists_kill_subset_le hdet hM k S hle (by omega)
      refine ⟨w, hwlen.trans ?_, hw⟩
      exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.le_succ k))
    · have hScard : S.card = k + 1 := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hulen, hult⟩ := exists_short_word_card_lt hdet hM hSne
      let S' : Finset σ := evalFinset M S u
      have hS'le : S'.card ≤ k := by
        change (evalFinset M S u).card ≤ k
        omega
      have hcoe : (↑S' : Set σ) = M.evalFrom (↑S : Set σ) u := by
        ext q
        exact mem_evalFinset M S u q
      obtain ⟨v, hvlen, hv⟩ := exists_kill_subset_le hdet hM k S' hS'le (by omega)
      refine ⟨u ++ v, ?_, by rw [evalFrom_append, ← hcoe, hv]⟩
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [List.length_append, hIcc, Finset.sum_insert hnotMem, ← hScard]
      omega

private theorem sum_sub_add_one_eq (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n - j + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbij : ∑ j ∈ Finset.Icc 1 (n + 1), (n + 1 - j + 1) =
        (n + 1) + ∑ j ∈ Finset.Icc 1 n, (n - j + 1) := by
      have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift : ∑ j ∈ Finset.Icc 2 (n + 1), (n + 1 - j + 1) =
          ∑ i ∈ Finset.Icc 1 n, (n - i + 1) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Icc] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_Icc] at hj₁ hj₂
          omega
        · intro i hi
          simp only [Finset.mem_Icc] at hi
          exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          omega
      rw [hshift]
      omega
    rw [hbij, ih]
    let m := n * (n + 1)
    have hmul : (n + 1) * (n + 1 + 1) = 2 * (n + 1) + m := by ring
    change n + 1 + m / 2 = (n + 1) * (n + 1 + 1) / 2
    rw [hmul]
    omega

/-- **Rystsov's Deterministic Mortality Upper Bound**: Every mortal deterministic `NFA` on a finite
state space `σ` of cardinality `n = Fintype.card σ` has mortality threshold at most
`n * (n + 1) / 2`. -/
theorem mortalityThreshold_le_of_isDeterministic [Fintype σ] {M : NFA α σ}
    (hdet : M.IsDeterministic) (hM : M.IsMortal) :
    M.mortalityThreshold ≤ Fintype.card σ * (Fintype.card σ + 1) / 2 := by
  obtain ⟨w, hwlen, hw⟩ := exists_kill_subset_le hdet hM (Fintype.card σ) Finset.univ
    (by simp) le_rfl
  have hmort : M.IsMortalWord w := by simpa using hw
  exact (mortalityThreshold_le_of_isMortalWord hmort).trans
    (hwlen.trans (sum_sub_add_one_eq (Fintype.card σ)).le)

/-- Any mortal deterministic `NFA` with `n` states and `m` letters has mortality threshold at most
`maxDetMortalityThreshold n m`. -/
theorem mortalityThreshold_le_maxDetMortalityThreshold [Fintype α] [Fintype σ]
    {n m : ℕ} (hn : Fintype.card σ = n) (hm : Fintype.card α = m)
    {M : NFA α σ} (hdet : M.IsDeterministic) (hM : M.IsMortal) :
    M.mortalityThreshold ≤ maxDetMortalityThreshold n m := by
  have eα : α ≃ Fin m := Fintype.equivFinOfCardEq hm
  have eσ : σ ≃ Fin n := Fintype.equivFinOfCardEq hn
  have hbdd : BddAbove {t : ℕ | ∃ M' : NFA (Fin m) (Fin n),
      M'.IsDeterministic ∧ M'.IsMortal ∧ M'.mortalityThreshold = t} := by
    refine ⟨n * (n + 1) / 2, ?_⟩
    rintro t ⟨M', hdet', hM', rfl⟩
    simpa [Fintype.card_fin] using mortalityThreshold_le_of_isDeterministic hdet' hM'
  exact le_csSup hbdd ⟨M.reindex eα eσ, hdet.reindex eα eσ,
    (isMortal_reindex_iff eα eσ M).mpr hM, mortalityThreshold_reindex eα eσ M⟩

/-- For all `n` and `m`, `maxDetMortalityThreshold n m ≤ n * (n + 1) / 2`. -/
theorem maxDetMortalityThreshold_le (n m : ℕ) :
    maxDetMortalityThreshold n m ≤ n * (n + 1) / 2 := by
  rw [maxDetMortalityThreshold_def]
  let S := {t : ℕ | ∃ M : NFA (Fin m) (Fin n),
    M.IsDeterministic ∧ M.IsMortal ∧ M.mortalityThreshold = t}
  rcases Set.eq_empty_or_nonempty S with he | hne
  · change sSup S ≤ _
    rw [he, sSup_empty]
    exact Nat.zero_le _
  · refine csSup_le hne ?_
    rintro t ⟨M, hdet, hM, rfl⟩
    simpa [Fintype.card_fin] using mortalityThreshold_le_of_isDeterministic hdet hM

/-- Deterministic mortality thresholds never exceed general NFA mortality thresholds. -/
theorem maxDetMortalityThreshold_le_maxMortalityThreshold (n m : ℕ) :
    maxDetMortalityThreshold n m ≤ maxMortalityThreshold n m := by
  rw [maxDetMortalityThreshold_def]
  let S := {t : ℕ | ∃ M : NFA (Fin m) (Fin n),
    M.IsDeterministic ∧ M.IsMortal ∧ M.mortalityThreshold = t}
  rcases Set.eq_empty_or_nonempty S with he | hne
  · change sSup S ≤ _
    rw [he, sSup_empty]
    exact Nat.zero_le _
  · refine csSup_le hne ?_
    rintro t ⟨M, _, hM, rfl⟩
    exact mortalityThreshold_le_maxMortalityThreshold (Fintype.card_fin n) (Fintype.card_fin m) hM

/-- Rystsov's `n`-state, `n`-letter partial deterministic `NFA`: symbol `0` deletes state `0` and
fixes all `i > 0`, while symbol `j > 0` transposes `j - 1` and `j`. -/
def rystsovNFA (n : ℕ) : NFA (Fin n) (Fin n) :=
  ofPartialStep fun i j ↦
    if j.val = 0 then
      if i.val = 0 then none else some i
    else
      some (Equiv.swap ⟨j.val - 1, by omega⟩ j i)

/-- `rystsovNFA n` is deterministic. -/
theorem isDeterministic_rystsovNFA (n : ℕ) : (rystsovNFA n).IsDeterministic :=
  isDeterministic_ofPartialStep _

private noncomputable def rystsovPotential {n : ℕ} (S : Set (Fin n)) : ℕ := by
  classical exact ∑ i : Fin n, if i ∈ S then i.val + 1 else 0

private theorem rystsovPotential_eq_sum {n : ℕ} (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    rystsovPotential S = ∑ i : Fin n, if i ∈ S then i.val + 1 else 0 := by
  simp only [rystsovPotential]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

private theorem rystsovPotential_univ (n : ℕ) :
    rystsovPotential (Set.univ : Set (Fin n)) = n * (n + 1) / 2 := by
  classical
  have hsum : ∀ m : ℕ, ∑ i : Fin m, (i.val + 1) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      let p := m * (m + 1)
      have hmul : (m + 1) * (m + 1 + 1) = p + 2 * (m + 1) := by ring
      change p / 2 + (m + 1) = (m + 1) * (m + 1 + 1) / 2
      rw [hmul]
      omega
  rw [rystsovPotential_eq_sum]
  simpa using hsum n

private theorem rystsovPotential_empty (n : ℕ) :
    rystsovPotential (∅ : Set (Fin n)) = 0 := by
  classical
  rw [rystsovPotential_eq_sum]
  simp

private theorem rystsovPotential_stepSet_ge {n : ℕ} (S : Set (Fin n)) (j : Fin n) :
    rystsovPotential S ≤ rystsovPotential ((rystsovNFA n).stepSet S j) + 1 := by
  classical
  let fS : Fin n → ℕ := fun i ↦ if i ∈ S then i.val + 1 else 0
  let fT : Fin n → ℕ := fun i ↦ if i ∈ (rystsovNFA n).stepSet S j then i.val + 1 else 0
  have hLHS : rystsovPotential S = ∑ i : Fin n, fS i := rystsovPotential_eq_sum S
  have hRHS : rystsovPotential ((rystsovNFA n).stepSet S j) = ∑ i : Fin n, fT i :=
    rystsovPotential_eq_sum _
  rw [hLHS, hRHS]
  by_cases hj : j.val = 0
  -- Step 1: Letter 0 can delete only state 0 (weight 1), preserving all i ≠ 0.
  · let z : Fin n := ⟨0, by omega⟩
    have hle_other : ∀ i ∈ Finset.univ.erase z, fS i ≤ fT i := by
      intro i hi
      have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
      have hi0 : i.val ≠ 0 := fun h0 ↦ hiz (Fin.ext h0)
      by_cases hiS : i ∈ S
      · have hiT : i ∈ (rystsovNFA n).stepSet S j :=
          mem_stepSet.mpr ⟨i, hiS, by simp [rystsovNFA, hj, hi0]⟩
        simp [fS, fT, hiS, hiT]
      · simp [fS, hiS]
    have hs1 := (Finset.add_sum_erase Finset.univ fS (Finset.mem_univ z)).symm
    have hs2 := (Finset.add_sum_erase Finset.univ fT (Finset.mem_univ z)).symm
    have hfSz : fS z ≤ 1 := by
      simp only [fS, z]
      split_ifs <;> omega
    have herase := Finset.sum_le_sum hle_other
    omega
  -- Step 2: Letter j > 0 swaps j - 1 and j, decreasing the potential by 1 only when j ∈ S and
  -- j - 1 ∉ S.
  · let jprev : Fin n := ⟨j.val - 1, by omega⟩
    let τ : Fin n ≃ Fin n := Equiv.swap jprev j
    have hmem : ∀ k : Fin n, k ∈ (rystsovNFA n).stepSet S j ↔ τ k ∈ S := by
      intro k
      simp only [mem_stepSet, rystsovNFA, ofPartialStep_step, Set.mem_ofPred_eq, hj,
        ↓reduceIte, Option.some.injEq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        change τ (τ i) ∈ S
        simpa [τ] using hi
      · intro hτk
        exact ⟨τ k, hτk, by change τ (τ k) = k; simp [τ]⟩
    have hsumT : ∑ k : Fin n, fT k = ∑ i : Fin n, (if i ∈ S then (τ i).val + 1 else 0) := by
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmi : τ i ∈ (rystsovNFA n).stepSet S j ↔ i ∈ S := by
        rw [hmem (τ i)]
        simp [τ]
      simp [fT, hmi]
    rw [hsumT]
    by_cases hjS : j ∈ S
    · by_cases hjpS : jprev ∈ S
      · have heq : (∑ i : Fin n, fS i) = ∑ i : Fin n, (if i ∈ S then (τ i).val + 1 else 0) := by
          rw [← Equiv.sum_comp τ (fun i ↦ if i ∈ S then (τ i).val + 1 else 0)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hττ : τ (τ i) = i := by simp [τ]
          rw [hττ]
          by_cases h1 : i = jprev
          · rw [h1]
            have : τ jprev = j := Equiv.swap_apply_left jprev j
            simp [fS, this, hjS, hjpS]
          · by_cases h2 : i = j
            · rw [h2]
              have : τ j = jprev := Equiv.swap_apply_right jprev j
              simp [fS, this, hjS, hjpS]
            · have : τ i = i := Equiv.swap_apply_of_ne_of_ne h1 h2
              simp [fS, this]
        omega
      · let g : Fin n → ℕ := fun i ↦ if i ∈ S then (τ i).val + 1 else 0
        have hs1 := (Finset.add_sum_erase Finset.univ fS (Finset.mem_univ j)).symm
        have hs2 := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)).symm
        have herase : ∑ i ∈ Finset.univ.erase j, fS i ≤ ∑ i ∈ Finset.univ.erase j, g i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          by_cases hiS : i ∈ S
          · have hijp : i ≠ jprev := fun h ↦ hjpS (h ▸ hiS)
            have hfix : τ i = i := Equiv.swap_apply_of_ne_of_ne hijp hij
            simp [fS, g, hiS, hfix]
          · simp [fS, g, hiS]
        have hfj : fS j = j.val + 1 := by simp [fS, hjS]
        have hgj : g j = j.val := by
          have : τ j = jprev := Equiv.swap_apply_right jprev j
          simp only [g, hjS, ↓reduceIte, this, jprev]
          omega
        change ∑ i : Fin n, fS i ≤ (∑ i : Fin n, g i) + 1
        omega
    · have hle : ∀ i ∈ Finset.univ, fS i ≤ (if i ∈ S then (τ i).val + 1 else 0) := by
        intro i _
        by_cases hiS : i ∈ S
        · by_cases h1 : i = jprev
          · subst h1
            have : τ jprev = j := Equiv.swap_apply_left jprev j
            simp only [fS, hiS, ↓reduceIte, this, jprev]
            omega
          · have h2 : i ≠ j := fun h ↦ hjS (h ▸ hiS)
            have : τ i = i := Equiv.swap_apply_of_ne_of_ne h1 h2
            simp [fS, hiS, this]
        · simp [fS, hiS]
      have := Finset.sum_le_sum hle
      omega

/-- For every `n ≥ 1`, `rystsovNFA n` is mortal. -/
theorem isMortal_rystsovNFA {n : ℕ} (hn : 1 ≤ n) : (rystsovNFA n).IsMortal := by
  -- Step 1: Inductively construct words u_m killing {0, ..., m} while fixing all i > m.
  have hpref : ∀ m < n, ∃ u : List (Fin n),
      (∀ i : Fin n, i.val ≤ m → (rystsovNFA n).evalFrom {i} u = ∅) ∧
      (∀ i : Fin n, m < i.val → (rystsovNFA n).evalFrom {i} u = {i}) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨[⟨0, hn⟩], fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero hi
        ext k
        simp [rystsovNFA, hi0]
      · have hi0 : i.val ≠ 0 := by omega
        ext k
        simp [rystsovNFA, hi0, eq_comm]
    | succ m ih =>
      obtain ⟨u, hkill, hfix⟩ := ih (by omega)
      let sym : Fin n := ⟨m + 1, hm⟩
      refine ⟨u ++ [sym] ++ u, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases hle : i.val ≤ m
        · simp [evalFrom_append, hkill i hle]
        · have him : i = sym := Fin.ext (by simp [sym]; omega)
          have hstep : (rystsovNFA n).step i sym = {⟨m, by omega⟩} := by
            ext k
            simp [rystsovNFA, him, sym, eq_comm]
          rw [List.append_assoc, evalFrom_append, hfix i (by omega),
            List.singleton_append, evalFrom_cons, stepSet_singleton, hstep,
            hkill ⟨m, by omega⟩ le_rfl]
      · have hstep : (rystsovNFA n).step i sym = {i} := by
          ext k
          have hne1 : i ≠ ⟨m, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          have hne2 : i ≠ sym :=
            fun h ↦ by have := congrArg Fin.val h; simp [sym] at this; omega
          simp [rystsovNFA, sym, Equiv.swap_apply_of_ne_of_ne hne1 hne2, eq_comm]
        rw [List.append_assoc, evalFrom_append, hfix i (by omega),
          List.singleton_append, evalFrom_cons, stepSet_singleton, hstep, hfix i (by omega)]
  -- Step 2: Evaluating from Set.univ along u_{n-1} kills every state.
  obtain ⟨u, hkill, _⟩ := hpref (n - 1) (by omega)
  rw [isMortal_iff]
  refine ⟨u, ?_⟩
  rw [isMortalWord_iff, Set.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_evalFrom_iff_exists] at hk
  rcases hk with ⟨i, _, hik⟩
  rw [hkill i (by omega)] at hik
  exact hik

private theorem rystsovPotential_evalFrom_ge {n : ℕ} (S : Set (Fin n)) (w : List (Fin n)) :
    rystsovPotential S ≤ rystsovPotential ((rystsovNFA n).evalFrom S w) + w.length := by
  induction w generalizing S with
  | nil => simp
  | cons j w ih =>
    have h1 := rystsovPotential_stepSet_ge S j
    have h2 := ih ((rystsovNFA n).stepSet S j)
    simp only [evalFrom_cons, List.length_cons]
    omega

/-- For every `n ≥ 1`, `rystsovNFA n` has exact mortality threshold `n * (n + 1) / 2`. -/
theorem mortalityThreshold_rystsovNFA {n : ℕ} (hn : 1 ≤ n) :
    (rystsovNFA n).mortalityThreshold = n * (n + 1) / 2 := by
  apply le_antisymm
  · simpa [Fintype.card_fin] using
      mortalityThreshold_le_of_isDeterministic (isDeterministic_rystsovNFA n)
        (isMortal_rystsovNFA hn)
  · rw [le_mortalityThreshold_iff (isMortal_rystsovNFA hn)]
    intro w hw
    have hpot := rystsovPotential_evalFrom_ge (Set.univ : Set (Fin n)) w
    rw [isMortalWord_iff] at hw
    rw [rystsovPotential_univ, hw, rystsovPotential_empty] at hpot
    omega

/-- **Tightness of Rystsov's Bound**: For every `n ≥ 1`,
`maxDetMortalityThreshold n n = n * (n + 1) / 2`. -/
theorem maxDetMortalityThreshold_self {n : ℕ} (hn : 1 ≤ n) :
    maxDetMortalityThreshold n n = n * (n + 1) / 2 := by
  apply le_antisymm (maxDetMortalityThreshold_le n n)
  calc n * (n + 1) / 2
      = (rystsovNFA n).mortalityThreshold := (mortalityThreshold_rystsovNFA hn).symm
    _ ≤ maxDetMortalityThreshold n n :=
      mortalityThreshold_le_maxDetMortalityThreshold (Fintype.card_fin n) (Fintype.card_fin n)
        (isDeterministic_rystsovNFA n) (isMortal_rystsovNFA hn)

end RystsovBound

end NFA

namespace Matrix

/-- The exponent of a square matrix `A` is the smallest positive power `k > 0` such that every
entry of `A ^ k` is strictly positive (defaulting to `0` if no such power exists). -/
noncomputable def primitiveExponent {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [LT R] (A : Matrix n n R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ i j : n, 0 < (A ^ k) i j}

/-- Definitional unfolding of `Matrix.primitiveExponent`. -/
theorem primitiveExponent_def {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [LT R] (A : Matrix n n R) :
    A.primitiveExponent = sInf {k : ℕ | 0 < k ∧ ∀ i j : n, 0 < (A ^ k) i j} := by
  rfl

end Matrix

namespace DFA

section SynchronizationAndPrimitivity

variable {α : Type u} {σ : Type v}

/-- A complete `DFA` is strongly connected if every state is reachable from every state by some
input word. -/
def IsStronglyConnected (M : DFA α σ) : Prop :=
  ∀ p q : σ, ∃ w : List α, M.evalFrom p w = q

/-- Definitional unfolding of `DFA.IsStronglyConnected`. -/
theorem isStronglyConnected_def (M : DFA α σ) :
    M.IsStronglyConnected = ∀ p q : σ, ∃ w : List α, M.evalFrom p w = q := by
  rfl

/-- Characterization of `DFA.IsStronglyConnected`. -/
@[simp]
theorem isStronglyConnected_iff {M : DFA α σ} :
    M.IsStronglyConnected ↔ ∀ p q : σ, ∃ w : List α, M.evalFrom p w = q := by
  rfl

/-- A word `w` is synchronizing to state `q` in a complete `DFA` `M` if `M.evalFrom p w = q` for
every state `p`. -/
def IsSynchronizingWordTo (M : DFA α σ) (w : List α) (q : σ) : Prop :=
  ∀ p : σ, M.evalFrom p w = q

/-- Definitional unfolding of `DFA.IsSynchronizingWordTo`. -/
theorem isSynchronizingWordTo_def (M : DFA α σ) (w : List α) (q : σ) :
    M.IsSynchronizingWordTo w q = ∀ p : σ, M.evalFrom p w = q := by
  rfl

/-- Characterization of `DFA.IsSynchronizingWordTo`. -/
@[simp]
theorem isSynchronizingWordTo_iff {M : DFA α σ} {w : List α} {q : σ} :
    M.IsSynchronizingWordTo w q ↔ ∀ p : σ, M.evalFrom p w = q := by
  rfl

/-- A word `w` is synchronizing for a complete `DFA` `M` if there exists a target state `q` to
which `w` maps every state. -/
def IsSynchronizingWord (M : DFA α σ) (w : List α) : Prop :=
  ∃ q : σ, M.IsSynchronizingWordTo w q

/-- Definitional unfolding of `DFA.IsSynchronizingWord`. -/
theorem isSynchronizingWord_def (M : DFA α σ) (w : List α) :
    M.IsSynchronizingWord w = ∃ q : σ, M.IsSynchronizingWordTo w q := by
  rfl

/-- Characterization of `DFA.IsSynchronizingWord`. -/
@[simp]
theorem isSynchronizingWord_iff {M : DFA α σ} {w : List α} :
    M.IsSynchronizingWord w ↔ ∃ q : σ, M.IsSynchronizingWordTo w q := by
  rfl

/-- A complete `DFA` `M` is synchronizing if it admits at least one synchronizing word. -/
def IsSynchronizing (M : DFA α σ) : Prop :=
  ∃ w : List α, M.IsSynchronizingWord w

/-- Definitional unfolding of `DFA.IsSynchronizing`. -/
theorem isSynchronizing_def (M : DFA α σ) :
    M.IsSynchronizing = ∃ w : List α, M.IsSynchronizingWord w := by
  rfl

/-- Characterization of `DFA.IsSynchronizing`. -/
@[simp]
theorem isSynchronizing_iff {M : DFA α σ} :
    M.IsSynchronizing ↔ ∃ w : List α, M.IsSynchronizingWord w := by
  rfl

/-- The reset threshold of a complete `DFA` `M` is the minimum length of a synchronizing word
for `M` (defaulting to `0` if `M` is not synchronizing). -/
noncomputable def resetThreshold (M : DFA α σ) : ℕ :=
  sInf {k : ℕ | ∃ w : List α, w.length = k ∧ M.IsSynchronizingWord w}

/-- Definitional unfolding of `DFA.resetThreshold`. -/
theorem resetThreshold_def (M : DFA α σ) :
    M.resetThreshold = sInf {k : ℕ | ∃ w : List α, w.length = k ∧ M.IsSynchronizingWord w} := by
  rfl

/-- Every synchronizing `DFA` admits a synchronizing word of length equal to `M.resetThreshold`. -/
theorem exists_isSynchronizingWord_length_eq {M : DFA α σ} (hsync : M.IsSynchronizing) :
    ∃ w : List α, w.length = M.resetThreshold ∧ M.IsSynchronizingWord w := by
  rcases hsync with ⟨w₀, hw₀⟩
  exact Nat.sInf_mem (s := {k : ℕ | ∃ w : List α, w.length = k ∧ M.IsSynchronizingWord w})
    ⟨w₀.length, w₀, rfl, hw₀⟩

/-- The `{0, 1}` transition matrix of symbol `a` in a complete `DFA` `M`. -/
def letterMatrix {R : Type*} [Zero R] [One R] [DecidableEq σ] (M : DFA α σ) (a : α) :
    Matrix σ σ R :=
  Matrix.of fun i j ↦ if M.step i a = j then 1 else 0

/-- Entrywise evaluation of `DFA.letterMatrix`. -/
@[simp]
theorem letterMatrix_apply {R : Type*} [Zero R] [One R] [DecidableEq σ] (M : DFA α σ)
    (a : α) (i j : σ) :
    M.letterMatrix (R := R) a i j = if M.step i a = j then 1 else 0 := by
  rfl

/-- The sum of transition matrices over all input symbols of a complete `DFA` `M`. -/
def sumMatrix (R : Type*) [AddCommMonoid R] [One R] [Fintype α] [DecidableEq σ]
    (M : DFA α σ) : Matrix σ σ R :=
  ∑ a : α, M.letterMatrix (R := R) a

/-- Definitional unfolding of `DFA.sumMatrix`. -/
theorem sumMatrix_def (R : Type*) [AddCommMonoid R] [One R] [Fintype α] [DecidableEq σ]
    (M : DFA α σ) :
    M.sumMatrix R = ∑ a : α, M.letterMatrix (R := R) a := by
  rfl

private theorem sumMatrix_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype α] [DecidableEq σ] (M : DFA α σ) (i j : σ) :
    0 ≤ M.sumMatrix R i j := by
  rw [sumMatrix_def, Matrix.sum_apply]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [letterMatrix_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem sumMatrix_pow_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype α] [Fintype σ] [DecidableEq σ] (M : DFA α σ) (k : ℕ) (i j : σ) :
    0 ≤ ((M.sumMatrix R) ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih i r) (sumMatrix_nonneg M r j)

private theorem sumMatrix_step_pos {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] [Fintype α] [DecidableEq σ] (M : DFA α σ) (a : α) (i : σ) :
    0 < M.sumMatrix R i (M.step i a) := by
  rw [sumMatrix_def, Matrix.sum_apply]
  have hle : M.letterMatrix (R := R) a i (M.step i a) ≤
      ∑ b : α, M.letterMatrix (R := R) b i (M.step i a) := by
    refine Finset.single_le_sum (f := fun b : α ↦ M.letterMatrix (R := R) b i (M.step i a))
      (fun b _ ↦ ?_) (Finset.mem_univ a)
    rw [letterMatrix_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have h1 : M.letterMatrix (R := R) a i (M.step i a) = 1 := by simp
  exact zero_lt_one.trans_le (h1 ▸ hle)

private theorem sumMatrix_pow_pos_of_evalFrom {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) (w : List α) (i : σ) :
    0 < ((M.sumMatrix R) ^ w.length) i (M.evalFrom i w) := by
  induction w generalizing i with
  | nil =>
    simp
  | cons a w ih =>
    rw [List.length_cons, Nat.add_comm, pow_add, pow_one, Matrix.mul_apply, evalFrom_cons]
    have hterm : 0 < M.sumMatrix R i (M.step i a) *
        ((M.sumMatrix R) ^ w.length) (M.step i a) (M.evalFrom (M.step i a) w) :=
      mul_pos (sumMatrix_step_pos M a i) (ih (M.step i a))
    have hle : M.sumMatrix R i (M.step i a) *
          ((M.sumMatrix R) ^ w.length) (M.step i a) (M.evalFrom (M.step i a) w) ≤
        ∑ r : σ, M.sumMatrix R i r *
          ((M.sumMatrix R) ^ w.length) r (M.evalFrom (M.step i a) w) := by
      refine Finset.single_le_sum
        (f := fun r : σ ↦
          M.sumMatrix R i r * ((M.sumMatrix R) ^ w.length) r (M.evalFrom (M.step i a) w))
        (fun r _ ↦ ?_) (Finset.mem_univ (M.step i a))
      exact mul_nonneg (sumMatrix_nonneg M i r) (sumMatrix_pow_nonneg M w.length r _)
    exact hterm.trans_le hle

private theorem exists_short_path_of_stronglyConnected [Fintype σ] {M : DFA α σ}
    (hsc : M.IsStronglyConnected) (p q : σ) :
    ∃ u : List α, u.length ≤ Fintype.card σ - 1 ∧ M.evalFrom p u = q := by
  have hne : {l : ℕ | ∃ u : List α, u.length = l ∧ M.evalFrom p u = q}.Nonempty := by
    rcases hsc p q with ⟨u, hu⟩
    exact ⟨u.length, u, rfl, hu⟩
  obtain ⟨u, hlen, hu⟩ := Nat.sInf_mem hne
  refine ⟨u, ?_, hu⟩
  by_contra! hgt
  have hcard : Fintype.card σ ≤ u.length := by omega
  obtain ⟨r, a, b, c, rfl, _, hbne, ha, _, hc⟩ := M.evalFrom_split hcard hu
  have hac : M.evalFrom p (a ++ c) = q := by rw [evalFrom_of_append, ha, hc]
  have hmin : sInf {l : ℕ | ∃ v : List α, v.length = l ∧ M.evalFrom p v = q} ≤ (a ++ c).length :=
    Nat.sInf_le ⟨a ++ c, rfl, hac⟩
  have hblen : 0 < b.length := List.length_pos_iff.mpr hbne
  simp only [List.length_append] at hlen hmin
  omega

private theorem sumMatrix_pow_pos_padded {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] [Fintype α] [Nonempty α] [Fintype σ] [DecidableEq σ]
    {M : DFA α σ} (hsc : M.IsStronglyConnected) {w : List α} {q₀ : σ}
    (hw : M.IsSynchronizingWordTo w q₀) (p r : σ) :
    0 < ((M.sumMatrix R) ^ (w.length + (Fintype.card σ - 1))) p r := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨u, hulen, hu⟩ := exists_short_path_of_stronglyConnected hsc q₀ r
  let v := List.replicate (Fintype.card σ - 1 - u.length) a₀ ++ w ++ u
  have hvlen : v.length = w.length + (Fintype.card σ - 1) := by
    simp only [v, List.length_append, List.length_replicate]
    omega
  have hveval : M.evalFrom p v = r := by
    simp only [v, evalFrom_of_append]
    rw [hw _, hu]
  have hpow := sumMatrix_pow_pos_of_evalFrom (R := R) M v p
  rwa [hvlen, hveval] at hpow

/-- For any strongly connected synchronizing `DFA` over a nonempty finite alphabet on a finite
state space, the transition-sum matrix `M.sumMatrix R` is primitive. -/
theorem isPrimitive_sumMatrix {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype α] [Nonempty α] [Fintype σ] [DecidableEq σ]
    {M : DFA α σ} (hsc : M.IsStronglyConnected) (hsync : M.IsSynchronizing) :
    (M.sumMatrix R).IsPrimitive := by
  obtain ⟨w, _, q₀, hw⟩ := exists_isSynchronizingWord_length_eq hsync
  by_cases hpos : 0 < w.length + (Fintype.card σ - 1)
  · exact ⟨sumMatrix_nonneg M, w.length + (Fintype.card σ - 1), hpos,
      fun p r ↦ sumMatrix_pow_pos_padded hsc hw p r⟩
  · refine ⟨sumMatrix_nonneg M, 1, Nat.zero_lt_one, fun p r ↦ ?_⟩
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hcard : Fintype.card σ ≤ 1 := by omega
    have hsub : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hpr : r = M.evalFrom p [a₀] := hsub.elim _ _
    simpa [← hpr] using sumMatrix_pow_pos_of_evalFrom (R := R) M [a₀] p

/-- **Ananichev–Volkov–Gusev Exponent Bound**: For any strongly connected synchronizing `DFA`
over a nonempty finite alphabet with `n = Fintype.card σ ≥ 2` states (`[Nontrivial σ]`), the
primitive exponent of `M.sumMatrix R` is at most `M.resetThreshold + Fintype.card σ - 1`. -/
theorem primitiveExponent_sumMatrix_le {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype α] [Nonempty α] [Fintype σ] [Nontrivial σ] [DecidableEq σ]
    {M : DFA α σ} (hsc : M.IsStronglyConnected) (hsync : M.IsSynchronizing) :
    (M.sumMatrix R).primitiveExponent ≤ M.resetThreshold + Fintype.card σ - 1 := by
  obtain ⟨w, hlen, q₀, hw⟩ := exists_isSynchronizingWord_length_eq hsync
  have hcard : 2 ≤ Fintype.card σ := Fintype.one_lt_card
  have hK_pos : 0 < M.resetThreshold + Fintype.card σ - 1 := by omega
  have hK_eq : M.resetThreshold + Fintype.card σ - 1 = w.length + (Fintype.card σ - 1) := by
    omega
  refine Nat.sInf_le ⟨hK_pos, fun p r ↦ ?_⟩
  rw [hK_eq]
  exact sumMatrix_pow_pos_padded hsc hw p r

end SynchronizationAndPrimitivity

end DFA
