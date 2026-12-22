module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.FactorAvoidance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rubinchik–Shur and Guibas–Odlyzko Bounds for Singleton Factor Avoidance

This module formalizes the exact recurrence and exponential upper bound of Guibas–Odlyzko and
Rubinchik–Shur for the number of length-`n` words avoiding a single nonempty forbidden factor `u`
over an arbitrary finite alphabet `α`.

## Main declarations

- `List.avoidsWordCount`, `List.avoidsWordCount_def`,
  `List.avoidsWordCount_eq_card_filter_avoidsFactorSet`, `List.avoidsWordCount_of_lt`:
  number of length-`n` words over `α` avoiding `u` as a factor, its bridge to `AvoidsFactorSet`,
  and exact evaluation `Fintype.card α ^ n` for `n < u.length`.
- `List.firstTerminatingCount`, `List.firstTerminatingCount_def`,
  `List.firstTerminatingCount_eq_card_filter_avoidsFactorSet`:
  number of length-`n` words over `α` whose only infix occurrence of `u` is as their suffix.
- `List.card_mul_avoidsWordCount_eq`, `List.avoidsWordCount_sub_eq_sum_overlap`:
  the two fundamental exact counting identities relating `avoidsWordCount` and
  `firstTerminatingCount` via one-letter extension and self-overlap of `u`.
- `List.avoidsWordCount_succ_le_sum`:
  universal linear-recurrence upper bound on `avoidsWordCount α u (m + 1)` in terms of the
  preceding `u.length` terms.
- `List.avoidsWordCount_le_rubinchikShur`, `List.maxAvoidsWordCount`,
  `List.maxAvoidsWordCount_le_rubinchikShur`:
  the Rubinchik–Shur exponential upper bound on `avoidsWordCount α u n` and its extremal maximum
  `maxAvoidsWordCount α k n`, together with concrete binary witnesses over `Fin 2`.

## References

* Shay Golan, Arseny M. Shur, *Expected Density of Random Minimizers*, arXiv:2410.16968 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section CountingDefinitions

/-- Number of length-`n` words over a finite alphabet `α` avoiding `u` as a contiguous factor. -/
def avoidsWordCount (α : Type*) [Fintype α] [DecidableEq α] (u : List α) (n : ℕ) : ℕ :=
  ((wordsOfLength α n).filter (fun w ↦ ¬ u <:+: w)).card

/-- Definitional unfolding of `avoidsWordCount`. -/
lemma avoidsWordCount_def (α : Type*) [Fintype α] [DecidableEq α] (u : List α) (n : ℕ) :
    avoidsWordCount α u n = ((wordsOfLength α n).filter (fun w ↦ ¬ u <:+: w)).card :=
  rfl

/-- Bridge from `avoidsWordCount` to `AvoidsFactorSet {u}` in `FactorAvoidance.lean`. -/
lemma avoidsWordCount_eq_card_filter_avoidsFactorSet (α : Type*) [Fintype α] [DecidableEq α]
    (u : List α) (n : ℕ) [DecidablePred (AvoidsFactorSet ({u} : Set (List α)))] :
    avoidsWordCount α u n =
      ((wordsOfLength α n).filter (fun w ↦ AvoidsFactorSet ({u} : Set (List α)) w)).card := by
  rw [avoidsWordCount_def]
  congr 1
  ext w
  simp only [Finset.mem_filter, avoidsFactorSet_iff, Set.mem_singleton_iff, forall_eq]

/-- Any word shorter than `u` automatically avoids `u`, so `avoidsWordCount α u n` equals
`Fintype.card α ^ n` for `n < u.length`. -/
lemma avoidsWordCount_of_lt {α : Type*} [Fintype α] [DecidableEq α] {u : List α} {n : ℕ}
    (hn : n < u.length) :
    avoidsWordCount α u n = Fintype.card α ^ n := by
  rw [avoidsWordCount_def]
  have hfilt : (wordsOfLength α n).filter (fun w ↦ ¬ u <:+: w) = wordsOfLength α n := by
    rw [Finset.filter_eq_self]
    intro w hw hinf
    rw [mem_wordsOfLength] at hw
    have hle := hinf.length_le
    omega
  rw [hfilt, card_wordsOfLength]

/-- For any nonempty forbidden word `u`, the unique empty word avoids `u`. -/
lemma avoidsWordCount_zero_of_ne_nil {α : Type*} [Fintype α] [DecidableEq α]
    {u : List α} (hu : u ≠ []) :
    avoidsWordCount α u 0 = 1 := by
  rw [avoidsWordCount_of_lt (length_pos_of_ne_nil hu), pow_zero]

/-- No word avoids the empty word `[]`. -/
@[simp] lemma avoidsWordCount_nil {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    avoidsWordCount α [] n = 0 := by
  rw [avoidsWordCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ h
  exact h nil_infix

/-- Number of length-`n` words over `α` whose only infix occurrence of `u` is as a suffix. -/
def firstTerminatingCount (α : Type*) [Fintype α] [DecidableEq α] (u : List α) (n : ℕ) : ℕ :=
  ((wordsOfLength α n).filter
    (fun w ↦ u <:+ w ∧ ∀ l < n, l + u.length < n → (w.drop l).take u.length ≠ u)).card

/-- Definitional unfolding of `firstTerminatingCount`. -/
lemma firstTerminatingCount_def (α : Type*) [Fintype α] [DecidableEq α] (u : List α) (n : ℕ) :
    firstTerminatingCount α u n =
      ((wordsOfLength α n).filter
        (fun w ↦ u <:+ w ∧ ∀ l < n, l + u.length < n → (w.drop l).take u.length ≠ u)).card :=
  rfl

private lemma infix_take_pred_iff {α : Type*} {u w : List α} {n : ℕ}
    (hw : w.length = n) (hn : 1 ≤ n) :
    u <:+: w.take (n - 1) ↔
      ∃ l < n, l + u.length < n ∧ (w.drop l).take u.length = u := by
  constructor
  · rintro ⟨a, b, hab⟩
    have hlen_take : (w.take (n - 1)).length = n - 1 := length_take_of_le (by omega)
    have hlen_ab : a.length + u.length + b.length = n - 1 := by
      have := congrArg length hab
      simpa only [length_append, hlen_take] using this
    refine ⟨a.length, by omega, by omega, ?_⟩
    have hsplit : w.take (n - 1) = a ++ (u ++ b) := by
      simpa only [append_assoc] using hab.symm
    have heq1 : ((w.take (n - 1)).drop a.length).take u.length = u := by
      rw [hsplit, drop_left, take_left]
    have heq2 :
        ((w.take (n - 1)).drop a.length).take u.length = (w.drop a.length).take u.length := by
      rw [drop_take, take_take, Nat.min_eq_left (by omega)]
    exact heq2.symm.trans heq1
  · rintro ⟨l, _, hlu, hdt⟩
    have h1 : (w.take (n - 1)).drop l = (w.drop l).take (n - 1 - l) := drop_take
    have h2 : ((w.take (n - 1)).drop l).take u.length = u := by
      rw [h1, take_take, Nat.min_eq_left (by omega), hdt]
    exact h2 ▸ (take_prefix u.length ((w.take (n - 1)).drop l)).isInfix.trans
      (drop_suffix l (w.take (n - 1))).isInfix

/-- For `1 ≤ n`, `firstTerminatingCount α u n` counts length-`n` words ending in `u` whose
length-`(n - 1)` prefix satisfies `AvoidsFactorSet {u}`. -/
lemma firstTerminatingCount_eq_card_filter_avoidsFactorSet (α : Type*) [Fintype α] [DecidableEq α]
    (u : List α) {n : ℕ} (hn : 1 ≤ n)
    [DecidablePred (AvoidsFactorSet ({u} : Set (List α)))] :
    firstTerminatingCount α u n =
      ((wordsOfLength α n).filter
        (fun w ↦ u <:+ w ∧ AvoidsFactorSet ({u} : Set (List α)) (w.take (n - 1)))).card := by
  rw [firstTerminatingCount_def]
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_wordsOfLength, avoidsFactorSet_iff, Set.mem_singleton_iff,
    forall_eq]
  refine and_congr_right fun hw ↦ and_congr_right fun _ ↦ ?_
  rw [infix_take_pred_iff hw hn]
  push Not
  exact Iff.rfl

/-- For `n < u.length`, no word of length `n` has `u` as a suffix, so
`firstTerminatingCount α u n = 0`. -/
lemma firstTerminatingCount_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    {u : List α} {n : ℕ} (hn : n < u.length) :
    firstTerminatingCount α u n = 0 := by
  rw [firstTerminatingCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw ⟨hsuf, _⟩
  rw [mem_wordsOfLength] at hw
  have := hsuf.length_le
  omega

/-- No word of positive length `n + 1` has `[]` only as its suffix. -/
@[simp] lemma firstTerminatingCount_nil_succ {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    firstTerminatingCount α [] (n + 1) = 0 := by
  rw [firstTerminatingCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ ⟨_, hno⟩
  exact hno 0 (Nat.zero_lt_succ n) (by simp) rfl

end CountingDefinitions

section ExactIdentities

private lemma not_infix_take_and_infix_iff {α : Type*} {u w : List α} {n : ℕ}
    (hw : w.length = n + 1) :
    (¬ u <:+: w.take n ∧ u <:+: w) ↔
      (u <:+ w ∧ ∀ l < n + 1, l + u.length < n + 1 → (w.drop l).take u.length ≠ u) := by
  constructor
  · rintro ⟨hnot, ⟨l, r, hlr⟩⟩
    have hlen : l.length + u.length + r.length = n + 1 := by
      have := congrArg length hlr
      simpa only [length_append, hw] using this
    have hr0 : r = [] := by
      by_contra hr_ne
      have hr_pos : 0 < r.length := length_pos_of_ne_nil hr_ne
      have hlu : l.length + u.length ≤ n := by omega
      have hwt : w.take n = l ++ u ++ r.take (n - (l.length + u.length)) := by
        rw [← hlr, take_append, take_of_length_le (by simpa only [length_append] using hlu),
          length_append]
      exact hnot ⟨l, r.take (n - (l.length + u.length)), hwt.symm⟩
    refine ⟨⟨l, by simpa only [hr0, append_nil] using hlr⟩, fun l' hl' hlu' hdt ↦ ?_⟩
    exact hnot ((infix_take_pred_iff hw (Nat.succ_pos n)).mpr ⟨l', hl', hlu', hdt⟩)
  · rintro ⟨hsuf, hno⟩
    refine ⟨fun hinf ↦ ?_, hsuf.isInfix⟩
    obtain ⟨l, hl, hlu, hdt⟩ := (infix_take_pred_iff hw (Nat.succ_pos n)).mp hinf
    exact hno l hl hlu hdt

/-- **First fundamental counting identity**: appending one letter to every length-`n` word avoiding
`u` produces `Fintype.card α * avoidsWordCount α u n` words of length `n + 1`, which partition into
those still avoiding `u` (`avoidsWordCount α u (n + 1)`) and those whose only occurrence of `u` is
as a suffix (`firstTerminatingCount α u (n + 1)`). -/
theorem card_mul_avoidsWordCount_eq (α : Type*) [Fintype α] [DecidableEq α]
    {u : List α} (_hu : u ≠ []) (n : ℕ) :
    Fintype.card α * avoidsWordCount α u n =
      avoidsWordCount α u (n + 1) + firstTerminatingCount α u (n + 1) := by
  classical
  let S := (wordsOfLength α n).filter (fun x ↦ ¬ u <:+: x)
  let T := (wordsOfLength α (n + 1)).filter (fun w ↦ ¬ u <:+: w.take n)
  have hcard_prod :
      (S ×ˢ (Finset.univ : Finset α)).card = Fintype.card α * avoidsWordCount α u n := by
    rw [Finset.card_product, Finset.card_univ, avoidsWordCount_def, Nat.mul_comm]
  have hbij : (S ×ˢ (Finset.univ : Finset α)).card = T.card := by
    refine Finset.card_bij (fun p _ ↦ p.1 ++ [p.2]) ?_ ?_ ?_
    · rintro ⟨x, a⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, mem_wordsOfLength, Finset.mem_univ,
        and_true, S] at hp
      simp only [Finset.mem_filter, mem_wordsOfLength, T]
      refine ⟨by simp only [length_append, length_singleton, hp.1], ?_⟩
      rw [take_append_of_le_length hp.1.ge, take_of_length_le hp.1.le]
      exact hp.2
    · rintro ⟨x₁, a₁⟩ _ ⟨x₂, a₂⟩ _ heq
      have hlen₁ : x₁.length = x₂.length := by
        have := congrArg length heq
        simp only [length_append, length_singleton] at this
        omega
      have hx : x₁ = x₂ := by
        have htake := congrArg (take x₁.length) heq
        rw [take_left, take_append_of_le_length hlen₁.le, take_of_length_le hlen₁.ge] at htake
        exact htake
      subst hx
      have ha : [a₁] = [a₂] := append_cancel_left heq
      exact Prod.ext rfl (singleton_inj.mp ha)
    · intro w hw
      simp only [Finset.mem_filter, mem_wordsOfLength, T] at hw
      have hsplit : w.take n ++ [w[n]'(by omega)] = w := by
        have h1 := take_append_drop n w
        have hdrop : w.drop n = [w[n]'(by omega)] := by
          rw [drop_eq_getElem_cons (by omega), drop_eq_nil_iff.mpr (by omega)]
        rw [hdrop] at h1
        exact h1
      refine ⟨(w.take n, w[n]'(by omega)), ?_, hsplit⟩
      simp only [Finset.mem_product, Finset.mem_filter, mem_wordsOfLength, Finset.mem_univ,
        and_true, S]
      exact ⟨length_take_of_le (by omega), hw.2⟩
  have hpart : T.card = avoidsWordCount α u (n + 1) + firstTerminatingCount α u (n + 1) := by
    have hsplit_T := Finset.card_filter_add_card_filter_not (s := T) (p := fun w ↦ ¬ u <:+: w)
    have hT1 : T.filter (fun w ↦ ¬ u <:+: w) =
        (wordsOfLength α (n + 1)).filter (fun w ↦ ¬ u <:+: w) := by
      ext w
      simp only [Finset.mem_filter, mem_wordsOfLength, T]
      constructor
      · rintro ⟨⟨hw, _⟩, hnot⟩; exact ⟨hw, hnot⟩
      · rintro ⟨hw, hnot⟩
        exact ⟨⟨hw, fun h ↦ hnot (h.trans (take_prefix n w).isInfix)⟩, hnot⟩
    have hT2 : T.filter (fun w ↦ ¬ ¬ u <:+: w) =
        (wordsOfLength α (n + 1)).filter
          (fun w ↦ u <:+ w ∧ ∀ l < n + 1, l + u.length < n + 1 → (w.drop l).take u.length ≠ u) := by
      ext w
      simp only [Finset.mem_filter, mem_wordsOfLength, not_not, T]
      constructor
      · rintro ⟨⟨hw, hnot⟩, hinf⟩
        exact ⟨hw, (not_infix_take_and_infix_iff hw).mp ⟨hnot, hinf⟩⟩
      · rintro ⟨hw, hsuf⟩
        obtain ⟨hnot, hinf⟩ := (not_infix_take_and_infix_iff hw).mpr hsuf
        exact ⟨⟨hw, hnot⟩, hinf⟩
    rw [hT1, hT2] at hsplit_T
    rw [← hsplit_T, avoidsWordCount_def, firstTerminatingCount_def]
  exact hcard_prod.symm.trans (hbij.trans hpart)

/-- **Second fundamental counting identity** (Guibas–Odlyzko overlap identity): for `u ≠ []` and
`u.length ≤ n + 1`, appending `u` to every `u`-avoiding word of length `n + 1 - u.length` and
splitting at the first occurrence of `u` decomposes `avoidsWordCount α u (n + 1 - u.length)`
according to the self-overlaps `u.drop j = u.take (u.length - j)` of `u`. -/
theorem avoidsWordCount_sub_eq_sum_overlap (α : Type*) [Fintype α] [DecidableEq α]
    {u : List α} (hu : u ≠ []) {n : ℕ} (hn : u.length ≤ n + 1) :
    avoidsWordCount α u (n + 1 - u.length) =
      ∑ j ∈ Finset.range u.length,
        if u.drop j = u.take (u.length - j) then firstTerminatingCount α u (n + 1 - j) else 0 := by
  classical
  let k := u.length
  have hk : 1 ≤ k := length_pos_of_ne_nil hu
  let S := (wordsOfLength α (n + 1 - k)).filter (fun x ↦ ¬ u <:+: x)
  let J := (Finset.range k).filter (fun j ↦ u.drop j = u.take (k - j))
  let T (j : ℕ) := (wordsOfLength α (n + 1 - j)).filter
    (fun w ↦ u <:+ w ∧ ∀ l < n + 1 - j, l + k < n + 1 - j → (w.drop l).take k ≠ u)
  have hsum_eq : (∑ j ∈ Finset.range k,
      if u.drop j = u.take (k - j) then firstTerminatingCount α u (n + 1 - j) else 0) =
      (J.sigma T).card := by
    rw [Finset.card_sigma, ← Finset.sum_filter]
    rfl
  rw [avoidsWordCount_def, hsum_eq]
  change S.card = (J.sigma T).card
  let occ (y : List α) : Finset ℕ :=
    (Finset.range (n + 2)).filter (fun l ↦ l + k ≤ n + 1 ∧ (y.drop l).take k = u)
  have hocc_mem : ∀ x ∈ S, n + 1 - k ∈ occ (x ++ u) := by
    intro x hx
    simp only [Finset.mem_filter, mem_wordsOfLength, S] at hx
    simp only [occ, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, ?_⟩
    dsimp only [k]
    rw [drop_left' hx.1, take_of_length_le (le_refl u.length)]
  let firstOcc (x : List α) (hx : x ∈ S) : ℕ := (occ (x ++ u)).min' ⟨_, hocc_mem x hx⟩
  have hfirst_spec : ∀ x (hx : x ∈ S),
      firstOcc x hx ≤ n + 1 - k ∧
      n + 1 - k < firstOcc x hx + k ∧
      firstOcc x hx + k ≤ n + 1 ∧
      ((x ++ u).drop (firstOcc x hx)).take k = u ∧
      ∀ l < firstOcc x hx, l + k ≤ n + 1 → ((x ++ u).drop l).take k ≠ u := by
    intro x hx
    have hx_len : x.length = n + 1 - k := mem_wordsOfLength.mp (Finset.mem_filter.mp hx).1
    have hx_av : ¬ u <:+: x := (Finset.mem_filter.mp hx).2
    have hm : firstOcc x hx ∈ occ (x ++ u) := Finset.min'_mem _ ⟨_, hocc_mem x hx⟩
    simp only [occ, Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨Finset.min'_le _ _ (hocc_mem x hx), ?_, hm.2.1, hm.2.2, ?_⟩
    · by_contra hle
      have hle' : firstOcc x hx + k ≤ x.length := by omega
      have hdrop : ((x ++ u).drop (firstOcc x hx)).take k = (x.drop (firstOcc x hx)).take k := by
        rw [drop_append_of_le_length (by omega), take_append_of_le_length]
        simp only [length_drop]; omega
      rw [hdrop] at hm
      exact hx_av (hm.2.2 ▸ (take_prefix k (x.drop (firstOcc x hx))).isInfix.trans
        (drop_suffix (firstOcc x hx) x).isInfix)
    · intro l hl hlk heq
      have hl_mem : l ∈ occ (x ++ u) := by
        simp only [occ, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hlk, heq⟩
      have hle := Finset.min'_le _ _ hl_mem
      dsimp only [firstOcc] at hl
      omega
  refine Finset.card_bij
    (fun x hx ↦ ⟨n + 1 - (firstOcc x hx + k), (x ++ u).take (firstOcc x hx + k)⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hl_le, hl_gt, hl_end, hdt, hmin⟩ := hfirst_spec x hx
    have hx_len : x.length = n + 1 - k := mem_wordsOfLength.mp (Finset.mem_filter.mp hx).1
    have hy_len : (x ++ u).length = n + 1 := by simp only [length_append, hx_len]; omega
    let l₀ := firstOcc x hx
    let j := n + 1 - (l₀ + k)
    have hj_lt : j < k := by dsimp only [j, l₀]; omega
    have hl_eq : l₀ + k = n + 1 - j := by dsimp only [j, l₀]; omega
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, mem_wordsOfLength, J, T]
    refine ⟨⟨hj_lt, ?_⟩, ?_, ?_, ?_⟩
    · have h1 : ((x ++ u).drop (n + 1 - k)).take (k - j) = u.take (k - j) := by
        rw [drop_left' hx_len]
      have h2 : ((x ++ u).drop (n + 1 - k)).take (k - j) = u.drop j := by
        have hsplit_idx : n + 1 - k = l₀ + j := by dsimp only [j, l₀]; omega
        rw [hsplit_idx, ← drop_drop]
        have hd_eq : (((x ++ u).drop l₀).drop j).take (k - j) =
            ((((x ++ u).drop l₀).take k).drop j).take (k - j) := by
          rw [drop_take, take_take, Nat.min_eq_left (by omega)]
        rw [hd_eq, hdt]
        exact take_of_length_le (by simp only [length_drop]; omega)
      exact h2.symm.trans h1
    · rw [length_take_of_le (by omega)]; omega
    · refine ⟨(x ++ u).take l₀, ?_⟩
      have htake_split : (x ++ u).take (l₀ + k) =
          (x ++ u).take l₀ ++ ((x ++ u).drop l₀).take k := take_add
      rw [hdt] at htake_split
      exact htake_split.symm
    · intro l _ hlu
      have hl_lt : l < l₀ := by omega
      have hdrop_take : (((x ++ u).take (l₀ + k)).drop l).take k = ((x ++ u).drop l).take k := by
        rw [drop_take, take_take, Nat.min_eq_left (by omega)]
      rw [hdrop_take]
      exact hmin l hl_lt (by omega)
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, hl_gt₁, hl_end₁, _, _⟩ := hfirst_spec x₁ hx₁
    obtain ⟨_, hl_gt₂, hl_end₂, _, _⟩ := hfirst_spec x₂ hx₂
    have hx₁_len : x₁.length = n + 1 - k := mem_wordsOfLength.mp (Finset.mem_filter.mp hx₁).1
    have hx₂_len : x₂.length = n + 1 - k := mem_wordsOfLength.mp (Finset.mem_filter.mp hx₂).1
    have hw_eq : (x₁ ++ u).take (firstOcc x₁ hx₁ + k) = (x₂ ++ u).take (firstOcc x₂ hx₂ + k) := by
      have hval := Sigma.ext_iff.mp heq
      exact eq_of_heq hval.2
    have htake1 : ((x₁ ++ u).take (firstOcc x₁ hx₁ + k)).take (n + 1 - k) = x₁ := by
      rw [take_take, Nat.min_eq_left (by omega), take_left' hx₁_len]
    have htake2 : ((x₂ ++ u).take (firstOcc x₂ hx₂ + k)).take (n + 1 - k) = x₂ := by
      rw [take_take, Nat.min_eq_left (by omega), take_left' hx₂_len]
    rw [← htake1, ← htake2, hw_eq]
  · rintro ⟨j, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, mem_wordsOfLength, J, T] at hp
    rcases hp with ⟨⟨hj_lt, hover⟩, hw_len, ⟨w₀, hw₀⟩, hno⟩
    let x := w.take (n + 1 - k)
    have hx_len : x.length = n + 1 - k := length_take_of_le (by omega)
    have hx_av : ¬ u <:+: x := by
      rintro ⟨a, b, hab⟩
      have hlen_ab : a.length + k + b.length = n + 1 - k := by
        have := congrArg length hab
        simpa only [length_append, hx_len] using this
      have hdt : (w.drop a.length).take k = u := by
        have h1 : ((w.take (n + 1 - k)).drop a.length).take k = u := by
          have hsplit : w.take (n + 1 - k) = a ++ (u ++ b) := by
            simpa only [append_assoc] using hab.symm
          rw [hsplit, drop_left, take_left' rfl]
        rwa [drop_take, take_take, Nat.min_eq_left (by omega)] at h1
      exact hno a.length (by omega) (by omega) hdt
    have hx_mem : x ∈ S := by
      simp only [Finset.mem_filter, mem_wordsOfLength, S]
      exact ⟨hx_len, hx_av⟩
    have hjk : w₀.length + k = n + 1 - j := by
      have := congrArg length hw₀
      simpa only [length_append, hw_len] using this
    have hw₀_len : w₀.length = n + 1 - j - k := by omega
    have hy_eq : x ++ u = w ++ u.drop (k - j) := by
      have hx_eq : x = w₀ ++ u.take j := by
        dsimp only [x]
        rw [← hw₀, take_append]
        have h1 : w₀.take (n + 1 - k) = w₀ := take_of_length_le (by omega)
        have hsub : n + 1 - k - w₀.length = j := by omega
        rw [h1, hsub]
      have hu_eq : u.take j ++ u = u ++ u.drop (k - j) := by
        conv_lhs => rhs; rw [← take_append_drop (k - j) u]
        rw [← append_assoc, ← hover, take_append_drop]
      rw [hx_eq, append_assoc, hu_eq, ← append_assoc, hw₀]
    have hl_eq : firstOcc x hx_mem = w₀.length := by
      have hl_mem : w₀.length ∈ occ (x ++ u) := by
        simp only [occ, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, ?_⟩
        rw [hy_eq, ← hw₀, append_assoc, drop_left, take_append_of_le_length (le_refl k),
          take_of_length_le (le_refl k)]
      refine le_antisymm (Finset.min'_le _ _ hl_mem) ?_
      by_contra hlt
      have hm := Finset.min'_mem _ ⟨_, hocc_mem x hx_mem⟩
      simp only [occ, Finset.mem_filter, Finset.mem_range] at hm
      have hm_lt : firstOcc x hx_mem < w₀.length := by omega
      have hdrop_w : ((x ++ u).drop (firstOcc x hx_mem)).take k =
          (w.drop (firstOcc x hx_mem)).take k := by
        rw [hy_eq, drop_append_of_le_length (by omega), take_append_of_le_length]
        simp only [length_drop]; omega
      rw [hdrop_w] at hm
      exact hno (firstOcc x hx_mem) (by omega) (by omega) hm.2.2
    refine ⟨x, hx_mem, Sigma.ext ?_ (heq_of_eq ?_)⟩
    · dsimp only
      rw [hl_eq]
      omega
    · dsimp only
      rw [hl_eq, hy_eq, hjk, take_left' hw_len]

end ExactIdentities

section LinearRecurrence

/-- **Universal linear-recurrence upper bound**: for any nonempty forbidden word `u` and `m` with
`u.length ≤ m + 1`, `avoidsWordCount α u (m + 1)` is at most
`(Fintype.card α - 1) * ∑ j ∈ Finset.range u.length, avoidsWordCount α u (m - j)`. -/
theorem avoidsWordCount_succ_le_sum (α : Type*) [Fintype α] [DecidableEq α]
    {u : List α} (hu : u ≠ []) {m : ℕ} (hm : u.length ≤ m + 1) :
    avoidsWordCount α u (m + 1) ≤
      (Fintype.card α - 1) * ∑ j ∈ Finset.range u.length, avoidsWordCount α u (m - j) := by
  have hk : 1 ≤ u.length := length_pos_of_ne_nil hu
  have hα_pos : 1 ≤ Fintype.card α := by
    rcases u with _ | ⟨a, _⟩
    · exact absurd rfl hu
    · exact Fintype.card_pos_iff.mpr ⟨a⟩
  let a (t : ℕ) : ℤ := (avoidsWordCount α u t : ℤ)
  let b (t : ℕ) : ℤ := (firstTerminatingCount α u t : ℤ)
  let σ : ℤ := (Fintype.card α : ℤ)
  have hstep : ∀ t : ℕ, b (t + 1) = σ * a t - a (t + 1) := fun t ↦ by
    have h := congrArg (Nat.cast (R := ℤ)) (card_mul_avoidsWordCount_eq α hu t)
    push_cast at h
    dsimp only [a, b, σ]
    linarith
  have hover : a (m + 1 - u.length) ≤ ∑ j ∈ Finset.range u.length, b (m + 1 - j) := by
    have hnat := avoidsWordCount_sub_eq_sum_overlap α hu hm
    have hle : avoidsWordCount α u (m + 1 - u.length) ≤
        ∑ j ∈ Finset.range u.length, firstTerminatingCount α u (m + 1 - j) := by
      rw [hnat]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> omega
    dsimp only [a, b]
    exact mod_cast hle
  have hsum_b : ∑ j ∈ Finset.range u.length, b (m + 1 - j) =
      σ * (∑ j ∈ Finset.range u.length, a (m - j)) -
        ∑ j ∈ Finset.range u.length, a (m - j + 1) := by
    have hcongr : ∑ j ∈ Finset.range u.length, b (m + 1 - j) =
        ∑ j ∈ Finset.range u.length, (σ * a (m - j) - a (m - j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, hstep]
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshift : ∑ j ∈ Finset.range u.length, a (m - j + 1) =
      a (m + 1) + (∑ j ∈ Finset.range u.length, a (m - j)) - a (m + 1 - u.length) := by
    have hleft : ∑ j ∈ Finset.range u.length, a (m - j + 1) =
        a (m + 1) + ∑ i ∈ Finset.range (u.length - 1), a (m - i) := by
      have hsplit : Finset.range u.length =
          insert 0 ((Finset.range (u.length - 1)).image (· + 1)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hj
          rcases j with _ | j'
          · exact Or.inl rfl
          · exact Or.inr ⟨j', by omega, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert]
      · simp only [Nat.sub_zero]
        congr 1
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hsub : m - (i + 1) + 1 = m - i := by omega
          rw [hsub]
        · intro x _ y _ hxy; dsimp only at hxy; omega
      · simp only [Finset.mem_image, Finset.mem_range]; omega
    have hright : ∑ j ∈ Finset.range u.length, a (m - j) =
        (∑ i ∈ Finset.range (u.length - 1), a (m - i)) + a (m + 1 - u.length) := by
      have hk_eq : u.length = (u.length - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, Finset.sum_range_succ]
      have hsub : m - (u.length - 1) = m + 1 - u.length := by omega
      rw [hsub]
    linarith
  have hineq : a (m + 1) ≤ (σ - 1) * ∑ j ∈ Finset.range u.length, a (m - j) := by
    linarith
  have hcast : ((Fintype.card α - 1 : ℕ) : ℤ) = σ - 1 := by
    omega
  have hineq_nat : (avoidsWordCount α u (m + 1) : ℤ) ≤
      (((Fintype.card α - 1) * ∑ j ∈ Finset.range u.length, avoidsWordCount α u (m - j) : ℕ) :
        ℤ) := by
    push_cast
    rw [hcast]
    exact hineq
  exact Int.ofNat_le.mp hineq_nat

end LinearRecurrence

section RubinchikShurBound

private lemma mul_pred_le_two_pow (k : ℕ) : k * (k - 1) ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> decide
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h1 : (m + 1 + 1) * (m + 1 + 1 - 1) = (m + 2) * (m + 1) := by simp
      have hm : (m + 2) * (m + 1) ≤ 2 * ((m + 1) * m) := by nlinarith
      have hih : (m + 1) * m ≤ 2 ^ (m + 1) := by simpa using ih
      calc (m + 1 + 1) * (m + 1 + 1 - 1) = (m + 2) * (m + 1) := h1
        _ ≤ 2 * ((m + 1) * m) := hm
        _ ≤ 2 * 2 ^ (m + 1) := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (m + 1 + 1) := by simp [Nat.pow_succ]; ring

/-- **Rubinchik–Shur / Guibas–Odlyzko exponential upper bound**: for any finite alphabet `α` with
`2 ≤ Fintype.card α`, any nonempty forbidden factor `u` (`1 ≤ u.length`), and every word length
`n : ℕ`, the number of `u`-avoiding words of length `n` satisfies
`(avoidsWordCount α u n : ℝ) ≤ (1 + k / σ^k) * (σ - (σ - 1) / σ^k)^n`, where `σ = Fintype.card α`
and `k = u.length`. -/
theorem avoidsWordCount_le_rubinchikShur {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {u : List α} (hu : 1 ≤ u.length) (n : ℕ) :
    (avoidsWordCount α u n : ℝ) ≤
      (1 + (u.length : ℝ) / (Fintype.card α : ℝ) ^ u.length) *
        ((Fintype.card α : ℝ) -
          ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) ^ u.length) ^ n := by
  let k := u.length
  let σ : ℝ := (Fintype.card α : ℝ)
  let q : ℝ := σ ^ k
  let C : ℝ := 1 + (k : ℝ) / q
  let r : ℝ := σ - (σ - 1) / q
  change (avoidsWordCount α u n : ℝ) ≤ C * r ^ n
  have hσ2 : (2 : ℝ) ≤ σ := by dsimp only [σ]; exact_mod_cast hα
  have hσ_pos : 0 < σ := by linarith
  have hq_pos : 0 < q := pow_pos hσ_pos k
  have hσ_le_q : σ ≤ q := by
    calc σ = σ ^ 1 := (pow_one σ).symm
      _ ≤ σ ^ k := pow_le_pow_right₀ (by linarith) hu
  have hq_ge2 : (2 : ℝ) ≤ q := hσ2.trans hσ_le_q
  have hC_nonneg : 0 ≤ C := by positivity
  have hr_gt_one : 1 < r := by
    have hdiv : (σ - 1) / q ≤ (σ - 1) / σ :=
      div_le_div_of_nonneg_left (by linarith) hσ_pos hσ_le_q
    have hlt1 : (σ - 1) / σ < 1 := by
      rw [div_lt_one hσ_pos]
      linarith
    dsimp only [r]
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt_σ : r < σ := by
    have hdiv_pos : 0 < (σ - 1) / q := div_pos (by linarith) hq_pos
    dsimp only [r]
    linarith
  have hu_ne : u ≠ [] := ne_nil_of_length_pos hu
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with hn_lt | hn_ge
    · rw [avoidsWordCount_of_lt hn_lt]
      push_cast
      change σ ^ n ≤ C * r ^ n
      let δ : ℝ := (σ - 1) / σ ^ (k + 1)
      have hδ_pos : 0 < δ := div_pos (by linarith) (pow_pos hσ_pos (k + 1))
      have hδ_lt_one : δ < 1 := by
        dsimp only [δ]
        rw [div_lt_one (pow_pos hσ_pos (k + 1))]
        have hle : σ ^ 1 ≤ σ ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        linarith [pow_one σ]
      have hr_eq : r = σ * (1 - δ) := by
        dsimp only [r, δ, q]
        rw [pow_succ]
        field_simp
      have hbern : 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
        simpa only [← sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -δ) (by linarith) n
      have hC_mul_ge : 1 ≤ C * (1 - (n : ℝ) * δ) := by
        have hpoly : (n : ℝ) * (σ - 1) * (q + (k : ℝ)) ≤ (k : ℝ) * σ ^ (k + 1) := by
          have hn_le : (n : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hn_lt
          have hkk : ((k * (k - 1) : ℕ) : ℝ) ≤ q := by
            have h1 : ((k * (k - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
              exact_mod_cast mul_pred_le_two_pow k
            have h2 : (2 : ℝ) ^ k ≤ σ ^ k := pow_le_pow_left₀ (by norm_num) hσ2 k
            exact h1.trans h2
          have hprod1 : (n : ℝ) * (σ - 1) ≤ ((k - 1 : ℕ) : ℝ) * σ := by
            nlinarith
          have hprod2 : ((k - 1 : ℕ) : ℝ) * (q + (k : ℝ)) ≤ (k : ℝ) * q := by
            have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub hu, Nat.cast_one]
            have hkk' : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ q := by
              simpa only [Nat.cast_mul, mul_comm] using hkk
            nlinarith [hk1_cast]
          calc (n : ℝ) * (σ - 1) * (q + (k : ℝ))
              ≤ ((k - 1 : ℕ) : ℝ) * σ * (q + (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hprod1 (by positivity)
            _ = σ * (((k - 1 : ℕ) : ℝ) * (q + (k : ℝ))) := by ring
            _ ≤ σ * ((k : ℝ) * q) := mul_le_mul_of_nonneg_left hprod2 hσ_pos.le
            _ = (k : ℝ) * σ ^ (k + 1) := by dsimp only [q]; rw [pow_succ]; ring
        have hdiff_nonneg : 0 ≤ C * (1 - (n : ℝ) * δ) - 1 := by
          have hden_pos : 0 < σ ^ k * σ ^ (k + 1) := mul_pos hq_pos (pow_pos hσ_pos (k + 1))
          have hnum : C * (1 - (n : ℝ) * δ) - 1 =
              ((k : ℝ) * σ ^ (k + 1) - (n : ℝ) * (σ - 1) * (σ ^ k + (k : ℝ))) /
                (σ ^ k * σ ^ (k + 1)) := by
            dsimp only [C, δ, q]
            field_simp
            ring
          rw [hnum]
          exact div_nonneg (by dsimp only [q] at hpoly; linarith) hden_pos.le
        linarith
      calc σ ^ n = σ ^ n * 1 := (mul_one _).symm
        _ ≤ σ ^ n * (C * (1 - (n : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hC_mul_ge (pow_nonneg hσ_pos.le n)
        _ ≤ σ ^ n * (C * (1 - δ) ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbern hC_nonneg)
            (pow_nonneg hσ_pos.le n)
        _ = C * (σ * (1 - δ)) ^ n := by rw [mul_pow]; ring
        _ = C * r ^ n := by rw [hr_eq]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hrec : (avoidsWordCount α u (m + 1) : ℝ) ≤
          (σ - 1) * ∑ j ∈ Finset.range k, (avoidsWordCount α u (m - j) : ℝ) := by
        have hnat := avoidsWordCount_succ_le_sum α hu_ne hn_ge
        have hcast : ((avoidsWordCount α u (m + 1) : ℕ) : ℝ) ≤
            (((Fintype.card α - 1) *
              ∑ j ∈ Finset.range k, avoidsWordCount α u (m - j) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hcard1 : ((Fintype.card α - 1 : ℕ) : ℝ) = σ - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
        simpa only [Nat.cast_mul, Nat.cast_sum, hcard1] using hcast
      have hsum_ih : ∑ j ∈ Finset.range k, (avoidsWordCount α u (m - j) : ℝ) ≤
          ∑ j ∈ Finset.range k, C * r ^ (m - j) :=
        Finset.sum_le_sum fun j _ ↦ ih (m - j) (by omega)
      have hgeom : (σ - 1) * ∑ j ∈ Finset.range k, r ^ (m - j) ≤ r ^ (m + 1) := by
        have hsum_shift : ∑ j ∈ Finset.range k, r ^ (m - j) =
            r ^ (m + 1 - k) * ∑ i ∈ Finset.range k, r ^ i := by
          rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i ↦ r ^ (m + 1 - k) * r ^ i) k]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [← pow_add]
          congr 1
          omega
        have hk_step : (σ - 1) * ∑ i ∈ Finset.range k, r ^ i ≤ r ^ k := by
          have hmul : (r - 1) * ((σ - 1) * ∑ i ∈ Finset.range k, r ^ i) ≤ (r - 1) * r ^ k := by
            have hgs : (r - 1) * ∑ i ∈ Finset.range k, r ^ i = r ^ k - 1 := mul_geom_sum r k
            have hcalc : (r - 1) * r ^ k - (r - 1) * ((σ - 1) * ∑ i ∈ Finset.range k, r ^ i) =
                (σ - 1) * (1 - (r / σ) ^ k) := by
              rw [mul_left_comm, hgs]
              dsimp only [r, q]
              rw [div_pow]
              field_simp
              ring
            have hratio_le : (r / σ) ^ k ≤ 1 :=
              pow_le_one₀ (div_nonneg hr_pos.le hσ_pos.le) ((div_le_one hσ_pos).mpr hr_lt_σ.le)
            have hnonneg : 0 ≤ (σ - 1) * (1 - (r / σ) ^ k) :=
              mul_nonneg (by linarith) (by linarith)
            linarith
          exact le_of_mul_le_mul_left hmul (by linarith)
        have hr_pow : r ^ (m + 1) = r ^ (m + 1 - k) * r ^ k := by
          rw [← pow_add]
          congr 1
          omega
        rw [hsum_shift, hr_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hk_step (pow_nonneg hr_pos.le _)
      calc (avoidsWordCount α u (m + 1) : ℝ)
          ≤ (σ - 1) * ∑ j ∈ Finset.range k, (avoidsWordCount α u (m - j) : ℝ) := hrec
        _ ≤ (σ - 1) * ∑ j ∈ Finset.range k, C * r ^ (m - j) :=
          mul_le_mul_of_nonneg_left hsum_ih (by linarith)
        _ = C * ((σ - 1) * ∑ j ∈ Finset.range k, r ^ (m - j)) := by
          rw [← Finset.mul_sum]; ring
        _ ≤ C * r ^ (m + 1) := mul_le_mul_of_nonneg_left hgeom hC_nonneg

end RubinchikShurBound

section ExtremalAndWitnesses

/-- Extremal singleton factor-avoidance count `A_{σ,k}(n)`: the maximum of `avoidsWordCount α u n`
over all words `u` of length `k` over the finite alphabet `α`. -/
def maxAvoidsWordCount (α : Type*) [Fintype α] [DecidableEq α] (k n : ℕ) : ℕ :=
  (wordsOfLength α k).sup (fun u ↦ avoidsWordCount α u n)

/-- Definitional unfolding of `maxAvoidsWordCount`. -/
lemma maxAvoidsWordCount_def (α : Type*) [Fintype α] [DecidableEq α] (k n : ℕ) :
    maxAvoidsWordCount α k n = (wordsOfLength α k).sup (fun u ↦ avoidsWordCount α u n) :=
  rfl

/-- When the forbidden length is `0`, only the empty word `[]` has length `0`, so
`maxAvoidsWordCount α 0 n = 0`. -/
@[simp] lemma maxAvoidsWordCount_zero (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    maxAvoidsWordCount α 0 n = 0 := by
  rw [maxAvoidsWordCount_def]
  have hw0 : wordsOfLength α 0 = {[]} := by
    ext w
    simp only [mem_wordsOfLength, Finset.mem_singleton, length_eq_zero_iff]
  rw [hw0, Finset.sup_singleton, avoidsWordCount_nil]

/-- Any length-`k` word `u` has `avoidsWordCount α u n ≤ maxAvoidsWordCount α k n`. -/
lemma avoidsWordCount_le_maxAvoidsWordCount {α : Type*} [Fintype α] [DecidableEq α]
    {u : List α} {k : ℕ} (hu : u.length = k) (n : ℕ) :
    avoidsWordCount α u n ≤ maxAvoidsWordCount α k n := by
  rw [maxAvoidsWordCount_def]
  exact Finset.le_sup (f := fun v ↦ avoidsWordCount α v n) (mem_wordsOfLength.mpr hu)

/-- **Rubinchik–Shur upper bound on `A_{σ,k}(n)`**: for `2 ≤ Fintype.card α`, `1 ≤ k`, and every
`n : ℕ`, `(maxAvoidsWordCount α k n : ℝ)` satisfies the Rubinchik–Shur exponential bound. -/
theorem maxAvoidsWordCount_le_rubinchikShur {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (maxAvoidsWordCount α k n : ℝ) ≤
      (1 + (k : ℝ) / (Fintype.card α : ℝ) ^ k) *
        ((Fintype.card α : ℝ) - ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) ^ k) ^ n := by
  have hne : (wordsOfLength α k).Nonempty := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    exact ⟨replicate k a, mem_wordsOfLength.mpr length_replicate⟩
  obtain ⟨u, hu_mem, hmax⟩ :=
    Finset.exists_mem_eq_sup (wordsOfLength α k) hne (fun u ↦ avoidsWordCount α u n)
  have hu_len : u.length = k := mem_wordsOfLength.mp hu_mem
  rw [maxAvoidsWordCount_def, hmax, ← hu_len]
  exact avoidsWordCount_le_rubinchikShur hα (by omega) n

private lemma wordsOfLength_fin2_three_eq :
    wordsOfLength (Fin 2) 3 =
      {([0, 0, 0] : List (Fin 2)), [0, 0, 1], [0, 1, 0], [0, 1, 1],
       [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]} := by
  ext w
  simp only [mem_wordsOfLength, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
    all_goals simp only [length_nil, length_cons] at hw
    all_goals try omega
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private lemma wordsOfLength_fin2_two_eq :
    wordsOfLength (Fin 2) 2 =
      {([0, 0] : List (Fin 2)), [0, 1], [1, 0], [1, 1]} := by
  ext w
  simp only [mem_wordsOfLength, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    all_goals simp only [length_nil, length_cons] at hw
    all_goals try omega
    fin_cases a <;> fin_cases b <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Concrete binary witness: among the `8` binary words of length `3`, `5` avoid `[0, 0]`. -/
lemma avoidsWordCount_fin2_zero_zero_three :
    avoidsWordCount (Fin 2) [0, 0] 3 = 5 := by
  rw [avoidsWordCount_def, wordsOfLength_fin2_three_eq]
  decide

/-- Concrete binary witness: among the `8` binary words of length `3`, `4` avoid `[0, 1]`. -/
lemma avoidsWordCount_fin2_zero_one_three :
    avoidsWordCount (Fin 2) [0, 1] 3 = 4 := by
  rw [avoidsWordCount_def, wordsOfLength_fin2_three_eq]
  decide

/-- Concrete binary separation: avoiding `[0, 1]` leaves strictly fewer length-`3` binary words
than avoiding `[0, 0]` (`4 < 5`). -/
lemma avoidsWordCount_fin2_zero_one_lt_zero_zero :
    avoidsWordCount (Fin 2) [0, 1] 3 < avoidsWordCount (Fin 2) [0, 0] 3 := by
  rw [avoidsWordCount_fin2_zero_one_three, avoidsWordCount_fin2_zero_zero_three]
  decide

/-- Concrete binary witness: `firstTerminatingCount (Fin 2) [0, 0] 3 = 1` (namely `[1, 0, 0]`). -/
lemma firstTerminatingCount_fin2_zero_zero_three :
    firstTerminatingCount (Fin 2) [0, 0] 3 = 1 := by
  rw [firstTerminatingCount_def, wordsOfLength_fin2_three_eq]
  decide

/-- Concrete binary witness: `firstTerminatingCount (Fin 2) [0, 1] 3 = 2` (namely `[0, 0, 1]` and
`[1, 0, 1]`). -/
lemma firstTerminatingCount_fin2_zero_one_three :
    firstTerminatingCount (Fin 2) [0, 1] 3 = 2 := by
  rw [firstTerminatingCount_def, wordsOfLength_fin2_three_eq]
  decide

/-- Concrete binary evaluation of the extremal count: `maxAvoidsWordCount (Fin 2) 2 3 = 5`. -/
lemma maxAvoidsWordCount_fin2_two_three :
    maxAvoidsWordCount (Fin 2) 2 3 = 5 := by
  rw [maxAvoidsWordCount_def, wordsOfLength_fin2_two_eq]
  have h10 : avoidsWordCount (Fin 2) [1, 0] 3 = 4 := by
    rw [avoidsWordCount_def, wordsOfLength_fin2_three_eq]; decide
  have h11 : avoidsWordCount (Fin 2) [1, 1] 3 = 5 := by
    rw [avoidsWordCount_def, wordsOfLength_fin2_three_eq]; decide
  simp only [Finset.sup_insert, Finset.sup_singleton, avoidsWordCount_fin2_zero_zero_three,
    avoidsWordCount_fin2_zero_one_three, h10, h11]
  decide

/-- Explicit numerical verification of `avoidsWordCount_le_rubinchikShur` for `α = Fin 2`,
`u = [0, 0]`, and `n = 3`: `5 ≤ 1029 / 128`. -/
lemma rubinchikShur_fin2_two_three_eval :
    (avoidsWordCount (Fin 2) [0, 0] 3 : ℝ) = 5 ∧
      (1 + (([0, 0] : List (Fin 2)).length : ℝ) /
          (Fintype.card (Fin 2) : ℝ) ^ ([0, 0] : List (Fin 2)).length) *
        ((Fintype.card (Fin 2) : ℝ) -
          ((Fintype.card (Fin 2) : ℝ) - 1) /
            (Fintype.card (Fin 2) : ℝ) ^ ([0, 0] : List (Fin 2)).length) ^ 3 =
        (1029 : ℝ) / 128 ∧
      (avoidsWordCount (Fin 2) [0, 0] 3 : ℝ) ≤
        (1 + (([0, 0] : List (Fin 2)).length : ℝ) /
            (Fintype.card (Fin 2) : ℝ) ^ ([0, 0] : List (Fin 2)).length) *
          ((Fintype.card (Fin 2) : ℝ) -
            ((Fintype.card (Fin 2) : ℝ) - 1) /
              (Fintype.card (Fin 2) : ℝ) ^ ([0, 0] : List (Fin 2)).length) ^ 3 := by
  have hval : (avoidsWordCount (Fin 2) [0, 0] 3 : ℝ) = 5 := by
    rw [avoidsWordCount_fin2_zero_zero_three]
    norm_num
  have hrhs :
      (1 + (([0, 0] : List (Fin 2)).length : ℝ) /
          (Fintype.card (Fin 2) : ℝ) ^ ([0, 0] : List (Fin 2)).length) *
        ((Fintype.card (Fin 2) : ℝ) -
          ((Fintype.card (Fin 2) : ℝ) - 1) /
            (Fintype.card (Fin 2) : ℝ) ^ ([0, 0] : List (Fin 2)).length) ^ 3 =
        (1029 : ℝ) / 128 := by
    simp only [length_cons, length_nil, Fintype.card_fin]
    norm_num
  refine ⟨hval, hrhs, ?_⟩
  rw [hval, hrhs]
  norm_num

end ExtremalAndWitnesses

end List
