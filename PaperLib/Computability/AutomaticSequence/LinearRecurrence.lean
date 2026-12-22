module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Linear Recurrence, Shallit's Theorem, and Finite-Ring Linear Representations

This module develops linearly recurrent one-sided infinite words, asymptotic-density obstructions
to uniform and linear recurrence, **Durand–Shallit's theorem** for uniformly recurrent automatic
sequences, and finite-ring matrix linear representations:

1. **Linear recurrence and sliding-window closure (`namespace InfiniteWord`)**:
   `InfiniteWord.IsLinearlyRecurrentOneSided`, its implication `IsUniformlyRecurrentOneSided`,
   the bounded-gap equivalence `isLinearlyRecurrentOneSided_iff_gap`, the later-occurrence
   recurrence criterion `isRecurrentOneSided_iff_exists_gt`, and closure under letterwise maps
   (`.comp`) and finite sliding-window maps (`.comp_window`).
2. **Asymptotic-density obstructions (`namespace InfiniteWord`)**:
   monochromatic-block extraction (`exists_forall_lt_eq_of_hasAsymptoticDensity_one`),
   non-uniform/non-linear recurrence of nonconstant density-`1` words
   (`not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one`,
   `not_isLinearlyRecurrentOneSided_of_hasAsymptoticDensity_one`), and aligned base-`k`
   block sieving (`hasAsymptoticDensity_one_of_forall_contains_block`).
3. **Durand–Shallit theorem (`TauCeti.IsAutomatic.isLinearlyRecurrentOneSided`)**:
   for `2 ≤ k`, every uniformly recurrent `k`-automatic sequence is linearly recurrent, proved
   constructively via bounded-digit most-significant-first automata (`d = 2 * k`),
   finite-semigroup periodicity of the transition adjacency relation, and redundant fixed-length
   radix encodings.
4. **Finite-ring linear representations (`InfiniteWord.LinearRep`)**:
   `InfiniteWord.LinearRep k R m` with matrix word products (`wordProd`), word and natural
   evaluations (`evalWord`, `eval`, `stateVec`), automaticity over finite semirings
   (`LinearRep.isAutomatic_eval`), and prolongable uniform-morphism realization
   (`LinearRep.toUniformMorphism`, `LinearRep.fixedPoint_toUniformMorphism`).
5. **Concrete witnesses**: constant words (`InfiniteWord.isLinearlyRecurrentOneSided_const`),
   period-2 alternating words (`InfiniteWord.isLinearlyRecurrentOneSided_alternating`), Thue–Morse
   (`InfiniteWord.isLinearlyRecurrentOneSided_thueMorse`, `InfiniteWord.thueMorseLinearRep`), the
   impulse word (`InfiniteWord.not_isLinearlyRecurrentOneSided_impulse`), and the
   non-eventually-constant `2`-automatic density-`1` word `InfiniteWord.hasAdjacentOnes`.

## Main declarations

- `InfiniteWord.IsLinearlyRecurrentOneSided`, `InfiniteWord.isLinearlyRecurrentOneSided_def`,
  `InfiniteWord.isLinearlyRecurrentOneSided_iff`,
  `InfiniteWord.IsLinearlyRecurrentOneSided.isUniformlyRecurrentOneSided`,
  `InfiniteWord.IsLinearlyRecurrentOneSided.exists_gap_bound`,
  `InfiniteWord.isLinearlyRecurrentOneSided_iff_gap`,
  `InfiniteWord.isRecurrentOneSided_iff_exists_gt`,
  `InfiniteWord.IsLinearlyRecurrentOneSided.comp`,
  `InfiniteWord.IsLinearlyRecurrentOneSided.comp_window`,
  `InfiniteWord.IsUniformlyRecurrentOneSided.comp`,
  `InfiniteWord.IsUniformlyRecurrentOneSided.comp_window`,
  `InfiniteWord.IsRecurrentOneSided.comp`,
  `InfiniteWord.IsRecurrentOneSided.comp_window`.
- `InfiniteWord.exists_forall_lt_eq_of_hasAsymptoticDensity_one`,
  `InfiniteWord.not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one`,
  `InfiniteWord.not_isLinearlyRecurrentOneSided_of_hasAsymptoticDensity_one`,
  `InfiniteWord.hasAsymptoticDensity_one_of_forall_contains_block`.
- `TauCeti.IsAutomatic.isLinearlyRecurrentOneSided`,
  `TauCeti.IsAutomatic.isLinearlyRecurrentOneSided_iff_isUniformlyRecurrentOneSided`.
- `InfiniteWord.LinearRep`, `InfiniteWord.LinearRep.wordProd`, `InfiniteWord.LinearRep.evalWord`,
  `InfiniteWord.LinearRep.eval`, `InfiniteWord.LinearRep.stateVec`,
  `InfiniteWord.LinearRep.wordProd_nil`, `InfiniteWord.LinearRep.wordProd_cons`,
  `InfiniteWord.LinearRep.wordProd_append`, `InfiniteWord.LinearRep.evalWord_eq_dotProduct`,
  `InfiniteWord.LinearRep.stateVec_mul_add`, `InfiniteWord.LinearRep.eval_append_zeros`,
  `InfiniteWord.LinearRep.isAutomatic_eval`, `InfiniteWord.LinearRep.toUniformMorphism`,
  `InfiniteWord.LinearRep.fixedPoint_toUniformMorphism`.
- `InfiniteWord.isLinearlyRecurrentOneSided_const`,
  `InfiniteWord.isLinearlyRecurrentOneSided_alternating`,
  `InfiniteWord.isLinearlyRecurrentOneSided_thueMorse`,
  `InfiniteWord.not_isLinearlyRecurrentOneSided_impulse`, `InfiniteWord.thueMorseLinearRep`,
  `InfiniteWord.hasAdjacentOnes`, `InfiniteWord.isAutomatic_hasAdjacentOnes`,
  `InfiniteWord.not_isLinearlyRecurrentOneSided_hasAdjacentOnes`.

## References

* Nadav Kohen, *A Linear Representation for Constant Term Sequences mod $p^a$ with Applications
  to Uniform Recurrence*, arXiv:2503.21988 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter

namespace InfiniteWord

/-! ### 1. Linear Recurrence, Gap Characterizations, and Sliding-Window Closure -/

section LinearRecurrence

variable {α β : Type*}

/-- A one-sided infinite word `w : ℕ → α` is **linearly recurrent** if there exists `K > 0`
such that every nonempty factor `u` of `w` occurs in every window `[j, j + K * u.length)`. -/
def IsLinearlyRecurrentOneSided (w : ℕ → α) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ u ∈ oneSidedWordFactors w, u ≠ [] → ∀ j : ℕ,
    ∃ i : ℕ, j ≤ i ∧ i + u.length ≤ j + K * u.length ∧ infSlice w i u.length = u

/-- Definitional unfolding of `InfiniteWord.IsLinearlyRecurrentOneSided`. -/
theorem isLinearlyRecurrentOneSided_def (w : ℕ → α) :
    IsLinearlyRecurrentOneSided w =
      (∃ K : ℕ, 0 < K ∧ ∀ u ∈ oneSidedWordFactors w, u ≠ [] → ∀ j : ℕ,
        ∃ i : ℕ, j ≤ i ∧ i + u.length ≤ j + K * u.length ∧ infSlice w i u.length = u) := rfl

/-- Characterization of `InfiniteWord.IsLinearlyRecurrentOneSided`. -/
@[simp, grind =]
theorem isLinearlyRecurrentOneSided_iff {w : ℕ → α} :
    IsLinearlyRecurrentOneSided w ↔
      ∃ K : ℕ, 0 < K ∧ ∀ u ∈ oneSidedWordFactors w, u ≠ [] → ∀ j : ℕ,
        ∃ i : ℕ, j ≤ i ∧ i + u.length ≤ j + K * u.length ∧ infSlice w i u.length = u := Iff.rfl

/-- Every linearly recurrent one-sided infinite word is uniformly recurrent. -/
theorem IsLinearlyRecurrentOneSided.isUniformlyRecurrentOneSided {w : ℕ → α}
    (hw : IsLinearlyRecurrentOneSided w) : IsUniformlyRecurrentOneSided w := by
  obtain ⟨K, _, hK⟩ := hw
  intro u hu
  rcases eq_or_ne u [] with rfl | hne
  · exact ⟨0, fun j ↦ ⟨j, le_rfl, le_rfl, rfl⟩⟩
  · exact ⟨K * u.length, hK u hu hne⟩

/-- Linear recurrence implies a uniform linear gap bound `i₂ - i₁ ≤ K * u.length` between
successive occurrences of every nonempty factor `u`. -/
theorem IsLinearlyRecurrentOneSided.exists_gap_bound {w : ℕ → α}
    (hw : IsLinearlyRecurrentOneSided w) :
    ∃ K : ℕ, 0 < K ∧ ∀ u ∈ oneSidedWordFactors w, u ≠ [] →
      ∀ i₁ : ℕ, infSlice w i₁ u.length = u →
        ∃ i₂ : ℕ, i₁ < i₂ ∧ i₂ - i₁ ≤ K * u.length ∧ infSlice w i₂ u.length = u := by
  obtain ⟨K, hK, h⟩ := hw
  refine ⟨K, hK, fun u hu hne i₁ _ ↦ ?_⟩
  obtain ⟨i₂, hi₂_ge, hi₂_le, hi₂_eq⟩ := h u hu hne (i₁ + 1)
  have hlen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  exact ⟨i₂, by omega, by omega, hi₂_eq⟩

private lemma exists_ge_of_step_gt {P : ℕ → Prop} (h0 : P 0)
    (hstep : ∀ a : ℕ, P a → ∃ b : ℕ, a < b ∧ P b) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ P m := by
  induction n with
  | zero => exact ⟨0, le_rfl, h0⟩
  | succ n ih =>
    obtain ⟨m, hm, hPm⟩ := ih
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact ⟨m, hlt, hPm⟩
    · exact hstep n hPm

private lemma infSlice_sub_eq_of_prefix_eq {w : ℕ → α} {m p M len : ℕ}
    (hpref : infSlice w m M = infSlice w 0 M) (hmp : m ≤ p) (hbound : p - m + len ≤ M) :
    infSlice w (p - m) len = infSlice w p len := by
  refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  rw [length_infSlice] at hr
  rw [getElem_infSlice, getElem_infSlice]
  have hidx : p - m + r < M := by omega
  have heq := congrArg (·[p - m + r]?) hpref
  rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem?_eq_getElem (by simp [hidx]),
    getElem_infSlice, getElem_infSlice, zero_add] at heq
  rw [show p + r = m + (p - m + r) by omega, Option.some.inj heq]

/-- Linear recurrence of a one-sided infinite word is equivalent to the bounded-gap property
for nonempty factors. -/
theorem isLinearlyRecurrentOneSided_iff_gap {w : ℕ → α} :
    IsLinearlyRecurrentOneSided w ↔
      ∃ K : ℕ, 0 < K ∧ ∀ u ∈ oneSidedWordFactors w, u ≠ [] →
        ∀ i₁ : ℕ, infSlice w i₁ u.length = u →
          ∃ i₂ : ℕ, i₁ < i₂ ∧ i₂ - i₁ ≤ K * u.length ∧ infSlice w i₂ u.length = u := by
  classical
  refine ⟨IsLinearlyRecurrentOneSided.exists_gap_bound, ?_⟩
  rintro ⟨K, hK, hgap⟩
  refine ⟨K + 1, Nat.succ_pos K, fun u hu hne ↦ ?_⟩
  have hlen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  have ⟨i₀, hi₀⟩ := hu
  let M : ℕ := (K + 1) * u.length
  let v : List α := infSlice w 0 M
  have hv_len : v.length = M := length_infSlice w 0 M
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (hv_len.symm ▸ Nat.mul_pos (Nat.succ_pos K) hlen)
  obtain ⟨m, hm_ge, hm_eq⟩ := exists_ge_of_step_gt (P := fun a ↦ infSlice w a M = v) rfl
    (fun a ha ↦ by
      obtain ⟨b, hab, _, hb⟩ := hgap v ⟨0, by simp [v, hv_len]⟩ hv_ne a (by simpa [hv_len] using ha)
      exact ⟨b, hab, by simpa [hv_len] using hb⟩) i₀
  have hex_p : ∃ p : ℕ, m ≤ p ∧ p ≤ m + K * u.length ∧ infSlice w p u.length = u := by
    rcases eq_or_lt_of_le hm_ge with rfl | hlt
    · exact ⟨i₀, le_rfl, Nat.le_add_right _ _, hi₀⟩
    · let S : Finset ℕ := (Finset.range m).filter fun i ↦ infSlice w i u.length = u
      have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hi₀⟩⟩
      let i₁ : ℕ := S.max' hS_ne
      have hi₁_lt : i₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem hS_ne)).1
      obtain ⟨p, hp_gt, hp_gap, hp_eq⟩ :=
        hgap u hu hne i₁ (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
      have hmp : m ≤ p := by
        by_contra! hpm
        exact absurd (S.le_max' p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpm, hp_eq⟩))
          (not_le_of_gt hp_gt)
      exact ⟨p, hmp, by omega, hp_eq⟩
  obtain ⟨p, hmp, hp_le, hp_eq⟩ := hex_p
  let q : ℕ := p - m
  have hq_eq : infSlice w q u.length = u :=
    (infSlice_sub_eq_of_prefix_eq hm_eq hmp (by dsimp only [M]; rw [Nat.add_one_mul]; omega)).trans
      hp_eq
  have hq_le : q + u.length ≤ (K + 1) * u.length := by rw [Nat.add_one_mul]; omega
  intro j
  rcases le_or_gt j q with hjq | hqj
  · exact ⟨q, hjq, hq_le.trans (Nat.le_add_left _ _), hq_eq⟩
  · let T : Finset ℕ := (Finset.range j).filter fun i ↦ infSlice w i u.length = u
    have hT_ne : T.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqj, hq_eq⟩⟩
    let i₁ : ℕ := T.max' hT_ne
    have hi₁_lt : i₁ < j := Finset.mem_range.mp (Finset.mem_filter.mp (T.max'_mem hT_ne)).1
    obtain ⟨i₂, hi₂_gt, hi₂_gap, hi₂_eq⟩ :=
      hgap u hu hne i₁ (Finset.mem_filter.mp (T.max'_mem hT_ne)).2
    have hji₂ : j ≤ i₂ := by
      by_contra! hi₂j
      exact absurd (T.le_max' i₂ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₂j, hi₂_eq⟩))
        (not_le_of_gt hi₂_gt)
    exact ⟨i₂, hji₂, by rw [Nat.add_one_mul]; omega, hi₂_eq⟩

/-- A one-sided infinite word is recurrent if and only if every factor occurs at some strictly
positive position `j > 0`. -/
theorem isRecurrentOneSided_iff_exists_gt {w : ℕ → α} :
    IsRecurrentOneSided w ↔
      ∀ u ∈ oneSidedWordFactors w, ∃ j : ℕ, 0 < j ∧ infSlice w j u.length = u := by
  refine ⟨fun hw u hu ↦ hw u hu 1, fun h u hu N ↦ ?_⟩
  induction N with
  | zero => obtain ⟨i₀, hi₀⟩ := hu; exact ⟨i₀, Nat.zero_le _, hi₀⟩
  | succ N ih =>
    obtain ⟨i₀, hi₀N, hi₀⟩ := ih
    let v : List α := infSlice w 0 (i₀ + u.length)
    have hv_len : v.length = i₀ + u.length := length_infSlice w 0 (i₀ + u.length)
    obtain ⟨j, hj_pos, hj_eq⟩ := h v ⟨0, by simp [v, hv_len]⟩
    rw [hv_len] at hj_eq
    refine ⟨j + i₀, by omega, List.ext_getElem (by simp) fun r hr _ ↦ ?_⟩
    rw [length_infSlice] at hr
    have hir : i₀ + r < i₀ + u.length := Nat.add_lt_add_left hr i₀
    have heq := congrArg (·[i₀ + r]?) hj_eq
    rw [List.getElem?_eq_getElem (by simp [hir]),
      List.getElem?_eq_getElem (by simp [v, hv_len, hir]),
      getElem_infSlice, getElem_infSlice, zero_add] at heq
    have hget : (infSlice w i₀ u.length)[r]'(by simp [hr]) = u[r] := by simp [hi₀]
    rw [getElem_infSlice, Nat.add_assoc, Option.some.inj heq, ← hget, getElem_infSlice]

private lemma infSlice_window_eq_of_infSlice_eq {l : ℕ} (k : Fin l → ℕ)
    (F : (Fin l → α) → β) {w : ℕ → α} {p q m : ℕ}
    (h : infSlice w p (m + Finset.univ.sup k) = infSlice w q (m + Finset.univ.sup k)) :
    infSlice (fun n ↦ F (fun i ↦ w (n + k i))) p m =
      infSlice (fun n ↦ F (fun i ↦ w (n + k i))) q m := by
  refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  rw [length_infSlice] at hr
  rw [getElem_infSlice, getElem_infSlice]
  refine congrArg F (funext fun i ↦ ?_)
  have hik : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
  have hrk : r + k i < m + Finset.univ.sup k := by omega
  have heq := congrArg (·[r + k i]?) h
  rw [List.getElem?_eq_getElem (by simp [hrk]), List.getElem?_eq_getElem (by simp [hrk]),
    getElem_infSlice, getElem_infSlice] at heq
  simpa only [Nat.add_assoc] using Option.some.inj heq

/-- Linear recurrence is preserved under finite sliding-window maps
`n ↦ F (fun i ↦ w (n + k i))`. -/
theorem IsLinearlyRecurrentOneSided.comp_window {w : ℕ → α}
    (hw : IsLinearlyRecurrentOneSided w) {l : ℕ} (k : Fin l → ℕ) (F : (Fin l → α) → β) :
    IsLinearlyRecurrentOneSided fun n ↦ F (fun i ↦ w (n + k i)) := by
  obtain ⟨K, hK, h⟩ := hw
  let M : ℕ := Finset.univ.sup k
  refine ⟨K * (1 + M), Nat.mul_pos hK (by omega), fun u hu hne j ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hu
  have hlen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  let v : List α := infSlice w i₀ (u.length + M)
  have hv_len : v.length = u.length + M := length_infSlice w i₀ (u.length + M)
  obtain ⟨i, hji, hi_le, hi_eq⟩ := h v ⟨i₀, by simp [v, hv_len]⟩
    (List.ne_nil_of_length_pos (hv_len.symm ▸ by omega)) j
  rw [hv_len] at hi_le hi_eq
  refine ⟨i, hji, ?_, (infSlice_window_eq_of_infSlice_eq k F hi_eq).trans hi₀⟩
  have hmul : u.length + M ≤ (1 + M) * u.length := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right M hlen) u.length
  calc
    i + u.length ≤ i + (u.length + M) := Nat.add_le_add_left (Nat.le_add_right _ _) i
    _ ≤ j + K * (u.length + M) := hi_le
    _ ≤ j + K * ((1 + M) * u.length) := Nat.add_le_add_left (Nat.mul_le_mul_left K hmul) j
    _ = j + K * (1 + M) * u.length := by rw [Nat.mul_assoc]

/-- Linear recurrence is preserved under letterwise maps `n ↦ f (w n)`. -/
theorem IsLinearlyRecurrentOneSided.comp {w : ℕ → α} (hw : IsLinearlyRecurrentOneSided w)
    (f : α → β) : IsLinearlyRecurrentOneSided fun n ↦ f (w n) := by
  simpa only [Nat.add_zero] using hw.comp_window (l := 1) (fun _ ↦ 0) (fun g ↦ f (g 0))

/-- Uniform recurrence is preserved under finite sliding-window maps
`n ↦ F (fun i ↦ w (n + k i))`. -/
theorem IsUniformlyRecurrentOneSided.comp_window {w : ℕ → α}
    (hw : IsUniformlyRecurrentOneSided w) {l : ℕ} (k : Fin l → ℕ) (F : (Fin l → α) → β) :
    IsUniformlyRecurrentOneSided fun n ↦ F (fun i ↦ w (n + k i)) := by
  let M : ℕ := Finset.univ.sup k
  intro u hu
  obtain ⟨i₀, hi₀⟩ := hu
  let v : List α := infSlice w i₀ (u.length + M)
  have hv_len : v.length = u.length + M := length_infSlice w i₀ (u.length + M)
  obtain ⟨R, hR⟩ := hw v ⟨i₀, by simp [v, hv_len]⟩
  rw [hv_len] at hR
  refine ⟨R, fun j ↦ ?_⟩
  obtain ⟨i, hji, hi_le, hi_eq⟩ := hR j
  exact ⟨i, hji, by omega, (infSlice_window_eq_of_infSlice_eq k F hi_eq).trans hi₀⟩

/-- Uniform recurrence is preserved under letterwise maps `n ↦ f (w n)`. -/
theorem IsUniformlyRecurrentOneSided.comp {w : ℕ → α} (hw : IsUniformlyRecurrentOneSided w)
    (f : α → β) : IsUniformlyRecurrentOneSided fun n ↦ f (w n) := by
  simpa only [Nat.add_zero] using hw.comp_window (l := 1) (fun _ ↦ 0) (fun g ↦ f (g 0))

/-- Recurrence is preserved under finite sliding-window maps
`n ↦ F (fun i ↦ w (n + k i))`. -/
theorem IsRecurrentOneSided.comp_window {w : ℕ → α} (hw : IsRecurrentOneSided w) {l : ℕ}
    (k : Fin l → ℕ) (F : (Fin l → α) → β) :
    IsRecurrentOneSided fun n ↦ F (fun i ↦ w (n + k i)) := by
  let M : ℕ := Finset.univ.sup k
  intro u hu N
  obtain ⟨i₀, hi₀⟩ := hu
  let v : List α := infSlice w i₀ (u.length + M)
  have hv_len : v.length = u.length + M := length_infSlice w i₀ (u.length + M)
  obtain ⟨i, hiN, hi_eq⟩ := hw v ⟨i₀, by simp [v, hv_len]⟩ N
  rw [hv_len] at hi_eq
  exact ⟨i, hiN, (infSlice_window_eq_of_infSlice_eq k F hi_eq).trans hi₀⟩

/-- Recurrence is preserved under letterwise maps `n ↦ f (w n)`. -/
theorem IsRecurrentOneSided.comp {w : ℕ → α} (hw : IsRecurrentOneSided w) (f : α → β) :
    IsRecurrentOneSided fun n ↦ f (w n) := by
  simpa only [Nat.add_zero] using hw.comp_window (l := 1) (fun _ ↦ 0) (fun g ↦ f (g 0))

end LinearRecurrence

/-! ### 2. Asymptotic-Density Obstructions and Aligned Base-`k` Block Sieving -/

section DensityObstructions

open ProbabilityTheory

/-- If `{n | w n = c}` has asymptotic natural density `1`, then `w` contains arbitrarily long
contiguous blocks equal to `c`. -/
theorem exists_forall_lt_eq_of_hasAsymptoticDensity_one {α : Type*} {w : ℕ → α} {c : α}
    (hd : HasAsymptoticDensity {n | w n = c} 1) (L : ℕ) :
    ∃ i : ℕ, ∀ r < L, w (i + r) = c := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨0, fun r hr ↦ (Nat.not_lt_zero r hr).elim⟩
  by_contra! hmiss
  let S : Set ℕ := {n | w n = c}
  have hdc : HasAsymptoticDensity Sᶜ 0 := by simpa only [sub_self] using hd.compl
  have hcount : ∀ q : ℕ, q ≤ natInitialCount Sᶜ (q * L) := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      have hdisj : Disjoint (Finset.range (q * L)) (Finset.Ico (q * L) (q * L + L)) :=
        Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at hx₁ hx₂; omega
      have hunion : Finset.range ((q + 1) * L) =
          Finset.range (q * L) ∪ Finset.Ico (q * L) (q * L + L) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Nat.succ_mul]; omega
      rw [natInitialCount_eq_card_filter, hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _) hdisj), ← natInitialCount_eq_card_filter]
      obtain ⟨r, hrL, hne⟩ := hmiss (q * L)
      have hpos : 1 ≤ ((Finset.Ico (q * L) (q * L + L)).filter (· ∈ Sᶜ)).card :=
        Finset.card_pos.mpr ⟨q * L + r,
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, hne⟩⟩
      omega
  have hdens_ge : ∀ q : ℕ, 0 < q → (1 : ℝ) / (L : ℝ) ≤ natInitialDensity Sᶜ (q * L) :=
    fun q hq ↦ by
      rw [natInitialDensity_def,
        div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.mul_pos hq hL)]
      have hc : (q : ℝ) ≤ (natInitialCount Sᶜ (q * L) : ℝ) := by exact_mod_cast hcount q
      calc
        1 * ((q * L : ℕ) : ℝ) = (q : ℝ) * (L : ℝ) := by push_cast; ring
        _ ≤ (natInitialCount Sᶜ (q * L) : ℝ) * (L : ℝ) := by gcongr
  have htend0 : Tendsto (fun q : ℕ ↦ natInitialDensity Sᶜ (q * L)) atTop (nhds 0) :=
    hdc.comp (tendsto_atTop_atTop.mpr fun M ↦
      ⟨M, fun q hq ↦ hq.trans (Nat.le_mul_of_pos_right q hL)⟩)
  have hle0 : (1 : ℝ) / (L : ℝ) ≤ 0 :=
    ge_of_tendsto htend0 (eventually_atTop.2 ⟨1, fun q hq ↦ hdens_ge q hq⟩)
  have hpos : (0 : ℝ) < (1 : ℝ) / (L : ℝ) := by positivity
  linarith

/-- If `{n | w n = c}` has asymptotic natural density `1` and `w` is not identically `c`, then
`w` is not uniformly recurrent. -/
theorem not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one {α : Type*} {w : ℕ → α}
    {c : α} (hd : HasAsymptoticDensity {n | w n = c} 1) (hm : ∃ m : ℕ, w m ≠ c) :
    ¬ IsUniformlyRecurrentOneSided w := by
  intro hur
  obtain ⟨m, hm⟩ := hm
  obtain ⟨R, hR⟩ := hur [w m] ⟨m, by simp⟩
  obtain ⟨j, hj⟩ := exists_forall_lt_eq_of_hasAsymptoticDensity_one hd R
  obtain ⟨i, hji, hi_le, hi_eq⟩ := hR j
  simp only [List.length_singleton] at hi_le
  simp only [List.length_singleton, infSlice_one, List.cons.injEq, and_true] at hi_eq
  have hwc := hj (i - j) (by omega)
  rw [Nat.add_sub_of_le hji] at hwc
  exact hm (hi_eq.symm.trans hwc)

/-- If `{n | w n = c}` has asymptotic natural density `1` and `w` is not identically `c`, then
`w` is not linearly recurrent. -/
theorem not_isLinearlyRecurrentOneSided_of_hasAsymptoticDensity_one {α : Type*} {w : ℕ → α}
    {c : α} (hd : HasAsymptoticDensity {n | w n = c} 1) (hm : ∃ m : ℕ, w m ≠ c) :
    ¬ IsLinearlyRecurrentOneSided w :=
  fun hlr ↦ not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one hd hm
    hlr.isUniformlyRecurrentOneSided

private lemma div_pow_mod_eq_mod_of_lt {k m j n : ℕ} (hk : 0 < k) (hj : j < m) :
    (n / k ^ j) % k = ((n % k ^ m) / k ^ j) % k := by
  have hm : m = j + 1 + (m - (j + 1)) := by omega
  have hmul : k * k ^ j ∣ k ^ m := by
    rw [hm, pow_add, pow_add, pow_one]
    exact ⟨k ^ (m - (j + 1)), by ring⟩
  obtain ⟨t, ht⟩ := hmul
  have hdecomp : n = k ^ m * (n / k ^ m) + n % k ^ m := (Nat.div_add_mod n (k ^ m)).symm
  have hdiv : n / k ^ j = k * (t * (n / k ^ m)) + (n % k ^ m) / k ^ j := by
    conv_lhs => rw [hdecomp]
    rw [show k ^ m * (n / k ^ m) + n % k ^ m =
        (n % k ^ m) + (k * (t * (n / k ^ m))) * k ^ j by rw [ht]; ring,
      Nat.add_mul_div_right _ _ (pow_pos hk j)]
    ring
  rw [hdiv, Nat.mul_add_mod]

private lemma ofDigits_lt_pow_of_forall_lt {k : ℕ} :
    ∀ (l : List ℕ), (∀ d ∈ l, d < k) → Nat.ofDigits k l < k ^ l.length
  | [], _ => by simp
  | d :: l, hl => by
    have hd : d < k := hl d List.mem_cons_self
    have ih := ofDigits_lt_pow_of_forall_lt l fun e he ↦ hl e (List.mem_cons_of_mem d he)
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    calc
      d + k * Nat.ofDigits k l < k + k * Nat.ofDigits k l := Nat.add_lt_add_right hd _
      _ = k * (Nat.ofDigits k l + 1) := by ring
      _ ≤ k * k ^ l.length := Nat.mul_le_mul_left k ih

private lemma eq_of_forall_div_pow_mod_eq {k L a b : ℕ} (_hk : 2 ≤ k) (ha : a < k ^ L)
    (hb : b < k ^ L) (h : ∀ s < L, (a / k ^ s) % k = (b / k ^ s) % k) : a = b := by
  induction L generalizing a b with
  | zero => simp at ha hb; omega
  | succ L ih =>
    have ha' : a / k < k ^ L := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ha)
    have hb' : b / k < k ^ L := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hb)
    have hdiv : a / k = b / k := ih ha' hb' fun s hs ↦ by
      simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using h (s + 1) (Nat.add_lt_add_right hs 1)
    have hmod : a % k = b % k := by simpa only [pow_zero, Nat.div_one] using h 0 (Nat.succ_pos L)
    rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, hdiv, hmod]

private lemma existsUnique_block_digits {k L : ℕ} (hk : 2 ≤ k) (B : Fin L → Fin k) :
    ∃! b₀ : ℕ, b₀ < k ^ L ∧ ∀ s : Fin L, (b₀ / k ^ (s : ℕ)) % k = B s := by
  let w : List ℕ := List.ofFn fun s : Fin L ↦ (B s : ℕ)
  have hw_lt : ∀ d ∈ w, d < k := fun d hd ↦ by
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hd; exact (B s).isLt
  let b₀ : ℕ := Nat.ofDigits k w
  have hb₀_lt : b₀ < k ^ L := by
    simpa [b₀, w, List.length_ofFn] using ofDigits_lt_pow_of_forall_lt w hw_lt
  have hb₀_dig : ∀ s : Fin L, (b₀ / k ^ (s : ℕ)) % k = B s := by
    have haux : ∀ (M : ℕ) (f : Fin M → ℕ), (∀ s, f s < k) →
        ∀ s : Fin M, (Nat.ofDigits k (List.ofFn f) / k ^ (s : ℕ)) % k = f s := by
      intro M f hf s
      induction M with
      | zero => exact Fin.elim0 s
      | succ M ih =>
        rw [List.ofFn_succ, Nat.ofDigits_cons]
        refine Fin.cases ?_ (fun t ↦ ?_) s
        · simp [Nat.mod_eq_of_lt (hf 0)]
        · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, add_comm,
            Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (hf 0), add_zero]
          exact ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) t
    exact haux L (fun s ↦ (B s : ℕ)) (fun s ↦ (B s).isLt)
  refine ⟨b₀, ⟨hb₀_lt, hb₀_dig⟩, fun b ⟨hb_lt, hb_dig⟩ ↦ ?_⟩
  exact eq_of_forall_div_pow_mod_eq hk hb_lt hb₀_lt fun s hs ↦
    (hb_dig ⟨s, hs⟩).trans (hb₀_dig ⟨s, hs⟩).symm

private lemma card_avoidAlignedBlock {k L : ℕ} (hk : 2 ≤ k) (B : Fin L → Fin k) (m : ℕ) :
    ((Finset.range (k ^ (L * m))).filter fun x ↦
      ∀ r < m, ∃ s : Fin L, (x / k ^ (r * L + s)) % k ≠ B s).card = (k ^ L - 1) ^ m := by
  classical
  have hk0 : 0 < k := by omega
  obtain ⟨b₀, ⟨hb₀_lt, hb₀_dig⟩, hb₀_uniq⟩ := existsUnique_block_digits hk B
  let P : ℕ → ℕ → Prop := fun m x ↦ ∀ r < m, ∃ s : Fin L, (x / k ^ (r * L + s)) % k ≠ B s
  induction m with
  | zero =>
    have heq : (Finset.range (k ^ (L * 0))).filter (P 0) = {0} := by ext x; simp [P]
    change ((Finset.range (k ^ (L * 0))).filter (P 0)).card = (k ^ L - 1) ^ 0
    rw [heq, Finset.card_singleton, pow_zero]
  | succ m ih =>
    change ((Finset.range (k ^ (L * (m + 1)))).filter (P (m + 1))).card = (k ^ L - 1) ^ (m + 1)
    let A := (Finset.range (k ^ (L * m))).filter (P m)
    let C := (Finset.range (k ^ L)).filter (· ≠ b₀)
    let f : ℕ × ℕ → ℕ := fun p ↦ p.1 + k ^ (L * m) * p.2
    have hdiv_add : ∀ y b s : ℕ, y < k ^ (L * m) →
        ((y + k ^ (L * m) * b) / k ^ (m * L + s)) % k = (b / k ^ s) % k := fun y b s hy ↦ by
      rw [mul_comm m L, pow_add, ← Nat.div_div_eq_div_mul, add_comm y,
        Nat.mul_add_div (pow_pos hk0 _), Nat.div_eq_of_lt hy, add_zero]
    have hbij :
        Finset.image f (A ×ˢ C) = (Finset.range (k ^ (L * (m + 1)))).filter (P (m + 1)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, A, C, f]
      constructor
      · rintro ⟨⟨y, b⟩, ⟨⟨hy_lt, hyP⟩, ⟨hb_lt, hb_ne⟩⟩, rfl⟩
        dsimp only at hy_lt hyP hb_lt hb_ne
        have hx_lt : y + k ^ (L * m) * b < k ^ (L * (m + 1)) := by
          rw [Nat.mul_succ, pow_add]
          nlinarith [pow_pos hk0 (L * m)]
        refine ⟨hx_lt, fun r hr ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | rfl
        · obtain ⟨s, hs⟩ := hyP r hr_lt
          have hrs : r * L + s < L * m := by have := s.isLt; nlinarith
          have hmod_eq : (y + k ^ (L * m) * b) % k ^ (L * m) = y := by
            rw [add_comm, Nat.mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy_lt]
          refine ⟨s, ?_⟩
          rw [div_pow_mod_eq_mod_of_lt hk0 hrs, hmod_eq]
          exact hs
        · by_contra! hmatch
          exact hb_ne (hb₀_uniq b ⟨hb_lt, fun s ↦ by rw [← hdiv_add y b s hy_lt]; exact hmatch s⟩)
      · rintro ⟨hx_lt, hxP⟩
        let y := x % k ^ (L * m); let b := x / k ^ (L * m)
        have hy_lt : y < k ^ (L * m) := Nat.mod_lt x (pow_pos hk0 _)
        have hb_lt : b < k ^ L := by
          rw [Nat.mul_succ, pow_add] at hx_lt
          exact Nat.div_lt_of_lt_mul hx_lt
        have hyx : y + k ^ (L * m) * b = x := Nat.mod_add_div x (k ^ (L * m))
        refine ⟨(y, b), ⟨⟨hy_lt, fun r hr ↦ ?_⟩, ⟨hb_lt, fun hbb₀ ↦ ?_⟩⟩, hyx⟩
        · obtain ⟨s, hs⟩ := hxP r (Nat.lt_succ_of_lt hr)
          have hrs : r * L + s < L * m := by have := s.isLt; nlinarith
          exact ⟨s, by rwa [← div_pow_mod_eq_mod_of_lt hk0 hrs]⟩
        · dsimp only at hbb₀
          obtain ⟨s, hs⟩ := hxP m (Nat.lt_succ_self m)
          apply hs
          rw [← hyx, hdiv_add y b s hy_lt, hbb₀, hb₀_dig]
    have hinj : Set.InjOn f (A ×ˢ C : Finset (ℕ × ℕ)) := by
      rintro ⟨y₁, b₁⟩ h₁ ⟨y₂, b₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      have hy1 : y₁ < k ^ (L * m) := Finset.mem_range.mp (Finset.mem_filter.mp h₁.1).1
      have hy2 : y₂ < k ^ (L * m) := Finset.mem_range.mp (Finset.mem_filter.mp h₂.1).1
      have hb_eq : b₁ = b₂ := by
        have := congrArg (· / k ^ (L * m)) heq
        dsimp only [f] at this
        rwa [add_comm y₁, add_comm y₂, Nat.mul_add_div (pow_pos hk0 _),
          Nat.mul_add_div (pow_pos hk0 _), Nat.div_eq_of_lt hy1, Nat.div_eq_of_lt hy2,
          add_zero, add_zero] at this
      have hy_eq : y₁ = y₂ := by
        have := congrArg (· % k ^ (L * m)) heq
        dsimp only [f] at this
        rwa [add_comm y₁, add_comm y₂, Nat.mul_comm (k ^ (L * m)), Nat.mul_comm (k ^ (L * m)),
          Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2] at this
      exact Prod.ext hy_eq hb_eq
    have hC_card : C.card = k ^ L - 1 := by
      have hdisj : C ∪ {b₀} = Finset.range (k ^ L) := by
        ext b
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, C]
        exact ⟨fun h ↦ h.elim And.left (fun h ↦ h ▸ hb₀_lt),
          fun hb ↦ (eq_or_ne b b₀).elim Or.inr (fun hne ↦ Or.inl ⟨hb, hne⟩)⟩
      have hcard := congrArg Finset.card hdisj
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp [C])),
        Finset.card_singleton, Finset.card_range] at hcard
      omega
    rw [← hbij, Finset.card_image_of_injOn hinj, Finset.card_product, ih, hC_card, pow_succ]

private lemma hasAsymptoticDensity_one_of_forall_lt_aux {S : Set ℕ}
    (h : ∀ ε > 0, ∃ U ⊆ S, ∃ d : ℝ, HasAsymptoticDensity U d ∧ 1 - ε < d) :
    HasAsymptoticDensity S 1 := by
  rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨U, hUS, d, hUd, hlt⟩ := h (ε / 2) (half_pos hε)
  rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop] at hUd
  obtain ⟨N, hN⟩ := hUd (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  have hU_le : natInitialDensity U n ≤ natInitialDensity S n := natInitialDensity_mono_set hUS n
  have hS_le : natInitialDensity S n ≤ 1 := natInitialDensity_le_one S n
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  constructor <;> linarith

/-- For `2 ≤ k`, `0 < L`, and any block `B : Fin L → Fin k`, if a property `P : ℕ → Prop` holds
whenever a number `n < k ^ (L * t)` contains `B` in at least one of its `t` aligned base-`k`
blocks of length `L`, then `{n | P n}` has asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_one_of_forall_contains_block {k L : ℕ} (hk : 2 ≤ k) (hL : 0 < L)
    (B : Fin L → Fin k) {P : ℕ → Prop}
    (hP : ∀ t n : ℕ, n < k ^ (L * t) →
      (∃ r < t, ∀ s : Fin L, (n / k ^ (r * L + s)) % k = B s) → P n) :
    HasAsymptoticDensity {n | P n} 1 := by
  classical
  refine hasAsymptoticDensity_one_of_forall_lt_aux fun ε hε ↦ ?_
  have hk0 : 0 < k := by omega
  have h2kL : 2 ≤ k ^ L := hk.trans (Nat.le_self_pow hL.ne' k)
  let q : ℝ := 1 - 1 / ((k ^ L : ℕ) : ℝ)
  have hq1 : q < 1 := by
    have : (0 : ℝ) < 1 / ((k ^ L : ℕ) : ℝ) := by positivity
    dsimp only [q]; linarith
  obtain ⟨m, hm_pow⟩ := exists_pow_lt_of_lt_one hε hq1
  let M : ℕ := k ^ (L * m)
  have hM : M ≠ 0 := (pow_pos hk0 (L * m)).ne'
  let hit : Finset ℕ := (Finset.range M).filter fun x ↦
    ∃ r < m, ∀ s : Fin L, (x / k ^ (r * L + s)) % k = B s
  let avoid : Finset ℕ := (Finset.range M).filter fun x ↦
    ∀ r < m, ∃ s : Fin L, (x / k ^ (r * L + s)) % k ≠ B s
  have hpart : hit ∪ avoid = Finset.range M := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, hit, avoid]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    by_cases h : ∃ r < m, ∀ s : Fin L, (x / k ^ (r * L + s)) % k = B s
    · exact Or.inl ⟨hx, h⟩
    · push Not at h; exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint hit avoid := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_filter, hit, avoid] at hx₁ hx₂
    obtain ⟨r, hr, hmatch⟩ := hx₁.2
    exact (hx₂.2 r hr).elim fun s hs ↦ hs (hmatch s)
  have hcard_sum : hit.card + avoid.card = M := by
    have h := congrArg Finset.card hpart
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_range] at h
  have havoid_card : avoid.card = (k ^ L - 1) ^ m := card_avoidAlignedBlock hk B m
  have hhit_card : hit.card = M - (k ^ L - 1) ^ m := by omega
  let U : Set ℕ := ⋃ x ∈ hit, {n : ℕ | n % M = x % M}
  have hU_sub : U ⊆ {n | P n} := fun n hn ↦ by
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hn
    obtain ⟨x, hx_hit, hx_mod⟩ := hn
    have hxM : x < M := Finset.mem_range.mp (Finset.mem_filter.mp hx_hit).1
    have hn_mod : n % M = x := hx_mod.trans (Nat.mod_eq_of_lt hxM)
    obtain ⟨r, hr_lt, hmatch⟩ := (Finset.mem_filter.mp hx_hit).2
    let t : ℕ := max m (n + 1)
    have hn_lt : n < k ^ (L * t) := by
      have hlt2 : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
      have hle_t : n + 1 ≤ L * t := (le_max_right m (n + 1)).trans (by
        calc t = 1 * t := (one_mul t).symm
          _ ≤ L * t := Nat.mul_le_mul_right t hL)
      exact hlt2.trans_le ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right hk0 hle_t))
    refine hP t n hn_lt ⟨r, hr_lt.trans_le (le_max_left m (n + 1)), fun s ↦ ?_⟩
    have hrs : r * L + s < L * m := by have := s.isLt; nlinarith
    rw [div_pow_mod_eq_mod_of_lt hk0 hrs, hn_mod]
    exact hmatch s
  have hpair : (hit : Set ℕ).PairwiseDisjoint fun x ↦ {n : ℕ | n % M = x % M} := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro n hnx hny
    have hxM : x < M := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hyM : y < M := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    exact hxy (by rw [← Nat.mod_eq_of_lt hxM, ← Nat.mod_eq_of_lt hyM, ← hnx, hny])
  have hdens_U : HasAsymptoticDensity U ((hit.card : ℝ) / (M : ℝ)) := by
    simpa [U, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using
      hasAsymptoticDensity_biUnion_disjoint hit hpair fun x _ ↦ hasAsymptoticDensity_mod hM x
  have hcard_le : (k ^ L - 1) ^ m ≤ M :=
    (Nat.pow_le_pow_left (Nat.sub_le _ _) m).trans_eq (by rw [← pow_mul])
  have hratio : ((hit.card : ℝ) / (M : ℝ)) = 1 - q ^ m := by
    rw [hhit_card, Nat.cast_sub hcard_le, sub_div, div_self (Nat.cast_ne_zero.mpr hM)]
    congr 1
    have hq_eq : q = ((k ^ L - 1 : ℕ) : ℝ) / ((k ^ L : ℕ) : ℝ) := by
      dsimp only [q]
      rw [Nat.cast_sub (by omega : 1 ≤ k ^ L), Nat.cast_one, sub_div,
        div_self (Nat.cast_ne_zero.mpr (by omega : k ^ L ≠ 0))]
    rw [hq_eq, div_pow]
    congr 1
    · push_cast; rfl
    · rw [show M = (k ^ L) ^ m by rw [← pow_mul]]; push_cast; rfl
  refine ⟨U, hU_sub, (hit.card : ℝ) / (M : ℝ), hdens_U, ?_⟩
  rw [hratio]
  linarith

end DensityObstructions

end InfiniteWord

/-!
### 3. Durand–Shallit Theorem (`IsAutomatic → IsUniformlyRecurrentOneSided → LinearRecurrence`)
-/

namespace TauCeti.IsAutomatic

open TauCeti

section DurandShallit

private def dfaoAdj {k : ℕ} {σ Δ : Type*} (M : DFAO (Fin k) σ Δ) (p q : σ) : Prop :=
  ∃ d : Fin k, M.step p d = q

private def relPow {σ : Type*} (A : σ → σ → Prop) : ℕ → σ → σ → Prop
  | 0, p, q => p = q
  | n + 1, p, q => ∃ r : σ, A p r ∧ relPow A n r q

private lemma relPow_iff_exists_list {k : ℕ} {σ Δ : Type*} (M : DFAO (Fin k) σ Δ)
    (n : ℕ) (p q : σ) :
    relPow (dfaoAdj M) n p q ↔ ∃ s : List (Fin k), s.length = n ∧ M.evalFrom p s = q := by
  induction n generalizing p with
  | zero =>
    exact ⟨by rintro rfl; exact ⟨[], rfl, by simp⟩,
      by rintro ⟨s, hs, rfl⟩; simp [List.length_eq_zero_iff.mp hs, relPow]⟩
  | succ n ih =>
    constructor
    · rintro ⟨r, ⟨d, rfl⟩, hrq⟩
      obtain ⟨s, hs, hsq⟩ := (ih (M.step p d)).mp hrq
      exact ⟨d :: s, by simp [hs], by simpa using hsq⟩
    · rintro ⟨s, hs, hsq⟩
      cases s with
      | nil => simp at hs
      | cons d s' =>
        simp only [List.length_cons, Nat.succ.injEq, DFAO.evalFrom_cons] at hs hsq
        exact ⟨M.step p d, ⟨d, rfl⟩, (ih (M.step p d)).mpr ⟨s', hs, hsq⟩⟩

private lemma exists_relPow_period {σ : Type*} [Finite σ] (A : σ → σ → Prop) :
    ∃ N d : ℕ, 0 < d ∧ ∀ n : ℕ, N ≤ n → relPow A (n + d) = relPow A n := by
  classical
  let f : ℕ → (σ → σ → Bool) := fun n p q ↦ decide (relPow A n p q)
  have hstep : ∀ a b : ℕ, f a = f b → f (a + 1) = f (b + 1) := fun a b hab ↦ by
    have hrel : relPow A a = relPow A b := funext fun p ↦ funext fun q ↦ by
      have h := congrFun (congrFun hab p) q
      simp only [f, decide_eq_decide] at h
      exact eq_iff_iff.mpr h
    funext p q
    exact congrArg (fun R : σ → σ → Prop ↦ decide (∃ r, A p r ∧ R r q)) hrel
  have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
    have : Finite ℕ := Finite.of_injective f hinj
    exact not_finite ℕ
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  wlog hlt : a < b generalizing a b
  · exact this b a hab_eq.symm hab_ne.symm ((lt_or_gt_of_ne hab_ne).resolve_left hlt)
  refine ⟨a, b - a, Nat.sub_pos_of_lt hlt, fun n hn ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hf_eq : ∀ t : ℕ, f (a + t + (b - a)) = f (a + t) := fun t ↦ by
    induction t with
    | zero => simpa [show a + (b - a) = b by omega] using hab_eq.symm
    | succ t ih =>
      rw [show a + (t + 1) + (b - a) = (a + t + (b - a)) + 1 by omega,
        show a + (t + 1) = (a + t) + 1 by omega]
      exact hstep _ _ ih
  funext p q
  have h := congrFun (congrFun (hf_eq t) p) q
  simp only [f, decide_eq_decide] at h
  exact eq_iff_iff.mpr h

private lemma relPow_eq_mod {σ : Type*} {A : σ → σ → Prop} {N d n : ℕ}
    (hper : ∀ m : ℕ, N ≤ m → relPow A (m + d) = relPow A m) (hn : N ≤ n) :
    relPow A (N + (n - N) % d) = relPow A n := by
  have hmul : ∀ q m : ℕ, N ≤ m → relPow A (m + q * d) = relPow A m := fun q ↦ by
    induction q with
    | zero => intro m _; simp
    | succ q ih =>
      intro m hm
      rw [Nat.succ_mul, ← add_assoc, hper (m + q * d) (hm.trans (Nat.le_add_right _ _)), ih m hm]
  have heq : N + (n - N) % d + ((n - N) / d) * d = n := by
    have hmod := Nat.mod_add_div (n - N) d
    rw [Nat.mul_comm] at hmod
    omega
  conv_rhs => rw [← heq]
  exact (hmul ((n - N) / d) (N + (n - N) % d) (Nat.le_add_right _ _)).symm

private lemma ofDigits_append_mul {k len_s t₀ z_rem z₁ x : ℕ} (w : List (Fin k))
    (s : List (Fin k)) (sr : List (Fin (2 * k + 1))) (hs : s.length = len_s)
    (hsr : sr.length = t₀) (hval_sr : Nat.ofDigits k (sr.map Fin.val) = z_rem)
    (hval_s : Nat.ofDigits k (s.map Fin.val).reverse = z₁)
    (hval_w : Nat.ofDigits k (w.map Fin.val).reverse = x) :
    let ι : Fin k → Fin (2 * k + 1) := Fin.castLE (by omega)
    Nat.ofDigits k (((w ++ s).map ι ++ sr.reverse).map Fin.val).reverse =
      (x * k ^ len_s + z₁) * k ^ t₀ + z_rem := by
  intro ι
  have hmap : ((w ++ s).map ι).map Fin.val = (w ++ s).map Fin.val := by
    simp [List.map_map, Function.comp_def, ι]
  rw [List.map_append, List.reverse_append, List.map_reverse, List.reverse_reverse,
    Nat.ofDigits_append, List.length_map, hsr, hval_sr, hmap,
    List.map_append, List.reverse_append, Nat.ofDigits_append,
    List.length_reverse, List.length_map, hs, hval_s, hval_w]
  ring

/-- **Durand–Shallit theorem**: for `2 ≤ k`, every uniformly recurrent `k`-automatic sequence is
linearly recurrent. -/
theorem isLinearlyRecurrentOneSided {k : ℕ} [NeZero k] {Δ : Type*} {a : ℕ → Δ}
    (hk : 2 ≤ k) (ha : IsAutomatic k a)
    (hur : InfiniteWord.IsUniformlyRecurrentOneSided a) :
    InfiniteWord.IsLinearlyRecurrentOneSided a := by
  obtain ⟨σ, _, M, hM⟩ :=
    (isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (d := 2 * k) hk (by omega)).mp ha
  let ι : Fin k → Fin (2 * k + 1) := Fin.castLE (by omega)
  let M₀ : DFAO (Fin k) σ Δ := M.comap ι
  obtain ⟨N, d, hd_pos, hper⟩ := exists_relPow_period (dfaoAdj M₀)
  let K : ℕ := 3 * k ^ (N + d + 1)
  refine ⟨K, Nat.mul_pos (by decide) (pow_pos (by omega) _), fun u hu hne ↦ ?_⟩
  let m : ℕ := u.length
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hne
  have hm1 : 1 ≤ m := hm_pos
  obtain ⟨R, hR⟩ := hur u hu
  let t₀ : ℕ := max 1 (Nat.clog k m)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hm_le_pow : m ≤ k ^ t₀ := by
    rcases eq_or_lt_of_le hm1 with hm_eq | hm2
    · exact hm_eq ▸ Nat.one_le_pow _ _ (by omega)
    · exact (Nat.le_pow_clog (by omega) m).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hpow_le_km : k ^ t₀ ≤ k * m := by
    rcases eq_or_lt_of_le hm1 with hm_eq | hm2
    · simp [t₀, ← hm_eq]
    · have hc_pos : 0 < Nat.clog k m := Nat.clog_pos (by omega) hm2
      have ht₀_eq : t₀ = Nat.clog k m := max_eq_right hc_pos
      have hlt : k ^ (t₀ - 1) < m := by
        rw [ht₀_eq, ← Nat.pred_eq_sub_one]; exact Nat.pow_pred_clog_lt_self k hm2
      rw [← Nat.sub_add_cancel ht₀_pos, pow_succ']; exact Nat.mul_le_mul_left k hlt.le
  let n₁ : ℕ := N + R + m
  have hR_le_pow : R + m ≤ k ^ (n₁ + t₀) :=
    Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  let n₁' : ℕ := N + (n₁ - N) % d
  have hn₁'_lt : n₁' < N + d := by have := Nat.mod_lt (n₁ - N) hd_pos; omega
  have hrel_eq : relPow (dfaoAdj M₀) n₁' = relPow (dfaoAdj M₀) n₁ :=
    relPow_eq_mod hper (by omega)
  let L : ℕ := n₁' + t₀
  intro j
  let x : ℕ := j / k ^ L + 1
  have hLk_pos : 0 < k ^ L := pow_pos (by omega) L
  have hj_lt_x : j < x * k ^ L := by
    dsimp only [x]; rw [Nat.add_one_mul]; exact Nat.lt_div_mul_add hLk_pos
  have hx_le_j : x * k ^ L ≤ j + k ^ L := by
    dsimp only [x]; rw [Nat.add_one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self j (k ^ L)) (k ^ L)
  let w_x : List (Fin k) := ((Nat.digits k x).map (Fin.ofNat k)).reverse
  have hw_x_val : Nat.ofDigits k (w_x.map Fin.val).reverse = x := by
    simp only [w_x, List.map_reverse, List.reverse_reverse, Nat.map_val_map_ofNat_digits hk,
      Nat.ofDigits_digits]
  let q : σ := M₀.eval w_x
  obtain ⟨i₀, hi₀_ge, hi₀_le, hi₀_eq⟩ := hR (x * k ^ (n₁ + t₀))
  let z : ℕ := i₀ - x * k ^ (n₁ + t₀)
  have hz_lt : z < k ^ (n₁ + t₀) := by omega
  let z₁ : ℕ := z / k ^ t₀; let z₂ : ℕ := z % k ^ t₀
  have hz₁_lt : z₁ < k ^ n₁ := by
    rw [pow_add] at hz_lt; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hz_lt)
  have hz₂_lt : z₂ < k ^ t₀ := Nat.mod_lt z (pow_pos (by omega) t₀)
  have hz_decomp : z₁ * k ^ t₀ + z₂ = z := by rw [mul_comm]; exact Nat.div_add_mod z (k ^ t₀)
  let s₁ : List (Fin k) :=
    ((Nat.digits k z₁ ++ List.replicate (n₁ - (Nat.digits k z₁).length) 0).map
      (Fin.ofNat k)).reverse
  have hs₁_len : s₁.length = n₁ := by
    have hlen : (Nat.digits k z₁).length ≤ n₁ := (Nat.digits_length_le_iff hk z₁).mpr hz₁_lt
    simp only [s₁, List.length_reverse, List.length_map, List.length_append, List.length_replicate]
    omega
  have hs₁_val : Nat.ofDigits k (s₁.map Fin.val).reverse = z₁ := by
    rw [List.map_reverse, List.reverse_reverse, List.map_append, List.map_append,
      Nat.map_val_map_ofNat_digits hk, List.map_map]
    simp only [Function.comp_def, List.map_replicate, Fin.val_ofNat, Nat.zero_mod,
      Nat.ofDigits_append, Nat.ofDigits_replicate_zero, mul_zero, add_zero, Nat.ofDigits_digits]
  let p₂ : σ := M₀.evalFrom q s₁
  obtain ⟨s₁', hs₁'_len, hs₁'_eval⟩ := (relPow_iff_exists_list M₀ n₁' q p₂).mp
    (hrel_eq ▸ (relPow_iff_exists_list M₀ n₁ q p₂).mpr ⟨s₁, hs₁_len, rfl⟩)
  let z₁' : ℕ := Nat.ofDigits k (s₁'.map Fin.val).reverse
  have hz₁'_lt : z₁' < k ^ n₁' := by
    have hlt := InfiniteWord.ofDigits_lt_pow_of_forall_lt (s₁'.map Fin.val).reverse
      fun e he ↦ by
        simp only [List.mem_reverse, List.mem_map] at he; obtain ⟨c, _, rfl⟩ := he; exact c.isLt
    simpa [z₁', hs₁'_len] using hlt
  let i : ℕ := (x * k ^ n₁' + z₁') * k ^ t₀ + z₂
  have hji : j ≤ i := by
    have h1 : x * k ^ L ≤ (x * k ^ n₁' + z₁') * k ^ t₀ := by
      dsimp only [L]; rw [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    exact hj_lt_x.le.trans (h1.trans (Nat.le_add_right _ _))
  have hi_le : i + m ≤ j + K * m := by
    have hrem_lt : z₁' * k ^ t₀ + z₂ < k ^ L := by
      dsimp only [L]; rw [pow_add]
      calc z₁' * k ^ t₀ + z₂ < z₁' * k ^ t₀ + k ^ t₀ := Nat.add_lt_add_left hz₂_lt _
        _ = (z₁' + 1) * k ^ t₀ := by ring
        _ ≤ k ^ n₁' * k ^ t₀ := Nat.mul_le_mul_right _ hz₁'_lt
    have hi_lt : i < j + 2 * k ^ L := by
      have hpowL : x * k ^ n₁' * k ^ t₀ = x * k ^ L := by
        dsimp only [L]; rw [mul_assoc, ← pow_add]
      dsimp only [i]; rw [add_mul, add_assoc, hpowL]; omega
    have hm_le_L : m ≤ k ^ L := hm_le_pow.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hkL_bound : k ^ L ≤ k ^ (N + d + 1) * m := by
      calc k ^ L = k ^ n₁' * k ^ t₀ := pow_add k n₁' t₀
        _ ≤ k ^ (N + d) * (k * m) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hn₁'_lt.le) hpow_le_km
        _ = k ^ (N + d + 1) * m := by rw [pow_succ, mul_assoc]
    calc i + m ≤ j + 2 * k ^ L + k ^ L := Nat.add_le_add hi_lt.le hm_le_L
      _ = j + 3 * k ^ L := by ring
      _ ≤ j + 3 * (k ^ (N + d + 1) * m) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 3 hkL_bound) j
      _ = j + K * m := by dsimp only [K]; ring
  refine ⟨i, hji, hi_le, List.ext_getElem (by simp only [InfiniteWord.length_infSlice])
      fun r hr _ ↦ ?_⟩
  rw [InfiniteWord.length_infSlice] at hr
  rw [InfiniteWord.getElem_infSlice]
  have hz₂r_le : z₂ + r ≤ 2 * k ^ t₀ := by
    have : z₂ + r < k ^ t₀ + m := Nat.add_lt_add hz₂_lt hr; omega
  obtain ⟨s_r, hs_r_len, hs_r_val⟩ :=
    Nat.exists_length_eq_ofDigits_eq_of_le_two_mul_pow ht₀_pos hz₂r_le
  let W₁ : List (Fin (2 * k + 1)) := (w_x ++ s₁).map ι ++ s_r.reverse
  let W₂ : List (Fin (2 * k + 1)) := (w_x ++ s₁').map ι ++ s_r.reverse
  have hW₁_val : Nat.ofDigits k (W₁.map Fin.val).reverse = i₀ + r := by
    rw [ofDigits_append_mul w_x s₁ s_r hs₁_len hs_r_len hs_r_val hs₁_val hw_x_val]
    calc (x * k ^ n₁ + z₁) * k ^ t₀ + (z₂ + r) =
        x * (k ^ n₁ * k ^ t₀) + (z₁ * k ^ t₀ + z₂) + r := by ring
      _ = x * k ^ (n₁ + t₀) + z + r := by rw [← pow_add, hz_decomp]
      _ = i₀ + r := by omega
  have hW₂_val : Nat.ofDigits k (W₂.map Fin.val).reverse = i + r := by
    rw [ofDigits_append_mul w_x s₁' s_r hs₁'_len hs_r_len hs_r_val rfl hw_x_val]
    dsimp only [i, z₁']; ring
  have hstate₁ : M.eval ((w_x ++ s₁).map ι) = p₂ := by
    rw [← DFAO.eval_comap (M := M) ι]; change M₀.eval (w_x ++ s₁) = p₂; rw [DFAO.eval_append]
  have hstate₂ : M.eval ((w_x ++ s₁').map ι) = p₂ := by
    rw [← DFAO.eval_comap (M := M) ι]; change M₀.eval (w_x ++ s₁') = p₂
    rw [DFAO.eval_append]; exact hs₁'_eval
  have ha_eq : a (i + r) = a (i₀ + r) := by
    rw [← hW₂_val, ← hM W₂, ← hW₁_val, ← hM W₁]
    simp only [W₁, W₂, DFAO.eval_append, hstate₁, hstate₂]
  have hi₀_r : a (i₀ + r) = u[r] := by
    have hr' : r < (InfiniteWord.infSlice a i₀ m).length := by
      simpa only [InfiniteWord.length_infSlice] using hr
    have hget : (InfiniteWord.infSlice a i₀ m)[r]'hr' = u[r] := by simp [hi₀_eq, m]
    rw [← hget, InfiniteWord.getElem_infSlice]
  exact ha_eq.trans hi₀_r

/-- For `2 ≤ k` and a `k`-automatic sequence `a`, linear recurrence is equivalent to uniform
recurrence. -/
theorem isLinearlyRecurrentOneSided_iff_isUniformlyRecurrentOneSided
    {k : ℕ} [NeZero k] {Δ : Type*} {a : ℕ → Δ} (hk : 2 ≤ k) (ha : IsAutomatic k a) :
    InfiniteWord.IsLinearlyRecurrentOneSided a ↔ InfiniteWord.IsUniformlyRecurrentOneSided a :=
  ⟨InfiniteWord.IsLinearlyRecurrentOneSided.isUniformlyRecurrentOneSided,
    ha.isLinearlyRecurrentOneSided hk⟩

end DurandShallit

end TauCeti.IsAutomatic

/-! ### 4. Finite-Ring Matrix Linear Representations -/

namespace InfiniteWord

open Matrix TauCeti

/-- A **`k`-linear representation** over a semiring `R` with state index type `m`, consisting of
an initial row vector `init : m → R`, digit transition matrices `step : Fin k → Matrix m m R`, and
a final column vector `final : m → R`. -/
@[ext]
structure LinearRep (k : ℕ) (R : Type*) (m : Type*) where
  /-- Initial row vector `init : m → R`. -/
  init : m → R
  /-- Transition matrix `step d : Matrix m m R` for each digit `d : Fin k`. -/
  step : Fin k → Matrix m m R
  /-- Final column vector `final : m → R`. -/
  final : m → R

namespace LinearRep

section Basic

variable {k : ℕ} {R : Type*} {m : Type*} [Semiring R] [Fintype m] [DecidableEq m]

/-- Matrix product `rep.step d₀ * ... * rep.step d_{r-1}` along a digit word `w : List (Fin k)`. -/
def wordProd (rep : LinearRep k R m) (w : List (Fin k)) : Matrix m m R :=
  (w.map rep.step).prod

/-- Definitional unfolding of `LinearRep.wordProd`. -/
theorem wordProd_def (rep : LinearRep k R m) (w : List (Fin k)) :
    rep.wordProd w = (w.map rep.step).prod := rfl

/-- The matrix word product of the empty word is the identity matrix `1`. -/
@[simp, grind =]
theorem wordProd_nil (rep : LinearRep k R m) : rep.wordProd [] = 1 := rfl

/-- The matrix word product of `d :: w` multiplies `rep.step d` on the left of `rep.wordProd w`. -/
@[simp, grind =]
theorem wordProd_cons (rep : LinearRep k R m) (d : Fin k) (w : List (Fin k)) :
    rep.wordProd (d :: w) = rep.step d * rep.wordProd w := rfl

/-- Matrix word products respect list concatenation. -/
@[simp, grind =]
theorem wordProd_append (rep : LinearRep k R m) (u v : List (Fin k)) :
    rep.wordProd (u ++ v) = rep.wordProd u * rep.wordProd v := by simp [wordProd_def]

/-- Evaluation `rep.init ⬝ᵥ (rep.wordProd w *ᵥ rep.final)` of `rep` on a digit word `w`. -/
def evalWord (rep : LinearRep k R m) (w : List (Fin k)) : R :=
  dotProduct rep.init (rep.wordProd w *ᵥ rep.final)

/-- Definitional unfolding of `LinearRep.evalWord`. -/
theorem evalWord_def (rep : LinearRep k R m) (w : List (Fin k)) :
    rep.evalWord w = dotProduct rep.init (rep.wordProd w *ᵥ rep.final) := rfl

/-- Dot-product formula for `LinearRep.evalWord`. -/
@[simp, grind =]
theorem evalWord_eq_dotProduct (rep : LinearRep k R m) (w : List (Fin k)) :
    rep.evalWord w = dotProduct rep.init (rep.wordProd w *ᵥ rep.final) := rfl

/-- Left-row-vector dot-product form for `LinearRep.evalWord`. -/
theorem evalWord_eq_vecMul_dotProduct (rep : LinearRep k R m) (w : List (Fin k)) :
    rep.evalWord w = dotProduct (rep.init ᵥ* rep.wordProd w) rep.final :=
  Matrix.dotProduct_mulVec _ _ _

/-- Matrix-vector product of `rep.wordProd (List.replicate t 0)` with `rep.final` when
`rep.step 0 *ᵥ rep.final = rep.final`. -/
@[simp, grind =]
theorem wordProd_replicate_zero_mulVec [NeZero k] (rep : LinearRep k R m)
    (h0 : rep.step 0 *ᵥ rep.final = rep.final) (t : ℕ) :
    rep.wordProd (List.replicate t 0) *ᵥ rep.final = rep.final := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.replicate_succ, wordProd_cons, ← Matrix.mulVec_mulVec, ih, h0]

/-- Appending trailing zero digits preserves `rep.evalWord` whenever
`rep.step 0 *ᵥ rep.final = rep.final`. -/
@[grind =]
theorem eval_append_zeros [NeZero k] (rep : LinearRep k R m)
    (h0 : rep.step 0 *ᵥ rep.final = rep.final) (w : List (Fin k)) (t : ℕ) :
    rep.evalWord (w ++ List.replicate t 0) = rep.evalWord w := by
  rw [evalWord_eq_dotProduct, wordProd_append, ← Matrix.mulVec_mulVec,
    wordProd_replicate_zero_mulVec rep h0 t, ← evalWord_eq_dotProduct]

/-- The sequence `ℕ → R` generated by `rep` on canonical least-significant-digit-first base-`k`
expansions `Nat.digits k n`. -/
def eval [NeZero k] (rep : LinearRep k R m) (n : ℕ) : R :=
  rep.evalWord ((Nat.digits k n).map (Fin.ofNat k))

/-- Definitional unfolding of `LinearRep.eval`. -/
theorem eval_def [NeZero k] (rep : LinearRep k R m) (n : ℕ) :
    rep.eval n = rep.evalWord ((Nat.digits k n).map (Fin.ofNat k)) := rfl

/-- State column vector `rep.wordProd ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.final`
associated to `n : ℕ`. -/
def stateVec [NeZero k] (rep : LinearRep k R m) (n : ℕ) : m → R :=
  rep.wordProd ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.final

/-- Definitional unfolding of `LinearRep.stateVec`. -/
theorem stateVec_def [NeZero k] (rep : LinearRep k R m) (n : ℕ) :
    rep.stateVec n = rep.wordProd ((Nat.digits k n).map (Fin.ofNat k)) *ᵥ rep.final := rfl

/-- At `0`, the state vector of `rep` equals `rep.final`. -/
@[simp, grind =]
theorem stateVec_zero [NeZero k] (rep : LinearRep k R m) : rep.stateVec 0 = rep.final := by
  simp [stateVec_def]

/-- Relation between `rep.eval n` and `rep.stateVec n`. -/
theorem eval_eq_dotProduct_stateVec [NeZero k] (rep : LinearRep k R m) (n : ℕ) :
    rep.eval n = dotProduct rep.init (rep.stateVec n) := rfl

/-- Self-similarity recurrence of `rep.stateVec` for `2 ≤ k` under
`rep.step 0 *ᵥ rep.final = rep.final`. -/
@[simp, grind =]
theorem stateVec_mul_add [NeZero k] (rep : LinearRep k R m) (hk : 2 ≤ k)
    (h0 : rep.step 0 *ᵥ rep.final = rep.final) (d : Fin k) (n : ℕ) :
    rep.stateVec (k * n + d) = rep.step d *ᵥ rep.stateVec n := by
  by_cases h : (d : ℕ) = 0 ∧ n = 0
  · rcases h with ⟨hd0, rfl⟩; obtain rfl : d = 0 := Fin.ext hd0; simpa using h0.symm
  · have hdig : Nat.digits k (k * n + d) = (d : ℕ) :: Nat.digits k n := by
      rw [add_comm]; exact Nat.digits_add k hk d n d.isLt (not_and_or.mp h)
    have hfin : Fin.ofNat k (d : ℕ) = d := Fin.ext (by simp)
    rw [stateVec_def, stateVec_def, hdig, List.map_cons, hfin, wordProd_cons,
      ← Matrix.mulVec_mulVec]

/-- Every linear representation over a finite semiring `R` with finite index type `m` computes a
`k`-automatic sequence `rep.eval : ℕ → R`. -/
theorem isAutomatic_eval [NeZero k] [Finite R] (rep : LinearRep k R m) :
    IsAutomatic k rep.eval := by
  let M : DFAO (Fin k) (m → R) R :=
    { step := fun v d ↦ v ᵥ* rep.step d
      start := rep.init
      output := fun v ↦ dotProduct v rep.final }
  have heval : ∀ (v : m → R) (w : List (Fin k)), M.evalFrom v w = v ᵥ* rep.wordProd w := by
    intro v w
    induction w generalizing v with
    | nil => simp [M]
    | cons d w ih =>
      rw [DFAO.evalFrom_cons]
      change M.evalFrom (v ᵥ* rep.step d) w = v ᵥ* rep.wordProd (d :: w)
      rw [ih (v ᵥ* rep.step d), wordProd_cons, Matrix.vecMul_vecMul]
  convert M.isAutomatic with n
  dsimp only [M]
  rw [DFAO.eval_eq_evalFrom, heval, eval_def]
  exact rep.evalWord_eq_vecMul_dotProduct ((Nat.digits k n).map (Fin.ofNat k))

omit [DecidableEq m] in
/-- The `k`-uniform morphism on `m → R` induced by `rep.step` acting on column vectors. -/
def toUniformMorphism (rep : LinearRep k R m) : UniformMorphism k (m → R) where
  block v d := rep.step d *ᵥ v

omit [DecidableEq m] in
/-- Definitional unfolding of `LinearRep.toUniformMorphism`. -/
theorem toUniformMorphism_def (rep : LinearRep k R m) :
    rep.toUniformMorphism = ⟨fun v d ↦ rep.step d *ᵥ v⟩ := rfl

omit [DecidableEq m] in
/-- Block evaluation of `rep.toUniformMorphism`. -/
@[simp, grind =]
theorem toUniformMorphism_block (rep : LinearRep k R m) (v : m → R) (d : Fin k) :
    rep.toUniformMorphism.block v d = rep.step d *ᵥ v := rfl

omit [DecidableEq m] in
/-- Prolongability of `rep.toUniformMorphism` at `rep.final` is equivalent to
`rep.step 0 *ᵥ rep.final = rep.final`. -/
theorem isProlongable_toUniformMorphism_iff [NeZero k] (rep : LinearRep k R m) :
    rep.toUniformMorphism.IsProlongable rep.final ↔ rep.step 0 *ᵥ rep.final = rep.final := by
  rw [UniformMorphism.isProlongable_iff, toUniformMorphism_block]

/-- For `2 ≤ k` and `rep.step 0 *ᵥ rep.final = rep.final`, the morphic fixed point of
`rep.toUniformMorphism` starting at `rep.final` equals `rep.stateVec`. -/
theorem fixedPoint_toUniformMorphism [NeZero k] (rep : LinearRep k R m) (hk : 2 ≤ k)
    (h0 : rep.step 0 *ᵥ rep.final = rep.final) :
    rep.toUniformMorphism.fixedPoint rep.final = rep.stateVec := by
  symm
  refine ((rep.isProlongable_toUniformMorphism_iff.mpr h0).eq_fixedPoint_iff hk).mpr
    ⟨rep.stateVec_zero, fun n d ↦ ?_⟩
  simp [stateVec_mul_add rep hk h0]

end Basic

end LinearRep

/-! ### 5. Concrete Witnesses and Sharpness Examples -/

section Witnesses

/-- Every constant one-sided infinite word is linearly recurrent. -/
theorem isLinearlyRecurrentOneSided_const {α : Type*} (c : α) :
    InfiniteWord.IsLinearlyRecurrentOneSided (fun _ : ℕ ↦ c) := by
  refine ⟨1, Nat.zero_lt_one, fun u ⟨i₀, hi₀⟩ _ j ↦ ⟨j, le_rfl, by rw [one_mul], ?_⟩⟩
  have hlen : (InfiniteWord.infSlice (fun _ : ℕ ↦ c) j u.length).length = u.length :=
    InfiniteWord.length_infSlice _ _ _
  refine List.ext_getElem hlen fun r hr _ ↦ ?_
  have hr' : r < u.length := by simpa only [InfiniteWord.length_infSlice] using hr
  have h1 : (InfiniteWord.infSlice (fun _ : ℕ ↦ c) j u.length)[r] = c :=
    InfiniteWord.getElem_infSlice _ _ _ _ hr
  have h2 : (InfiniteWord.infSlice (fun _ : ℕ ↦ c) i₀ u.length)[r]'(by simp [hr']) = c :=
    InfiniteWord.getElem_infSlice _ _ _ _ _
  rw [h1, ← h2]
  simp only [hi₀]

/-- The period-2 alternating word `i ↦ (i % 2 = 0)` is linearly recurrent. -/
theorem isLinearlyRecurrentOneSided_alternating :
    InfiniteWord.IsLinearlyRecurrentOneSided (fun i : ℕ ↦ decide (i % 2 = 0)) := by
  refine ⟨2, by decide, fun u ⟨i₀, hi₀⟩ hne j ↦ ?_⟩
  have hlen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  let i : ℕ := if j % 2 = i₀ % 2 then j else j + 1
  have hpar : i % 2 = i₀ % 2 := by dsimp only [i]; split_ifs with h <;> omega
  refine ⟨i, by dsimp only [i]; split_ifs <;> omega, by dsimp only [i]; split_ifs <;> omega, ?_⟩
  rw [← hi₀]
  refine List.ext_getElem (by simp) fun r _ _ ↦ ?_
  rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, decide_eq_decide]
  omega

/-- The Thue–Morse sequence is uniformly recurrent. -/
theorem isUniformlyRecurrentOneSided_thueMorse :
    InfiniteWord.IsUniformlyRecurrentOneSided thueMorse := by
  have hblock : ∀ m q r : ℕ, r < 2 ^ m →
      thueMorse (2 ^ m * q + r) = xor (thueMorse q) (thueMorse r) := by
    intro m
    induction m with
    | zero => intro q r hr; obtain rfl : r = 0 := (by simpa using hr); simp [thueMorse_zero]
    | succ m ih =>
      intro q r hr
      have hr2 : r / 2 < 2 ^ m := by rw [pow_succ] at hr; omega
      have hpow : 2 ^ (m + 1) * q = 2 * (2 ^ m * q) := by rw [pow_succ']; ring
      rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
      · have h1 : 2 ^ (m + 1) * q + r = 2 * (2 ^ m * q + r / 2) := by omega
        have h2 : r = 2 * (r / 2) := by omega
        rw [h1, thueMorse_two_mul, ih q (r / 2) hr2]; conv_rhs => rw [h2, thueMorse_two_mul]
      · have h1 : 2 ^ (m + 1) * q + r = 2 * (2 ^ m * q + r / 2) + 1 := by omega
        have h2 : r = 2 * (r / 2) + 1 := by omega
        rw [h1, thueMorse_two_mul_add_one, ih q (r / 2) hr2]
        conv_rhs => rw [h2, thueMorse_two_mul_add_one]
        cases thueMorse q <;> cases thueMorse (r / 2) <;> rfl
  intro u ⟨i₀, hi₀⟩
  let m : ℕ := i₀ + u.length
  have hm_le : i₀ + u.length ≤ 2 ^ m := Nat.lt_two_pow_self.le
  refine ⟨4 * 2 ^ m, fun j ↦ ?_⟩
  let q : ℕ := j / 2 ^ m + 1
  have hj_lt : j < q * 2 ^ m := by
    dsimp only [q]; rw [Nat.add_one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hq_le : q * 2 ^ m ≤ j + 2 ^ m := by
    dsimp only [q]; rw [Nat.add_one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self j _) _
  have hq_false : ∃ q' : ℕ, q ≤ q' ∧ q' ≤ q + 2 ∧ thueMorse q' = false := by
    rcases Nat.mod_two_eq_zero_or_one q with hpar | hpar
    · cases htk : thueMorse (q / 2)
      · exact ⟨q, le_rfl, by omega, by rw [show q = 2 * (q / 2) by omega, thueMorse_two_mul, htk]⟩
      · exact ⟨q + 1, Nat.le_succ q, by omega, by
          rw [show q = 2 * (q / 2) by omega, thueMorse_two_mul_add_one, htk]; rfl⟩
    · cases htk : thueMorse ((q + 1) / 2)
      · exact ⟨q + 1, Nat.le_succ q, by omega, by
          rw [show q + 1 = 2 * ((q + 1) / 2) by omega, thueMorse_two_mul, htk]⟩
      · exact ⟨q + 2, by omega, by omega, by
          rw [show q + 2 = 2 * ((q + 1) / 2) + 1 by omega, thueMorse_two_mul_add_one, htk]; rfl⟩
  obtain ⟨q', hqq', hq'_le, htk⟩ := hq_false
  refine ⟨2 ^ m * q' + i₀, ?_, ?_, ?_⟩
  · exact (calc j < q * 2 ^ m := hj_lt
      _ = 2 ^ m * q := Nat.mul_comm q _
      _ ≤ 2 ^ m * q' := Nat.mul_le_mul_left _ hqq'
      _ ≤ 2 ^ m * q' + i₀ := Nat.le_add_right _ _).le
  · rw [add_assoc]
    calc 2 ^ m * q' + (i₀ + u.length) ≤ 2 ^ m * (q + 2) + 2 ^ m :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hq'_le) hm_le
      _ = q * 2 ^ m + 3 * 2 ^ m := by ring
      _ ≤ j + 4 * 2 ^ m := by linarith
  · refine List.ext_getElem (by rw [InfiniteWord.length_infSlice, ← hi₀,
        InfiniteWord.length_infSlice]) fun r hr _ ↦ ?_
    rw [InfiniteWord.length_infSlice] at hr
    have hget : (InfiniteWord.infSlice thueMorse i₀ u.length)[r]'(by simp [hr]) =
        u[r] := by simp [hi₀]
    rw [InfiniteWord.getElem_infSlice, Nat.add_assoc, hblock m q' (i₀ + r) (by omega), htk, ← hget,
      InfiniteWord.getElem_infSlice]
    cases thueMorse (i₀ + r) <;> rfl

/-- By the Durand–Shallit theorem, the Thue–Morse sequence is linearly recurrent. -/
theorem isLinearlyRecurrentOneSided_thueMorse :
    InfiniteWord.IsLinearlyRecurrentOneSided thueMorse :=
  isAutomatic_thueMorse.isLinearlyRecurrentOneSided (by decide)
    isUniformlyRecurrentOneSided_thueMorse

/-- The one-sided impulse word `i ↦ decide (i = 0)` is not linearly recurrent. -/
theorem not_isLinearlyRecurrentOneSided_impulse :
    ¬ InfiniteWord.IsLinearlyRecurrentOneSided (fun i : ℕ ↦ decide (i = 0)) :=
  fun h ↦ InfiniteWord.not_isUniformlyRecurrentOneSided_impulse h.isUniformlyRecurrentOneSided

/-- A `2`-state linear representation over `ZMod 2` computing the indicator of `thueMorse` in
`ZMod 2`. -/
def thueMorseLinearRep : LinearRep 2 (ZMod 2) (Fin 2) where
  init := ![1, 0]
  step d :=
    if (d : ℕ) = 0 then 1 else Matrix.of fun i j : Fin 2 ↦ if i = 0 ∨ j = 1 then 1 else 0
  final := ![0, 1]

/-- Definitional unfolding of `thueMorseLinearRep`. -/
theorem thueMorseLinearRep_def :
    thueMorseLinearRep =
      ⟨![1, 0], fun d ↦
        if (d : ℕ) = 0 then 1 else Matrix.of fun i j : Fin 2 ↦ if i = 0 ∨ j = 1 then 1 else 0,
        ![0, 1]⟩ := rfl

/-- Digit `0` fixes `thueMorseLinearRep.final`. -/
theorem thueMorseLinearRep_step_zero_mulVec_final :
    thueMorseLinearRep.step 0 *ᵥ thueMorseLinearRep.final = thueMorseLinearRep.final := by
  simp [thueMorseLinearRep]

/-- `thueMorseLinearRep.eval n` equals `1 : ZMod 2` when `thueMorse n` is `true`, and `0` when
`thueMorse n` is `false`. -/
theorem thueMorseLinearRep_eval (n : ℕ) :
    thueMorseLinearRep.eval n = if thueMorse n then (1 : ZMod 2) else 0 := by
  have h0 := thueMorseLinearRep_step_zero_mulVec_final
  have hvec : ∀ m : ℕ,
      thueMorseLinearRep.stateVec m = ![if thueMorse m then (1 : ZMod 2) else 0, 1] := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [thueMorseLinearRep]
      · rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
        · have hm_eq : m = 2 * (m / 2) + ((0 : Fin 2) : ℕ) := by omega
          have hstep := LinearRep.stateVec_mul_add thueMorseLinearRep (by decide) h0 0 (m / 2)
          rw [← hm_eq, ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide))] at hstep
          have htm : thueMorse m = thueMorse (m / 2) := by
            conv_lhs => rw [show m = 2 * (m / 2) by omega, thueMorse_two_mul]
          rw [hstep, htm]
          simp [thueMorseLinearRep]
        · have hm_eq : m = 2 * (m / 2) + ((1 : Fin 2) : ℕ) := by omega
          have hstep := LinearRep.stateVec_mul_add thueMorseLinearRep (by decide) h0 1 (m / 2)
          rw [← hm_eq, ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide))] at hstep
          have htm : thueMorse m = !thueMorse (m / 2) := by
            conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega, thueMorse_two_mul_add_one]
          rw [hstep, htm]
          ext i
          fin_cases i <;> cases thueMorse (m / 2) <;> decide
  rw [LinearRep.eval_eq_dotProduct_stateVec, hvec n]
  simp [thueMorseLinearRep, dotProduct]

/-- The Boolean indicator `hasAdjacentOnes n` holds when the binary expansion of `n` contains two
adjacent `1`-bits (`11`). -/
def hasAdjacentOnes (n : ℕ) : Bool :=
  decide (∃ j ≤ n, (n / 2 ^ j) % 4 = 3)

/-- Definitional unfolding of `hasAdjacentOnes`. -/
theorem hasAdjacentOnes_def (n : ℕ) :
    hasAdjacentOnes n = decide (∃ j ≤ n, (n / 2 ^ j) % 4 = 3) := rfl

private lemma hasAdjacentOnes_eq_true_iff (n : ℕ) :
    hasAdjacentOnes n = true ↔ ∃ j : ℕ, (n / 2 ^ j) % 4 = 3 := by
  rw [hasAdjacentOnes_def, decide_eq_true_eq]
  refine ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  by_cases hjn : j ≤ n
  · exact ⟨j, hjn, hj⟩
  · have hlt : n < 2 ^ j := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt] at hj; omega

private lemma hasAdjacentOnes_two_mul (n : ℕ) :
    hasAdjacentOnes (2 * n) = hasAdjacentOnes n := by
  rw [← Bool.coe_iff_coe, hasAdjacentOnes_eq_true_iff, hasAdjacentOnes_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    rcases j with _ | j
    · omega
    · refine ⟨j, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by decide)] at hj
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    rwa [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by decide)]

private lemma hasAdjacentOnes_four_mul_add_one (n : ℕ) :
    hasAdjacentOnes (4 * n + 1) = hasAdjacentOnes n := by
  rw [← Bool.coe_iff_coe, hasAdjacentOnes_eq_true_iff, hasAdjacentOnes_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    rcases j with _ | _ | j
    · omega
    · rw [pow_one] at hj
      have hdiv : (4 * n + 1) / 2 = 2 * n := by omega
      rw [hdiv] at hj; omega
    · refine ⟨j, ?_⟩
      rw [show 2 ^ (j + 2) = 4 * 2 ^ j by rw [pow_add]; ring, ← Nat.div_div_eq_div_mul,
        show 4 * n + 1 = 1 + 4 * n by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 4)] at hj
      simpa using hj
  · rintro ⟨j, hj⟩
    refine ⟨j + 2, ?_⟩
    rw [show 2 ^ (j + 2) = 4 * 2 ^ j by rw [pow_add]; ring, ← Nat.div_div_eq_div_mul,
      show 4 * n + 1 = 1 + 4 * n by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
    simpa using hj

private lemma hasAdjacentOnes_four_mul_add_three (n : ℕ) :
    hasAdjacentOnes (4 * n + 3) = true := by
  rw [hasAdjacentOnes_eq_true_iff]; exact ⟨0, by omega⟩

/-- `hasAdjacentOnes` is `2`-automatic (its `2`-kernel has at most `3` elements). -/
theorem isAutomatic_hasAdjacentOnes : IsAutomatic 2 hasAdjacentOnes := by
  refine isAutomatic_of_finite_kernel (by decide) ?_
  let S : Set (ℕ → Bool) := {hasAdjacentOnes, fun n ↦ hasAdjacentOnes (2 * n + 1), fun _ ↦ true}
  have hS : S.Finite := ((Set.finite_singleton _).insert _).insert _
  refine hS.subset (kernel_subset_of_mem_of_forall (by simp [S]) ?_)
  rintro b (rfl | rfl | rfl) d hd
  · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simp [S, funext hasAdjacentOnes_two_mul]
    · simp [S]
  · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · left; funext n
      simpa [show 2 * (2 * n) + 1 = 4 * n + 1 by ring] using hasAdjacentOnes_four_mul_add_one n
    · right; right; funext n
      simpa [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring] using
        hasAdjacentOnes_four_mul_add_three n
  · simp [S]

/-- Sharpness witness for the Durand–Shallit theorem: `hasAdjacentOnes` is `2`-automatic, takes
`false` at `0`, has asymptotic density `1` of `true`, and is therefore neither uniformly
recurrent nor linearly recurrent. -/
theorem not_isLinearlyRecurrentOneSided_hasAdjacentOnes :
    ¬ InfiniteWord.IsLinearlyRecurrentOneSided hasAdjacentOnes := by
  let B : Fin 2 → Fin 2 := fun _ ↦ 1
  have hdens : ProbabilityTheory.HasAsymptoticDensity {n | hasAdjacentOnes n = true} 1 := by
    refine InfiniteWord.hasAsymptoticDensity_one_of_forall_contains_block (k := 2) (L := 2)
      (by decide) (by decide) B fun t n _ ⟨r, _, hmatch⟩ ↦ ?_
    have h0 := hmatch 0
    have h1 := hmatch 1
    simp only [Fin.val_zero, add_zero, Fin.val_one, B] at h0 h1
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
    have hmod : (n / 2 ^ (r * 2)) % 4 = 3 := by omega
    exact (hasAdjacentOnes_eq_true_iff n).mpr ⟨r * 2, hmod⟩
  have hm : ∃ m : ℕ, hasAdjacentOnes m ≠ true := ⟨0, by decide⟩
  exact InfiniteWord.not_isLinearlyRecurrentOneSided_of_hasAsymptoticDensity_one hdens hm

end Witnesses

end InfiniteWord
