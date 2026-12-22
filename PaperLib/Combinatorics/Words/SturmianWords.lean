module

public import PaperLib.Combinatorics.Words.AbelianBalance

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Sturmian Words, Balanced Letter Slopes, and the Rauzy-Graph Balance Theorem

This module develops one-sided Sturmian words `w : ℕ → α` (`oneSidedComplexity w n = n + 1` for
all `n : ℕ`) under standard Lean axioms: basic structural properties (invariance under injective
maps and equivalences, eventual aperiodicity, recurrence, binary support, and non-Sturmianness of
constant words), asymptotic slopes and unit-discrepancy bounds for `1`-balanced letters together
with letter frequencies of globally `1`-balanced words, and the Morse–Hedlund theorem that every
Sturmian word over a finite alphabet is globally `1`-balanced via Rauzy-graph cycle arithmetic.

## Main declarations

* `InfiniteWord.IsSturmianOneSided`, `InfiniteWord.isSturmianOneSided_comp_injective`,
  `InfiniteWord.isSturmianOneSided_comp_equiv`,
  `InfiniteWord.IsSturmianOneSided.not_isEventuallyPeriodicOneSided`,
  `InfiniteWord.IsSturmianOneSided.isRecurrentOneSided`,
  `InfiniteWord.IsSturmianOneSided.exists_two_letters`, `InfiniteWord.not_isSturmianOneSided_const`.
* `InfiniteWord.exists_slope_and_frequency_of_isBalancedOnLetter`,
  `InfiniteWord.admitsLetterFrequencies_of_isBalancedWord`,
  `InfiniteWord.IsSturmianOneSided.isBalancedWord`.

## References

* Mélodie Andrieu, Léo Vivion, *A proof of Rauzy's conjecture on abelian complexity*,
  arXiv:2605.01577 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter

namespace InfiniteWord

/-! ### 1. Definition and Basic Structural Properties of Sturmian Words -/

section SturmianBasic

variable {α β : Type*}

/-- A one-sided infinite word `w : ℕ → α` is Sturmian if its subword complexity satisfies
`oneSidedComplexity w n = n + 1` for every `n : ℕ`. -/
def IsSturmianOneSided (w : ℕ → α) : Prop := ∀ n : ℕ, oneSidedComplexity w n = n + 1

/-- Definitional unfolding of `InfiniteWord.IsSturmianOneSided`. -/
theorem isSturmianOneSided_def (w : ℕ → α) :
    IsSturmianOneSided w = ∀ n : ℕ, oneSidedComplexity w n = n + 1 := by rfl

/-- Characterization of `InfiniteWord.IsSturmianOneSided`. -/
@[simp, grind =] theorem isSturmianOneSided_iff {w : ℕ → α} :
    IsSturmianOneSided w ↔ ∀ n : ℕ, oneSidedComplexity w n = n + 1 := by rfl

private lemma infSlice_comp_map (g : α → β) (w : ℕ → α) (i n : ℕ) :
    infSlice (g ∘ w) i n = (infSlice w i n).map g :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [getElem_infSlice, Function.comp_apply, List.getElem_map]

private lemma oneSidedComplexity_comp_injective {g : α → β} (hg : Function.Injective g)
    (w : ℕ → α) (n : ℕ) : oneSidedComplexity (g ∘ w) n = oneSidedComplexity w n := by
  have himg : oneSidedLanguageOfLength (g ∘ w) n =
      List.map g '' oneSidedLanguageOfLength w n := by
    ext u; simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨infSlice w i n, ⟨i, rfl⟩, by rw [← infSlice_comp_map, hi]⟩,
      fun ⟨v, ⟨i, hi⟩, hv⟩ ↦ ⟨i, by rw [infSlice_comp_map, hi, hv]⟩⟩
  rw [oneSidedComplexity_def, himg, oneSidedComplexity_def]
  exact (List.map_injective_iff.2 hg).injOn.ncard_image

/-- Post-composing a one-sided word by an injective alphabet map preserves the Sturmian property. -/
theorem isSturmianOneSided_comp_injective {g : α → β} (hg : Function.Injective g) (w : ℕ → α) :
    IsSturmianOneSided (g ∘ w) ↔ IsSturmianOneSided w := by
  simp only [isSturmianOneSided_iff, oneSidedComplexity_comp_injective hg]

/-- Post-composing a one-sided word by an alphabet equivalence preserves the Sturmian property. -/
theorem isSturmianOneSided_comp_equiv (e : α ≃ β) (w : ℕ → α) :
    IsSturmianOneSided (e ∘ w) ↔ IsSturmianOneSided w :=
  isSturmianOneSided_comp_injective e.injective w

/-- Every Sturmian one-sided word is not eventually periodic. -/
theorem IsSturmianOneSided.not_isEventuallyPeriodicOneSided {w : ℕ → α}
    (hw : IsSturmianOneSided w) : ¬ IsEventuallyPeriodicOneSided w := by
  rintro ⟨p, hp, N₀, hper⟩
  have hsub : oneSidedLanguageOfLength w (N₀ + p) ⊆
      (fun i : Fin (N₀ + p) ↦ infSlice w i.val (N₀ + p)) '' Set.univ := by
    rintro u ⟨i, rfl⟩
    refine ⟨⟨if i < N₀ then i else N₀ + (i - N₀) % p, ?_⟩, Set.mem_univ _, ?_⟩
    · split_ifs with h <;> [omega; (have := Nat.mod_lt (i - N₀) hp; omega)]
    · refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
      simp only [getElem_infSlice]
      split_ifs with h
      · rfl
      · have hmul : ∀ m k : ℕ, N₀ ≤ k → w (k + m * p) = w k := fun m ↦ by
          induction m with
          | zero => intro k _; simp
          | succ m ih =>
            intro k hk; rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih k hk]
        have hdiv : ((i - N₀) / p) * p + (i - N₀) % p = i - N₀ := by
          simpa [Nat.mul_comm] using Nat.div_add_mod (i - N₀) p
        rw [show i + j = (N₀ + (i - N₀) % p + j) + ((i - N₀) / p) * p by omega,
          hmul _ _ (by omega)]
  have hcard : oneSidedComplexity w (N₀ + p) ≤ N₀ + p := by
    rw [oneSidedComplexity_def]
    calc (oneSidedLanguageOfLength w (N₀ + p)).ncard
        ≤ ((fun i : Fin (N₀ + p) ↦ infSlice w i.val (N₀ + p)) '' Set.univ).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_univ.image _)
      _ ≤ (Set.univ : Set (Fin (N₀ + p))).ncard := Set.ncard_image_le Set.finite_univ
      _ = N₀ + p := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have := hw (N₀ + p); omega

/-- Every Sturmian one-sided word over a finite alphabet is recurrent. -/
theorem IsSturmianOneSided.isRecurrentOneSided [Finite α] {w : ℕ → α}
    (hw : IsSturmianOneSided w) : IsRecurrentOneSided w := by
  intro u hu N
  obtain ⟨i₀, hi₀⟩ := mem_oneSidedWordFactors_iff.1 hu
  set n : ℕ := u.length
  let wN : ℕ → α := fun k ↦ w (k + N)
  have hnot_ep : ¬ IsEventuallyPeriodicOneSided wN := by
    rintro ⟨p, hp, M, hper⟩
    refine hw.not_isEventuallyPeriodicOneSided ⟨p, hp, M + N, fun i hi ↦ ?_⟩
    have h1 := hper (i - N) (by omega); dsimp [wN] at h1
    rwa [show i - N + p + N = i + p by omega, show i - N + N = i by omega] at h1
  have hsub : oneSidedLanguageOfLength wN n ⊆ oneSidedLanguageOfLength w n := by
    rintro v ⟨k, rfl⟩
    exact ⟨k + N, List.ext_getElem (by simp) fun j _ _ ↦ by
      simp only [getElem_infSlice, wN]; congr 1; omega⟩
  have hle_card : oneSidedComplexity w n ≤ oneSidedComplexity wN n := by
    rw [hw n]; exact add_one_le_oneSidedComplexity_of_not_eventually_periodic wN hnot_ep n
  have heq : oneSidedLanguageOfLength wN n = oneSidedLanguageOfLength w n :=
    Set.eq_of_subset_of_ncard_le hsub hle_card (oneSidedLanguageOfLength_finite w n)
  have hu_mem : u ∈ oneSidedLanguageOfLength wN n := by rw [heq]; exact ⟨i₀, hi₀⟩
  obtain ⟨k, hk⟩ := mem_oneSidedLanguageOfLength_iff.1 hu_mem
  refine ⟨k + N, by omega, ?_⟩
  rw [← hk]
  exact List.ext_getElem (by simp [n]) fun j _ _ ↦ by
    simp only [getElem_infSlice, wN]; congr 1; omega

/-- Every Sturmian one-sided word takes values in exactly two distinct letters. -/
theorem IsSturmianOneSided.exists_two_letters {w : ℕ → α}
    (hw : IsSturmianOneSided w) : ∃ a b : α, a ≠ b ∧ ∀ n : ℕ, w n = a ∨ w n = b := by
  obtain ⟨u, v, huv, hpair⟩ := Set.ncard_eq_two.1 (by rw [← oneSidedComplexity_def, hw 1])
  obtain ⟨i, rfl⟩ : u ∈ oneSidedLanguageOfLength w 1 := by rw [hpair]; simp
  obtain ⟨j, rfl⟩ : v ∈ oneSidedLanguageOfLength w 1 := by rw [hpair]; simp
  simp only [infSlice_one] at huv hpair
  refine ⟨w i, w j, fun h ↦ huv (by rw [h]), fun n ↦ ?_⟩
  have hmem : [w n] ∈ ({[w i], [w j]} : Set (List α)) := hpair ▸ ⟨n, infSlice_one w n⟩
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq, and_true] using hmem

/-- Constant one-sided words are never Sturmian. -/
theorem not_isSturmianOneSided_const (a : α) : ¬ IsSturmianOneSided (fun _ : ℕ ↦ a) := by
  intro hw
  have hlang : oneSidedLanguageOfLength (fun _ : ℕ ↦ a) 1 = {[a]} := by
    ext u; simp only [mem_oneSidedLanguageOfLength_iff, infSlice_one, exists_const,
      Set.mem_singleton_iff, eq_comm]
  have h1 : oneSidedComplexity (fun _ : ℕ ↦ a) 1 = 1 := by
    rw [oneSidedComplexity_def, hlang, Set.ncard_singleton]
  have h2 := hw 1; omega

end SturmianBasic

/-! ### 2. Slope and Frequency of 1-Balanced Letters -/

section BalancedSlope

variable {α : Type*} [DecidableEq α]

private lemma count_infSlice_mul_bounds {w : ℕ → α} {a : α} {n L U : ℕ}
    (hL : ∀ i : ℕ, L ≤ (infSlice w i n).count a)
    (hU : ∀ i : ℕ, (infSlice w i n).count a ≤ U) (m i : ℕ) :
    m * L ≤ (infSlice w i (m * n)).count a ∧ (infSlice w i (m * n)).count a ≤ m * U := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hsp : infSlice w i ((m + 1) * n) =
        infSlice w i (m * n) ++ infSlice w (i + m * n) n := by
      rw [Nat.add_one_mul, infSlice_add]
    rw [hsp, List.count_append, Nat.add_one_mul, Nat.add_one_mul]
    have h1 := ih i; have h2 := hL (i + m * n); have h3 := hU (i + m * n); omega

/-- Any `1`-balanced letter `a` in a one-sided word `w : ℕ → α` admits a slope `α₀ ∈ [0, 1]` such
that `|(infSlice w i n).count a - n * α₀| ≤ 1` for all `i, n : ℕ`, and the prefix density
`((infSlice w 0 n).count a : ℝ) / n` converges to `α₀`. -/
theorem exists_slope_and_frequency_of_isBalancedOnLetter {w : ℕ → α} {a : α}
    (hb : IsBalancedOnLetter w a 1) :
    ∃ α₀ : ℝ, 0 ≤ α₀ ∧ α₀ ≤ 1 ∧
      (∀ n i : ℕ, |((infSlice w i n).count a : ℝ) - (n : ℝ) * α₀| ≤ 1) ∧
      Tendsto (fun n : ℕ ↦ ((infSlice w 0 n).count a : ℝ) / (n : ℝ)) atTop (nhds α₀) := by
  let L : ℕ → ℕ := fun n ↦ sInf {c : ℕ | ∃ i : ℕ, (infSlice w i n).count a = c}
  have hL_le : ∀ n i : ℕ, L n ≤ (infSlice w i n).count a := fun n i ↦ Nat.sInf_le ⟨i, rfl⟩
  have hU_le : ∀ n i : ℕ, (infSlice w i n).count a ≤ L n + 1 := fun n i ↦ by
    obtain ⟨j, hj⟩ := Nat.sInf_mem (s := {c : ℕ | ∃ j : ℕ, (infSlice w j n).count a = c})
      ⟨(infSlice w 0 n).count a, 0, rfl⟩
    have hbal := isBalancedOnLetter_iff.1 hb n i j
    have : L n = (infSlice w j n).count a := hj.symm
    omega
  have hcross : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m * L n ≤ n * (L m + 1) := fun m n _ _ ↦ by
    have h1 := (count_infSlice_mul_bounds (hL_le n) (hU_le n) m 0).1
    have h2 := (count_infSlice_mul_bounds (hL_le m) (hU_le m) n 0).2
    rw [Nat.mul_comm n m] at h2; exact h1.trans h2
  let S : Set ℝ := {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (L n : ℝ) / (n : ℝ)}
  have hS_ne : S.Nonempty := ⟨(L 1 : ℝ) / ((1 : ℕ) : ℝ), 1, le_rfl, rfl⟩
  have hS_ub : ∀ m : ℕ, 1 ≤ m → ∀ r ∈ S, r ≤ ((L m : ℝ) + 1) / (m : ℝ) := by
    rintro m hm _ ⟨n, hn, rfl⟩
    rw [div_le_div_iff₀ (Nat.cast_pos.2 hn) (Nat.cast_pos.2 hm)]
    have hcast : ((m * L n : ℕ) : ℝ) ≤ ((n * (L m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hcross m n hm hn
    push_cast at hcast; linarith
  have hS_bdd : BddAbove S := ⟨((L 1 : ℝ) + 1) / ((1 : ℕ) : ℝ), hS_ub 1 le_rfl⟩
  set α₀ : ℝ := sSup S
  have hα₀_lo : ∀ n : ℕ, 1 ≤ n → (L n : ℝ) / (n : ℝ) ≤ α₀ := fun n hn ↦
    le_csSup hS_bdd ⟨n, hn, rfl⟩
  have hα₀_hi : ∀ n : ℕ, 1 ≤ n → α₀ ≤ ((L n : ℝ) + 1) / (n : ℝ) := fun n hn ↦
    csSup_le hS_ne (hS_ub n hn)
  have h0 : 0 ≤ α₀ := le_trans (by positivity) (hα₀_lo 1 le_rfl)
  have h1 : α₀ ≤ 1 := csSup_le hS_ne <| by
    rintro _ ⟨n, hn, rfl⟩
    rw [div_le_one (Nat.cast_pos.2 hn)]
    exact_mod_cast (hL_le n 0).trans (List.count_le_length.trans_eq (length_infSlice w 0 n))
  have hdisc : ∀ n i : ℕ, |((infSlice w i n).count a : ℝ) - (n : ℝ) * α₀| ≤ 1 := fun n i ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hlo : (L n : ℝ) ≤ (n : ℝ) * α₀ := by
        simpa [mul_div_cancel₀ _ hn_pos.ne'] using
          mul_le_mul_of_nonneg_left (hα₀_lo n hn) hn_pos.le
      have hhi : (n : ℝ) * α₀ ≤ (L n : ℝ) + 1 := by
        simpa [mul_div_cancel₀ _ hn_pos.ne'] using
          mul_le_mul_of_nonneg_left (hα₀_hi n hn) hn_pos.le
      have hc_lo : (L n : ℝ) ≤ ((infSlice w i n).count a : ℝ) := by exact_mod_cast hL_le n i
      have hc_hi : ((infSlice w i n).count a : ℝ) ≤ (L n : ℝ) + 1 := by
        exact_mod_cast hU_le n i
      rw [abs_le]; constructor <;> linarith
  have htend : Tendsto (fun n : ℕ ↦ ((infSlice w 0 n).count a : ℝ) / (n : ℝ)) atTop (nhds α₀) := by
    have hsub : Tendsto (fun n : ℕ ↦ ((infSlice w 0 n).count a : ℝ) / (n : ℝ) - α₀)
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      dsimp only [Function.comp_apply]
      rw [div_sub' hn_pos.ne', abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (hdisc n 0) hn_pos.le
    simpa using hsub.add_const α₀
  exact ⟨α₀, h0, h1, hdisc, htend⟩

/-- Every globally `1`-balanced one-sided word admits asymptotic letter frequencies for all
letters. -/
theorem admitsLetterFrequencies_of_isBalancedWord {w : ℕ → α} (hw : IsBalancedWord w 1) :
    AdmitsLetterFrequencies w := by
  choose f hf using fun a : α ↦
    exists_slope_and_frequency_of_isBalancedOnLetter (isBalancedWord_iff.1 hw a)
  exact admitsLetterFrequencies_iff.2 ⟨f, hasLetterFrequency_iff.2 fun a ↦ (hf a).2.2.2⟩

end BalancedSlope

/-! ### 3. Sturmian Words Are 1-Balanced (Rauzy Graph Proof) -/

section SturmianImpliesBalanced

variable {α : Type*}

private lemma list_cons_append_getElem {x y : α} {s : List α} {j : ℕ}
    (hj : j < (x :: s ++ [y]).length) :
    (x :: s ++ [y])[j] =
      if h0 : j = 0 then x
      else if h1 : j - 1 < s.length then s[j - 1]
      else y := by
  cases j with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.cons_append,
      List.getElem_cons_succ]
    by_cases hk : k < s.length
    · simp [hk, List.getElem_append_left hk]
    · simp only [hk, ↓reduceDIte]
      have hk_eq : k = s.length := by simp at hj; omega
      subst hk_eq
      simp

private lemma list_eq_cons_mid_append {x y : α} {u : List α} {m : ℕ} (hm : 2 ≤ m)
    (hlen : u.length = m) (h0 : u[0]'(by omega) = x) (hm1 : u[m - 1]'(by omega) = y) :
    u = x :: (u.drop 1).take (m - 2) ++ [y] := by
  set s := (u.drop 1).take (m - 2)
  have hs_len : s.length = m - 2 := by simp [s, hlen]; omega
  refine List.ext_getElem (by simp [hs_len, hlen]; omega) fun j hj1 hj2 ↦ ?_
  rw [list_cons_append_getElem hj2]
  split_ifs with h0' h1'
  · subst h0'; exact h0
  · simp only [s, List.getElem_take, List.getElem_drop]
    congr 1; omega
  · have hjm : j = m - 1 := by omega
    subst hjm; exact hm1

private lemma exists_minimal_unbalanced_witness [DecidableEq α] {w : ℕ → α} {a b : α}
    (hab : a ≠ b) (hrange : ∀ n : ℕ, w n = a ∨ w n = b) (hunbal : ¬ IsBalancedOnLetter w a 1) :
    ∃ (m : ℕ) (s : List α), 2 ≤ m ∧ s.length = m - 2 ∧
      (a :: s ++ [a]) ∈ oneSidedLanguageOfLength w m ∧
      (b :: s ++ [b]) ∈ oneSidedLanguageOfLength w m := by
  let P : Set ℕ := {m : ℕ | ∃ u ∈ oneSidedLanguageOfLength w m,
    ∃ v ∈ oneSidedLanguageOfLength w m, 2 ≤ (u.count a : ℤ) - (v.count a : ℤ)}
  have hne : P.Nonempty := by
    rw [isBalancedOnLetter_iff_language] at hunbal; push Not at hunbal
    obtain ⟨m, u, hu, v, hv, hgt⟩ := hunbal; exact ⟨m, u, hu, v, hv, by omega⟩
  set m : ℕ := sInf P
  obtain ⟨u, hu, v, hv, hdiff⟩ := Nat.sInf_mem hne
  have hmin : ∀ k < m, ∀ u' ∈ oneSidedLanguageOfLength w k, ∀ v' ∈ oneSidedLanguageOfLength w k,
      (u'.count a : ℤ) - (v'.count a : ℤ) ≤ 1 := fun k hk u' hu' v' hv' ↦ by
    by_contra hgt; exact not_lt_of_ge (Nat.sInf_le (s := P) ⟨u', hu', v', hv', by omega⟩) hk
  have hlen_u : u.length = m := length_eq_of_mem_oneSidedLanguageOfLength hu
  have hlen_v : v.length = m := length_eq_of_mem_oneSidedLanguageOfLength hv
  have hm2 : 2 ≤ m := by
    have : u.count a ≤ m := List.count_le_length.trans_eq hlen_u; omega
  have hmem_range : ∀ {k : ℕ} {x : List α}, x ∈ oneSidedLanguageOfLength w k →
      ∀ j (hj : j < x.length), x[j] = a ∨ x[j] = b := by
    rintro k _ ⟨i, rfl⟩ j hj; rw [getElem_infSlice]; exact hrange (i + j)
  have htake_mem : ∀ {k : ℕ} {x : List α}, x ∈ oneSidedLanguageOfLength w m → k ≤ m →
      x.take k ∈ oneSidedLanguageOfLength w k := by
    rintro k _ ⟨i, rfl⟩ hk; exact ⟨i, by rw [infSlice_take, Nat.min_eq_left hk]⟩
  have hdrop_mem : ∀ {k : ℕ} {x : List α}, x ∈ oneSidedLanguageOfLength w m → k ≤ m →
      x.drop k ∈ oneSidedLanguageOfLength w (m - k) := by
    rintro k _ ⟨i, rfl⟩ hk; exact ⟨i + k, by rw [infSlice_drop]⟩
  have hcount_split : ∀ (x : List α) (k : ℕ),
      x.count a = (x.take k).count a + (x.drop k).count a := fun x k ↦ by
    conv_lhs => rw [← List.take_append_drop k x]
    rw [List.count_append]
  have hcount_head : ∀ {x : List α} (hx : x.length = m),
      x.count a = (if x[0]'(by omega) = a then 1 else 0) + (x.drop 1).count a := fun {x} hx ↦ by
    cases x with
    | nil => simp at hx; omega
    | cons c cs => simp [List.count_cons, beq_iff_eq]; omega
  have hcount_last : ∀ {x : List α} (hx : x.length = m),
      x.count a = (x.take (m - 1)).count a + if x[m - 1]'(by omega) = a then 1 else 0 :=
    fun {x} hx ↦ by
      have hdr : x.drop (m - 1) = [x[m - 1]'(by omega)] :=
        List.ext_getElem (by simp [hx]; omega) fun j hj _ ↦ by
          have hj0 : j = 0 := by simp [hx] at hj; omega
          subst hj0; simp
      rw [hcount_split x (m - 1), hdr, List.count_singleton]; simp [beq_iff_eq]
  have hu0 : u[0]'(by omega) = a := by
    rcases hmem_range hu 0 (by omega) with h | h
    · exact h
    · have h1 := hmin (m - 1) (by omega) (u.drop 1) (hdrop_mem hu (by omega))
        (v.drop 1) (hdrop_mem hv (by omega))
      have hcu := hcount_head hlen_u; have hcv := hcount_head hlen_v
      rw [h] at hcu; simp only [hab.symm, ↓reduceIte, zero_add] at hcu
      split_ifs at hcv <;> omega
  have hv0 : v[0]'(by omega) = b := by
    rcases hmem_range hv 0 (by omega) with h | h
    · have h1 := hmin (m - 1) (by omega) (u.drop 1) (hdrop_mem hu (by omega))
        (v.drop 1) (hdrop_mem hv (by omega))
      have hcu := hcount_head hlen_u; have hcv := hcount_head hlen_v
      rw [h] at hcv; simp only [↓reduceIte] at hcv
      split_ifs at hcu <;> omega
    · exact h
  have hum : u[m - 1]'(by omega) = a := by
    rcases hmem_range hu (m - 1) (by omega) with h | h
    · exact h
    · have h1 := hmin (m - 1) (by omega) (u.take (m - 1)) (htake_mem hu (by omega))
        (v.take (m - 1)) (htake_mem hv (by omega))
      have hcu := hcount_last hlen_u; have hcv := hcount_last hlen_v
      rw [h] at hcu; simp only [hab.symm, ↓reduceIte, add_zero] at hcu
      split_ifs at hcv <;> omega
  have hvm : v[m - 1]'(by omega) = b := by
    rcases hmem_range hv (m - 1) (by omega) with h | h
    · have h1 := hmin (m - 1) (by omega) (u.take (m - 1)) (htake_mem hu (by omega))
        (v.take (m - 1)) (htake_mem hv (by omega))
      have hcu := hcount_last hlen_u; have hcv := hcount_last hlen_v
      rw [h] at hcv; simp only [↓reduceIte] at hcv
      split_ifs at hcu <;> omega
    · exact h
  have hmid_eq : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < m - 1),
      u[j]'(by omega) = v[j]'(by omega) := by
    by_contra hne_mid; push Not at hne_mid
    let Q : Set ℕ := {j : ℕ | 1 ≤ j ∧ j < m - 1 ∧
      ∃ h : j < m, u[j]'(by omega) ≠ v[j]'(by omega)}
    have hQ_ne : Q.Nonempty := by
      obtain ⟨j, hj1, hj2, hneq⟩ := hne_mid; exact ⟨j, hj1, hj2, by omega, hneq⟩
    set k : ℕ := sInf Q
    obtain ⟨hk1, hk2, _, hk_neq⟩ := Nat.sInf_mem hQ_ne
    have hprev : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjk : j < k),
        u[j]'(by omega) = v[j]'(by omega) := fun j hj1 hjk ↦ by
      by_contra hneq
      exact not_lt_of_ge (Nat.sInf_le (s := Q) ⟨hj1, by omega, by omega, hneq⟩) hjk
    have hmid_pref : (u.drop 1).take (k - 1) = (v.drop 1).take (k - 1) :=
      List.ext_getElem (by simp [hlen_u, hlen_v]) fun j hj1 _ ↦ by
        simp only [List.length_take, List.length_drop, hlen_u] at hj1
        simp only [List.getElem_take, List.getElem_drop]
        exact hprev (1 + j) (by omega) (by omega)
    have hu_tk : u.take (k + 1) = a :: (u.drop 1).take (k - 1) ++ [u[k]'(by omega)] := by
      have h1 := list_eq_cons_mid_append (x := a) (y := u[k]'(by omega))
        (u := u.take (k + 1)) (m := k + 1) (by omega)
        (by simp [hlen_u]; omega) (by simp [hu0])
        (by simp only [Nat.add_sub_cancel, List.getElem_take])
      have h2 : ((u.take (k + 1)).drop 1).take (k + 1 - 2) = (u.drop 1).take (k - 1) := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega),
          show k + 1 - 2 = k - 1 by omega]
      rwa [h2] at h1
    have hv_tk : v.take (k + 1) = b :: (v.drop 1).take (k - 1) ++ [v[k]'(by omega)] := by
      have h1 := list_eq_cons_mid_append (x := b) (y := v[k]'(by omega))
        (u := v.take (k + 1)) (m := k + 1) (by omega)
        (by simp [hlen_v]; omega) (by simp [hv0])
        (by simp only [Nat.add_sub_cancel, List.getElem_take])
      have h2 : ((v.take (k + 1)).drop 1).take (k + 1 - 2) = (v.drop 1).take (k - 1) := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega),
          show k + 1 - 2 = k - 1 by omega]
      rwa [h2] at h1
    rcases hmem_range hu k (by omega) with huk | huk <;>
      rcases hmem_range hv k (by omega) with hvk | hvk
    · exact hk_neq (huk.trans hvk.symm)
    · have h1 := hmin (k + 1) (by omega) (u.take (k + 1)) (htake_mem hu (by omega))
        (v.take (k + 1)) (htake_mem hv (by omega))
      rw [hu_tk, hv_tk, hmid_pref, huk, hvk] at h1
      simp only [List.cons_append, List.count_cons, List.count_append,
        beq_iff_eq, hab.symm, ↓reduceIte] at h1
      omega
    · have h1 := hmin (m - (k + 1)) (by omega) (u.drop (k + 1)) (hdrop_mem hu (by omega))
        (v.drop (k + 1)) (hdrop_mem hv (by omega))
      have hcu := hcount_split u (k + 1); have hcv := hcount_split v (k + 1)
      rw [hu_tk, hmid_pref, huk] at hcu; rw [hv_tk, hvk] at hcv
      simp only [List.cons_append, List.count_cons, List.count_append,
        beq_iff_eq, hab.symm, ↓reduceIte] at hcu hcv
      omega
    · exact hk_neq (huk.trans hvk.symm)
  set s : List α := (u.drop 1).take (m - 2)
  have hs_len : s.length = m - 2 := by simp [s, hlen_u]; omega
  have hu_eq : u = a :: s ++ [a] := list_eq_cons_mid_append hm2 hlen_u hu0 hum
  have hs_v : (v.drop 1).take (m - 2) = s :=
    List.ext_getElem (by simp [s, hlen_u, hlen_v]) fun j hj1 _ ↦ by
      simp only [List.length_take, List.length_drop, hlen_v] at hj1
      simp only [s, List.getElem_take, List.getElem_drop]
      exact (hmid_eq (1 + j) (by omega) (by omega)).symm
  have hv_eq : v = b :: s ++ [b] := by
    have h := list_eq_cons_mid_append hm2 hlen_v hv0 hvm
    rwa [hs_v] at h
  exact ⟨m, s, hm2, hs_len, hu_eq ▸ hu, hv_eq ▸ hv⟩

private lemma sturmian_unique_right_special [Finite α] {w : ℕ → α} (hw : IsSturmianOneSided w)
    {a b : α} (hab : a ≠ b) (hrange : ∀ n : ℕ, w n = a ∨ w n = b) (k : ℕ) :
    ∃! r ∈ oneSidedLanguageOfLength w k,
      (r ++ [a]) ∈ oneSidedLanguageOfLength w (k + 1) ∧
      (r ++ [b]) ∈ oneSidedLanguageOfLength w (k + 1) := by
  classical
  have hfin_k := oneSidedLanguageOfLength_finite w k
  have hfin_k1 := oneSidedLanguageOfLength_finite w (k + 1)
  let Vk : Finset (List α) := hfin_k.toFinset
  let Ek : Finset (List α) := hfin_k1.toFinset
  have hVk_card : Vk.card = k + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_k, ← oneSidedComplexity_def, hw k]
  have hEk_card : Ek.card = k + 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_k1, ← oneSidedComplexity_def, hw (k + 1)]
  let extSet : List α → Finset (List α) := fun u ↦ Ek.filter fun e ↦ e.take k = u
  have hsub_pair : ∀ u : List α, extSet u ⊆ {u ++ [a], u ++ [b]} := fun u e he ↦ by
    simp only [extSet, Finset.mem_filter, Ek, hfin_k1.mem_toFinset,
      mem_oneSidedLanguageOfLength_iff] at he
    obtain ⟨⟨i, rfl⟩, htk⟩ := he
    have hsp : infSlice w i (k + 1) = infSlice w i k ++ [w (i + k)] := by
      simpa [infSlice_one] using infSlice_add w i k 1
    rw [infSlice_take, Nat.min_eq_left (by omega)] at htk
    rw [hsp, htk]
    rcases hrange (i + k) with h | h <;> simp [h]
  have hpart : ∑ u ∈ Vk, (extSet u).card = Ek.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, extSet, Finset.mem_filter, Vk, Ek, hfin_k.mem_toFinset,
        hfin_k1.mem_toFinset, mem_oneSidedLanguageOfLength_iff]
      exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun ⟨i, hi⟩ ↦ ⟨infSlice w i k, ⟨i, rfl⟩, ⟨i, hi⟩, by
        rw [← hi, infSlice_take, Nat.min_eq_left (by omega)]⟩⟩
    · intro u _ v _ huv
      exact Finset.disjoint_left.2 fun e heu hev ↦ by
        simp only [extSet, Finset.mem_filter] at heu hev
        exact huv (heu.2.symm.trans hev.2)
  have hpos : ∀ u ∈ Vk, 1 ≤ (extSet u).card := fun u hu ↦ by
    obtain ⟨i, rfl⟩ := (hfin_k.mem_toFinset).1 hu
    exact Finset.card_pos.2 ⟨infSlice w i (k + 1), Finset.mem_filter.2
      ⟨(hfin_k1.mem_toFinset).2 ⟨i, rfl⟩, by rw [infSlice_take, Nat.min_eq_left (by omega)]⟩⟩
  have hle2 : ∀ u ∈ Vk, (extSet u).card ≤ 2 := fun u _ ↦
    (Finset.card_le_card (hsub_pair u)).trans Finset.card_le_two
  have hcard_one : (Vk.filter fun u ↦ (extSet u).card = 2).card = 1 := by
    have h1 : ∑ u ∈ Vk, ((extSet u).card - 1 + 1) = ∑ u ∈ Vk, (extSet u).card :=
      Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hpos u hu)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hVk_card, hpart,
      hEk_card] at h1
    have h2 : ∑ u ∈ Vk, ((extSet u).card - 1) = (Vk.filter fun u ↦ (extSet u).card = 2).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have := hpos u hu; have := hle2 u hu; split_ifs <;> omega
    omega
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 hcard_one
  have hr_mem : r ∈ Vk.filter fun u ↦ (extSet u).card = 2 := by rw [hr_eq]; simp
  simp only [Finset.mem_filter] at hr_mem
  have hr_spec : ∀ u ∈ Vk, (extSet u).card = 2 ↔
      (u ++ [a]) ∈ oneSidedLanguageOfLength w (k + 1) ∧
      (u ++ [b]) ∈ oneSidedLanguageOfLength w (k + 1) := fun u hu ↦ by
    have hlen_u : u.length = k :=
      length_eq_of_mem_oneSidedLanguageOfLength ((hfin_k.mem_toFinset).1 hu)
    have hne_ab : u ++ [a] ≠ u ++ [b] := fun h ↦ hab (by simpa using h)
    constructor
    · intro hcard2
      have hpair := Finset.eq_of_subset_of_card_le (hsub_pair u)
        (by rw [Finset.card_pair hne_ab, hcard2])
      have ha_m : u ++ [a] ∈ extSet u := by rw [hpair]; simp
      have hb_m : u ++ [b] ∈ extSet u := by rw [hpair]; simp
      exact ⟨(hfin_k1.mem_toFinset).1 (Finset.mem_filter.1 ha_m).1,
        (hfin_k1.mem_toFinset).1 (Finset.mem_filter.1 hb_m).1⟩
    · rintro ⟨ha_m, hb_m⟩
      have hpair : {u ++ [a], u ++ [b]} ⊆ extSet u := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          exact Finset.mem_filter.2 ⟨(hfin_k1.mem_toFinset).2 (by assumption),
            by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]⟩
      exact le_antisymm (hle2 u hu)
        ((Finset.card_pair hne_ab).symm.le.trans (Finset.card_le_card hpair))
  refine ⟨r, ⟨(hfin_k.mem_toFinset).1 hr_mem.1, (hr_spec r hr_mem.1).1 hr_mem.2⟩, ?_⟩
  rintro u ⟨hu, hspec⟩
  have hu_vk : u ∈ Vk := (hfin_k.mem_toFinset).2 hu
  have hu_f : u ∈ Vk.filter fun x ↦ (extSet x).card = 2 :=
    Finset.mem_filter.2 ⟨hu_vk, (hr_spec u hu_vk).2 hspec⟩
  simpa [hr_eq] using hu_f

private lemma sturmian_unique_left_special [Finite α] {w : ℕ → α} (hw : IsSturmianOneSided w)
    {a b : α} (hab : a ≠ b) (hrange : ∀ n : ℕ, w n = a ∨ w n = b) (k : ℕ) :
    ∃! l ∈ oneSidedLanguageOfLength w k,
      (a :: l) ∈ oneSidedLanguageOfLength w (k + 1) ∧
      (b :: l) ∈ oneSidedLanguageOfLength w (k + 1) := by
  classical
  have hrec := hw.isRecurrentOneSided
  have hfin_k := oneSidedLanguageOfLength_finite w k
  have hfin_k1 := oneSidedLanguageOfLength_finite w (k + 1)
  let Vk : Finset (List α) := hfin_k.toFinset
  let Ek : Finset (List α) := hfin_k1.toFinset
  have hVk_card : Vk.card = k + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_k, ← oneSidedComplexity_def, hw k]
  have hEk_card : Ek.card = k + 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_k1, ← oneSidedComplexity_def, hw (k + 1)]
  let extSet : List α → Finset (List α) := fun u ↦ Ek.filter fun e ↦ e.drop 1 = u
  have hsub_pair : ∀ u : List α, extSet u ⊆ {a :: u, b :: u} := fun u e he ↦ by
    simp only [extSet, Finset.mem_filter, Ek, hfin_k1.mem_toFinset,
      mem_oneSidedLanguageOfLength_iff] at he
    obtain ⟨⟨i, rfl⟩, hdr⟩ := he
    have hsp : infSlice w i (k + 1) = w i :: infSlice w (i + 1) k := by
      have := infSlice_add w i 1 k
      rw [show 1 + k = k + 1 by omega, infSlice_one] at this; simpa using this
    rw [infSlice_drop, Nat.add_sub_cancel] at hdr
    rw [hsp, hdr]; rcases hrange i with h | h <;> simp [h]
  have hpart : ∑ u ∈ Vk, (extSet u).card = Ek.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, extSet, Finset.mem_filter, Vk, Ek, hfin_k.mem_toFinset,
        hfin_k1.mem_toFinset, mem_oneSidedLanguageOfLength_iff]
      exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun ⟨i, hi⟩ ↦ ⟨infSlice w (i + 1) k, ⟨i + 1, rfl⟩, ⟨i, hi⟩, by
        rw [← hi, infSlice_drop]; simp⟩⟩
    · intro u _ v _ huv
      exact Finset.disjoint_left.2 fun e heu hev ↦ by
        simp only [extSet, Finset.mem_filter] at heu hev
        exact huv (heu.2.symm.trans hev.2)
  have hpos : ∀ u ∈ Vk, 1 ≤ (extSet u).card := fun u hu ↦ by
    obtain ⟨i₀, rfl⟩ := (hfin_k.mem_toFinset).1 hu
    obtain ⟨i, hi1, hi⟩ := hrec (infSlice w i₀ k) ⟨i₀, by simp⟩ 1
    rw [length_infSlice] at hi
    exact Finset.card_pos.2 ⟨infSlice w (i - 1) (k + 1), Finset.mem_filter.2
      ⟨(hfin_k1.mem_toFinset).2 ⟨i - 1, rfl⟩, by
        rw [infSlice_drop, show i - 1 + 1 = i by omega, Nat.add_sub_cancel, hi]⟩⟩
  have hle2 : ∀ u ∈ Vk, (extSet u).card ≤ 2 := fun u _ ↦
    (Finset.card_le_card (hsub_pair u)).trans Finset.card_le_two
  have hcard_one : (Vk.filter fun u ↦ (extSet u).card = 2).card = 1 := by
    have h1 : ∑ u ∈ Vk, ((extSet u).card - 1 + 1) = ∑ u ∈ Vk, (extSet u).card :=
      Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hpos u hu)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hVk_card, hpart,
      hEk_card] at h1
    have h2 : ∑ u ∈ Vk, ((extSet u).card - 1) = (Vk.filter fun u ↦ (extSet u).card = 2).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have := hpos u hu; have := hle2 u hu; split_ifs <;> omega
    omega
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.1 hcard_one
  have hl_mem : l ∈ Vk.filter fun u ↦ (extSet u).card = 2 := by rw [hl_eq]; simp
  simp only [Finset.mem_filter] at hl_mem
  have hl_spec : ∀ u ∈ Vk, (extSet u).card = 2 ↔
      (a :: u) ∈ oneSidedLanguageOfLength w (k + 1) ∧
      (b :: u) ∈ oneSidedLanguageOfLength w (k + 1) := fun u hu ↦ by
    have hne_ab : a :: u ≠ b :: u := fun h ↦ hab (List.cons.inj h).1
    constructor
    · intro hcard2
      have hpair := Finset.eq_of_subset_of_card_le (hsub_pair u)
        (by rw [Finset.card_pair hne_ab, hcard2])
      have ha_m : a :: u ∈ extSet u := by rw [hpair]; simp
      have hb_m : b :: u ∈ extSet u := by rw [hpair]; simp
      exact ⟨(hfin_k1.mem_toFinset).1 (Finset.mem_filter.1 ha_m).1,
        (hfin_k1.mem_toFinset).1 (Finset.mem_filter.1 hb_m).1⟩
    · rintro ⟨ha_m, hb_m⟩
      have hpair : {a :: u, b :: u} ⊆ extSet u := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          exact Finset.mem_filter.2 ⟨(hfin_k1.mem_toFinset).2 (by assumption), rfl⟩
      exact le_antisymm (hle2 u hu)
        ((Finset.card_pair hne_ab).symm.le.trans (Finset.card_le_card hpair))
  refine ⟨l, ⟨(hfin_k.mem_toFinset).1 hl_mem.1, (hl_spec l hl_mem.1).1 hl_mem.2⟩, ?_⟩
  rintro u ⟨hu, hspec⟩
  have hu_vk : u ∈ Vk := (hfin_k.mem_toFinset).2 hu
  have hu_f : u ∈ Vk.filter fun x ↦ (extSet x).card = 2 :=
    Finset.mem_filter.2 ⟨hu_vk, (hl_spec u hu_vk).2 hspec⟩
  simpa [hl_eq] using hu_f

private lemma rauzy_shift_contradiction {w : ℕ → α} {a b : α} (hab : a ≠ b) {m d q i₀ j₀ : ℕ}
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hdm : d + q + 1 = m) {s : List α} (hs_len : s.length = m - 2)
    (hi₀_va : infSlice w i₀ (m - 1) = a :: s) (hi₀_b : w (i₀ + (m - 1)) = b)
    (hC1_end : infSlice w (i₀ + d) (m - 1) = a :: s)
    (hj₀_va : infSlice w j₀ (m - 1) = a :: s) (hj₀_a : w (j₀ + (m - 1)) = a)
    (hq_vb : infSlice w (j₀ + 1 + q) (m - 1) = b :: s) : False := by
  classical
  have hget : ∀ {k n r : ℕ} {u : List α} (heq : infSlice w k n = u) (hr : r < n),
      w (k + r) = u[r]'(by rw [← heq, length_infSlice]; exact hr) := by
    intro k n r u heq hr
    have h := congrArg (fun l : List α ↦ l[r]?) heq
    rw [List.getElem?_eq_getElem (by simp [hr]), getElem_infSlice,
      List.getElem?_eq_getElem (by rw [← heq, length_infSlice]; exact hr)] at h
    exact Option.some.inj h
  by_cases hq0 : q = 0
  · have h0 := hget hC1_end (r := 0) (by omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rw [show d = m - 1 by omega, hi₀_b] at h0
    exact hab h0.symm
  · by_cases hd1 : d = 1
    · have h0 := hget hq_vb (r := 0) (by omega)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      rw [show j₀ + 1 + q = j₀ + (m - 1) by omega, hj₀_a] at h0
      exact hab h0
    · let X : Fin m → α := fun i ↦ w (j₀ + i.val)
      have hX_va : ∀ i < m - 1, w (j₀ + i) = w (i₀ + i) := fun i hi ↦
        (hget hj₀_va hi).trans (hget hi₀_va hi).symm
      have hX0 : w (j₀ + 0) = a := by
        simpa only [List.getElem_cons_zero] using hget hj₀_va (r := 0) (by omega)
      have hR1 : ∀ i < q, w (j₀ + i) = w (j₀ + (i + d)) := fun i hi ↦ by
        have h1 := (hget hi₀_va (r := i) (by omega)).trans (hget hC1_end (r := i) (by omega)).symm
        rw [show i₀ + d + i = i₀ + (i + d) by omega] at h1
        rw [hX_va i (by omega), h1, ← hX_va (i + d) (by omega)]
      have hXq : w (j₀ + q) = b := by
        have h1 := (hget hi₀_va (r := q) (by omega)).trans (hget hC1_end (r := q) (by omega)).symm
        rw [show i₀ + d + q = i₀ + (m - 1) by omega, hi₀_b] at h1
        exact (hX_va q (by omega)).trans h1
      have hXq1 : w (j₀ + (q + 1)) = b := by
        have h0 := hget hq_vb (r := 0) (by omega)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        rwa [show j₀ + 1 + q = j₀ + (q + 1) by omega] at h0
      have hR2 : ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → w (j₀ + j) = w (j₀ + (j + q + 1)) :=
        fun j hj1 hj2 ↦ by
          have hvb_j := hget hq_vb (r := j) (by omega)
          have hva_j := hget hj₀_va (r := j) (by omega)
          have hcons : (a :: s)[j]'(by simp [hs_len]; omega) =
              (b :: s)[j]'(by simp [hs_len]; omega) := by
            cases j with
            | zero => omega
            | succ k => simp
          rw [hva_j, hcons, ← hvb_j]; congr 1; omega
      let σ : Fin m ≃ Fin m :=
        { toFun := fun i ↦ ⟨(i.val + d) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun i ↦ ⟨(i.val + (q + 1)) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i ↦ Fin.ext <| by
            dsimp only
            rw [Nat.mod_add_mod, show i.val + d + (q + 1) = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun i ↦ Fin.ext <| by
            dsimp only
            rw [Nat.mod_add_mod, show i.val + (q + 1) + d = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
      let f : Fin m → ℤ := fun i ↦ if X i = a then 1 else 0
      have hsum_zero : ∑ i : Fin m, (f (σ i) - f i) = 0 := by
        rw [Finset.sum_sub_distrib, Fintype.sum_equiv σ (fun i ↦ f (σ i)) f (fun _ ↦ rfl), sub_self]
      let iq : Fin m := ⟨q, by omega⟩
      let iq1 : Fin m := ⟨q + 1, by omega⟩
      have hiq_ne : iq ≠ iq1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [iq, iq1] at this; omega
      have hterm_iq : f (σ iq) - f iq = 1 := by
        have h1 : X (σ iq) = a := by
          dsimp [X, σ, iq]
          rw [show q + d = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          exact hj₀_a
        have h2 : X iq = b := hXq
        simp only [f, h1, h2, ↓reduceIte, hab.symm]; norm_num
      have hterm_iq1 : f (σ iq1) - f iq1 = 1 := by
        have h1 : X (σ iq1) = a := by
          dsimp [X, σ, iq1]; rw [show q + 1 + d = m by omega, Nat.mod_self]; exact hX0
        have h2 : X iq1 = b := hXq1
        simp only [f, h1, h2, ↓reduceIte, hab.symm]; norm_num
      have hterm_other : ∀ i : Fin m, i ≠ iq → i ≠ iq1 → f (σ i) - f i = 0 := fun i hi1 hi2 ↦ by
        have hv1 : i.val ≠ q := fun h ↦ hi1 (Fin.ext h)
        have hv2 : i.val ≠ q + 1 := fun h ↦ hi2 (Fin.ext h)
        by_cases hlt : i.val < q
        · have hXeq : X (σ i) = X i := by
            dsimp [X, σ]; rw [Nat.mod_eq_of_lt (by omega)]; exact (hR1 i.val hlt).symm
          simp [f, hXeq]
        · set j : ℕ := i.val - (q + 1)
          have hXeq : X (σ i) = X i := by
            dsimp [X, σ]
            rw [show i.val + d = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              show i.val = j + q + 1 by omega]
            exact hR2 j (by omega) (by omega)
          simp [f, hXeq]
      have hsum_two : ∑ i : Fin m, (f (σ i) - f i) = 2 := by
        have hsplit : ∑ i : Fin m, (f (σ i) - f i) =
            ∑ i ∈ ({iq, iq1} : Finset (Fin m)), (f (σ i) - f i) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          exact hterm_other i hi.1 hi.2
        rw [hsplit, Finset.sum_pair hiq_ne, hterm_iq, hterm_iq1]; norm_num
      omega

private lemma rauzy_two_cycle_partition [Finite α] {w : ℕ → α} (hw : IsSturmianOneSided w)
    {a b : α} (hab : a ≠ b) (hrange : ∀ n : ℕ, w n = a ∨ w n = b) {m : ℕ} (hm : 2 ≤ m)
    {s : List α} (hs_len : s.length = m - 2) {i₀ j₀ : ℕ}
    (hi₀_va : infSlice w i₀ (m - 1) = a :: s)
    (hi₀_wb : infSlice w (i₀ + 1) (m - 1) = s ++ [b])
    (hj₀_va : infSlice w j₀ (m - 1) = a :: s)
    (hj₀_wa : infSlice w (j₀ + 1) (m - 1) = s ++ [a])
    (hstep_right : ∀ {i j : ℕ}, infSlice w i (m - 1) = infSlice w j (m - 1) →
      infSlice w j (m - 1) ≠ a :: s → infSlice w (i + 1) (m - 1) = infSlice w (j + 1) (m - 1))
    (hstep_left : ∀ {i j : ℕ}, infSlice w (i + 1) (m - 1) = infSlice w (j + 1) (m - 1) →
      infSlice w (j + 1) (m - 1) ≠ s ++ [b] → infSlice w i (m - 1) = infSlice w j (m - 1)) :
    ∃ p q : ℕ, (p + 1) + (q + 1) = m ∧
      infSlice w (i₀ + 1 + p) (m - 1) = a :: s ∧
      infSlice w (j₀ + 1 + q) (m - 1) = b :: s := by
  classical
  have hrec := hw.isRecurrentOneSided
  set va : List α := a :: s; set vb : List α := b :: s
  set wa : List α := s ++ [a]; set wb : List α := s ++ [b]
  have hva_len : va.length = m - 1 := by simp [va, hs_len]; omega
  have hwb_len : wb.length = m - 1 := by simp [wb, hs_len]; omega
  have hne_m : m - 1 + 1 = m := by omega
  have htake_eq : ∀ x y : α, ((x :: s) ++ [y]).take (m - 1) = x :: s := fun x y ↦ by
    rw [List.take_append_of_le_length (by simp [hs_len]; omega),
      List.take_of_length_le (by simp [hs_len]; omega)]
  have hp_ne : {k : ℕ | infSlice w (i₀ + 1 + k) (m - 1) = va}.Nonempty := by
    obtain ⟨j, hjge, hj⟩ := hrec va ⟨i₀, by rw [hva_len]; exact hi₀_va⟩ (i₀ + 1)
    rw [hva_len] at hj
    refine ⟨j - (i₀ + 1), ?_⟩
    change infSlice w (i₀ + 1 + (j - (i₀ + 1))) (m - 1) = va
    rwa [show i₀ + 1 + (j - (i₀ + 1)) = j by omega]
  set p : ℕ := sInf {k : ℕ | infSlice w (i₀ + 1 + k) (m - 1) = va}
  have hp_va : infSlice w (i₀ + 1 + p) (m - 1) = va := Nat.sInf_mem hp_ne
  have hp_min : ∀ k < p, infSlice w (i₀ + 1 + k) (m - 1) ≠ va := fun k hk h ↦
    not_lt_of_ge (Nat.sInf_le h) hk
  have hC1_nodup : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ p →
      infSlice w (i₀ + 1 + k₁) (m - 1) ≠ infSlice w (i₀ + 1 + k₂) (m - 1) :=
    fun k₁ k₂ h12 h2p heq ↦ by
      have hsh : ∀ t : ℕ, k₂ + t ≤ p →
          infSlice w (i₀ + 1 + (k₁ + t)) (m - 1) = infSlice w (i₀ + 1 + (k₂ + t)) (m - 1) :=
        fun t ↦ by
          induction t with
          | zero => intro _; simpa using heq
          | succ t ih =>
            intro ht
            simpa [Nat.add_assoc] using hstep_right (ih (by omega)) (hp_min (k₂ + t) (by omega))
      have hbad := hsh (p - k₂) (by omega)
      rw [show k₂ + (p - k₂) = p by omega, hp_va] at hbad
      exact hp_min (k₁ + (p - k₂)) (by omega) hbad
  have hwa_ne_wb : wa ≠ wb := fun h ↦ hab (by simpa [wa, wb] using h)
  have hwa_not_C1 : ∀ k ≤ p, infSlice w (i₀ + 1 + k) (m - 1) ≠ wa := fun k hk hwa_k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Nat.add_zero, hi₀_wb] at hwa_k; exact hwa_ne_wb hwa_k.symm
    · have h1 := hstep_left (i := i₀ + k) (j := j₀)
        (by rw [show i₀ + k + 1 = i₀ + 1 + k by omega, hwa_k, hj₀_wa])
        (by rw [hj₀_wa]; exact hwa_ne_wb)
      rw [hj₀_va, show i₀ + k = i₀ + 1 + (k - 1) by omega] at h1
      exact hp_min (k - 1) (by omega) h1
  let S_hit : Set ℕ := {r : ℕ | ∃ k ≤ p,
    infSlice w (j₀ + 1 + r) (m - 1) = infSlice w (i₀ + 1 + k) (m - 1)}
  have hhit_ne : S_hit.Nonempty := by
    obtain ⟨j, hjge, hj⟩ := hrec wb ⟨i₀ + 1, by rw [hwb_len]; exact hi₀_wb⟩ (j₀ + 1)
    rw [hwb_len] at hj
    exact ⟨j - (j₀ + 1), 0, Nat.zero_le p, by
      rw [show j₀ + 1 + (j - (j₀ + 1)) = j by omega, Nat.add_zero, hi₀_wb, hj]⟩
  set r : ℕ := sInf S_hit
  obtain ⟨k_hit, hk_hit_le, hhit_eq⟩ :
      ∃ k ≤ p, infSlice w (j₀ + 1 + r) (m - 1) = infSlice w (i₀ + 1 + k) (m - 1) :=
    Nat.sInf_mem hhit_ne
  have hr_min : ∀ t < r, ∀ k ≤ p,
      infSlice w (j₀ + 1 + t) (m - 1) ≠ infSlice w (i₀ + 1 + k) (m - 1) :=
    fun t ht k hk h ↦ not_lt_of_ge (Nat.sInf_le (s := S_hit) ⟨k, hk, h⟩) ht
  have hr_pos : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0, Nat.add_zero, hj₀_wa] at hhit_eq
    exact hwa_not_C1 k_hit hk_hit_le hhit_eq.symm
  have hk_hit_zero : k_hit = 0 := by
    by_contra hk_pos
    have hne_wb : infSlice w (i₀ + 1 + k_hit) (m - 1) ≠ wb := fun h ↦
      hC1_nodup 0 k_hit (by omega) hk_hit_le (by simpa [hi₀_wb] using h.symm)
    have h1 := hstep_left (i := j₀ + r) (j := i₀ + k_hit)
      (by rwa [show j₀ + r + 1 = j₀ + 1 + r by omega,
        show i₀ + k_hit + 1 = i₀ + 1 + k_hit by omega])
      (by rwa [show i₀ + k_hit + 1 = i₀ + 1 + k_hit by omega])
    have hbad := hr_min (r - 1) (by omega) (k_hit - 1) (by omega)
    rw [show j₀ + 1 + (r - 1) = j₀ + r by omega, show i₀ + 1 + (k_hit - 1) = i₀ + k_hit by omega]
      at hbad
    exact hbad h1
  subst hk_hit_zero; rw [Nat.add_zero, hi₀_wb] at hhit_eq
  set q : ℕ := r - 1
  have hq_succ : q + 1 = r := by omega
  have hq_vb : infSlice w (j₀ + 1 + q) (m - 1) = vb := by
    have h1 := infSlice_add w (j₀ + 1 + q) 1 (m - 1)
    rw [show 1 + (m - 1) = m by omega, infSlice_one, show j₀ + 1 + q + 1 = j₀ + 1 + r by omega,
      hhit_eq] at h1
    have htk := congrArg (List.take (m - 1)) h1
    rw [infSlice_take, Nat.min_eq_left (by omega)] at htk
    rcases hrange (j₀ + 1 + q) with ha_q | hb_q
    · rw [ha_q, List.singleton_append, show a :: wb = (a :: s) ++ [b] from rfl, htake_eq] at htk
      exact absurd (htk.trans hp_va.symm) (hr_min q (by omega) p le_rfl)
    · rwa [hb_q, List.singleton_append, show b :: wb = (b :: s) ++ [b] from rfl, htake_eq] at htk
  have hQ_nodup : ∀ t₁ t₂ : ℕ, t₁ < t₂ → t₂ ≤ q →
      infSlice w (j₀ + 1 + t₁) (m - 1) ≠ infSlice w (j₀ + 1 + t₂) (m - 1) :=
    fun t₁ t₂ h12 h2q heq ↦ by
      have hsh : ∀ k : ℕ, t₂ + k ≤ r →
          infSlice w (j₀ + 1 + (t₁ + k)) (m - 1) = infSlice w (j₀ + 1 + (t₂ + k)) (m - 1) :=
        fun k ↦ by
          induction k with
          | zero => intro _; simpa using heq
          | succ k ih =>
            intro hk
            have hne : infSlice w (j₀ + 1 + (t₂ + k)) (m - 1) ≠ va :=
              hp_va ▸ hr_min (t₂ + k) (by omega) p le_rfl
            simpa [Nat.add_assoc] using hstep_right (ih (by omega)) hne
      have hbad := hsh (r - t₂) (by omega)
      rw [show t₂ + (r - t₂) = r by omega, hhit_eq] at hbad
      exact hr_min (t₁ + (r - t₂)) (by omega) 0 (Nat.zero_le p) (by simpa [hi₀_wb] using hbad)
  let S_C1 : Finset (List α) :=
    (Finset.range (p + 1)).image fun k ↦ infSlice w (i₀ + 1 + k) (m - 1)
  let S_Q : Finset (List α) :=
    (Finset.range (q + 1)).image fun t ↦ infSlice w (j₀ + 1 + t) (m - 1)
  have hS_C1_card : S_C1.card = p + 1 := (Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · exact hC1_nodup k₁ k₂ h (by omega) heq
    · exact hC1_nodup k₂ k₁ h (by omega) heq.symm).trans (Finset.card_range _)
  have hS_Q_card : S_Q.card = q + 1 := (Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · exact hQ_nodup t₁ t₂ h (by omega) heq
    · exact hQ_nodup t₂ t₁ h (by omega) heq.symm).trans (Finset.card_range _)
  have hdisj : Disjoint S_C1 S_Q := Finset.disjoint_left.2 fun _ hx1 hx2 ↦ by
    simp only [S_C1, S_Q, Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨k, hk, rfl⟩ := hx1; obtain ⟨t, ht, heq⟩ := hx2
    exact hr_min t (by omega) k (by omega) heq
  have hclosed : ∀ i : ℕ, infSlice w i (m - 1) ∈ S_C1 ∪ S_Q →
      infSlice w (i + 1) (m - 1) ∈ S_C1 ∪ S_Q := fun i hi ↦ by
    by_cases hva_i : infSlice w i (m - 1) = va
    · have h1 := infSlice_add w i (m - 1) 1; rw [hne_m, hva_i, infSlice_one] at h1
      have hdr := congrArg (List.drop 1) h1; rw [infSlice_drop] at hdr
      rcases hrange (i + (m - 1)) with hia | hib
      · rw [hia] at hdr
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega),
          by simpa [hj₀_wa, va, wa] using hdr.symm⟩)
      · rw [hib] at hdr
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega),
          by simpa [hi₀_wb, va, wb] using hdr.symm⟩)
    · rcases Finset.mem_union.1 hi with h1 | h2
      · obtain ⟨k, hk, heq⟩ := Finset.mem_image.1 h1
        rw [Finset.mem_range] at hk
        have hlt : k < p := lt_of_le_of_ne (by omega) fun h ↦ hva_i (heq.symm.trans (h ▸ hp_va))
        have hnx := hstep_right heq.symm (heq.symm ▸ hva_i)
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 (by omega),
          by simpa [Nat.add_assoc] using hnx.symm⟩)
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.1 h2
        rw [Finset.mem_range] at ht
        have hnx := hstep_right heq.symm (heq.symm ▸ hva_i)
        by_cases htq : t < q
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨t + 1, Finset.mem_range.2 (by omega),
            by simpa [Nat.add_assoc] using hnx.symm⟩)
        · have ht_eq : t = q := by omega
          subst ht_eq
          refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩)
          rw [Nat.add_zero, hi₀_wb, ← hhit_eq, ← hq_succ]
          simpa [Nat.add_assoc] using hnx.symm
  have hfin_m1 := oneSidedLanguageOfLength_finite w (m - 1)
  have htot_eq : hfin_m1.toFinset = S_C1 ∪ S_Q := Finset.Subset.antisymm
    (fun u hu ↦ by
      rw [hfin_m1.mem_toFinset] at hu
      have hu_len := length_eq_of_mem_oneSidedLanguageOfLength hu
      obtain ⟨j, hjge, hj⟩ := hrec u (by obtain ⟨i, rfl⟩ := hu; exact ⟨i, by simp⟩) (i₀ + 1)
      rw [hu_len] at hj
      have hreach : ∀ t : ℕ, infSlice w (i₀ + 1 + t) (m - 1) ∈ S_C1 ∪ S_Q := fun t ↦ by
        induction t with
        | zero =>
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩)
        | succ t ih => exact hclosed (i₀ + 1 + t) ih
      simpa [show i₀ + 1 + (j - (i₀ + 1)) = j by omega, hj] using hreach (j - (i₀ + 1)))
    (fun u hu ↦ (hfin_m1.mem_toFinset).2 <| by
      rcases Finset.mem_union.1 hu with h1 | h2
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 h1; exact ⟨i₀ + 1 + k, rfl⟩
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 h2; exact ⟨j₀ + 1 + t, rfl⟩)
  have htot_card : (p + 1) + (q + 1) = m := by
    have hc := congrArg Finset.card htot_eq
    rw [Finset.card_union_of_disjoint hdisj, hS_C1_card, hS_Q_card,
      ← Set.ncard_eq_toFinset_card _ hfin_m1, ← oneSidedComplexity_def, hw (m - 1)] at hc
    omega
  exact ⟨p, q, htot_card, hp_va, hq_vb⟩

private lemma rauzy_walk_step [Finite α] {w : ℕ → α} (hw : IsSturmianOneSided w)
    {a b : α} (hab : a ≠ b) (hrange : ∀ n : ℕ, w n = a ∨ w n = b) {m : ℕ} (hm : 2 ≤ m)
    {s : List α} (hs_len : s.length = m - 2)
    (hea : (a :: s ++ [a]) ∈ oneSidedLanguageOfLength w m)
    (heb : (b :: s ++ [b]) ∈ oneSidedLanguageOfLength w m)
    (hr_va : ((a :: s) ++ [a]) ∈ oneSidedLanguageOfLength w m ∧
      ((a :: s) ++ [b]) ∈ oneSidedLanguageOfLength w m) : False := by
  classical
  set va : List α := a :: s; set vb : List α := b :: s
  set wb : List α := s ++ [b]
  have hne_m : m - 1 + 1 = m := by omega
  have htake_eq : ∀ x y : α, ((x :: s) ++ [y]).take (m - 1) = x :: s := fun x y ↦ by
    rw [List.take_append_of_le_length (by simp [hs_len]; omega),
      List.take_of_length_le (by simp [hs_len]; omega)]
  have hlang_m1 : ∀ x ∈ oneSidedLanguageOfLength w m,
      x.take (m - 1) ∈ oneSidedLanguageOfLength w (m - 1) ∧
      x.drop 1 ∈ oneSidedLanguageOfLength w (m - 1) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, by rw [infSlice_take, Nat.min_eq_left (by omega)]⟩, ⟨i + 1, by rw [infSlice_drop]⟩⟩
  have hva_mem : va ∈ oneSidedLanguageOfLength w (m - 1) := by
    have h := (hlang_m1 _ hea).1
    rwa [htake_eq] at h
  have hwb_mem : wb ∈ oneSidedLanguageOfLength w (m - 1) := by
    simpa [vb, wb] using (hlang_m1 _ heb).2
  have heab : (a :: s ++ [b]) ∈ oneSidedLanguageOfLength w m := by simpa [va] using hr_va.2
  have hr_is_va : ∀ u ∈ oneSidedLanguageOfLength w (m - 1),
      (u ++ [a]) ∈ oneSidedLanguageOfLength w m ∧ (u ++ [b]) ∈ oneSidedLanguageOfLength w m →
      u = va := by
    obtain ⟨r, _, hr3⟩ := sturmian_unique_right_special hw hab hrange (m - 1)
    have hva_eq : va = r := hr3 va ⟨hva_mem, by rwa [hne_m], by rwa [hne_m]⟩
    rintro u hu ⟨hspa, hspb⟩
    exact (hr3 u ⟨hu, by rwa [hne_m], by rwa [hne_m]⟩).trans hva_eq.symm
  have hl_is_wb : ∀ u ∈ oneSidedLanguageOfLength w (m - 1),
      (a :: u) ∈ oneSidedLanguageOfLength w m ∧ (b :: u) ∈ oneSidedLanguageOfLength w m →
      u = wb := by
    obtain ⟨l, _, hl3⟩ := sturmian_unique_left_special hw hab hrange (m - 1)
    have hwb_eq : wb = l := hl3 wb ⟨hwb_mem, by rwa [hne_m], by rwa [hne_m]⟩
    rintro u hu ⟨hspa, hspb⟩
    exact (hl3 u ⟨hu, by rwa [hne_m], by rwa [hne_m]⟩).trans hwb_eq.symm
  have hdet_right : ∀ {u : List α}, u ∈ oneSidedLanguageOfLength w (m - 1) → u ≠ va →
      ∀ i j : ℕ, infSlice w i (m - 1) = u → infSlice w j (m - 1) = u →
        w (i + (m - 1)) = w (j + (m - 1)) := by
    intro u hu hne i j hi hj; by_contra hdiff
    have h1 : infSlice w i m = u ++ [w (i + (m - 1))] := by
      have hsp := infSlice_add w i (m - 1) 1; rw [hne_m, hi, infSlice_one] at hsp; exact hsp
    have h2 : infSlice w j m = u ++ [w (j + (m - 1))] := by
      have hsp := infSlice_add w j (m - 1) 1; rw [hne_m, hj, infSlice_one] at hsp; exact hsp
    refine hne (hr_is_va u hu ?_)
    rcases hrange (i + (m - 1)) with hia | hib <;> rcases hrange (j + (m - 1)) with hja | hjb
    · exact absurd (hia.trans hja.symm) hdiff
    · exact ⟨⟨i, h1.trans (by rw [hia])⟩, ⟨j, h2.trans (by rw [hjb])⟩⟩
    · exact ⟨⟨j, h2.trans (by rw [hja])⟩, ⟨i, h1.trans (by rw [hib])⟩⟩
    · exact absurd (hib.trans hjb.symm) hdiff
  have hdet_left : ∀ {u : List α}, u ∈ oneSidedLanguageOfLength w (m - 1) → u ≠ wb →
      ∀ i j : ℕ, infSlice w (i + 1) (m - 1) = u → infSlice w (j + 1) (m - 1) = u → w i = w j := by
    intro u hu hne i j hi hj; by_contra hdiff
    have h1 : infSlice w i m = w i :: u := by
      have hsp := infSlice_add w i 1 (m - 1)
      rw [show 1 + (m - 1) = m by omega, hi, infSlice_one] at hsp; simpa using hsp
    have h2 : infSlice w j m = w j :: u := by
      have hsp := infSlice_add w j 1 (m - 1)
      rw [show 1 + (m - 1) = m by omega, hj, infSlice_one] at hsp; simpa using hsp
    refine hne (hl_is_wb u hu ?_)
    rcases hrange i with hia | hib <;> rcases hrange j with hja | hjb
    · exact absurd (hia.trans hja.symm) hdiff
    · exact ⟨⟨i, h1.trans (by rw [hia])⟩, ⟨j, h2.trans (by rw [hjb])⟩⟩
    · exact ⟨⟨j, h2.trans (by rw [hja])⟩, ⟨i, h1.trans (by rw [hib])⟩⟩
    · exact absurd (hib.trans hjb.symm) hdiff
  have hstep_right : ∀ {i j : ℕ}, infSlice w i (m - 1) = infSlice w j (m - 1) →
      infSlice w j (m - 1) ≠ va → infSlice w (i + 1) (m - 1) = infSlice w (j + 1) (m - 1) := by
    intro i j heq hne
    have hlet := hdet_right ⟨j, rfl⟩ hne i j heq rfl
    have h1 := infSlice_add w i (m - 1) 1; have h2 := infSlice_add w j (m - 1) 1
    rw [hne_m, infSlice_one] at h1 h2
    have hdr := congrArg (List.drop 1) (h1.trans (by rw [heq, hlet, ← h2]))
    rwa [infSlice_drop, infSlice_drop] at hdr
  have hstep_left : ∀ {i j : ℕ}, infSlice w (i + 1) (m - 1) = infSlice w (j + 1) (m - 1) →
      infSlice w (j + 1) (m - 1) ≠ wb → infSlice w i (m - 1) = infSlice w j (m - 1) := by
    intro i j heq hne
    have hlet := hdet_left ⟨j + 1, rfl⟩ hne i j heq rfl
    have h1 := infSlice_add w i 1 (m - 1); have h2 := infSlice_add w j 1 (m - 1)
    rw [show 1 + (m - 1) = m by omega, infSlice_one] at h1 h2
    have htk := congrArg (List.take (m - 1)) (h1.trans (by rw [heq, hlet, ← h2]))
    rwa [infSlice_take, infSlice_take, Nat.min_eq_left (by omega)] at htk
  have hlast_of_eq : ∀ {k : ℕ} {x y : α}, infSlice w k m = x :: s ++ [y] →
      infSlice w k (m - 1) = x :: s ∧ infSlice w (k + 1) (m - 1) = s ++ [y] ∧
      w (k + (m - 1)) = y := by
    intro k x y hk
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (List.take (m - 1)) hk
      rwa [infSlice_take, Nat.min_eq_left (by omega), htake_eq] at this
    · have := congrArg (List.drop 1) hk; rw [infSlice_drop] at this; simpa using this
    · have h := congrArg (fun l : List α ↦ l[m - 1]?) hk
      rw [List.getElem?_eq_getElem (by simp; omega), getElem_infSlice,
        List.getElem?_eq_getElem (by simp [hs_len]; omega),
        list_cons_append_getElem (by simp [hs_len]; omega)] at h
      have h1 : m - 1 ≠ 0 := by omega
      have h2 : ¬ (m - 1 - 1 < s.length) := by omega
      simp only [h1, h2, ↓reduceDIte] at h
      exact Option.some.inj h
  obtain ⟨i₀, hi₀⟩ := heab
  obtain ⟨hi₀_va, hi₀_wb, hi₀_b⟩ := hlast_of_eq hi₀
  obtain ⟨j₀, hj₀⟩ := hea
  obtain ⟨hj₀_va, hj₀_wa, hj₀_a⟩ := hlast_of_eq hj₀
  obtain ⟨p, q, htot_card, hp_va, hq_vb⟩ := rauzy_two_cycle_partition hw hab hrange hm hs_len
    hi₀_va hi₀_wb hj₀_va hj₀_wa hstep_right hstep_left
  exact rauzy_shift_contradiction hab hm (d := p + 1) (q := q) (by omega) (by omega) hs_len
    hi₀_va hi₀_b (by rwa [show i₀ + (p + 1) = i₀ + 1 + p by omega]) hj₀_va hj₀_a hq_vb

/-- Every Sturmian one-sided word over a finite alphabet is globally `1`-balanced. -/
theorem IsSturmianOneSided.isBalancedWord [Finite α] [DecidableEq α] {w : ℕ → α}
    (hw : IsSturmianOneSided w) : IsBalancedWord w 1 := by
  obtain ⟨a, b, hab, hrange⟩ := hw.exists_two_letters
  have hbal_a : IsBalancedOnLetter w a 1 := by
    by_contra hunbal
    obtain ⟨m, s, hm2, hs_len, hea, heb⟩ :=
      exists_minimal_unbalanced_witness hab hrange hunbal
    have hlang_m1 : ∀ x ∈ oneSidedLanguageOfLength w m,
        x.drop 1 ∈ oneSidedLanguageOfLength w (m - 1) := by
      rintro _ ⟨i, rfl⟩; exact ⟨i + 1, by rw [infSlice_drop]⟩
    have hwa_mem : (s ++ [a]) ∈ oneSidedLanguageOfLength w (m - 1) := by simpa using hlang_m1 _ hea
    have hwb_mem : (s ++ [b]) ∈ oneSidedLanguageOfLength w (m - 1) := by simpa using hlang_m1 _ heb
    have hs_mem : s ∈ oneSidedLanguageOfLength w (m - 2) := by
      obtain ⟨i, hi⟩ := hwa_mem
      have ht := congrArg (List.take (m - 2)) hi
      rw [infSlice_take, Nat.min_eq_left (by omega),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
      exact ⟨i, ht⟩
    obtain ⟨r, ⟨hr_mem, hra, hrb⟩, _⟩ := sturmian_unique_right_special hw hab hrange (m - 1)
    have hne_m : m - 1 + 1 = m := by omega
    rw [hne_m] at hra hrb
    have hr_len : r.length = m - 1 := length_eq_of_mem_oneSidedLanguageOfLength hr_mem
    have hr_drop_rs : r.drop 1 = s := by
      obtain ⟨r0, _, hr0_uniq⟩ := sturmian_unique_right_special hw hab hrange (m - 2)
      have hm21 : m - 2 + 1 = m - 1 := by omega
      have hs_eq : s = r0 := hr0_uniq s ⟨hs_mem, by rwa [hm21], by rwa [hm21]⟩
      have hrd_mem : r.drop 1 ∈ oneSidedLanguageOfLength w (m - 2) := by
        obtain ⟨i, rfl⟩ := hr_mem; exact ⟨i + 1, by rw [infSlice_drop]; congr 1⟩
      have hrd_a : (r.drop 1 ++ [a]) ∈ oneSidedLanguageOfLength w (m - 1) := by
        have h1 := hlang_m1 _ hra; rwa [List.drop_append_of_le_length (by omega)] at h1
      have hrd_b : (r.drop 1 ++ [b]) ∈ oneSidedLanguageOfLength w (m - 1) := by
        have h1 := hlang_m1 _ hrb; rwa [List.drop_append_of_le_length (by omega)] at h1
      exact (hr0_uniq (r.drop 1) ⟨hrd_mem, by rwa [hm21], by rwa [hm21]⟩).trans hs_eq.symm
    have hr_eq : r = a :: s ∨ r = b :: s := by
      obtain ⟨i, hi⟩ := hr_mem
      have hsp := infSlice_add w i 1 (m - 2)
      rw [show 1 + (m - 2) = m - 1 by omega, infSlice_one, hi, List.singleton_append] at hsp
      have hdr : r.drop 1 = infSlice w (i + 1) (m - 2) := by
        have := congrArg (List.drop 1) hsp; simpa using this
      rw [← hdr, hr_drop_rs] at hsp
      rcases hrange i with h | h <;> [left; right] <;> rwa [h] at hsp
    rcases hr_eq with rfl | rfl
    · exact rauzy_walk_step hw hab hrange hm2 hs_len hea heb ⟨hra, hrb⟩
    · exact rauzy_walk_step hw hab.symm (fun n ↦ (hrange n).symm) hm2 hs_len heb hea ⟨hrb, hra⟩
  have hbal_b : IsBalancedOnLetter w b 1 := isBalancedOnLetter_of_binary hab hrange hbal_a
  rw [isBalancedWord_iff]
  intro c
  by_cases hca : c = a
  · rwa [hca]
  · by_cases hcb : c = b
    · rwa [hcb]
    · rw [isBalancedOnLetter_iff]
      intro n i j
      have hzero : ∀ k : ℕ, (infSlice w k n).count c = 0 :=
        fun k ↦ List.count_eq_zero.2 fun hmem ↦ by
          obtain ⟨t, _, htc⟩ := List.mem_iff_getElem.1 hmem
          rw [getElem_infSlice] at htc
          rcases hrange (k + t) with h | h
          · exact hca (htc.symm.trans h)
          · exact hcb (htc.symm.trans h)
      simp [hzero]

end SturmianImpliesBalanced

end InfiniteWord
