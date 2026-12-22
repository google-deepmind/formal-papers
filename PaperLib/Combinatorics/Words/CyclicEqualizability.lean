module

public import PaperLib.Combinatorics.Words.CyclicEqualizability.Basic

import PaperLib.Combinatorics.Words.CyclicEqualizability.PeriodicCirculation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Cyclic Equalizability of Words and Simultaneous Letter Insertions

This module re-exports the general theory of cyclic equality, simultaneous `Δ`-insertions, and
insertion invariance from `PaperLib.Combinatorics.Words.CyclicEqualizability.Basic`, and
establishes the exact Hamming-weight characterization of `{true}`-cyclic equalizability for pairs
of binary words of equal length, together with concrete positive and negative witnesses.

## Main declarations

- `List.two_binary_words_isCyclicallyEqualizable_iff`,
  `List.two_binary_words_isCyclicallyEqualizable_iff'`:
  necessary and sufficient Hamming-weight criterion for `{true}`-cyclic equalizability of two
  binary words (`countTrue w₁ = countTrue w₂`).
- `List.witness_binary_cyclic_equalizable`, `List.witness_binary_not_cyclic_equalizable`:
  concrete non-trivial positive and negative witnesses demonstrating sharpness.

## References

* Kazumasa Shinagawa, Koji Nuida, *Cyclic Equalizability of Words and Its Application to
  Card-Based Cryptography*, arXiv:2507.04916 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### Characterization for pairs of binary words -/

section BinaryWords

private lemma count_true_add_count_false : ∀ w : List Bool,
    w.count true + w.count false = w.length
  | [] => by simp
  | b :: ws => by
    cases b <;> simp <;> have := count_true_add_count_false ws <;> omega

private lemma count_false_take_succ {w : List Bool} {j : ℕ} (hj : j < w.length) :
    (w.take (j + 1)).count false =
      (w.take j).count false + if w[j] = false then 1 else 0 := by
  rw [take_succ_eq_append_getElem hj, count_append, count_cons, count_nil]
  cases h : w[j] <;> simp

private lemma sum_fin_cast {a b : ℕ} (h : a = b) (f : Fin a → ℕ) :
    (∑ j : Fin a, f j) = ∑ j : Fin b, f (j.cast h.symm) := by
  subst h; rfl

private def gapRep {α : Type*} {n : ℕ} (g : Fin n → ℕ) (c : α) : Fin (n + 1) → List α :=
  Fin.cons [] (fun j ↦ replicate (g j) c)

private lemma insertAtGaps_replicate_true :
    ∀ {k : ℕ} (u : Fin (k + 1) → List Bool), (∀ j, ∀ c ∈ u j, c = true) →
      insertAtGaps u (fun _ : Fin k ↦ true) =
        replicate (k + ∑ j : Fin (k + 1), (u j).length) true
  | 0, u, hu => by
    simp only [insertAtGaps_zero, Nat.zero_add, Fin.isValue]
    exact eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ hu 0 c hc⟩
  | k + 1, u, hu => by
    have hv : (fun _ : Fin (k + 1) ↦ true) = Fin.cons true (fun _ : Fin k ↦ true) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hv, insertAtGaps_cons,
      insertAtGaps_replicate_true (u ∘ Fin.succ) (fun j c hc ↦ hu j.succ c hc)]
    have hu0 : u 0 = replicate (u 0).length true :=
      eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ hu 0 c hc⟩
    rw [hu0, ← replicate_succ, ← replicate_add]
    congr 1
    rw [Fin.sum_univ_succ (f := fun j : Fin (k + 2) ↦ (u j).length)]
    simp only [Function.comp_apply]
    omega

private lemma insertAtGaps_bool_eq_flatten_of_head_false :
    ∀ (n : ℕ) (w : List Bool) (hw : w.length = n) (hne : 0 < n)
      (h0 : w[0]'(by omega) = false) (g : Fin n → ℕ),
      insertAtGaps (gapRep g true) (fun j : Fin n ↦ w[j.val]'(hw ▸ j.isLt)) =
        (ofFn fun t : Fin (w.count false) ↦
          false :: replicate
            ((∑ j : Fin n, if (w.take (j.val + 1)).count false - 1 = t.val then g j + 1 else 0) - 1)
            true).flatten := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hw hne h0 g
    cases w with
    | nil => simp at hw; omega
    | cons hd rest =>
      simp only [getElem_cons_zero] at h0
      subst h0
      by_cases hrest : rest.count false = 0
      · have htrue : ∀ (i : ℕ) (hi : i < rest.length), rest[i] = true := fun i hi ↦ by
          by_contra hnt
          have hmem : false ∈ rest := by
            have := getElem_mem hi
            cases hri : rest[i] <;> [exact hri ▸ this; exact absurd hri hnt]
          have := count_pos_iff.mpr hmem
          omega
        have hcount : (false :: rest).count false = 1 := by simp [hrest]
        have htake1 : ∀ j : Fin n, ((false :: rest).take (j.val + 1)).count false = 1 := fun j ↦ by
          rw [take_succ_cons, count_cons]
          have ht : (rest.take j.val).count false = 0 :=
            count_eq_zero.mpr fun hmem ↦ by
              rcases mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
              rw [getElem_take] at hget
              have := htrue i (by rw [length_take] at hi; omega)
              rw [this] at hget; simp at hget
          simp [ht]
        have hLHS : insertAtGaps (gapRep g true)
            (fun j : Fin n ↦ (false :: rest)[j.val]'(hw ▸ j.isLt)) =
            false :: replicate (rest.length + ∑ j : Fin n, g j) true := by
          have hn : n = rest.length + 1 := by simp at hw; omega
          subst hn
          have hv : (fun j : Fin (rest.length + 1) ↦ (false :: rest)[j.val]'(by omega)) =
              Fin.cons false (fun _ : Fin rest.length ↦ true) := by
            ext j; cases j using Fin.cases with
            | zero => rfl
            | succ k => simp [htrue k.val k.isLt]
          rw [hv, insertAtGaps_cons]
          have h0g : gapRep g true 0 = [] := rfl
          rw [h0g, nil_append]
          congr 1
          have htail := insertAtGaps_replicate_true (gapRep g true ∘ Fin.succ) fun j c hc ↦ by
            simp only [Function.comp_apply, gapRep, Fin.cons_succ, mem_replicate] at hc
            exact hc.2
          rw [htail]
          congr 1
          have hlen : (∑ j : Fin (rest.length + 1), ((gapRep g true ∘ Fin.succ) j).length) =
              ∑ j : Fin (rest.length + 1), g j :=
            Finset.sum_congr rfl fun j _ ↦ by simp [gapRep]
          rw [hlen]
        rw [hLHS]
        have hcast : ∀ m1 m2 (hm : m1 = m2) (f : Fin m1 → List Bool),
            (ofFn f).flatten = (ofFn (f ∘ Fin.cast hm.symm)).flatten := fun m1 m2 hm f ↦ by
          subst hm; rfl
        have hRHS : (ofFn fun t : Fin ((false :: rest).count false) ↦
            false :: replicate
              ((∑ j : Fin n, if ((false :: rest).take (j.val + 1)).count false - 1 = t.val
                then g j + 1 else 0) - 1) true).flatten =
            false :: replicate ((∑ j : Fin n, (g j + 1)) - 1) true := by
          rw [hcast _ 1 hcount]
          simp only [ofFn_succ, ofFn_zero, flatten_cons, flatten_nil, append_nil,
            Function.comp_apply, Fin.val_cast, Fin.val_zero]
          refine congrArg (fun m ↦ false :: replicate (m - 1) true) ?_
          exact Finset.sum_congr rfl fun j _ ↦ by rw [htake1 j]; simp
        rw [hRHS]
        congr 2
        have hsum_add : (∑ j : Fin n, (g j + 1)) = (∑ j : Fin n, g j) + n := by
          rw [Finset.sum_add_distrib]; simp
        rw [hsum_add]
        simp only [length_cons] at hw
        omega
      · have hpos : 0 < rest.count false := Nat.pos_of_ne_zero hrest
        have hex : ∃ i : ℕ, ∃ _ : i < rest.length, rest[i] = false := by
          rcases mem_iff_getElem.mp (count_pos_iff.mp hpos) with ⟨i, hi, hget⟩
          exact ⟨i, hi, hget⟩
        classical
        let a : ℕ := Nat.find hex
        have ha_spec := Nat.find_spec hex
        have ha_lt : a < rest.length := ha_spec.1
        have ha_false : rest[a] = false := ha_spec.2
        have ha_true : ∀ (i : ℕ) (_ : i < a), rest[i]'(by omega) = true := fun i hi ↦
          Bool.eq_true_of_not_eq_false fun h ↦ Nat.find_min hex hi ⟨by omega, h⟩
        let n1 : ℕ := a + 1
        let n2 : ℕ := rest.length - a
        have hn_eq : n1 + n2 = n := by simp only [length_cons] at hw; omega
        let rest2 : List Bool := rest.drop a
        have hrest2_len : rest2.length = n2 := by simp [rest2, length_drop, n2]
        have hrest2_pos : 0 < n2 := by omega
        have hrest2_lt : n2 < n := by simp only [length_cons] at hw; omega
        have hrest2_0 : rest2[0]'(by omega) = false := by
          simp [rest2, getElem_drop, ha_false]
        let g1 : Fin n1 → ℕ := fun j ↦ g ⟨j.val, by omega⟩
        let g2 : Fin n2 → ℕ := fun j ↦ g ⟨n1 + j.val, by omega⟩
        let u1 : Fin (n1 + 1) → List Bool := gapRep g1 true
        let u2 : Fin (n2 + 1) → List Bool := gapRep g2 true
        let v1 : Fin n1 → Bool := fun j ↦ (false :: rest)[j.val]'(by omega)
        let v2 : Fin n2 → Bool := fun j ↦ rest2[j.val]'(by omega)
        have hsplit_v : (fun j : Fin n ↦ (false :: rest)[j.val]'(hw ▸ j.isLt)) ∘ Fin.cast hn_eq =
            Fin.append v1 v2 := by
          ext j
          rw [Function.comp_apply]
          cases j using Fin.addCases with
          | left l => simp [v1]
          | right r =>
            rw [Fin.append_right]
            simp only [Fin.val_cast, Fin.val_natAdd, v2, rest2, getElem_drop]
            have h1 : n1 + r.val = (a + r.val) + 1 := by omega
            simp [h1]
        have hsplit_u : gapRep g true ∘ Fin.cast (congrArg (· + 1) hn_eq) = gapAppend u1 u2 := by
          funext j
          rw [Function.comp_apply, gapAppend_def]
          cases j using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, show (0 : ℕ) < n1 by omega, ↓reduceDIte]
            rfl
          | succ j' =>
            simp only [Fin.val_succ]
            split_ifs with h1 h2
            · dsimp [gapRep, u1, g1]
              rw [show (⟨j'.val + 1, by omega⟩ : Fin (n1 + 1)) =
                (⟨j'.val, by omega⟩ : Fin n1).succ by ext; rfl]
              simp only [Fin.cons_succ]
              congr 2
            · have hj' : j'.val = a := by omega
              have hu20 : u2 0 = [] := rfl
              rw [hu20, append_nil]
              dsimp [gapRep, u1, g1]
              rw [show (⟨n1, by omega⟩ : Fin (n1 + 1)) =
                (⟨a, by omega⟩ : Fin n1).succ by ext; simp [n1]]
              simp only [Fin.cons_succ]
              congr 2; ext; exact hj'
            · have hj' : j'.val + 1 - n1 = (j'.val - n1) + 1 := by omega
              dsimp [gapRep, u2, g2]
              rw [show (⟨j'.val + 1 - n1, by omega⟩ : Fin (n2 + 1)) =
                (⟨j'.val - n1, by omega⟩ : Fin n2).succ by ext; exact hj']
              simp only [Fin.cons_succ]
              congr 2; ext; simp only [Fin.val_cast]; dsimp [n1]; omega
        have hcast_insert : insertAtGaps (gapRep g true)
            (fun j : Fin n ↦ (false :: rest)[j.val]'(hw ▸ j.isLt)) =
            insertAtGaps u1 v1 ++ insertAtGaps u2 v2 := by
          rw [insertAtGaps_cast_left hn_eq.symm, hsplit_u, hsplit_v, insertAtGaps_gapAppend]
        have hleft : insertAtGaps u1 v1 =
            false :: replicate ((∑ j : Fin n1, (g1 j + 1)) - 1) true := by
          have hv1 : v1 = Fin.cons false (fun _ : Fin a ↦ true) := by
            ext j; cases j using Fin.cases with
            | zero => rfl
            | succ k => simp [v1, ha_true k.val k.isLt]
          rw [hv1, insertAtGaps_cons]
          have h0u : u1 0 = [] := rfl
          rw [h0u, nil_append]
          congr 1
          have ht := insertAtGaps_replicate_true (u1 ∘ Fin.succ) fun j c hc ↦ by
            simp only [Function.comp_apply, u1, gapRep, Fin.cons_succ, mem_replicate] at hc
            exact hc.2
          rw [ht]
          congr 1
          have hlen : (∑ j : Fin (a + 1), ((u1 ∘ Fin.succ) j).length) = ∑ j : Fin n1, g1 j :=
            Finset.sum_congr rfl fun j _ ↦ by simp [u1, gapRep]
          rw [hlen]
          have hsum_add : (∑ j : Fin n1, (g1 j + 1)) = (∑ j : Fin n1, g1 j) + n1 := by
            rw [Finset.sum_add_distrib]; simp
          rw [hsum_add]
          omega
        have hright := ih n2 hrest2_lt rest2 hrest2_len hrest2_pos hrest2_0 g2
        have hcount_split : (false :: rest).count false = rest2.count false + 1 := by
          have hsplit_list : rest = rest.take a ++ rest2 := (take_append_drop a rest).symm
          have htake_zero : (rest.take a).count false = 0 :=
            count_eq_zero.mpr fun hmem ↦ by
              rcases mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
              rw [getElem_take] at hget
              have := ha_true i (by rw [length_take] at hi; omega)
              rw [this] at hget; simp at hget
          rw [count_cons, show rest.count false = (rest.take a ++ rest2).count false from
            congrArg (List.count false) hsplit_list, count_append, htake_zero]
          simp [Nat.add_comm]
        rw [hcast_insert, hleft, hright]
        have hcast_rhs : ∀ m1 m2 (hm : m1 = m2) (f : Fin m1 → List Bool),
            (ofFn f).flatten = (ofFn (f ∘ Fin.cast hm.symm)).flatten := fun m1 m2 hm f ↦ by
          subst hm; rfl
        rw [hcast_rhs _ (rest2.count false + 1) hcount_split, ofFn_succ, flatten_cons]
        have htake_pre_zero : (rest.take a).count false = 0 :=
          count_eq_zero.mpr fun hmem ↦ by
            rcases mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
            rw [getElem_take] at hget
            have := ha_true i (by rw [length_take] at hi; omega)
            rw [this] at hget; simp at hget
        have htake_split_rest2 : ∀ k : ℕ,
            ((false :: rest).take (n1 + k + 1)).count false =
              1 + (rest2.take (k + 1)).count false := fun k ↦ by
          have htake_eq : (false :: rest).take (n1 + k + 1) =
              false :: (rest.take a ++ rest2.take (k + 1)) := by
            rw [take_succ_cons]
            congr 1
            conv_lhs => rw [← take_append_drop a rest]
            rw [take_append, length_take, Nat.min_eq_left ha_lt.le]
            congr 1
            · rw [take_take, Nat.min_eq_right (by dsimp [n1]; omega)]
            · simp [rest2, show n1 + k - a = k + 1 by dsimp [n1]; omega]
          rw [htake_eq, count_cons, count_append, htake_pre_zero]
          simp [Nat.add_comm]
        have hrest2_take_pos : ∀ j : Fin n2, 1 ≤ (rest2.take (j.val + 1)).count false := fun j ↦ by
          have hlt : 0 < (rest2.take (j.val + 1)).length := by
            rw [length_take]; exact Nat.lt_min.mpr ⟨by omega, hrest2_len ▸ hrest2_pos⟩
          have hmem : false ∈ rest2.take (j.val + 1) := by
            have := getElem_mem hlt
            rwa [getElem_take, hrest2_0] at this
          exact count_pos_iff.mpr hmem
        have hs_zero : (∑ j : Fin n,
            if ((false :: rest).take (j.val + 1)).count false - 1 = 0 then g j + 1 else 0) =
            ∑ j : Fin n1, (g1 j + 1) := by
          rw [sum_fin_cast hn_eq.symm, Fin.sum_univ_add]
          have hs1 : (∑ j : Fin n1,
              if ((false :: rest).take ((Fin.cast hn_eq (Fin.castAdd n2 j)).val + 1)).count
                false - 1 = 0
              then g (Fin.cast hn_eq (Fin.castAdd n2 j)) + 1 else 0) =
              ∑ j : Fin n1, (g1 j + 1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Fin.val_cast, Fin.val_castAdd]
            have htk : (rest.take j.val).count false = 0 :=
              count_eq_zero.mpr fun hmem ↦ by
                rcases mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
                rw [getElem_take] at hget
                have := ha_true i (by rw [length_take] at hi; omega)
                rw [this] at hget; simp at hget
            simp [take_succ_cons, htk]
            rfl
          have hs2 : (∑ j : Fin n2,
              if ((false :: rest).take ((Fin.cast hn_eq (Fin.natAdd n1 j)).val + 1)).count
                false - 1 = 0
              then g (Fin.cast hn_eq (Fin.natAdd n1 j)) + 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [Fin.val_cast, Fin.val_natAdd, htake_split_rest2 j.val]
            have := hrest2_take_pos j
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hs1, hs2, Nat.add_zero]
        have hsum_cast : (∑ j : Fin n,
            if ((false :: rest).take (j.val + 1)).count false - 1 =
              (Fin.cast hcount_split.symm 0).val
            then g j + 1 else 0) =
            ∑ j : Fin n,
              if ((false :: rest).take (j.val + 1)).count false - 1 = 0 then g j + 1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by simp
        congr 1
        · dsimp only [Function.comp_apply]
          rw [hsum_cast, hs_zero]
        · congr 1
          refine congrArg ofFn (funext fun t ↦ ?_)
          simp only [Function.comp_apply, Fin.val_cast, Fin.val_succ]
          congr 3
          conv_rhs => rw [sum_fin_cast hn_eq.symm, Fin.sum_univ_add]
          have hs1 : (∑ j : Fin n1,
              if ((false :: rest).take ((Fin.cast hn_eq (Fin.castAdd n2 j)).val + 1)).count
                false - 1 = t.val + 1
              then g (Fin.cast hn_eq (Fin.castAdd n2 j)) + 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [Fin.val_cast, Fin.val_castAdd]
            have htk : (rest.take j.val).count false = 0 :=
              count_eq_zero.mpr fun hmem ↦ by
                rcases mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
                rw [getElem_take] at hget
                have := ha_true i (by rw [length_take] at hi; omega)
                rw [this] at hget; simp at hget
            simp [take_succ_cons, htk]
          have hs2 : (∑ j : Fin n2,
              if ((false :: rest).take ((Fin.cast hn_eq (Fin.natAdd n1 j)).val + 1)).count
                false - 1 = t.val + 1
              then g (Fin.cast hn_eq (Fin.natAdd n1 j)) + 1 else 0) =
              ∑ j : Fin n2, if (rest2.take (j.val + 1)).count false - 1 = t.val
                then g2 j + 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Fin.val_cast, Fin.val_natAdd, htake_split_rest2 j.val]
            have h1 := hrest2_take_pos j
            have hg2 : g (Fin.cast hn_eq (Fin.natAdd n1 j)) = g2 j := rfl
            rw [hg2]
            split_ifs with hA hB <;> try rfl
            · omega
            · omega
          rw [hs1, Nat.zero_add, hs2]

private lemma insertAtGaps_gapRep_rotate {α : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → α)
    (g : Fin n → ℕ) (c : α) (r : Fin n) :
    (insertAtGaps (gapRep g c) v).rotate (r.val + ∑ j : Fin n, if j.val < r.val then g j else 0) =
      insertAtGaps (gapRep (fun j : Fin n ↦ g ⟨(j.val + r.val) % n, Nat.mod_lt _ hn⟩) c)
        (fun j : Fin n ↦ v ⟨(j.val + r.val) % n, Nat.mod_lt _ hn⟩) := by
  by_cases hr0 : r.val = 0
  · have hr_zero : r = ⟨0, hn⟩ := by ext; exact hr0
    subst hr_zero
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, Nat.add_zero, rotate_zero]
    congr 1
    · ext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => simp [gapRep, Nat.mod_eq_of_lt k.isLt]
    · ext j; simp [Nat.mod_eq_of_lt j.isLt]
  · let n1 : ℕ := r.val
    let n2 : ℕ := n - r.val
    have hn1_pos : 0 < n1 := Nat.pos_of_ne_zero hr0
    have hn2_pos : 0 < n2 := by omega
    have hn_eq : n1 + n2 = n := by omega
    let v1 : Fin n1 → α := fun j ↦ v ⟨j.val, by omega⟩
    let v2 : Fin n2 → α := fun j ↦ v ⟨n1 + j.val, by omega⟩
    let g1 : Fin n1 → ℕ := fun j ↦ g ⟨j.val, by omega⟩
    let g2 : Fin n2 → ℕ := fun j ↦ g ⟨n1 + j.val, by omega⟩
    let u1 : Fin (n1 + 1) → List α := gapRep g1 c
    let u2 : Fin (n2 + 1) → List α := gapRep g2 c
    have hv_eq : v ∘ Fin.cast hn_eq = Fin.append v1 v2 := by
      ext j; cases j using Fin.addCases with
      | left l =>
        simp only [Function.comp_apply, Fin.append_left, v1]
        exact congrArg v (Fin.ext rfl)
      | right k =>
        simp only [Function.comp_apply, Fin.append_right, v2]
        exact congrArg v (Fin.ext rfl)
    have hu_eq : gapRep g c ∘ Fin.cast (congrArg (· + 1) hn_eq) = gapAppend u1 u2 := by
      funext j; rw [Function.comp_apply, gapAppend_def]; cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, hn1_pos, ↓reduceDIte]
        rfl
      | succ j' =>
        simp only [Fin.val_succ]
        split_ifs with h1 h2
        · dsimp [gapRep, u1, g1]
          rw [show (⟨j'.val + 1, by omega⟩ : Fin (n1 + 1)) =
            (⟨j'.val, by omega⟩ : Fin n1).succ by ext; rfl]
          simp only [Fin.cons_succ]
          congr 2
        · have hj' : j'.val = n1 - 1 := by omega
          have hu20 : u2 0 = [] := rfl
          rw [hu20, append_nil]
          dsimp [gapRep, u1, g1]
          rw [show (⟨n1, by omega⟩ : Fin (n1 + 1)) =
            (⟨n1 - 1, by omega⟩ : Fin n1).succ by ext; simp; omega]
          simp only [Fin.cons_succ]
          congr 2; ext; exact hj'
        · have hj' : j'.val + 1 - n1 = (j'.val - n1) + 1 := by omega
          dsimp [gapRep, u2, g2]
          rw [show (⟨j'.val + 1 - n1, by omega⟩ : Fin (n2 + 1)) =
            (⟨j'.val - n1, by omega⟩ : Fin n2).succ by ext; exact hj']
          simp only [Fin.cons_succ]
          congr 2; ext; simp only [Fin.val_cast]; dsimp [n1]; omega
    have hsplit : insertAtGaps (gapRep g c) v = insertAtGaps u1 v1 ++ insertAtGaps u2 v2 := by
      rw [insertAtGaps_cast_left hn_eq.symm, hu_eq, hv_eq, insertAtGaps_gapAppend]
    have hlen1 : (insertAtGaps u1 v1).length =
        r.val + ∑ j : Fin n, if j.val < r.val then g j else 0 := by
      rw [length_insertAtGaps]
      congr 1
      have hsum_u1 : (∑ j : Fin (n1 + 1), (u1 j).length) = ∑ j : Fin n1, g1 j := by
        rw [Fin.sum_univ_succ]
        have : u1 0 = [] := rfl
        rw [this, length_nil, Nat.zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [u1, gapRep]
      rw [hsum_u1, sum_fin_cast hn_eq.symm, Fin.sum_univ_add]
      have hl : (∑ j : Fin n1,
          if (Fin.cast hn_eq (Fin.castAdd n2 j)).val < r.val
          then g (Fin.cast hn_eq (Fin.castAdd n2 j)) else 0) = ∑ j : Fin n1, g1 j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_cast, Fin.val_castAdd, show j.val < r.val from j.isLt, ↓reduceIte]
        rfl
      have hr : (∑ j : Fin n2,
          if (Fin.cast hn_eq (Fin.natAdd n1 j)).val < r.val
          then g (Fin.cast hn_eq (Fin.natAdd n1 j)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [n1]
      rw [hl, hr, Nat.add_zero]
    rw [hsplit, ← hlen1, rotate_append_length_eq]
    have hn_eq' : n2 + n1 = n := by omega
    have hv_eq' : (fun j : Fin n ↦ v ⟨(j.val + r.val) % n, Nat.mod_lt _ hn⟩) ∘ Fin.cast hn_eq' =
        Fin.append v2 v1 := by
      ext j; cases j using Fin.addCases with
      | left l =>
        have hl2 := l.isLt
        simp only [Function.comp_apply, Fin.val_cast, Fin.val_castAdd, Fin.append_left, v2]
        refine congrArg v (Fin.ext ?_)
        dsimp
        rw [Nat.mod_eq_of_lt (by dsimp [n2] at hl2; omega)]
        dsimp [n1]; omega
      | right k =>
        have hk2 := k.isLt
        simp only [Function.comp_apply, Fin.val_cast, Fin.val_natAdd, Fin.append_right, v1]
        have hmod : (n2 + k.val + r.val) % n = k.val := by
          rw [show n2 + k.val + r.val = k.val + n by dsimp [n2]; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by dsimp [n1] at hk2; omega)]
        exact congrArg v (Fin.ext hmod)
    have hu_eq' : gapRep (fun j : Fin n ↦ g ⟨(j.val + r.val) % n, Nat.mod_lt _ hn⟩) c ∘
        Fin.cast (congrArg (· + 1) hn_eq') = gapAppend u2 u1 := by
      funext j; rw [Function.comp_apply, gapAppend_def]; cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, hn2_pos, ↓reduceDIte]
        rfl
      | succ j' =>
        simp only [Fin.val_succ]
        split_ifs with h1 h2
        · dsimp [gapRep, u2, g2]
          rw [show (⟨j'.val + 1, by omega⟩ : Fin (n2 + 1)) =
            (⟨j'.val, by omega⟩ : Fin n2).succ by ext; rfl]
          simp only [Fin.cons_succ]
          congr 2; ext; dsimp
          rw [Nat.mod_eq_of_lt (by dsimp [n2] at h1; omega)]
          dsimp [n1]; omega
        · have hj' : j'.val = n2 - 1 := by omega
          have hu10 : u1 0 = [] := rfl
          rw [hu10, append_nil]
          dsimp [gapRep, u2, g2]
          rw [show (⟨n2, by omega⟩ : Fin (n2 + 1)) =
            (⟨n2 - 1, by omega⟩ : Fin n2).succ by ext; simp; omega]
          simp only [Fin.cons_succ]
          congr 2; ext; dsimp
          rw [hj', Nat.mod_eq_of_lt (by dsimp [n2]; omega)]
          dsimp [n1]; omega
        · have hj' : j'.val + 1 - n2 = (j'.val - n2) + 1 := by omega
          dsimp [gapRep, u1, g1]
          rw [show (⟨j'.val + 1 - n2, by omega⟩ : Fin (n1 + 1)) =
            (⟨j'.val - n2, by omega⟩ : Fin n1).succ by ext; exact hj']
          simp only [Fin.cons_succ]
          congr 2; ext
          have hj_lt := j'.isLt
          dsimp
          rw [show j'.val + r.val = (j'.val - n2) + n by dsimp [n2]; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by dsimp [n1, n2] at hj_lt ⊢; omega)]
    rw [insertAtGaps_cast_left hn_eq'.symm, hu_eq', hv_eq', insertAtGaps_gapAppend]

private def cumFalse (w : List Bool) (m : ℕ) (j : ℤ) : ℤ :=
  (j / (w.length : ℤ)) * m + ((w.take (j % (w.length : ℤ)).toNat).count false : ℤ)

private lemma cumFalse_add_len (w : List Bool) (hw : 0 < w.length) (m : ℕ) (j : ℤ) :
    cumFalse w m (j + w.length) = cumFalse w m j + m := by
  have h0 : (0 : ℤ) < w.length := Int.natCast_pos.mpr hw
  simp only [cumFalse, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h0.ne',
    Int.add_emod_right]
  ring

private lemma periodic_step_sub_mul {m : ℕ} {F : ℤ → ℤ} {c : ℤ}
    (hper : ∀ t, F (t + m) = F t + c) (q t : ℤ) : F (t - m * q) = F t - c * q := by
  have hadd : ∀ k s : ℤ, F (s + m * k) = F s + c * k := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [show s + (m : ℤ) * (k + 1) = (s + (m : ℤ) * k) + m by ring, hper, ih]
      ring
    | pred k ih =>
      intro s
      have h0 := hper (s + (m : ℤ) * (-↑k - 1))
      rw [show s + (m : ℤ) * (-↑k - 1) + m = s + (m : ℤ) * (-↑k) by ring, ih] at h0
      have h4 : F (s + (m : ℤ) * (-↑k - 1)) = F s + c * (-↑k) - c := eq_sub_of_add_eq h0.symm
      rw [h4, show F s + c * (-↑k - 1) = F s + c * (-↑k) - c by ring]
  simpa [sub_eq_add_neg, mul_neg] using hadd (-q) t

private lemma cumFalse_succ (w : List Bool) (hw : 0 < w.length) {m : ℕ} (hm : w.count false = m)
    (j : ℤ) :
    cumFalse w m (j + 1) - cumFalse w m j =
      if w[(j % (w.length : ℤ)).toNat]'(Int.ofNat_lt.mp (by
        have h0 : (0 : ℤ) < w.length := Int.natCast_pos.mpr hw
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]; exact Int.emod_lt_of_pos _ h0)) = false
      then 1 else 0 := by
  have h0 : (0 : ℤ) < w.length := Int.natCast_pos.mpr hw
  let r : ℕ := (j % (w.length : ℤ)).toNat
  have hr : (r : ℤ) = j % (w.length : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  have hr_lt : r < w.length := Int.ofNat_lt.mp (by rw [hr]; exact Int.emod_lt_of_pos _ h0)
  have hj : j = (r : ℤ) + (w.length : ℤ) * (j / w.length) := by
    rw [hr]; exact (Int.emod_add_mul_ediv j w.length).symm
  have hj1 : j + 1 = ((r + 1 : ℕ) : ℤ) + (w.length : ℤ) * (j / w.length) := by push_cast; omega
  have hcf : cumFalse w m j = (j / w.length) * m + ((w.take r).count false : ℤ) := rfl
  by_cases hlast : r + 1 = w.length
  · have hcf1 : cumFalse w m (j + 1) = (j / w.length + 1) * m := by
      have hrl : (r : ℤ) + 1 = w.length := by exact_mod_cast hlast
      have hdiv : j + 1 = (w.length : ℤ) * (j / w.length + 1) := by
        calc j + 1 = (r : ℤ) + 1 + (w.length : ℤ) * (j / w.length) := by
              rw [hj1]; push_cast; ring
          _ = (w.length : ℤ) * (j / w.length + 1) := by rw [hrl]; ring
      simp [cumFalse, hdiv, Int.mul_ediv_cancel_left _ h0.ne']
    have htake : (w.take r).count false + (if w[r]'hr_lt = false then 1 else 0) = m := by
      rw [← count_false_take_succ hr_lt, hlast, take_length, hm]
    rw [hcf1, hcf]
    have hmul : (j / (w.length : ℤ) + 1) * (m : ℤ) = (j / (w.length : ℤ)) * m + m := by ring
    rw [hmul]
    cases hw_r : w[r]'hr_lt <;>
      simp only [hw_r, Bool.true_eq_false, ↓reduceIte] at htake ⊢ <;> omega
  · have hr1_lt : r + 1 < w.length := by omega
    have hdiv1 : (j + 1) / (w.length : ℤ) = j / w.length := by
      conv_lhs => rw [hj1]
      rw [mul_comm (w.length : ℤ), Int.add_mul_ediv_right _ _ h0.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hr1_lt)]
      ring
    have hmod1 : (j + 1) % (w.length : ℤ) = (r + 1 : ℕ) := by
      conv_lhs => rw [hj1]
      rw [Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hr1_lt)]
    have hcf1 : cumFalse w m (j + 1) =
        (j / w.length) * m + ((w.take (r + 1)).count false : ℤ) := by
      simp [cumFalse, hdiv1, hmod1]
    rw [hcf1, hcf, count_false_take_succ hr_lt]
    cases hw_r : w[r]'hr_lt <;> simp only [Bool.true_eq_false, ↓reduceIte] <;> omega

/-- Two binary words of equal length are `{true}`-cyclically equalizable iff they contain the same
number of `true` symbols. -/
theorem two_binary_words_isCyclicallyEqualizable_iff {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) :
    IsCyclicallyEqualizable ({true} : Set Bool) ![w₁, w₂] ↔ countTrue w₁ = countTrue w₂ := by
  constructor
  · intro h
    rw [isCyclicallyEqualizable_iff] at h
    rcases h with ⟨w', hw'sim, hcyc⟩
    rw [isSimInsert_iff] at hw'sim
    rcases hw'sim with ⟨n, v, u, hu, hw, hw'⟩
    have hu_false : ∀ j, (u j).count false = 0 := fun j ↦
      count_eq_zero.mpr fun hmem ↦ by
        have := hu j false hmem
        simp at this
    have hc0 : (w' 0).count false = w₁.count false := by
      rw [hw' 0, count_insertAtGaps, ← hw 0]
      simp [hu_false]
    have hc1 : (w' 1).count false = w₂.count false := by
      rw [hw' 1, count_insertAtGaps, ← hw 1]
      simp [hu_false]
    have hperm : (w' 0).Perm (w' 1) := (hcyc 0 1).perm
    have hcf : w₁.count false = w₂.count false := by
      rw [← hc0, ← hc1]
      exact hperm.count_eq false
    have h1 := count_true_add_count_false w₁
    have h2 := count_true_add_count_false w₂
    rw [countTrue_def, countTrue_def]
    omega
  · intro hct
    let n : ℕ := w₁.length
    have hn1 : w₁.length = n := rfl
    have hn2 : w₂.length = n := hlen.symm
    have hcf : w₁.count false = w₂.count false := by
      have h1 := count_true_add_count_false w₁
      have h2 := count_true_add_count_false w₂
      rw [countTrue_def, countTrue_def] at hct
      omega
    let m : ℕ := w₁.count false
    have hm : w₁.count false = m := rfl
    have hm2 : w₂.count false = m := hcf.symm
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hall_t1 : w₁ = replicate n true := eq_replicate_iff.mpr ⟨hn1, fun x hx ↦ by
        by_contra hnt
        have hf : x = false := by cases x <;> simp_all
        have := count_pos_iff.mpr (hf ▸ hx)
        omega⟩
      have hall_t2 : w₂ = replicate n true := eq_replicate_iff.mpr ⟨hn2, fun x hx ↦ by
        by_contra hnt
        have hf : x = false := by cases x <;> simp_all
        have := count_pos_iff.mpr (hf ▸ hx)
        omega⟩
      have heq : (![w₁, w₂] : Fin 2 → List Bool) = fun _ ↦ replicate n true := by
        ext i; fin_cases i <;> simp [hall_t1, hall_t2]
      rw [heq]
      exact IsCyclicallyEqualizable.of_isCyclicallyEqual _ (IsCyclicallyEqual.refl _)
    · have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        have : w₁ = [] := length_eq_zero_iff.mp (hn1.trans hn0)
        rw [this, count_nil] at hm
        omega
      have hm_le_n : m ≤ n := by have := count_true_add_count_false w₁; omega
      have h0_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
      let start0 : List Bool → ℕ → ℕ := fun w r ↦ by
        classical
        exact if hr : r ≤ w.count false ∧ 1 ≤ r then
          Nat.find (⟨w.length, le_rfl, by rw [take_length]; exact hr.1⟩ :
            ∃ d ≤ w.length, r ≤ (w.take d).count false)
        else 0
      have hstart0 : ∀ (w : List Bool) (hwm : w.count false = m) (r : ℕ)
          (hr1 : 1 ≤ r) (hrm : r ≤ m),
          1 ≤ start0 w r ∧ start0 w r ≤ w.length ∧
          (w.take (start0 w r)).count false = r ∧
          (w.take (start0 w r - 1)).count false = r - 1 ∧
          ∀ hlt : start0 w r - 1 < w.length, w[start0 w r - 1]'hlt = false := by
        intro w hwm r hr1 hrm
        have hcond : r ≤ w.count false ∧ 1 ≤ r := ⟨hwm ▸ hrm, hr1⟩
        classical
        have hex : ∃ d ≤ w.length, r ≤ (w.take d).count false :=
          ⟨w.length, le_rfl, by rw [take_length, hwm]; exact hrm⟩
        have hs_eq : start0 w r = Nat.find hex := by simp [start0, hcond]
        have hspec := Nat.find_spec hex
        have hs_le : start0 w r ≤ w.length := hs_eq ▸ hspec.1
        have hs_ge : r ≤ (w.take (start0 w r)).count false := hs_eq ▸ hspec.2
        have hs_pos : 1 ≤ start0 w r := by
          by_contra h0
          have hzero : start0 w r = 0 := by omega
          rw [hzero, take_zero, count_nil] at hs_ge
          omega
        have hs_pred : (w.take (start0 w r - 1)).count false < r := by
          have hlt : start0 w r - 1 < Nat.find hex := by omega
          have hnot := Nat.find_min hex hlt
          push Not at hnot
          exact hnot (by omega)
        have hsucc := count_false_take_succ (w := w) (j := start0 w r - 1) (by omega)
        rw [show start0 w r - 1 + 1 = start0 w r by omega] at hsucc
        have h_lt : start0 w r - 1 < w.length := by omega
        have hw_false : ∀ hlt : start0 w r - 1 < w.length, w[start0 w r - 1]'hlt = false := by
          intro hlt
          by_contra hnt
          have h0 : (if w[start0 w r - 1]'hlt = false then 1 else 0) = 0 := by simp [hnt]
          rw [h0, Nat.add_zero] at hsucc
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hw_false h_lt) h)] at hsucc
        exact ⟨hs_pos, hs_le, by omega, by omega, hw_false⟩
      let lFun : List Bool → ℤ → ℤ := fun w t ↦
        ((t - 1) / (m : ℤ)) * n + (start0 w (((t - 1) % (m : ℤ)).toNat + 1) : ℤ)
      have hl_prop : ∀ (w : List Bool) (hwl : w.length = n) (hwm : w.count false = m) (t : ℤ),
          cumFalse w m (lFun w t) = t ∧ cumFalse w m (lFun w t - 1) = t - 1 ∧
          lFun w (t + m) = lFun w t + n := by
        intro w hwl hwm t
        let q : ℤ := (t - 1) / (m : ℤ)
        let r0 : ℕ := ((t - 1) % (m : ℤ)).toNat
        have hr0_val : (r0 : ℤ) = (t - 1) % (m : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ h0_pos.ne')
        have hr0_lt : r0 < m :=
          Int.ofNat_lt.mp (by rw [hr0_val]; exact Int.emod_lt_of_pos _ h0_pos)
        let r : ℕ := r0 + 1
        have hdiv_t : t = q * m + r := by
          calc t = (t - 1) + 1 := by ring
            _ = (t - 1) % (m : ℤ) + (m : ℤ) * ((t - 1) / (m : ℤ)) + 1 := by
                rw [Int.emod_add_mul_ediv]
            _ = q * m + r := by
                dsimp [r, q]; rw [← hr0_val]; ring
        have hr1 : 1 ≤ r := by dsimp [r]; omega
        have hrm : r ≤ m := by dsimp [r]; omega
        obtain ⟨hs_pos, hs_le, hs_eq, hs_pred, _⟩ := hstart0 w hwm r hr1 hrm
        let d : ℕ := start0 w r
        change (w.take d).count false = r at hs_eq
        change (w.take (d - 1)).count false = r - 1 at hs_pred
        have h0n : (0 : ℤ) < n := Int.natCast_pos.mpr hn_pos
        have hw_ne : (w.length : ℤ) ≠ 0 := by rw [hwl]; exact h0n.ne'
        have hl_def : lFun w t = q * n + d := rfl
        have hcf_l : cumFalse w m (lFun w t) = t := by
          by_cases hd_eq : d = n
          · have hr_m : r = m := by
              rw [hd_eq, ← hwl, take_length, hwm] at hs_eq
              exact hs_eq.symm
            have hl_mul : lFun w t = (w.length : ℤ) * (q + 1) := by
              rw [hl_def, hd_eq, hwl]; ring
            simp only [cumFalse, hl_mul, Int.mul_ediv_cancel_left _ hw_ne,
              Int.mul_emod_right, Int.toNat_zero, take_zero, count_nil, Nat.cast_zero, Int.add_zero]
            rw [hdiv_t, hr_m]; ring
          · have hd_lt : d < w.length := by omega
            have hl_div : lFun w t / (w.length : ℤ) = q := by
              rw [hl_def, ← hwl]
              calc (q * (w.length : ℤ) + (d : ℤ)) / (w.length : ℤ)
                  = ((d : ℤ) + (w.length : ℤ) * q) / (w.length : ℤ) := by ring_nf
                _ = (d : ℤ) / (w.length : ℤ) + q := Int.add_mul_ediv_left _ _ hw_ne
                _ = q := by
                    rw [Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hd_lt)]
                    ring
            have hl_mod : lFun w t % (w.length : ℤ) = d := by
              rw [hl_def, ← hwl]
              calc (q * (w.length : ℤ) + (d : ℤ)) % (w.length : ℤ)
                  = ((d : ℤ) + (w.length : ℤ) * q) % (w.length : ℤ) := by ring_nf
                _ = (d : ℤ) % (w.length : ℤ) := Int.add_mul_emod_self_left _ _ _
                _ = d := Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hd_lt)
            simp only [cumFalse, hl_div, hl_mod, Int.toNat_natCast]
            rw [hs_eq, ← hdiv_t]
        have hcf_pred : cumFalse w m (lFun w t - 1) = t - 1 := by
          have hl1 : lFun w t - 1 = q * w.length + ((d - 1 : ℕ) : ℤ) := by
            rw [hl_def, hwl]; omega
          have hd1_lt : d - 1 < w.length := by omega
          have h1_div : (lFun w t - 1) / (w.length : ℤ) = q := by
            rw [hl1]
            calc (q * (w.length : ℤ) + ((d - 1 : ℕ) : ℤ)) / (w.length : ℤ)
                = (((d - 1 : ℕ) : ℤ) + (w.length : ℤ) * q) / (w.length : ℤ) := by ring_nf
              _ = ((d - 1 : ℕ) : ℤ) / (w.length : ℤ) + q := Int.add_mul_ediv_left _ _ hw_ne
              _ = q := by
                  rw [Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hd1_lt)]
                  ring
          have h1_mod : (lFun w t - 1) % (w.length : ℤ) = (d - 1 : ℕ) := by
            rw [hl1]
            calc (q * (w.length : ℤ) + ((d - 1 : ℕ) : ℤ)) % (w.length : ℤ)
                = (((d - 1 : ℕ) : ℤ) + (w.length : ℤ) * q) % (w.length : ℤ) := by ring_nf
              _ = ((d - 1 : ℕ) : ℤ) % (w.length : ℤ) := Int.add_mul_emod_self_left _ _ _
              _ = (d - 1 : ℕ) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hd1_lt)
          simp only [cumFalse, h1_div, h1_mod, Int.toNat_natCast]
          rw [hs_pred]
          have : 1 ≤ r := hr1
          push_cast [r] at hdiv_t ⊢
          omega
        have hl_per : lFun w (t + m) = lFun w t + n := by
          simp only [lFun]
          have h1 : t + m - 1 = (t - 1) + m := by ring
          rw [h1, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h0_pos.ne',
            Int.add_emod_right]
          ring
        exact ⟨hcf_l, hcf_pred, hl_per⟩
      let T : ℤ → ℤ := cumFalse w₁ m
      let U : ℤ → ℤ := cumFalse w₂ m
      let l1 : ℤ → ℤ := lFun w₁
      let r1 : ℤ → ℤ := fun t ↦ l1 (t + 1) - 1
      let A : ℤ → ℤ := fun t ↦ U (l1 t)
      let B : ℤ → ℤ := fun t ↦ U (r1 t)
      have hT_mono : ∀ {a b : ℤ}, a ≤ b → T a ≤ T b := by
        intro a b hab
        lift (b - a) to ℕ using (by omega) with k hk
        have hb : b = a + k := by omega
        rw [hb]; clear hk hab hb
        induction k with
        | zero => simp
        | succ k ihk =>
          have hs : a + (k + 1 : ℕ) = a + k + 1 := by push_cast; ring
          rw [hs]
          have hstep := cumFalse_succ w₁ hn_pos hm (a + k)
          change T (a + k + 1) - T (a + k) = _ at hstep
          split_ifs at hstep <;> omega
      have hl1_lt : ∀ t, l1 t < l1 (t + 1) := fun t ↦ by
        have h1 := (hl_prop w₁ hn1 hm t).1
        have h2 := (hl_prop w₁ hn1 hm (t + 1)).1
        by_contra hge
        have hle := hT_mono (by omega : l1 (t + 1) ≤ l1 t)
        change T (l1 t) = t at h1
        change T (l1 (t + 1)) = t + 1 at h2
        omega
      have hU_mono : ∀ {a b : ℤ}, a ≤ b → U a ≤ U b := by
        intro a b hab
        lift (b - a) to ℕ using (by omega) with k hk
        have hb : b = a + k := by omega
        rw [hb]; clear hk hab hb
        induction k with
        | zero => simp
        | succ k ihk =>
          have hs : a + (k + 1 : ℕ) = a + k + 1 := by push_cast; ring
          rw [hs]
          have hstep := cumFalse_succ w₂ (by omega) hm2 (a + k)
          change U (a + k + 1) - U (a + k) = _ at hstep
          split_ifs at hstep <;> omega
      have hper_U : ∀ t, U (t + n) = U t + m := fun t ↦ by
        change cumFalse w₂ m (t + n) = cumFalse w₂ m t + m
        rw [← hn2]
        exact cumFalse_add_len w₂ (by omega) m t
      have hper_AB : CyclicEq.IsPeriodicIntervalSeq m A B := by
        rw [CyclicEq.isPeriodicIntervalSeq_iff]
        refine ⟨hm_pos, fun t ↦ hU_mono (by dsimp [r1]; have := hl1_lt t; omega), fun t ↦ ?_,
          fun t ↦ ?_, fun t ↦ ?_⟩
        · have h1 : l1 (t + 1) = r1 t + 1 := by simp [r1]
          have hstep := cumFalse_succ w₂ (by omega) hm2 (r1 t)
          simp only [A, B, h1]
          change U (r1 t + 1) - U (r1 t) = _ at hstep
          split_ifs at hstep <;> [right; left] <;> omega
        · dsimp [A, l1]
          rw [(hl_prop w₁ hn1 hm t).2.2]
          exact hper_U (lFun w₁ t)
        · dsimp [B, r1, l1]
          have h1 : lFun w₁ (t + m + 1) - 1 = (lFun w₁ (t + 1) - 1) + n := by
            have := (hl_prop w₁ hn1 hm (t + 1)).2.2
            have h2 : t + m + 1 = t + 1 + m := by ring
            rw [h2, this]; ring
          rw [h1]
          exact hper_U (lFun w₁ (t + 1) - 1)
      obtain ⟨s, hs_sc⟩ := CyclicEq.periodic_exists_shift_stronglyConnected hm_pos hper_AB
      have h0n : (0 : ℤ) < n := Int.natCast_pos.mpr hn_pos
      let src : Fin n → Fin m := fun j ↦ ⟨((T (j.val + 1)) % (m : ℤ)).toNat, Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0_pos.ne')]; exact Int.emod_lt_of_pos _ h0_pos)⟩
      let tgt : Fin n → Fin m := fun j ↦
        ⟨((U (j.val + 1) - s.val) % (m : ℤ)).toNat, Int.ofNat_lt.mp (by
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0_pos.ne')]
          exact Int.emod_lt_of_pos _ h0_pos)⟩
      have hsc_edges : ∀ u v : Fin m,
          Relation.TransGen (fun a b ↦ ∃ e : Fin n, src e = a ∧ tgt e = b) u v := by
        intro u v
        refine Relation.TransGen.mono (fun a b hab ↦ ?_) u v (hs_sc u v)
        rcases CyclicEq.intervalEdge_iff.mp hab with ⟨k, hka, hkb, hmod⟩
        have hU_surj : ∃ j : ℤ, l1 a.val ≤ j ∧ j ≤ r1 a.val ∧ U j = k := by
          have ha_lt : l1 a.val ≤ r1 a.val := by dsimp [r1]; have := hl1_lt a.val; omega
          have hcont : ∀ (x y : ℤ), x ≤ y → ∀ z, U x ≤ z → z ≤ U y →
              ∃ j, x ≤ j ∧ j ≤ y ∧ U j = z := by
            intro x y hxy
            lift (y - x) to ℕ using (by omega) with d hd
            have hy : y = x + d := by omega
            rw [hy]; clear hd hxy hy
            induction d with
            | zero =>
              intro z hz1 hz2
              have hz1' : U x ≤ z := by simpa using hz1
              have hz2' : z ≤ U x := by simpa using hz2
              exact ⟨x, le_rfl, by simp, by omega⟩
            | succ d ihd =>
              intro z hz1 hz2
              have hs : x + ((d + 1 : ℕ) : ℤ) = x + (d : ℤ) + 1 := by push_cast; ring
              rw [hs] at hz2 ⊢
              by_cases hz : z ≤ U (x + d)
              · obtain ⟨j, hj1, hj2, hjeq⟩ := ihd z hz1 hz
                exact ⟨j, hj1, by omega, hjeq⟩
              · have hstep := cumFalse_succ w₂ (by omega) hm2 (x + d)
                change U (x + d + 1) - U (x + d) = _ at hstep
                have hzeq : z = U (x + d + 1) := by split_ifs at hstep <;> omega
                exact ⟨x + d + 1, by omega, le_rfl, hzeq.symm⟩
          exact hcont (l1 a.val) (r1 a.val) ha_lt k hka hkb
        rcases hU_surj with ⟨j, hj1, hj2, hjU⟩
        have hTj : T j = a.val := by
          have h1 := (hl_prop w₁ hn1 hm a.val).1
          have h2 := (hl_prop w₁ hn1 hm (a.val + 1)).2.1
          have hle1 := hT_mono hj1
          have hle2 := hT_mono hj2
          change T (l1 a.val) = a.val at h1
          change T (l1 (a.val + 1) - 1) = a.val + 1 - 1 at h2
          have hr1_eq : r1 a.val = l1 (a.val + 1) - 1 := rfl
          rw [hr1_eq] at hle2
          omega
        let eℤ : ℤ := (j - 1) % (n : ℤ)
        have he_nn : 0 ≤ eℤ := Int.emod_nonneg _ h0n.ne'
        have he_lt : eℤ < n := Int.emod_lt_of_pos _ h0n
        let e : Fin n :=
          ⟨eℤ.toNat, Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg he_nn]; exact he_lt)⟩
        have he_val : (e.val : ℤ) + 1 = j - (n : ℤ) * ((j - 1) / n) := by
          have hdiv := Int.emod_add_mul_ediv (j - 1) n
          have he1 : (e.val : ℤ) = eℤ := Int.toNat_of_nonneg he_nn
          omega
        refine ⟨e, ?_, ?_⟩
        · ext
          have hTe : T ((e.val : ℤ) + 1) = T j - (m : ℤ) * ((j - 1) / n) := by
            rw [he_val]
            exact periodic_step_sub_mul (cumFalse_add_len w₁ hn_pos m) ((j - 1) / n) j
          have hmod_e : T ((e.val : ℤ) + 1) % (m : ℤ) = a.val := by
            rw [hTe, hTj, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr a.isLt)]
          simp [src, hmod_e]
        · ext
          have hUe : U ((e.val : ℤ) + 1) = U j - (m : ℤ) * ((j - 1) / n) := by
            rw [he_val]
            exact periodic_step_sub_mul hper_U ((j - 1) / n) j
          have hmod_e : (U ((e.val : ℤ) + 1) - (s.val : ℤ)) % (m : ℤ) = b.val := by
            rw [hUe, hjU]
            have hsub : k - (m : ℤ) * ((j - 1) / n) - s.val =
                (k - s.val) - (m : ℤ) * ((j - 1) / n) := by ring
            rw [hsub, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod, hmod]
          simp [tgt, hmod_e]
      obtain ⟨y, hy_pos, hy_bal⟩ :=
        CyclicEq.exists_pos_circulation_of_stronglyConnected src tgt hsc_edges
      let g : Fin n → ℕ := fun j ↦ y j - 1
      let u : Fin (n + 1) → List Bool := gapRep g true
      let v1 : Fin n → Bool := fun j ↦ w₁[j.val]'(by omega)
      let v2 : Fin n → Bool := fun j ↦ w₂[j.val]'(by omega)
      let w1' : List Bool := insertAtGaps u v1
      let w2' : List Bool := insertAtGaps u v2
      refine isCyclicallyEqualizable_iff.mpr
        ⟨![w1', w2'], isSimInsert_iff.mpr ⟨n, ![v1, v2], u, ?_, ?_, ?_⟩, ?_⟩
      · intro j c hc
        dsimp [u, gapRep] at hc
        cases j using Fin.cases with
        | zero => simp at hc
        | succ k => simp only [Fin.cons_succ, mem_replicate] at hc; exact hc.2
      · intro i; fin_cases i
        · exact ext_getElem (by simp [hn1]) fun j hj _ ↦ by simp [v1]
        · exact ext_getElem (by simp [hn2]) fun j hj _ ↦ by simp [v2]
      · intro i; fin_cases i <;> rfl
      · have hfind1 := hstart0 w₁ hm 1 le_rfl hm_pos
        have hr1_lt : start0 w₁ 1 - 1 < n := by omega
        let r_idx1 : Fin n := ⟨start0 w₁ 1 - 1, hr1_lt⟩
        have hr1_false : w₁[r_idx1.val] = false := hfind1.2.2.2.2 r_idx1.isLt
        let s2_r : ℕ := (1 + s.val - 1) % m + 1
        have hs2_le : s2_r ≤ m := by dsimp [s2_r]; have := Nat.mod_lt (1 + s.val - 1) hm_pos; omega
        have hfind2 := hstart0 w₂ hm2 s2_r (by omega) hs2_le
        have hr2_lt : start0 w₂ s2_r - 1 < n := by rw [← hn2]; omega
        let r_idx2 : Fin n := ⟨start0 w₂ s2_r - 1, hr2_lt⟩
        have hr2_false : w₂[r_idx2.val]'(by omega) = false := hfind2.2.2.2.2 (by omega)
        let g1_rot : Fin n → ℕ := fun j ↦ g ⟨(j.val + r_idx1.val) % n, Nat.mod_lt _ hn_pos⟩
        let w1_rot : List Bool := w₁.rotate r_idx1.val
        have hw1_rot_len : w1_rot.length = n := by simp [w1_rot, hn1]
        have hw1_rot_0 : w1_rot[0]'(by omega) = false := by
          simp only [w1_rot, getElem_rotate, Nat.zero_add, hn1, Nat.mod_eq_of_lt r_idx1.isLt]
          exact hr1_false
        have hv1_eq : (fun j : Fin n ↦ v1 ⟨(j.val + r_idx1.val) % n, Nat.mod_lt _ hn_pos⟩) =
            fun j : Fin n ↦ w1_rot[j.val]'(by omega) := by
          ext j; simp only [v1, w1_rot, getElem_rotate, hn1]
        have hw1_rot_cnt : w1_rot.count false = m :=
          ((IsRotated.symm ⟨r_idx1.val, rfl⟩).perm.count_eq false).trans hm
        let g2_rot : Fin n → ℕ := fun j ↦ g ⟨(j.val + r_idx2.val) % n, Nat.mod_lt _ hn_pos⟩
        let w2_rot : List Bool := w₂.rotate r_idx2.val
        have hw2_rot_len : w2_rot.length = n := by simp [w2_rot, hn2]
        have hw2_rot_0 : w2_rot[0]'(by omega) = false := by
          simp only [w2_rot, getElem_rotate, Nat.zero_add, hn2, Nat.mod_eq_of_lt r_idx2.isLt]
          exact hr2_false
        have hv2_eq : (fun j : Fin n ↦ v2 ⟨(j.val + r_idx2.val) % n, Nat.mod_lt _ hn_pos⟩) =
            fun j : Fin n ↦ w2_rot[j.val]'(by omega) := by
          ext j; simp only [v2, w2_rot, getElem_rotate, hn2]
        have hw2_rot_cnt : w2_rot.count false = m :=
          ((IsRotated.symm ⟨r_idx2.val, rfl⟩).perm.count_eq false).trans hm2
        have hrot1 := insertAtGaps_gapRep_rotate hn_pos v1 g true r_idx1
        have hrot2 := insertAtGaps_gapRep_rotate hn_pos v2 g true r_idx2
        rw [hv1_eq] at hrot1
        rw [hv2_eq] at hrot2
        have hfl1 :=
          insertAtGaps_bool_eq_flatten_of_head_false n w1_rot hw1_rot_len hn_pos hw1_rot_0 g1_rot
        have hfl2 :=
          insertAtGaps_bool_eq_flatten_of_head_false n w2_rot hw2_rot_len hn_pos hw2_rot_0 g2_rot
        have hcf_nat : ∀ (w : List Bool) (hwl : w.length = n) (hwm : w.count false = m)
            (k : ℕ), k ≤ n → cumFalse w m (k : ℤ) = ((w.take k).count false : ℤ) := by
          intro w hwl hwm k hk
          by_cases hkn : k = n
          · subst hkn
            have hkw : (w.length : ℤ) = n := by exact_mod_cast hwl
            rw [cumFalse, hkw, Int.ediv_self h0n.ne', Int.emod_self]
            simp only [Int.toNat_zero, take_zero, count_nil, Nat.cast_zero, Int.add_zero, one_mul]
            rw [← hwl, take_length, hwm]
          · have hlt : k < w.length := by omega
            have hdiv : (k : ℤ) / w.length = 0 :=
              Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
            have hmod : (k : ℤ) % w.length = k :=
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
            simp [cumFalse, hdiv, hmod]
        have hperm_eq : w1'.rotate (r_idx1.val +
            ∑ j : Fin n, if j.val < r_idx1.val then g j else 0) =
            w2'.rotate (r_idx2.val + ∑ j : Fin n, if j.val < r_idx2.val then g j else 0) := by
          change (insertAtGaps (gapRep g true) v1).rotate _ =
            (insertAtGaps (gapRep g true) v2).rotate _
          rw [hrot1, hrot2, hfl1, hfl2]
          have hcast_fl : ∀ m1 m2 (hm : m1 = m2) (f : Fin m1 → List Bool),
              (ofFn f).flatten = (ofFn (f ∘ Fin.cast hm.symm)).flatten := fun m1 m2 hm f ↦ by
            subst hm; rfl
          rw [hcast_fl (w1_rot.count false) m hw1_rot_cnt,
            hcast_fl (w2_rot.count false) m hw2_rot_cnt]
          congr 1
          refine congrArg ofFn (funext fun t ↦ ?_)
          simp only [Function.comp_apply, Fin.val_cast]
          congr 2
          have hblock_rot : ∀ (w : List Bool) (hwl : w.length = n) (hwm : w.count false = m)
              (r : Fin n) (hrf : w[r.val]'(by omega) = false) (j : Fin n),
              ((w.rotate r.val).take (j.val + 1)).count false - 1 =
                ((cumFalse w m (((j.val + r.val) % n : ℕ) + 1) - cumFalse w m (r.val + 1)) %
                  (m : ℤ)).toNat := by
            intro w hwl hwm r hrf j
            have hj2 : j.val < n := j.isLt
            have hr2 : r.val < n := r.isLt
            have hr_succ_cnt : (w.take (r.val + 1)).count false =
                (w.take r.val).count false + 1 := by
              rw [count_false_take_succ (by omega : r.val < w.length)]; simp [hrf]
            have hcf_r : cumFalse w m ((r.val : ℤ) + 1) =
                ((w.take (r.val + 1)).count false : ℤ) := by
              exact_mod_cast hcf_nat w hwl hwm (r.val + 1) hr2
            have hcf_k : cumFalse w m ((((j.val + r.val) % n : ℕ) : ℤ) + 1) =
                ((w.take ((j.val + r.val) % n + 1)).count false : ℤ) := by
              exact_mod_cast hcf_nat w hwl hwm ((j.val + r.val) % n + 1) (Nat.mod_lt _ hn_pos)
            have hrot_take : (w.rotate r.val).take (j.val + 1) =
                if j.val + 1 ≤ n - r.val then (w.drop r.val).take (j.val + 1)
                else w.drop r.val ++ w.take (j.val + 1 - (n - r.val)) := by
              rw [rotate_eq_drop_append_take (by omega : r.val ≤ w.length),
                take_append, length_drop, hwl]
              split_ifs with hle
              · have h0 : j.val + 1 - (n - r.val) = 0 := by omega
                simp [h0]
              · have h1 : (w.drop r.val).take (j.val + 1) = w.drop r.val :=
                  take_of_length_le (by rw [length_drop, hwl]; omega)
                have h2 : (w.take r.val).take (j.val + 1 - (n - r.val)) =
                    w.take (j.val + 1 - (n - r.val)) := by
                  rw [take_take, Nat.min_eq_left (by omega)]
                rw [h1, h2]
            have hdrop_cnt : (w.drop r.val).count false + (w.take r.val).count false = m := by
              have hsp := congrArg (List.count false) (take_append_drop r.val w)
              rw [count_append, Nat.add_comm, hwm] at hsp
              exact hsp
            rw [hrot_take, hcf_r, hcf_k]
            split_ifs with hle
            · have hmod_eq : (j.val + r.val) % n = j.val + r.val := Nat.mod_eq_of_lt (by omega)
              rw [hmod_eq, take_drop, show r.val + (j.val + 1) = j.val + r.val + 1 by omega]
              have hsp : w.take r.val ++ (w.take (j.val + r.val + 1)).drop r.val =
                  w.take (j.val + r.val + 1) := by
                have := take_append_drop r.val (w.take (j.val + r.val + 1))
                rwa [take_take, Nat.min_eq_left (by omega)] at this
              have hcnt_sp : ((w.take (j.val + r.val + 1)).drop r.val).count false +
                  (w.take r.val).count false = (w.take (j.val + r.val + 1)).count false := by
                have h := congrArg (List.count false) hsp
                rwa [count_append, Nat.add_comm] at h
              have hle_cnt : (w.take (r.val + 1)).count false ≤
                  (w.take (j.val + r.val + 1)).count false := by
                have htake_pre : w.take (r.val + 1) =
                    (w.take (j.val + r.val + 1)).take (r.val + 1) := by
                  rw [take_take, Nat.min_eq_left (by omega)]
                rw [htake_pre]
                exact (take_sublist _ _).count_le false
              have hbd : (w.take (j.val + r.val + 1)).count false ≤ m := by
                rw [← hwm]; exact (take_sublist _ _).count_le false
              have hdiff : ((w.take (j.val + r.val + 1)).count false : ℤ) -
                  ((w.take (r.val + 1)).count false : ℤ) =
                  ((((w.take (j.val + r.val + 1)).drop r.val).count false - 1 : ℕ) : ℤ) := by
                have : 1 ≤ ((w.take (j.val + r.val + 1)).drop r.val).count false := by omega
                omega
              rw [hdiff, Int.emod_eq_of_lt (Int.natCast_nonneg _)
                (Int.ofNat_lt.mpr (by omega)), Int.toNat_natCast]
            · have hmod_eq : (j.val + r.val) % n = j.val + r.val - n := by
                conv_lhs => rw [show j.val + r.val = (j.val + r.val - n) + n by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hk_le : j.val + 1 - (n - r.val) ≤ r.val := by omega
              have hcnt_le : (w.take (j.val + 1 - (n - r.val))).count false ≤
                  (w.take r.val).count false := by
                rw [show w.take (j.val + 1 - (n - r.val)) =
                    (w.take r.val).take (j.val + 1 - (n - r.val)) by
                  rw [take_take, Nat.min_eq_left hk_le]]
                exact (take_sublist _ _).count_le false
              rw [hmod_eq, show j.val + r.val - n + 1 =
                  j.val + 1 - (n - r.val) by omega, count_append]
              have hval_pos : 1 ≤ (w.drop r.val).count false := by
                have hle_drop : (w.take (r.val + 1)).count false ≤ m := by
                  rw [← hwm]; exact (take_sublist _ _).count_le false
                omega
              have hdiff : ((w.take (j.val + 1 - (n - r.val))).count false : ℤ) -
                  ((w.take (r.val + 1)).count false : ℤ) =
                  (((w.drop r.val).count false +
                    (w.take (j.val + 1 - (n - r.val))).count false - 1 : ℕ) : ℤ) - m := by
                omega
              rw [hdiff, Int.sub_emod_right, Int.emod_eq_of_lt (Int.natCast_nonneg _)
                (Int.ofNat_lt.mpr (by omega)), Int.toNat_natCast]
          let rotEquiv : Fin n → Fin n ≃ Fin n := fun r ↦
            { toFun := fun j ↦ ⟨(j.val + r.val) % n, Nat.mod_lt _ hn_pos⟩
              invFun := fun k ↦ ⟨(k.val + (n - r.val)) % n, Nat.mod_lt _ hn_pos⟩
              left_inv := fun j ↦ by
                have hj2 := j.isLt; have hr2 := r.isLt
                ext; simp only []
                by_cases hlt : j.val + r.val < n
                · rw [Nat.mod_eq_of_lt hlt, show j.val + r.val + (n - r.val) = j.val + n by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
                · have hm1 : (j.val + r.val) % n = j.val + r.val - n := by
                    conv_lhs => rw [show j.val + r.val = (j.val + r.val - n) + n by omega]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hm1, show j.val + r.val - n + (n - r.val) =
                      j.val by omega, Nat.mod_eq_of_lt hj2]
              right_inv := fun k ↦ by
                have hk2 := k.isLt; have hr2 := r.isLt
                ext; simp only []
                by_cases hlt : k.val < r.val
                · rw [Nat.mod_eq_of_lt (by omega : k.val + (n - r.val) < n),
                    show k.val + (n - r.val) + r.val = k.val + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hk2]
                · have hm1 : (k.val + (n - r.val)) % n = k.val - r.val := by
                    conv_lhs => rw [show k.val + (n - r.val) = (k.val - r.val) + n by omega]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hm1, show k.val - r.val + r.val = k.val by omega, Nat.mod_eq_of_lt hk2] }
          let t' : Fin m := ⟨(t.val + 1) % m, Nat.mod_lt _ hm_pos⟩
          have hT_r1 : T (r_idx1.val + 1) = 1 := by
            have hcf1 := hcf_nat w₁ hn1 hm (r_idx1.val + 1) r_idx1.isLt
            have h1_pos := hfind1.1
            have htk := hfind1.2.2.1
            rw [show start0 w₁ 1 = r_idx1.val + 1 by dsimp [r_idx1]; omega] at htk
            dsimp [T]
            have hcf1' : cumFalse w₁ m ((r_idx1.val : ℤ) + 1) =
                ((w₁.take (r_idx1.val + 1)).count false : ℤ) := by exact_mod_cast hcf1
            rw [hcf1', htk]
            rfl
          have hU_r2 : U (r_idx2.val + 1) = s2_r := by
            have hcf2 := hcf_nat w₂ hn2 hm2 (r_idx2.val + 1) r_idx2.isLt
            have h2_pos := hfind2.1
            have htk := hfind2.2.2.1
            rw [show start0 w₂ s2_r = r_idx2.val + 1 by dsimp [r_idx2]; omega] at htk
            dsimp [U]
            have hcf2' : cumFalse w₂ m ((r_idx2.val : ℤ) + 1) =
                ((w₂.take (r_idx2.val + 1)).count false : ℤ) := by exact_mod_cast hcf2
            rw [hcf2', htk]
          have hLHS_sum : (∑ j : Fin n, if (w1_rot.take (j.val + 1)).count false - 1 = t.val
              then g1_rot j + 1 else 0) = ∑ k : Fin n, if src k = t' then y k else 0 := by
            have hrew : (∑ j : Fin n, if (w1_rot.take (j.val + 1)).count false - 1 = t.val
                then g1_rot j + 1 else 0) =
                ∑ j : Fin n, (fun k : Fin n ↦
                  if ((T (k.val + 1) - T (r_idx1.val + 1)) % (m : ℤ)).toNat = t.val
                  then y k else 0) (rotEquiv r_idx1 j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hblock_rot w₁ hn1 hm r_idx1 hr1_false j]
              have hyg : g1_rot j + 1 = y (rotEquiv r_idx1 j) := by
                dsimp [g1_rot, g, rotEquiv]
                exact Nat.sub_add_cancel (hy_pos _)
              rw [hyg]
              rfl
            have hcomp := Fintype.sum_equiv (rotEquiv r_idx1)
              (fun j : Fin n ↦ (fun k : Fin n ↦
                if ((T (k.val + 1) - T (r_idx1.val + 1)) % (m : ℤ)).toNat = t.val
                then y k else 0) (rotEquiv r_idx1 j))
              (fun k : Fin n ↦
                if ((T (k.val + 1) - T (r_idx1.val + 1)) % (m : ℤ)).toNat = t.val
                then y k else 0)
              (fun _ ↦ rfl)
            rw [hrew, hcomp]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hiff : ((T (k.val + 1) - T (r_idx1.val + 1)) % (m : ℤ)).toNat = t.val ↔
                src k = t' := by
              rw [hT_r1]
              have hnn : 0 ≤ (T (k.val + 1) - 1) % (m : ℤ) := Int.emod_nonneg _ h0_pos.ne'
              have hsrc_nn : 0 ≤ (T (k.val + 1)) % (m : ℤ) := Int.emod_nonneg _ h0_pos.ne'
              have ht_mod : (t.val : ℤ) % (m : ℤ) = t.val :=
                Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr t.isLt)
              have ht'_mod : (t'.val : ℤ) = ((t.val : ℤ) + 1) % (m : ℤ) := by
                simp only [t']; push_cast; rfl
              constructor
              · intro h
                ext
                have h1 : (T (k.val + 1) - 1) % (m : ℤ) = (t.val : ℤ) % (m : ℤ) := by
                  have := congrArg (fun z : ℕ ↦ (z : ℤ)) h
                  rwa [Int.toNat_of_nonneg hnn, ← ht_mod] at this
                have h0 : (T (k.val + 1) - ((t.val : ℤ) + 1)) % (m : ℤ) = 0 := by
                  rw [show T (k.val + 1) - ((t.val : ℤ) + 1) = (T (k.val + 1) - 1) - t.val by ring]
                  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1
                have h2 : T (k.val + 1) % (m : ℤ) = ((t.val : ℤ) + 1) % (m : ℤ) :=
                  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0
                simp only [src]
                exact Nat.cast_inj.mp (by rw [Int.toNat_of_nonneg hsrc_nn, h2, ← ht'_mod])
              · intro h
                have hv : ((src k).val : ℤ) = (t'.val : ℤ) :=
                    congrArg (fun x : Fin m ↦ (x.val : ℤ)) h
                simp only [src] at hv
                rw [Int.toNat_of_nonneg hsrc_nn, ht'_mod] at hv
                have h0 : (T (k.val + 1) - 1 - (t.val : ℤ)) % (m : ℤ) = 0 := by
                  rw [show T (k.val + 1) - 1 - (t.val : ℤ) =
                      T (k.val + 1) - ((t.val : ℤ) + 1) by ring]
                  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hv
                have hsub : (T (k.val + 1) - 1) % (m : ℤ) = t.val := by
                  rw [← ht_mod]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0
                exact Nat.cast_inj.mp (by rw [Int.toNat_of_nonneg hnn, hsub])
            simp [hiff]
          have hRHS_sum : (∑ j : Fin n, if (w2_rot.take (j.val + 1)).count false - 1 = t.val
              then g2_rot j + 1 else 0) = ∑ k : Fin n, if tgt k = t' then y k else 0 := by
            have hrew : (∑ j : Fin n, if (w2_rot.take (j.val + 1)).count false - 1 = t.val
                then g2_rot j + 1 else 0) =
                ∑ j : Fin n, (fun k : Fin n ↦
                  if ((U (k.val + 1) - U (r_idx2.val + 1)) % (m : ℤ)).toNat = t.val
                  then y k else 0) (rotEquiv r_idx2 j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hblock_rot w₂ hn2 hm2 r_idx2 hr2_false j]
              have hyg : g2_rot j + 1 = y (rotEquiv r_idx2 j) := by
                dsimp [g2_rot, g, rotEquiv]
                exact Nat.sub_add_cancel (hy_pos _)
              rw [hyg]
              rfl
            have hcomp := Fintype.sum_equiv (rotEquiv r_idx2)
              (fun j : Fin n ↦ (fun k : Fin n ↦
                if ((U (k.val + 1) - U (r_idx2.val + 1)) % (m : ℤ)).toNat = t.val
                then y k else 0) (rotEquiv r_idx2 j))
              (fun k : Fin n ↦
                if ((U (k.val + 1) - U (r_idx2.val + 1)) % (m : ℤ)).toNat = t.val
                then y k else 0)
              (fun _ ↦ rfl)
            rw [hrew, hcomp]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hs2_mod : (s2_r : ℤ) % (m : ℤ) = (1 + (s.val : ℤ)) % (m : ℤ) := by
              have h1 : (s2_r : ℤ) = ((1 + s.val - 1) % m : ℕ) + 1 := by simp [s2_r]
              have h2 : (((1 + s.val - 1) % m : ℕ) : ℤ) = (s.val : ℤ) % (m : ℤ) := by
                have : 1 + s.val - 1 = s.val := by omega
                rw [this]; push_cast; rfl
              rw [h1, h2, Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_comm (s.val : ℤ) 1]
            have hs2_sub0 : ((s2_r : ℤ) - (1 + (s.val : ℤ))) % (m : ℤ) = 0 :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hs2_mod
            have hiff : ((U (k.val + 1) - U (r_idx2.val + 1)) % (m : ℤ)).toNat = t.val ↔
                tgt k = t' := by
              rw [hU_r2]
              have hnn : 0 ≤ (U (k.val + 1) - (s2_r : ℤ)) % (m : ℤ) := Int.emod_nonneg _ h0_pos.ne'
              have htgt_nn : 0 ≤ (U (k.val + 1) - (s.val : ℤ)) % (m : ℤ) :=
                Int.emod_nonneg _ h0_pos.ne'
              have ht_mod : (t.val : ℤ) % (m : ℤ) = t.val :=
                Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr t.isLt)
              have ht'_mod : (t'.val : ℤ) = ((t.val : ℤ) + 1) % (m : ℤ) := by
                simp only [t']; push_cast; rfl
              constructor
              · intro h
                ext
                have h1 : (U (k.val + 1) - (s2_r : ℤ)) % (m : ℤ) = (t.val : ℤ) % (m : ℤ) := by
                  have := congrArg (fun z : ℕ ↦ (z : ℤ)) h
                  rwa [Int.toNat_of_nonneg hnn, ← ht_mod] at this
                have h0_a : (U (k.val + 1) - (s2_r : ℤ) - t.val) % (m : ℤ) = 0 :=
                  Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1
                have h0_b : ((U (k.val + 1) - (s.val : ℤ)) - ((t.val : ℤ) + 1)) % (m : ℤ) = 0 := by
                  rw [show (U (k.val + 1) - (s.val : ℤ)) - ((t.val : ℤ) + 1) =
                      (U (k.val + 1) - (s2_r : ℤ) - t.val) + ((s2_r : ℤ) - (1 +
                          (s.val : ℤ))) by ring,
                    Int.add_emod, h0_a, hs2_sub0, Int.add_zero, Int.zero_emod]
                have h2 : (U (k.val + 1) - (s.val : ℤ)) % (m : ℤ) = ((t.val : ℤ) + 1) % (m : ℤ) :=
                  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0_b
                simp only [tgt]
                exact Nat.cast_inj.mp (by rw [Int.toNat_of_nonneg htgt_nn, h2, ← ht'_mod])
              · intro h
                have hv : ((tgt k).val : ℤ) = (t'.val : ℤ) :=
                    congrArg (fun x : Fin m ↦ (x.val : ℤ)) h
                simp only [tgt] at hv
                rw [Int.toNat_of_nonneg htgt_nn, ht'_mod] at hv
                have h0_b : ((U (k.val + 1) - (s.val : ℤ)) - ((t.val : ℤ) + 1)) % (m : ℤ) = 0 :=
                  Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hv
                have h0_a : (U (k.val + 1) - (s2_r : ℤ) - t.val) % (m : ℤ) = 0 := by
                  rw [show U (k.val + 1) - (s2_r : ℤ) - t.val =
                      ((U (k.val + 1) - (s.val : ℤ)) - ((t.val : ℤ) + 1)) -
                        ((s2_r : ℤ) - (1 + (s.val : ℤ))) by ring,
                    Int.sub_emod, h0_b, hs2_sub0, Int.sub_zero, Int.zero_emod]
                have hsub : (U (k.val + 1) - (s2_r : ℤ)) % (m : ℤ) = t.val := by
                  rw [← ht_mod]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0_a
                exact Nat.cast_inj.mp (by rw [Int.toNat_of_nonneg hnn, hsub])
            simp [hiff]
          rw [hLHS_sum, hRHS_sum, hy_bal t']
        have hrot_12 : w1' ~r w2' := by
          have h1 : w1' ~r
              w1'.rotate (r_idx1.val + ∑ j : Fin n, if j.val < r_idx1.val then g j else 0) :=
            ⟨_, rfl⟩
          have h2 : w2'.rotate (r_idx2.val + ∑ j : Fin n, if j.val < r_idx2.val then g j else 0) ~r
              w2' :=
            IsRotated.symm ⟨_, rfl⟩
          exact h1.trans (hperm_eq ▸ h2)
        rw [isCyclicallyEqual_iff]
        intro i j
        fin_cases i <;> fin_cases j
        · exact IsRotated.refl w1'
        · exact hrot_12
        · exact hrot_12.symm
        · exact IsRotated.refl w2'

/-- Characterization of `{true}`-cyclic equalizability for two binary words without a pre-existing
length equality assumption. -/
theorem two_binary_words_isCyclicallyEqualizable_iff' (w₁ w₂ : List Bool) :
    IsCyclicallyEqualizable ({true} : Set Bool) ![w₁, w₂] ↔
      w₁.length = w₂.length ∧ countTrue w₁ = countTrue w₂ := by
  constructor
  · intro h
    have hlen : w₁.length = w₂.length := by
      rcases isCyclicallyEqualizable_iff.mp h with ⟨_, hsim, _⟩
      exact hsim.length_eq_left 0 1
    exact ⟨hlen, (two_binary_words_isCyclicallyEqualizable_iff hlen).mp h⟩
  · rintro ⟨hlen, hct⟩
    exact (two_binary_words_isCyclicallyEqualizable_iff hlen).mpr hct

end BinaryWords

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-trivial positive witness: `[true, false, true, false, false, false]` and
`[false, true, false, false, true, false]` have equal length (`6`) and equal `true`-count (`2`),
are not already cyclically equal, and become cyclically equal after simultaneous `{true}`-insertion
at gaps `3` and `5`. -/
theorem witness_binary_cyclic_equalizable :
    IsCyclicallyEqualizable ({true} : Set Bool)
      ![[true, false, true, false, false, false], [false, true, false, false, true, false]] := by
  rw [two_binary_words_isCyclicallyEqualizable_iff (by decide)]
  decide

/-- Concrete negative witness showing the `countTrue` hypothesis is sharp:
`[true, false, false]` and `[true, true, false]` have equal length `3` but unequal `true`-count,
so they are not `{true}`-cyclically equalizable. -/
theorem witness_binary_not_cyclic_equalizable :
    ¬ IsCyclicallyEqualizable ({true} : Set Bool)
      ![[true, false, false], [true, true, false]] := by
  rw [two_binary_words_isCyclicallyEqualizable_iff (by decide)]
  decide

end Witnesses

end List
