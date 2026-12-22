module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Combinatorics.Young.KnuthCorrespondence
public import TauCeti.Combinatorics.Young.RobinsonSchensted

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# Matrix Two-Line Arrays and RSK Transpose Symmetry

This module connects `p × q` nonnegative integer matrices `Matrix (Fin p) (Fin q) ℕ` to Knuth's
two-line lexicographic arrays and the Robinson--Schensted--Knuth correspondence
`TauCeti.robinsonSchenstedKnuth`, and proves Knuth's matrix-transpose symmetry theorem.

Given `B : Matrix (Fin p) (Fin q) ℕ`, `Matrix.toTwoLineArray B` lists each coordinate pair
`(i.1, j.1)` with multiplicity `B i j` in lexicographic order (`i = 0, …, p - 1`,
`j = 0, …, q - 1`). Together with `Matrix.ofTwoLineArray`, this establishes a canonical equivalence
`Matrix.toTwoLineArrayEquiv p q` between `Matrix (Fin p) (Fin q) ℕ` and bounded `Prod.Lex`-sorted
two-line arrays. Vertically stacking an `r`-tuple of `p × q` matrices `A : Fin r → Matrix (Fin p)
(Fin q) ℕ` from `A (r - 1)` at the top down to `A 0` at the bottom via `Matrix.revColStack`
concatenates the bottom words `(A b.rev).toTwoLineArray.map Prod.snd`.

For any two-line array `ws : List (α × β)` whose coordinate-swapped rearrangement `ws'` is also
`Prod.Lex`-sorted, standardizing the bottom word via stable tuple sorting (`Tuple.sort`) reduces
both the insertion tableau and the recording tableau of `ws` to word-level Robinson--Schensted
insertion of mutually inverse permutations, where Schützenberger--Fomin symmetry
(`Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some` / `Equiv.Perm.rsk_inv`) swaps the two
tableaux (`List.robinsonSchenstedKnuth_eq_swap_of_perm_map_swap`). Specializing to `B` and `Bᵀ`
gives `Matrix.robinsonSchenstedKnuth_transpose`, and composing `Matrix.toTwoLineArrayEquiv` with
`TauCeti.robinsonSchenstedKnuthEquiv` gives the bounded row-tableau bijection `Matrix.rskRowsEquiv`.

## Main declarations

- `List.robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst`: the insertion tableau of a list of
  pairs equals the insertion tableau of its bottom word under `TauCeti.robinsonSchensted`.
- `List.robinsonSchenstedKnuth_eq_swap_of_perm_map_swap`: general RSK symmetry for `Prod.Lex`
  two-line arrays related by coordinate swapping.
- `Matrix.toTwoLineArray`, `Matrix.ofTwoLineArray`, `Matrix.toTwoLineArrayEquiv`: the two-line
  lexicographic array of a `p × q` nonnegative integer matrix, its inverse constructor, and the
  canonical equivalence onto bounded `Prod.Lex`-sorted lists of pairs, with count, row-sum,
  column-sum, and total-weight identities (`Matrix.count_toTwoLineArray`,
  `Matrix.count_toTwoLineArray_fin`, `Matrix.count_map_fst_toTwoLineArray`,
  `Matrix.count_map_snd_toTwoLineArray`, `Matrix.length_toTwoLineArray`).
- `Matrix.revColStack`, `Matrix.map_snd_toTwoLineArray_revColStack`: vertical block stacking
  placing `A (r - 1)` on top down to `A 0` at the bottom and its bottom-word concatenation formula.
- `Matrix.robinsonSchenstedKnuth_transpose`: Knuth's matrix-transpose symmetry theorem
  `robinsonSchenstedKnuth (Bᵀ).toTwoLineArray = (robinsonSchenstedKnuth B.toTwoLineArray).swap`.
- `Matrix.rskRowsEquiv`: canonical bijection between `Matrix (Fin p) (Fin q) ℕ` and pairs of
  same-shape semistandard row tableaux with entries strictly below `q` and `p`.
- `Matrix.robinsonSchenstedKnuth_oneTwoZeroOne`: concrete non-symmetric `2 × 2` matrix witness
  `B = Matrix.of ![![1, 2], ![0, 1]]` (`B ≠ Bᵀ`) verifying RSK transpose symmetry.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 4.1.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Sections 7.11 and 7.13.
* Ernesto Vallejo, Pedro David Sánchez Salazar, *On the computation of Kronecker coefficients I:
  column-row polytopes*, arXiv:2510.16278 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace List

open TauCeti

section Standardization

variable {α β : Type*}

/-- The insertion tableau of a list of pairs under `TauCeti.robinsonSchenstedKnuth` coincides with
the insertion tableau of its bottom word `ws.map Prod.snd` under `TauCeti.robinsonSchensted`. -/
theorem robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst [LinearOrder β] (ws : List (α × β)) :
    (robinsonSchenstedKnuth ws).1 = (robinsonSchensted (ws.map Prod.snd)).1 := by
  induction ws using List.reverseRecOn with
  | nil => simp
  | append_singleton ws w ih => simp [ih]

private lemma map_map_appendToRow {γ : Type*} (g : α → γ) (a : α) (k : ℕ) (rows : List (List α)) :
    (appendToRow a k rows).map (List.map g) = appendToRow (g a) k (rows.map (List.map g)) := by
  induction rows generalizing k with
  | nil => simp
  | cons row rows ih => cases k <;> simp [ih]

private lemma take_ofFn_succ {γ : Type*} {N : ℕ} (f : Fin N → γ) {k : ℕ} (hk : k + 1 ≤ N) :
    (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk),
    List.getElem_ofFn, Option.toList_some]

private lemma map_snd_take_ofFn {γ δ : Type*} {N : ℕ} (a : Fin N → γ) (b : Fin N → δ) (k : ℕ) :
    ((List.ofFn fun t ↦ (a t, b t)).take k).map Prod.snd = (List.ofFn b).take k := by
  rw [List.map_take, List.map_ofFn]
  rfl

private lemma rowBump_lt_iff_of_monotone [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : Monotone f) {x w : α} (hw : f w = f x → w < x) :
    x < w ↔ f x < f w :=
  ⟨fun hxw ↦ lt_of_le_of_ne (hf hxw.le) fun heq ↦ lt_asymm hxw (hw heq.symm),
    fun hfxw ↦ lt_of_not_ge fun hwx ↦ not_le_of_gt hfxw (hf hwx)⟩

private lemma rowBump_map_of_monotone [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : Monotone f) (x : α) (row : List α) (hx : ∀ z ∈ row, f z = f x → z < x) :
    (rowBump x row).1.map f = (rowBump (f x) (row.map f)).1 ∧
      (rowBump x row).2.map f = (rowBump (f x) (row.map f)).2 := by
  induction row with
  | nil => simp
  | cons w ws ih =>
    have hlt := rowBump_lt_iff_of_monotone hf (hx w mem_cons_self)
    by_cases hxw : x < w
    · simp [rowBump_cons_of_lt ws hxw, rowBump_cons_of_lt (ws.map f) (hlt.mp hxw)]
    · obtain ⟨ih1, ih2⟩ := ih fun z hz ↦ hx z (mem_cons_of_mem w hz)
      simp [rowBump_cons_of_le ws (not_lt.mp hxw),
        rowBump_cons_of_le (ws.map f) (not_lt.mp (mt hlt.mpr hxw)), ih1, ih2]

/-- Row-tableau invariant for standardization along `f`: strictly increasing rows and `b < a`
whenever `a` lies in an upper row, `b` in a lower row, and `f b = f a`. -/
private def IsStandardFor [LinearOrder α] (f : α → β) (T : List (List α)) : Prop :=
  (∀ r ∈ T, r.SortedLT) ∧ T.Pairwise fun u l ↦ ∀ a ∈ u, ∀ b ∈ l, f b = f a → b < a

private lemma rowInsert_map_and_isStandardFor [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : Monotone f) {T : List (List α)} (hT : IsStandardFor f T) {x : α}
    (hx : ∀ z ∈ T.flatten, f z = f x → z < x) :
    (rowInsert x T).map (List.map f) = rowInsert (f x) (T.map (List.map f)) ∧
      rowInsertIndex x T = rowInsertIndex (f x) (T.map (List.map f)) ∧
      IsStandardFor f (rowInsert x T) := by
  induction T generalizing x with
  | nil =>
    rw [rowInsert_nil, rowInsertIndex_nil, map_nil, rowInsert_nil, rowInsertIndex_nil,
      map_cons, map_cons, map_nil]
    refine ⟨rfl, rfl, ⟨fun r hr ↦ ?_, pairwise_singleton _ _⟩⟩
    obtain rfl : r = [x] := mem_singleton.mp hr
    exact sortedLT_iff_pairwise.mpr (pairwise_singleton _ x)
  | cons row rows ih =>
    obtain ⟨hsort, hpair⟩ := hT
    have hrow : row.SortedLT := hsort row mem_cons_self
    have hrows_sort : ∀ r ∈ rows, r.SortedLT := fun r hr ↦ hsort r (mem_cons_of_mem row hr)
    obtain ⟨hhead, hrows_pair⟩ := pairwise_cons.mp hpair
    have hx_row : ∀ z ∈ row, f z = f x → z < x :=
      fun z hz ↦ hx z (mem_flatten.mpr ⟨row, mem_cons_self, hz⟩)
    have hx_rows : ∀ z ∈ rows.flatten, f z = f x → z < x := fun z hz ↦ by
      obtain ⟨r, hr, hzr⟩ := mem_flatten.mp hz
      exact hx z (mem_flatten.mpr ⟨r, mem_cons_of_mem row hr, hzr⟩)
    obtain ⟨hb1, hb2⟩ := rowBump_map_of_monotone hf x row hx_row
    have hb_sort : (rowBump x row).1.SortedLT :=
      sortedLT_rowBump x hrow fun hmem ↦ lt_irrefl x (hx_row x hmem rfl)
    cases hb : (rowBump x row).2 with
    | none =>
      have hbf : (rowBump (f x) (row.map f)).2 = none := by simpa [hb] using hb2.symm
      simp only [map_cons]
      rw [rowInsert_cons_of_eq_none rows hb, map_cons,
        rowInsert_cons_of_eq_none (rows.map (List.map f)) hbf,
        rowInsertIndex_cons_of_eq_none rows hb,
        rowInsertIndex_cons_of_eq_none (rows.map (List.map f)) hbf, hb1]
      refine ⟨rfl, rfl, ⟨forall_mem_cons.mpr ⟨hb_sort, hrows_sort⟩,
        pairwise_cons.mpr ⟨fun lower hlower a ha b hb_mem hfb ↦ ?_, hrows_pair⟩⟩⟩
      have hperm := rowBump_perm x row
      rw [hb] at hperm
      rcases (by simpa using hperm.subset (mem_append_left _ ha) : a = x ∨ a ∈ row) with
        rfl | ha_row
      · exact hx_rows b (mem_flatten.mpr ⟨lower, hlower, hb_mem⟩) hfb
      · exact hhead lower hlower a ha_row b hb_mem hfb
    | some y =>
      have hbf : (rowBump (f x) (row.map f)).2 = some (f y) := by simpa [hb] using hb2.symm
      have hy_mem : y ∈ row := mem_of_rowBump_snd_eq_some hb
      have hy_rows : ∀ z ∈ rows.flatten, f z = f y → z < y := fun z hz hfzy ↦ by
        obtain ⟨r, hr, hzr⟩ := mem_flatten.mp hz
        exact hhead r hr y hy_mem z hzr hfzy
      obtain ⟨ih_ins, ih_idx, ih_std⟩ := ih ⟨hrows_sort, hrows_pair⟩ hy_rows
      simp only [map_cons]
      rw [rowInsert_cons_of_eq_some rows hb, map_cons,
        rowInsert_cons_of_eq_some (rows.map (List.map f)) hbf,
        rowInsertIndex_cons_of_eq_some rows hb,
        rowInsertIndex_cons_of_eq_some (rows.map (List.map f)) hbf, hb1, ih_ins, ih_idx]
      refine ⟨rfl, rfl, ⟨forall_mem_cons.mpr ⟨hb_sort, ih_std.1⟩,
        pairwise_cons.mpr ⟨fun lower hlower a ha b hb_mem hfb ↦ ?_, ih_std.2⟩⟩⟩
      obtain ⟨before, after, hrow_eq, hres_eq, hbefore_le, hxy⟩ :=
        (rowBump_eq_some_iff x y row (rowBump x row).1).mp (Prod.ext rfl hb)
      have hfxy : f x < f y := (rowBump_lt_iff_of_monotone hf (hx_row y hy_mem)).mp hxy
      have hb_cases : b = y ∨ b ∈ rows.flatten := by
        simpa using (flatten_rowInsert_perm y rows).subset
          (mem_flatten.mpr ⟨lower, hlower, hb_mem⟩)
      rw [hres_eq] at ha
      rcases hb_cases with hby | hb_flat
      · subst hby
        have ha_after : a ∈ after := by
          rcases mem_append.mp ha with ha_bef | ha_cons
          · exact absurd (hfb ▸ hfxy) (not_lt_of_ge (hf (hbefore_le a ha_bef)))
          · exact (mem_cons.mp ha_cons).resolve_left fun hax ↦ ne_of_lt hfxy (hax ▸ hfb.symm)
        have hrow_pw : (before ++ b :: after).Pairwise (· < ·) := hrow_eq ▸ hrow.pairwise
        exact (pairwise_cons.mp (pairwise_append.mp hrow_pw).2.1).1 a ha_after
      · obtain ⟨r₀, hr₀, hbr₀⟩ := mem_flatten.mp hb_flat
        rcases mem_append.mp ha with ha_bef | ha_cons
        · exact hhead r₀ hr₀ a (hrow_eq ▸ mem_append_left _ ha_bef) b hbr₀ hfb
        · rcases mem_cons.mp ha_cons with rfl | ha_af
          · exact hx_rows b hb_flat hfb
          · exact hhead r₀ hr₀ a (hrow_eq ▸ mem_append_right _ (mem_cons_of_mem y ha_af))
              b hbr₀ hfb

/-- Prefix standardization for `TauCeti.robinsonSchensted` along `Tuple.sort`. -/
private lemma robinsonSchensted_take_sort_inv [LinearOrder β] {N : ℕ} (v : Fin N → β)
    (k : ℕ) (hk : k ≤ N) :
    (robinsonSchensted ((List.ofFn ⇑(Tuple.sort v)⁻¹).take k)).1.map
        (List.map (v ∘ Tuple.sort v)) =
        (robinsonSchensted ((List.ofFn v).take k)).1 ∧
      (robinsonSchensted ((List.ofFn ⇑(Tuple.sort v)⁻¹).take k)).2 =
        (robinsonSchensted ((List.ofFn v).take k)).2 ∧
      IsStandardFor (v ∘ Tuple.sort v)
        (robinsonSchensted ((List.ofFn ⇑(Tuple.sort v)⁻¹).take k)).1 := by
  induction k with
  | zero =>
    rw [take_zero, take_zero, robinsonSchensted_nil, robinsonSchensted_nil, map_nil]
    exact ⟨rfl, rfl, ⟨by simp, Pairwise.nil⟩⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_succ_le hk)
    let σ := Tuple.sort v
    let π := σ⁻¹
    have hfπ (t : Fin N) : (v ∘ σ) (π t) = v t := by simp [σ, π]
    have hx : ∀ z ∈ (robinsonSchensted ((List.ofFn π).take k)).1.flatten,
        (v ∘ σ) z = (v ∘ σ) (π ⟨k, hk⟩) → z < π ⟨k, hk⟩ := by
      intro z hz hfz
      obtain ⟨s, hs_len, rfl⟩ :=
        List.getElem_of_mem ((flatten_robinsonSchensted_fst_perm _).subset hz)
      have hs_lt : s < k := by simpa [Nat.le_of_succ_le hk] using hs_len
      have hs_N : s < N := lt_trans hs_lt hk
      have hget : ((List.ofFn π).take k)[s] = π ⟨s, hs_N⟩ := by
        rw [List.getElem_take, List.getElem_ofFn]
      rw [hget] at hfz ⊢
      rw [hfπ, hfπ] at hfz
      have hle : π ⟨s, hs_N⟩ ≤ π ⟨k, hk⟩ :=
        ((Tuple.isStable_iff v σ).mp (Tuple.isStable_sort v) hfz).mp (Fin.le_def.mpr hs_lt.le)
      exact lt_of_le_of_ne hle (π.injective.ne (Fin.ne_of_lt hs_lt))
    obtain ⟨hins, hidx, hstd⟩ :=
      rowInsert_map_and_isStandardFor (Tuple.monotone_sort v) ih3 hx
    rw [take_ofFn_succ π hk, take_ofFn_succ v hk, robinsonSchensted_append_singleton,
      robinsonSchensted_append_singleton]
    simp only [σ, π, hfπ, ih1, ih2] at hins hidx ⊢
    exact ⟨hins, congrArg ((robinsonSchensted ((List.ofFn v).take k)).2 ++ [·]) hidx, hstd⟩

private lemma robinsonSchensted_sort_inv [LinearOrder β] {N : ℕ} (v : Fin N → β) :
    (robinsonSchensted (List.ofFn ⇑(Tuple.sort v)⁻¹)).1.map (List.map (v ∘ Tuple.sort v)) =
        (robinsonSchensted (List.ofFn v)).1 ∧
      (robinsonSchensted (List.ofFn ⇑(Tuple.sort v)⁻¹)).2 =
        (robinsonSchensted (List.ofFn v)).2 := by
  have h := robinsonSchensted_take_sort_inv v N le_rfl
  rw [take_of_length_le (by simp), take_of_length_le (by simp)] at h
  exact ⟨h.1, h.2.1⟩

private lemma robinsonSchenstedKnuth_snd_eq_map_sort_inv [LinearOrder β] {N : ℕ}
    (u : Fin N → α) (v : Fin N → β) :
    (robinsonSchenstedKnuth (List.ofFn fun t : Fin N ↦ (u t, v t))).2 =
      (robinsonSchenstedKnuth (List.ofFn fun t : Fin N ↦ (t, (Tuple.sort v)⁻¹ t))).2.map
        (List.map u) := by
  let π := (Tuple.sort v)⁻¹
  suffices ∀ k ≤ N,
      (robinsonSchenstedKnuth ((List.ofFn fun t : Fin N ↦ (u t, v t)).take k)).2 =
        (robinsonSchenstedKnuth ((List.ofFn fun t : Fin N ↦ (t, π t)).take k)).2.map
          (List.map u) by
    have hN := this N le_rfl
    rwa [take_of_length_le (by simp), take_of_length_le (by simp)] at hN
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    have hrec_eq : (robinsonSchensted ((List.ofFn π).take (k + 1))).2 =
        (robinsonSchensted ((List.ofFn v).take (k + 1))).2 :=
      (robinsonSchensted_take_sort_inv v (k + 1) hk).2.1
    rw [take_ofFn_succ π hk, take_ofFn_succ v hk, robinsonSchensted_append_singleton,
      robinsonSchensted_append_singleton, (robinsonSchensted_take_sort_inv v k hk').2.1,
      List.append_right_inj, List.singleton_inj] at hrec_eq
    rw [take_ofFn_succ (fun t : Fin N ↦ (u t, v t)) hk,
      take_ofFn_succ (fun t : Fin N ↦ (t, π t)) hk,
      robinsonSchenstedKnuth_append_singleton, robinsonSchenstedKnuth_append_singleton,
      robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst,
      robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst,
      map_snd_take_ofFn u v k, map_snd_take_ofFn (fun t ↦ t) π k, ← hrec_eq, ih hk',
      map_map_appendToRow]

private lemma findIdx?_robinsonSchenstedKnuth_snd_ofFn_perm {N : ℕ} (π : Equiv.Perm (Fin N))
    (k : Fin N) :
    (robinsonSchenstedKnuth (List.ofFn fun t : Fin N ↦ (t, π t))).2.findIdx?
        (fun row ↦ decide (k ∈ row)) =
      some ((robinsonSchensted (List.ofFn π)).2[k.val]'(by simp)) := by
  suffices ∀ m ≤ N,
      (robinsonSchenstedKnuth ((List.ofFn fun t : Fin N ↦ (t, π t)).take m)).2.findIdx?
          (fun row ↦ decide (k ∈ row)) =
        if k.val < m then some ((robinsonSchensted (List.ofFn π)).2[k.val]'(by simp)) else none by
    have hN := this N le_rfl
    rw [take_of_length_le (by simp)] at hN
    simpa [k.isLt] using hN
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    rw [take_ofFn_succ (fun t : Fin N ↦ (t, π t)) hm, robinsonSchenstedKnuth_append_singleton]
    rcases lt_trichotomy k.val m with hlt | heq | hgt
    · rw [findIdx?_mem_appendToRow_of_ne (Fin.ne_of_lt hlt), ih hm']
      simp [hlt, Nat.lt_succ_of_lt hlt]
    · obtain rfl : k = ⟨m, hm⟩ := Fin.ext heq
      have hnot : ∀ row ∈ (robinsonSchenstedKnuth
          ((List.ofFn fun t : Fin N ↦ (t, π t)).take m)).2, (⟨m, hm⟩ : Fin N) ∉ row := by
        intro row hrow hmem
        obtain ⟨p, hp, hp_eq⟩ := mem_map.mp ((flatten_robinsonSchenstedKnuth_snd_perm _).subset
          (mem_flatten.mpr ⟨row, hrow, hmem⟩))
        obtain ⟨s, hs_len, rfl⟩ := List.getElem_of_mem hp
        have hs_lt : s < m := by simpa [hm'] using hs_len
        simp only [List.getElem_take, List.getElem_ofFn] at hp_eq
        exact absurd (congrArg Fin.val hp_eq) (Nat.ne_of_lt hs_lt)
      have hidx_le : rowInsertIndex (π ⟨m, hm⟩)
          (robinsonSchenstedKnuth ((List.ofFn fun t : Fin N ↦ (t, π t)).take m)).1 ≤
          (robinsonSchenstedKnuth ((List.ofFn fun t : Fin N ↦ (t, π t)).take m)).2.length :=
        length_robinsonSchenstedKnuth_snd
          ((List.ofFn fun t : Fin N ↦ (t, π t)).take m) ▸ rowInsertIndex_le_length _ _
      rw [findIdx?_mem_appendToRow_self hnot hidx_le,
        robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst, map_snd_take_ofFn (fun t ↦ t) π m,
        getElem_robinsonSchensted_snd (List.ofFn π) m
          (by rw [length_robinsonSchensted_snd, length_ofFn]; exact hm), List.getElem_ofFn]
      simp
    · rw [findIdx?_mem_appendToRow_of_ne (Fin.ne_of_gt hgt), ih hm']
      simp [not_lt.mpr hgt.le, not_lt.mpr (Nat.succ_le_of_lt hgt)]

private lemma eq_of_isTableauRows_of_findIdx?_eq {N : ℕ} {R P : List (List (Fin N))}
    (hR : R.IsTableauRows) (hP : P.IsTableauRows)
    (hR_nodup : R.flatten.Nodup) (hP_nodup : P.flatten.Nodup)
    (hfind : ∀ k : Fin N,
      R.findIdx? (fun row ↦ decide (k ∈ row)) = P.findIdx? (fun row ↦ decide (k ∈ row))) :
    R = P := by
  have hmem_iff : ∀ {L : List (List (Fin N))}, L.flatten.Nodup → ∀ (k : Fin N) (i : ℕ),
      L.findIdx? (fun row ↦ decide (k ∈ row)) = some i ↔ ∃ hi : i < L.length, k ∈ L[i] := by
    intro L hLn k i
    rw [List.findIdx?_eq_some_iff_getElem]
    simp only [decide_eq_true_iff]
    refine ⟨fun ⟨hi, hki, _⟩ ↦ ⟨hi, hki⟩, fun ⟨hi, hki⟩ ↦ ⟨hi, hki, fun j hj hkj ↦ ?_⟩⟩
    exact pairwise_iff_getElem.mp (nodup_flatten.mp hLn).2 j i (hj.trans hi) hi hj hkj hki
  have hlen_le : ∀ {L₁ L₂ : List (List (Fin N))}, [] ∉ L₁ → L₁.flatten.Nodup → L₂.flatten.Nodup →
      (∀ k : Fin N, L₁.findIdx? (fun row ↦ decide (k ∈ row)) =
        L₂.findIdx? (fun row ↦ decide (k ∈ row))) → L₁.length ≤ L₂.length := by
    intro L₁ L₂ hnil h₁ h₂ hf
    rcases Nat.eq_zero_or_pos L₁.length with h0 | hpos
    · omega
    · have hi : L₁.length - 1 < L₁.length := Nat.sub_lt hpos Nat.one_pos
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil L₁[L₁.length - 1]
        fun heq ↦ hnil (heq ▸ getElem_mem hi)
      have hsome : L₂.findIdx? (fun row ↦ decide (k ∈ row)) = some (L₁.length - 1) := by
        rw [← hf k, hmem_iff h₁]
        exact ⟨hi, hk⟩
      obtain ⟨hi₂, -⟩ := (hmem_iff h₂ k (L₁.length - 1)).mp hsome
      omega
  have hlen : R.length = P.length :=
    le_antisymm (hlen_le hR.nil_notMem hR_nodup hP_nodup hfind)
      (hlen_le hP.nil_notMem hP_nodup hR_nodup fun k ↦ (hfind k).symm)
  refine List.ext_getElem hlen fun i hiR hiP ↦ ?_
  have hsortR : R[i].SortedLT :=
    (hR.sortedLE R[i] (getElem_mem hiR)).sortedLT_of_nodup
      ((nodup_flatten.mp hR_nodup).1 R[i] (getElem_mem hiR))
  have hsortP : P[i].SortedLT :=
    (hP.sortedLE P[i] (getElem_mem hiP)).sortedLT_of_nodup
      ((nodup_flatten.mp hP_nodup).1 P[i] (getElem_mem hiP))
  have hsame : ∀ k : Fin N, k ∈ R[i] ↔ k ∈ P[i] := fun k ↦ by
    have eR := hmem_iff hR_nodup k i
    have eP := hmem_iff hP_nodup k i
    simp only [hiR, hiP, exists_true_left] at eR eP
    rw [← eR, ← eP, hfind k]
  exact (((subperm_of_subset hsortR.nodup fun k hk ↦ (hsame k).mp hk).perm_of_length_le
    ((subperm_of_subset hsortP.nodup fun k hk ↦ (hsame k).mpr hk).length_le)).eq_of_pairwise'
      hsortR.pairwise hsortP.pairwise)

private lemma robinsonSchenstedKnuth_snd_ofFn_perm_eq_robinsonSchensted_inv {N : ℕ}
    (π : Equiv.Perm (Fin N)) :
    (robinsonSchenstedKnuth (List.ofFn fun t : Fin N ↦ (t, π t))).2 =
      (robinsonSchensted (List.ofFn ⇑π⁻¹)).1 := by
  have hsorted : ((List.ofFn fun t : Fin N ↦ (t, π t)).map toLex).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map, List.pairwise_ofFn]
    exact fun _ _ hij ↦ Prod.Lex.toLex_le_toLex.mpr (Or.inl hij)
  have hR_nodup :
      (robinsonSchenstedKnuth (List.ofFn fun t : Fin N ↦ (t, π t))).2.flatten.Nodup := by
    refine (flatten_robinsonSchenstedKnuth_snd_perm _).nodup_iff.mpr ?_
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr fun _ _ h ↦ h
  have hP_nodup : (robinsonSchensted (List.ofFn ⇑π⁻¹)).1.flatten.Nodup :=
    (flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr (List.nodup_ofFn.mpr π⁻¹.injective)
  refine eq_of_isTableauRows_of_findIdx?_eq
    (isTableauRows_robinsonSchenstedKnuth_snd hsorted)
    (isTableauRows_robinsonSchensted_fst _) hR_nodup hP_nodup fun k ↦ ?_
  rw [findIdx?_robinsonSchenstedKnuth_snd_ofFn_perm π k]
  simpa only [inv_inv] using (Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some π⁻¹ k).symm

private lemma eq_of_sortedLE_map_toLex_of_perm [LinearOrder α] [LinearOrder β]
    {ws₁ ws₂ : List (α × β)} (h₁ : (ws₁.map toLex).SortedLE) (h₂ : (ws₂.map toLex).SortedLE)
    (hp : ws₁.Perm ws₂) : ws₁ = ws₂ :=
  List.map_injective_iff.mpr toLex.injective
    ((hp.map toLex).eq_of_pairwise' h₁.pairwise h₂.pairwise)

/-- **Symmetry of the Robinson--Schensted--Knuth correspondence for two-line arrays**: if `ws` and
`ws'` are `Prod.Lex`-sorted two-line arrays such that `ws'` is a permutation of `ws.map Prod.swap`,
then `robinsonSchenstedKnuth ws'` swaps the insertion and recording tableaux of
`robinsonSchenstedKnuth ws`. -/
theorem robinsonSchenstedKnuth_eq_swap_of_perm_map_swap [LinearOrder α] [LinearOrder β]
    {ws : List (α × β)} {ws' : List (β × α)} (hws : (ws.map toLex).SortedLE)
    (hws' : (ws'.map toLex).SortedLE) (hperm : ws'.Perm (ws.map Prod.swap)) :
    robinsonSchenstedKnuth ws' = (robinsonSchenstedKnuth ws).swap := by
  let N := ws.length
  let u : Fin N → α := fun t ↦ (ws[t.val]'t.isLt).1
  let v : Fin N → β := fun t ↦ (ws[t.val]'t.isLt).2
  have hws_ofFn : ws = List.ofFn fun t : Fin N ↦ (u t, v t) :=
    List.ext_getElem (by simp [N]) fun i hi _ ↦ by simp [u, v]
  have hlex_mono : Monotone fun t : Fin N ↦ toLex (u t, v t) := by
    have hpw : ((List.ofFn fun t : Fin N ↦ (u t, v t)).map toLex).Pairwise (· ≤ ·) :=
      hws_ofFn ▸ hws.pairwise
    rw [List.map_ofFn, List.pairwise_ofFn] at hpw
    exact fun i j hij ↦ hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ hpw hlt
  have hu_mono : Monotone u := fun i j hij ↦ Prod.Lex.monotone_fst _ _ (hlex_mono hij)
  let σ : Equiv.Perm (Fin N) := Tuple.sort v
  let π : Equiv.Perm (Fin N) := σ⁻¹
  let ws_sort : List (β × α) := List.ofFn fun r : Fin N ↦ (v (σ r), u (σ r))
  have hws_sort_le : (ws_sort.map toLex).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map, List.pairwise_ofFn]
    intro r₁ r₂ hr
    rcases (Tuple.monotone_sort v hr.le).lt_or_eq with hlt | heq
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
    · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨heq, hu_mono (Tuple.isStable_sort v hr.le heq)⟩)
  have hws_sort_perm : ws_sort.Perm (ws.map Prod.swap) := by
    have hmap_swap : ws.map Prod.swap = List.ofFn fun t : Fin N ↦ (v t, u t) := by
      nth_rw 1 [hws_ofFn]
      rw [List.map_ofFn]
      rfl
    exact hmap_swap ▸ σ.ofFn_comp_perm fun t ↦ (v t, u t)
  obtain rfl : ws' = ws_sort :=
    eq_of_sortedLE_map_toLex_of_perm hws' hws_sort_le (hperm.trans hws_sort_perm.symm)
  have hsort_uσ : Tuple.sort (u ∘ σ) = π := by
    symm
    rw [Tuple.eq_sort_iff]
    refine ⟨fun t₁ t₂ ht ↦ by simpa [π] using hu_mono ht, fun t₁ t₂ ht heq ↦ ?_⟩
    have hu_eq : u t₁ = u t₂ := by simpa [π] using heq
    have hv_le : v t₁ ≤ v t₂ :=
      (Prod.Lex.toLex_le_toLex.mp (hlex_mono ht)).resolve_left (not_lt_of_ge hu_eq.ge) |>.2
    rcases hv_le.lt_or_eq with hv_lt | hv_eq
    · refine le_of_not_gt fun hπ ↦ not_le_of_gt hv_lt ?_
      have hle : v (σ (π t₂)) ≤ v (σ (π t₁)) := Tuple.monotone_sort v hπ.le
      simpa [π] using hle
    · exact ((Tuple.isStable_iff v σ).mp (Tuple.isStable_sort v) hv_eq).mp ht
  have hP_ws : (robinsonSchenstedKnuth ws).1 =
      (robinsonSchensted (List.ofFn π)).1.map (List.map (v ∘ σ)) := by
    have hmap_v : ws.map Prod.snd = List.ofFn v := by
      nth_rw 1 [hws_ofFn]
      rw [List.map_ofFn]
      rfl
    rw [robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst, hmap_v]
    exact (robinsonSchensted_sort_inv v).1.symm
  have hQ_ws : (robinsonSchenstedKnuth ws).2 =
      (robinsonSchensted (List.ofFn σ)).1.map (List.map u) := by
    nth_rw 1 [hws_ofFn]
    rw [robinsonSchenstedKnuth_snd_eq_map_sort_inv u v,
      robinsonSchenstedKnuth_snd_ofFn_perm_eq_robinsonSchensted_inv π]
    simp [π]
  have hP_sort : (robinsonSchenstedKnuth ws_sort).1 =
      (robinsonSchensted (List.ofFn σ)).1.map (List.map u) := by
    have hmap_uσ : ws_sort.map Prod.snd = List.ofFn (u ∘ σ) := by
      simp [ws_sort, List.map_ofFn, Function.comp_def]
    rw [robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst, hmap_uσ,
      ← (robinsonSchensted_sort_inv (u ∘ σ)).1, hsort_uσ]
    simp [π]
  have hQ_sort : (robinsonSchenstedKnuth ws_sort).2 =
      (robinsonSchensted (List.ofFn π)).1.map (List.map (v ∘ σ)) := by
    change (robinsonSchenstedKnuth (List.ofFn fun r : Fin N ↦ ((v ∘ σ) r, (u ∘ σ) r))).2 = _
    rw [robinsonSchenstedKnuth_snd_eq_map_sort_inv (v ∘ σ) (u ∘ σ),
      robinsonSchenstedKnuth_snd_ofFn_perm_eq_robinsonSchensted_inv (Tuple.sort (u ∘ σ))⁻¹,
      hsort_uσ, inv_inv]
  exact Prod.ext (hP_sort.trans hQ_ws.symm) (hQ_sort.trans hP_ws.symm)

end Standardization

end List

namespace Matrix

open scoped BigOperators

section TwoLineArray

variable {p q : ℕ}

/-- The **two-line lexicographic array** of a `p × q` nonnegative integer matrix `B`: the list of
coordinate pairs `(i.1, j.1)` in lexicographic order, where `(i.1, j.1)` occurs with multiplicity
`B i j`. -/
def toTwoLineArray (B : Matrix (Fin p) (Fin q) ℕ) : List (ℕ × ℕ) :=
  (List.finRange p).flatMap fun i ↦ (List.finRange q).flatMap fun j ↦
    List.replicate (B i j) (i.val, j.val)

/-- Unfolds `Matrix.toTwoLineArray`. -/
theorem toTwoLineArray_def (B : Matrix (Fin p) (Fin q) ℕ) :
    B.toTwoLineArray = (List.finRange p).flatMap fun i ↦
      (List.finRange q).flatMap fun j ↦ List.replicate (B i j) (i.val, j.val) :=
  (rfl)

/-- The zero matrix has the empty two-line array. -/
@[simp, grind =]
theorem toTwoLineArray_zero : (0 : Matrix (Fin p) (Fin q) ℕ).toTwoLineArray = [] := by
  simp [toTwoLineArray_def]

/-- A pair `w` belongs to `B.toTwoLineArray` iff `w = (i.1, j.1)` with `0 < B i j`. -/
@[simp, grind =]
theorem mem_toTwoLineArray_iff (B : Matrix (Fin p) (Fin q) ℕ) (w : ℕ × ℕ) :
    w ∈ B.toTwoLineArray ↔ ∃ (i : Fin p) (j : Fin q), 0 < B i j ∧ w = (i.val, j.val) := by
  simp only [toTwoLineArray_def, List.mem_flatMap, List.mem_finRange, List.mem_replicate,
    true_and, ← Nat.pos_iff_ne_zero]

/-- Every pair `(u, v)` occurring in `B.toTwoLineArray` satisfies `u < p` and `v < q`. -/
theorem mem_toTwoLineArray_imp_lt {B : Matrix (Fin p) (Fin q) ℕ} {w : ℕ × ℕ}
    (hw : w ∈ B.toTwoLineArray) : w.1 < p ∧ w.2 < q := by
  obtain ⟨i, j, -, rfl⟩ := (mem_toTwoLineArray_iff B w).mp hw
  exact ⟨i.isLt, j.isLt⟩

private lemma pairwise_flatMap {α β : Type*} {R : β → β → Prop} {l : List α} {f : α → List β}
    (hl : l.Pairwise fun a₁ a₂ ↦ ∀ x ∈ f a₁, ∀ y ∈ f a₂, R x y)
    (hf : ∀ a ∈ l, (f a).Pairwise R) : (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha_rel, has_pw⟩ := List.pairwise_cons.mp hl
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hf a List.mem_cons_self, ih has_pw fun a' ha' ↦ hf a' (List.mem_cons_of_mem a ha'),
      fun x hx y hy ↦ ?_⟩
    obtain ⟨a', ha', hy'⟩ := List.mem_flatMap.mp hy
    exact ha_rel a' ha' x hx y hy'

/-- The two-line array `B.toTwoLineArray` is weakly increasing in the lexicographic order on
`ℕ × ℕ`. -/
theorem sortedLE_map_toLex_toTwoLineArray (B : Matrix (Fin p) (Fin q) ℕ) :
    (B.toTwoLineArray.map toLex).SortedLE := by
  rw [List.sortedLE_iff_pairwise, List.pairwise_map, toTwoLineArray_def]
  refine pairwise_flatMap ?_ fun i _ ↦ pairwise_flatMap ?_ fun j _ ↦ ?_
  · refine List.Pairwise.imp (R := (· < ·)) (fun {i₁ i₂} hlt x hx y hy ↦ ?_)
      (List.pairwise_lt_finRange p)
    obtain ⟨j₁, -, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨j₂, -, hy'⟩ := List.mem_flatMap.mp hy
    rw [List.eq_of_mem_replicate hx', List.eq_of_mem_replicate hy']
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
  · refine List.Pairwise.imp (R := (· < ·)) (fun {j₁ j₂} hlt x hx y hy ↦ ?_)
      (List.pairwise_lt_finRange q)
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, Fin.le_def.mp hlt.le⟩)
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)

private lemma count_flatMap_finRange {α : Type*} [DecidableEq α] (n : ℕ) (f : Fin n → List α)
    (x : α) : ((List.finRange n).flatMap f).count x = ∑ i : Fin n, (f i).count x := by
  rw [List.count_flatMap, Fin.sum_univ_def]
  rfl

/-- Multiplicity of an arbitrary pair `w : ℕ × ℕ` in `B.toTwoLineArray`: `B ⟨w.1, _⟩ ⟨w.2, _⟩`
inside the `p × q` grid and `0` outside. -/
theorem count_toTwoLineArray (B : Matrix (Fin p) (Fin q) ℕ) (w : ℕ × ℕ) :
    B.toTwoLineArray.count w =
      if hw : w.1 < p ∧ w.2 < q then B ⟨w.1, hw.1⟩ ⟨w.2, hw.2⟩ else 0 := by
  rw [toTwoLineArray_def, count_flatMap_finRange]
  simp_rw [count_flatMap_finRange, List.count_replicate, beq_iff_eq]
  split_ifs with hw
  · obtain ⟨hp, hq⟩ := hw
    rw [Finset.sum_eq_single ⟨w.1, hp⟩]
    · rw [Finset.sum_eq_single ⟨w.2, hq⟩]
      · simp
      · intro j _ hj
        simp only [Prod.ext_iff]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.2) hj
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Prod.ext_iff]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.1) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨(Prod.mk.inj h).1 ▸ i.isLt,
      (Prod.mk.inj h).2 ▸ j.isLt⟩ hw

/-- Multiplicity of `(i.1, j.1)` in `B.toTwoLineArray` equals `B i j`. -/
@[simp, grind =]
theorem count_toTwoLineArray_fin (B : Matrix (Fin p) (Fin q) ℕ) (i : Fin p) (j : Fin q) :
    B.toTwoLineArray.count (i.val, j.val) = B i j := by
  rw [count_toTwoLineArray]; simp [i.isLt, j.isLt]

/-- Multiplicity of `u : ℕ` in the top row `B.toTwoLineArray.map Prod.fst` equals the `u`-th row
sum of `B` when `u < p`, and `0` otherwise. -/
theorem count_map_fst_toTwoLineArray (B : Matrix (Fin p) (Fin q) ℕ) (u : ℕ) :
    (B.toTwoLineArray.map Prod.fst).count u =
      if hu : u < p then ∑ j : Fin q, B ⟨u, hu⟩ j else 0 := by
  rw [toTwoLineArray_def, List.map_flatMap, count_flatMap_finRange]
  simp_rw [List.map_flatMap, count_flatMap_finRange, List.map_replicate, List.count_replicate,
    beq_iff_eq]
  split_ifs with hu
  · rw [Finset.sum_eq_single (f := fun i : Fin p ↦ ∑ j : Fin q, if i.val = u then B i j else 0)
      ⟨u, hu⟩]
    · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi
    · simp
  · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ i.isLt) hu

/-- Multiplicity of `i.1` in `B.toTwoLineArray.map Prod.fst` equals the `i`-th row sum of `B`. -/
@[simp, grind =]
theorem count_map_fst_toTwoLineArray_fin (B : Matrix (Fin p) (Fin q) ℕ) (i : Fin p) :
    (B.toTwoLineArray.map Prod.fst).count i.val = ∑ j : Fin q, B i j := by
  rw [count_map_fst_toTwoLineArray]; simp [i.isLt]

/-- Multiplicity of `v : ℕ` in the bottom row `B.toTwoLineArray.map Prod.snd` equals the `v`-th
column sum of `B` when `v < q`, and `0` otherwise. -/
theorem count_map_snd_toTwoLineArray (B : Matrix (Fin p) (Fin q) ℕ) (v : ℕ) :
    (B.toTwoLineArray.map Prod.snd).count v =
      if hv : v < q then ∑ i : Fin p, B i ⟨v, hv⟩ else 0 := by
  rw [toTwoLineArray_def, List.map_flatMap, count_flatMap_finRange]
  simp_rw [List.map_flatMap, count_flatMap_finRange, List.map_replicate, List.count_replicate,
    beq_iff_eq]
  split_ifs with hv
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (f := fun j : Fin q ↦ if j.val = v then B i j else 0) ⟨v, hv⟩]
    · simp
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
    · simp
  · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hv

/-- Multiplicity of `j.1` in `B.toTwoLineArray.map Prod.snd` equals the `j`-th column sum of `B`. -/
@[simp, grind =]
theorem count_map_snd_toTwoLineArray_fin (B : Matrix (Fin p) (Fin q) ℕ) (j : Fin q) :
    (B.toTwoLineArray.map Prod.snd).count j.val = ∑ i : Fin p, B i j := by
  rw [count_map_snd_toTwoLineArray]; simp [j.isLt]

/-- The length of `B.toTwoLineArray` equals the sum of all entries of `B`. -/
@[simp, grind =]
theorem length_toTwoLineArray (B : Matrix (Fin p) (Fin q) ℕ) :
    B.toTwoLineArray.length = ∑ i : Fin p, ∑ j : Fin q, B i j := by
  simp only [toTwoLineArray_def, List.length_flatMap, List.length_replicate, Fin.sum_univ_def]

/-- Two `p × q` nonnegative integer matrices with the same two-line array are equal. -/
theorem toTwoLineArray_injective :
    Function.Injective (Matrix.toTwoLineArray (p := p) (q := q)) := fun B₁ B₂ h ↦ by
  ext i j
  rw [← count_toTwoLineArray_fin B₁ i j, ← count_toTwoLineArray_fin B₂ i j, h]

/-- Reconstructs a `p × q` nonnegative integer matrix from a list of coordinate pairs `ws` by
counting occurrences of `(i.1, j.1)`. -/
def ofTwoLineArray (ws : List (ℕ × ℕ)) : Matrix (Fin p) (Fin q) ℕ :=
  Matrix.of fun i j ↦ ws.count (i.val, j.val)

/-- Unfolds `Matrix.ofTwoLineArray`. -/
theorem ofTwoLineArray_def (ws : List (ℕ × ℕ)) :
    ofTwoLineArray (p := p) (q := q) ws = Matrix.of fun i j ↦ ws.count (i.val, j.val) :=
  (rfl)

/-- Evaluates `Matrix.ofTwoLineArray` at `(i, j)`. -/
@[simp, grind =]
theorem ofTwoLineArray_apply (ws : List (ℕ × ℕ)) (i : Fin p) (j : Fin q) :
    ofTwoLineArray (p := p) (q := q) ws i j = ws.count (i.val, j.val) :=
  (rfl)

/-- `Matrix.ofTwoLineArray` is a left inverse to `Matrix.toTwoLineArray`. -/
@[simp, grind =]
theorem ofTwoLineArray_toTwoLineArray (B : Matrix (Fin p) (Fin q) ℕ) :
    ofTwoLineArray B.toTwoLineArray = B := by
  ext i j; simp

/-- A `Prod.Lex`-sorted list of pairs bounded strictly by `(p, q)` is recovered from its matrix of
pair multiplicities `Matrix.ofTwoLineArray ws`. -/
theorem toTwoLineArray_ofTwoLineArray {ws : List (ℕ × ℕ)} (hsort : (ws.map toLex).SortedLE)
    (hbdd : ∀ w ∈ ws, w.1 < p ∧ w.2 < q) :
    (ofTwoLineArray (p := p) (q := q) ws).toTwoLineArray = ws := by
  refine List.eq_of_sortedLE_map_toLex_of_perm
    (sortedLE_map_toLex_toTwoLineArray _) hsort (List.perm_iff_count.mpr fun w ↦ ?_)
  rw [count_toTwoLineArray]
  split_ifs with hw
  · simp
  · exact (List.count_eq_zero.mpr fun hmem ↦ hw (hbdd w hmem)).symm

end TwoLineArray

/-- Canonical equivalence between `p × q` nonnegative integer matrices and `Prod.Lex`-sorted
two-line arrays whose coordinates are bounded strictly by `p` and `q`. -/
def toTwoLineArrayEquiv (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℕ ≃
      {ws : List (ℕ × ℕ) // (ws.map toLex).SortedLE ∧ ∀ w ∈ ws, w.1 < p ∧ w.2 < q} where
  toFun B := ⟨B.toTwoLineArray, sortedLE_map_toLex_toTwoLineArray B,
    fun _ hw ↦ mem_toTwoLineArray_imp_lt hw⟩
  invFun ws := ofTwoLineArray ws.val
  left_inv := ofTwoLineArray_toTwoLineArray
  right_inv ws := Subtype.ext (toTwoLineArray_ofTwoLineArray ws.property.1 ws.property.2)

/-- Forward evaluation of `Matrix.toTwoLineArrayEquiv`. -/
@[simp, grind =]
theorem toTwoLineArrayEquiv_apply_coe {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    (toTwoLineArrayEquiv p q B : List (ℕ × ℕ)) = B.toTwoLineArray :=
  (rfl)

/-- Inverse evaluation of `Matrix.toTwoLineArrayEquiv`. -/
@[simp, grind =]
theorem toTwoLineArrayEquiv_symm_apply {p q : ℕ}
    (ws : {ws : List (ℕ × ℕ) // (ws.map toLex).SortedLE ∧ ∀ w ∈ ws, w.1 < p ∧ w.2 < q}) :
    (toTwoLineArrayEquiv p q).symm ws = ofTwoLineArray ws.val :=
  (rfl)

section RevColStack

variable {p q r : ℕ}

/-- Vertically stacks `r` matrices `A : Fin r → Matrix (Fin p) (Fin q) ℕ` into a `(p * r) × q`
matrix placing `A (r - 1)` in the top block (`b = 0`), down to `A 0` in the bottom block
(`b = r - 1`): row `u : Fin (p * r)` lies in block `b = u.1 / p` at level `Fin.rev ⟨b, …⟩` and
inner row `u.1 % p`. -/
def revColStack (A : Fin r → Matrix (Fin p) (Fin q) ℕ) : Matrix (Fin (p * r)) (Fin q) ℕ :=
  Matrix.of fun u j ↦
    A (Fin.rev ⟨u.val / p, Nat.div_lt_of_lt_mul u.isLt⟩)
      ⟨u.val % p, Nat.mod_lt u.val (Nat.pos_of_ne_zero fun hp ↦ absurd u.isLt (by simp [hp]))⟩ j

/-- Unfolds `Matrix.revColStack`. -/
theorem revColStack_def (A : Fin r → Matrix (Fin p) (Fin q) ℕ) :
    revColStack A = Matrix.of fun u j ↦
      A (Fin.rev ⟨u.val / p, Nat.div_lt_of_lt_mul u.isLt⟩)
        ⟨u.val % p, Nat.mod_lt u.val (Nat.pos_of_ne_zero fun hp ↦
          absurd u.isLt (by simp [hp]))⟩ j :=
  (rfl)

/-- Evaluates `Matrix.revColStack` at `(u, j)`. -/
@[simp, grind =]
theorem revColStack_apply (A : Fin r → Matrix (Fin p) (Fin q) ℕ) (u : Fin (p * r)) (j : Fin q) :
    revColStack A u j =
      A (Fin.rev ⟨u.val / p, Nat.div_lt_of_lt_mul u.isLt⟩)
        ⟨u.val % p, Nat.mod_lt u.val (Nat.pos_of_ne_zero fun hp ↦
          absurd u.isLt (by simp [hp]))⟩ j :=
  (rfl)

private def mkStackRow (b : Fin r) (i : Fin p) : Fin (p * r) :=
  ⟨p * b.val + i.val, by
    calc p * b.val + i.val < p * b.val + p := Nat.add_lt_add_left i.isLt _
      _ = p * (b.val + 1) := (Nat.mul_succ p b.val).symm
      _ ≤ p * r := Nat.mul_le_mul_left p (Nat.succ_le_of_lt b.isLt)⟩

private lemma finRange_mul_eq_flatMap (p r : ℕ) :
    List.finRange (p * r) =
      (List.finRange r).flatMap fun b ↦ (List.finRange p).map (mkStackRow b) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact (List.eq_nil_iff_forall_not_mem.mpr fun u _ ↦ absurd u.isLt (by simp)).trans
      (List.flatMap_eq_nil_iff.mpr fun _ _ ↦ List.map_nil).symm
  · let rhs := (List.finRange r).flatMap fun b ↦ (List.finRange p).map (mkStackRow b)
    have hsort₁ : ((List.finRange (p * r)).map Fin.val).SortedLT :=
      List.sortedLT_iff_pairwise.mpr (List.pairwise_map.mpr (List.pairwise_lt_finRange (p * r)))
    have hsort₂ : (rhs.map Fin.val).SortedLT := by
      rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      refine pairwise_flatMap ?_ fun b _ ↦ List.pairwise_map.mpr
        (List.Pairwise.imp (fun hlt ↦ Nat.add_lt_add_left hlt (p * b.val))
          (List.pairwise_lt_finRange p))
      refine List.Pairwise.imp (R := (· < ·)) (fun {b₁ b₂} hlt x hx y hy ↦ ?_)
        (List.pairwise_lt_finRange r)
      obtain ⟨i₁, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i₂, -, rfl⟩ := List.mem_map.mp hy
      exact calc p * b₁.val + i₁.val < p * b₁.val + p := Nat.add_lt_add_left i₁.isLt _
        _ = p * (b₁.val + 1) := (Nat.mul_succ p b₁.val).symm
        _ ≤ p * b₂.val := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hlt)
        _ ≤ p * b₂.val + i₂.val := Nat.le_add_right _ _
    have hmem_rhs : ∀ u : Fin (p * r), u ∈ rhs := fun u ↦ by
      simp only [rhs, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
      exact ⟨⟨u.val / p, Nat.div_lt_of_lt_mul u.isLt⟩, ⟨u.val % p, Nat.mod_lt u.val hp⟩,
        Fin.ext (Nat.div_add_mod u.val p)⟩
    have hperm : (List.finRange (p * r)).Perm rhs :=
      (List.subperm_of_subset (List.nodup_finRange _) fun u _ ↦ hmem_rhs u).perm_of_length_le
        (List.subperm_of_subset (List.Nodup.of_map Fin.val hsort₂.nodup)
          fun u _ ↦ List.mem_finRange u).length_le
    exact List.map_injective_iff.mpr Fin.val_injective
      ((hperm.map Fin.val).eq_of_pairwise' hsort₁.pairwise hsort₂.pairwise)

/-- The bottom word `(revColStack A).toTwoLineArray.map Prod.snd` is the concatenation of the
bottom words `(A b.rev).toTwoLineArray.map Prod.snd` for `b = 0, …, r - 1` (i.e., from `A (r - 1)`
down to `A 0`). -/
theorem map_snd_toTwoLineArray_revColStack (A : Fin r → Matrix (Fin p) (Fin q) ℕ) :
    (Matrix.revColStack A).toTwoLineArray.map Prod.snd =
      (List.finRange r).flatMap fun b ↦ (A b.rev).toTwoLineArray.map Prod.snd := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · symm
    rw [show (revColStack A).toTwoLineArray = [] by simp [toTwoLineArray_def], List.map_nil]
    exact List.flatMap_eq_nil_iff.mpr fun b _ ↦ by simp [toTwoLineArray_def]
  · rw [toTwoLineArray_def, finRange_mul_eq_flatMap p r, List.map_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun b _ ↦ ?_
    rw [List.flatMap_map, toTwoLineArray_def, List.map_flatMap]
    refine List.flatMap_congr fun i _ ↦ ?_
    simp only [List.map_flatMap, List.map_replicate, revColStack_apply, mkStackRow]
    refine List.flatMap_congr fun j _ ↦ ?_
    have hdiv : (p * b.val + i.val) / p = b.val := by
      rw [Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr i.isLt), Nat.add_zero]
    have hmod : (p * b.val + i.val) % p = i.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    exact congrArg (List.replicate · j.val)
      (congrArg₂ (A · · j) (congrArg Fin.rev (Fin.ext hdiv)) (Fin.ext hmod))

end RevColStack

section TransposeRSK

variable {p q : ℕ}

/-- **Knuth's matrix-transpose symmetry theorem**: applying the Robinson--Schensted--Knuth
correspondence to the two-line array of the transposed matrix `Bᵀ` exchanges the insertion and
recording tableaux of `B`. -/
theorem robinsonSchenstedKnuth_transpose (B : Matrix (Fin p) (Fin q) ℕ) :
    TauCeti.robinsonSchenstedKnuth (Bᵀ).toTwoLineArray =
      (TauCeti.robinsonSchenstedKnuth B.toTwoLineArray).swap := by
  refine List.robinsonSchenstedKnuth_eq_swap_of_perm_map_swap
    (sortedLE_map_toLex_toTwoLineArray B) (sortedLE_map_toLex_toTwoLineArray Bᵀ)
    (List.perm_iff_count.mpr fun ⟨v, u⟩ ↦ ?_)
  have hswap : (B.toTwoLineArray.map Prod.swap).count (v, u) = B.toTwoLineArray.count (u, v) := by
    simpa [Prod.swap_swap] using
      List.count_map_of_injective B.toTwoLineArray Prod.swap Prod.swap_injective (u, v)
  rw [hswap, count_toTwoLineArray, count_toTwoLineArray]
  by_cases h : u < p ∧ v < q
  · simp [h.1, h.2, transpose_apply]
  · have h' : ¬ (v < q ∧ u < p) := fun hv ↦ h ⟨hv.2, hv.1⟩
    simp [h, h']

/-- The insertion tableau of `B.toTwoLineArray` is a semistandard row tableau. -/
theorem isTableauRows_robinsonSchenstedKnuth_toTwoLineArray_fst (B : Matrix (Fin p) (Fin q) ℕ) :
    (TauCeti.robinsonSchenstedKnuth B.toTwoLineArray).1.IsTableauRows :=
  TauCeti.isTableauRows_robinsonSchenstedKnuth_fst B.toTwoLineArray

/-- The recording tableau of `B.toTwoLineArray` is a semistandard row tableau. -/
theorem isTableauRows_robinsonSchenstedKnuth_toTwoLineArray_snd (B : Matrix (Fin p) (Fin q) ℕ) :
    (TauCeti.robinsonSchenstedKnuth B.toTwoLineArray).2.IsTableauRows :=
  TauCeti.isTableauRows_robinsonSchenstedKnuth_snd (sortedLE_map_toLex_toTwoLineArray B)

/-- Every entry in the insertion tableau of `B.toTwoLineArray` is strictly less than `q`. -/
theorem mem_flatten_robinsonSchenstedKnuth_toTwoLineArray_fst_lt (B : Matrix (Fin p) (Fin q) ℕ)
    {x : ℕ} (hx : x ∈ (TauCeti.robinsonSchenstedKnuth B.toTwoLineArray).1.flatten) : x < q := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp
    ((TauCeti.flatten_robinsonSchenstedKnuth_fst_perm B.toTwoLineArray).subset hx)
  exact (mem_toTwoLineArray_imp_lt hw).2

/-- Every entry in the recording tableau of `B.toTwoLineArray` is strictly less than `p`. -/
theorem mem_flatten_robinsonSchenstedKnuth_toTwoLineArray_snd_lt (B : Matrix (Fin p) (Fin q) ℕ)
    {x : ℕ} (hx : x ∈ (TauCeti.robinsonSchenstedKnuth B.toTwoLineArray).2.flatten) : x < p := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp
    ((TauCeti.flatten_robinsonSchenstedKnuth_snd_perm B.toTwoLineArray).subset hx)
  exact (mem_toTwoLineArray_imp_lt hw).1

/-- The multiplicity of `j.1` in the insertion tableau of `B.toTwoLineArray` equals the `j`-th
column sum of `B`. -/
@[simp, grind =]
theorem count_flatten_robinsonSchenstedKnuth_toTwoLineArray_fst (B : Matrix (Fin p) (Fin q) ℕ)
    (j : Fin q) :
    (TauCeti.robinsonSchenstedKnuth B.toTwoLineArray).1.flatten.count j.val =
      ∑ i : Fin p, B i j := by
  rw [(TauCeti.flatten_robinsonSchenstedKnuth_fst_perm B.toTwoLineArray).count_eq,
    count_map_snd_toTwoLineArray_fin]

/-- The multiplicity of `i.1` in the recording tableau of `B.toTwoLineArray` equals the `i`-th
row sum of `B`. -/
@[simp, grind =]
theorem count_flatten_robinsonSchenstedKnuth_toTwoLineArray_snd (B : Matrix (Fin p) (Fin q) ℕ)
    (i : Fin p) :
    (TauCeti.robinsonSchenstedKnuth B.toTwoLineArray).2.flatten.count i.val =
      ∑ j : Fin q, B i j := by
  rw [(TauCeti.flatten_robinsonSchenstedKnuth_snd_perm B.toTwoLineArray).count_eq,
    count_map_fst_toTwoLineArray_fin]

end TransposeRSK

/-- **Matrix RSK correspondence**: canonical bijection between `p × q` nonnegative integer matrices
and pairs `(P, Q)` of semistandard row tableaux of the same shape whose entries are strictly
bounded by `q` and `p`, respectively. -/
noncomputable def rskRowsEquiv (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℕ ≃
      {PQ : List (List ℕ) × List (List ℕ) //
        PQ.1.IsTableauRows ∧ PQ.2.IsTableauRows ∧
          (∀ i, (PQ.1.getD i []).length = (PQ.2.getD i []).length) ∧
          (∀ x ∈ PQ.1.flatten, x < q) ∧ (∀ x ∈ PQ.2.flatten, x < p)} where
  toFun B :=
    ⟨TauCeti.robinsonSchenstedKnuth B.toTwoLineArray,
      isTableauRows_robinsonSchenstedKnuth_toTwoLineArray_fst B,
      isTableauRows_robinsonSchenstedKnuth_toTwoLineArray_snd B,
      TauCeti.length_getD_robinsonSchenstedKnuth_fst B.toTwoLineArray,
      fun _ hx ↦ mem_flatten_robinsonSchenstedKnuth_toTwoLineArray_fst_lt B hx,
      fun _ hx ↦ mem_flatten_robinsonSchenstedKnuth_toTwoLineArray_snd_lt B hx⟩
  invFun PQ :=
    ofTwoLineArray
      (TauCeti.robinsonSchenstedKnuthEquiv.symm ⟨PQ.val, PQ.property.1, PQ.property.2.1,
        PQ.property.2.2.1⟩).val
  left_inv B := by
    dsimp only
    have heq :
        TauCeti.robinsonSchenstedKnuthEquiv.symm
            ⟨TauCeti.robinsonSchenstedKnuth B.toTwoLineArray,
              isTableauRows_robinsonSchenstedKnuth_toTwoLineArray_fst B,
              isTableauRows_robinsonSchenstedKnuth_toTwoLineArray_snd B,
              TauCeti.length_getD_robinsonSchenstedKnuth_fst B.toTwoLineArray⟩ =
          ⟨B.toTwoLineArray, sortedLE_map_toLex_toTwoLineArray B⟩ :=
      TauCeti.robinsonSchenstedKnuthEquiv.symm_apply_eq.mpr
        (Subtype.ext (TauCeti.robinsonSchenstedKnuthEquiv_apply_coe
          ⟨B.toTwoLineArray, sortedLE_map_toLex_toTwoLineArray B⟩).symm)
    rw [congrArg Subtype.val heq, ofTwoLineArray_toTwoLineArray]
  right_inv PQ := by
    let ws := TauCeti.robinsonSchenstedKnuthEquiv.symm ⟨PQ.val, PQ.property.1, PQ.property.2.1,
      PQ.property.2.2.1⟩
    have hrsk : TauCeti.robinsonSchenstedKnuth ws.val = PQ.val :=
      (TauCeti.robinsonSchenstedKnuthEquiv_apply_coe ws).symm.trans
        (congrArg Subtype.val (TauCeti.robinsonSchenstedKnuthEquiv.apply_symm_apply _))
    have hbdd : ∀ w ∈ ws.val, w.1 < p ∧ w.2 < q := fun w hw ↦
      ⟨PQ.property.2.2.2.2 w.1 (hrsk ▸
        (TauCeti.flatten_robinsonSchenstedKnuth_snd_perm ws.val).symm.subset
          (List.mem_map_of_mem hw)),
        PQ.property.2.2.2.1 w.2 (hrsk ▸
          (TauCeti.flatten_robinsonSchenstedKnuth_fst_perm ws.val).symm.subset
          (List.mem_map_of_mem hw))⟩
    exact Subtype.ext
      ((congrArg TauCeti.robinsonSchenstedKnuth
        (toTwoLineArray_ofTwoLineArray ws.property hbdd)).trans
        hrsk)

/-- Forward evaluation of `Matrix.rskRowsEquiv`. -/
@[simp, grind =]
theorem rskRowsEquiv_apply_coe {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    (rskRowsEquiv p q B : List (List ℕ) × List (List ℕ)) =
      TauCeti.robinsonSchenstedKnuth B.toTwoLineArray :=
  (rfl)

/-- Inverse evaluation of `Matrix.rskRowsEquiv`. -/
@[simp, grind =]
theorem rskRowsEquiv_symm_apply {p q : ℕ}
    (PQ : {PQ : List (List ℕ) × List (List ℕ) //
      PQ.1.IsTableauRows ∧ PQ.2.IsTableauRows ∧
        (∀ i, (PQ.1.getD i []).length = (PQ.2.getD i []).length) ∧
        (∀ x ∈ PQ.1.flatten, x < q) ∧ (∀ x ∈ PQ.2.flatten, x < p)}) :
    (rskRowsEquiv p q).symm PQ =
      ofTwoLineArray
        (TauCeti.robinsonSchenstedKnuthEquiv.symm ⟨PQ.val, PQ.property.1, PQ.property.2.1,
          PQ.property.2.2.1⟩).val :=
  (rfl)

/-- Under `Matrix.rskRowsEquiv`, transposing `B` swaps its insertion and recording tableaux. -/
theorem rskRowsEquiv_transpose_coe {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    (rskRowsEquiv q p Bᵀ : List (List ℕ) × List (List ℕ)) =
      (rskRowsEquiv p q B : List (List ℕ) × List (List ℕ)).swap :=
  robinsonSchenstedKnuth_transpose B

/-- Concrete non-symmetric `2 × 2` matrix witness `B = Matrix.of ![![1, 2], ![0, 1]]` (`B ≠ Bᵀ`)
verifying RSK matrix-transpose symmetry: `B` maps to `([[0, 1, 1, 1]], [[0, 0, 0, 1]])` and `Bᵀ`
maps to the swapped pair `([[0, 0, 0, 1]], [[0, 1, 1, 1]])`. -/
theorem robinsonSchenstedKnuth_oneTwoZeroOne :
    (Matrix.of ![![1, 2], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ) ≠
        (Matrix.of ![![1, 2], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ)ᵀ ∧
      TauCeti.robinsonSchenstedKnuth
          (Matrix.of ![![1, 2], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ).toTwoLineArray =
        ([[0, 1, 1, 1]], [[0, 0, 0, 1]]) ∧
      TauCeti.robinsonSchenstedKnuth
          ((Matrix.of ![![1, 2], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ)ᵀ).toTwoLineArray =
        (TauCeti.robinsonSchenstedKnuth
          (Matrix.of ![![1, 2], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ).toTwoLineArray).swap := by
  refine ⟨fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp at h01, ?_,
    robinsonSchenstedKnuth_transpose _⟩
  have harr : (Matrix.of ![![1, 2], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℕ).toTwoLineArray =
      ((([] ++ [(0, 0)]) ++ [(0, 1)]) ++ [(0, 1)]) ++ [(1, 1)] := by decide
  rw [harr, TauCeti.robinsonSchenstedKnuth_append_singleton,
    TauCeti.robinsonSchenstedKnuth_append_singleton,
    TauCeti.robinsonSchenstedKnuth_append_singleton,
    TauCeti.robinsonSchenstedKnuth_append_singleton, TauCeti.robinsonSchenstedKnuth_nil]
  simp [TauCeti.rowInsert_cons_of_eq_none, TauCeti.rowInsertIndex_cons_of_eq_none]

end Matrix
