module

public import PaperLib.Combinatorics.Young.SymplecticColumn
import PaperLib.Combinatorics.Young.SymplecticReduction

/-!
# Watanabe's Removal Subword on Single-Column Tableaux

This module implements Watanabe's removal subword (`Young.remCol`, `TauCeti.BoundedSSYT.rem`)
on single-column tableaux over `{1, …, 2n}`, establishing its recursive, containment, entrywise,
parity-swap symmetry, lower-bound, and initial-interval properties, factored onto the canonical
0-indexed removal operators in `PaperLib.Combinatorics.Young.SymplecticReduction`.

## Main declarations

- **Recursive removal subword**: `Young.remColRev`, `Young.remColRev_nil`,
  `Young.remColRev_singleton`, `Young.remColRev_cons_cons`, `Young.remCol`, `Young.remCol_def`,
  `Young.remCol_nil`, `Young.remCol_singleton`, `Young.remCol_append_pair`, `Young.remCol_sublist`,
  `Young.length_remCol_le`, `Young.even_length_remCol`, `Young.pairwise_lt_remCol`,
  `Young.mem_remCol_bounds`, `Young.remCol_nodup`.
- **Containment properties**: `Young.even_of_append_singleton_mem_remCol`,
  `Young.even_last_of_last_mem_remCol`, `Young.remCol_append_singleton_of_not_mem`,
  `Young.remCol_append_singleton_eq_of_odd`, `Young.remCol_append_singleton_of_odd`,
  `Young.remCol_append_pair_of_mem`, `Young.remCol_append_singleton_sublist`,
  `Young.remCol_take_sublist`.
- **Entrywise characterization, parity symmetry, and lower bounds**:
  `Young.remCol_eq_take_of_forall_not_mem`, `Young.mem_remCol_iff_mem_remCol_take_add_two`,
  `Young.getElem_mem_remCol_iff`, `Young.mem_remCol_iff_paritySwap_mem`,
  `Young.getElem_mem_remCol_iff_paritySwap_mem`,
  `Young.two_mul_le_add_length_remCol_take_of_odd`,
  `Young.two_mul_sub_le_length_remCol_take_of_odd`,
  `Young.two_mul_le_add_length_remCol_take_succ_of_even`,
  `Young.two_mul_sub_le_length_remCol_take_succ_of_even`.
- **Initial intervals and full removal**: `Young.remCol_range'_one_even`,
  `Young.remCol_range'_one_odd`, `Young.remCol_eq_self_iff`.
- **Tableau receiver methods**: `TauCeti.BoundedSSYT.rem`, `TauCeti.BoundedSSYT.rem_def`,
  `TauCeti.BoundedSSYT.rem_sublist`, `TauCeti.BoundedSSYT.even_length_rem`,
  `TauCeti.BoundedSSYT.mem_rem_iff_paritySwap_mem`.

## References

* H. Watanabe, *Crystal bases of modified quantum affine algebras of type $C_n$*, J. Comb. Algebra
  (2025), doi:10.4171/JCA/113, Sections 2.5 and 4.2.
* Olga Azenhas, *The inverse reduction map in the quantum Littlewood-Richardson bijection*,
  arXiv:2606.24840 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Young

/-! ### 0. List helpers -/

private theorem take_succ_eq_append {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private theorem take_add_two_eq_append {l : List ℕ} {i : ℕ} (hi : i + 1 < l.length) :
    l.take (i + 2) = l.take i ++ [l[i], l[i + 1]] := by
  rw [take_succ_eq_append hi, take_succ_eq_append (Nat.lt_of_succ_lt hi),
    List.append_assoc, List.singleton_append]

private theorem take_succ_pred_eq_append {l : List ℕ} {m : ℕ}
    (hm0 : 0 < m) (hm : m < l.length) :
    l.take m = l.take (m - 1) ++ [l[m - 1]'(by omega)] := by
  have h := take_succ_eq_append (l := l) (i := m - 1) (by omega)
  rwa [show m - 1 + 1 = m by omega] at h

private theorem take_succ_eq_take_pred_append_two {l : List ℕ} {m : ℕ}
    (hm0 : 0 < m) (hm : m < l.length) :
    l.take (m + 1) = l.take (m - 1) ++ [l[m - 1]'(by omega), l[m]] := by
  rw [take_succ_eq_append hm, take_succ_pred_eq_append hm0 hm,
    List.append_assoc, List.singleton_append]

private theorem range'_one_add (n m : ℕ) :
    List.range' 1 (n + m) = List.range' 1 n ++ List.range' (1 + n) m := by
  rw [← List.range'_append, Nat.one_mul]

/-! ### 1. Reversed-order and forward removal subword -/

/-- Auxiliary reversed-order recursion implementing Watanabe's removal subword from the right end
of a column list. -/
@[expose] def remColRev : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | y :: x :: r =>
    if Even y ∧ x + 1 = y ∧ y < 2 * (r.length + 2) - (remColRev r).length - 1 then
      y :: x :: remColRev r
    else
      remColRev (x :: r)

/-- Evaluation of `Young.remColRev` on the empty list. -/
@[simp]
theorem remColRev_nil : remColRev [] = [] := rfl

/-- Evaluation of `Young.remColRev` on a singleton list. -/
@[simp]
theorem remColRev_singleton (x : ℕ) : remColRev [x] = [] := rfl

/-- Recursive step of `Young.remColRev` on a list of length at least `2`. -/
theorem remColRev_cons_cons (y x : ℕ) (r : List ℕ) :
    remColRev (y :: x :: r) =
      if Even y ∧ x + 1 = y ∧ y < 2 * (r.length + 2) - (remColRev r).length - 1 then
        y :: x :: remColRev r
      else
        remColRev (x :: r) := rfl

/-- **Watanabe's removal subword** `remCol a` of a 1-based column list `a : List ℕ`. -/
@[expose] def remCol (a : List ℕ) : List ℕ :=
  (remColRev a.reverse).reverse

/-- Definitional formula for `Young.remCol`. -/
theorem remCol_def (a : List ℕ) : remCol a = (remColRev a.reverse).reverse := rfl

/-- Evaluation of `Young.remCol` on the empty list. -/
@[simp]
theorem remCol_nil : remCol [] = [] := by simp [remCol_def]

/-- Evaluation of `Young.remCol` on a singleton list. -/
@[simp]
theorem remCol_singleton (x : ℕ) : remCol [x] = [] := by simp [remCol_def]

/-- Recursive characterization of `Young.remCol` at the right end `pref ++ [x, y]`. -/
theorem remCol_append_pair (pref : List ℕ) (x y : ℕ) :
    remCol (pref ++ [x, y]) =
      if Even y ∧ x + 1 = y ∧ y < 2 * (pref.length + 2) - (remCol pref).length - 1 then
        remCol pref ++ [x, y]
      else
        remCol (pref ++ [x]) := by
  rw [remCol_def, remCol_def, remCol_def]
  have hrev2 : (pref ++ [x, y]).reverse = y :: x :: pref.reverse := by simp
  have hrev1 : (pref ++ [x]).reverse = x :: pref.reverse := by simp
  rw [hrev2, remColRev_cons_cons, List.length_reverse, List.length_reverse, hrev1]
  split_ifs <;> simp

private theorem remColRev_sublist (l : List ℕ) : (remColRev l).Sublist l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rcases l with _ | ⟨y, r₁⟩
    · simp
    · rcases r₁ with _ | ⟨x, r⟩
      · simp
      · rw [remColRev_cons_cons]
        split_ifs
        · exact ((ih r.length (by simp [← hn]) r rfl).cons_cons x).cons_cons y
        · exact (ih (x :: r).length (by simp [← hn]) (x :: r) rfl).cons y

/-- `remCol a` is a sublist of `a`. -/
theorem remCol_sublist (a : List ℕ) : (remCol a).Sublist a := by
  rw [remCol_def]
  simpa using (remColRev_sublist a.reverse).reverse

/-- The length of `remCol a` is at most `a.length`. -/
theorem length_remCol_le (a : List ℕ) : (remCol a).length ≤ a.length :=
  (remCol_sublist a).length_le

private theorem even_length_remColRev (l : List ℕ) : Even (remColRev l).length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rcases l with _ | ⟨y, r₁⟩
    · simp
    · rcases r₁ with _ | ⟨x, r⟩
      · simp
      · rw [remColRev_cons_cons]
        split_ifs
        · rcases ih r.length (by simp [← hn]) r rfl with ⟨m, hm⟩
          exact ⟨m + 1, by simp [hm]; omega⟩
        · exact ih (x :: r).length (by simp [← hn]) (x :: r) rfl

/-- The removal subword `remCol a` always has even length. -/
theorem even_length_remCol (a : List ℕ) : Even (remCol a).length := by
  rw [remCol_def, List.length_reverse]
  exact even_length_remColRev a.reverse

/-- If `a` is strictly increasing, then so is `remCol a`. -/
theorem pairwise_lt_remCol {a : List ℕ} (ha : a.Pairwise (· < ·)) :
    (remCol a).Pairwise (· < ·) :=
  ha.sublist (remCol_sublist a)

/-- If every element of `a` lies in `[1, 2n]`, then every element of `remCol a` lies in
`[1, 2n]`. -/
theorem mem_remCol_bounds {a : List ℕ} {n : ℕ} (ha : ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n) :
    ∀ x ∈ remCol a, 1 ≤ x ∧ x ≤ 2 * n :=
  fun x hx ↦ ha x ((remCol_sublist a).subset hx)

/-- If `a` has no duplicate entries, then `remCol a` has no duplicate entries. -/
theorem remCol_nodup {a : List ℕ} (ha : a.Nodup) : (remCol a).Nodup :=
  ha.sublist (remCol_sublist a)

/-! ### 2. Removal containment properties -/

/-- If `y ∈ remCol (pref ++ [y])` for a strictly increasing list `pref ++ [y]`, then `y` is
even. -/
theorem even_of_append_singleton_mem_remCol {pref : List ℕ} {y : ℕ}
    (ha : (pref ++ [y]).Pairwise (· < ·)) (hmem : y ∈ remCol (pref ++ [y])) : Even y := by
  rcases List.eq_nil_or_concat pref with rfl | ⟨pref₀, x, rfl⟩
  · simp at hmem
  · rw [List.concat_eq_append] at ha hmem
    rw [List.append_assoc, List.singleton_append, remCol_append_pair] at hmem
    split_ifs at hmem with hcond
    · exact hcond.1
    · have hy_sub : y ∈ pref₀ ++ [x] := (remCol_sublist (pref₀ ++ [x])).subset hmem
      have hlt := (List.pairwise_append.mp (by simpa [List.append_assoc] using ha)).2.2 y hy_sub
        y (List.mem_singleton_self y)
      exact absurd hlt (lt_irrefl y)

/-- If the last element of a nonempty strictly increasing column `a` belongs to `remCol a`, then
it is even. -/
theorem even_last_of_last_mem_remCol {a : List ℕ} (ha : a.Pairwise (· < ·)) (hne : a ≠ [])
    (hmem : a.getLast hne ∈ remCol a) : Even (a.getLast hne) := by
  have heq : a.dropLast ++ [a.getLast hne] = a := List.dropLast_append_getLast hne
  refine even_of_append_singleton_mem_remCol (heq.symm ▸ ha) ?_
  rwa [heq]

/-- If `y ∉ remCol (pref ++ [y])`, then `remCol (pref ++ [y]) = remCol pref`. -/
theorem remCol_append_singleton_of_not_mem {pref : List ℕ} {y : ℕ}
    (hnot : y ∉ remCol (pref ++ [y])) : remCol (pref ++ [y]) = remCol pref := by
  rcases List.eq_nil_or_concat pref with rfl | ⟨pref₀, x, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append,
      remCol_append_pair] at hnot ⊢
    split_ifs with hcond
    · exfalso; apply hnot; simp [hcond]
    · simp

/-- If `y` is odd, then appending `y` leaves `remCol` unchanged:
`remCol (pref ++ [y]) = remCol pref`. -/
theorem remCol_append_singleton_eq_of_odd {pref : List ℕ} {y : ℕ} (hodd : ¬ Even y) :
    remCol (pref ++ [y]) = remCol pref := by
  rcases List.eq_nil_or_concat pref with rfl | ⟨pref₀, x, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, remCol_append_pair]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hodd

/-- If `y` is odd and `(pref ++ [y]).Pairwise (· < ·)`, then `y ∉ remCol (pref ++ [y])` and
`remCol (pref ++ [y]) = remCol pref`. -/
theorem remCol_append_singleton_of_odd {pref : List ℕ} {y : ℕ}
    (ha : (pref ++ [y]).Pairwise (· < ·)) (hodd : ¬ Even y) :
    y ∉ remCol (pref ++ [y]) ∧ remCol (pref ++ [y]) = remCol pref := by
  have heq := remCol_append_singleton_eq_of_odd (pref := pref) hodd
  refine ⟨fun hmem ↦ ?_, heq⟩
  rw [heq] at hmem
  have hy_pref : y ∈ pref := (remCol_sublist pref).subset hmem
  have hlt := (List.pairwise_append.mp ha).2.2 y hy_pref y (List.mem_singleton_self y)
  exact (lt_irrefl y) hlt

/-- If `y ∈ remCol (pref ++ [x, y])` in a strictly increasing column `pref ++ [x, y]`, then
`Even y` and `remCol (pref ++ [x]) = remCol pref`. -/
theorem remCol_append_pair_of_mem {pref : List ℕ} {x y : ℕ}
    (ha : (pref ++ [x, y]).Pairwise (· < ·)) (hmem : y ∈ remCol (pref ++ [x, y])) :
    Even y ∧ remCol (pref ++ [x]) = remCol pref := by
  rw [remCol_append_pair] at hmem
  split_ifs at hmem with hcond
  · have hodd_x : ¬ Even x := by
      have h1 : Even (x + 1) := hcond.2.1 ▸ hcond.1
      rwa [Nat.even_add_one] at h1
    exact ⟨hcond.1, remCol_append_singleton_eq_of_odd hodd_x⟩
  · have hy_sub : y ∈ pref ++ [x] := (remCol_sublist (pref ++ [x])).subset hmem
    have ha' : ((pref ++ [x]) ++ [y]).Pairwise (· < ·) := by
      simpa [List.append_assoc] using ha
    have hlt := (List.pairwise_append.mp ha').2.2 y hy_sub y (List.mem_singleton_self y)
    exact absurd hlt (lt_irrefl y)

/-- Appending a single entry preserves `remCol` as a sublist. -/
theorem remCol_append_singleton_sublist (pref : List ℕ) (y : ℕ) :
    (remCol pref).Sublist (remCol (pref ++ [y])) := by
  rcases List.eq_nil_or_concat pref with rfl | ⟨pref₀, x, rfl⟩
  · simp
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, remCol_append_pair]
    split_ifs with hcond
    · have hodd_x : ¬ Even x := by
        have h1 : Even (x + 1) := hcond.2.1 ▸ hcond.1
        rwa [Nat.even_add_one] at h1
      rw [remCol_append_singleton_eq_of_odd hodd_x]
      exact List.sublist_append_left (remCol pref₀) [x, y]
    · exact List.Sublist.refl _

/-- For every `k ≤ a.length`, `remCol (a.take k)` is a sublist of `remCol a`. -/
theorem remCol_take_sublist (a : List ℕ) {k : ℕ} (hk : k ≤ a.length) :
    (remCol (a.take k)).Sublist (remCol a) := by
  have hgen : ∀ m : ℕ, k ≤ m → m ≤ a.length →
      (remCol (a.take k)).Sublist (remCol (a.take m)) := by
    intro m hkm hma
    induction m, hkm using Nat.le_induction with
    | base => exact List.Sublist.refl _
    | succ m _ ih =>
      have hm_lt : m < a.length := hma
      refine (ih (Nat.le_of_lt hm_lt)).trans ?_
      rw [take_succ_eq_append hm_lt]
      exact remCol_append_singleton_sublist (a.take m) a[m]
  simpa using hgen a.length hk le_rfl

/-! ### 3. Entrywise characterization, parity symmetry, and lower bounds -/

/-- If no element of `a` at index `≥ i` lies in `remCol a`, then `remCol a = remCol (a.take i)`. -/
theorem remCol_eq_take_of_forall_not_mem {a : List ℕ} {i : ℕ} (hi : i ≤ a.length)
    (hnot : ∀ j : ℕ, i ≤ j → (hj : j < a.length) → a[j] ∉ remCol a) :
    remCol a = remCol (a.take i) := by
  have hgen : ∀ m : ℕ, i ≤ m → m ≤ a.length → remCol (a.take m) = remCol (a.take i) := by
    intro m him hma
    induction m, him using Nat.le_induction with
    | base => rfl
    | succ m him' ih =>
      have hm_lt : m < a.length := hma
      have hnot_m : a[m] ∉ remCol (a.take (m + 1)) := fun hmem ↦
        hnot m him' hm_lt ((remCol_take_sublist a (Nat.succ_le_of_lt hm_lt)).subset hmem)
      rw [take_succ_eq_append hm_lt] at hnot_m ⊢
      rw [remCol_append_singleton_of_not_mem hnot_m, ih (Nat.le_of_lt hm_lt)]
  simpa using hgen a.length hi le_rfl

private theorem mem_remCol_take_succ_of_mem_take_add_one {a : List ℕ}
    (ha : a.Pairwise (· < ·)) {k m : ℕ} (hkm : k + 2 ≤ m) (hma : m < a.length)
    (hmem : a[k] ∈ remCol (a.take (m + 1))) : a[k] ∈ remCol (a.take m) := by
  have htake : a.take (m + 1) = a.take (m - 1) ++ [a[m - 1]'(by omega), a[m]] :=
    take_succ_eq_take_pred_append_two (by omega) hma
  have heq_m : a.take (m - 1) ++ [a[m - 1]'(by omega)] = a.take m :=
    (take_succ_pred_eq_append (by omega) hma).symm
  rw [htake, remCol_append_pair] at hmem
  split_ifs at hmem
  · rcases List.mem_append.mp hmem with hpref | hpair
    · have hsub := remCol_take_sublist (a.take m) (k := m - 1) (by
        rw [List.length_take_of_le (Nat.le_of_lt hma)]; omega)
      rw [List.take_take, Nat.min_eq_left (by omega)] at hsub
      exact hsub.subset hpref
    · have hk1 : a[k] < a[m - 1]'(by omega) :=
        (List.pairwise_iff_getElem.mp ha) k (m - 1) (by omega) (by omega) (by omega)
      have hk2 : a[k] < a[m] :=
        (List.pairwise_iff_getElem.mp ha) k m (by omega) hma (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      omega
  · rwa [heq_m] at hmem

/-- Membership of `a[k]` in `remCol a` depends only on the prefix `a.take (k + 2)`. -/
theorem mem_remCol_iff_mem_remCol_take_add_two {a : List ℕ} (ha : a.Pairwise (· < ·))
    {k : ℕ} (hk : k < a.length) : a[k] ∈ remCol a ↔ a[k] ∈ remCol (a.take (k + 2)) := by
  constructor
  · intro hmem
    have hdown : ∀ d : ℕ, k + 2 ≤ a.length - d →
        a[k] ∈ remCol (a.take (a.length - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa using hmem
      | succ d ih =>
        intro hd
        have heq : a.length - d = (a.length - (d + 1)) + 1 := by omega
        have hprev := ih (by omega)
        rw [heq] at hprev
        exact mem_remCol_take_succ_of_mem_take_add_one ha hd (by omega) hprev
    rcases le_or_gt (k + 2) a.length with hle | hgt
    · have hres := hdown (a.length - (k + 2)) (by omega)
      rwa [show a.length - (a.length - (k + 2)) = k + 2 by omega] at hres
    · rwa [List.take_of_length_le (by omega)]
  · intro hmem
    rcases le_or_gt (k + 2) a.length with hle | hgt
    · exact (remCol_take_sublist a hle).subset hmem
    · rwa [List.take_of_length_le (by omega)] at hmem

/-- Exact entrywise characterization of `a[i] ∈ remCol a` for a strictly increasing column `a`. -/
theorem getElem_mem_remCol_iff {a : List ℕ} (ha : a.Pairwise (· < ·)) {i : ℕ}
    (hi : i < a.length) :
    a[i] ∈ remCol a ↔
      (¬ Even a[i] ∧ ∃ hi1 : i + 1 < a.length,
        a[i + 1] = a[i] + 1 ∧
        a[i] < 2 * (i + 1) - (remCol (a.take i)).length) ∨
      (Even a[i] ∧ 0 < i ∧
        a[i] = a[i - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi) + 1 ∧
        a[i] < 2 * (i + 1) - (remCol (a.take (i - 1))).length - 1) := by
  rw [mem_remCol_iff_mem_remCol_take_add_two ha hi]
  by_cases heven : Even a[i]
  · have hmem_eq : a[i] ∈ remCol (a.take (i + 2)) ↔ a[i] ∈ remCol (a.take (i + 1)) := by
      rcases lt_or_ge (i + 1) a.length with hi1 | hi1
      · have hnot_cond : ¬ (Even a[i + 1] ∧ a[i] + 1 = a[i + 1] ∧
            a[i + 1] < 2 * ((a.take i).length + 2) - (remCol (a.take i)).length - 1) := by
          rintro ⟨he1, hsucc, _⟩
          have hodd : ¬ Even (a[i] + 1) := by rw [Nat.even_add_one]; exact not_not.mpr heven
          exact hodd (hsucc ▸ he1)
        rw [take_add_two_eq_append hi1, remCol_append_pair, ite_eq_right_iff.mpr (fun h ↦
          absurd h hnot_cond), ← take_succ_eq_append hi]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [hmem_eq]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [take_succ_eq_append hi, List.take_zero, List.nil_append]
      simp [heven]
    · have htake1 : a.take (i + 1) = a.take (i - 1) ++ [a[i - 1]'(by omega), a[i]] :=
        take_succ_eq_take_pred_append_two hi0 hi
      have hlen2 : (a.take (i - 1)).length + 2 = i + 1 := by
        rw [List.length_take_of_le (by omega)]; omega
      rw [htake1, remCol_append_pair, hlen2]
      split_ifs with hcond
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true, true_iff]
        exact Or.inr ⟨heven, hi0, hcond.2.1.symm, hcond.2.2⟩
      · have heq_take : a.take (i - 1) ++ [a[i - 1]'(by omega)] = a.take i :=
          (take_succ_pred_eq_append hi0 hi).symm
        have hnot : a[i] ∉ remCol (a.take (i - 1) ++ [a[i - 1]'(by omega)]) := by
          intro hm
          have hin : a[i] ∈ a.take i := heq_take ▸ (remCol_sublist _).subset hm
          rw [List.mem_take_iff_getElem] at hin
          rcases hin with ⟨j, hj, heqj⟩
          have hj' : j < i := lt_of_lt_of_le hj (Nat.min_le_left _ _)
          have hlt := (List.pairwise_iff_getElem.mp ha) j i (by omega) hi hj'
          omega
        simp only [hnot, false_iff, not_or, not_and]
        exact ⟨fun hodd ↦ absurd heven hodd, fun _ _ hsucc hlt ↦ hcond ⟨heven, hsucc.symm, hlt⟩⟩
  · rcases lt_or_ge (i + 1) a.length with hi1 | hi1
    · have hlen_take : (a.take i).length = i := List.length_take_of_le hi.le
      rw [take_add_two_eq_append hi1, remCol_append_pair, hlen_take]
      have hsub_le : (remCol (a.take i)).length ≤ i := by
        simpa [hlen_take] using length_remCol_le (a.take i)
      split_ifs with hcond
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true,
          true_iff]
        exact Or.inl ⟨heven, hi1, hcond.2.1.symm, by omega⟩
      · have hnot : a[i] ∉ remCol (a.take i ++ [a[i]]) :=
          (remCol_append_singleton_of_odd
            (by rw [← take_succ_eq_append hi]; exact ha.take) heven).1
        simp only [hnot, false_iff, not_or, not_and, not_exists]
        refine ⟨fun _ _ hsucc hlt ↦ hcond ⟨?_, hsucc.symm, ?_⟩, fun hev ↦ absurd hev heven⟩
        · rw [hsucc, Nat.even_add_one]; exact heven
        · omega
    · have heq_len : a.take (i + 2) = a.take (i + 1) := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have hnot : a[i] ∉ remCol (a.take (i + 2)) := by
        rw [heq_len, take_succ_eq_append hi]
        exact (remCol_append_singleton_of_odd
          (by rw [← take_succ_eq_append hi]; exact ha.take) heven).1
      simp only [hnot, false_iff, not_or, not_and, not_exists]
      exact ⟨fun _ hi1' ↦ absurd hi1' (by omega), fun hev ↦ absurd hev heven⟩

private theorem mem_remColRev_iff_paritySwap_mem (l : List ℕ) (x : ℕ) :
    x ∈ remColRev l ↔ Nat.paritySwap x ∈ remColRev l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rcases l with _ | ⟨y, r₁⟩
    · simp
    · rcases r₁ with _ | ⟨z, r⟩
      · simp
      · rw [remColRev_cons_cons]
        split_ifs with hcond
        · have ihr := ih r.length (by simp [← hn]) r rfl
          have hy_even : Even y := hcond.1
          have hzy : z + 1 = y := hcond.2.1
          have hz_odd : ¬ Even z := by
            have h1 : Even (z + 1) := hzy ▸ hy_even
            rwa [Nat.even_add_one] at h1
          have hswap_z : Nat.paritySwap z = y := by rw [Nat.paritySwap_apply_odd hz_odd, hzy]
          have hswap_y : Nat.paritySwap y = z := by rw [Nat.paritySwap_apply_even hy_even]; omega
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | rfl | hx)
            · right; left; exact hswap_y
            · left; exact hswap_z
            · right; right; exact ihr.mp hx
          · rintro (hsw_y | hsw_z | hsw_r)
            · rcases Nat.eq_zero_or_pos x with rfl | hx0
              · rw [Nat.paritySwap_apply_even Even.zero] at hsw_y; omega
              · have hx := (Nat.paritySwap_involutive_of_pos hx0).symm
                rw [hsw_y, hswap_y] at hx; right; left; exact hx
            · rcases Nat.eq_zero_or_pos x with rfl | hx0
              · rw [Nat.paritySwap_apply_even Even.zero] at hsw_z; omega
              · have hx := (Nat.paritySwap_involutive_of_pos hx0).symm
                rw [hsw_z, hswap_z] at hx; left; exact hx
            · right; right; exact ihr.mpr hsw_r
        · exact ih (z :: r).length (by simp [← hn]) (z :: r) rfl

/-- `x ∈ remCol a` if and only if `Nat.paritySwap x ∈ remCol a`. -/
theorem mem_remCol_iff_paritySwap_mem (a : List ℕ) (x : ℕ) :
    x ∈ remCol a ↔ Nat.paritySwap x ∈ remCol a := by
  rw [remCol_def]
  simpa only [List.mem_reverse] using mem_remColRev_iff_paritySwap_mem a.reverse x

/-- Entrywise parity-swap invariance: `a[i] ∈ remCol a ↔ Nat.paritySwap a[i] ∈ remCol a`. -/
theorem getElem_mem_remCol_iff_paritySwap_mem {a : List ℕ} {i : ℕ} (hi : i < a.length) :
    a[i] ∈ remCol a ↔ Nat.paritySwap a[i] ∈ remCol a :=
  mem_remCol_iff_paritySwap_mem a a[i]

private theorem map_sub_one_nodup {xs : List ℕ} (hnd : xs.Nodup) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    (xs.map (· - 1)).Nodup := by
  refine List.Nodup.map_on ?_ hnd
  intro x hx y hy hxy
  have hx1 := hpos x hx
  have hy1 := hpos y hy
  omega

private theorem map_sub_one_pairwise_gt {xs : List ℕ} (hpw : xs.Pairwise (· > ·))
    (hpos : ∀ x ∈ xs, 1 ≤ x) : (xs.map (· - 1)).Pairwise (· > ·) := by
  rw [List.pairwise_map]
  refine hpw.imp_of_mem fun {x y} hx hy hxy ↦ ?_
  have hx1 := hpos x hx
  have hy1 := hpos y hy
  omega

private theorem map_sub_one_pairwise_lt {xs : List ℕ} (hpw : xs.Pairwise (· < ·))
    (hpos : ∀ x ∈ xs, 1 ≤ x) : (xs.map (· - 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  refine hpw.imp_of_mem fun {x y} hx hy hxy ↦ ?_
  have hx1 := hpos x hx
  have hy1 := hpos y hy
  omega

private theorem toFinset_remColRev_map_sub_one :
    ∀ (xs : List ℕ), xs.Nodup → (∀ x ∈ xs, 1 ≤ x) →
      (remColRev xs).toFinset = (SymplecticTableau.remRevList (xs.map (· - 1))).image (· + 1) ∧
        (remColRev xs).length = (SymplecticTableau.remRevList (xs.map (· - 1))).card
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | y :: x :: r, hnd, hpos => by
    have hnd1 : (x :: r).Nodup := (List.nodup_cons.mp hnd).2
    have hnd2 : r.Nodup := (List.nodup_cons.mp hnd1).2
    have hpos1 : ∀ z ∈ x :: r, 1 ≤ z := fun z hz ↦ hpos z (List.mem_cons_of_mem _ hz)
    have hpos2 : ∀ z ∈ r, 1 ≤ z := fun z hz ↦ hpos1 z (List.mem_cons_of_mem _ hz)
    have ihr := toFinset_remColRev_map_sub_one r hnd2 hpos2
    have ih1 := toFinset_remColRev_map_sub_one (x :: r) hnd1 hpos1
    have hy1 : 1 ≤ y := hpos y List.mem_cons_self
    have hx1 : 1 ≤ x := hpos1 x List.mem_cons_self
    have hlen_le : (SymplecticTableau.remRevList (r.map (· - 1))).card ≤ r.length := by
      rw [← ihr.2]; exact (remColRev_sublist r).length_le
    have hcond_iff :
        (Even y ∧ x + 1 = y ∧ y < 2 * (r.length + 2) - (remColRev r).length - 1) ↔
        (¬ Even (y - 1) ∧ (x - 1) + 1 = y - 1 ∧
          y - 1 < 2 * ((r.map (· - 1)).length + 1) -
            (SymplecticTableau.remRevList (r.map (· - 1))).card) := by
      have hev : Even y ↔ ¬ Even (y - 1) := by
        rw [Nat.even_iff, Nat.even_iff]
        constructor <;> intro <;> omega
      rw [ihr.2, List.length_map]
      exact and_congr hev (and_congr (by constructor <;> intro <;> omega)
        (by constructor <;> intro <;> omega))
    rw [remColRev_cons_cons, List.map_cons, List.map_cons,
      SymplecticTableau.remRevList_cons_cons]
    by_cases h1 : Even y ∧ x + 1 = y ∧ y < 2 * (r.length + 2) - (remColRev r).length - 1
    · have h2 := hcond_iff.mp h1
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
      have htoF :
          (y :: x :: remColRev r).toFinset =
            (insert (x - 1) (insert (y - 1)
              (SymplecticTableau.remRevList (r.map (· - 1))))).image (· + 1) := by
        ext z
        simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_image, ihr.1]
        constructor
        · rintro (hzy | hzx | hz)
          · exact ⟨y - 1, Or.inr (Or.inl rfl), by omega⟩
          · exact ⟨x - 1, Or.inl rfl, by omega⟩
          · rcases hz with ⟨w, hw, rfl⟩
            exact ⟨w, Or.inr (Or.inr hw), rfl⟩
        · rintro ⟨w, (rfl | rfl | hw), rfl⟩
          · right; left; omega
          · left; omega
          · right; right; exact ⟨w, hw, rfl⟩
      have hnd_rem : (y :: x :: remColRev r).Nodup :=
        hnd.sublist (((remColRev_sublist r).cons_cons x).cons_cons y)
      refine ⟨htoF, ?_⟩
      rw [← List.toFinset_card_of_nodup hnd_rem, htoF,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
    · have h2 : ¬ (¬ Even (y - 1) ∧ (x - 1) + 1 = y - 1 ∧
          y - 1 < 2 * ((r.map (· - 1)).length + 1) -
            (SymplecticTableau.remRevList (r.map (· - 1))).card) :=
        mt hcond_iff.mpr h1
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
      exact ih1
termination_by xs => xs.length

private theorem eq_of_pairwise_gt_of_toFinset_eq {xs ys : List ℕ}
    (hx : xs.Pairwise (· > ·)) (hy : ys.Pairwise (· > ·)) (heq : xs.toFinset = ys.toFinset) :
    xs = ys :=
  (List.perm_of_nodup_nodup_toFinset_eq hx.nodup hy.nodup heq).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ absurd h1 (lt_asymm h2)) hx hy

private theorem sort_ge_map_sub_one {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    ((a.map (· - 1)).toFinset).sort (· ≥ ·) = a.reverse.map (· - 1) := by
  have hpw_sort : (((a.map (· - 1)).toFinset).sort (· ≥ ·)).Pairwise (· > ·) :=
    ((Finset.pairwise_sort _ (· ≥ ·)).and (Finset.sort_nodup _ _)).imp fun h ↦
      lt_of_le_of_ne h.1 h.2.symm
  have hpw_rev : (a.reverse.map (· - 1)).Pairwise (· > ·) := by
    have hrev : a.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr ha
    exact map_sub_one_pairwise_gt hrev fun x hx ↦ hpos x (List.mem_reverse.mp hx)
  refine eq_of_pairwise_gt_of_toFinset_eq hpw_sort hpw_rev ?_
  ext z
  simp

private theorem toFinset_remCol_eq {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (remCol a).toFinset =
      (SymplecticTableau.remFinset (a.map (· - 1)).toFinset).image (· + 1) := by
  rw [remCol_def, SymplecticTableau.remFinset_def, sort_ge_map_sub_one ha hpos,
    List.toFinset_reverse]
  have hnd : a.reverse.Nodup := List.nodup_reverse.mpr ha.nodup
  have hpos_rev : ∀ x ∈ a.reverse, 1 ≤ x := fun x hx ↦ hpos x (List.mem_reverse.mp hx)
  exact (toFinset_remColRev_map_sub_one a.reverse hnd hpos_rev).1

private theorem length_remCol_eq_card_remFinset {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (remCol a).length = (SymplecticTableau.remFinset (a.map (· - 1)).toFinset).card := by
  rw [← List.toFinset_card_of_nodup (remCol_nodup ha.nodup), toFinset_remCol_eq ha hpos,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

private theorem two_mul_le_remCol_combined {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    ∀ i : ℕ, (hi : i < a.length) →
      (¬ Even a[i] → 2 * (i + 1) ≤ a[i] + 1 + (remCol (a.take i)).length) ∧
      (Even a[i] → 2 * (i + 1) ≤ a[i] + (remCol (a.take (i + 1))).length) := by
  intro i hi
  have ha1 : (a.take (i + 1)).Pairwise (· < ·) := ha.take
  have hpos1 : ∀ x ∈ a.take (i + 1), 1 ≤ x := fun x hx ↦ hpos x (List.mem_of_mem_take hx)
  have hrev_pw : (a.take (i + 1)).reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr ha1
  have hpos_rev : ∀ x ∈ (a.take (i + 1)).reverse, 1 ≤ x :=
    fun x hx ↦ hpos1 x (List.mem_reverse.mp hx)
  have hxs_pw : ((a.take (i + 1)).reverse.map (· - 1)).Pairwise (· > ·) :=
    map_sub_one_pairwise_gt hrev_pw hpos_rev
  have htake_eq : a.take (i + 1) = a.take i ++ [a[i]] := take_succ_eq_append hi
  have hxs_eq : (a.take (i + 1)).reverse.map (· - 1) =
      (a[i] - 1) :: ((a.take i).reverse.map (· - 1)) := by
    rw [htake_eq, List.reverse_append]; simp
  rw [hxs_eq] at hxs_pw
  have ⟨hb1, hb2⟩ := SymplecticTableau.two_mul_pred_length_le_add_card_remRevList
    (a[i] - 1) ((a.take i).reverse.map (· - 1)) hxs_pw
  have hcard_eq : (SymplecticTableau.remRevList
      ((a[i] - 1) :: ((a.take i).reverse.map (· - 1)))).card =
      (remCol (a.take (i + 1))).length := by
    rw [← hxs_eq, remCol_def, List.length_reverse]
    exact (toFinset_remColRev_map_sub_one (a.take (i + 1)).reverse
      (List.nodup_reverse.mpr ha1.nodup) hpos_rev).2.symm
  have hlen_pref : ((a.take i).reverse.map (· - 1)).length = i := by
    rw [List.length_map, List.length_reverse, List.length_take_of_le hi.le]
  have ha_pos : 1 ≤ a[i] := hpos a[i] (List.getElem_mem hi)
  rw [hcard_eq, hlen_pref] at hb1 hb2
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · have hrem_eq : remCol (a.take (i + 1)) = remCol (a.take i) := by
      rw [htake_eq]; exact remCol_append_singleton_eq_of_odd hodd
    rw [hrem_eq] at hb1; omega
  · have hodd_sub : ¬ Even (a[i] - 1) := by rw [Nat.even_iff] at heven ⊢; omega
    have h2 := hb2 hodd_sub
    omega

/-- Lower bound on `(remCol (a.take i)).length` at an odd entry `a[i]`. -/
theorem two_mul_le_add_length_remCol_take_of_odd {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) {i : ℕ} (hi : i < a.length) (hodd : ¬ Even a[i]) :
    2 * (i + 1) ≤ a[i] + 1 + (remCol (a.take i)).length :=
  (two_mul_le_remCol_combined ha hpos i hi).1 hodd

/-- Subtraction form of `Young.two_mul_le_add_length_remCol_take_of_odd`. -/
theorem two_mul_sub_le_length_remCol_take_of_odd {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) {i : ℕ} (hi : i < a.length) (hodd : ¬ Even a[i]) :
    2 * (i + 1) - a[i] - 1 ≤ (remCol (a.take i)).length := by
  have h := two_mul_le_add_length_remCol_take_of_odd ha hpos hi hodd; omega

/-- Lower bound on `(remCol (a.take (i + 1))).length` at an even entry `a[i]`. -/
theorem two_mul_le_add_length_remCol_take_succ_of_even {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) {i : ℕ} (hi : i < a.length) (heven : Even a[i]) :
    2 * (i + 1) ≤ a[i] + (remCol (a.take (i + 1))).length :=
  (two_mul_le_remCol_combined ha hpos i hi).2 heven

/-- Subtraction form of `Young.two_mul_le_add_length_remCol_take_succ_of_even`. -/
theorem two_mul_sub_le_length_remCol_take_succ_of_even {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) {i : ℕ} (hi : i < a.length) (heven : Even a[i]) :
    2 * (i + 1) - a[i] ≤ (remCol (a.take (i + 1))).length := by
  have h := two_mul_le_add_length_remCol_take_succ_of_even ha hpos hi heven; omega

/-! ### 4. Initial intervals and full-removal characterization -/

private theorem range'_one_pairwise_lt (l : ℕ) : (List.range' 1 l).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j _ hj hij ↦ by simp; omega

private theorem range'_one_pos (l : ℕ) : ∀ x ∈ List.range' 1 l, 1 ≤ x := by
  intro x hx; rw [List.mem_range'] at hx; omega

private theorem range'_one_map_sub_one_toFinset (l : ℕ) :
    ((List.range' 1 l).map (· - 1)).toFinset = Finset.range l := by
  ext z
  simp only [List.mem_toFinset, List.mem_map, List.mem_range', Finset.mem_range]
  constructor
  · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩; omega
  · intro hz; exact ⟨z + 1, ⟨z, hz, by omega⟩, by omega⟩

/-- For even `l`, `remCol (List.range' 1 l) = List.range' 1 l`. -/
theorem remCol_range'_one_even {l : ℕ} (hl : Even l) :
    remCol (List.range' 1 l) = List.range' 1 l := by
  have hlen : (remCol (List.range' 1 l)).length = (List.range' 1 l).length := by
    rw [length_remCol_eq_card_remFinset (range'_one_pairwise_lt l) (range'_one_pos l),
      range'_one_map_sub_one_toFinset, SymplecticTableau.remFinset_range_of_even hl,
      Finset.card_range, List.length_range']
  exact (remCol_sublist (List.range' 1 l)).eq_of_length hlen

/-- For odd `l`, `remCol (List.range' 1 l) = List.range' 1 (l - 1)`. -/
theorem remCol_range'_one_odd {l : ℕ} (hl : ¬ Even l) :
    remCol (List.range' 1 l) = List.range' 1 (l - 1) := by
  have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦ hl (h0 ▸ Even.zero)
  have heq : List.range' 1 l = List.range' 1 (l - 1) ++ [l] := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, range'_one_add]
    simp [List.range', show 1 + (l - 1) = l by omega]
  have heven_prev : Even (l - 1) := by rw [Nat.even_iff] at hl ⊢; omega
  rw [heq, remCol_append_singleton_eq_of_odd hl, remCol_range'_one_even heven_prev]

/-- `remCol a = a` if and only if `a` has even length and `a = List.range' 1 a.length`. -/
theorem remCol_eq_self_iff {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    remCol a = a ↔ Even a.length ∧ a = List.range' 1 a.length := by
  constructor
  · intro heq
    let s := (a.map (· - 1)).toFinset
    have hnd_map : (a.map (· - 1)).Nodup := map_sub_one_nodup ha.nodup hpos
    have hcard_s : s.card = a.length := by
      simp [s, List.toFinset_card_of_nodup hnd_map]
    have hcard_rem : (SymplecticTableau.remFinset s).card = s.card := by
      rw [← length_remCol_eq_card_remFinset ha hpos, heq, hcard_s]
    have hrem_eq : SymplecticTableau.remFinset s = s :=
      Finset.eq_of_subset_of_card_le (SymplecticTableau.remFinset_subset s) hcard_rem.ge
    obtain ⟨hev, hrange⟩ := (SymplecticTableau.remFinset_eq_self_iff s).mp hrem_eq
    rw [hcard_s] at hev hrange
    refine ⟨hev, ?_⟩
    have hmap_eq : a.map (· - 1) = List.range a.length := by
      have hpw1 := map_sub_one_pairwise_lt ha hpos
      have hpw2 : (List.range a.length).Pairwise (· < ·) := List.pairwise_lt_range
      refine (List.perm_of_nodup_nodup_toFinset_eq hpw1.nodup hpw2.nodup ?_).eq_of_pairwise
        (fun _ _ _ _ h1 h2 ↦ absurd h1 (lt_asymm h2)) hpw1 hpw2
      ext z
      simpa [s] using Finset.ext_iff.mp hrange z
    have hmap2 : (a.map (· - 1)).map (· + 1) = a := by
      rw [List.map_map, List.map_congr_left (g := id) fun x hx ↦ by
        have := hpos x hx; dsimp only [Function.comp_apply, id_eq]; omega]
      simp
    rw [← hmap2, hmap_eq]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_range']
    omega
  · rintro ⟨heven, hr⟩
    conv_lhs => rw [hr]
    rw [remCol_range'_one_even heven, ← hr]

end Young

/-! ### 5. Removal receiver methods on `TauCeti.BoundedSSYT` -/

namespace TauCeti.BoundedSSYT

open Young

/-- The removal subword `T.rem` of a single-column bounded semistandard tableau `T`. -/
@[expose] def rem {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) : List ℕ :=
  remCol T.colList

/-- Definitional formula for `TauCeti.BoundedSSYT.rem`. -/
theorem rem_def {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.rem = remCol T.colList := rfl

/-- `T.rem` is a sublist of `T.colList`. -/
theorem rem_sublist {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.rem.Sublist T.colList :=
  remCol_sublist T.colList

/-- The removal subword `T.rem` has even length. -/
theorem even_length_rem {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    Even T.rem.length :=
  even_length_remCol T.colList

/-- Parity-swap invariance of membership in `T.rem`. -/
theorem mem_rem_iff_paritySwap_mem {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) (x : ℕ) :
    x ∈ T.rem ↔ Nat.paritySwap x ∈ T.rem :=
  Young.mem_remCol_iff_paritySwap_mem T.colList x

end TauCeti.BoundedSSYT
