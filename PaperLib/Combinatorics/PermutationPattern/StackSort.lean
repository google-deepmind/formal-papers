module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# West's Stack-Sorting Map and Knuth's 1973 Characterization

Computable implementation of West's recursive stack-sorting operator on linearly ordered lists
(`List.splitMax`, `List.stackSort`), finite symmetric groups (`Equiv.Perm.stackSort`,
`Equiv.Perm.IsStackSortable`), and nonempty pattern permutations (`PatternPerm.stackSort`,
`PatternPerm.IsStackSortable`), together with Knuth's 1973 characterization of 1-stack-sortable
permutations as precisely those avoiding `231`.

## Main declarations

- **List-level maximum splitting and stack-sorting (`List`)**:
  `List.splitMax`, `List.splitMax_nil`, `List.splitMax_singleton`, `List.splitMax_eq_none_iff`,
  `List.splitMax_ne_nil`, `List.splitMax_append_eq`, `List.splitMax_left_lt`,
  `List.splitMax_right_le`, `List.splitMax_right_lt_of_nodup`, `List.splitMax_left_length_lt`,
  `List.splitMax_right_length_lt`, `List.splitMax_append_max_append`, `List.stackSort`,
  `List.stackSort_nil`, `List.stackSort_singleton`, `List.stackSort_append_max_append`,
  `List.stackSort_eq_of_splitMax`, `List.perm_stackSort`, `List.length_stackSort`,
  `List.mem_stackSort`, `List.nodup_stackSort`, `List.stackSort_eq_self_of_pairwise_lt`,
  `List.pairwise_lt_append_stackSort_iff`, and `List.pairwise_lt_stackSort_iff`.
- **Permutation-level stack-sorting and Knuth's theorem (`Equiv.Perm`)**:
  `Equiv.Perm.stackSort`, `Equiv.Perm.map_finRange_stackSort`, `Equiv.Perm.stackSort_zero`,
  `Equiv.Perm.stackSort_one`, `Equiv.Perm.strictMono_stackSort_iff_eq_one`,
  `Equiv.Perm.map_finRange_eq_take_append_drop_last`,
  `Equiv.Perm.map_finRange_stackSort_eq_append`, `Equiv.Perm.IsStackSortable`,
  `Equiv.Perm.isStackSortable_def`, `Equiv.Perm.isStackSortable_iff`,
  `Equiv.Perm.isStackSortable_zero`, `Equiv.Perm.isStackSortable_one`,
  `Equiv.Perm.isStackSortable_one_one`,
  `Equiv.Perm.stackSort_eq_one_iff_avoidsPattern_perm231`, and
  `Equiv.Perm.isStackSortable_one_iff_avoidsPattern_perm231`.
- **Pattern-level stack-sorting (`PatternPerm`)**:
  `PatternPerm.stackSort`, `PatternPerm.size_stackSort`, `PatternPerm.perm_stackSort`,
  `PatternPerm.iterate_stackSort_eq_ofPerm`, `PatternPerm.size_iterate_stackSort`,
  `PatternPerm.IsStackSortable`, `PatternPerm.isStackSortable_def`,
  `PatternPerm.isStackSortable_iff`, `PatternPerm.isStackSortable_iff_perm`,
  `PatternPerm.stackSort_increasingPerm`, and
  `PatternPerm.isStackSortable_one_iff_avoids_perm231`.

## References

* John M. Campbell, *A lift of West's stack-sorting map to partition diagrams*, arXiv:2301.00926
  (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. List-level maximum splitting and stack-sorting -/

namespace List

section ListStackSort

variable {α : Type*} [LinearOrder α]

/-- Split a list at its first maximum element, returning `(L, some m, R)` with `L ++ m :: R = l`,
`∀ x ∈ L, x < m`, and `∀ x ∈ R, x ≤ m` (or `([], none, [])` when `l = []`). -/
@[expose] def splitMax : List α → List α × Option α × List α
  | [] => ([], none, [])
  | a :: t =>
    match splitMax t with
    | (_, none, _) => ([], some a, [])
    | (L, some m, R) => if m ≤ a then ([], some a, t) else (a :: L, some m, R)

@[simp, grind =] theorem splitMax_nil : ([] : List α).splitMax = ([], none, []) := rfl

@[simp, grind =] theorem splitMax_singleton (a : α) : [a].splitMax = ([], some a, []) := rfl

/-- The middle `Option` component of `l.splitMax` is `none` iff `l = []`. -/
theorem splitMax_eq_none_iff (l : List α) : l.splitMax.2.1 = none ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a t =>
    simp only [splitMax, List.cons_ne_nil, iff_false]
    cases t.splitMax with
    | mk L oR =>
      cases oR with
      | mk o R =>
        cases o with
        | none => simp
        | some m => dsimp only; split_ifs <;> simp

/-- Every nonempty list splits as `(L, some m, R)` under `List.splitMax`. -/
theorem splitMax_ne_nil {l : List α} (hl : l ≠ []) :
    ∃ L m R, l.splitMax = (L, some m, R) := by
  have hne : l.splitMax.2.1 ≠ none := mt (splitMax_eq_none_iff l).mp hl
  cases h : l.splitMax with
  | mk L oR =>
    cases oR with
    | mk o R =>
      cases o with
      | none => rw [h] at hne; exact absurd rfl hne
      | some m => exact ⟨L, m, R, rfl⟩

private theorem splitMax_spec : ∀ {l L R : List α} {m : α},
    l.splitMax = (L, some m, R) →
      L ++ m :: R = l ∧ (∀ x ∈ L, x < m) ∧ (∀ x ∈ R, x ≤ m)
  | [], _, _, _, h => by simp at h
  | a :: t, L, R, m, h => by
    simp only [splitMax] at h
    cases heq : t.splitMax with
    | mk L' oR =>
      cases oR with
      | mk o R' =>
        rw [heq] at h
        cases o with
        | none =>
          have ht : t = [] := (splitMax_eq_none_iff t).mp (by rw [heq])
          cases h
          exact ⟨by simp [ht], fun _ hx ↦ by simp at hx, fun _ hx ↦ by simp at hx⟩
        | some m' =>
          dsimp only at h
          have ⟨ih_cat, ih_L, ih_R⟩ := splitMax_spec heq
          split_ifs at h with hle
          · cases h
            refine ⟨rfl, fun _ hx ↦ by simp at hx, fun x hx ↦ ?_⟩
            rw [← ih_cat] at hx
            rcases List.mem_append.mp hx with hxL | hxMR
            · exact (ih_L x hxL).le.trans hle
            · rcases List.mem_cons.mp hxMR with rfl | hxR
              · exact hle
              · exact (ih_R x hxR).trans hle
          · cases h
            refine ⟨by simp [ih_cat], fun x hx ↦ ?_, ih_R⟩
            rcases List.mem_cons.mp hx with rfl | hxL
            · exact lt_of_not_ge hle
            · exact ih_L x hxL

/-- Reassembling `(L, some m, R) = l.splitMax` recovers `l`. -/
theorem splitMax_append_eq {l L R : List α} {m : α} (h : l.splitMax = (L, some m, R)) :
    L ++ m :: R = l :=
  (splitMax_spec h).1

/-- Every element to the left of the split maximum is strictly smaller than `m`. -/
theorem splitMax_left_lt {l L R : List α} {m : α} (h : l.splitMax = (L, some m, R))
    {x : α} (hx : x ∈ L) : x < m :=
  (splitMax_spec h).2.1 x hx

/-- Every element to the right of the split maximum is at most `m`. -/
theorem splitMax_right_le {l L R : List α} {m : α} (h : l.splitMax = (L, some m, R))
    {x : α} (hx : x ∈ R) : x ≤ m :=
  (splitMax_spec h).2.2 x hx

/-- In a duplicate-free list, every element to the right of the split maximum is strictly smaller
than `m`. -/
theorem splitMax_right_lt_of_nodup {l L R : List α} {m : α} (hnodup : l.Nodup)
    (h : l.splitMax = (L, some m, R)) {x : α} (hx : x ∈ R) : x < m := by
  have hcat : L ++ m :: R = l := splitMax_append_eq h
  rw [← hcat] at hnodup
  have hmR : m ∉ R := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  exact lt_of_le_of_ne (splitMax_right_le h hx) fun heq ↦ hmR (heq ▸ hx)

/-- The left sublist returned by `splitMax` has strictly smaller length than `l`. -/
theorem splitMax_left_length_lt {l L R : List α} {m : α} (h : l.splitMax = (L, some m, R)) :
    L.length < l.length := by
  have hlen := congrArg List.length (splitMax_append_eq h)
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- The right sublist returned by `splitMax` has strictly smaller length than `l`. -/
theorem splitMax_right_length_lt {l L R : List α} {m : α} (h : l.splitMax = (L, some m, R)) :
    R.length < l.length := by
  have hlen := congrArg List.length (splitMax_append_eq h)
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- Splitting a list `L ++ m :: R` where `L` is strictly below `m` and `R` is weakly below `m`
returns `(L, some m, R)`. -/
theorem splitMax_append_max_append (L R : List α) (m : α)
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x ≤ m) :
    (L ++ m :: R).splitMax = (L, some m, R) := by
  induction L with
  | nil =>
    cases R with
    | nil => rfl
    | cons b t =>
      rw [List.nil_append]
      obtain ⟨L', m', R', heq⟩ := splitMax_ne_nil (List.cons_ne_nil b t)
      have hm'_mem : m' ∈ b :: t := by
        have hcat := splitMax_append_eq heq
        rw [← hcat]
        simp
      have hm'_le : m' ≤ m := hR m' hm'_mem
      change (match (b :: t).splitMax with
        | (_, none, _) => ([], some m, [])
        | (L, some m', R) => if m' ≤ m then ([], some m, b :: t) else (m :: L, some m', R)) = _
      rw [heq]
      simp [hm'_le]
  | cons a L' ih =>
    have hL' : ∀ x ∈ L', x < m := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    have ha : a < m := hL a List.mem_cons_self
    simp only [List.cons_append, splitMax, ih hL']
    simp [not_le_of_gt ha]

/-- Fuel-bounded structural recursion for `List.stackSort` so kernel evaluation via `decide`
reduces directly without well-founded induction overhead. -/
@[expose] def stackSortAux : ℕ → List α → List α
  | 0, _ => []
  | fuel + 1, l =>
    match l.splitMax with
    | (_, none, _) => []
    | (L, some m, R) => stackSortAux fuel L ++ stackSortAux fuel R ++ [m]

private theorem stackSortAux_eq_of_le :
    ∀ {fuel₁ fuel₂ : ℕ} {l : List α}, l.length ≤ fuel₁ → l.length ≤ fuel₂ →
      stackSortAux fuel₁ l = stackSortAux fuel₂ l
  | 0, fuel₂, l, h1, _ => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)
    subst hl
    cases fuel₂ with
    | zero => rfl
    | succ f₂ => simp [stackSortAux]
  | f₁ + 1, 0, l, _, h2 => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)
    subst hl
    simp [stackSortAux]
  | f₁ + 1, f₂ + 1, l, h1, h2 => by
    cases hl : l with
    | nil => simp [stackSortAux]
    | cons a t =>
      have hne : l ≠ [] := hl ▸ List.cons_ne_nil a t
      obtain ⟨L, m, R, hs⟩ := splitMax_ne_nil hne
      have hL1 : L.length ≤ f₁ := by
        have := splitMax_left_length_lt hs; omega
      have hL2 : L.length ≤ f₂ := by
        have := splitMax_left_length_lt hs; omega
      have hR1 : R.length ≤ f₁ := by
        have := splitMax_right_length_lt hs; omega
      have hR2 : R.length ≤ f₂ := by
        have := splitMax_right_length_lt hs; omega
      simp only [stackSortAux, ← hl, hs]
      rw [stackSortAux_eq_of_le hL1 hL2, stackSortAux_eq_of_le hR1 hR2]

/-- West's recursive stack-sorting map on linearly ordered lists: `[] ↦ []` and
`(L, some m, R) ↦ L.stackSort ++ R.stackSort ++ [m]`. -/
@[expose] def stackSort (l : List α) : List α := stackSortAux l.length l

@[simp, grind =] theorem stackSort_nil : ([] : List α).stackSort = [] := rfl

@[simp, grind =] theorem stackSort_singleton (a : α) : [a].stackSort = [a] := rfl

/-- Recursive splitting equation for `List.stackSort` on `L ++ m :: R`. -/
theorem stackSort_append_max_append (L R : List α) (m : α)
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x ≤ m) :
    (L ++ m :: R).stackSort = L.stackSort ++ R.stackSort ++ [m] := by
  have hlen : (L ++ m :: R).length = L.length + R.length + 1 := by simp; omega
  change stackSortAux (L ++ m :: R).length (L ++ m :: R) =
    stackSortAux L.length L ++ stackSortAux R.length R ++ [m]
  rw [hlen, stackSortAux, splitMax_append_max_append L R m hL hR]
  dsimp only
  rw [stackSortAux_eq_of_le (l := L) (by omega) le_rfl,
    stackSortAux_eq_of_le (l := R) (by omega) le_rfl]

/-- If `l.splitMax = (L, some m, R)`, then `l.stackSort = L.stackSort ++ R.stackSort ++ [m]`. -/
theorem stackSort_eq_of_splitMax {l L R : List α} {m : α} (h : l.splitMax = (L, some m, R)) :
    l.stackSort = L.stackSort ++ R.stackSort ++ [m] := by
  rw [← splitMax_append_eq h]
  exact stackSort_append_max_append L R m
    (fun _ hx ↦ splitMax_left_lt h hx) (fun _ hx ↦ splitMax_right_le h hx)

/-- `l.stackSort` is always a permutation of `l`. -/
theorem perm_stackSort (l : List α) : l.stackSort.Perm l := by
  match h : l.splitMax with
  | (_, none, _) =>
    have hl : l = [] := (splitMax_eq_none_iff l).mp (by rw [h])
    subst hl; simp
  | (L, some m, R) =>
    have hLlen : L.length < l.length := splitMax_left_length_lt h
    have hRlen : R.length < l.length := splitMax_right_length_lt h
    have hcat : L ++ m :: R = l := splitMax_append_eq h
    have hLlt : ∀ x ∈ L, x < m := fun _ hx ↦ splitMax_left_lt h hx
    have hRle : ∀ x ∈ R, x ≤ m := fun _ hx ↦ splitMax_right_le h hx
    rw [← hcat, stackSort_append_max_append L R m hLlt hRle]
    have ihL := perm_stackSort L
    have ihR := perm_stackSort R
    calc
      L.stackSort ++ R.stackSort ++ [m]
          ~ L ++ R ++ [m] := ((ihL.append ihR).append_right [m])
      _ ~ L ++ [m] ++ R := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left L List.perm_append_comm
      _ = L ++ m :: R := by simp
termination_by l.length

@[simp, grind =] theorem length_stackSort (l : List α) : l.stackSort.length = l.length :=
  (perm_stackSort l).length_eq

@[simp, grind =] theorem mem_stackSort {l : List α} {x : α} : x ∈ l.stackSort ↔ x ∈ l :=
  (perm_stackSort l).mem_iff

/-- Stack-sorting preserves duplicate-freeness. -/
theorem nodup_stackSort {l : List α} (h : l.Nodup) : l.stackSort.Nodup :=
  (perm_stackSort l).nodup_iff.mpr h

/-- A strictly increasing list is fixed by `List.stackSort`. -/
theorem stackSort_eq_self_of_pairwise_lt {l : List α} (hpw : l.Pairwise (· < ·)) :
    l.stackSort = l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton L m ih =>
    have hpw_split := List.pairwise_append.mp hpw
    have hL : ∀ x ∈ L, x < m := fun x hx ↦ hpw_split.2.2 x hx m List.mem_cons_self
    have hss := stackSort_append_max_append L [] m hL (fun _ hx ↦ absurd hx (List.not_mem_nil))
    simp only [stackSort_nil, List.append_nil] at hss
    simpa [ih hpw_split.1] using hss

/-- Intermediate splitting characterization of strict sortedness of
`L.stackSort ++ R.stackSort ++ [m]`. -/
theorem pairwise_lt_append_stackSort_iff {l L R : List α} {m : α}
    (hl : l.Nodup) (h : l.splitMax = (L, some m, R)) :
    (L.stackSort ++ R.stackSort ++ [m]).Pairwise (· < ·) ↔
      L.stackSort.Pairwise (· < ·) ∧ R.stackSort.Pairwise (· < ·) ∧
        ∀ x ∈ L, ∀ y ∈ R, x < y := by
  have hL : ∀ x ∈ L.stackSort, x < m := fun x hx ↦
    splitMax_left_lt h (mem_stackSort.mp hx)
  have hR : ∀ y ∈ R.stackSort, y < m := fun y hy ↦
    splitMax_right_lt_of_nodup hl h (mem_stackSort.mp hy)
  rw [List.append_assoc, List.pairwise_append, List.pairwise_append]
  simp only [List.pairwise_singleton, mem_stackSort, List.mem_append, List.mem_singleton, true_and]
  constructor
  · rintro ⟨hpL, ⟨hpR, _⟩, hcross⟩
    exact ⟨hpL, hpR, fun x hx y hy ↦ hcross x hx y (Or.inl hy)⟩
  · rintro ⟨hpL, hpR, hcross⟩
    refine ⟨hpL, ⟨hpR, fun y hy z hz ↦ ?_⟩, fun x hx z hz ↦ ?_⟩
    · cases hz; exact hR y (mem_stackSort.mpr hy)
    · rcases hz with hzR | rfl
      · exact hcross x hx z hzR
      · exact hL x (mem_stackSort.mpr hx)

private theorem no231_append_cons_iff {L R : List α} {m : α}
    (hnodup : (L ++ m :: R).Nodup)
    (hL : ∀ x ∈ L, x < m) (hR : ∀ y ∈ R, y < m) :
    (∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < (L ++ m :: R).length),
      ¬ ((L ++ m :: R)[k] < (L ++ m :: R)[i] ∧ (L ++ m :: R)[i] < (L ++ m :: R)[j])) ↔
    (∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < L.length),
      ¬ (L[k] < L[i] ∧ L[i] < L[j])) ∧
    (∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < R.length),
      ¬ (R[k] < R[i] ∧ R[i] < R[j])) ∧
    (∀ x ∈ L, ∀ y ∈ R, x < y) := by
  have hlen : (L ++ m :: R).length = L.length + 1 + R.length := by
    simp [List.length_append, List.length_cons]; omega
  have get_L : ∀ (i : ℕ) (hi : i < L.length),
      (L ++ m :: R)[i]'(by omega) = L[i] := fun i hi ↦
    List.getElem_append_left hi
  have get_m : (L ++ m :: R)[L.length]'(by omega) = m := by simp
  have get_R : ∀ (i : ℕ) (hi : i < R.length),
      (L ++ m :: R)[L.length + 1 + i]'(by omega) = R[i] := fun i hi ↦ by
    rw [List.getElem_append_right (show L.length ≤ L.length + 1 + i by omega)]
    simp [show L.length + 1 + i - L.length = i + 1 by omega]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro i j k hij hjk hk hbad
      refine hall i j k hij hjk (by omega) ?_
      simpa only [get_L i (by omega), get_L j (by omega), get_L k hk] using hbad
    · intro i j k hij hjk hk hbad
      refine hall (L.length + 1 + i) (L.length + 1 + j) (L.length + 1 + k)
        (by omega) (by omega) (by omega) ?_
      simpa only [get_R i (by omega), get_R j (by omega), get_R k hk] using hbad
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have hne : L[i] ≠ R[k] := fun heq ↦
        (List.nodup_append.mp hnodup).2.2 L[i] (List.getElem_mem hi) R[k]
          (List.mem_cons_of_mem m (List.getElem_mem hk)) heq
      have hnot : ¬ R[k] < L[i] := fun hlt ↦ by
        refine hall i L.length (L.length + 1 + k) hi (by omega) (by omega) ?_
        rw [get_L i hi, get_m, get_R k hk]
        exact ⟨hlt, hL _ (List.getElem_mem hi)⟩
      exact lt_of_le_of_ne (not_lt.mp hnot) hne
  · rintro ⟨hnoL, hnoR, hcross⟩ i j k hij hjk hk ⟨hki, hij_val⟩
    rcases lt_trichotomy k L.length with hkL | hkL | hkL
    · exact hnoL i j k hij hjk hkL
        ⟨by simpa only [get_L k hkL, get_L i (by omega)] using hki,
         by simpa only [get_L i (by omega), get_L j (by omega)] using hij_val⟩
    · subst hkL
      have hiL : i < L.length := hij.trans hjk
      rw [get_L i hiL, get_m] at hki
      exact (hL _ (List.getElem_mem hiL)).not_gt hki
    · obtain ⟨k', hk'_eq⟩ : ∃ k', k = L.length + 1 + k' := ⟨k - (L.length + 1), by omega⟩
      subst hk'_eq
      have hk' : k' < R.length := by omega
      have hRk' : (L ++ m :: R)[L.length + 1 + k']'hk = R[k'] := get_R k' hk'
      rcases lt_trichotomy i L.length with hiL | hiL | hiL
      · have hlt := hcross L[i] (List.getElem_mem hiL) R[k'] (List.getElem_mem hk')
        rw [← get_L i hiL, ← hRk'] at hlt
        exact hlt.not_gt hki
      · subst hiL
        obtain ⟨j', hj'_eq⟩ : ∃ j', j = L.length + 1 + j' := ⟨j - (L.length + 1), by omega⟩
        subst hj'_eq
        have hj' : j' < R.length := by omega
        rw [get_m, get_R j' hj'] at hij_val
        exact (hR _ (List.getElem_mem hj')).not_gt hij_val
      · obtain ⟨i', hi'_eq⟩ : ∃ i', i = L.length + 1 + i' := ⟨i - (L.length + 1), by omega⟩
        obtain ⟨j', hj'_eq⟩ : ∃ j', j = L.length + 1 + j' := ⟨j - (L.length + 1), by omega⟩
        subst hi'_eq hj'_eq
        exact hnoR i' j' k' (by omega) (by omega) hk'
          ⟨by simpa only [get_R k' hk', get_R i' (by omega)] using hki,
           by simpa only [get_R i' (by omega), get_R j' (by omega)] using hij_val⟩

/-- Knuth's list characterization: for a duplicate-free list `l`, `l.stackSort` is strictly
increasing iff `l` avoids the `231` pattern `l[k] < l[i] < l[j]` for `i < j < k`. -/
theorem pairwise_lt_stackSort_iff {l : List α} (hl : l.Nodup) :
    l.stackSort.Pairwise (· < ·) ↔
      ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < l.length),
        ¬ (l[k] < l[i] ∧ l[i] < l[j]) := by
  match h : l.splitMax with
  | (_, none, _) =>
    have hl_nil : l = [] := (splitMax_eq_none_iff l).mp (by rw [h])
    subst hl_nil
    simp
  | (L, some m, R) =>
    have hLlen : L.length < l.length := splitMax_left_length_lt h
    have hRlen : R.length < l.length := splitMax_right_length_lt h
    have hcat : L ++ m :: R = l := splitMax_append_eq h
    have hLlt : ∀ x ∈ L, x < m := fun _ hx ↦ splitMax_left_lt h hx
    have hRlt : ∀ x ∈ R, x < m := fun _ hx ↦ splitMax_right_lt_of_nodup hl h hx
    have hRle : ∀ x ∈ R, x ≤ m := fun _ hx ↦ splitMax_right_le h hx
    have hnodup_cat : (L ++ m :: R).Nodup := hcat.symm ▸ hl
    have hnodupL : L.Nodup := (List.nodup_append.mp hnodup_cat).1
    have hnodupR : R.Nodup := ((List.nodup_append.mp hnodup_cat).2.1).of_cons
    have ihL := pairwise_lt_stackSort_iff hnodupL
    have ihR := pairwise_lt_stackSort_iff hnodupR
    have hss : l.stackSort = L.stackSort ++ R.stackSort ++ [m] := by
      rw [← hcat, stackSort_append_max_append L R m hLlt hRle]
    rw [hss, pairwise_lt_append_stackSort_iff hl h, ihL, ihR,
      ← no231_append_cons_iff hnodup_cat hLlt hRlt]
    subst hcat
    rfl
termination_by l.length

end ListStackSort

end List

/-! ### 2. Permutation-level stack-sorting and Knuth's 1973 theorem -/

namespace Equiv.Perm

section PermStackSort

/-- West's computable stack-sorting operator on `Equiv.Perm (Fin n)`. -/
@[expose] def stackSort {n : ℕ} (p : Perm (Fin n)) : Perm (Fin n) :=
  let w : List (Fin n) := ((List.finRange n).map p).stackSort
  have hmap_perm : ((List.finRange n).map p).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map p.injective)
        (List.nodup_finRange n)).mpr fun x ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨p.symm x, p.apply_symm_apply x⟩⟩
  have hperm : w.Perm (List.finRange n) := (List.perm_stackSort _).trans hmap_perm
  have hlen : w.length = n := hperm.length_eq.trans List.length_finRange
  have hnodup : w.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hmem : ∀ v : Fin n, v ∈ w := fun v ↦ hperm.mem_iff.mpr (List.mem_finRange v)
  { toFun := fun i ↦ w[i.val]'(i.isLt.trans_eq hlen.symm)
    invFun := fun v ↦ ⟨w.idxOf v, (List.idxOf_lt_length_iff.mpr (hmem v)).trans_eq hlen⟩
    left_inv := fun i ↦ Fin.ext (hnodup.idxOf_getElem i.val (i.isLt.trans_eq hlen.symm))
    right_inv := fun v ↦ List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem v)) }

/-- The one-line word of `p.stackSort` equals `((List.finRange n).map p).stackSort`. -/
theorem map_finRange_stackSort {n : ℕ} (p : Perm (Fin n)) :
    (List.finRange n).map p.stackSort = ((List.finRange n).map p).stackSort := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

/-- Stack-sorting on `Fin 0` fixes the unique permutation. -/
theorem stackSort_zero (p : Perm (Fin 0)) : p.stackSort = 1 :=
  Subsingleton.elim _ _

/-- Stack-sorting fixes the identity permutation on `Fin n`. -/
@[simp] theorem stackSort_one (n : ℕ) : (1 : Perm (Fin n)).stackSort = 1 := by
  refine Equiv.ext fun i ↦ ?_
  have hmap : (List.finRange n).map (1 : Perm (Fin n)) = List.finRange n := by simp
  have hpw : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h
  have hss : ((List.finRange n).map (1 : Perm (Fin n)).stackSort) = List.finRange n := by
    rw [map_finRange_stackSort, hmap, List.stackSort_eq_self_of_pairwise_lt hpw]
  have hget := congrArg (fun l : List (Fin n) ↦ l[i.val]?) hss
  simpa [List.getElem?_eq_getElem] using hget

/-- `p.stackSort` is strictly monotone iff `p.stackSort = 1`. -/
theorem strictMono_stackSort_iff_eq_one {n : ℕ} (p : Perm (Fin n)) :
    StrictMono p.stackSort ↔ p.stackSort = 1 :=
  ⟨fun h ↦ Equiv.ext fun i ↦ congrFun h.eq_id i, fun h ↦ h ▸ strictMono_id⟩

/-- Every permutation `p : Perm (Fin (n + 1))` has one-line word splitting around `Fin.last n`
via `take` and `drop` at `p.symm (Fin.last n)`. -/
theorem map_finRange_eq_take_append_drop_last {n : ℕ} (p : Perm (Fin (n + 1))) :
    (List.finRange (n + 1)).map p =
      ((List.finRange (n + 1)).map p).take (p.symm (Fin.last n)).val ++
        Fin.last n ::
          ((List.finRange (n + 1)).map p).drop ((p.symm (Fin.last n)).val + 1) := by
  let w := (List.finRange (n + 1)).map p
  let k := (p.symm (Fin.last n)).val
  have hk : k < w.length := by simpa [w] using (p.symm (Fin.last n)).isLt
  have hget : w[k]'hk = Fin.last n := by simp [w, k]
  calc
    w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
    _ = w.take k ++ w[k]'hk :: w.drop (k + 1) := by rw [List.drop_eq_getElem_cons hk]
    _ = w.take k ++ Fin.last n :: w.drop (k + 1) := by rw [hget]

/-- Splitting recursion for `Equiv.Perm.stackSort` matching `s(L n R) = s(L) s(R) n`. -/
theorem map_finRange_stackSort_eq_append {n : ℕ} (p : Perm (Fin (n + 1)))
    {L R : List (Fin (n + 1))}
    (hsplit : (List.finRange (n + 1)).map p = L ++ Fin.last n :: R) :
    (List.finRange (n + 1)).map p.stackSort = L.stackSort ++ R.stackSort ++ [Fin.last n] := by
  have hnodup : (L ++ Fin.last n :: R).Nodup := by
    rw [← hsplit]
    exact (List.nodup_finRange (n + 1)).map p.injective
  have hL : ∀ x ∈ L, x < Fin.last n := fun x hx ↦ by
    have hne : x ≠ Fin.last n := fun heq ↦
      ((List.nodup_append.mp hnodup).2.2 x hx (Fin.last n) List.mem_cons_self) heq
    exact lt_of_le_of_ne (Fin.le_last x) hne
  have hR : ∀ y ∈ R, y ≤ Fin.last n := fun y _ ↦ Fin.le_last y
  rw [map_finRange_stackSort, hsplit, List.stackSort_append_max_append L R (Fin.last n) hL hR]

/-- A permutation `p : Perm (Fin n)` is `t`-stack-sortable when `t` iterations of `stackSort`
yield the identity permutation `1`. -/
@[expose] def IsStackSortable {n : ℕ} (t : ℕ) (p : Perm (Fin n)) : Prop :=
  stackSort^[t] p = 1

theorem isStackSortable_def {n : ℕ} (t : ℕ) (p : Perm (Fin n)) :
    p.IsStackSortable t ↔ stackSort^[t] p = 1 := Iff.rfl

@[simp, grind =] theorem isStackSortable_iff {n : ℕ} (t : ℕ) (p : Perm (Fin n)) :
    p.IsStackSortable t ↔ stackSort^[t] p = 1 := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsStackSortable`. -/
instance instDecidableIsStackSortable {n : ℕ} (t : ℕ) (p : Perm (Fin n)) :
    Decidable (p.IsStackSortable t) :=
  inferInstanceAs (Decidable (stackSort^[t] p = 1))

/-- Every permutation on `Fin 0` is `t`-stack-sortable. -/
theorem isStackSortable_zero (t : ℕ) (p : Perm (Fin 0)) : p.IsStackSortable t :=
  Subsingleton.elim _ _

/-- The identity permutation is `t`-stack-sortable for every `t : ℕ`. -/
theorem isStackSortable_one (n t : ℕ) : (1 : Perm (Fin n)).IsStackSortable t := by
  rw [isStackSortable_iff]
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, stackSort_one]

/-- The identity permutation is `1`-stack-sortable. -/
theorem isStackSortable_one_one (n : ℕ) : (1 : Perm (Fin n)).IsStackSortable 1 :=
  isStackSortable_one n 1

private theorem pairwise_lt_map_finRange_iff {n : ℕ} (f : Fin n → Fin n) :
    ((List.finRange n).map f).Pairwise (· < ·) ↔ StrictMono f := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij
    have hi : i.val < ((List.finRange n).map f).length := by simp
    have hj : j.val < ((List.finRange n).map f).length := by simp
    simpa using h i.val j.val hi hj hij
  · intro h i j hi hj hij
    simp only [List.length_map, List.length_finRange] at hi hj
    simpa using h (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij)

/-- Knuth's theorem (1973): `p.stackSort = 1` iff `p` avoids `231`. -/
theorem stackSort_eq_one_iff_avoidsPattern_perm231 {n : ℕ} (p : Perm (Fin n)) :
    p.stackSort = 1 ↔ p.AvoidsPattern PatternPerm.perm231 := by
  rw [← strictMono_stackSort_iff_eq_one, ← pairwise_lt_map_finRange_iff,
    map_finRange_stackSort,
    List.pairwise_lt_stackSort_iff ((List.nodup_finRange n).map p.injective),
    avoidsPattern_perm231_iff]
  simp only [List.length_map, List.length_finRange]
  constructor
  · intro h i j k hij hjk
    simpa using h i.val j.val k.val hij hjk k.isLt
  · intro h i j k hij hjk hk
    have hi : i < n := hij.trans (hjk.trans hk)
    have hj : j < n := hjk.trans hk
    simpa using h ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk

/-- Knuth's theorem (1973): `p` is 1-stack-sortable iff `p` avoids `231`. -/
theorem isStackSortable_one_iff_avoidsPattern_perm231 {n : ℕ} (p : Perm (Fin n)) :
    p.IsStackSortable 1 ↔ p.AvoidsPattern PatternPerm.perm231 := by
  rw [isStackSortable_iff, Function.iterate_one]
  exact stackSort_eq_one_iff_avoidsPattern_perm231 p

end PermStackSort

end Equiv.Perm

/-! ### 3. Pattern-level stack-sorting -/

namespace PatternPerm

section PatternStackSort

/-- West's stack-sorting map lifted to `PatternPerm`. -/
@[expose] def stackSort (π : PatternPerm) : PatternPerm :=
  ofPerm π.size_pos π.perm.stackSort

@[simp, grind =] theorem size_stackSort (π : PatternPerm) : π.stackSort.size = π.size := rfl

@[simp, grind =] theorem perm_stackSort (π : PatternPerm) :
    π.stackSort.perm = π.perm.stackSort := rfl

/-- Iterated `PatternPerm.stackSort` preserves size and lifts `Equiv.Perm.stackSort`. -/
theorem iterate_stackSort_eq_ofPerm (π : PatternPerm) (t : ℕ) :
    stackSort^[t] π = ofPerm π.size_pos (Equiv.Perm.stackSort^[t] π.perm) := by
  induction t generalizing π with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih π.stackSort

@[simp, grind =] theorem size_iterate_stackSort (π : PatternPerm) (t : ℕ) :
    (stackSort^[t] π).size = π.size := by
  rw [iterate_stackSort_eq_ofPerm, size_ofPerm]

/-- A pattern `π` is `t`-stack-sortable when `t` iterations of `stackSort` yield the increasing
permutation of size `π.size`. -/
@[expose] def IsStackSortable (t : ℕ) (π : PatternPerm) : Prop :=
  stackSort^[t] π = increasingPerm π.size π.size_pos

theorem isStackSortable_def (t : ℕ) (π : PatternPerm) :
    π.IsStackSortable t ↔ stackSort^[t] π = increasingPerm π.size π.size_pos := Iff.rfl

@[simp, grind =] theorem isStackSortable_iff (t : ℕ) (π : PatternPerm) :
    π.IsStackSortable t ↔ stackSort^[t] π = increasingPerm π.size π.size_pos := Iff.rfl

/-- Computable decidability of `PatternPerm.IsStackSortable`. -/
instance instDecidableIsStackSortable (t : ℕ) (π : PatternPerm) :
    Decidable (π.IsStackSortable t) :=
  inferInstanceAs (Decidable (stackSort^[t] π = increasingPerm π.size π.size_pos))

/-- `π` is `t`-stack-sortable iff its underlying permutation `π.perm` is `t`-stack-sortable. -/
theorem isStackSortable_iff_perm (t : ℕ) (π : PatternPerm) :
    π.IsStackSortable t ↔ π.perm.IsStackSortable t := by
  rw [isStackSortable_iff, Equiv.Perm.isStackSortable_iff, iterate_stackSort_eq_ofPerm]
  exact ⟨fun h ↦ ofPerm_injective π.size_pos h, fun h ↦ congrArg (ofPerm π.size_pos) h⟩

/-- Stack-sorting fixes the increasing permutation `increasingPerm n hn`. -/
@[simp, grind =] theorem stackSort_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).stackSort = increasingPerm n hn := by
  have hperm : (increasingPerm n hn).perm.stackSort = (increasingPerm n hn).perm := by
    rw [perm_increasingPerm, Equiv.Perm.stackSort_one]
  rw [stackSort, hperm, ofPerm_perm]

/-- Knuth's theorem (1973) on `PatternPerm`: `π` is 1-stack-sortable iff `π` avoids `231`. -/
theorem isStackSortable_one_iff_avoids_perm231 (π : PatternPerm) :
    π.IsStackSortable 1 ↔ π.Avoids perm231 := by
  rw [isStackSortable_iff_perm, Equiv.Perm.isStackSortable_one_iff_avoidsPattern_perm231,
    Equiv.Perm.avoidsPattern_iff_avoids_ofPerm π.size_pos, ofPerm_perm]

end PatternStackSort

end PatternPerm

/-! ### 4. Concrete witnesses -/

namespace Equiv.Perm

section Witnesses

/-- The permutation `543216` in `Equiv.Perm (Fin 6)` is 1-stack-sortable and avoids `231`. -/
private theorem fin6_543216_stackSortable_witness :
    let p := (PatternPerm.ofList [5, 4, 3, 2, 1, 6] (by decide) (by decide) (by decide)).perm
    p.IsStackSortable 1 ∧ p.AvoidsPattern PatternPerm.perm231 ∧ p ≠ 1 := by
  decide

/-- The permutation `312` is 1-stack-sortable and avoids `231`. -/
private theorem perm312_stackSortable_witness :
    (PatternPerm.perm312.perm : Perm (Fin 3)).IsStackSortable 1 ∧
      (PatternPerm.perm312.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm231 := by
  decide

/-- The permutation `231` maps under one stack sort to `213 ≠ 1`, fails 1-stack-sortability,
yet is 2-stack-sortable. -/
private theorem perm231_two_stackSortable_witness :
    (PatternPerm.perm231.perm : Perm (Fin 3)).stackSort =
        (PatternPerm.perm213.perm : Perm (Fin 3)) ∧
      (PatternPerm.perm213.perm : Perm (Fin 3)) ≠ 1 ∧
      ¬ (PatternPerm.perm231.perm : Perm (Fin 3)).IsStackSortable 1 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).IsStackSortable 2 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  ext i
  fin_cases i <;> decide

/-- Boundary witness for `n = 0`: `(1 : Perm (Fin 0)).stackSort = 1`. -/
private theorem stackSort_fin0_witness :
    (1 : Perm (Fin 0)).stackSort = 1 ∧
      (1 : Perm (Fin 0)).IsStackSortable 1 ∧
      (1 : Perm (Fin 0)).AvoidsPattern PatternPerm.perm231 := by
  decide

end Witnesses

end Equiv.Perm

namespace PatternPerm

/-- Pattern-level concrete witnesses on `312` and `231`. -/
private theorem stackSort_witness :
    perm312.IsStackSortable 1 ∧ perm312.Avoids perm231 ∧
      perm231.stackSort = perm213 ∧ ¬ perm231.IsStackSortable 1 ∧
      perm231.IsStackSortable 2 := by
  decide

end PatternPerm
