module

public import PaperLib.Combinatorics.Young.SymplecticReduction

/-!
# Closed-Form Interval Reduction for Symplectic Removal Sets

This module develops single-element insertion and contiguous-interval reduction formulas for
Watanabe's removal operator `SymplecticTableau.remFinset` and reduction operator
`SymplecticTableau.redFinset` on finite subsets of $\mathbb{N}$:

1. **Top-element insertion (`sort_ge_insert_of_gt`, `remFinset_insert_gt_even`,
   `remFinset_insert_gt_not_pred`, `remFinset_insert_pair`)**: inserting a new maximum above all
   existing elements prepends it to `Finset.sort (· ≥ ·)` and yields exact recursion formulas for
   `remFinset` according to the parity and predecessor of the inserted maximum.
2. **Cardinality bounds (`even_card_redFinset_add_card`,
   `redFinset_add_card_le_of_subset_range_even`, `redFinset_add_card_le_of_subset_range_odd`)**:
   `(redFinset u).card + u.card` is always even and satisfies sharp parity-dependent upper bounds
   for `u ⊆ Finset.range L`.
3. **Interval reduction laws (`remFinset_union_Icc`, `redFinset_union_Icc`)**: for any
   `u ⊆ Finset.range L` and any interval `Icc L R` with `L ≤ R` and `R` odd (`¬ Even R`),
   `remFinset (u ∪ Icc L R) = remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R`,
   irrespective of the parity of `L`.

## Main declarations

- `SymplecticTableau.remFinset_insert_gt_even`,
  `SymplecticTableau.remFinset_insert_gt_not_pred`,
  `SymplecticTableau.remFinset_insert_pair`: top-element insertion rules for `remFinset`.
- `SymplecticTableau.even_card_redFinset_add_card`,
  `SymplecticTableau.redFinset_add_card_le_of_subset_range_even`,
  `SymplecticTableau.redFinset_add_card_le_of_subset_range_odd`: parity and prefix-range bounds
  for `(redFinset u).card + u.card`.
- `SymplecticTableau.remFinset_union_Icc`, `SymplecticTableau.redFinset_union_Icc`: closed-form
  removal and reduction formulas on `u ∪ Icc L R`.

## References

* Olga Azenhas, *The inverse reduction map of a symplectic column by decreasing the rank by
  one*, arXiv:2607.25976 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SymplecticTableau

open Finset

private theorem sort_ge_pairwise (s : Finset ℕ) : (s.sort (· ≥ ·)).Pairwise (· > ·) :=
  ((s.pairwise_sort (· ≥ ·)).and (s.sort_nodup (· ≥ ·))).imp fun h ↦
    lt_of_le_of_ne h.1 h.2.symm

private theorem eq_of_perm_pairwise_gt {xs ys : List ℕ} (hp : xs.Perm ys)
    (hx : xs.Pairwise (· > ·)) (hy : ys.Pairwise (· > ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact hp.nil_eq
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · exact absurd hp.symm (by simp)
    · have hx_gt : ∀ z ∈ xs, z < x := (List.pairwise_cons.mp hx).1
      have hy_gt : ∀ z ∈ ys, z < y := (List.pairwise_cons.mp hy).1
      have hxy : x = y := by
        have hxm : x ∈ y :: ys := hp.subset List.mem_cons_self
        have hym : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp hxm with rfl | hxs
        · rfl
        · rcases List.mem_cons.mp hym with h1 | hys
          · exact h1.symm
          · exact absurd ((hx_gt y hys).trans (hy_gt x hxs)) (lt_irrefl y)
      subst hxy
      congr 1
      exact ih ((List.perm_cons x).mp hp) (List.pairwise_cons.mp hx).2
        (List.pairwise_cons.mp hy).2

/-- Inserting an element `a` strictly above every element of `s` prepends `a` to
`s.sort (· ≥ ·)`. -/
theorem sort_ge_insert_of_gt {a : ℕ} {s : Finset ℕ} (ha : ∀ z ∈ s, z < a) :
    (insert a s).sort (· ≥ ·) = a :: s.sort (· ≥ ·) := by
  have hpw : (a :: s.sort (· ≥ ·)).Pairwise (· > ·) :=
    List.pairwise_cons.mpr ⟨fun z hz ↦ ha z ((mem_sort (· ≥ ·)).mp hz), sort_ge_pairwise s⟩
  have hperm : ((insert a s).sort (· ≥ ·)).Perm (a :: s.sort (· ≥ ·)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq ((insert a s).sort_nodup _) hpw.nodup ?_
    ext z
    simp
  exact eq_of_perm_pairwise_gt hperm (sort_ge_pairwise _) hpw

/-- Inserting an even top element `a` strictly greater than all elements of `u` leaves
`remFinset` unchanged. -/
theorem remFinset_insert_gt_even {a : ℕ} {u : Finset ℕ} (hu : ∀ z ∈ u, z < a)
    (ha : Even a) : remFinset (insert a u) = remFinset u := by
  rw [remFinset_def, remFinset_def, sort_ge_insert_of_gt hu, remRevList_cons_of_even ha]

/-- Inserting a top element `a` strictly greater than all elements of `u` leaves `remFinset`
unchanged when `a - 1 ∉ u`. -/
theorem remFinset_insert_gt_not_pred {a : ℕ} {u : Finset ℕ} (hu : ∀ z ∈ u, z < a)
    (hpred : a - 1 ∉ u) : remFinset (insert a u) = remFinset u := by
  rw [remFinset_def, remFinset_def, sort_ge_insert_of_gt hu]
  rcases hsort : u.sort (· ≥ ·) with _ | ⟨y, rest⟩
  · rw [remRevList_singleton, remRevList_nil]
  · have hy_u : y ∈ u := (mem_sort (· ≥ ·)).mp (hsort ▸ List.mem_cons_self)
    have hlt : y < a := hu y hy_u
    have hne : y + 1 ≠ a := fun h ↦ hpred (by rwa [show a - 1 = y by omega])
    rw [remRevList_cons_cons, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.2.1))]

/-- Inserting an adjacent consecutive pair `(y, x)` with `x` odd and `y + 1 = x` strictly above
all elements of `u` removes `{y, x}` if and only if `x < 2 * (u.card + 1) - (remFinset u).card`. -/
theorem remFinset_insert_pair {x y : ℕ} {u : Finset ℕ} (hu : ∀ z ∈ u, z < y)
    (hx : ¬ Even x) (hyx : y + 1 = x) :
    remFinset (insert x (insert y u)) =
      if x < 2 * (u.card + 1) - (remFinset u).card then
        insert y (insert x (remFinset u))
      else
        remFinset u := by
  have hux : ∀ z ∈ insert y u, z < x := fun z hz ↦ by
    rcases mem_insert.mp hz with rfl | hzu
    · omega
    · exact (hu z hzu).trans (by omega)
  have hy_even : Even y := by rw [Nat.even_iff] at hx ⊢; omega
  rw [remFinset_def, sort_ge_insert_of_gt hux, sort_ge_insert_of_gt hu, remRevList_cons_cons,
    length_sort, ← remFinset_def]
  simp only [hx, hyx, not_false_eq_true, true_and]
  split_ifs
  · rfl
  · rw [← sort_ge_insert_of_gt hu, ← remFinset_def, remFinset_insert_gt_even hu hy_even]

/-- `(redFinset u).card + u.card` is always even. -/
theorem even_card_redFinset_add_card (u : Finset ℕ) : Even ((redFinset u).card + u.card) := by
  rw [card_redFinset]
  have hle : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
  rcases even_card_remFinset u with ⟨k, hk⟩
  exact ⟨u.card - k, by omega⟩

/-- Expresses `(redFinset u).card + u.card` in terms of `u.card` and `(remFinset u).card`. -/
theorem redFinset_add_card_eq_two_mul_sub {u : Finset ℕ} :
    (redFinset u).card + u.card = 2 * u.card - (remFinset u).card := by
  rw [card_redFinset]
  have hle : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
  omega

/-- If `u ⊆ Finset.range L` and `Even L`, then `(redFinset u).card + u.card ≤ L`. -/
theorem redFinset_add_card_le_of_subset_range_even {u : Finset ℕ} {L : ℕ}
    (hu : u ⊆ range L) (hL : Even L) : (redFinset u).card + u.card ≤ L := by
  rcases hL with ⟨k, rfl⟩
  simpa [show k + k = 2 * k by omega] using
    card_redFinset_add_card_le_two_mul (hu.trans (range_mono (by omega)))

/-- If `u ⊆ Finset.range L` and `¬ Even L`, then `(redFinset u).card + u.card ≤ L + 1`. -/
theorem redFinset_add_card_le_of_subset_range_odd {u : Finset ℕ} {L : ℕ}
    (hu : u ⊆ range L) (hL : ¬ Even L) : (redFinset u).card + u.card ≤ L + 1 := by
  rcases Nat.not_even_iff_odd.mp hL with ⟨k, rfl⟩
  simpa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using
    card_redFinset_add_card_le_two_mul (hu.trans (range_mono (by omega)))

private theorem remFinset_union_Icc_step {u : Finset ℕ} {L R' R : ℕ}
    (hu : u ⊆ range L) (hLR' : L ≤ R') (hR' : ¬ Even R') (hstep : R = R' + 2)
    (hd : (redFinset u).card + u.card ≤ L + 1)
    (ih : remFinset (u ∪ Icc L R') =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R') :
    remFinset (u ∪ Icc L R) =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R := by
  let d := (redFinset u).card + u.card
  let K := 2 * L - d
  have hd_even : Even d := even_card_redFinset_add_card u
  have hd_2L : d ≤ 2 * L := by
    rcases hd_even with ⟨c, hc⟩
    have hle : d ≤ L + 1 := hd
    omega
  have hK_ge : L ≤ K + 1 := by omega
  have hK_even : Even K := by
    rcases hd_even with ⟨c, hc⟩
    exact ⟨L - c, by omega⟩
  have hR_odd : ¬ Even R := by rw [hstep]; rw [Nat.even_iff] at hR' ⊢; omega
  have hsub : u ∪ Icc L R = insert R (insert (R - 1) (u ∪ Icc L R')) := by
    ext z
    by_cases hzu : z ∈ u
    · simp [mem_union, mem_insert, hzu]
    · simp only [mem_union, mem_Icc, mem_insert, hzu, false_or]
      omega
  have hu_lt : ∀ z ∈ u ∪ Icc L R', z < R - 1 := fun z hz ↦ by
    rcases mem_union.mp hz with hzu | hzI
    · have := mem_range.mp (hu hzu); omega
    · have := mem_Icc.mp hzI; omega
  have hcard_uI : (u ∪ Icc L R').card = u.card + (R' + 1 - L) := by
    rw [card_union_of_disjoint (disjoint_left.mpr fun z hzu hzI ↦ by
      have := mem_range.mp (hu hzu); have := mem_Icc.mp hzI; omega), Nat.card_Icc]
  have hrem_disj : Disjoint (remFinset u) (Icc K R') := disjoint_left.mpr fun z hzr hzI ↦ by
    have hzu := remFinset_subset u hzr
    have hzL : z < L := mem_range.mp (hu hzu)
    have hzK : K ≤ z := (mem_Icc.mp hzI).1
    have hzeq : z = L - 1 := by omega
    have hL_odd : ¬ Even L := by
      intro hLe
      have := redFinset_add_card_le_of_subset_range_even hu hLe
      omega
    have hz_even : Even z := by rw [Nat.even_iff] at hL_odd ⊢; omega
    have hz_max : ∀ w ∈ u, w ≤ z := fun w hw ↦ by
      have := mem_range.mp (hu hw); omega
    have hus : u.sort (· ≥ ·) = z :: (u.erase z).sort (· ≥ ·) := by
      have := sort_ge_insert_of_gt (a := z) (s := u.erase z)
        fun w hw ↦ lt_of_le_of_ne (hz_max w (mem_of_mem_erase hw)) (mem_erase.mp hw).1
      rwa [insert_erase hzu] at this
    rw [remFinset_def, hus] at hzr
    rcases hrest : (u.erase z).sort (· ≥ ·) with _ | ⟨y, r⟩
    · rw [hrest, remRevList_singleton] at hzr
      exact absurd hzr (notMem_empty z)
    · rw [hrest, remRevList_cons_cons] at hzr
      have hcond : ¬ (¬ Even z ∧ y + 1 = z ∧ z < 2 * (r.length + 1) - (remRevList r).card) :=
        fun h ↦ h.1 hz_even
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))] at hzr
      have hzm := List.mem_toFinset.mp (remRevList_subset _ hzr)
      rw [← hrest, mem_sort] at hzm
      exact absurd rfl (mem_erase.mp hzm).1
  rw [hsub, remFinset_insert_pair hu_lt hR_odd (by omega), ih]
  rw [card_union_of_disjoint hrem_disj, hcard_uI, Nat.card_Icc]
  have hd_eq : d = 2 * u.card - (remFinset u).card := redFinset_add_card_eq_two_mul_sub
  have hle_rem : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
  have hthresh : ∀ k,
      2 * (u.card + (R' + 1 - L) + 1) - ((remFinset u).card + k) =
        2 * R' + 4 - (K + k) := by
    intro k
    change 2 * (u.card + (R' + 1 - L) + 1) - ((remFinset u).card + k) =
      2 * R' + 4 - (2 * L - d + k)
    omega
  by_cases hKR' : K ≤ R'
  · have hcond :
        R < 2 * (u.card + (R' + 1 - L) + 1) - ((remFinset u).card + (R' + 1 - K)) := by
      rw [hthresh (R' + 1 - K)]
      omega
    split_ifs
    ext z
    by_cases hzr : z ∈ remFinset u
    · simp [mem_insert, mem_union, hzr]
    · simp only [mem_insert, mem_union, mem_Icc, hzr, false_or]
      omega
  · have hI0 : R' + 1 - K = 0 := by omega
    rw [hI0]
    simp only [Nat.add_zero]
    have hK_ge_R : R' < K := not_le.mp hKR'
    by_cases hKR : K ≤ R
    · have hK_eq : K = R - 1 := by
        rw [Nat.even_iff] at hK_even hR'
        omega
      have hcond : R < 2 * (u.card + (R' + 1 - L) + 1) - (remFinset u).card := by
        have := hthresh 0
        rw [Nat.add_zero] at this
        omega
      split_ifs
      ext z
      by_cases hzr : z ∈ remFinset u
      · simp [mem_insert, mem_union, hzr]
      · simp only [mem_insert, mem_union, mem_Icc, hzr, false_or]
        omega
    · have hK_gt : R < K := not_le.mp hKR
      have hcond : ¬ R < 2 * (u.card + (R' + 1 - L) + 1) - (remFinset u).card := by
        have := hthresh 0
        rw [Nat.add_zero] at this
        omega
      split_ifs
      have hI1 : Icc K R' = ∅ := Icc_eq_empty (by omega)
      have hI2 : Icc K R = ∅ := Icc_eq_empty (by omega)
      change remFinset u ∪ Icc K R' = remFinset u ∪ Icc K R
      rw [hI1, hI2]

private theorem remFinset_union_Icc_even_aux {u : Finset ℕ} {L : ℕ} (hu : u ⊆ range L)
    (hL : Even L) :
    ∀ k : ℕ, remFinset (u ∪ Icc L (L + 2 * k + 1)) =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * k + 1)
  | 0 => by
    let R := L + 2 * 0 + 1
    let d := (redFinset u).card + u.card
    have hd_le : d ≤ L := redFinset_add_card_le_of_subset_range_even hu hL
    have hd_even : Even d := even_card_redFinset_add_card u
    have hsub : u ∪ Icc L R = insert R (insert L u) := by
      ext z
      by_cases hzu : z ∈ u
      · simp [mem_union, mem_insert, hzu]
      · simp only [mem_union, mem_Icc, mem_insert, hzu, false_or, or_false, R]
        omega
    have hu_lt : ∀ z ∈ u, z < L := fun z hz ↦ mem_range.mp (hu hz)
    have hR_odd : ¬ Even R := by rw [Nat.even_iff] at hL ⊢; omega
    rw [hsub, remFinset_insert_pair hu_lt hR_odd (by omega)]
    have hd_eq : d = 2 * u.card - (remFinset u).card := redFinset_add_card_eq_two_mul_sub
    have hrem_le : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
    have h2u : 2 * (u.card + 1) - (remFinset u).card = d + 2 := by omega
    rw [h2u]
    by_cases hLd : d = L
    · have hcond : R < d + 2 := by omega
      split_ifs
      ext z
      by_cases hzr : z ∈ remFinset u
      · simp [mem_insert, mem_union, hzr]
      · simp only [mem_insert, mem_union, mem_Icc, hzr, false_or, or_false, R]
        change z = L ∨ z = L + 2 * 0 + 1 ↔ 2 * L - d ≤ z ∧ z ≤ L + 2 * 0 + 1
        omega
    · have hd2 : d + 2 ≤ L := by
        rw [Nat.even_iff] at hd_even hL
        omega
      have hcond : ¬ R < d + 2 := by omega
      split_ifs
      have hI : Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * 0 + 1) = ∅ :=
        Icc_eq_empty_of_lt (by change L + 2 * 0 + 1 < 2 * L - d; omega)
      rw [hI, union_empty]
  | k + 1 => by
    have ih := remFinset_union_Icc_even_aux hu hL k
    have hR' : ¬ Even (L + 2 * k + 1) := by rw [Nat.even_iff] at hL ⊢; omega
    exact remFinset_union_Icc_step hu (by omega) hR' (by omega)
      ((redFinset_add_card_le_of_subset_range_even hu hL).trans (by omega)) ih

private theorem remFinset_union_Icc_odd_aux {u : Finset ℕ} {L : ℕ} (hu : u ⊆ range L)
    (hL : ¬ Even L) :
    ∀ k : ℕ, remFinset (u ∪ Icc L (L + 2 * k)) =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * k)
  | 0 => by
    let d := (redFinset u).card + u.card
    have hd_le : d ≤ L + 1 := redFinset_add_card_le_of_subset_range_odd hu hL
    have hd_even : Even d := even_card_redFinset_add_card u
    have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero fun h0 ↦ hL (h0 ▸ Even.zero)
    have hu_lt : ∀ z ∈ u, z < L := fun z hz ↦ mem_range.mp (hu hz)
    have hsub : u ∪ Icc L (L + 2 * 0) = insert L u := by
      ext z
      by_cases hzu : z ∈ u
      · simp [mem_insert, hzu]
      · simp only [mem_union, mem_Icc, mem_insert, hzu, false_or, or_false]
        omega
    rw [hsub]
    by_cases hpred : L - 1 ∈ u
    · have hu'_lt : ∀ z ∈ u.erase (L - 1), z < L - 1 := fun z hz ↦ by
        have hzm := mem_range.mp (hu (mem_of_mem_erase hz))
        have hzne := (mem_erase.mp hz).1
        omega
      have hcard_er : (u.erase (L - 1)).card + 1 = u.card := card_erase_add_one hpred
      have hL1_even : Even (L - 1) := by rw [Nat.even_iff] at hL ⊢; omega
      have hrem_er : remFinset u = remFinset (u.erase (L - 1)) := by
        have := remFinset_insert_gt_even hu'_lt hL1_even
        rwa [insert_erase hpred] at this
      have hins : insert L u = insert L (insert (L - 1) (u.erase (L - 1))) :=
        congrArg (insert L) (insert_erase hpred).symm
      rw [hins, remFinset_insert_pair hu'_lt hL (by omega), ← hrem_er]
      have hd_eq : d = 2 * u.card - (remFinset u).card := redFinset_add_card_eq_two_mul_sub
      have hrem_le : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
      have h2u : 2 * ((u.erase (L - 1)).card + 1) - (remFinset u).card = d := by omega
      rw [h2u]
      by_cases hdl : d = L + 1
      · have hcond : L < d := by omega
        split_ifs
        ext z
        by_cases hzr : z ∈ remFinset u
        · simp [mem_insert, mem_union, hzr]
        · simp only [mem_insert, mem_union, mem_Icc, hzr, false_or, or_false]
          change z = L - 1 ∨ z = L ↔ 2 * L - d ≤ z ∧ z ≤ L + 2 * 0
          omega
      · have hd1 : d + 1 ≤ L := by
          rw [Nat.even_iff] at hd_even hL
          omega
        have hcond : ¬ L < d := by omega
        split_ifs
        have hI : Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * 0) = ∅ :=
          Icc_eq_empty_of_lt (by change L + 2 * 0 < 2 * L - d; omega)
        rw [hI, union_empty]
    · have hu_sub' : u ⊆ range (L - 1) := fun z hz ↦ by
        have hzm := mem_range.mp (hu hz)
        have hne : z ≠ L - 1 := fun h ↦ hpred (h ▸ hz)
        exact mem_range.mpr (by omega)
      have hL1_even : Even (L - 1) := by rw [Nat.even_iff] at hL ⊢; omega
      have hd_le' : d ≤ L - 1 := redFinset_add_card_le_of_subset_range_even hu_sub' hL1_even
      have hK_gt : L + 1 ≤ 2 * L - d := by
        have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL_pos
        omega
      rw [remFinset_insert_gt_not_pred hu_lt hpred]
      have hI : Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * 0) = ∅ :=
        Icc_eq_empty_of_lt (by change L + 2 * 0 < 2 * L - d; omega)
      rw [hI, union_empty]
  | k + 1 => by
    have ih := remFinset_union_Icc_odd_aux hu hL k
    have hR' : ¬ Even (L + 2 * k) := by rw [Nat.even_iff] at hL ⊢; omega
    exact remFinset_union_Icc_step hu (by omega) hR' (by omega)
      (redFinset_add_card_le_of_subset_range_odd hu hL) ih

/-- Closed-form removal law on `u ∪ Icc L R`: whenever `u ⊆ Finset.range L`, `L ≤ R`, and
`R` is odd (`¬ Even R`), `remFinset (u ∪ Icc L R)` equals
`remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R`. -/
theorem remFinset_union_Icc {u : Finset ℕ} {L R : ℕ} (hu : u ⊆ range L) (hLR : L ≤ R)
    (hR : ¬ Even R) :
    remFinset (u ∪ Icc L R) =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R := by
  by_cases hL : Even L
  · have hlt : L < R := lt_of_le_of_ne hLR fun h ↦ hR (h ▸ hL)
    have hdiv : (R - L - 1) % 2 = 0 := by
      rw [Nat.even_iff] at hL hR
      omega
    obtain ⟨k, hk⟩ : ∃ k, R = L + 2 * k + 1 := ⟨(R - L - 1) / 2, by omega⟩
    subst hk
    exact remFinset_union_Icc_even_aux hu hL k
  · have hdiv : (R - L) % 2 = 0 := by
      rw [Nat.even_iff] at hL hR
      omega
    obtain ⟨k, hk⟩ : ∃ k, R = L + 2 * k := ⟨(R - L) / 2, by omega⟩
    subst hk
    exact remFinset_union_Icc_odd_aux hu hL k

/-- Closed-form reduction law on `u ∪ Icc L R` for `u ⊆ Finset.range L`, `L ≤ R`, and `¬ Even R`. -/
theorem redFinset_union_Icc {u : Finset ℕ} {L R : ℕ} (hu : u ⊆ range L) (hLR : L ≤ R)
    (hR : ¬ Even R) :
    redFinset (u ∪ Icc L R) =
      (redFinset u ∪ Icc L R) \ Icc (2 * L - ((redFinset u).card + u.card)) R := by
  rw [redFinset_def, remFinset_union_Icc hu hLR hR, redFinset_def]
  have hdisj1 : Disjoint (remFinset u) (Icc L R) := disjoint_left.mpr fun z hzr hzI ↦ by
    have := mem_range.mp (hu (remFinset_subset u hzr))
    have := (mem_Icc.mp hzI).1
    omega
  ext z
  simp only [mem_sdiff, mem_union]
  by_cases hzr : z ∈ remFinset u
  · have hzu := remFinset_subset u hzr
    have hzI := disjoint_left.mp hdisj1 hzr
    simp [hzr, hzu, hzI]
  · simp [hzr]

end SymplecticTableau
