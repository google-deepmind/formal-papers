/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.SymplecticRemoval
import PaperLib.Combinatorics.Young.SymplecticReduction
import PaperLib.Combinatorics.Young.IntervalReduction
import PaperLib.Combinatorics.Young.ReductionComposition

/-!
# Watanabe's Reduction Map, Symplectic Characterization, and Injectivity

This module defines Watanabe's reduction map (`Young.redCol`, `TauCeti.BoundedSSYT.red`,
`TauCeti.BoundedSSYT.redSigma`) on single-column tableaux over `{1, …, 2n}`, proves that the
reduced column satisfies King's symplectic condition, characterizes fixed points and empty
reductions, bounds the reduced height by `min l (2 * n - l)` with even height drop, and
establishes injectivity of the reduction map, factored onto the canonical 0-indexed reduction
operators in `PaperLib.Combinatorics.Young.SymplecticReduction` and
`PaperLib.Combinatorics.Young.ReductionComposition`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Young.redCol`: Watanabe's reduction map on a column list `a`, retaining all entries not in
  `Young.remCol a`.
* `TauCeti.BoundedSSYT.red`: the reduced King symplectic tableau associated with a single-column
  bounded semistandard Young tableau `T`.
* `TauCeti.BoundedSSYT.redSigma`: the bundled reduction map into the disjoint union of symplectic
  single-column tableaux of height `t ≤ min l (2 * n - l)` with `Even (l - t)`.

## Main results

* `Young.length_redCol`, `Young.isStrictBoundedColumn_redCol`: length formula and preservation of
  strict bounded columns under `Young.redCol`.
* `Young.redCol_range'_one_even`, `Young.redCol_range'_one_odd`, `Young.redCol_eq_nil_iff`,
  `TauCeti.BoundedSSYT.red_colList_eq_nil_iff`: evaluation on initial intervals and empty-reduction
  characterization.
* `Young.isSymplecticCol_redCol`, `Young.redCol_eq_self_iff_isSymplecticCol`,
  `TauCeti.BoundedSSYT.red_colList_eq_iff`: symplecticness of reduced columns and fixed-point
  characterization.
* `Young.length_redCol_le_min`, `Young.even_sub_length_redCol`: reduced-height upper bound and
  parity of height drop.
* `Young.redCol_injOn`, `Young.redSigma_injective`: injectivity of the reduction map at fixed
  original column height.

## References

* H. Watanabe, *Crystal bases of modified quantum affine algebras of type $C_n$*, J. Comb. Algebra
  (2025), doi:10.4171/JCA/113, Sections 2.5 and 4.3–4.4.
* S. Naito, T. Suzuki, and H. Watanabe, *Semi-infinite Lakshmibai–Seshadri paths and symplectic
  tableaux*, J. Algebra 691 (2026), 32–87.
* C. De Concini, *Symplectic standard tableaux*, Adv. Math. 34 (1979), no. 1, 1–27,
  doi:10.1016/0001-8708(79)90061-6.
* A. Nakayashiki and Y. Yamada, *Kostka polynomials and energy functions in solvable lattice
  models*, Selecta Math. 3 (1997), no. 4, 547–599, doi:10.1007/s000290050020.
* W. Fulton, *Young Tableaux*, Cambridge University Press, Cambridge (1997),
  doi:10.1017/cbo9780511626241.
* S. Ariki, *Representations of Quantum Algebras and Combinatorics of Young Tableaux*, American
  Mathematical Society, Providence, RI (2002), doi:10.1090/ulect/026.
* Olga Azenhas, *The inverse reduction map in the quantum Littlewood-Richardson bijection*,
  arXiv:2606.24840 (2026) (source licensed under CC BY 4.0).

## Tags

Young tableaux, symplectic tableaux, King tableaux, column reduction, Watanabe reduction
-/

public section

namespace Young

/-! ### 0. List helpers and canonical 0-indexed bridge -/

private theorem range'_one_add (n m : ℕ) :
    List.range' 1 (n + m) = List.range' 1 n ++ List.range' (1 + n) m := by
  rw [← List.range'_append, Nat.one_mul]

private theorem map_sub_one_nodup {xs : List ℕ} (hnd : xs.Nodup) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    (xs.map (· - 1)).Nodup := by
  refine List.Nodup.map_on ?_ hnd
  intro x hx y hy hxy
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

private theorem eq_of_pairwise_lt_of_map_sub_one_toFinset_eq {a b : List ℕ}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (hpos_a : ∀ x ∈ a, 1 ≤ x) (hpos_b : ∀ x ∈ b, 1 ≤ x)
    (heq : (a.map (· - 1)).toFinset = (b.map (· - 1)).toFinset) : a = b := by
  have hpa := map_sub_one_pairwise_lt ha hpos_a
  have hpb := map_sub_one_pairwise_lt hb hpos_b
  have hmap : a.map (· - 1) = b.map (· - 1) :=
    (List.perm_of_nodup_nodup_toFinset_eq hpa.nodup hpb.nodup heq).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ absurd h1 (lt_asymm h2)) hpa hpb
  have hid_a : (a.map (· - 1)).map (· + 1) = a := by
    rw [List.map_map, List.map_congr_left (g := id) fun x hx ↦ by
      have := hpos_a x hx; dsimp only [Function.comp_apply, id_eq]; omega]
    simp
  have hid_b : (b.map (· - 1)).map (· + 1) = b := by
    rw [List.map_map, List.map_congr_left (g := id) fun x hx ↦ by
      have := hpos_b x hx; dsimp only [Function.comp_apply, id_eq]; omega]
    simp
  rw [← hid_a, ← hid_b, hmap]

private theorem toFinset_remCol_eq_aux :
    ∀ (n : ℕ) (a : List ℕ), a.length ≤ n → a.Pairwise (· < ·) → (∀ x ∈ a, 1 ≤ x) →
      (remCol a).toFinset =
        (_root_.SymplecticTableau.remFinset (a.map (· - 1)).toFinset).image (· + 1)
  | _, [], _, _, _ => by simp [_root_.SymplecticTableau.remFinset_def]
  | _, [x], _, _, _ => by
    simp [_root_.SymplecticTableau.remFinset_def, _root_.SymplecticTableau.remRevList_singleton]
  | n + 1, a, hlen, ha, hpos => by
    rcases List.eq_nil_or_concat a with rfl | ⟨pref, y, rfl⟩
    · simp [_root_.SymplecticTableau.remFinset_def]
    · rcases List.eq_nil_or_concat pref with rfl | ⟨pref₀, x, rfl⟩
      · simp [_root_.SymplecticTableau.remFinset_def, _root_.SymplecticTableau.remRevList_singleton]
      · rw [List.concat_eq_append] at hlen ha hpos ⊢
        rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at hlen ha hpos ⊢
        have hlen_p : pref₀.length ≤ n := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
        have hlen_px : (pref₀ ++ [x]).length ≤ n := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
        have ha_px : (pref₀ ++ [x]).Pairwise (· < ·) :=
          ha.sublist (List.Sublist.append_left (by simp) pref₀)
        have ha_p : pref₀.Pairwise (· < ·) := ha.sublist (List.sublist_append_left pref₀ [x, y])
        have hpos_px : ∀ z ∈ pref₀ ++ [x], 1 ≤ z := fun z hz ↦
          hpos z (by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
            tauto)
        have hpos_p : ∀ z ∈ pref₀, 1 ≤ z := fun z hz ↦
          hpos_px z (List.mem_append.mpr (Or.inl hz))
        have ih_p := toFinset_remCol_eq_aux n pref₀ hlen_p ha_p hpos_p
        have ih_px := toFinset_remCol_eq_aux n (pref₀ ++ [x]) hlen_px ha_px hpos_px
        have hlen_rem_p : (remCol pref₀).length =
            (_root_.SymplecticTableau.remFinset (pref₀.map (· - 1)).toFinset).card := by
          rw [← List.toFinset_card_of_nodup (remCol_nodup ha_p.nodup), ih_p,
            Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
        have hy1 : 1 ≤ y := hpos y (by simp)
        have hx1 : 1 ≤ x := hpos x (by simp)
        have hxy : x < y :=
          (List.pairwise_cons.mp (List.pairwise_append.mp ha).2.1).1 y (by simp)
        have hlt_y : ∀ z ∈ ((pref₀ ++ [x]).map (· - 1)).toFinset, z < y - 1 := by
          intro z hz
          rw [List.mem_toFinset, List.mem_map] at hz
          rcases hz with ⟨w, hw, rfl⟩
          have hw1 : 1 ≤ w := hpos_px w hw
          have hwy : w < y := by
            rcases List.mem_append.mp hw with hw0 | hwx
            · exact lt_trans ((List.pairwise_append.mp ha_px).2.2 w hw0 x (by simp)) hxy
            · simp only [List.mem_singleton] at hwx; subst hwx; exact hxy
          omega
        have hlt_x : ∀ z ∈ (pref₀.map (· - 1)).toFinset, z < x - 1 := by
          intro z hz
          rw [List.mem_toFinset, List.mem_map] at hz
          rcases hz with ⟨w, hw, rfl⟩
          have hw1 : 1 ≤ w := hpos_p w hw
          have hwx : w < x := (List.pairwise_append.mp ha_px).2.2 w hw x (by simp)
          omega
        have hset_px : ((pref₀ ++ [x]).map (· - 1)).toFinset =
            insert (x - 1) (pref₀.map (· - 1)).toFinset := by
          ext z; simp
        have hset_xy : ((pref₀ ++ [x, y]).map (· - 1)).toFinset =
            insert (y - 1) (((pref₀ ++ [x]).map (· - 1)).toFinset) := by
          ext z
          simp only [List.map_append, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
            List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
            Finset.notMem_empty, or_false]
          tauto
        rw [remCol_append_pair, hset_xy]
        by_cases hev_y : Even y
        · by_cases hxy1 : x + 1 = y
          · have hodd_ym1 : ¬ Even (y - 1) := by rw [Nat.even_iff] at hev_y ⊢; omega
            have hcard_p : (pref₀.map (· - 1)).toFinset.card = pref₀.length := by
              rw [List.toFinset_card_of_nodup (map_sub_one_nodup ha_p.nodup hpos_p),
                List.length_map]
            have hrem_le : (_root_.SymplecticTableau.remFinset (pref₀.map (· - 1)).toFinset).card ≤
                pref₀.length := by
              rw [← hlen_rem_p]; exact length_remCol_le pref₀
            have hcond_iff :
                (Even y ∧ x + 1 = y ∧ y < 2 * (pref₀.length + 2) - (remCol pref₀).length - 1) ↔
                y - 1 < 2 * ((pref₀.map (· - 1)).toFinset.card + 1) -
                  (_root_.SymplecticTableau.remFinset (pref₀.map (· - 1)).toFinset).card := by
              rw [hlen_rem_p, hcard_p]
              refine ⟨fun h ↦ by omega, fun h ↦ ⟨hev_y, hxy1, by omega⟩⟩
            rw [hset_px, _root_.SymplecticTableau.remFinset_insert_pair hlt_x hodd_ym1 (by omega)]
            by_cases h1 :
                Even y ∧ x + 1 = y ∧ y < 2 * (pref₀.length + 2) - (remCol pref₀).length - 1
            · have h2 := hcond_iff.mp h1
              rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
                ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
              ext z
              simp only [List.toFinset_append, Finset.mem_union, List.toFinset_cons,
                List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false,
                Finset.mem_image, ih_p]
              constructor
              · rintro (⟨w, hw, rfl⟩ | hz | hz)
                · exact ⟨w, Or.inr (Or.inr hw), rfl⟩
                · exact ⟨x - 1, Or.inl rfl, by omega⟩
                · exact ⟨y - 1, Or.inr (Or.inl rfl), by omega⟩
              · rintro ⟨w, (hw | hw | hw), rfl⟩
                · right; left; rw [hw]; omega
                · right; right; rw [hw]; omega
                · left; exact ⟨w, hw, rfl⟩
            · have h2 : ¬ y - 1 < 2 * ((pref₀.map (· - 1)).toFinset.card + 1) -
                  (_root_.SymplecticTableau.remFinset (pref₀.map (· - 1)).toFinset).card :=
                mt hcond_iff.mpr h1
              have hodd_x : ¬ Even x := by rw [Nat.even_iff] at hev_y ⊢; omega
              rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1),
                ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
              rw [show pref₀ ++ [x] = (pref₀ ++ [x]) by rfl,
                remCol_append_singleton_eq_of_odd hodd_x]
              exact ih_p
          · have hcond1 : ¬ (Even y ∧ x + 1 = y ∧
                y < 2 * (pref₀.length + 2) - (remCol pref₀).length - 1) := fun h ↦ hxy1 h.2.1
            have hnot_pred : (y - 1) - 1 ∉ ((pref₀ ++ [x]).map (· - 1)).toFinset := by
              intro hm
              rw [List.mem_toFinset, List.mem_map] at hm
              rcases hm with ⟨w, hw, hweq⟩
              have hw1 : 1 ≤ w := hpos_px w hw
              rcases List.mem_append.mp hw with hw0 | hwx
              · have hwx_lt : w < x := (List.pairwise_append.mp ha_px).2.2 w hw0 x (by simp)
                omega
              · simp only [List.mem_singleton] at hwx; omega
            rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond1),
              _root_.SymplecticTableau.remFinset_insert_gt_not_pred hlt_y hnot_pred]
            exact ih_px
        · have hcond1 : ¬ (Even y ∧ x + 1 = y ∧
              y < 2 * (pref₀.length + 2) - (remCol pref₀).length - 1) := fun h ↦ hev_y h.1
          have hev_ym1 : Even (y - 1) := by rw [Nat.even_iff] at hev_y ⊢; omega
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcond1),
            _root_.SymplecticTableau.remFinset_insert_gt_even hlt_y hev_ym1]
          exact ih_px

private theorem toFinset_remCol_eq {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (remCol a).toFinset =
      (_root_.SymplecticTableau.remFinset (a.map (· - 1)).toFinset).image (· + 1) :=
  toFinset_remCol_eq_aux a.length a le_rfl ha hpos

private theorem length_remCol_eq_card_remFinset {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (remCol a).length = (_root_.SymplecticTableau.remFinset (a.map (· - 1)).toFinset).card := by
  rw [← List.toFinset_card_of_nodup (remCol_nodup ha.nodup), toFinset_remCol_eq ha hpos,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

/-! ### 1. Reduction map on column lists -/

/-- **Watanabe's reduction map** `redCol a` on a column list `a`, retaining all entries of `a`
not belonging to `remCol a`. -/
@[expose] def redCol (a : List ℕ) : List ℕ :=
  a.filter fun x ↦ decide (x ∉ remCol a)

/-- Definitional formula for `Young.redCol`. -/
theorem redCol_def (a : List ℕ) : redCol a = a.filter fun x ↦ decide (x ∉ remCol a) := rfl

/-- Evaluation of `Young.redCol` on the empty list. -/
@[simp]
theorem redCol_nil : redCol [] = [] := rfl

/-- `redCol a` is a sublist of `a`. -/
theorem redCol_sublist (a : List ℕ) : (redCol a).Sublist a := List.filter_sublist

/-- Membership in `redCol a` characterizes elements of `a` not in `remCol a`. -/
@[simp, grind =]
theorem mem_redCol_iff {a : List ℕ} {x : ℕ} : x ∈ redCol a ↔ x ∈ a ∧ x ∉ remCol a := by
  simp [redCol_def]

private theorem filter_mem_eq_of_sublist {s a : List ℕ} (hsub : s.Sublist a) (ha : a.Nodup) :
    a.filter (fun x ↦ decide (x ∈ s)) = s := by
  induction hsub with
  | slnil => simp
  | @cons s a x hsub ih =>
    have hx_not : x ∉ a := (List.nodup_cons.mp ha).1
    have ha' : a.Nodup := (List.nodup_cons.mp ha).2
    have hx_not_s : x ∉ s := fun hx ↦ hx_not (hsub.subset hx)
    simp [hx_not_s, ih ha']
  | @cons_cons s a x hsub ih =>
    have hx_not : x ∉ a := (List.nodup_cons.mp ha).1
    have ha' : a.Nodup := (List.nodup_cons.mp ha).2
    have hcongr : a.filter (fun y ↦ decide (y ∈ x :: s)) = a.filter (fun y ↦ decide (y ∈ s)) := by
      refine List.filter_congr fun y hy ↦ ?_
      have hne : y ≠ x := fun heq ↦ hx_not (heq ▸ hy)
      simp [hne]
    rw [List.filter_cons_of_pos (by simp), hcongr, ih ha']

/-- For a duplicate-free column `a`, `(redCol a).length = a.length - (remCol a).length`. -/
theorem length_redCol {a : List ℕ} (ha : a.Nodup) :
    (redCol a).length = a.length - (remCol a).length := by
  have hfilt : a.filter (fun x ↦ decide (x ∈ remCol a)) = remCol a :=
    filter_mem_eq_of_sublist (remCol_sublist a) ha
  have hsum := List.length_eq_length_filter_add (l := a) (fun x ↦ decide (x ∈ remCol a))
  have hred_eq : redCol a = a.filter (fun x ↦ !decide (x ∈ remCol a)) := by
    rw [redCol_def]
    exact List.filter_congr fun _ _ ↦ by simp
  rw [hfilt, ← hred_eq] at hsum
  omega

/-- Reduction preserves the strict bounded column property `IsStrictBoundedColumn`. -/
theorem isStrictBoundedColumn_redCol {n l : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n l a) :
    IsStrictBoundedColumn n (redCol a).length (redCol a) :=
  ha.sublist (redCol_sublist a)

private theorem toFinset_redCol_eq {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (redCol a).toFinset =
      (_root_.SymplecticTableau.redFinset (a.map (· - 1)).toFinset).image (· + 1) := by
  ext x
  simp only [List.mem_toFinset, mem_redCol_iff, Finset.mem_image,
    _root_.SymplecticTableau.redFinset_def, Finset.mem_sdiff, List.mem_map]
  constructor
  · rintro ⟨hxa, hxrem⟩
    have hx1 : 1 ≤ x := hpos x hxa
    refine ⟨x - 1, ⟨⟨x, hxa, rfl⟩, fun hm ↦ hxrem ?_⟩, by omega⟩
    rw [← List.mem_toFinset, toFinset_remCol_eq ha hpos, Finset.mem_image]
    exact ⟨x - 1, hm, by omega⟩
  · rintro ⟨z, ⟨⟨w, hwa, rfl⟩, hzrem⟩, rfl⟩
    have hw1 : 1 ≤ w := hpos w hwa
    have hweq : w - 1 + 1 = w := by omega
    rw [hweq]
    refine ⟨hwa, fun hrem ↦ hzrem ?_⟩
    rw [← List.mem_toFinset, toFinset_remCol_eq ha hpos, Finset.mem_image] at hrem
    rcases hrem with ⟨u, hu, hu_eq⟩
    rwa [show w - 1 = u by omega]

private theorem map_sub_one_toFinset_redCol_eq {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    ((redCol a).map (· - 1)).toFinset =
      _root_.SymplecticTableau.redFinset (a.map (· - 1)).toFinset := by
  ext z
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← List.mem_toFinset, toFinset_redCol_eq ha hpos, Finset.mem_image] at hx
    rcases hx with ⟨w, hw, rfl⟩
    simpa using hw
  · intro hz
    refine ⟨z + 1, ?_, by omega⟩
    rw [← List.mem_toFinset, toFinset_redCol_eq ha hpos, Finset.mem_image]
    exact ⟨z, hz, rfl⟩

private theorem length_redCol_eq_card_redFinset {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    (redCol a).length = (_root_.SymplecticTableau.redFinset (a.map (· - 1)).toFinset).card := by
  rw [length_redCol ha.nodup, length_remCol_eq_card_remFinset ha hpos,
    _root_.SymplecticTableau.card_redFinset,
    List.toFinset_card_of_nodup (map_sub_one_nodup ha.nodup hpos), List.length_map]

/-! ### 2. Initial intervals and empty-reduction characterization -/

/-- For even `l`, `redCol (List.range' 1 l) = []`. -/
theorem redCol_range'_one_even {l : ℕ} (hl : Even l) : redCol (List.range' 1 l) = [] := by
  rw [redCol_def, remCol_range'_one_even hl, List.filter_eq_nil_iff]
  intro x hx; simp [hx]

/-- For odd `l`, `redCol (List.range' 1 l) = [l]`. -/
theorem redCol_range'_one_odd {l : ℕ} (hl : ¬ Even l) : redCol (List.range' 1 l) = [l] := by
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact absurd Even.zero hl
    · exact hpos
  have heq : List.range' 1 l = List.range' 1 (l - 1) ++ [l] := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, range'_one_add]
    simp [List.range', show 1 + (l - 1) = l by omega]
  rw [redCol_def, remCol_range'_one_odd hl, heq, List.filter_append]
  have h1 : (List.range' 1 (l - 1)).filter (fun x ↦ decide (x ∉ List.range' 1 (l - 1))) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [hx]
  rw [h1, List.nil_append, List.filter_cons_of_pos (by simp; omega), List.filter_nil]

/-- `redCol a = []` if and only if `a` has even length and `a = List.range' 1 a.length`. -/
theorem redCol_eq_nil_iff {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    redCol a = [] ↔ Even a.length ∧ a = List.range' 1 a.length := by
  rw [← remCol_eq_self_iff ha hpos]
  constructor
  · intro hnil
    have hlen : (redCol a).length = 0 := by simp [hnil]
    rw [length_redCol ha.nodup] at hlen
    have hle : a.length ≤ (remCol a).length := by omega
    exact (remCol_sublist a).eq_of_length (le_antisymm (length_remCol_le a) hle)
  · intro heq
    rw [redCol_def, heq, List.filter_eq_nil_iff]; intro x hx; simp [hx]

/-! ### 3. Symplecticness, length bounds, and injectivity -/

private theorem isSymplecticCol_iff_isSymplecticFinset_map_sub_one {b : List ℕ}
    (hb : b.Pairwise (· < ·)) (hpos : ∀ x ∈ b, 1 ≤ x) :
    IsSymplecticCol b ↔ _root_.SymplecticTableau.IsSymplecticFinset (b.map (· - 1)).toFinset := by
  let s := (b.map (· - 1)).toFinset
  have hnd : (b.map (· - 1)).Nodup := map_sub_one_nodup hb.nodup hpos
  have hcard : s.card = b.length := by simp [s, List.toFinset_card_of_nodup hnd]
  let f : Fin s.card → ℕ := fun k ↦ b[k.val]'(hcard ▸ k.isLt) - 1
  have hf_mem : ∀ k : Fin s.card, f k ∈ s := fun k ↦ by
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨b[k.val]'(hcard ▸ k.isLt), List.getElem_mem _, rfl⟩
  have hf_mono : StrictMono f := fun i j hij ↦ by
    dsimp only [f]
    have hi : i.val < b.length := hcard ▸ i.isLt
    have hj : j.val < b.length := hcard ▸ j.isLt
    have hlt := (List.pairwise_iff_getElem.mp hb) i.val j.val hi hj hij
    have hi1 : 1 ≤ b[i.val] := hpos _ (List.getElem_mem hi)
    have hj1 : 1 ≤ b[j.val] := hpos _ (List.getElem_mem hj)
    omega
  have huniq := Finset.orderEmbOfFin_unique (s := s) (h := rfl) hf_mem hf_mono
  rw [isSymplecticCol_iff, _root_.SymplecticTableau.isSymplecticFinset_iff]
  constructor <;> intro h k hk
  · have hbk : k < b.length := hcard ▸ hk
    have hval := congrFun huniq ⟨k, hk⟩
    change b[k]'hbk - 1 = s.orderEmbOfFin rfl ⟨k, hk⟩ at hval
    have hk_sym := h k hbk
    rw [← hval]
    omega
  · have hsk : k < s.card := hcard.symm ▸ hk
    have hval := congrFun huniq ⟨k, hsk⟩
    change b[k]'hk - 1 = s.orderEmbOfFin rfl ⟨k, hsk⟩ at hval
    have hk_sym := h k hsk
    rw [← hval] at hk_sym
    have hk1 : 1 ≤ b[k] := hpos _ (List.getElem_mem hk)
    omega

/-- The reduction `redCol a` of any strictly increasing positive column `a` satisfies the King
symplectic column condition. -/
theorem isSymplecticCol_redCol {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    IsSymplecticCol (redCol a) := by
  have hpw_red : (redCol a).Pairwise (· < ·) := ha.sublist (redCol_sublist a)
  have hpos_red : ∀ x ∈ redCol a, 1 ≤ x := fun x hx ↦ hpos x ((redCol_sublist a).subset hx)
  rw [isSymplecticCol_iff_isSymplecticFinset_map_sub_one hpw_red hpos_red,
    map_sub_one_toFinset_redCol_eq ha hpos]
  exact _root_.SymplecticTableau.isSymplecticFinset_redFinset (a.map (· - 1)).toFinset

/-- `redCol a = a` if and only if `a` satisfies the King symplectic column condition. -/
theorem redCol_eq_self_iff_isSymplecticCol {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) : redCol a = a ↔ IsSymplecticCol a := by
  rw [isSymplecticCol_iff_isSymplecticFinset_map_sub_one ha hpos,
    ← _root_.SymplecticTableau.redFinset_eq_self_iff, ← map_sub_one_toFinset_redCol_eq ha hpos]
  have hpw_red : (redCol a).Pairwise (· < ·) := ha.sublist (redCol_sublist a)
  have hpos_red : ∀ x ∈ redCol a, 1 ≤ x := fun x hx ↦ hpos x ((redCol_sublist a).subset hx)
  exact ⟨fun heq ↦ by rw [heq],
    fun hfin ↦ eq_of_pairwise_lt_of_map_sub_one_toFinset_eq hpw_red ha hpos_red hpos hfin⟩

/-- For a strict bounded column `a` of length `l` in `{1, …, 2n}`,
`(redCol a).length ≤ min l (2 * n - l)`. -/
theorem length_redCol_le_min {n l : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n l a) :
    (redCol a).length ≤ min l (2 * n - l) := by
  rw [isStrictBoundedColumn_iff] at ha
  rcases ha with ⟨hlen, hpair, hbnd⟩
  have hpos : ∀ x ∈ a, 1 ≤ x := fun x hx ↦ (hbnd x hx).1
  have hle_l : (redCol a).length ≤ l := by
    simpa [hlen] using (redCol_sublist a).length_le
  refine le_min hle_l ?_
  have hsub : (a.map (· - 1)).toFinset ⊆ Finset.range (2 * n) := by
    intro z hz
    rw [List.mem_toFinset, List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hx_bnd := hbnd x hx
    exact Finset.mem_range.mpr (by omega)
  have hcard := _root_.SymplecticTableau.card_redFinset_add_card_le_two_mul hsub
  rw [← length_redCol_eq_card_redFinset hpair hpos,
    List.toFinset_card_of_nodup (map_sub_one_nodup hpair.nodup hpos),
    List.length_map, hlen] at hcard
  omega

/-- For any duplicate-free column `a`, `a.length - (redCol a).length` is even. -/
theorem even_sub_length_redCol {a : List ℕ} (ha : a.Nodup) :
    Even (a.length - (redCol a).length) := by
  rw [length_redCol ha, Nat.sub_sub_self (length_remCol_le a)]
  exact even_length_remCol a

/-- **Injectivity of `redCol`** on strict bounded columns of equal length `l` in `{1, …, 2n}`. -/
theorem redCol_injOn {n l : ℕ} {a a' : List ℕ} (ha : IsStrictBoundedColumn n l a)
    (ha' : IsStrictBoundedColumn n l a') (hred : redCol a = redCol a') : a = a' := by
  rw [isStrictBoundedColumn_iff] at ha ha'
  rcases ha with ⟨hlen, hpair, hbnd⟩
  rcases ha' with ⟨hlen', hpair', hbnd'⟩
  have hpos : ∀ x ∈ a, 1 ≤ x := fun x hx ↦ (hbnd x hx).1
  have hpos' : ∀ x ∈ a', 1 ≤ x := fun x hx ↦ (hbnd' x hx).1
  have hcard : (a.map (· - 1)).toFinset.card = (a'.map (· - 1)).toFinset.card := by
    rw [List.toFinset_card_of_nodup (map_sub_one_nodup hpair.nodup hpos),
      List.toFinset_card_of_nodup (map_sub_one_nodup hpair'.nodup hpos'),
      List.length_map, List.length_map, hlen, hlen']
  have hred_fin : _root_.SymplecticTableau.redFinset (a.map (· - 1)).toFinset =
      _root_.SymplecticTableau.redFinset (a'.map (· - 1)).toFinset := by
    rw [← map_sub_one_toFinset_redCol_eq hpair hpos,
      ← map_sub_one_toFinset_redCol_eq hpair' hpos', hred]
  exact eq_of_pairwise_lt_of_map_sub_one_toFinset_eq hpair hpair' hpos hpos'
    (_root_.SymplecticTableau.redFinset_eq_of_card_eq hcard hred_fin)

/-! ### 4. Concrete witnesses for `Young.redCol` -/

private theorem redCol_witness_one_two : redCol [1, 2] = [] := by
  simp [redCol_def, remCol_def, remColRev_cons_cons]

private theorem redCol_witness_partial : redCol [1, 3, 4] = [1] := by
  simp [redCol_def, remCol_def, remColRev_cons_cons, Nat.even_iff]

end Young

/-! ### 5. Reduction maps on `TauCeti.BoundedSSYT` and `Young.SymplecticTableau` -/

namespace TauCeti.BoundedSSYT

open Young

private theorem toColFinset_eq_map_sub_one_colList {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    _root_.SymplecticTableau.toColFinset T = (T.colList.map (· - 1)).toFinset := by
  ext z
  simp only [_root_.SymplecticTableau.mem_toColFinset, List.mem_toFinset, List.mem_map,
    colList_def, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨T.val i 0 + 1, ⟨⟨i, hi⟩, rfl⟩, Nat.add_sub_cancel _ 1⟩
  · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    exact ⟨i, hi, Nat.add_sub_cancel _ 1⟩

private theorem redColLen_eq_sub_rem_length {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    _root_.SymplecticTableau.redColLen T = l - T.rem.length := by
  rw [_root_.SymplecticTableau.redColLen, _root_.SymplecticTableau.card_redFinset,
    _root_.SymplecticTableau.card_toColFinset, rem_def,
    length_remCol_eq_card_remFinset T.pairwise_lt_colList
      fun x hx ↦ (T.mem_colList_bounds x hx).1,
    toColFinset_eq_map_sub_one_colList]

private theorem colList_cast {n t₁ t₂ : ℕ} (ht : t₁ = t₂)
    (G : SymplecticTableau n (YoungDiagram.vertical t₁)) :
    (ht ▸ G).val.colList = G.val.colList := by
  subst ht
  rfl

private theorem isKingSymplectic_of_isSymplectic {n : ℕ} {μ : YoungDiagram}
    {T : BoundedSSYT (2 * n) μ} (h : _root_.SymplecticTableau.IsSymplectic T) :
    T.IsKingSymplectic :=
  (_root_.SymplecticTableau.isSymplectic_iff).mp h

/-- Watanabe's reduced symplectic tableau `T.red` of shape
`YoungDiagram.vertical (l - T.rem.length)` associated with
`T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)`. -/
def red {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    SymplecticTableau n (YoungDiagram.vertical (l - T.rem.length)) :=
  redColLen_eq_sub_rem_length T ▸
    ⟨_root_.SymplecticTableau.redCol T,
      isKingSymplectic_of_isSymplectic (_root_.SymplecticTableau.isSymplectic_redCol T)⟩

/-- The 1-based column entries of `T.red` equal `redCol T.colList`. -/
@[simp]
theorem colList_red {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.val.colList = redCol T.colList := by
  rw [red, colList_cast]
  let hT := _root_.SymplecticTableau.redCol T
  have hpw_1 : hT.colList.Pairwise (· < ·) := hT.pairwise_lt_colList
  have hpos_1 : ∀ x ∈ hT.colList, 1 ≤ x := fun x hx ↦ (hT.mem_colList_bounds x hx).1
  have hpw_2 : (redCol T.colList).Pairwise (· < ·) :=
    T.pairwise_lt_colList.sublist (redCol_sublist T.colList)
  have hpos_2 : ∀ x ∈ redCol T.colList, 1 ≤ x := fun x hx ↦
    (T.mem_colList_bounds x ((redCol_sublist T.colList).subset hx)).1
  refine eq_of_pairwise_lt_of_map_sub_one_toFinset_eq hpw_1 hpw_2 hpos_1 hpos_2 ?_
  rw [← toColFinset_eq_map_sub_one_colList hT, _root_.SymplecticTableau.toColFinset_redCol,
    map_sub_one_toFinset_redCol_eq T.pairwise_lt_colList
      fun x hx ↦ (T.mem_colList_bounds x hx).1,
    toColFinset_eq_map_sub_one_colList T]

/-- `T.red.1.colList = T.colList` if and only if `T` is symplectic. -/
theorem red_colList_eq_iff {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.val.colList = T.colList ↔ T.IsKingSymplectic := by
  rw [colList_red, redCol_eq_self_iff_isSymplecticCol T.pairwise_lt_colList
      fun x hx ↦ (T.mem_colList_bounds x hx).1,
    ← isKingSymplectic_iff_isSymplecticCol]

/-- `T.red.1.colList = []` if and only if `l` is even and `T.colList = List.range' 1 l`. -/
theorem red_colList_eq_nil_iff {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.red.val.colList = [] ↔ Even l ∧ T.colList = List.range' 1 l := by
  rw [colList_red, redCol_eq_nil_iff T.pairwise_lt_colList
      fun x hx ↦ (T.mem_colList_bounds x hx).1,
    T.length_colList]

/-- Watanabe's bundled reduction map `redSigma` from `BoundedSSYT (2 * n) (YoungDiagram.vertical l)`
into the disjoint union of `SymplecticTableau n (YoungDiagram.vertical t)` over
`t ≤ min l (2 * n - l)` with `Even (l - t)`. -/
@[expose] def redSigma {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    Σ t : {t : ℕ // t ≤ min l (2 * n - l) ∧ Even (l - t)},
      SymplecticTableau n (YoungDiagram.vertical t.val) :=
  have hlen : (redCol T.colList).length = l - T.rem.length := by
    rw [length_redCol T.pairwise_lt_colList.nodup, T.length_colList, rem_def]
  have hmin : l - T.rem.length ≤ min l (2 * n - l) := by
    rw [← hlen]; exact length_redCol_le_min T.isStrictBoundedColumn_colList
  have heven : Even (l - (l - T.rem.length)) := by
    have hrem_le : T.rem.length ≤ l := by
      rw [rem_def]; simpa [T.length_colList] using length_remCol_le T.colList
    rw [Nat.sub_sub_self hrem_le, rem_def]; exact even_length_remCol T.colList
  ⟨⟨l - T.rem.length, hmin, heven⟩, T.red⟩

/-- The target column height of `T.redSigma` is `l - T.rem.length`. -/
@[simp]
theorem redSigma_fst_val {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.redSigma.1.val = l - T.rem.length := rfl

/-- The symplectic tableau component of `T.redSigma` is `T.red`. -/
@[simp]
theorem redSigma_snd {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.redSigma.2 = T.red := rfl

/-- The 1-based column entries of `T.redSigma.2` equal `redCol T.colList`. -/
theorem colList_redSigma_snd {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.redSigma.2.val.colList = redCol T.colList :=
  colList_red T

end TauCeti.BoundedSSYT

namespace Young

open TauCeti

/-- **Injectivity of the reduction map** `TauCeti.BoundedSSYT.redSigma`. -/
theorem redSigma_injective {n l : ℕ} :
    Function.Injective (BoundedSSYT.redSigma (n := n) (l := l)) := by
  intro T T' h
  have hcol : T.redSigma.2.val.colList = T'.redSigma.2.val.colList :=
    congrArg (fun p : Σ t : {t : ℕ // t ≤ min l (2 * n - l) ∧ Even (l - t)},
      SymplecticTableau n (YoungDiagram.vertical t.val) ↦ p.2.val.colList) h
  rw [BoundedSSYT.colList_redSigma_snd, BoundedSSYT.colList_redSigma_snd] at hcol
  have heq_entries : T.colList = T'.colList :=
    redCol_injOn T.isStrictBoundedColumn_colList T'.isStrictBoundedColumn_colList hcol
  exact (boundedSSYTColEquiv n l).injective (Subtype.ext heq_entries)

/-- On the non-symplectic tableau `(1, 2)` in `BoundedSSYT 4 (vertical 2)`, reduction yields the
empty symplectic column. -/
theorem colList_red_ofColList_one_two :
    (ofColList (n := 2) (l := 2) (a := [1, 2]) (by decide)).red.val.colList = [] := by
  rw [BoundedSSYT.colList_red, colList_ofColList]
  exact redCol_witness_one_two

end Young

namespace Young.SymplecticTableau

open TauCeti

/-- On the symplectic witness `(1, 3)` in `SymplecticTableau 2 (vertical 2)`, reduction fixes its
column entries. -/
theorem colList_red_witnessOneThree : witnessOneThree.val.red.val.colList = [1, 3] := by
  rw [(BoundedSSYT.red_colList_eq_iff witnessOneThree.val).mpr witnessOneThree.property]
  simp

end Young.SymplecticTableau
