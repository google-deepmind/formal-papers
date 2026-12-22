/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.EdelmanGreene.Vexillary

/-!
# Top-Row Characterization of Vexillary Edelman--Greene Tableaux

This module proves that for every `2143`-avoiding (vexillary) permutation `σ ≠ 1` and every
Edelman--Greene tableau `P : EGTableau n` with `P.wordProd = σ`, the top row `P.rows.headD []`
is uniquely determined as `EdelmanGreene.rotheRightIndices σ`:

1. **Rothe-right indices (`EdelmanGreene.rotheRightIndices`)**: the strictly increasing list of
indices
   `i < n` with `0 < Equiv.Perm.lehmerCode σ i`, having length `(rightInversionDiagram σ).colLen 0`.
2. **Upper inclusion (`EdelmanGreene.headD_egTableau_subset_rotheRightIndices`)**: every entry of
   `P.rows.headD []` lies in `rotheRightIndices P.wordProd`, proved by tracking the rightmost
   run-end inversion of `wordProd (toFinWord n row_0)` through reduced concatenation.
3. **Sublist lower bound (`EdelmanGreene.length_sublist_egRowWord_le_headD`)**: every strictly
increasing
   sublist of `egRowWord T` has length at most `(T.headD []).length`.
4. **Top-row identity (`EdelmanGreene.headD_egTableau_eq_rotheRightIndices_of_avoids_perm2143`)**:
using
   Lascoux--Schützenberger Lemma 2.3, the common Rothe-column anchor `v₀` yields a strictly
   increasing sublist `[v₀, ..., σ⁻¹ v₀ - 1]` of length `(rotheRightIndices σ).length`, forcing
   `P.rows.headD [] = rotheRightIndices σ`.

## Main declarations

- `EdelmanGreene.rotheRightIndices`, `EdelmanGreene.mem_rotheRightIndices_iff`,
  `EdelmanGreene.pairwise_lt_rotheRightIndices`, `EdelmanGreene.length_rotheRightIndices`:
  strictly increasing list of right-inversion active positions.
- `EdelmanGreene.headD_egTableau_subset_rotheRightIndices`: top-row subset inclusion for arbitrary
  Edelman--Greene tableaux.
- `EdelmanGreene.length_sublist_egRowWord_le_headD`: column-index bound on strictly increasing
  sublists
  of `egRowWord T`.
- `EdelmanGreene.headD_egTableau_eq_rotheRightIndices_of_avoids_perm2143`: exact top-row
  determination
  for `2143`-avoiding permutations.

## References

* P. Edelman and C. Greene, *Balanced tableaux*, Adv. Math. 63 (1987), 42--99.
* A. Lascoux and M.-P. Schützenberger, *Schubert polynomials and the Littlewood--Richardson rule*,
  Lett. Math. Phys. 10 (1985), 111--124.
* Alex Bouquet, Andrés R. Vindas-Meléndez, *Combinatorial Results on Barcode Lattices*,
  arXiv:2312.08705 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EdelmanGreene

open TauCeti

open Finset List

/-! ### Top-Row Bounds, Increasing Sublists, and Rothe-Right Indices -/

section TopRowAndSublists

variable {n : ℕ}

/-- The strictly increasing list of indices `i : ℕ` (`i < n`) with
`0 < Equiv.Perm.lehmerCode σ i`. -/
def rotheRightIndices (σ : Equiv.Perm (Fin n)) : List ℕ :=
  ((List.finRange n).filter fun i : Fin n ↦ decide (0 < Equiv.Perm.lehmerCode σ i)).map Fin.val

/-- Defining equation for `EdelmanGreene.rotheRightIndices`. -/
theorem rotheRightIndices_def (σ : Equiv.Perm (Fin n)) :
    rotheRightIndices σ =
      ((List.finRange n).filter fun i : Fin n ↦ decide (0 < Equiv.Perm.lehmerCode σ i)).map Fin.val
      :=
  (rfl)

@[simp, grind =]
theorem mem_rotheRightIndices_iff {σ : Equiv.Perm (Fin n)} {x : ℕ} :
    x ∈ rotheRightIndices σ ↔ ∃ hx : x < n, 0 < Equiv.Perm.lehmerCode σ ⟨x, hx⟩ := by
  rw [rotheRightIndices_def, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_filter, decide_eq_true_eq] at hi
    exact ⟨i.isLt, hi.2⟩
  · rintro ⟨hx, hpos⟩
    exact ⟨⟨x, hx⟩, List.mem_filter.mpr ⟨mem_finRange _, decide_eq_true hpos⟩, rfl⟩

theorem pairwise_lt_rotheRightIndices (σ : Equiv.Perm (Fin n)) :
    (rotheRightIndices σ).Pairwise (· < ·) := by
  rw [rotheRightIndices_def, pairwise_map]
  have hpw : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simpa [Fin.lt_def] using hij
  exact (hpw.filter _).imp fun h ↦ h

theorem lt_sub_one_of_mem_rotheRightIndices {σ : Equiv.Perm (Fin n)} {x : ℕ}
    (hx : x ∈ rotheRightIndices σ) : x < n - 1 := by
  obtain ⟨hx_lt, hpos⟩ := mem_rotheRightIndices_iff.mp hx
  by_contra hle
  have hzero : Equiv.Perm.lehmerCode σ ⟨x, hx_lt⟩ = 0 := by
    rw [Equiv.Perm.lehmerCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hj, _⟩
    have hj_lt := j.isLt
    rw [Fin.lt_def] at hj
    dsimp only at hj
    omega
  omega

@[simp, grind =]
theorem length_rotheRightIndices (σ : Equiv.Perm (Fin n)) :
    (rotheRightIndices σ).length = (rightInversionDiagram σ).colLen 0 := by
  rw [rotheRightIndices_def, length_map, colLen_rightInversionDiagram,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp [Finset.mem_filter]

theorem length_rotheRightIndices_pos_of_ne_one {σ : Equiv.Perm (Fin n)} (hne : σ ≠ 1) :
    rotheRightIndices σ ≠ [] := by
  intro hnil
  have h0 : (rightInversionDiagram σ).colLen 0 = 0 := by
    rw [← length_rotheRightIndices, hnil, length_nil]
  have hbot : rightInversionDiagram σ = ⊥ := by
    refine YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    rintro ⟨r, c⟩ hmem
    have hc0 : (r, 0) ∈ rightInversionDiagram σ :=
      (rightInversionDiagram σ).isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le c⟩) hmem
    rw [YoungDiagram.mem_iff_lt_colLen, h0] at hc0
    exact Nat.not_lt_zero r hc0
  have hcard : (rightInversionDiagram σ).card = 0 := by rw [hbot]; simp
  rw [card_rightInversionDiagram, (permCoxeterSystem n).length_eq_zero_iff] at hcard
  exact hne hcard

private theorem wordProd_toFinWord_of_lt {row : List ℕ} (hrow : row.Pairwise (· < ·))
    (hb : ∀ z ∈ row, z < n - 1) {y : ℕ} (hy : y < n) (hlt : ∀ z ∈ row, y < z) :
    (permCoxeterSystem n).wordProd (toFinWord n row) ⟨y, hy⟩ = ⟨y, hy⟩ := by
  induction row with
  | nil => simp
  | cons a row ih =>
    have ha : a < n - 1 := hb a mem_cons_self
    have hay : y < a := hlt a mem_cons_self
    rw [toFinWord_cons_of_lt ha, ← singleton_append, (permCoxeterSystem n).wordProd_append,
      Equiv.Perm.mul_apply, ih hrow.tail (fun z hz ↦ hb z (mem_cons_of_mem _ hz))
        (fun z hz ↦ hlt z (mem_cons_of_mem _ hz))]
    rw [permCoxeterSystem_wordProd, List.map_singleton, List.prod_singleton]
    apply Fin.ext
    rw [TauCeti.BraidGroup.val_transposition_apply]
    dsimp only
    split_ifs <;> omega

theorem wordProd_toFinWord_mem_and_runEnd {row : List ℕ} (hrow : row.Pairwise (· < ·))
    (hb : ∀ z ∈ row, z < n - 1) {x : ℕ} (hx : x ∈ row) :
    ((permCoxeterSystem n).wordProd (toFinWord n row) ⟨x, by have := hb x hx; omega⟩ : ℕ) =
        x + 1 ∧
      ∃ b : ℕ, ∃ hb_lt : b + 1 < n, x < b + 1 ∧
        ((permCoxeterSystem n).wordProd (toFinWord n row) ⟨b + 1, hb_lt⟩ : ℕ) ≤ x := by
  induction row generalizing x with
  | nil => simp at hx
  | cons a row ih =>
    have ha : a < n - 1 := hb a mem_cons_self
    have hb' : ∀ z ∈ row, z < n - 1 := fun z hz ↦ hb z (mem_cons_of_mem _ hz)
    have hgt_tail : ∀ z ∈ row, a < z := (pairwise_cons.mp hrow).1
    rcases mem_cons.mp hx with rfl | hx_tail
    · have hfix_a : (permCoxeterSystem n).wordProd (toFinWord n row) ⟨x, by omega⟩ =
          ⟨x, by omega⟩ :=
        wordProd_toFinWord_of_lt hrow.tail hb' _ hgt_tail
      have hval : ((permCoxeterSystem n).wordProd (toFinWord n (x :: row))
          ⟨x, by omega⟩ : ℕ) = x + 1 := by
        rw [toFinWord_cons_of_lt ha, ← singleton_append, (permCoxeterSystem n).wordProd_append,
          Equiv.Perm.mul_apply, hfix_a, permCoxeterSystem_wordProd, List.map_singleton,
          List.prod_singleton, TauCeti.BraidGroup.val_transposition_apply]
        simp
      refine ⟨hval, ?_⟩
      by_cases ha1 : x + 1 ∈ row
      · obtain ⟨_, b, hb_lt, hxb, hle⟩ := ih hrow.tail hb' ha1
        refine ⟨b, hb_lt, by omega, ?_⟩
        rw [toFinWord_cons_of_lt ha, ← singleton_append, (permCoxeterSystem n).wordProd_append,
          Equiv.Perm.mul_apply, permCoxeterSystem_wordProd, List.map_singleton,
          List.prod_singleton, TauCeti.BraidGroup.val_transposition_apply]
        have hfix_le : ((permCoxeterSystem n).wordProd (toFinWord n row)
            ⟨b + 1, hb_lt⟩ : ℕ) = x + 1 := by
          by_contra hne
          have hlt_a1 : ((permCoxeterSystem n).wordProd (toFinWord n row)
              ⟨b + 1, hb_lt⟩ : ℕ) ≤ x := by omega
          have hval_lt : ∀ u : ℕ, ∀ hu : u < n, u ≤ x →
              (permCoxeterSystem n).wordProd (toFinWord n row) ⟨u, hu⟩ = ⟨u, hu⟩ :=
            fun u hu hua ↦ wordProd_toFinWord_of_lt hrow.tail hb' hu
              fun z hz ↦ hua.trans_lt (hgt_tail z hz)
          have hu_eq := hval_lt _ (Fin.isLt _) hlt_a1
          have hinj := ((permCoxeterSystem n).wordProd (toFinWord n row)).injective
          have hcontra : (⟨b + 1, hb_lt⟩ : Fin n) =
              ⟨((permCoxeterSystem n).wordProd (toFinWord n row) ⟨b + 1, hb_lt⟩ : ℕ),
                Fin.isLt _⟩ :=
            hinj (by simpa using hu_eq.symm)
          have hval_c : b + 1 =
              ((permCoxeterSystem n).wordProd (toFinWord n row) ⟨b + 1, hb_lt⟩ : ℕ) :=
            congrArg Fin.val hcontra
          omega
        rw [hfix_le]
        dsimp only
        split_ifs <;> omega
      · refine ⟨x, by omega, Nat.lt_succ_self x, ?_⟩
        have hfix_a1 : (permCoxeterSystem n).wordProd (toFinWord n row) ⟨x + 1, by omega⟩ =
            ⟨x + 1, by omega⟩ := by
          refine wordProd_toFinWord_of_lt hrow.tail hb' _ fun z hz ↦ ?_
          exact lt_of_le_of_ne (hgt_tail z hz) (fun hza ↦ ha1 (hza ▸ hz))
        rw [toFinWord_cons_of_lt ha, ← singleton_append, (permCoxeterSystem n).wordProd_append,
          Equiv.Perm.mul_apply, hfix_a1, permCoxeterSystem_wordProd, List.map_singleton,
          List.prod_singleton, TauCeti.BraidGroup.val_transposition_apply]
        dsimp only
        split_ifs <;> omega
    · have hax : a < x := hgt_tail x hx_tail
      obtain ⟨hx_eq, b, hb_lt, hxb, hle⟩ := ih hrow.tail hb' hx_tail
      refine ⟨?_, b, hb_lt, hxb, ?_⟩
      · rw [toFinWord_cons_of_lt ha, ← singleton_append, (permCoxeterSystem n).wordProd_append,
          Equiv.Perm.mul_apply, permCoxeterSystem_wordProd, List.map_singleton,
          List.prod_singleton, TauCeti.BraidGroup.val_transposition_apply, hx_eq]
        dsimp only
        split_ifs <;> omega
      · rw [toFinWord_cons_of_lt ha, ← singleton_append, (permCoxeterSystem n).wordProd_append,
          Equiv.Perm.mul_apply, permCoxeterSystem_wordProd, List.map_singleton,
          List.prod_singleton, TauCeti.BraidGroup.val_transposition_apply]
        dsimp only
        split_ifs <;> omega

private theorem inversion_of_isReduced_append {u v : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced (u ++ v)) {i j : Fin n} (hij : i < j)
    (hinv : (permCoxeterSystem n).wordProd v j < (permCoxeterSystem n).wordProd v i) :
    (permCoxeterSystem n).wordProd (u ++ v) j < (permCoxeterSystem n).wordProd (u ++ v) i := by
  let α := (permCoxeterSystem n).wordProd u
  let β := (permCoxeterSystem n).wordProd v
  have hαβ : (permCoxeterSystem n).wordProd (u ++ v) = α * β :=
    (permCoxeterSystem n).wordProd_append u v
  have hu : (permCoxeterSystem n).IsReduced u := by
    have ht := hred.take u.length
    rwa [take_left] at ht
  have hv : (permCoxeterSystem n).IsReduced v := by
    have hd := hred.drop u.length
    rwa [drop_left] at hd
  have hlen : (permCoxeterSystem n).length (α * β) =
      (permCoxeterSystem n).length α + (permCoxeterSystem n).length β := by
    rw [← hαβ, hred.eq, length_append, hu.eq, hv.eq]
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion,
    permCoxeterSystem_length_eq_card_inversion] at hlen
  let Iα := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ α p.2 < α p.1
  let Iβ := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ β p.2 < β p.1
  let Iαβ := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ α (β p.2) < α (β p.1)
  let S₁ := Iβ.filter fun p ↦ α (β p.2) < α (β p.1)
  let S₂ := Iβ.filter fun p ↦ α (β p.1) < α (β p.2)
  let S₃ := (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ β p.1 < β p.2).filter
    fun p ↦ α (β p.2) < α (β p.1)
  have hIβ : Iβ.card = S₁.card + S₂.card := by
    have hsplit : Iβ = S₁ ∪ S₂ := by
      ext ⟨p, q⟩
      simp only [S₁, S₂, Iβ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hpq, hβ⟩
        rcases lt_trichotomy (α (β q)) (α (β p)) with h | h | h
        · exact Or.inl ⟨⟨hpq, hβ⟩, h⟩
        · exact absurd ((α * β).injective h.symm) (ne_of_lt hpq)
        · exact Or.inr ⟨⟨hpq, hβ⟩, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro ⟨p, q⟩ h1 h2
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hIαβ : Iαβ.card = S₁.card + S₃.card := by
    have hsplit : Iαβ = S₁ ∪ S₃ := by
      ext ⟨p, q⟩
      simp only [S₁, S₃, Iαβ, Iβ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hpq, hα⟩
        rcases lt_trichotomy (β q) (β p) with h | h | h
        · exact Or.inl ⟨⟨hpq, h⟩, hα⟩
        · exact absurd (β.injective h.symm) (ne_of_lt hpq)
        · exact Or.inr ⟨⟨hpq, h⟩, hα⟩
      · rintro (⟨⟨hpq, _⟩, hα⟩ | ⟨⟨hpq, _⟩, hα⟩) <;> exact ⟨hpq, hα⟩
    have hdisj : Disjoint S₁ S₃ := by
      rw [Finset.disjoint_left]
      intro ⟨p, q⟩ h1 h2
      obtain ⟨h1', _⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2', _⟩ := Finset.mem_filter.mp h2
      obtain ⟨_, hβ1⟩ := (Finset.mem_filter.mp h1').2
      obtain ⟨_, hβ2⟩ := (Finset.mem_filter.mp h2').2
      exact lt_asymm hβ1 hβ2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hS23 : S₂.card + S₃.card ≤ Iα.card := by
    have hdisj : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro ⟨p, q⟩ h1 h2
      obtain ⟨h1', _⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2', _⟩ := Finset.mem_filter.mp h2
      obtain ⟨_, hβ1⟩ := (Finset.mem_filter.mp h1').2
      obtain ⟨_, hβ2⟩ := (Finset.mem_filter.mp h2').2
      exact lt_asymm hβ1 hβ2
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if β p.2 < β p.1 then (β p.2, β p.1) else (β p.1, β p.2)) ?_ ?_
    · intro ⟨p, q⟩ hp
      simp only [Finset.mem_coe, Finset.mem_union, S₂, S₃, Iβ, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨_, hβ⟩, hα⟩ | ⟨⟨_, hβ⟩, hα⟩
      · simp only [hβ, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, hα⟩
      · simp only [not_lt.mpr hβ.le, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, hα⟩
    · intro ⟨p₁, q₁⟩ hp1 ⟨p₂, q₂⟩ hp2 heq
      simp only [Finset.mem_coe, Finset.mem_union, S₂, S₃, Iβ, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp1 with ⟨⟨hp1, hβ1⟩, _⟩ | ⟨⟨hp1, hβ1⟩, _⟩ <;>
        rcases hp2 with ⟨⟨hp2, hβ2⟩, _⟩ | ⟨⟨hp2, hβ2⟩, _⟩
      · simp only [hβ1, hβ2, ↓reduceIte, Prod.mk.injEq] at heq
        exact Prod.ext (β.injective heq.2) (β.injective heq.1)
      · simp only [hβ1, not_lt.mpr hβ2.le, ↓reduceIte, Prod.mk.injEq] at heq
        have hpq1 : p₁ = q₂ := β.injective heq.2
        have hqp1 : q₁ = p₂ := β.injective heq.1
        subst hpq1 hqp1
        exact absurd (hp1.trans hp2) (lt_irrefl _)
      · simp only [not_lt.mpr hβ1.le, hβ2, ↓reduceIte, Prod.mk.injEq] at heq
        have hpq1 : p₁ = q₂ := β.injective heq.1
        have hqp1 : q₁ = p₂ := β.injective heq.2
        subst hpq1 hqp1
        exact absurd (hp1.trans hp2) (lt_irrefl _)
      · simp only [not_lt.mpr hβ1.le, not_lt.mpr hβ2.le, ↓reduceIte, Prod.mk.injEq] at heq
        exact Prod.ext (β.injective heq.1) (β.injective heq.2)
  have hS2_zero : S₂.card = 0 := by
    have hlen' : Iαβ.card = Iα.card + Iβ.card := hlen
    omega
  rw [Finset.card_eq_zero] at hS2_zero
  rw [hαβ]
  by_contra hnot
  have hne : α (β j) ≠ α (β i) := fun h ↦ (ne_of_lt hij) ((α * β).injective h.symm)
  have hlt_opp : α (β i) < α (β j) := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hmemS2 : (i, j) ∈ S₂ :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hinv⟩, hlt_opp⟩
  rw [hS2_zero] at hmemS2
  simp at hmemS2

/-- Every entry in the top row `P.rows.headD []` of an Edelman--Greene tableau `P` belongs to
`rotheRightIndices P.wordProd`. -/
theorem headD_egTableau_subset_rotheRightIndices {P : EGTableau n} {x : ℕ}
    (hx : x ∈ P.rows.headD []) : x ∈ rotheRightIndices P.wordProd := by
  cases hrows : P.rows with
  | nil => simp [hrows] at hx
  | cons row rows =>
    simp only [hrows, headD_cons] at hx
    have hpw : row.Pairwise (· < ·) := P.isEGTableauRows.pairwise_lt row (hrows ▸ mem_cons_self)
    have hbrow : ∀ z ∈ row, z < n - 1 := fun z hz ↦
      P.lt_sub_one z (by rw [hrows]; exact mem_flatten_of_mem mem_cons_self hz)
    obtain ⟨hx_eq, b, hb_lt, hxb, hle⟩ := wordProd_toFinWord_mem_and_runEnd hpw hbrow hx
    have hx_lt : x < n := (hbrow x hx).trans_le (Nat.sub_le n 1)
    have hinv_row : (permCoxeterSystem n).wordProd (toFinWord n row) ⟨b + 1, hb_lt⟩ <
        (permCoxeterSystem n).wordProd (toFinWord n row) ⟨x, hx_lt⟩ := by
      rw [Fin.lt_def, hx_eq]
      omega
    have hred : (permCoxeterSystem n).IsReduced
        (egFinRowWord n rows ++ toFinWord n row) := by
      have hpr := P.isReduced
      rw [hrows, egFinRowWord_cons] at hpr
      exact hpr
    have hinv_all := inversion_of_isReduced_append hred (Fin.lt_def.mpr hxb) hinv_row
    rw [← egFinRowWord_cons, ← hrows, ← EGTableau.finRowWord_def, ← P.wordProd_def] at hinv_all
    refine mem_rotheRightIndices_iff.mpr ⟨hx_lt, ?_⟩
    rw [Equiv.Perm.lehmerCode_def]
    exact Finset.card_pos.mpr ⟨⟨b + 1, hb_lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hxb, hinv_all⟩⟩

private theorem range'_sublist_map_val_of_wordProd_eq {ω : List (Fin (n - 1))} {v₀ c₀ : Fin n}
    (hvc : v₀ ≤ c₀) (hw : (permCoxeterSystem n).wordProd ω c₀ = v₀) :
    (List.range' v₀.val (c₀.val - v₀.val)).Sublist (ω.map Fin.val) := by
  induction ω generalizing v₀ with
  | nil =>
    simp only [(permCoxeterSystem n).wordProd_nil, Equiv.Perm.coe_one, id_eq] at hw
    subst hw
    simp
  | cons a ω ih =>
    rw [← singleton_append, (permCoxeterSystem n).wordProd_append, Equiv.Perm.mul_apply,
      permCoxeterSystem_wordProd, List.map_singleton, List.prod_singleton] at hw
    let y := (permCoxeterSystem n).wordProd ω c₀
    change TauCeti.BraidGroup.transposition a y = v₀ at hw
    have hy : (TauCeti.BraidGroup.transposition a y : ℕ) = v₀.val := congrArg Fin.val hw
    rw [TauCeti.BraidGroup.val_transposition_apply] at hy
    rw [List.map_cons]
    split_ifs at hy with hy1 hy2
    · have hv_le : (⟨y.val, y.isLt⟩ : Fin n) ≤ c₀ := by
        rw [Fin.le_def]; dsimp only [y]; omega
      have hsub := ih hv_le rfl
      have hr : List.range' y.val (c₀.val - y.val) =
          y.val :: List.range' v₀.val (c₀.val - v₀.val) := by
        have hlen : c₀.val - y.val = (c₀.val - v₀.val) + 1 := by omega
        rw [hlen, List.range'_succ]
        congr 2
        rw [hy1, hy]
      rw [hr] at hsub
      exact (sublist_cons_self _ _).trans (hsub.trans (sublist_cons_self _ _))
    · by_cases hlt : v₀.val < c₀.val
      · have hy2' : y.val = a.val + 1 := hy2
        have hy' : a.val = v₀.val := hy
        have hv_le : (⟨y.val, y.isLt⟩ : Fin n) ≤ c₀ := by
          rw [Fin.le_def]; simp only; omega
        have hsub := ih hv_le rfl
        have hr : List.range' v₀.val (c₀.val - v₀.val) =
            a.val :: List.range' y.val (c₀.val - y.val) := by
          have hy_eq : y.val = v₀.val + 1 := by omega
          have hlen : c₀.val - v₀.val = (c₀.val - y.val) + 1 := by omega
          rw [hlen, List.range'_succ, hy]
          congr 2
          exact hy_eq.symm
        rw [hr]
        exact List.Sublist.cons_cons a.val hsub
      · have heq : c₀.val - v₀.val = 0 := by omega
        rw [heq, List.range'_zero]
        exact List.nil_sublist _
    · have hy_eq : y = v₀ := Fin.ext hy
      exact (ih (hy_eq ▸ hvc) hy_eq).trans (sublist_cons_self _ _)

private theorem length_sublist_egRowWord_aux {T : List (List ℕ)} (hT : T.IsEGTableauRows)
    {u : List ℕ} (hu : u.Pairwise (· < ·)) (hsub : u.Sublist (egRowWord T))
    (hne : u ≠ []) :
    ∃ (c : ℕ) (hc : c < (T.headD []).length),
      u.length ≤ c + 1 ∧ (T.headD [])[c] ≤ u.getLast hne := by
  induction T generalizing u with
  | nil =>
    rw [egRowWord_nil] at hsub
    exact absurd (List.eq_nil_of_sublist_nil hsub) hne
  | cons row rows ih =>
    rw [egRowWord_cons] at hsub
    obtain ⟨u₁, u₂, hu_eq, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hsub
    subst hu_eq
    have hpw_row : row.Pairwise (· < ·) := hT.pairwise_lt row mem_cons_self
    have hsublist_row_le : ∀ {v : List ℕ} (hv : v.Sublist row) (hv_ne : v ≠ []),
        ∃ (c : ℕ) (hc : c < row.length), v.length ≤ c + 1 ∧ row[c] = v.getLast hv_ne := by
      intro v hv hv_ne
      obtain ⟨c, hc, hce⟩ := getElem_of_mem (hv.subset (getLast_mem hv_ne))
      refine ⟨c, hc, ?_, hce⟩
      have hdrop : ∀ {a b : List ℕ}, a.Sublist b → ∀ hane : a ≠ [],
          ∃ i : ℕ, ∃ hi : i < b.length, b[i] = a.getLast hane ∧ a.Sublist (b.take (i + 1)) := by
        intro a b hab hane
        induction hab with
        | slnil => exact absurd rfl hane
        | cons x hab' ih' =>
          obtain ⟨i, hi, heq, hsub'⟩ := ih' hane
          refine ⟨i + 1, by simpa using hi, by simpa using heq, ?_⟩
          rw [List.take_succ_cons]
          exact List.Sublist.cons x hsub'
        | cons_cons x hab' ih' =>
          rename_i l₁ l₂
          cases l₁ with
          | nil => exact ⟨0, by simp, by simp, by simp⟩
          | cons y ys =>
            obtain ⟨i, hi, heq, hsub'⟩ := ih' (cons_ne_nil y ys)
            refine ⟨i + 1, by simpa using hi, by simpa using heq, ?_⟩
            rw [List.take_succ_cons]
            exact List.Sublist.cons_cons x hsub'
      obtain ⟨i, hi, heqi, hsub_i⟩ := hdrop hv hv_ne
      have hget : row.get ⟨i, hi⟩ = row.get ⟨c, hc⟩ := by
        simpa [List.get_eq_getElem] using heqi.trans hce.symm
      have heq_idx : i = c :=
        congrArg Fin.val ((sortedLT_iff_pairwise.mpr hpw_row).strictMono_get.injective hget)
      have htake : v.Sublist (row.take (c + 1)) := heq_idx ▸ hsub_i
      exact htake.length_le.trans (by simp [length_take])
    by_cases h₁ : u₁ = []
    · subst h₁
      simp only [nil_append, headD_cons] at hne ⊢
      obtain ⟨c, hc, hlen, hlast⟩ := hsublist_row_le hsub₂ hne
      exact ⟨c, hc, hlen, hlast.le⟩
    · by_cases h₂ : u₂ = []
      · subst h₂
        rw [append_nil] at hu
        simp only [append_nil, headD_cons] at hne ⊢
        obtain ⟨c, hc, hlen, hlast⟩ := ih hT.tail hu hsub₁ h₁
        have hab := hT.isChain
        cases rows with
        | nil => simp at hc
        | cons r₁ rest =>
          simp only [List.isChain_cons_cons] at hab
          have hc_row : c < row.length := hc.trans_le hab.1.length_le
          exact ⟨c, hc_row, hlen, (hab.1.getElem_lt c hc_row hc).le.trans hlast⟩
      · obtain ⟨hu₁_pw, _, hu_rel⟩ := pairwise_append.mp hu
        obtain ⟨c₁, hc₁, hlen₁, hlast₁⟩ := ih hT.tail hu₁_pw hsub₁ h₁
        have hab := hT.isChain
        cases rows with
        | nil => simp at hc₁
        | cons r₁ rest =>
          simp only [List.isChain_cons_cons, headD_cons] at hab hlast₁ hc₁ ⊢
          have hc₁_row : c₁ < row.length := hc₁.trans_le hab.1.length_le
          have hlast_lt_head : u₁.getLast h₁ < u₂.head h₂ :=
            hu_rel _ (getLast_mem h₁) _ (head_mem h₂)
          have hrow_c₁_lt_head : row[c₁] < u₂.head h₂ :=
            (hab.1.getElem_lt c₁ hc₁_row hc₁).trans_le (hlast₁.trans hlast_lt_head.le)
          obtain ⟨j₀, hj₀, hhead_eq⟩ := getElem_of_mem (hsub₂.subset (head_mem h₂))
          have hc₁_lt_j₀ : c₁ < j₀ := by
            by_contra hle
            have hge := (sortedLT_iff_pairwise.mpr hpw_row).getElem_le_getElem_iff
              (hi := hj₀) (hj := hc₁_row) |>.mpr (Nat.le_of_not_gt hle)
            omega
          have hsub_drop : ∀ {a b : List ℕ}, a.Sublist b → ∀ ha_ne : a ≠ [],
              ∃ i j : ℕ, ∃ hi : i < b.length, ∃ hj : j < b.length,
                b[i] = a.head ha_ne ∧ b[j] = a.getLast ha_ne ∧ a.length + i ≤ j + 1 := by
            intro a b hab' ha_ne
            induction hab' with
            | slnil => exact absurd rfl ha_ne
            | cons x hab'' ih' =>
              obtain ⟨i, j, hi, hj, hhi, hhj, hlen⟩ := ih' ha_ne
              exact ⟨i + 1, j + 1, by simpa using hi, by simpa using hj,
                by simpa using hhi, by simpa using hhj, by omega⟩
            | cons_cons x hab'' ih' =>
              rename_i l₁ l₂
              cases l₁ with
              | nil => exact ⟨0, 0, by simp, by simp, by simp, by simp, by simp⟩
              | cons y ys =>
                obtain ⟨i, j, hi, hj, hhi, hhj, hlen⟩ := ih' (cons_ne_nil y ys)
                exact ⟨0, j + 1, by simp, by simpa using hj, by simp,
                  by simpa using hhj, by simp only [length_cons] at hlen ⊢; omega⟩
          obtain ⟨i, j, hi, hj, hi_eq, hj_eq, hlen₂⟩ := hsub_drop hsub₂ h₂
          have hget : row.get ⟨i, hi⟩ = row.get ⟨j₀, hj₀⟩ := by
            simpa [List.get_eq_getElem] using hi_eq.trans hhead_eq.symm
          have hi_j₀ : i = j₀ :=
            congrArg Fin.val ((sortedLT_iff_pairwise.mpr hpw_row).strictMono_get.injective hget)
          subst hi_j₀
          refine ⟨j, hj, ?_, ?_⟩
          · rw [length_append]
            omega
          · rw [getLast_append_right h₂, hj_eq]

/-- Every strictly increasing sublist of `egRowWord T` for a nonempty `IsEGTableauRows` tableau `T`
has length at most `(T.headD []).length`. -/
theorem length_sublist_egRowWord_le_headD {T : List (List ℕ)} (hT : T.IsEGTableauRows)
    {u : List ℕ} (hu : u.Pairwise (· < ·)) (hsub : u.Sublist (egRowWord T)) :
    u.length ≤ (T.headD []).length := by
  by_cases hne : u = []
  · simp [hne]
  · obtain ⟨c, hc, hlen, _⟩ := length_sublist_egRowWord_aux hT hu hsub hne
    exact hlen.trans hc

private theorem exists_rotheCol_anchor_of_avoids_perm2143 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) (hne : σ ≠ 1) :
    ∃ v₀ : Fin n,
      (∀ i : Fin n, i.val ∈ rotheRightIndices σ → v₀ < σ i ∧ i < σ.symm v₀) ∧
      v₀ ≤ σ.symm v₀ ∧
      (rotheRightIndices σ).length + v₀.val = (σ.symm v₀).val := by
  have hnest := (rotheRow_nested_iff_avoidsPattern_perm2143 σ).mpr hav
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val ∈ rotheRightIndices σ
  have hS_ne : S.Nonempty := by
    have hr := length_rotheRightIndices_pos_of_ne_one hne
    obtain ⟨x, hx⟩ := exists_mem_of_ne_nil _ hr
    obtain ⟨hx_lt, _⟩ := mem_rotheRightIndices_iff.mp hx
    exact ⟨⟨x, hx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hmin : ∃ i₀ ∈ S, ∀ i ∈ S, rotheRow σ i₀ ⊆ rotheRow σ i := by
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S (fun i ↦ (rotheRow σ i).card) hS_ne
    refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
    rcases hnest i₀ i with hsub | hsub
    · exact hsub
    · exact (Finset.eq_of_subset_of_card_le hsub (hmin i hi)).symm.subset
  obtain ⟨i₀, hi₀, hi₀_sub⟩ := hmin
  have hi₀_mem := (Finset.mem_filter.mp hi₀).2
  obtain ⟨_, hpos₀⟩ := mem_rotheRightIndices_iff.mp hi₀_mem
  have hcard_pos : 0 < (rotheRow σ i₀).card := by simpa [card_rotheRow] using hpos₀
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hcard_pos
  have hc₀_zero : Equiv.Perm.lehmerCode σ (σ.symm v₀) = 0 := by
    by_contra hpos
    have hmem : (σ.symm v₀).val ∈ rotheRightIndices σ :=
      mem_rotheRightIndices_iff.mpr ⟨(σ.symm v₀).isLt, Nat.pos_of_ne_zero hpos⟩
    have hdot := mem_rotheRow_iff.mp (hi₀_sub (σ.symm v₀)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩) hv₀)
    exact lt_irrefl _ hdot.2
  have hge_c₀ : ∀ j : Fin n, σ.symm v₀ ≤ j → v₀ ≤ σ j := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simp
    · by_contra hlt_v
      have hmem_j : j ∈ Finset.univ.filter fun k : Fin n ↦ σ.symm v₀ < k ∧ σ k < σ (σ.symm v₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa using not_le.mp hlt_v⟩
      have hcard_p : 0 < Equiv.Perm.lehmerCode σ (σ.symm v₀) := by
        rw [Equiv.Perm.lehmerCode_def]
        exact Finset.card_pos.mpr ⟨j, hmem_j⟩
      omega
  have hlt_v₀_lt_c₀ : ∀ i : Fin n, σ i < v₀ → i < σ.symm v₀ := by
    intro i hi
    by_contra hge
    exact absurd (hge_c₀ i (not_lt.mp hge)) (not_le.mpr hi)
  have hsplit_c₀ :
      (Finset.univ.filter fun i : Fin n ↦ i < σ.symm v₀) =
        S ∪ (Finset.univ.filter fun i : Fin n ↦ σ i < v₀) := by
    ext i
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hic
      rcases lt_trichotomy (σ i) v₀ with hlt | heq | hgt
      · exact Or.inr hlt
      · exact absurd (σ.injective (heq.trans (σ.apply_symm_apply v₀).symm)) (ne_of_lt hic)
      · refine Or.inl (mem_rotheRightIndices_iff.mpr ⟨i.isLt, ?_⟩)
        rw [← card_rotheRow]
        exact Finset.card_pos.mpr ⟨v₀, mem_rotheRow_iff.mpr ⟨hgt, hic⟩⟩
    · rintro (hiS | hiv)
      · exact (mem_rotheRow_iff.mp
          (hi₀_sub i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩) hv₀)).2
      · exact hlt_v₀_lt_c₀ i hiv
  have hdisj : Disjoint S (Finset.univ.filter fun i : Fin n ↦ σ i < v₀) := by
    rw [Finset.disjoint_left]
    intro i hiS hiv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiv
    have hdot := mem_rotheRow_iff.mp
      (hi₀_sub i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩) hv₀)
    exact lt_asymm hiv hdot.1
  have hcard_c₀ : (Finset.univ.filter fun i : Fin n ↦ i < σ.symm v₀).card = (σ.symm v₀).val := by
    rw [show (Finset.univ.filter fun i : Fin n ↦ i < σ.symm v₀) =
        Finset.univ.filter fun i : Fin n ↦ i.val < (σ.symm v₀).val from rfl,
      Fin.card_filter_val_lt, Nat.min_eq_right (σ.symm v₀).isLt.le]
  have hcard_v₀ : (Finset.univ.filter fun i : Fin n ↦ σ i < v₀).card = v₀.val := by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ σ i < v₀).card =
        (Finset.univ.filter fun w : Fin n ↦ w < v₀).card := by
      refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro a _ b _ hab; exact σ.injective hab
      · intro w hw
        refine ⟨σ.symm w, by simpa using hw, σ.apply_symm_apply w⟩
    rw [hbij, show (Finset.univ.filter fun w : Fin n ↦ w < v₀) =
        Finset.univ.filter fun w : Fin n ↦ w.val < v₀.val from rfl,
      Fin.card_filter_val_lt, Nat.min_eq_right v₀.isLt.le]
  have hcard_S : S.card = (rotheRightIndices σ).length := by
    rw [← List.toFinset_card_of_nodup (pairwise_lt_rotheRightIndices σ).nodup]
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi; simpa [S] using hi
    · intro a _ b _ hab; exact Fin.ext hab
    · intro x hx
      rw [List.mem_toFinset] at hx
      obtain ⟨hx_lt, _⟩ := mem_rotheRightIndices_iff.mp hx
      exact ⟨⟨x, hx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S] using hx⟩, rfl⟩
  have hsum := congrArg Finset.card hsplit_c₀
  rw [Finset.card_union_of_disjoint hdisj, hcard_c₀, hcard_S, hcard_v₀] at hsum
  refine ⟨v₀, fun i hi ↦ ?_, Fin.le_def.mpr (by omega), hsum.symm⟩
  exact mem_rotheRow_iff.mp (hi₀_sub i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) hv₀)

theorem eq_of_pairwise_lt_subset_le_length :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x ∈ l₁, x ∈ l₂) → l₂.length ≤ l₁.length → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ _ hlen
    simp only [length_nil, Nat.le_zero, length_eq_zero_iff] at hlen
    exact hlen.symm
  | cons a as ih =>
    intro l₂ hpw₁ hpw₂ hsub hlen
    cases l₂ with
    | nil => exact absurd (hsub a mem_cons_self) (not_mem_nil)
    | cons b bs =>
      have hab : b ≤ a := by
        rcases mem_cons.mp (hsub a mem_cons_self) with rfl | hab'
        · exact le_rfl
        · exact ((pairwise_cons.mp hpw₂).1 a hab').le
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hsub' : ∀ x ∈ as, x ∈ bs := fun x hx ↦ by
          rcases mem_cons.mp (hsub x (mem_cons_of_mem _ hx)) with rfl | hx'
          · exact absurd ((pairwise_cons.mp hpw₁).1 x hx) (lt_irrefl x)
          · exact hx'
        congr 1
        exact ih hpw₁.tail hpw₂.tail hsub' (by simpa using hlen)
      · exfalso
        have hsub' : ∀ x ∈ a :: as, x ∈ bs := fun x hx ↦ by
          rcases mem_cons.mp (hsub x hx) with hxb | hx'
          · rcases mem_cons.mp hx with rfl | hx''
            · exact absurd hxb (ne_of_gt hlt)
            · have := (pairwise_cons.mp hpw₁).1 b (hxb ▸ hx''); omega
          · exact hx'
        have hincl : (a :: as).length ≤ bs.length := by
          have hfin : (a :: as).toFinset ⊆ bs.toFinset := fun x hx ↦ by
            rw [List.mem_toFinset] at hx ⊢
            exact hsub' x hx
          have hnd2 : bs.Nodup := (pairwise_cons.mp hpw₂).2.nodup
          have hle := Finset.card_le_card hfin
          rwa [List.toFinset_card_of_nodup hpw₁.nodup, List.toFinset_card_of_nodup hnd2] at hle
        simp only [length_cons] at hlen hincl
        omega

/-- For any `2143`-avoiding permutation `σ ≠ 1` and any `P : EGTableau n` with `P.wordProd = σ`,
the top row `P.rows.headD []` equals `rotheRightIndices σ`. -/
theorem headD_egTableau_eq_rotheRightIndices_of_avoids_perm2143 {σ : Equiv.Perm (Fin n)}
    (hav : σ.AvoidsPattern PatternPerm.perm2143) (hne : σ ≠ 1)
    {P : EGTableau n} (hP : P.wordProd = σ) :
    P.rows.headD [] = rotheRightIndices σ := by
  have hsub : ∀ x ∈ P.rows.headD [], x ∈ rotheRightIndices σ := fun x hx ↦
    hP ▸ headD_egTableau_subset_rotheRightIndices hx
  have hpw_head : (P.rows.headD []).Pairwise (· < ·) := by
    cases h : P.rows with
    | nil => simp
    | cons r rs => exact P.isEGTableauRows.pairwise_lt r (h ▸ mem_cons_self)
  obtain ⟨v₀, _, hvc, hlen_sum⟩ := exists_rotheCol_anchor_of_avoids_perm2143 hav hne
  have hwp : (permCoxeterSystem n).wordProd P.finRowWord (σ.symm v₀) = v₀ := by
    rw [← P.wordProd_def, hP, σ.apply_symm_apply]
  have hrange := range'_sublist_map_val_of_wordProd_eq hvc hwp
  rw [EGTableau.finRowWord_def, egFinRowWord_def, map_val_toFinWord (fun z hz ↦
    P.lt_sub_one z ((egRowWord_perm_flatten P.rows).subset hz))] at hrange
  have hpw_range : (List.range' v₀.val ((σ.symm v₀).val - v₀.val)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hij
  have hle_len := length_sublist_egRowWord_le_headD P.isEGTableauRows hpw_range hrange
  rw [List.length_range'] at hle_len
  have hlen_ge : (rotheRightIndices σ).length ≤ (P.rows.headD []).length := by omega
  exact eq_of_pairwise_lt_subset_le_length hpw_head (pairwise_lt_rotheRightIndices σ) hsub hlen_ge

end TopRowAndSublists

end EdelmanGreene
