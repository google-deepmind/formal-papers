/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.SuperPlactic.Insertion
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.RobinsonSchensted
public import TauCeti.Combinatorics.Young.Schensted.Bumping
public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord

/-!
# Super Robinson--Schensted Correspondence, Standardization, and Recovery

This module establishes the full word-level and diagram-level super Robinson--Schensted
correspondence over any signed totally ordered alphabet $(\alpha, \varepsilon)$:

1. **Word-level Robinson--Schensted (`superRS`, `superRSEquiv`)**: defines `superRS ε w` as
   `(T(w), r(w))`, proves tableau validity, content preservation, lattice-word recording,
   injectivity (`superRS_injective`), characterization (`exists_superRS_eq_iff`), bijection
   (`superRSEquiv`), and agreement with `TauCeti.robinsonSchensted` at $\varepsilon \equiv 0$.
2. **Standardization compatibility (`robinsonSchensted_stdWord`)**: shows that classical
   Robinson--Schensted on `stdWord ε w` produces the exact same insertion tableau rows (modulo
   projection to first coordinates) and recording word as `superRS ε w`.
3. **Diagram-level super Robinson--Schensted (`SuperTableau.rowInsert`, `SuperTableau.colInsert`,
   `SuperTableau.ofWord`, `SuperTableau.recording`, `SuperTableau.rsEquiv`,
   `SuperTableau.rsFinEquiv`)**: establishes left (column) insertion via transpose/parity-flip
   duality, the bijection between words and same-shape pairs `(T, Q)`, and column-reading recovery
   `T(R(T)) = T` (`SuperTableau.superRS_fst_colReading`,
   `SuperTableau.ofWord_colReading_apply`).

## Main declarations

- `SuperPlactic.superRS`, `SuperPlactic.superRSEquiv`, `SuperPlactic.robinsonSchensted_stdWord`:
  word-level super Robinson--Schensted correspondence and standardization compatibility.
- `SuperPlactic.SuperTableau.rowInsert`, `SuperPlactic.SuperTableau.colInsert`,
  `SuperPlactic.SuperTableau.ofWord`, `SuperPlactic.SuperTableau.recording`,
  `SuperPlactic.SuperTableau.rsEquiv`, `SuperPlactic.SuperTableau.rsFinEquiv`,
  `SuperPlactic.SuperTableau.ofWord_colReading_apply`: diagram-level insertion, left insertion,
  column-reading recovery, and the super Robinson--Schensted bijection.

## References

* Nohra Hage, *A super Robinson-Schensted-Knuth correspondence with symmetry and the super
  Littlewood-Richardson rule*, arXiv:2206.15451 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SuperPlactic

open TauCeti List

/-! ### Word-level super Robinson--Schensted correspondence -/

section SuperRS

variable {α : Type*} [LinearOrder α]

/-- Word-level super Robinson--Schensted correspondence: computes the super insertion tableau row
list and the lattice recording word of a word `w : List α`. -/
def superRS (ε : α → ZMod 2) (w : List α) : List (List α) × List ℕ :=
  w.foldl (fun p x ↦ (superRowInsert ε x p.1, p.2 ++ [superRowInsertIndex ε x p.1])) ([], [])

@[simp]
theorem superRS_nil (ε : α → ZMod 2) : superRS ε ([] : List α) = ([], []) :=
  rfl

@[simp]
theorem superRS_append_singleton (ε : α → ZMod 2) (w : List α) (x : α) :
    superRS ε (w ++ [x]) =
      (superRowInsert ε x (superRS ε w).1,
        (superRS ε w).2 ++ [superRowInsertIndex ε x (superRS ε w).1]) := by
  simp [superRS]

theorem isSuperTableauRows_superRS_fst (ε : α → ZMod 2) (w : List α) :
    (superRS ε w).1.IsSuperTableauRows ε := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih => simpa using isSuperTableauRows_superRowInsert ε ih x

theorem flatten_superRS_fst_perm (ε : α → ZMod 2) (w : List α) :
    (superRS ε w).1.flatten.Perm w := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [superRS_append_singleton]
    refine (flatten_superRowInsert_perm ε x _).trans ?_
    exact (ih.cons x).trans (perm_append_singleton x w).symm

@[simp]
theorem length_superRS_snd (ε : α → ZMod 2) (w : List α) : (superRS ε w).2.length = w.length := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih => simp [ih]

theorem superRS_snd_prefix_append (ε : α → ZMod 2) (u v : List α) :
    (superRS ε u).2 <+: (superRS ε (u ++ v)).2 := by
  induction v using reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← append_assoc, superRS_append_singleton]
    exact ih.trans (prefix_append _ _)

theorem getElem_superRS_snd (ε : α → ZMod 2) (w : List α) (i : ℕ)
    (hi : i < (superRS ε w).2.length) :
    (superRS ε w).2[i] =
      superRowInsertIndex ε (w[i]'(by simpa using hi)) (superRS ε (w.take i)).1 := by
  have hiw : i < w.length := by simpa using hi
  have hw : w = w.take i ++ [w[i]] ++ w.drop (i + 1) := by simp
  have hpre := superRS_snd_prefix_append ε (w.take i ++ [w[i]]) (w.drop (i + 1))
  rw [← hw, superRS_append_singleton] at hpre
  rw [← hpre.getElem (by simp [hiw.le])]
  simp [hiw.le]

theorem length_getD_superRS_fst (ε : α → ZMod 2) (w : List α) (i : ℕ) :
    ((superRS ε w).1.getD i []).length = (superRS ε w).2.count i := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    simp only [superRS_append_singleton, length_getD_superRowInsert, ih, count_append,
      count_singleton, beq_iff_eq]
    split_ifs <;> omega

theorem isLatticeWord_superRS_snd (ε : α → ZMod 2) (w : List α) :
    (superRS ε w).2.IsLatticeWord := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [superRS_append_singleton, isLatticeWord_append_singleton]
    refine ⟨ih, fun i hi ↦ ?_⟩
    rw [← length_getD_superRS_fst, ← length_getD_superRS_fst]
    exact length_getD_succ_lt_of_superRowInsertIndex_eq_succ (isSuperTableauRows_superRS_fst ε w) hi

/-- Injectivity of the word-level super Robinson--Schensted correspondence. -/
theorem superRS_injective (ε : α → ZMod 2) : Function.Injective (superRS ε) := by
  intro w v h
  induction w using reverseRecOn generalizing v with
  | nil =>
    have := congrArg (fun p ↦ p.2.length) h
    simp only [superRS_nil, length_nil, length_superRS_snd] at this
    exact (length_eq_zero_iff.mp this.symm).symm
  | append_singleton w x ih =>
    obtain rfl | ⟨v, y, rfl⟩ := v.eq_nil_or_concat'
    · have := congrArg (fun p ↦ p.2.length) h
      simp at this
    simp only [superRS_append_singleton, Prod.mk.injEq, append_singleton_inj] at h
    obtain ⟨hins, hrec, hidx⟩ := h
    have := (superRowInsertEquiv ε).injective
      (a₁ := (⟨_, isSuperTableauRows_superRS_fst ε w⟩, x))
      (a₂ := (⟨_, isSuperTableauRows_superRS_fst ε v⟩, y))
      (Subtype.ext (by simp [hins, hidx]))
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    rw [ih (Prod.ext this.1 hrec), this.2]

/-- Characterization of the image of `superRS ε`. -/
theorem exists_superRS_eq_iff (ε : α → ZMod 2) {p : List (List α) × List ℕ} :
    (∃ w, superRS ε w = p) ↔
      p.1.IsSuperTableauRows ε ∧ p.2.IsLatticeWord ∧ ∀ i, (p.1.getD i []).length = p.2.count i := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨isSuperTableauRows_superRS_fst ε w, isLatticeWord_superRS_snd ε w,
      length_getD_superRS_fst ε w⟩
  obtain ⟨P, r⟩ := p
  rintro ⟨hP, hr, hshape⟩
  induction r using reverseRecOn generalizing P with
  | nil =>
    cases P with
    | nil => exact ⟨[], rfl⟩
    | cons row _ =>
      have := hshape 0
      simp only [getD_cons_zero, count_nil, length_eq_zero_iff] at this
      exact absurd this (isSuperTableauRows_cons.mp hP).1
  | append_singleton r k ih =>
    obtain ⟨hr', _⟩ := isLatticeWord_append_singleton.mp hr
    have hcorner : (P.getD (k + 1) []).length < (P.getD k []).length := by
      have := hr'.count_succ_le k
      simp only [hshape, count_append, count_singleton, beq_iff_eq]
      split_ifs <;> omega
    obtain ⟨x, -, hins, hidx⟩ := superRowInsert_superRevRowInsert ε hP hcorner
    have hshape' (i : ℕ) : ((superRevRowInsert ε k P).1.getD i []).length = r.count i := by
      have := length_getD_superRowInsert ε x (superRevRowInsert ε k P).1 i
      rw [hins, hidx, hshape, count_append, count_singleton] at this
      simp only [beq_iff_eq] at this
      split_ifs at this <;> omega
    obtain ⟨w, hw⟩ := ih _ (isSuperTableauRows_superRevRowInsert ε hP hcorner) hr' hshape'
    exact ⟨w ++ [x], by simp [hw, hins, hidx]⟩

/-- Word-level super Robinson--Schensted equivalence onto valid super tableau row lists paired
with compatible lattice words. -/
noncomputable def superRSEquiv (ε : α → ZMod 2) :
    List α ≃ { p : List (List α) × List ℕ //
      p.1.IsSuperTableauRows ε ∧ p.2.IsLatticeWord ∧ ∀ i, (p.1.getD i []).length = p.2.count i } :=
  Equiv.ofBijective (fun w ↦ ⟨superRS ε w, (exists_superRS_eq_iff ε).mp ⟨w, rfl⟩⟩)
    ⟨fun _ _ h ↦ superRS_injective ε (congrArg Subtype.val h),
      fun p ↦ ((exists_superRS_eq_iff ε).mpr p.property).imp fun _ hw ↦ Subtype.ext hw⟩

@[simp]
theorem superRSEquiv_apply_coe (ε : α → ZMod 2) (w : List α) :
    (superRSEquiv ε w : List (List α) × List ℕ) = superRS ε w :=
  rfl

/-- On an all-even alphabet (`ε ≡ 0`), `superRS` reduces to `TauCeti.robinsonSchensted`. -/
@[simp]
theorem superRS_zero (w : List α) :
    superRS (fun _ ↦ (0 : ZMod 2)) w = robinsonSchensted w := by
  induction w using reverseRecOn with
  | nil => rw [superRS_nil, robinsonSchensted_nil]
  | append_singleton w x ih =>
    simp [superRS_append_singleton, robinsonSchensted_append_singleton, ih]

end SuperRS

/-! ### Standardization compatibility with classical Robinson--Schensted -/

section StandardizationBridge

variable {α : Type*} [LinearOrder α]

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)) (Nat.not_lt_zero _)

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by
  decide

private def unTagPos (ε : α → ZMod 2) (t : α ×ₗ ℤ) : ℤ :=
  if ε (ofLex t).1 = 0 then (ofLex t).2 else -(ofLex t).2

omit [LinearOrder α] in
private theorem unTagPos_eq_of_eq_zero {ε : α → ZMod 2} {t : α ×ₗ ℤ}
    (h : ε (ofLex t).1 = 0) : unTagPos ε t = (ofLex t).2 := by
  simp [unTagPos, h]

omit [LinearOrder α] in
private theorem unTagPos_stdTag (ε : α → ZMod 2) (x : α) (k : ℤ) :
    unTagPos ε (stdTag ε x k) = k := by
  rcases zmod2_cases (ε x) with hx | hx <;>
    simp [stdTag_def, unTagPos, hx]

omit [LinearOrder α] in
private theorem stdTag_unTagPos (ε : α → ZMod 2) (t : α ×ₗ ℤ) :
    stdTag ε (ofLex t).1 (unTagPos ε t) = t := by
  apply ofLex.injective
  apply Prod.ext
  · rfl
  · rcases zmod2_cases (ε (ofLex t).1) with hx | hx <;>
      simp [stdTag_def, unTagPos, hx]

omit [LinearOrder α] in
private theorem stdWord_append_singleton (ε : α → ZMod 2) (w : List α) (x : α) :
    stdWord ε (w ++ [x]) = stdWord ε w ++ [stdTag ε x (w.length : ℤ)] := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  by_cases hi : i < w.length
  · rw [getElem_stdWord, getElem_append_left hi, getElem_append_left (by simpa using hi),
      getElem_stdWord]
  · simp only [length_stdWord, length_append, length_singleton] at hi₁
    have hieq : i = w.length := by omega
    subst hieq
    rw [getElem_stdWord]
    simp

private theorem lt_iff_superColRel_of_unTagPos_lt (ε : α → ZMod 2) {tx ty : α ×ₗ ℤ}
    (h : (ofLex ty).1 = (ofLex tx).1 → unTagPos ε ty < unTagPos ε tx) :
    tx < ty ↔ superColRel ε (ofLex tx).1 (ofLex ty).1 := by
  have htx : stdTag ε (ofLex tx).1 (unTagPos ε tx) = tx := stdTag_unTagPos ε tx
  have hty : stdTag ε (ofLex ty).1 (unTagPos ε ty) = ty := stdTag_unTagPos ε ty
  rcases lt_trichotomy (ofLex tx).1 (ofLex ty).1 with hlt | heq | hgt
  · constructor
    · intro _; exact superColRel_of_lt hlt
    · intro _
      rw [← htx, ← hty]
      exact stdTag_lt_stdTag_of_lt ε hlt _ _
  · have hstd := stdTag_lt_stdTag_rev_iff_superColRel ε (h heq.symm)
      (x := (ofLex ty).1) (y := (ofLex tx).1)
    rwa [htx, hty] at hstd
  · constructor
    · intro hlt'
      rcases Prod.Lex.lt_iff.mp hlt' with hbad | ⟨heq, _⟩
      · exact absurd hbad (lt_asymm hgt)
      · exact absurd heq hgt.ne'
    · intro hcol
      exact absurd hcol.le (not_le.mpr hgt)

private theorem rowBump_map_fst_of_fresh (ε : α → ZMod 2) {tx : α ×ₗ ℤ} {row : List (α ×ₗ ℤ)}
    (hfresh : ∀ t ∈ row, (ofLex t).1 = (ofLex tx).1 → unTagPos ε t < unTagPos ε tx) :
    (rowBump tx row).1.map (fun t ↦ (ofLex t).1) =
        (superRowBump ε (ofLex tx).1 (row.map fun t ↦ (ofLex t).1)).1 ∧
      (rowBump tx row).2.map (fun t ↦ (ofLex t).1) =
        (superRowBump ε (ofLex tx).1 (row.map fun t ↦ (ofLex t).1)).2 := by
  induction row with
  | nil => simp
  | cons y row ih =>
    have hf : ∀ t ∈ row, (ofLex t).1 = (ofLex tx).1 → unTagPos ε t < unTagPos ε tx :=
      fun t ht ↦ hfresh t (mem_cons_of_mem _ ht)
    have hcmp : tx < y ↔ superColRel ε (ofLex tx).1 (ofLex y).1 :=
      lt_iff_superColRel_of_unTagPos_lt ε (hfresh y mem_cons_self)
    by_cases hlt : tx < y
    · have hcol : superColRel ε (ofLex tx).1 (ofLex y).1 := hcmp.mp hlt
      simp [rowBump_cons_of_lt row hlt, superRowBump_cons_of_colRel _ hcol]
    · have hrow : superRowRel ε (ofLex y).1 (ofLex tx).1 :=
        (not_superColRel_iff ε _ _).mp (hcmp.not.mp hlt)
      obtain ⟨ih₁, ih₂⟩ := ih hf
      simp only [rowBump_cons_of_le row (not_lt.mp hlt), map_cons,
        superRowBump_cons_of_rowRel _ hrow, ih₁, ih₂, and_self]

private def CrossRowTagInv (ε : α → ZMod 2) (P : List (List (α ×ₗ ℤ))) : Prop :=
  ∀ i j, i < j → ∀ t₁ ∈ P.getD i [], ∀ t₂ ∈ P.getD j [],
    (ofLex t₁).1 = (ofLex t₂).1 → unTagPos ε t₂ < unTagPos ε t₁

private theorem crossRowTagInv_rowInsert (ε : α → ZMod 2) {P : List (List (α ×ₗ ℤ))}
    (hP : P.IsTableauRows) (hnodup : P.flatten.Nodup)
    (hsup : ∀ row ∈ P, (row.map fun t ↦ (ofLex t).1).IsSuperRow ε)
    (hcross : CrossRowTagInv ε P) {tx : α ×ₗ ℤ} (htxnot : tx ∉ P.flatten)
    (hfresh : ∀ t ∈ P.flatten, (ofLex t).1 = (ofLex tx).1 → unTagPos ε t < unTagPos ε tx) :
    CrossRowTagInv ε (rowInsert tx P) := by
  induction P generalizing tx with
  | nil =>
    intro i j hij t₁ ht₁ t₂ ht₂
    rcases i with _ | i <;> rcases j with _ | j <;> simp at ht₁ ht₂ ⊢; omega
  | cons row rows ih =>
    obtain ⟨-, hs, -, hrows⟩ := isTableauRows_cons.mp hP
    rw [flatten_cons, nodup_append] at hnodup
    obtain ⟨hnrow, hnrows, hdisj⟩ := hnodup
    have hrow_sup : (row.map fun t ↦ (ofLex t).1).IsSuperRow ε := hsup row mem_cons_self
    have hrows_sup : ∀ r ∈ rows, (r.map fun t ↦ (ofLex t).1).IsSuperRow ε :=
      fun r hr ↦ hsup r (mem_cons_of_mem _ hr)
    have hcross_rows : CrossRowTagInv ε rows := fun i j hij ↦ hcross (i + 1) (j + 1) (by omega)
    cases hb : (rowBump tx row).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none rows hb]
      intro i j hij t₁ ht₁ t₂ ht₂ heq
      rcases i with _ | i
      · rcases j with _ | j
        · omega
        · simp only [getD_cons_zero] at ht₁
          simp only [getD_cons_succ] at ht₂
          have ht₁' := mem_cons.mp ((rowBump_perm tx row).subset (mem_append_left _ ht₁))
          rcases ht₁' with rfl | ht₁row
          · exact hfresh t₂ (by simp [mem_flatten_of_mem_getD ht₂]) heq.symm
          · exact hcross 0 (j + 1) (Nat.zero_lt_succ _) t₁ ht₁row t₂ ht₂ heq
      · rcases j with _ | j
        · omega
        · simp only [getD_cons_succ] at ht₁ ht₂
          exact hcross_rows i j (by omega) t₁ ht₁ t₂ ht₂ heq
    | some ty =>
      have hty_mem : ty ∈ row := mem_of_rowBump_snd_eq_some hb
      have hty_not : ty ∉ rows.flatten := fun h ↦ hdisj _ hty_mem _ h rfl
      have hfresh_ty : ∀ t ∈ rows.flatten, (ofLex t).1 = (ofLex ty).1 →
          unTagPos ε t < unTagPos ε ty := by
        intro t ht heq
        obtain ⟨r', hr', htr'⟩ := mem_flatten.mp ht
        obtain ⟨k, hk, rfl⟩ := getElem_of_mem hr'
        exact hcross 0 (k + 1) (Nat.zero_lt_succ _) ty hty_mem t
          (by simp only [getD_cons_succ]; rwa [getD_eq_getElem rows [] hk]) heq.symm
      have hcross_tail := ih hrows hnrows hrows_sup hcross_rows hty_not hfresh_ty
      rw [rowInsert_cons_of_eq_some rows hb]
      intro i j hij t₁ ht₁ t₂ ht₂ heq
      rcases i with _ | i
      · rcases j with _ | j
        · omega
        · simp only [getD_cons_zero] at ht₁
          simp only [getD_cons_succ] at ht₂
          have ht₁' := mem_cons.mp ((rowBump_perm tx row).subset (mem_append_left _ ht₁))
          have ht₂' :=
            mem_cons.mp ((flatten_rowInsert_perm ty rows).subset (mem_flatten_of_mem_getD ht₂))
          rcases ht₁' with rfl | ht₁row
          · rcases ht₂' with rfl | ht₂rows
            · exact hfresh t₂ (by simp [hty_mem]) heq.symm
            · exact hfresh t₂ (by simp [ht₂rows]) heq.symm
          · rcases ht₂' with hty_eq | ht₂rows
            · subst hty_eq
              obtain ⟨before, after, hroweq, hreseq, hle_pre, htxy⟩ :=
                (rowBump_eq_some_iff tx t₂ row (rowBump tx row).1).mp (Prod.ext rfl hb)
              have htx_not_row : tx ∉ row := fun hc ↦ htxnot (by simp [hc])
              have ht₁_in : t₁ ∈ before ∨ t₁ ∈ after := by
                have hmem : t₁ ∈ before ++ tx :: after := hreseq ▸ ht₁
                simp only [mem_append, mem_cons] at hmem
                rcases hmem with h | rfl | h
                · exact Or.inl h
                · exact absurd ht₁row htx_not_row
                · exact Or.inr h
              have hlt_row : row.SortedLT := hs.sortedLT_of_nodup hnrow
              rw [hroweq, sortedLT_iff_pairwise, pairwise_append, pairwise_cons] at hlt_row
              have hps := hrow_sup
              rw [isSuperRow_def, hroweq, map_append, map_cons, pairwise_append,
                pairwise_cons] at hps
              have hty_lt : t₂ < t₁ := by
                rcases ht₁_in with hb' | ha'
                · exfalso
                  have hle1 : t₁ ≤ tx := hle_pre t₁ hb'
                  have hfst_tx : (ofLex tx).1 = (ofLex t₂).1 :=
                    le_antisymm (Prod.Lex.monotone_fst_ofLex htxy.le)
                      (heq ▸ Prod.Lex.monotone_fst_ofLex hle1)
                  have heps : ε (ofLex t₂).1 = 0 := by
                    have hrel := hps.2.2 _ (mem_map_of_mem hb') _ mem_cons_self
                    rwa [heq, superRowRel_refl_iff] at hrel
                  have hfresh_txy := hfresh t₂ (by simp [hty_mem]) hfst_tx.symm
                  rw [unTagPos_eq_of_eq_zero heps, unTagPos_eq_of_eq_zero (hfst_tx ▸ heps)]
                    at hfresh_txy
                  rcases Prod.Lex.lt_iff.mp htxy with hbad | ⟨_, hk⟩
                  · exact absurd hfst_tx hbad.ne
                  · exact absurd hfresh_txy (not_lt_of_gt hk)
                · exact hlt_row.2.1.1 t₁ ha'
              have heps : ε (ofLex t₂).1 = 0 := by
                have hmem_after : t₁ ∈ after := by
                  rcases ht₁_in with hb' | ha'
                  · exact absurd (hlt_row.2.2 t₁ hb' t₂ mem_cons_self) (not_lt_of_gt hty_lt)
                  · exact ha'
                have hrel := hps.2.1.1 _ (mem_map_of_mem hmem_after)
                rwa [heq, superRowRel_refl_iff] at hrel
              rw [unTagPos_eq_of_eq_zero heps, unTagPos_eq_of_eq_zero (heq ▸ heps)]
              rcases Prod.Lex.lt_iff.mp hty_lt with hbad | ⟨_, hk⟩
              · exact absurd heq.symm hbad.ne
              · exact hk
            · obtain ⟨r', hr', htr'⟩ := mem_flatten.mp ht₂rows
              obtain ⟨k, hk, rfl⟩ := getElem_of_mem hr'
              have hk' : t₂ ∈ rows.getD k [] := by rwa [getD_eq_getElem rows [] hk]
              exact hcross 0 (k + 1) (Nat.zero_lt_succ _) t₁ ht₁row t₂ hk' heq
      · rcases j with _ | j
        · omega
        · simp only [getD_cons_succ] at ht₁ ht₂
          exact hcross_tail i j (by omega) t₁ ht₁ t₂ ht₂ heq

private theorem rowInsert_map_fst_and_index (ε : α → ZMod 2) {P : List (List (α ×ₗ ℤ))}
    (hcross : CrossRowTagInv ε P) {tx : α ×ₗ ℤ}
    (hfresh : ∀ t ∈ P.flatten, (ofLex t).1 = (ofLex tx).1 → unTagPos ε t < unTagPos ε tx) :
    (rowInsert tx P).map (List.map fun t ↦ (ofLex t).1) =
        superRowInsert ε (ofLex tx).1 (P.map (List.map fun t ↦ (ofLex t).1)) ∧
      rowInsertIndex tx P =
        superRowInsertIndex ε (ofLex tx).1 (P.map (List.map fun t ↦ (ofLex t).1)) := by
  induction P generalizing tx with
  | nil => simp
  | cons row rows ih =>
    have hfresh_row : ∀ t ∈ row, (ofLex t).1 = (ofLex tx).1 → unTagPos ε t < unTagPos ε tx :=
      fun t ht ↦ hfresh t (by simp [ht])
    obtain ⟨hb₁, hb₂⟩ := rowBump_map_fst_of_fresh ε hfresh_row
    cases hb : (rowBump tx row).2 with
    | none =>
      have hbs : (superRowBump ε (ofLex tx).1 (row.map fun t ↦ (ofLex t).1)).2 = none := by
        simpa [hb] using hb₂.symm
      rw [rowInsert_cons_of_eq_none rows hb, rowInsertIndex_cons_of_eq_none rows hb]
      simp only [map_cons]
      rw [superRowInsert_cons_of_eq_none _ _ hbs, superRowInsertIndex_cons_of_eq_none _ _ hbs]
      exact ⟨by simp [hb₁], rfl⟩
    | some ty =>
      have hbs : (superRowBump ε (ofLex tx).1 (row.map fun t ↦ (ofLex t).1)).2 =
          some (ofLex ty).1 := by
        simpa [hb] using hb₂.symm
      have hty_mem : ty ∈ row := mem_of_rowBump_snd_eq_some hb
      have hcross_rows : CrossRowTagInv ε rows := fun i j hij ↦ hcross (i + 1) (j + 1) (by omega)
      have hfresh_ty : ∀ t ∈ rows.flatten, (ofLex t).1 = (ofLex ty).1 →
          unTagPos ε t < unTagPos ε ty := by
        intro t ht heq
        obtain ⟨r', hr', htr'⟩ := mem_flatten.mp ht
        obtain ⟨k, hk, rfl⟩ := getElem_of_mem hr'
        exact hcross 0 (k + 1) (Nat.zero_lt_succ _) ty hty_mem t
          (by simp only [getD_cons_succ]; rwa [getD_eq_getElem rows [] hk]) heq.symm
      obtain ⟨ih₁, ih₂⟩ := ih hcross_rows hfresh_ty
      rw [rowInsert_cons_of_eq_some rows hb, rowInsertIndex_cons_of_eq_some rows hb]
      simp only [map_cons]
      rw [superRowInsert_cons_of_eq_some _ _ hbs, superRowInsertIndex_cons_of_eq_some _ _ hbs]
      exact ⟨by simp [hb₁, ih₁], by simp [ih₂]⟩

private theorem robinsonSchensted_stdWord_aux (ε : α → ZMod 2) (w : List α) :
    (robinsonSchensted (stdWord ε w)).1.map (List.map fun t ↦ (ofLex t).1) = (superRS ε w).1 ∧
      (robinsonSchensted (stdWord ε w)).2 = (superRS ε w).2 ∧
      CrossRowTagInv ε (robinsonSchensted (stdWord ε w)).1 := by
  induction w using reverseRecOn with
  | nil =>
    rw [stdWord_nil, robinsonSchensted_nil, superRS_nil]
    refine ⟨rfl, rfl, fun i j hij t₁ ht₁ ↦ ?_⟩
    simp at ht₁
  | append_singleton w x ih =>
    obtain ⟨ihfst, ihsnd, ihcross⟩ := ih
    rw [stdWord_append_singleton, robinsonSchensted_append_singleton, superRS_append_singleton]
    set P := (robinsonSchensted (stdWord ε w)).1
    set tx := stdTag ε x (w.length : ℤ)
    have hP : P.IsTableauRows := isTableauRows_robinsonSchensted_fst _
    have hperm := flatten_robinsonSchensted_fst_perm (stdWord ε w)
    have hnodup : P.flatten.Nodup := hperm.nodup_iff.mpr (nodup_stdWord ε w)
    have hlt_len : ∀ t ∈ P.flatten, unTagPos ε t < (w.length : ℤ) := by
      intro t ht
      obtain ⟨i, hi, hit⟩ := getElem_of_mem (hperm.subset ht)
      rw [← hit, getElem_stdWord]
      have hiw : i < w.length := by simpa using hi
      rw [unTagPos_stdTag]
      omega
    have htx_pos : unTagPos ε tx = (w.length : ℤ) := unTagPos_stdTag ε x _
    have hfresh : ∀ t ∈ P.flatten, (ofLex t).1 = (ofLex tx).1 → unTagPos ε t < unTagPos ε tx :=
      fun t ht _ ↦ (hlt_len t ht).trans_eq htx_pos.symm
    have htx_not : tx ∉ P.flatten := fun hc ↦ absurd (hlt_len tx hc) (by omega)
    have hsup : ∀ row ∈ P, (row.map fun t ↦ (ofLex t).1).IsSuperRow ε := by
      intro row hrow
      have hmem : row.map (fun t ↦ (ofLex t).1) ∈ (superRS ε w).1 :=
        ihfst ▸ mem_map_of_mem hrow
      exact (isSuperTableauRows_superRS_fst ε w).isSuperRow _ hmem
    obtain ⟨hins, hidx⟩ := rowInsert_map_fst_and_index ε ihcross hfresh
    have hcross' := crossRowTagInv_rowInsert ε hP hnodup hsup ihcross htx_not hfresh
    refine ⟨?_, ?_, hcross'⟩
    · simpa [ihfst, fst_ofLex_stdTag, tx] using hins
    · simp only [ihsnd, hidx, ihfst, fst_ofLex_stdTag, tx]

/-- Standardization preserves both the insertion tableau rows (via projecting to first coordinates)
and the lattice recording word under `TauCeti.robinsonSchensted`. -/
theorem robinsonSchensted_stdWord (ε : α → ZMod 2) (w : List α) :
    (robinsonSchensted (stdWord ε w)).1.map (List.map fun t ↦ (ofLex t).1) = (superRS ε w).1 ∧
      (robinsonSchensted (stdWord ε w)).2 = (superRS ε w).2 :=
  ⟨(robinsonSchensted_stdWord_aux ε w).1, (robinsonSchensted_stdWord_aux ε w).2.1⟩

theorem robinsonSchensted_stdWord_fst (ε : α → ZMod 2) (w : List α) :
    (robinsonSchensted (stdWord ε w)).1.map (List.map fun t ↦ (ofLex t).1) = (superRS ε w).1 :=
  (robinsonSchensted_stdWord ε w).1

theorem robinsonSchensted_stdWord_snd (ε : α → ZMod 2) (w : List α) :
    (robinsonSchensted (stdWord ε w)).2 = (superRS ε w).2 :=
  (robinsonSchensted_stdWord ε w).2

end StandardizationBridge

/-! ### Diagram-level insertion, left insertion, column reading, and Robinson--Schensted -/

namespace SuperTableau

section DiagramInsertion

variable {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}

private theorem length_getD_toRows (T : SuperTableau ε μ) (k : ℕ) :
    (T.toRows.getD k []).length = μ.rowLen k := by
  rw [← YoungDiagram.getD_rowLens, ← T.map_length_toRows, getD_eq_getElem?_getD,
    getD_eq_getElem?_getD, getElem?_map]
  cases T.toRows[k]? <;> simp

omit [LinearOrder α] in
private theorem length_getD_eq_getD_map_length (L : List (List α)) (k : ℕ) :
    (L.getD k []).length = (L.map length).getD k 0 := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, getElem?_map]
  cases L[k]? <;> simp

/-- The row index of the new box added when inserting `x` into `T : SuperTableau ε μ`. -/
def rowInsertIndex (x : α) (T : SuperTableau ε μ) : ℕ :=
  superRowInsertIndex ε x T.toRows

/-- The new cell added when inserting `x` into `T : SuperTableau ε μ`. -/
def rowInsertCell (x : α) (T : SuperTableau ε μ) : ℕ × ℕ :=
  (T.rowInsertIndex x, μ.rowLen (T.rowInsertIndex x))

theorem isAddable_rowInsertCell (x : α) (T : SuperTableau ε μ) :
    μ.IsAddable (T.rowInsertCell x) := by
  rw [rowInsertCell, YoungDiagram.isAddable_iff_rowLen]
  refine ⟨rfl, fun i' hi' ↦ ?_⟩
  have hi'' : superRowInsertIndex ε x T.toRows = i' + 1 := hi'
  have hlen := length_getD_succ_lt_of_superRowInsertIndex_eq_succ T.isSuperTableauRows_toRows hi''
  rwa [length_getD_toRows, length_getD_toRows, ← hi''] at hlen

private theorem map_length_superRowInsert_toRows (x : α) (T : SuperTableau ε μ) :
    (superRowInsert ε x T.toRows).map length = (μ.addCell (T.rowInsertCell x)).rowLens := by
  have hadd := T.isAddable_rowInsertCell x
  have htab := isSuperTableauRows_superRowInsert ε T.isSuperTableauRows_toRows x
  have hshape : htab.shape = μ.addCell (T.rowInsertCell x) := by
    apply YoungDiagram.rowLen_injective
    ext i
    rw [← YoungDiagram.getD_rowLens, htab.rowLens_shape, hadd.rowLen_addCell,
      ← length_getD_eq_getD_map_length, length_getD_superRowInsert, length_getD_toRows,
      rowInsertCell, rowInsertIndex]
    dsimp only
    split_ifs <;> omega
  rw [← htab.rowLens_shape, hshape]

/-- Super right (row) insertion `T ← x` on diagram-indexed super tableaux. -/
def rowInsert (x : α) (T : SuperTableau ε μ) :
    SuperTableau ε (μ.addCell (T.rowInsertCell x)) :=
  ofRows (isSuperTableauRows_superRowInsert ε T.isSuperTableauRows_toRows x)
    (by exact map_length_superRowInsert_toRows x T)

@[simp]
theorem toRows_rowInsert (x : α) (T : SuperTableau ε μ) :
    (T.rowInsert x).toRows = superRowInsert ε x T.toRows :=
  toRows_ofRows _ _

/-- The new cell added by super left (column) insertion `x → T`. -/
def colInsertCell (x : α) (T : SuperTableau ε μ) : ℕ × ℕ :=
  (T.transpose.rowInsertCell x).swap

theorem isAddable_colInsertCell (x : α) (T : SuperTableau ε μ) :
    μ.IsAddable (T.colInsertCell x) :=
  YoungDiagram.isAddable_transpose.mp (T.transpose.isAddable_rowInsertCell x)

private theorem mem_addCell_colInsertCell_transpose_iff (x : α) (T : SuperTableau ε μ)
    (i j : ℕ) :
    (j, i) ∈ μ.addCell (T.colInsertCell x) ↔
      (i, j) ∈ μ.transpose.addCell (T.transpose.rowInsertCell x) := by
  have h1 := T.isAddable_colInsertCell x
  have h2 := T.transpose.isAddable_rowInsertCell x
  rw [h1.mem_addCell_iff, h2.mem_addCell_iff, YoungDiagram.mem_transpose]
  simp only [colInsertCell]
  rcases T.transpose.rowInsertCell x with ⟨a, b⟩
  simp [and_comm]

/-- Super left (column) insertion `x → T := ((T^t) ←_{flipParity ε} x)^t`. -/
def colInsert (x : α) (T : SuperTableau ε μ) :
    SuperTableau ε (μ.addCell (T.colInsertCell x)) where
  entry i j := (T.transpose.rowInsert x) j i
  isSome' {i j} h := by
    exact (T.transpose.rowInsert x).isSome ((mem_addCell_colInsertCell_transpose_iff x T j i).mp h)
  zeros' {i j} h := by
    exact (T.transpose.rowInsert x).zeros
      fun hc ↦ h ((mem_addCell_colInsertCell_transpose_iff x T j i).mpr hc)
  row_rel' {i j₁ j₂ _ _} hj h₂ hx hy := by
    rw [← superColRel_flipParity_iff]
    exact (T.transpose.rowInsert x).col_rel' hj
      ((mem_addCell_colInsertCell_transpose_iff x T j₂ i).mp h₂) hx hy
  col_rel' {i₁ i₂ j _ _} hi h₂ hx hy := by
    rw [← superRowRel_flipParity_iff]
    exact (T.transpose.rowInsert x).row_rel' hi
      ((mem_addCell_colInsertCell_transpose_iff x T j i₂).mp h₂) hx hy

/-- The Young diagram shape of the super insertion tableau `T(w)`. -/
def wordShape (ε : α → ZMod 2) (w : List α) : YoungDiagram :=
  (isSuperTableauRows_superRS_fst ε w).shape

@[simp]
theorem rowLens_wordShape (ε : α → ZMod 2) (w : List α) :
    (wordShape ε w).rowLens = (superRS ε w).1.map length :=
  (isSuperTableauRows_superRS_fst ε w).rowLens_shape

@[simp]
theorem card_wordShape (ε : α → ZMod 2) (w : List α) :
    (wordShape ε w).card = w.length := by
  rw [wordShape, IsSuperTableauRows.card_shape, (flatten_superRS_fst_perm ε w).length_eq]

@[simp]
theorem rowLen_wordShape (ε : α → ZMod 2) (w : List α) (i : ℕ) :
    (wordShape ε w).rowLen i = (superRS ε w).2.count i := by
  rw [← YoungDiagram.getD_rowLens, rowLens_wordShape, ← length_getD_eq_getD_map_length,
    length_getD_superRS_fst]

/-- The super insertion tableau `T(w)` of a word `w : List α`. -/
def ofWord (ε : α → ZMod 2) (w : List α) : SuperTableau ε (wordShape ε w) :=
  ofRows (isSuperTableauRows_superRS_fst ε w) (by exact (rowLens_wordShape ε w).symm)

@[simp]
theorem toRows_ofWord (ε : α → ZMod 2) (w : List α) :
    (ofWord ε w).toRows = (superRS ε w).1 :=
  toRows_ofRows _ _

/-- The standard recording tableau `Q(w)` of a word `w : List α`. -/
noncomputable def recording (ε : α → ZMod 2) (w : List α) :
    StandardYoungTableau (wordShape ε w) :=
  (StandardYoungTableau.latticeWordEquiv (wordShape ε w)).symm
    ⟨(superRS ε w).2, isLatticeWord_superRS_snd ε w, fun i ↦ (rowLen_wordShape ε w i).symm⟩

@[simp]
theorem rowWord_recording (ε : α → ZMod 2) (w : List α) :
    (recording ε w).rowWord = (superRS ε w).2 :=
  StandardYoungTableau.rowWord_latticeWordEquiv_symm _

private theorem fst_toRows_of_heq {μ ν : YoungDiagram} (h : μ = ν)
    {T₁ : SuperTableau ε μ} {Q₁ : StandardYoungTableau μ}
    {T₂ : SuperTableau ε ν} {Q₂ : StandardYoungTableau ν}
    (hp : HEq (T₁, Q₁) (T₂, Q₂)) : T₁.toRows = T₂.toRows := by
  subst h
  cases eq_of_heq hp
  rfl

private theorem snd_rowWord_of_heq {μ ν : YoungDiagram} (h : μ = ν)
    {T₁ : SuperTableau ε μ} {Q₁ : StandardYoungTableau μ}
    {T₂ : SuperTableau ε ν} {Q₂ : StandardYoungTableau ν}
    (hp : HEq (T₁, Q₁) (T₂, Q₂)) : Q₁.rowWord = Q₂.rowWord := by
  subst h
  cases eq_of_heq hp
  rfl

private theorem superTableau_heq_of_toRows {μ ν : YoungDiagram} (hμ : μ = ν)
    {T₁ : SuperTableau ε μ} {T₂ : SuperTableau ε ν}
    (hrows : ∀ h : μ = ν, (cast (congrArg (SuperTableau ε) h) T₁).toRows = T₂.toRows) :
    HEq T₁ T₂ := by
  subst hμ
  exact heq_of_eq (toRows_injective (by simpa using hrows rfl))

private theorem standardTableau_heq_of_rowWord {μ ν : YoungDiagram} (hμ : μ = ν)
    {Q₁ : StandardYoungTableau μ} {Q₂ : StandardYoungTableau ν}
    (hrec : ∀ h : μ = ν, (cast (congrArg StandardYoungTableau h) Q₁).rowWord = Q₂.rowWord) :
    HEq Q₁ Q₂ := by
  subst hμ
  exact heq_of_eq (StandardYoungTableau.rowWord_injective (by simpa using hrec rfl))

private theorem toRows_cast {μ ν : YoungDiagram} (h : μ = ν) (T : SuperTableau ε μ) :
    (cast (congrArg (SuperTableau ε) h) T).toRows = T.toRows := by
  subst h
  rfl

private theorem rowWord_cast {μ ν : YoungDiagram} (h : μ = ν) (Q : StandardYoungTableau μ) :
    (cast (congrArg StandardYoungTableau h) Q).rowWord = Q.rowWord := by
  subst h
  rfl

private theorem ofWord_heq_of_eq {u w : List α} (h : u = w) :
    HEq (ofWord ε u) (ofWord ε w) := by
  subst h
  exact HEq.rfl

private theorem recording_heq_of_eq {u w : List α} (h : u = w) :
    HEq (recording ε u) (recording ε w) := by
  subst h
  exact HEq.rfl

private theorem pair_heq {μ ν : YoungDiagram} (h : μ = ν)
    {T₁ : SuperTableau ε μ} {Q₁ : StandardYoungTableau μ}
    {T₂ : SuperTableau ε ν} {Q₂ : StandardYoungTableau ν}
    (hT : HEq T₁ T₂) (hQ : HEq Q₁ Q₂) : HEq (T₁, Q₁) (T₂, Q₂) := by
  subst h
  rw [eq_of_heq hT, eq_of_heq hQ]

/-- Diagram-level injectivity of `w ↦ ⟨wordShape ε w, ofWord ε w, recording ε w⟩`. -/
theorem ofWord_recording_injective (ε : α → ZMod 2) :
    Function.Injective (fun w ↦
      (⟨wordShape ε w, ofWord ε w, recording ε w⟩ :
        Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ)) := by
  intro w v h
  obtain ⟨hsh, hpair⟩ := Sigma.ext_iff.mp h
  have h1 := fst_toRows_of_heq hsh hpair
  have h2 := snd_rowWord_of_heq hsh hpair
  simp only [toRows_ofWord, rowWord_recording] at h1 h2
  exact superRS_injective ε (Prod.ext h1 h2)

/-- **Super Robinson--Schensted correspondence**: words over a signed
alphabet correspond bijectively to same-shape pairs `(T, Q)` of a super tableau and a standard Young
tableau. -/
noncomputable def rsEquiv (ε : α → ZMod 2) :
    List α ≃ Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ :=
  Equiv.ofBijective (fun w ↦ ⟨wordShape ε w, ofWord ε w, recording ε w⟩)
    ⟨ofWord_recording_injective ε, fun ⟨μ, T, Q⟩ ↦ by
      obtain ⟨w, hw⟩ := (exists_superRS_eq_iff ε (p := (T.toRows, Q.rowWord))).mpr
        ⟨T.isSuperTableauRows_toRows, Q.isLatticeWord_rowWord, fun i ↦ by
          rw [Q.count_rowWord, length_getD_toRows]⟩
      have hμ : wordShape ε w = μ := by
        apply YoungDiagram.rowLen_injective
        ext i
        rw [rowLen_wordShape, hw, Q.count_rowWord]
      have hT : HEq (ofWord ε w) T := superTableau_heq_of_toRows hμ fun h ↦ by
        rw [toRows_cast h, toRows_ofWord, hw]
      have hQ : HEq (recording ε w) Q := standardTableau_heq_of_rowWord hμ fun h ↦ by
        rw [rowWord_cast h, rowWord_recording, hw]
      refine ⟨w, Sigma.ext hμ ?_⟩
      dsimp only
      exact pair_heq hμ hT hQ⟩

/-- Fixed-length super Robinson--Schensted correspondence
(`thm:young_superplactic_correspondence_super_rs`) for words of length
`k` and shapes ranging over `k.Partition`. -/
noncomputable def rsFinEquiv (ε : α → ZMod 2) (k : ℕ) :
    (Fin k → α) ≃ Σ μ : k.Partition,
      SuperTableau ε (YoungDiagram.ofPartition μ) ×
        StandardYoungTableau (YoungDiagram.ofPartition μ) :=
  Equiv.ofBijective
    (fun f ↦
      let w := ofFn f
      let hcard : (wordShape ε w).card = k := by simp [w]
      ⟨(wordShape ε w).toPartition hcard,
        cast (congrArg (SuperTableau ε) (YoungDiagram.ofPartition_toPartition hcard).symm)
          (ofWord ε w),
        cast (congrArg StandardYoungTableau (YoungDiagram.ofPartition_toPartition hcard).symm)
          (recording ε w)⟩)
    ⟨fun f g h ↦ by
      have hf1 : (superRS ε (ofFn f)).1 = (superRS ε (ofFn g)).1 := by
        have h1 := congrArg (fun p ↦ p.2.1.toRows) h
        dsimp only at h1
        rw [toRows_cast (YoungDiagram.ofPartition_toPartition _).symm,
          toRows_cast (YoungDiagram.ofPartition_toPartition _).symm,
          toRows_ofWord, toRows_ofWord] at h1
        exact h1
      have hf2 : (superRS ε (ofFn f)).2 = (superRS ε (ofFn g)).2 := by
        have h2 := congrArg (fun p ↦ p.2.2.rowWord) h
        dsimp only at h2
        rw [rowWord_cast (YoungDiagram.ofPartition_toPartition _).symm,
          rowWord_cast (YoungDiagram.ofPartition_toPartition _).symm,
          rowWord_recording, rowWord_recording] at h2
        exact h2
      exact funext (congrFun (ofFn_injective (superRS_injective ε (Prod.ext hf1 hf2)))),
    fun ⟨μ, T, Q⟩ ↦ by
      obtain ⟨w, hw⟩ := (rsEquiv ε).surjective ⟨YoungDiagram.ofPartition μ, T, Q⟩
      obtain ⟨hsh, hpair⟩ := Sigma.ext_iff.mp hw
      have hsh' : wordShape ε w = YoungDiagram.ofPartition μ := hsh
      have hcard : (wordShape ε w).card = k := by rw [hsh', YoungDiagram.card_ofPartition]
      have hwlen : w.length = k := by simpa using hcard
      set f : Fin k → α := fun i ↦ w[i.val]'(hwlen ▸ i.isLt)
      have hof : ofFn f = w := by
        refine ext_getElem (by simp [hwlen]) fun i hi₁ _ ↦ by simp [f]
      refine ⟨f, ?_⟩
      dsimp only
      have hcardf : (wordShape ε (ofFn f)).card = k := by simp [hof, hcard]
      have hpart : (wordShape ε (ofFn f)).toPartition hcardf = μ := by
        apply YoungDiagram.ofPartition_injective
        rw [YoungDiagram.ofPartition_toPartition, hof, hsh']
      have hT : HEq
          (cast (congrArg (SuperTableau ε) (YoungDiagram.ofPartition_toPartition hcardf).symm)
            (ofWord ε (ofFn f))) T :=
        ((cast_heq _ _).trans (ofWord_heq_of_eq hof)).trans
          (superTableau_heq_of_toRows hsh' fun h ↦ by
            rw [toRows_cast h, fst_toRows_of_heq hsh' hpair])
      have hQ : HEq
          (cast (congrArg StandardYoungTableau (YoungDiagram.ofPartition_toPartition hcardf).symm)
            (recording ε (ofFn f))) Q :=
        ((cast_heq _ _).trans (recording_heq_of_eq hof)).trans
          (standardTableau_heq_of_rowWord hsh' fun h ↦ by
            rw [rowWord_cast h, snd_rowWord_of_heq hsh' hpair])
      exact Sigma.ext hpart (pair_heq (congrArg YoungDiagram.ofPartition hpart) hT hQ)⟩

/-! ### Column-reading recovery `T(R(T)) = T` -/

private def partialColRow (T : SuperTableau ε μ) (j k i : ℕ) : List α :=
  (List.ofFn fun b : Fin (min (μ.rowLen i) j) ↦
    T.get i b (YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le b.isLt (min_le_left _ _)))) ++
    if h : i < k ∧ k ≤ μ.colLen j then
      [T.get (μ.colLen j - k + i) j (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))]
    else []

private def partialColRowsFrom (T : SuperTableau ε μ) (j k start : ℕ) : List (List α) :=
  ((List.range (μ.colLen 0 - start)).map fun t ↦ partialColRow T j k (start + t)).filter
    (fun r : List α ↦ !r.isEmpty)

private theorem partialColRowsFrom_succ (T : SuperTableau ε μ) {j k start : ℕ}
    (hstart : start < μ.colLen 0) (hne : partialColRow T j k start ≠ []) :
    partialColRowsFrom T j k start =
      partialColRow T j k start :: partialColRowsFrom T j k (start + 1) := by
  have hsplit : μ.colLen 0 - start = (μ.colLen 0 - (start + 1)) + 1 := by omega
  have hne_b : (!(partialColRow T j k start).isEmpty) = true := by
    simpa [List.isEmpty_iff] using hne
  rw [partialColRowsFrom, hsplit, range_succ_eq_map, map_cons, map_map, filter_cons]
  simp only [Function.comp_def, Nat.add_zero, hne_b, ↓reduceIte, partialColRowsFrom]
  congr 2
  refine map_congr_left fun t _ ↦ ?_
  simp [Nat.add_assoc, Nat.add_comm 1 t]

private theorem partialColRowsFrom_eq_nil_of_zero {T : SuperTableau ε μ} {k start : ℕ}
    (hsk : k ≤ start) : partialColRowsFrom T 0 k start = [] := by
  rw [partialColRowsFrom, filter_eq_nil_iff]
  intro row hrow
  obtain ⟨t, _, rfl⟩ := mem_map.mp hrow
  simp only [partialColRow, Nat.min_zero, ofFn_zero, nil_append]
  split_ifs with h
  · omega
  · simp

private theorem partialColRowsFrom_eq_of_lt {T : SuperTableau ε μ} {j k start : ℕ}
    (hstart : k + 1 ≤ start) :
    partialColRowsFrom T j k start = partialColRowsFrom T j (k + 1) start := by
  refine congrArg (List.filter fun r : List α ↦ !r.isEmpty) (map_congr_left fun t _ ↦ ?_)
  simp only [partialColRow]
  have h1 : ¬ (start + t < k ∧ k ≤ μ.colLen j) := fun h ↦ by omega
  have h2 : ¬ (start + t < k + 1 ∧ k + 1 ≤ μ.colLen j) := fun h ↦ by omega
  rw [dite_eq_right h1, dite_eq_right h2]

private theorem superRowInsert_partialColRowsFrom (T : SuperTableau ε μ) {j k start : ℕ}
    (hk : k < μ.colLen j) (hsk : start ≤ k)
    (hx : (μ.colLen j - (k + 1) + start, j) ∈ μ) :
    superRowInsert ε (T.get (μ.colLen j - (k + 1) + start) j hx)
        (partialColRowsFrom T j k start) =
      partialColRowsFrom T j (k + 1) start := by
  obtain ⟨d, hd⟩ : ∃ d, k - start = d := ⟨k - start, rfl⟩
  induction d generalizing start with
  | zero =>
    have hkeq : k = start := by omega
    have hsk_lt : start < μ.colLen j := hkeq ▸ hk
    have hkl : start < μ.colLen 0 :=
      hsk_lt.trans_le (μ.colLen_anti 0 j (Nat.zero_le _))
    have hrow_eq : partialColRow T j (k + 1) start = partialColRow T j k start ++
        [T.get (μ.colLen j - (k + 1) + start) j hx] := by
      simp [partialColRow, hkeq, Nat.succ_le_of_lt hsk_lt]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hne0 : partialColRow T 0 (k + 1) start ≠ [] := by
        simp [partialColRow, hkeq, Nat.succ_le_of_lt hkl]
      rw [partialColRowsFrom_eq_nil_of_zero hkeq.le, superRowInsert_nil,
        partialColRowsFrom_succ T hkl hne0,
        partialColRowsFrom_eq_nil_of_zero (by omega), hrow_eq]
      simp [partialColRow, hkeq]
    · have hne : partialColRow T j k start ≠ [] := by
        intro hemp
        have hlen := congrArg length hemp
        simp only [partialColRow, length_append, length_ofFn, length_nil] at hlen
        have hpos : 0 < min (μ.rowLen start) j := lt_min (YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr hkl)) hjpos
        omega
      have hne' : partialColRow T j (k + 1) start ≠ [] := by rw [hrow_eq]; simp
      rw [partialColRowsFrom_succ T hkl hne, partialColRowsFrom_succ T hkl hne',
        partialColRowsFrom_eq_of_lt (by omega)]
      have hrel : ∀ z ∈ partialColRow T j k start,
          superRowRel ε z (T.get (μ.colLen j - (k + 1) + start) j hx) := by
        intro z hz
        simp only [partialColRow, show ¬ (start < k ∧ k ≤ μ.colLen j) by omega, ↓reduceDIte,
          append_nil, mem_ofFn] at hz
        obtain ⟨b, rfl⟩ := hz
        have hbj : (b : ℕ) < j := lt_of_lt_of_le b.isLt (min_le_right _ _)
        have hrow_rel := T.rowRel hbj (YoungDiagram.mem_iff_lt_colLen.mpr hsk_lt)
        have hle : start ≤ μ.colLen j - (k + 1) + start := by omega
        rcases hle.lt_or_eq with hlt | heq
        · exact superRowRel_of_lt (lt_of_superRowRel_of_superColRel hrow_rel (T.colRel hlt hx))
        · have hx' : (start, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hsk_lt
          have hget : T.get (μ.colLen j - (k + 1) + start) j hx = T.get start j hx' := by
            congr 1; exact heq.symm
          rw [hget]
          exact T.rowRel hbj hx'
      have hnone : (superRowBump ε (T.get (μ.colLen j - (k + 1) + start) j hx)
          (partialColRow T j k start)).2 = none :=
        (superRowBump_snd_eq_none_iff _ _ _).mpr hrel
      rw [superRowInsert_cons_of_eq_none _ _ hnone,
        superRowBump_of_forall_rowRel _ _ _ hrel, hrow_eq]
  | succ d ih =>
    have hsk_lt : start < k := by omega
    have hkl : start < μ.colLen 0 :=
      (hsk_lt.trans hk).trans_le (μ.colLen_anti 0 j (Nat.zero_le _))
    have hne : partialColRow T j k start ≠ [] := by
      simp [partialColRow, hsk_lt, hk.le]
    have hne' : partialColRow T j (k + 1) start ≠ [] := by
      simp [partialColRow, hsk_lt.trans (Nat.lt_succ_self _), Nat.succ_le_of_lt hk]
    rw [partialColRowsFrom_succ T hkl hne, partialColRowsFrom_succ T hkl hne']
    have hy_mem : (μ.colLen j - k + start, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    set y := T.get (μ.colLen j - k + start) j hy_mem
    have hy_idx : μ.colLen j - k + start = μ.colLen j - (k + 1) + (start + 1) := by omega
    have hprefix_rel : ∀ b : Fin (min (μ.rowLen start) j),
        superRowRel ε (T.get start b (YoungDiagram.mem_iff_lt_rowLen.mpr
          (lt_of_lt_of_le b.isLt (min_le_left _ _))))
          (T.get (μ.colLen j - (k + 1) + start) j hx) := by
      intro b
      have hbj : (b : ℕ) < j := lt_of_lt_of_le b.isLt (min_le_right _ _)
      have hle : start ≤ μ.colLen j - (k + 1) + start := by omega
      rcases hle.lt_or_eq with hlt | heq
      · have hrow_rel := T.rowRel hbj (YoungDiagram.mem_iff_lt_colLen.mpr (hsk_lt.trans hk))
        exact superRowRel_of_lt (lt_of_superRowRel_of_superColRel hrow_rel (T.colRel hlt hx))
      · have hx' : (start, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (hsk_lt.trans hk)
        have hget : T.get (μ.colLen j - (k + 1) + start) j hx = T.get start j hx' := by
          congr 1; exact heq.symm
        rw [hget]
        exact T.rowRel hbj hx'
    have hcol_rel : superColRel ε (T.get (μ.colLen j - (k + 1) + start) j hx) y :=
      T.colRel (by omega) hy_mem
    have hbump : superRowBump ε (T.get (μ.colLen j - (k + 1) + start) j hx)
        (partialColRow T j k start) = (partialColRow T j (k + 1) start, some y) := by
      have h1 : partialColRow T j k start =
          (List.ofFn fun b : Fin (min (μ.rowLen start) j) ↦
            T.get start b (YoungDiagram.mem_iff_lt_rowLen.mpr
              (lt_of_lt_of_le b.isLt (min_le_left _ _)))) ++ [y] := by
        simp [partialColRow, hsk_lt, hk.le, y]
      have h2 : partialColRow T j (k + 1) start =
          (List.ofFn fun b : Fin (min (μ.rowLen start) j) ↦
            T.get start b (YoungDiagram.mem_iff_lt_rowLen.mpr
              (lt_of_lt_of_le b.isLt (min_le_left _ _)))) ++
            [T.get (μ.colLen j - (k + 1) + start) j hx] := by
        simp [partialColRow, hsk_lt.trans (Nat.lt_succ_self _), Nat.succ_le_of_lt hk]
      rw [h1, h2, superRowBump_append ε _ _ [y] (by simpa [mem_ofFn] using hprefix_rel),
        superRowBump_cons_of_colRel [] hcol_rel]
    have hsome : (superRowBump ε (T.get (μ.colLen j - (k + 1) + start) j hx)
        (partialColRow T j k start)).2 = some y := congrArg Prod.snd hbump
    have hfst : (superRowBump ε (T.get (μ.colLen j - (k + 1) + start) j hx)
        (partialColRow T j k start)).1 = partialColRow T j (k + 1) start :=
      congrArg Prod.fst hbump
    rw [superRowInsert_cons_of_eq_some _ _ hsome, hfst]
    have hy_mem' : (μ.colLen j - (k + 1) + (start + 1), j) ∈ μ := hy_idx ▸ hy_mem
    have hy_eq : y = T.get (μ.colLen j - (k + 1) + (start + 1)) j hy_mem' := by
      dsimp only [y]
      congr 1
    rw [hy_eq, ih (by omega) hy_mem' (by omega)]

private theorem partialColRowsFrom_colLen_eq (T : SuperTableau ε μ) (j : ℕ) :
    partialColRowsFrom T j (μ.colLen j) 0 = partialColRowsFrom T (j + 1) 0 0 := by
  refine congrArg (List.filter fun r : List α ↦ !r.isEmpty) (map_congr_left fun i hi ↦ ?_)
  simp only [Nat.zero_add, partialColRow]
  have hfalse : ¬ (i < 0 ∧ 0 ≤ μ.colLen (j + 1)) := fun h ↦ absurd h.1 (Nat.not_lt_zero _)
  rw [dite_eq_right hfalse, append_nil]
  by_cases hij : i < μ.colLen j
  · have hm : μ.rowLen i ≥ j + 1 := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr hij)
    have hmin₁ : min (μ.rowLen i) j = j := Nat.min_eq_right (by omega)
    have hmin₂ : min (μ.rowLen i) (j + 1) = j + 1 := Nat.min_eq_right hm
    rw [dite_eq_left ⟨hij, le_rfl⟩]
    refine List.ext_getElem (by simp [hmin₁, hmin₂]) fun b hb₁ hb₂ ↦ ?_
    simp only [hmin₁, hmin₂, length_ofFn] at hb₁ hb₂
    by_cases hbj : b < j
    · rw [getElem_append_left (by simp [hmin₁, hbj])]
      simp
    · have hbeq : b = j := by omega
      subst b
      rw [getElem_append_right (by simp [hmin₁])]
      simp [hmin₁]
  · have hle : μ.rowLen i ≤ j := not_lt.mp fun hlt ↦ hij (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
    have hmin₁ : min (μ.rowLen i) j = μ.rowLen i := Nat.min_eq_left hle
    have hmin₂ : min (μ.rowLen i) (j + 1) = μ.rowLen i := Nat.min_eq_left (by omega)
    rw [dite_eq_right (fun h ↦ hij h.1), append_nil]
    refine List.ext_getElem (by simp [hmin₁, hmin₂]) fun b _ _ ↦ by simp

private theorem partialColRowsFrom_full_eq_toRows (T : SuperTableau ε μ) :
    partialColRowsFrom T (μ.rowLen 0) 0 0 = T.toRows := by
  have hmap : ((List.range (μ.colLen 0)).map fun i ↦ partialColRow T (μ.rowLen 0) 0 (0 + i)) =
      T.toRows := by
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [length_map, length_range] at hi₁
    rw [getElem_map, getElem_range, Nat.zero_add, T.getElem_toRows i (by simpa using hi₁)]
    have hle : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le _)
    have hmin : min (μ.rowLen i) (μ.rowLen 0) = μ.rowLen i := Nat.min_eq_left hle
    simp only [partialColRow, show ¬ (i < 0 ∧ 0 ≤ μ.colLen (μ.rowLen 0)) by omega,
      ↓reduceDIte, append_nil]
    refine List.ext_getElem (by simp [hmin]) fun b _ _ ↦ by simp
  simp only [partialColRowsFrom, Nat.sub_zero]
  rw [hmap, filter_eq_self]
  intro row hrow
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, isEmpty_eq_false_iff]
  exact fun hnil ↦ T.isSuperTableauRows_toRows.nil_notMem (hnil ▸ hrow)

private theorem colWord_eq_map_finRange (T : SuperTableau ε μ) (j : ℕ) :
    T.colWord j = (List.finRange (μ.colLen j)).map fun k : Fin (μ.colLen j) ↦
      T.get (μ.colLen j - 1 - k.val) j
        (YoungDiagram.mem_iff_lt_colLen.mpr (by have := k.isLt; omega)) := by
  have hfilter : T.colWord j = (List.range (μ.colLen j)).reverse.filterMap fun i ↦ T i j := by
    rw [colWord_def]
    have hsplit : μ.colLen 0 = μ.colLen j + (μ.colLen 0 - μ.colLen j) :=
      (Nat.add_sub_of_le (μ.colLen_anti 0 j (Nat.zero_le _))).symm
    conv_lhs => rw [hsplit, range_add, reverse_append, filterMap_append]
    have hnone : ((List.range (μ.colLen 0 - μ.colLen j)).map
        (μ.colLen j + ·)).reverse.filterMap (fun i ↦ T i j) = [] := by
      rw [filterMap_eq_nil_iff]
      intro i hi
      obtain ⟨i', _, rfl⟩ := mem_map.mp (mem_reverse.mp hi)
      exact T.zeros (by rw [YoungDiagram.mem_iff_lt_colLen]; omega)
    rw [hnone, nil_append]
  have haux : ∀ n (hn : n ≤ μ.colLen j),
      ((List.range n).reverse.filterMap fun i ↦ T i j) =
        (List.finRange n).map fun k : Fin n ↦
          T.get (n - 1 - k.val) j
            (YoungDiagram.mem_iff_lt_colLen.mpr (by have := k.isLt; omega)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [range_succ, reverse_append, reverse_singleton, filterMap_append]
      have hmemn : (n, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have htop : List.filterMap (fun i ↦ T i j) [n] = [T.get n j hmemn] := by
        simp only [filterMap_cons, T.eq_some_get hmemn, filterMap_nil]
      rw [htop, ih (Nat.le_of_succ_le hn), singleton_append, List.finRange_succ, map_cons]
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, map_map, Function.comp_def,
        Fin.val_succ]
      congr 1
      refine map_congr_left fun k _ ↦ ?_
      congr 1
      omega
  rw [hfilter, haux _ le_rfl]

private theorem foldl_superRowInsert_colWord (T : SuperTableau ε μ) (j : ℕ)
    (rows : List (List α)) :
    (T.colWord j).foldl (fun R x ↦ superRowInsert ε x R) rows =
      (List.finRange (μ.colLen j)).foldl (fun R (k : Fin (μ.colLen j)) ↦
        superRowInsert ε (T.get (μ.colLen j - 1 - k.val) j
          (YoungDiagram.mem_iff_lt_colLen.mpr (by have := k.isLt; omega))) R) rows := by
  rw [colWord_eq_map_finRange, foldl_map]

/-- **Column-reading recovery (`T(R(T)) = T`)**: inserting the column reading word of `T` from
left to right reconstructs `T`. -/
@[simp]
theorem superRS_fst_colReading (T : SuperTableau ε μ) :
    (superRS ε T.colReading).1 = T.toRows := by
  have hfold : ∀ (w : List α) (R : List (List α)),
      (w.foldl (fun p x ↦ (superRowInsert ε x p.1, p.2 ++ [superRowInsertIndex ε x p.1]))
        (R, [])).1 = w.foldl (fun r x ↦ superRowInsert ε x r) R := by
    intro w
    induction w using reverseRecOn with
    | nil => intro R; rfl
    | append_singleton w x ih =>
      intro R
      simp [foldl_append, ih R]
  rw [superRS, hfold, colReading_def]
  have hcol : ∀ m ≤ μ.rowLen 0,
      ((List.range m).flatMap T.colWord).foldl (fun R x ↦ superRowInsert ε x R) [] =
        partialColRowsFrom T m 0 0 := by
    intro m hm
    induction m with
    | zero =>
      simp only [range_zero, flatMap_nil, foldl_nil, partialColRowsFrom_eq_nil_of_zero le_rfl]
    | succ m ih =>
      rw [range_succ, flatMap_append, flatMap_singleton, foldl_append, ih (by omega),
        foldl_superRowInsert_colWord]
      have hinner : ∀ n (hn : n ≤ μ.colLen m),
          ((List.finRange (μ.colLen m)).take n).foldl (fun R (k : Fin (μ.colLen m)) ↦
            superRowInsert ε (T.get (μ.colLen m - 1 - k.val) m
              (YoungDiagram.mem_iff_lt_colLen.mpr (by have := k.isLt; omega))) R)
            (partialColRowsFrom T m 0 0) = partialColRowsFrom T m n 0 := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ihn =>
          have hn' : n < μ.colLen m := hn
          have htake : (List.finRange (μ.colLen m)).take (n + 1) =
              (List.finRange (μ.colLen m)).take n ++ [⟨n, hn'⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hn'])]
            simp
          rw [htake, foldl_append, foldl_cons, foldl_nil, ihn hn'.le]
          have hstep := superRowInsert_partialColRowsFrom T (j := m) (k := n) (start := 0)
            hn' (Nat.zero_le _) (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
          simpa [Nat.sub_sub, Nat.add_comm n 1] using hstep
      have htake_all : (List.finRange (μ.colLen m)).take (μ.colLen m) =
          List.finRange (μ.colLen m) := take_of_length_le (by simp)
      rw [← htake_all, hinner _ le_rfl, partialColRowsFrom_colLen_eq]
  rw [hcol _ le_rfl, partialColRowsFrom_full_eq_toRows]

theorem wordShape_colReading (T : SuperTableau ε μ) :
    wordShape ε T.colReading = μ := by
  apply YoungDiagram.rowLen_injective
  ext i
  rw [rowLen_wordShape, ← YoungDiagram.getD_rowLens, ← T.map_length_toRows,
    ← length_getD_eq_getD_map_length, ← superRS_fst_colReading, length_getD_superRS_fst]

/-- **Diagram-level column-reading recovery (`T(R(T)) = T`)**: entrywise, `ofWord ε T.colReading`
is equal to `T`. -/
theorem ofWord_colReading_apply (T : SuperTableau ε μ) (i j : ℕ) :
    ofWord ε T.colReading i j = T i j := by
  have hT : ofRows T.isSuperTableauRows_toRows T.map_length_toRows = T :=
    toRows_injective (toRows_ofRows _ _)
  calc
    ofWord ε T.colReading i j
      = (superRS ε T.colReading).1[i]?.bind (·[j]?) := ofRows_apply _ _ i j
    _ = T.toRows[i]?.bind (·[j]?) := by rw [superRS_fst_colReading]
    _ = ofRows T.isSuperTableauRows_toRows T.map_length_toRows i j :=
      (ofRows_apply _ _ i j).symm
    _ = T i j := congrArg (fun S : SuperTableau ε μ ↦ S i j) hT

end DiagramInsertion

end SuperTableau

end SuperPlactic
