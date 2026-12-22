module

public import PaperLib.Combinatorics.DoubleSchubert.DominantPerm
public import PaperLib.Combinatorics.DoubleSchubert.PipeDream
public import Mathlib.Data.Finsupp.Lex

/-!
# Left-Justified Pipe Dreams, Bottom Pipe Dreams, Ladder Moves, and Bergeron–Billey Connectivity

This module develops left-justified pipe dreams, the canonical bottom pipe dream attached to the
Lehmer code of $w \in S_n$, ladder moves (of order $k \ge 0$ and simple ladder moves of order $0$),
and the Bergeron–Billey connectivity theorem (Bergeron–Billey 1993, *RC-graphs and Schubert
polynomials*, Experimental Mathematics 2(4):257–269): every reduced pipe dream for $w \in S_n$ is
obtained from the bottom pipe dream of $w$ by a finite sequence of ladder moves.

## Main declarations

- Left-justified & bottom pipe dreams: `PipeDream.IsLeftJustified`,
  `PipeDream.lehmerCode_wirePerm_of_isLeftJustified`, `PipeDream.isReduced_of_isLeftJustified`,
  `bottomPipeDream`, `rowWeight_bottomPipeDream`, `wirePerm_bottomPipeDream`,
  `isReduced_bottomPipeDream`, `eq_bottomPipeDream_of_isLeftJustified`.
- Ladder moves & invariants: `LadderStep`, `SimpleLadderStep`, `LadderMove`,
  `card_crossings_of_ladderStep`, `colSum_lt_of_ladderStep`, `lex_rowWeight_lt_of_ladderStep`,
  `wirePerm_of_ladderStep`, `isReduced_iff_of_ladderStep`.
- Bergeron–Billey Theorem 3.7 & witnesses: `exists_ladderStep_of_not_isLeftJustified`,
  `mem_reducedPipeDreams_iff_reflTransGen_ladderMove`, `reducedPipeDreams_of_isDominant`,
  `reducedPipeDreams_perm4132`, `not_isReduced_doubleCross3`.

## References

* Dora Woodruff, *Single-SEM Schubert Polynomials*, arXiv:2503.03903 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

section BottomPipeDream

namespace PipeDream

/-- A pipe dream is *left-justified* if every row consists of a contiguous prefix of crossings
followed by elbows. -/
def IsLeftJustified {n : ℕ} (D : PipeDream n) : Prop :=
  ∀ r c : Fin n, (r, c) ∈ D.crossings → ∀ c' : Fin n, c' < c → (r, c') ∈ D.crossings

/-- Characterization of crossing membership in a left-justified pipe dream via row weights. -/
theorem mem_crossings_iff_lt_rowWeight_of_isLeftJustified {n : ℕ} {D : PipeDream n}
    (hL : D.IsLeftJustified) (r c : Fin n) :
    (r, c) ∈ D.crossings ↔ c.val < D.rowWeight r.val := by
  let S : Finset ℕ := (D.crossings.filter fun p ↦ p.1 = r).image fun p ↦ p.2.val
  have hScard : S.card = D.rowWeight r.val := by
    rw [rowWeight_apply, Finset.card_image_of_injOn fun a ha b hb h ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) (Fin.ext h)]
    congr 1
  have hdown : ∀ a ∈ S, ∀ b < a, b ∈ S := fun a ha b hb ↦ by
    obtain ⟨⟨r', c'⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_filter.mp hmem with ⟨hp, hr'⟩; dsimp only at hr'; subst r'
    exact Finset.mem_image.mpr ⟨(r, ⟨b, lt_trans hb c'.isLt⟩),
      Finset.mem_filter.mpr ⟨hL r c' hp ⟨b, lt_trans hb c'.isLt⟩ hb, rfl⟩, rfl⟩
  have hS_eq : S = Finset.range S.card :=
    Finset.eq_of_subset_of_card_le (fun a ha ↦ Finset.mem_range.mpr <| by_contra fun hle ↦ by
      have hsub : Finset.range (a + 1) ⊆ S := fun b hb ↦
        (Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hb)).elim (hdown a ha b) (· ▸ ha)
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega) (by simp)
  have hmemS : c.val ∈ S ↔ (r, c) ∈ D.crossings := by
    simp only [S, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨⟨r', c'⟩, ⟨hp, hr'⟩, hc'⟩ ↦ by
      rwa [show (r, c) = (r', c') from Prod.ext hr'.symm (Fin.ext hc'.symm)],
      fun hp ↦ ⟨(r, c), ⟨hp, rfl⟩, rfl⟩⟩
  rw [← hmemS, hS_eq, hScard, Finset.mem_range]

private theorem rowWord_of_isLeftJustified {n : ℕ} {D : PipeDream n}
    (hL : D.IsLeftJustified) {r : ℕ} (hr : r < n) :
    D.rowWord r = (List.Ico r (r + D.rowWeight r)).reverse := by
  have hiff := D.mem_crossings_iff_lt_rowWeight_of_isLeftJustified hL ⟨r, hr⟩
  have hbd : D.rowWeight r ≤ n - 1 - r := by_contra fun hgt ↦ by
    have := D.mem_upper _ ((hiff ⟨n - 1 - r, by omega⟩).mpr (by dsimp; omega)); dsimp at this; omega
  rw [rowWord_def, List.filterMap_reverse]; congr 1
  have hmap : ∀ m ≤ n - 1 - r, ((List.range m).filterMap fun c ↦
        if h : r < n ∧ c < n then if (⟨r, h.1⟩, ⟨c, h.2⟩) ∈ D.crossings then some (r + c) else none
        else none) = List.Ico r (r + min m (D.rowWeight r)) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filterMap_append, ih (by omega), List.filterMap_cons,
        List.filterMap_nil, dite_eq_left ⟨hr, by omega⟩]
      by_cases hlt : m < D.rowWeight r
      · rw [ite_eq_left ((hiff ⟨m, by omega⟩).mpr hlt),
          show min (m + 1) (D.rowWeight r) = m + 1 by omega,
          show min m (D.rowWeight r) = m by omega, Nat.add_succ,
          List.Ico.succ_top (Nat.le_add_right r m)]
      · rw [ite_eq_right (fun hm' ↦ hlt ((hiff ⟨m, by omega⟩).mp hm')), List.append_nil,
          show min (m + 1) (D.rowWeight r) = D.rowWeight r by omega,
          show min m (D.rowWeight r) = D.rowWeight r by omega]
  rw [hmap (n - 1 - r) le_rfl, Nat.min_eq_right hbd]

private theorem inv_wordProd_Ico_add_apply (r a x : ℕ) :
    (((wordProd (List.Ico r (r + a)))⁻¹ : SymmInf) : Equiv.Perm ℕ) x =
      if x < r then x else if x = r then r + a else if x ≤ r + a then x - 1 else x := by
  have h := wordProd_Ico_add_apply r a
  rw [show (((wordProd (List.Ico r (r + a)))⁻¹ : SymmInf) : Equiv.Perm ℕ) x = _ ↔
      (wordProd (List.Ico r (r + a)) : Equiv.Perm ℕ) _ = x from
      (Equiv.symm_apply_eq _).trans eq_comm]
  split_ifs with h1 h2 h3
  · rw [h x, ite_eq_left h1]
  · rw [h (r + a)]; simp [h2]
  · rw [h (x - 1), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · rw [h x, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For any left-justified pipe dream `D`, the Lehmer code of `D.wirePerm` equals `D.rowWeight`. -/
theorem lehmerCode_wirePerm_of_isLeftJustified {n : ℕ} {D : PipeDream n}
    (hL : D.IsLeftJustified) : lehmerCode D.wirePerm = D.rowWeight := by
  have hmain : ∀ k ≤ n,
      wordProd ((List.Ico (n - k) n).flatMap D.rowWord) ∈ symmSubgroup n ∧
      (∀ i < n - k, (wordProd ((List.Ico (n - k) n).flatMap D.rowWord) : Equiv.Perm ℕ) i = i) ∧
      ∀ i : ℕ, lehmerCode (wordProd ((List.Ico (n - k) n).flatMap D.rowWord)) i =
        if n - k ≤ i then D.rowWeight i else 0 := fun k hk ↦ by
    induction k with
    | zero =>
      simp only [Nat.sub_zero, List.Ico.self_empty, List.flatMap_nil, wordProd_nil, one_mem,
        Subgroup.coe_one, Equiv.Perm.coe_one, lehmerCode_one, FunLike.coe_zero, Pi.zero_apply,
        true_and]
      exact ⟨fun _ _ ↦ rfl, fun i ↦ by
        split_ifs with hi; exacts [(D.rowWeight_eq_zero_of_le hi).symm, rfl]⟩
    | succ k ih =>
      obtain ⟨huS, hufix, huleh⟩ := ih (by omega)
      set r := n - (k + 1); have hr : r < n := by omega
      have hr1 : r + 1 = n - k := by omega
      set u := wordProd ((List.Ico (n - k) n).flatMap D.rowWord); set a := D.rowWeight r
      have ha_lt : r + a < n := by_contra fun hge ↦ by
        have hm := (D.mem_crossings_iff_lt_rowWeight_of_isLeftJustified hL ⟨r, hr⟩
          ⟨n - 1 - r, by omega⟩).mpr (by dsimp; omega)
        have := D.mem_upper _ hm; dsimp at this; omega
      set c : SymmInf := (wordProd (List.Ico r (r + a)))⁻¹
      have hcS : c ∈ symmSubgroup n := inv_mem <| wordProd_mem_symmSubgroup fun j hj ↦ by
        have := (List.Ico.mem.mp hj).2; omega
      have hprod : wordProd ((List.Ico r n).flatMap D.rowWord) = c * u := by
        rw [List.Ico.eq_cons hr, List.flatMap_cons, wordProd_append, hr1,
          rowWord_of_isLeftJustified hL hr, wordProd_reverse]
      have hcuS : c * u ∈ symmSubgroup n := mul_mem hcS huS
      have hc_apply := inv_wordProd_Ico_add_apply r a
      have hcu_apply : ∀ x, ((c * u : SymmInf) : Equiv.Perm ℕ) x =
          (c : Equiv.Perm ℕ) ((u : Equiv.Perm ℕ) x) := fun _ ↦ rfl
      have hc_mono : ∀ x y, r < x → r < y →
          ((c : Equiv.Perm ℕ) x < (c : Equiv.Perm ℕ) y ↔ x < y) := fun x y hx hy ↦ by
        rw [hc_apply x, hc_apply y]; split_ifs <;> omega
      have hcufix : ∀ i < r, ((c * u : SymmInf) : Equiv.Perm ℕ) i = i := fun i hi ↦ by
        rw [hcu_apply, hufix i (by omega), hc_apply, ite_eq_left hi]
      have hu_gt : ∀ x, r < x → r < (u : Equiv.Perm ℕ) x := fun x hx ↦ by_contra fun hle ↦ by
        have := (u : Equiv.Perm ℕ).injective (hufix ((u : Equiv.Perm ℕ) x) (by omega)); omega
      rw [hprod]; refine ⟨hcuS, hcufix, fun i ↦ ?_⟩
      by_cases hil : i < r
      · rw [ite_eq_right (by omega), lehmerCode_apply_eq_card_Ioo hcuS, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro j hj; have hji := (Finset.mem_Ioo.mp hj).1; rw [hcufix i hil]
        by_cases hjr : j < r
        · rw [hcufix j hjr]; omega
        · intro hlt
          have := ((c * u : SymmInf) : Equiv.Perm ℕ).injective (hcufix _ (lt_trans hlt hil)).symm
          omega
      · rw [ite_eq_left (by omega)]
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hil) with rfl | hri
        · rw [lehmerCode_apply_eq_card_Ioo hcuS]
          have hcur : ((c * u : SymmInf) : Equiv.Perm ℕ) r = r + a := by
            rw [hcu_apply, hufix r (by omega), hc_apply]; simp
          rw [Finset.card_bij (t := Finset.Ioc r (r + a)) (fun j _ ↦ (u : Equiv.Perm ℕ) j)
            (fun j hj ↦ by
              rcases Finset.mem_filter.mp hj with ⟨hjr, hlt⟩
              have huj := hu_gt j (Finset.mem_Ioo.mp hjr).1
              rw [hcur, hcu_apply, hc_apply] at hlt
              exact Finset.mem_Ioc.mpr ⟨huj, by split_ifs at hlt <;> omega⟩)
            (fun _ _ _ _ h ↦ (u : Equiv.Perm ℕ).injective h)
            (fun y hy ↦ by
              rcases Finset.mem_Ioc.mp hy with ⟨hyr, hya⟩
              set j := ((u⁻¹ : SymmInf) : Equiv.Perm ℕ) y
              have huj : (u : Equiv.Perm ℕ) j = y := Equiv.apply_symm_apply (u : Equiv.Perm ℕ) y
              have hj_lt := apply_lt_of_mem_symmSubgroup (inv_mem huS) (show y < n by omega)
              have hj_gt : r < j := by_contra fun hle ↦ by
                have := hufix j (by omega); rw [huj] at this; omega
              refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj_gt, hj_lt⟩, ?_⟩, huj⟩
              rw [hcur, hcu_apply, huj, hc_apply]; split_ifs <;> omega),
            Nat.card_Ioc, Nat.add_sub_cancel_left]
        · have hli := huleh i
          rw [ite_eq_left (by omega), lehmerCode_apply_eq_card_Ioo huS] at hli
          rw [lehmerCode_apply_eq_card_Ioo hcuS, ← hli]; congr 1; ext j
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioo, hcu_apply, hcu_apply]
          exact and_congr_right fun ⟨hij, _⟩ ↦
            hc_mono _ _ (hu_gt j (lt_trans hri hij)) (hu_gt i hri)
  obtain ⟨_, _, hres⟩ := hmain n le_rfl
  rw [Nat.sub_self, List.Ico.zero_bot] at hres
  ext i
  rw [D.wirePerm_eq_wordProd_readingWord, readingWord_def, hres i, ite_eq_left (Nat.zero_le i)]

/-- Every left-justified pipe dream is reduced. -/
theorem isReduced_of_isLeftJustified {n : ℕ} {D : PipeDream n} (hL : D.IsLeftJustified) :
    D.IsReduced := by
  rw [D.isReduced_iff_card_eq_coxeterLength, ← D.sum_rowWeight_eq_card,
    ← D.lehmerCode_wirePerm_of_isLeftJustified hL, sum_lehmerCode_eq_coxeterLength]

end PipeDream

/-- The canonical *bottom pipe dream* of $w \in S_n$, having `lehmerCode w r` left-justified
crossings in each row `r`. -/
noncomputable def bottomPipeDream {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    PipeDream n where
  crossings := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.val < lehmerCode w p.1.val
  mem_upper p hp := by
    have := (Finset.mem_filter.mp hp).2
    have := lehmerCode_lt_of_mem_symmSubgroup hw p.1.isLt; omega

@[simp, grind =] theorem mem_crossings_bottomPipeDream {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) {p : Fin n × Fin n} :
    p ∈ (bottomPipeDream hw).crossings ↔ p.2.val < lehmerCode w p.1.val := by simp [bottomPipeDream]

/-- The bottom pipe dream of $w \in S_n$ is left-justified. -/
theorem isLeftJustified_bottomPipeDream {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    (bottomPipeDream hw).IsLeftJustified := fun r c hc c' hc' ↦ by
  rw [mem_crossings_bottomPipeDream] at hc ⊢; exact lt_trans (Fin.lt_def.mp hc') hc

/-- The row weight of `bottomPipeDream hw` equals the Lehmer code of `w`. -/
@[simp] theorem rowWeight_bottomPipeDream {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    (bottomPipeDream hw).rowWeight = lehmerCode w := by
  ext i; by_cases hi : i < n
  · rw [PipeDream.rowWeight_apply]
    have hbd := lehmerCode_lt_of_mem_symmSubgroup hw hi
    rw [Finset.card_bij (t := Finset.range (lehmerCode w i)) (fun p _ ↦ p.2.val)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hm, rfl⟩
        exact Finset.mem_range.mpr ((mem_crossings_bottomPipeDream hw).mp hm))
      (fun a ha b hb h ↦ Prod.ext (Fin.ext ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm)) (Fin.ext h))
      (fun c hc ↦ ⟨(⟨i, hi⟩, ⟨c, by have := Finset.mem_range.mp hc; omega⟩),
        Finset.mem_filter.mpr ⟨(mem_crossings_bottomPipeDream hw).mpr (Finset.mem_range.mp hc),
          rfl⟩, rfl⟩), Finset.card_range]
  · rw [(bottomPipeDream hw).rowWeight_eq_zero_of_le (Nat.le_of_not_lt hi),
      lehmerCode_eq_zero_of_mem_symmSubgroup hw (Nat.le_of_not_lt hi)]

/-- The wire permutation of `bottomPipeDream hw` is `w`. -/
@[simp] theorem wirePerm_bottomPipeDream {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    (bottomPipeDream hw).wirePerm = w := lehmerCode_injective <| by
  rw [(bottomPipeDream hw).lehmerCode_wirePerm_of_isLeftJustified
    (isLeftJustified_bottomPipeDream hw), rowWeight_bottomPipeDream]

/-- The bottom pipe dream of $w \in S_n$ is reduced. -/
theorem isReduced_bottomPipeDream {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    (bottomPipeDream hw).IsReduced :=
  (bottomPipeDream hw).isReduced_of_isLeftJustified (isLeftJustified_bottomPipeDream hw)

/-- The bottom pipe dream of $w \in S_n$ belongs to `reducedPipeDreams n w`. -/
theorem bottomPipeDream_mem_reducedPipeDreams {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    bottomPipeDream hw ∈ reducedPipeDreams n w :=
  mem_reducedPipeDreams_iff.mpr ⟨isReduced_bottomPipeDream hw, wirePerm_bottomPipeDream hw⟩

/-- Uniqueness of the bottom pipe dream: any left-justified pipe dream with wire permutation `w`
equals `bottomPipeDream hw`. -/
theorem eq_bottomPipeDream_of_isLeftJustified {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    {D : PipeDream n} (hL : D.IsLeftJustified) (hwD : D.wirePerm = w) :
    D = bottomPipeDream hw := PipeDream.ext <| Finset.ext fun ⟨r, c⟩ ↦ by
  rw [D.mem_crossings_iff_lt_rowWeight_of_isLeftJustified hL, mem_crossings_bottomPipeDream,
    ← D.lehmerCode_wirePerm_of_isLeftJustified hL, hwD]

end BottomPipeDream

section LadderMoves

/-- A ladder move of order $k \ge 0$ transforming `D₁` into `D₂`: the crossing at `(i, j)` climbs
over `k` intermediate double-crossing rows into `(i - k - 1, j + 1)`. -/
def LadderStep {n : ℕ} (D₁ D₂ : PipeDream n) (k : ℕ) : Prop :=
  ∃ i j : ℕ, ∃ (hi : i < n) (hj : j + 1 < n) (hk : k + 1 ≤ i),
    let botL : Fin n × Fin n := (⟨i, hi⟩, ⟨j, by omega⟩)
    let botR : Fin n × Fin n := (⟨i, hi⟩, ⟨j + 1, hj⟩)
    let topL : Fin n × Fin n := (⟨i - k - 1, by omega⟩, ⟨j, by omega⟩)
    let topR : Fin n × Fin n := (⟨i - k - 1, by omega⟩, ⟨j + 1, hj⟩)
    botL ∈ D₁.crossings ∧ botR ∉ D₁.crossings ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ k → (⟨i - t, by omega⟩, ⟨j, by omega⟩) ∈ D₁.crossings ∧
      (⟨i - t, by omega⟩, ⟨j + 1, hj⟩) ∈ D₁.crossings) ∧
    topL ∉ D₁.crossings ∧ topR ∉ D₁.crossings ∧
    D₂.crossings = insert topR (D₁.crossings.erase botL)

/-- A simple ladder move (ladder move of order $0$). -/
def SimpleLadderStep {n : ℕ} (D₁ D₂ : PipeDream n) : Prop := LadderStep D₁ D₂ 0

theorem simpleLadderStep_def {n : ℕ} (D₁ D₂ : PipeDream n) :
    SimpleLadderStep D₁ D₂ ↔ LadderStep D₁ D₂ 0 := Iff.rfl

/-- A ladder move of arbitrary order $k \ge 0$. -/
def LadderMove {n : ℕ} (D₁ D₂ : PipeDream n) : Prop := ∃ k, LadderStep D₁ D₂ k

@[simp, grind =] theorem ladderMove_iff {n : ℕ} {D₁ D₂ : PipeDream n} :
    LadderMove D₁ D₂ ↔ ∃ k, LadderStep D₁ D₂ k := Iff.rfl

/-- A ladder step preserves the total number of crossings. -/
theorem card_crossings_of_ladderStep {n k : ℕ} {D₁ D₂ : PipeDream n} (h : LadderStep D₁ D₂ k) :
    D₂.crossings.card = D₁.crossings.card := by
  obtain ⟨i, j, hi, hj, hk, hbotL, _, _, _, htopR, hD₂⟩ := h
  rw [hD₂, Finset.card_insert_of_notMem fun hm ↦ htopR (Finset.mem_of_mem_erase hm),
    Finset.card_erase_of_mem hbotL]
  have := Finset.card_pos.mpr ⟨_, hbotL⟩; omega

/-- A ladder step increases the column sum by exactly $1$. -/
theorem colSum_eq_of_ladderStep {n k : ℕ} {D₁ D₂ : PipeDream n} (h : LadderStep D₁ D₂ k) :
    D₂.colSum = D₁.colSum + 1 := by
  obtain ⟨i, j, hi, hj, hk, hbotL, _, _, _, htopR, hD₂⟩ := h
  rw [PipeDream.colSum_def, PipeDream.colSum_def, hD₂,
    Finset.sum_insert fun hm ↦ htopR (Finset.mem_of_mem_erase hm)]
  have hsum := Finset.add_sum_erase D₁.crossings (fun p : Fin n × Fin n ↦ p.2.val) hbotL
  dsimp only at hsum ⊢; omega

/-- A ladder step strictly increases the column sum. -/
theorem colSum_lt_of_ladderStep {n k : ℕ} {D₁ D₂ : PipeDream n} (h : LadderStep D₁ D₂ k) :
    D₁.colSum < D₂.colSum := by rw [colSum_eq_of_ladderStep h]; omega

/-- A ladder step strictly increases the row-weight vector in lexicographic order. -/
theorem lex_rowWeight_lt_of_ladderStep {n k : ℕ} {D₁ D₂ : PipeDream n} (h : LadderStep D₁ D₂ k) :
    toLex D₁.rowWeight < toLex D₂.rowWeight := by
  obtain ⟨i, j, hi, hj, hk, hbotL, _, _, _, htopR, hD₂⟩ := h
  set botL : Fin n × Fin n := (⟨i, hi⟩, ⟨j, by omega⟩)
  set topR : Fin n × Fin n := (⟨i - k - 1, by omega⟩, ⟨j + 1, hj⟩)
  refine Finsupp.Lex.lt_iff.mpr ⟨i - k - 1, fun r hr ↦ ?_, ?_⟩
  · change D₁.rowWeight r = D₂.rowWeight r
    rw [PipeDream.rowWeight_apply, PipeDream.rowWeight_apply, hD₂]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hp, hpr⟩ ↦ ⟨Or.inr ⟨fun h ↦ by rw [h] at hpr; dsimp [botL] at hpr; omega, hp⟩, hpr⟩,
      fun ⟨hp, hpr⟩ ↦ ⟨hp.elim (fun h ↦ by rw [h] at hpr; dsimp [topR] at hpr; omega) And.right,
        hpr⟩⟩
  · change D₁.rowWeight (i - k - 1) < D₂.rowWeight (i - k - 1)
    rw [PipeDream.rowWeight_apply, PipeDream.rowWeight_apply, hD₂]
    have hfilt : (insert topR (D₁.crossings.erase botL)).filter (fun p ↦ p.1.val = i - k - 1) =
        insert topR (D₁.crossings.filter fun p ↦ p.1.val = i - k - 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hp, hpr⟩ ↦ hp.elim Or.inl fun ⟨_, hp'⟩ ↦ Or.inr ⟨hp', hpr⟩,
        fun hp ↦ hp.elim (fun h ↦ ⟨Or.inl h, by rw [h]⟩)
          fun ⟨hp', hpr⟩ ↦ ⟨Or.inr ⟨fun h ↦ by rw [h] at hpr; dsimp [botL] at hpr; omega, hp'⟩,
            hpr⟩⟩
    rw [hfilt, Finset.card_insert_of_notMem fun hm ↦ htopR (Finset.mem_filter.mp hm).1]
    exact Nat.lt_succ_self _

private theorem wire_eq_step {n : ℕ} {D₁ D₂ : PipeDream n} {r c : Fin n}
    (hmem : (r, c) ∈ D₂.crossings ↔ (r, c) ∈ D₁.crossings)
    (hL : D₂.leftWire r c = D₁.leftWire r c)
    (hB : r.val + c.val + 1 < n → D₂.botWire r c = D₁.botWire r c) :
    D₂.topWire r c = D₁.topWire r c ∧
      (r.val + c.val + 1 < n → D₂.rightWire r c = D₁.rightWire r c) := by
  by_cases h1 : (r, c) ∈ D₁.crossings
  · exact ⟨by rw [D₂.topWire_of_mem (hmem.mpr h1), D₁.topWire_of_mem h1, hB (D₁.mem_upper _ h1)],
      fun _ ↦ by rw [D₂.rightWire_of_mem (hmem.mpr h1), D₁.rightWire_of_mem h1, hL]⟩
  · exact ⟨by rw [D₂.topWire_of_notMem (mt hmem.mp h1), D₁.topWire_of_notMem h1, hL],
      fun hrc ↦ by
        rw [D₂.rightWire_of_notMem hrc (mt hmem.mp h1), D₁.rightWire_of_notMem hrc h1, hB hrc]⟩

private theorem ladder_mem_iff_outside {n : ℕ} {D₁ D₂ : PipeDream n} {topR botL p : Fin n × Fin n}
    (hD₂ : D₂.crossings = insert topR (D₁.crossings.erase botL))
    (h1 : p.1.val ≠ topR.1.val ∨ p.2.val ≠ topR.2.val)
    (h2 : p.1.val ≠ botL.1.val ∨ p.2.val ≠ botL.2.val) :
    p ∈ D₂.crossings ↔ p ∈ D₁.crossings := by
  have hn1 : p ≠ topR := fun h ↦ by subst h; simp at h1
  have hn2 : p ≠ botL := fun h ↦ by subst h; simp at h2
  simp [hD₂, hn1, hn2]

private theorem ladder_wire_eq_below_left {n : ℕ} {D₁ D₂ : PipeDream n} (i j : ℕ)
    {topR botL : Fin n × Fin n} (hD₂ : D₂.crossings = insert topR (D₁.crossings.erase botL))
    (htopR : topR.1.val ≤ i ∧ j ≤ topR.2.val) (hbotL : botL.1.val ≤ i ∧ j ≤ botL.2.val)
    (r c : Fin n) (hrc : r.val + c.val < n) (hor : i < r.val ∨ c.val < j) :
    D₂.topWire r c = D₁.topWire r c ∧
      (r.val + c.val + 1 < n → D₂.rightWire r c = D₁.rightWire r c) := by
  obtain ⟨m, hm⟩ : ∃ m, c.val + (n - 1 - r.val) = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing r c with
  | _ m ih =>
    refine wire_eq_step (ladder_mem_iff_outside hD₂
        (hor.imp (fun h ↦ by dsimp; omega) (fun h ↦ by dsimp; omega))
        (hor.imp (fun h ↦ by dsimp; omega) (fun h ↦ by dsimp; omega))) ?_ ?_
    · by_cases hc : 0 < c.val
      · obtain ⟨c', hc'⟩ : ∃ c', c.val = c' + 1 := ⟨c.val - 1, by omega⟩
        rw [show c = ⟨c' + 1, by omega⟩ from Fin.ext hc', D₂.leftWire_succ, D₁.leftWire_succ]
        exact (ih (c' + (n - 1 - r.val)) (by omega) r ⟨c', by omega⟩ (by dsimp; omega)
          (hor.imp id fun h ↦ by dsimp; omega) rfl).2 (by dsimp; omega)
      · rw [show c = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
          D₂.leftWire_zero, D₁.leftWire_zero]
    · intro hrc1; rw [D₂.botWire_of_lt hrc1, D₁.botWire_of_lt hrc1]
      exact (ih (c.val + (n - 1 - (r.val + 1))) (by omega) ⟨r.val + 1, by omega⟩ c
        (by dsimp; omega) (hor.imp (fun h ↦ by dsimp; omega) id) rfl).1

/-- A ladder step preserves the associated wire permutation. -/
theorem wirePerm_of_ladderStep {n k : ℕ} {D₁ D₂ : PipeDream n} (h : LadderStep D₁ D₂ k) :
    D₂.wirePerm = D₁.wirePerm := by
  obtain ⟨i, j, hi, hj, hk, hbotL, hbotR, hmid, htopL, htopR, hD₂⟩ := h
  set rTop := i - k - 1
  have hij_lt : i + j + 1 < n := by have := D₁.mem_upper _ hbotL; dsimp at this; omega
  have hj0 : j < n := by omega
  have hrTop : rTop < n := by omega
  set botL : Fin n × Fin n := (⟨i, hi⟩, ⟨j, hj0⟩)
  set topR : Fin n × Fin n := (⟨rTop, hrTop⟩, ⟨j + 1, hj⟩)
  have hout := ladder_wire_eq_below_left i j hD₂ (by dsimp [topR]; omega) (by dsimp [botL]; omega)
  have hleft_j : ∀ r : Fin n, r.val + j < n →
      D₂.leftWire r ⟨j, hj0⟩ = D₁.leftWire r ⟨j, hj0⟩ := fun r hrj ↦ by
    by_cases hjz : 0 < j
    · obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show (⟨j, hj0⟩ : Fin n) = ⟨j' + 1, by omega⟩ from Fin.ext hj',
        D₂.leftWire_succ, D₁.leftWire_succ]
      exact (hout r ⟨j', by omega⟩ (by dsimp; omega) (Or.inr (by dsimp; omega))).2 (by dsimp; omega)
    · rw [show (⟨j, hj0⟩ : Fin n) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
        D₂.leftWire_zero, D₁.leftWire_zero]
  have hbot_i : ∀ c : Fin n, i + c.val + 1 < n →
      D₂.botWire ⟨i, hi⟩ c = D₁.botWire ⟨i, hi⟩ c := fun c hrc ↦ by
    rw [D₂.botWire_of_lt hrc, D₁.botWire_of_lt hrc]
    exact (hout ⟨i + 1, by omega⟩ c (by dsimp; omega) (Or.inl (by dsimp; omega))).1
  set Lbot := D₁.leftWire ⟨i, hi⟩ ⟨j, hj0⟩; set BL := D₁.botWire ⟨i, hi⟩ ⟨j, hj0⟩
  have hbotL₂ : (⟨i, hi⟩, ⟨j, hj0⟩) ∉ D₂.crossings := by
    rw [hD₂, Finset.mem_insert, Finset.mem_erase]; rintro (h' | ⟨hne, _⟩)
    · have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h'; dsimp [topR] at this; omega
    · exact hne rfl
  have hbotR₂ : (⟨i, hi⟩, ⟨j + 1, hj⟩) ∉ D₂.crossings :=
    (ladder_mem_iff_outside hD₂ (Or.inl (by dsimp [topR]; omega))
      (Or.inr (by dsimp [botL]; omega))).not.mpr hbotR
  have hmid_wires : ∀ t ≤ k,
      D₁.topWire ⟨i - t, by omega⟩ ⟨j, hj0⟩ = BL ∧
      D₁.topWire ⟨i - t, by omega⟩ ⟨j + 1, hj⟩ = Lbot ∧
      D₂.topWire ⟨i - t, by omega⟩ ⟨j, hj0⟩ = Lbot ∧
      D₂.topWire ⟨i - t, by omega⟩ ⟨j + 1, hj⟩ = BL ∧
      (i - t + (j + 1) + 1 < n →
        D₂.rightWire ⟨i - t, by omega⟩ ⟨j + 1, hj⟩ =
          D₁.rightWire ⟨i - t, by omega⟩ ⟨j + 1, hj⟩) := by
    intro t ht; induction t with
    | zero =>
      simp only [Nat.sub_zero]
      exact ⟨D₁.topWire_of_mem hbotL,
        by rw [D₁.topWire_of_notMem hbotR, D₁.leftWire_succ, D₁.rightWire_of_mem hbotL],
        by rw [D₂.topWire_of_notMem hbotL₂, hleft_j ⟨i, hi⟩ (by dsimp; omega)],
        by rw [D₂.topWire_of_notMem hbotR₂, D₂.leftWire_succ,
          D₂.rightWire_of_notMem hij_lt hbotL₂, hbot_i ⟨j, hj0⟩ hij_lt],
        fun hrc ↦ by
          rw [D₂.rightWire_of_notMem hrc hbotR₂, D₁.rightWire_of_notMem hrc hbotR,
            hbot_i ⟨j + 1, hj⟩ hrc]⟩
    | succ t ih =>
      obtain ⟨h1L, h1R, h2L, h2R, _⟩ := ih (by omega)
      obtain ⟨hmL₁, hmR₁⟩ := hmid (t + 1) (by omega) ht
      have hmL₂ : (⟨i - (t + 1), by omega⟩, ⟨j, hj0⟩) ∈ D₂.crossings :=
        (ladder_mem_iff_outside hD₂ (Or.inr (by dsimp [topR]; omega))
          (Or.inl (by dsimp [botL]; omega))).mpr hmL₁
      have hmR₂ : (⟨i - (t + 1), by omega⟩, ⟨j + 1, hj⟩) ∈ D₂.crossings :=
        (ladder_mem_iff_outside hD₂ (Or.inl (by dsimp [topR]; omega))
          (Or.inl (by dsimp [botL]; omega))).mpr hmR₁
      have hrcL : i - (t + 1) + j + 1 < n := by omega
      have hrcR : i - (t + 1) + (j + 1) + 1 < n := by
        have := D₁.mem_upper _ hmR₁; dsimp at this; omega
      have hstep : (⟨i - (t + 1) + 1, by omega⟩ : Fin n) = ⟨i - t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact ⟨by rw [D₁.topWire_of_mem hmL₁, D₁.botWire_of_lt hrcL, hstep, h1L],
        by rw [D₁.topWire_of_mem hmR₁, D₁.botWire_of_lt hrcR, hstep, h1R],
        by rw [D₂.topWire_of_mem hmL₂, D₂.botWire_of_lt hrcL, hstep, h2L],
        by rw [D₂.topWire_of_mem hmR₂, D₂.botWire_of_lt hrcR, hstep, h2R],
        fun _ ↦ by
          rw [D₂.rightWire_of_mem hmR₂, D₁.rightWire_of_mem hmR₁, D₂.leftWire_succ,
            D₁.leftWire_succ, D₂.rightWire_of_mem hmL₂, D₁.rightWire_of_mem hmL₁,
            hleft_j ⟨i - (t + 1), by omega⟩ (by dsimp; omega)]⟩
  obtain ⟨hk1L, hk1R, hk2L, hk2R, _⟩ := hmid_wires k le_rfl
  have htopL₂ : (⟨rTop, hrTop⟩, ⟨j, hj0⟩) ∉ D₂.crossings :=
    (ladder_mem_iff_outside hD₂ (Or.inr (by dsimp [topR]; omega))
      (Or.inl (by dsimp [botL]; omega))).not.mpr htopL
  have htopR₂ : topR ∈ D₂.crossings := by rw [hD₂]; exact Finset.mem_insert_self _ _
  have hrTopL : rTop + j + 1 < n := by omega
  have hrTopR : rTop + (j + 1) + 1 < n := by omega
  have htop_idx : (⟨rTop + 1, by omega⟩ : Fin n) = ⟨i - k, by omega⟩ := Fin.ext (by dsimp; omega)
  have htop_j_eq : D₂.topWire ⟨rTop, hrTop⟩ ⟨j, hj0⟩ = D₁.topWire ⟨rTop, hrTop⟩ ⟨j, hj0⟩ := by
    rw [D₂.topWire_of_notMem htopL₂, D₁.topWire_of_notMem htopL,
      hleft_j ⟨rTop, hrTop⟩ (by dsimp; omega)]
  have htop_j1_eq : D₂.topWire ⟨rTop, hrTop⟩ ⟨j + 1, hj⟩ =
      D₁.topWire ⟨rTop, hrTop⟩ ⟨j + 1, hj⟩ := by
    rw [D₂.topWire_of_mem htopR₂, D₂.botWire_of_lt hrTopR, htop_idx, hk2R,
      D₁.topWire_of_notMem htopR, D₁.leftWire_succ, D₁.rightWire_of_notMem hrTopL htopL,
      D₁.botWire_of_lt hrTopL, htop_idx, hk1L]
  have hright_top_eq : D₂.rightWire ⟨rTop, hrTop⟩ ⟨j + 1, hj⟩ =
      D₁.rightWire ⟨rTop, hrTop⟩ ⟨j + 1, hj⟩ := by
    rw [D₂.rightWire_of_mem htopR₂, D₂.leftWire_succ, D₂.rightWire_of_notMem hrTopL htopL₂,
      D₂.botWire_of_lt hrTopL, htop_idx, hk2L, D₁.rightWire_of_notMem hrTopR htopR,
      D₁.botWire_of_lt hrTopR, htop_idx, hk1R]
  have hall : ∀ r c : Fin n, r.val + c.val < n →
      (¬ (rTop < r.val ∧ r.val ≤ i ∧ (c.val = j ∨ c.val = j + 1)) →
        D₂.topWire r c = D₁.topWire r c) ∧
      (r.val + c.val + 1 < n → ¬ (rTop ≤ r.val ∧ r.val ≤ i ∧ c.val = j) →
        D₂.rightWire r c = D₁.rightWire r c) := fun r c hrc0 ↦ by
    obtain ⟨m, hm⟩ : ∃ m, c.val + (n - 1 - r.val) = m := ⟨_, rfl⟩
    induction m using Nat.strong_induction_on generalizing r c with
    | _ m ih =>
      by_cases hR : rTop ≤ r.val ∧ r.val ≤ i ∧ (c.val = j ∨ c.val = j + 1)
      · refine ⟨fun hnot ↦ ?_, fun hrc hnot ↦ ?_⟩
        · have hr_eq : r = ⟨rTop, hrTop⟩ := Fin.ext (by dsimp; omega)
          rcases hR.2.2 with hcj | hcj1
          · rw [hr_eq, show c = ⟨j, hj0⟩ from Fin.ext hcj]; exact htop_j_eq
          · rw [hr_eq, show c = ⟨j + 1, hj⟩ from Fin.ext hcj1]; exact htop_j1_eq
        · have hc_eq : c = ⟨j + 1, hj⟩ := Fin.ext (by dsimp; omega)
          rcases eq_or_lt_of_le hR.1 with hr_eq | hr_gt
          · rw [show r = ⟨rTop, hrTop⟩ from Fin.ext hr_eq.symm, hc_eq]; exact hright_top_eq
          · rw [show r = ⟨i - (i - r.val), by omega⟩ from Fin.ext (by dsimp; omega), hc_eq]
            exact (hmid_wires (i - r.val) (by omega)).2.2.2.2 (by omega)
      · have hpair := wire_eq_step (D₁ := D₁) (D₂ := D₂) (r := r) (c := c)
          (ladder_mem_iff_outside hD₂
            (by dsimp [topR]; by_cases h1 : r.val = rTop <;> [right; left] <;> omega)
            (by dsimp [botL]; by_cases h1 : r.val = i <;> [right; left] <;> omega))
          (by by_cases hc : 0 < c.val
              · obtain ⟨c', hc'⟩ : ∃ c', c.val = c' + 1 := ⟨c.val - 1, by omega⟩
                rw [show c = ⟨c' + 1, by omega⟩ from Fin.ext hc', D₂.leftWire_succ,
                  D₁.leftWire_succ]
                exact (ih (c' + (n - 1 - r.val)) (by omega) r ⟨c', by omega⟩
                  (by dsimp; omega) rfl).2 (by dsimp; omega) (by dsimp; omega)
              · rw [show c = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
                  D₂.leftWire_zero, D₁.leftWire_zero])
          (fun hrc ↦ by
            rw [D₂.botWire_of_lt hrc, D₁.botWire_of_lt hrc]
            exact (ih (c.val + (n - 1 - (r.val + 1))) (by omega) ⟨r.val + 1, by omega⟩ c
              (by dsimp; omega) rfl).1 (by dsimp; omega))
        exact ⟨fun _ ↦ hpair.1, fun hrc _ ↦ hpair.2 hrc⟩
  have hn : 0 < n := by omega
  refine congrArg (ofPermFin n) (Equiv.ext fun x ↦ (D₁.topWire_zero_bijective hn).1 ?_)
  have h0x : (⟨0, hn⟩ : Fin n).val + (D₂.wirePermFin x).val < n := by
    dsimp; rw [Nat.zero_add]; exact (D₂.wirePermFin x).isLt
  rw [D₁.topWire_zero_wirePermFin hn, ← (hall ⟨0, hn⟩ (D₂.wirePermFin x) h0x).1 (by dsimp; omega),
    D₂.topWire_zero_wirePermFin hn]

/-- A ladder step preserves reducedness in both directions. -/
theorem isReduced_iff_of_ladderStep {n k : ℕ} {D₁ D₂ : PipeDream n} (h : LadderStep D₁ D₂ k) :
    D₂.IsReduced ↔ D₁.IsReduced := by
  rw [D₂.isReduced_iff_card_eq_coxeterLength, D₁.isReduced_iff_card_eq_coxeterLength,
    card_crossings_of_ladderStep h, wirePerm_of_ladderStep h]

end LadderMoves

section BergeronBilleyConnectivity

private theorem exists_gap_crossing_in_row {n : ℕ} {D : PipeDream n} {r c c' : Fin n}
    (hrc : (r, c) ∈ D.crossings) (hc'lt : c' < c) (hc'not : (r, c') ∉ D.crossings) :
    ∃ b : Fin n, ∃ hb : 0 < b.val,
      (r, b) ∈ D.crossings ∧ (r, ⟨b.val - 1, by omega⟩) ∉ D.crossings := by
  classical
  let C : Finset ℕ := (Finset.range n).filter fun x ↦
    c'.val < x ∧ ∃ hx : x < n, (r, ⟨x, hx⟩) ∈ D.crossings
  have hC_ne : C.Nonempty :=
    ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c.isLt, hc'lt, c.isLt, hrc⟩⟩
  set b := C.min' hC_ne
  obtain ⟨hb_gt, hb_lt, hb_in⟩ := (Finset.mem_filter.mp (Finset.min'_mem C hC_ne)).2
  refine ⟨⟨b, hb_lt⟩, by dsimp; omega, hb_in, fun hprev ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.add_one_le_of_lt hb_gt) with heq | hlt
  · exact hc'not (by rwa [show c' = ⟨b - 1, by omega⟩ from Fin.ext (by dsimp; omega)])
  · have := Finset.min'_le C (b - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hprev⟩); omega

/-- Every non-left-justified reduced pipe dream `D` is obtained from some pipe dream `D'` by a
ladder move of some order $k \ge 0$. -/
theorem exists_ladderStep_of_not_isLeftJustified {n : ℕ} {D : PipeDream n}
    (hred : D.IsReduced) (hnotL : ¬ D.IsLeftJustified) :
    ∃ (D' : PipeDream n) (k : ℕ), LadderStep D' D k := by
  classical
  let S : Finset (Fin n × Fin n) := D.crossings.filter fun p ↦
    ∃ hb : 0 < p.2.val, (p.1, ⟨p.2.val - 1, by omega⟩) ∉ D.crossings
  have hS_ne : S.Nonempty := by
    rw [PipeDream.IsLeftJustified] at hnotL; push Not at hnotL
    obtain ⟨r, c, hrc, c', hc'lt, hc'not⟩ := hnotL
    obtain ⟨b, hb, hrb, hleft⟩ := exists_gap_crossing_in_row hrc hc'lt hc'not
    exact ⟨(r, b), Finset.mem_filter.mpr ⟨hrb, hb, hleft⟩⟩
  let rows : Finset ℕ := S.image fun p : Fin n × Fin n ↦ p.1.val
  have hrows_ne : rows.Nonempty := hS_ne.image _
  set a := rows.max' hrows_ne
  obtain ⟨⟨aF, bF⟩, habS, ha_val⟩ := Finset.mem_image.mp (Finset.max'_mem rows hrows_ne)
  rcases Finset.mem_filter.mp habS with ⟨hab_in, hb_pos, hab_left_not⟩
  have hab_upper := D.mem_upper _ hab_in; dsimp only at ha_val hb_pos hab_left_not hab_upper
  have hrows_below : ∀ r c : Fin n, a < r.val → (r, c) ∈ D.crossings →
      ∀ c' : Fin n, c' < c → (r, c') ∈ D.crossings := fun r c hra hrc c' hc' ↦ by_contra fun hn ↦ by
    obtain ⟨x, hx, hrx, hleft⟩ := exists_gap_crossing_in_row hrc hc' hn
    have hr_le : r.val ≤ a := Finset.le_max' rows r.val
      (Finset.mem_image.mpr ⟨(r, x), Finset.mem_filter.mpr ⟨hrx, hx, hleft⟩, rfl⟩); omega
  set j := bF.val - 1
  have hj_eq : j + 1 = bF.val := by omega
  have hj_lt : j < n := by omega
  have hj1_lt : j + 1 < n := by omega
  let T : Finset ℕ := (Finset.range n).filter fun r ↦
    a < r ∧ ∃ hr : r < n, ¬ ((⟨r, hr⟩, ⟨j, hj_lt⟩) ∈ D.crossings ∧ (⟨r, hr⟩, bF) ∈ D.crossings)
  have hT_ne : T.Nonempty :=
    ⟨n - bF.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega,
      fun ⟨hm, _⟩ ↦ by have := D.mem_upper _ hm; dsimp at this; omega⟩⟩
  set i := T.min' hT_ne
  obtain ⟨hi_gt, hi_lt, hi_not_both⟩ := (Finset.mem_filter.mp (Finset.min'_mem T hT_ne)).2
  have hmid_in : ∀ r : ℕ, a < r → r < i →
      ∃ hr : r < n, (⟨r, hr⟩, ⟨j, hj_lt⟩) ∈ D.crossings ∧ (⟨r, hr⟩, bF) ∈ D.crossings :=
    fun r har hri ↦ ⟨lt_trans hri hi_lt, by_contra fun hnot ↦ by
      have := Finset.min'_le T r (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_trans hri hi_lt), har, lt_trans hri hi_lt, hnot⟩); omega⟩
  have hi_upper : i + j + 1 < n := (eq_or_lt_of_le (Nat.add_one_le_of_lt hi_gt)).elim (by omega)
    fun hlt ↦ by obtain ⟨_, _, h⟩ := hmid_in (i - 1) (by omega) (by omega); have := D.mem_upper _ h
                 dsimp at this; omega
  have hbotR_not : (⟨i, hi_lt⟩, bF) ∉ D.crossings := fun hm ↦
    hi_not_both ⟨hrows_below ⟨i, hi_lt⟩ bF hi_gt hm ⟨j, hj_lt⟩ (Fin.lt_def.mpr (by dsimp; omega)),
      hm⟩
  by_cases hbotL_in : (⟨i, hi_lt⟩, ⟨j, hj_lt⟩) ∈ D.crossings
  · exfalso
    have hclimb : ∀ t ≤ i - a - 1,
        D.topWire ⟨i - t, by omega⟩ ⟨j, hj_lt⟩ = D.botWire ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ ∧
        D.topWire ⟨i - t, by omega⟩ bF = D.leftWire ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ := fun t ht ↦ by
      induction t with
      | zero =>
        simp only [Nat.sub_zero]
        exact ⟨D.topWire_of_mem hbotL_in, by
          rw [D.topWire_of_notMem hbotR_not, show bF = ⟨j + 1, hj1_lt⟩ from Fin.ext hj_eq.symm,
            D.leftWire_succ, D.rightWire_of_mem hbotL_in]⟩
      | succ t ih =>
        obtain ⟨ihL, ihR⟩ := ih (by omega)
        obtain ⟨_, hmL, hmR⟩ := hmid_in (i - (t + 1)) (by omega) (by omega)
        have hstep : (⟨i - (t + 1) + 1, by omega⟩ : Fin n) = ⟨i - t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        exact ⟨by rw [D.topWire_of_mem hmL, D.botWire_of_lt (D.mem_upper _ hmL), hstep, ihL],
          by rw [D.topWire_of_mem hmR, D.botWire_of_lt (D.mem_upper _ hmR), hstep, ihR]⟩
    obtain ⟨hL_top, hR_top⟩ := hclimb (i - a - 1) le_rfl
    have ha1_eq : (⟨aF.val + 1, by omega⟩ : Fin n) = ⟨i - (i - a - 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hL_ab : D.leftWire aF bF = D.botWire ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ := by
      rw [show bF = ⟨j + 1, hj1_lt⟩ from Fin.ext hj_eq.symm, D.leftWire_succ,
        D.rightWire_of_notMem (by dsimp; omega) hab_left_not,
        D.botWire_of_lt (by dsimp; omega), ha1_eq, hL_top]
    have hB_ab : D.botWire aF bF = D.leftWire ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ := by
      rw [D.botWire_of_lt hab_upper, ha1_eq, hR_top]
    have hsame := hred (aF, bF) hab_in (⟨i, hi_lt⟩, ⟨j, hj_lt⟩) hbotL_in
      (by rw [hL_ab, hB_ab, Sym2.eq_swap])
    have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) hsame; dsimp at this; omega
  · let D' : PipeDream n := ⟨insert (⟨i, hi_lt⟩, ⟨j, hj_lt⟩) (D.crossings.erase (aF, bF)),
      fun p hp ↦ (Finset.mem_insert.mp hp).elim (· ▸ hi_upper)
        fun hp' ↦ D.mem_upper p (Finset.mem_of_mem_erase hp')⟩
    set k := i - a - 1
    refine ⟨D', k, i, j, hi_lt, hj1_lt, by omega, Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [D', Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, Fin.ext_iff]
      rintro (⟨_, h2⟩ | ⟨_, hm⟩); · omega
      exact hbotR_not (by rwa [show bF = ⟨j + 1, hj1_lt⟩ from Fin.ext hj_eq.symm])
    · intro t ht1 htk; obtain ⟨_, hmL, hmR⟩ := hmid_in (i - t) (by omega) (by omega)
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ ?_, hmL⟩),
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ ?_, ?_⟩)⟩
      · have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp at this; omega
      · have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h; dsimp at this; omega
      · rwa [show (⟨j + 1, hj1_lt⟩ : Fin n) = bF from Fin.ext hj_eq]
    · simp only [D', Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, Fin.ext_iff]
      rintro (⟨h1, _⟩ | ⟨_, hm⟩); · omega
      exact hab_left_not (by rwa [show aF = ⟨i - k - 1, by omega⟩ from
        Fin.ext (by dsimp [k]; omega)])
    · simp only [D', Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, Fin.ext_iff]
      rintro (⟨h1, _⟩ | ⟨hne, _⟩); · omega
      exact hne (Prod.ext (Fin.ext (by dsimp [k]; omega)) (Fin.ext hj_eq))
    · rw [show (⟨i - k - 1, by omega⟩, ⟨j + 1, hj1_lt⟩) = (aF, bF) from
        Prod.ext (Fin.ext (by dsimp [k]; omega)) (Fin.ext hj_eq)]
      dsimp only [D']
      rw [Finset.erase_insert (fun hm ↦ hbotL_in (Finset.mem_of_mem_erase hm)),
        Finset.insert_erase hab_in]

/-- **Bergeron–Billey Theorem 3.7**: for $w \in S_n$, a pipe dream $D$ of size $n$ belongs to
`reducedPipeDreams n w` if and only if $D$ is reachable from `bottomPipeDream hw` by a finite
sequence of ladder moves. -/
theorem mem_reducedPipeDreams_iff_reflTransGen_ladderMove {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) (D : PipeDream n) :
    D ∈ reducedPipeDreams n w ↔ Relation.ReflTransGen LadderMove (bottomPipeDream hw) D := by
  refine ⟨fun hD ↦ ?_, fun hgen ↦ ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, D.colSum = m := ⟨_, rfl⟩
    induction m using Nat.strong_induction_on generalizing D with
    | _ m ih =>
      rcases mem_reducedPipeDreams_iff.mp hD with ⟨hred, hwD⟩
      by_cases hL : D.IsLeftJustified
      · rw [eq_bottomPipeDream_of_isLeftJustified hw hL hwD]
      · obtain ⟨D', k, hstep⟩ := exists_ladderStep_of_not_isLeftJustified hred hL
        exact (ih _ (hm ▸ colSum_lt_of_ladderStep hstep) D' (mem_reducedPipeDreams_iff.mpr
          ⟨(isReduced_iff_of_ladderStep hstep).mp hred,
            (wirePerm_of_ladderStep hstep).symm.trans hwD⟩) rfl).tail ⟨k, hstep⟩
  · induction hgen with
    | refl => exact bottomPipeDream_mem_reducedPipeDreams hw
    | tail _ hmove ih =>
      obtain ⟨k, hstep⟩ := hmove; rcases mem_reducedPipeDreams_iff.mp ih with ⟨hred, hw'⟩
      exact mem_reducedPipeDreams_iff.mpr
        ⟨(isReduced_iff_of_ladderStep hstep).mpr hred, (wirePerm_of_ladderStep hstep).trans hw'⟩

/-- Every reduced pipe dream for $w \in S_n$ has row weight lexicographically $\ge$ the Lehmer
code of $w$. -/
theorem lex_lehmerCode_le_rowWeight_of_mem_reducedPipeDreams {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) {D : PipeDream n} (hD : D ∈ reducedPipeDreams n w) :
    toLex (lehmerCode w) ≤ toLex D.rowWeight := by
  have hgen := (mem_reducedPipeDreams_iff_reflTransGen_ladderMove hw D).mp hD
  clear hD; rw [← rowWeight_bottomPipeDream hw]
  induction hgen with
  | refl => exact le_rfl
  | tail _ hmove ih =>
    obtain ⟨_, hstep⟩ := hmove; exact le_trans ih (le_of_lt (lex_rowWeight_lt_of_ladderStep hstep))

/-- Among reduced pipe dreams for $w \in S_n$, the row weight equals $\mathfrak{c}(w)$ if and only
if $D$ is the bottom pipe dream of $w$. -/
theorem rowWeight_eq_lehmerCode_iff_eq_bottomPipeDream {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) {D : PipeDream n} (hD : D ∈ reducedPipeDreams n w) :
    D.rowWeight = lehmerCode w ↔ D = bottomPipeDream hw := by
  refine ⟨fun hwt ↦ ?_, fun hEq ↦ hEq ▸ rowWeight_bottomPipeDream hw⟩
  rcases Relation.ReflTransGen.cases_tail
    ((mem_reducedPipeDreams_iff_reflTransGen_ladderMove hw D).mp hD) with
    rfl | ⟨D', hgen', _, hstep⟩
  · rfl
  · have hlt := lt_of_le_of_lt (lex_lehmerCode_le_rowWeight_of_mem_reducedPipeDreams hw
      ((mem_reducedPipeDreams_iff_reflTransGen_ladderMove hw D').mpr hgen'))
      (lex_rowWeight_lt_of_ladderStep hstep)
    rw [hwt] at hlt; exact (lt_irrefl _ hlt).elim

/-- A dominant permutation $w \in S_n$ has a unique reduced pipe dream, namely its bottom pipe
dream. -/
theorem reducedPipeDreams_of_isDominant {n : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    (hdom : IsDominant w) : reducedPipeDreams n w = {bottomPipeDream hw} := by
  ext D; rw [mem_reducedPipeDreams_iff_reflTransGen_ladderMove hw, Finset.mem_singleton]
  refine ⟨fun hgen ↦ ?_, fun h ↦ h ▸ Relation.ReflTransGen.refl⟩
  rcases Relation.ReflTransGen.cases_head hgen with
    rfl | ⟨_, ⟨k, i, _, _, _, hk, hL, _, _, hT, _⟩, _⟩
  · rfl
  · rw [mem_crossings_bottomPipeDream] at hL hT
    exact (hT (lt_of_lt_of_le hL (hdom (show i - k - 1 ≤ i by omega)))).elim

end BergeronBilleyConnectivity

section NonDegenerateWitnesses

/-- The permutation $w = 4132 = s_2 s_1 s_0 s_2 \in S_4$. -/
def perm4132 : SymmInf := wordProd [2, 1, 0, 2]

theorem perm4132_def : perm4132 = wordProd [2, 1, 0, 2] := rfl

/-- Membership $4132 \in S_4$. -/
theorem perm4132_mem_symmSubgroup : perm4132 ∈ symmSubgroup 4 :=
  wordProd_mem_symmSubgroup fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega

/-- The bottom pipe dream of $4132 \in S_4$, with crossings `{(0,0), (0,1), (0,2), (2,0)}`. -/
def pipeDream4132Bot : PipeDream 4 := ⟨{(0, 0), (0, 1), (0, 2), (2, 0)}, by decide⟩

/-- The upper pipe dream of $4132 \in S_4$, with crossings `{(0,0), (0,1), (0,2), (1,1)}`. -/
def pipeDream4132Top : PipeDream 4 := ⟨{(0, 0), (0, 1), (0, 2), (1, 1)}, by decide⟩

/-- `pipeDream4132Bot` and `pipeDream4132Top` are connected by a simple ladder move. -/
theorem simpleLadderStep_pipeDream4132 : SimpleLadderStep pipeDream4132Bot pipeDream4132Top :=
  ⟨2, 0, by omega, by omega, by omega, by decide, by decide, fun _ h1 h0 ↦ by omega,
    by decide, by decide, by decide⟩

/-- `pipeDream4132Bot` equals `bottomPipeDream perm4132_mem_symmSubgroup`. -/
theorem pipeDream4132Bot_eq_bottomPipeDream :
    pipeDream4132Bot = bottomPipeDream perm4132_mem_symmSubgroup :=
  eq_bottomPipeDream_of_isLeftJustified perm4132_mem_symmSubgroup
    (fun r c hrc c' hc' ↦ by revert r c c'; decide)
    (by rw [PipeDream.wirePerm_eq_wordProd_readingWord, perm4132]; congr 1)

/-- Non-degenerate witness: the permutation $w = 4132 \in S_4$ has exactly two reduced pipe
dreams, `pipeDream4132Bot` and `pipeDream4132Top`, connected by a simple ladder move. -/
theorem reducedPipeDreams_perm4132 :
    reducedPipeDreams 4 perm4132 = {pipeDream4132Bot, pipeDream4132Top} ∧
      (reducedPipeDreams 4 perm4132).card = 2 := by
  have hEq : reducedPipeDreams 4 perm4132 = {pipeDream4132Bot, pipeDream4132Top} := by
    ext D
    rw [mem_reducedPipeDreams_iff_reflTransGen_ladderMove perm4132_mem_symmSubgroup,
      ← pipeDream4132Bot_eq_bottomPipeDream, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hgen ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ Relation.ReflTransGen.refl)
      fun h ↦ h ▸ Relation.ReflTransGen.single ⟨0, simpleLadderStep_pipeDream4132⟩⟩
    rcases Relation.ReflTransGen.cases_head hgen with rfl | ⟨D₁, ⟨k₁, hs₁⟩, hgen₁⟩
    · exact Or.inl rfl
    · have hD₁ : D₁ = pipeDream4132Top := by
        obtain ⟨i, j, hi, hj, hk, hbotL, _, _, htopL, _, hD₁_eq⟩ := hs₁
        simp only [pipeDream4132Bot, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Fin.ext_iff] at hbotL
        obtain ⟨rfl, rfl⟩ : i = 2 ∧ j = 0 := by
          rcases hbotL with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | h <;> [omega; omega; omega; exact h]
        have hk0 : k₁ = 0 := by_contra fun hne ↦ by
          have hk1 : k₁ = 1 := by omega
          subst hk1
          exact htopL (by change ((0 : Fin 4), (0 : Fin 4)) ∈ pipeDream4132Bot.crossings; decide)
        subst hk0
        rw [show ((⟨2, hi⟩ : Fin 4), (⟨0, by omega⟩ : Fin 4)) = (2, 0) from rfl,
          show ((⟨2 - 0 - 1, by omega⟩ : Fin 4), (⟨0 + 1, hj⟩ : Fin 4)) = (1, 1) from rfl] at hD₁_eq
        exact PipeDream.ext (hD₁_eq.trans (by decide))
      subst hD₁
      rcases Relation.ReflTransGen.cases_head hgen₁ with rfl | ⟨_, ⟨k₂, hs₂⟩, _⟩
      · exact Or.inr rfl
      · obtain ⟨i, j, hi, hj, hk, hbotL, _, _, htopL, _, _⟩ := hs₂
        simp only [pipeDream4132Top, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Fin.ext_iff] at hbotL
        obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := by
          rcases hbotL with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | h <;> [omega; omega; omega; exact h]
        have hk0 : k₂ = 0 := by omega
        subst hk0
        exfalso
        exact htopL (by change ((0 : Fin 4), (1 : Fin 4)) ∈ pipeDream4132Top.crossings; decide)
  exact ⟨hEq, by rw [hEq, Finset.card_pair (by decide)]⟩

/-- Negative witness for reducedness: the size-$3$ pipe dream with crossings `{(0, 1), (1, 0)}`
crosses wires `1` and `2` twice and is not reduced. -/
theorem not_isReduced_doubleCross3 :
    ¬ (PipeDream.mk {(0, 1), (1, 0)} (by decide) : PipeDream 3).IsReduced := by
  let D : PipeDream 3 := ⟨{(0, 1), (1, 0)}, by decide⟩
  intro hred; have hcard := D.isReduced_iff_card_eq_coxeterLength.mp hred
  have hperm : D.wirePerm = 1 := by
    rw [D.wirePerm_eq_wordProd_readingWord, show D.readingWord = [1, 1] by decide]
    simp [wordProd_cons, wordProd_nil]
  rw [hperm, coxeterLength_one] at hcard
  have h2 : D.crossings.card = 2 := by decide
  omega

end NonDegenerateWitnesses

end Combinatorics.DoubleSchubert
