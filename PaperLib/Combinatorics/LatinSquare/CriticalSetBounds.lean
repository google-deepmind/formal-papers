module

public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import PaperLib.Combinatorics.LatinSquare.Interchange

/-!
# Largest Critical-Set Sizes, Even-Order Defining-Set Bounds, and Nelder's Conjecture

Extends `PaperLib.Combinatorics.LatinSquare.CriticalSet` with largest critical-set sizes
(`lcs` and `lcsOrder`), Curran and van Rees's (1979) explicit $m^2$-cell defining set for the
back-circulant Latin square of even order $2m$ yielding $\mathrm{scs}(2m) \le m^2$, and Nelder's
(1977) Critical Set Conjecture ($\mathrm{scs}(n) = \lfloor n^2 / 4 \rfloor$) together with its
even-order reductions and unconditional verification for $n \le 3$.

## Main declarations

- **Largest critical-set sizes**: `LatinSquare.lcs`, `LatinSquare.lcs_def`,
  `LatinSquare.bddAbove_criticalSetSizes`,
  `LatinSquare.exists_isCriticalSet_filledCellCount_eq_lcs`,
  `LatinSquare.filledCellCount_le_lcs_of_isCriticalSet`, `LatinSquare.lcs_le_card_mul`,
  `LatinSquare.scs_le_lcs`, `LatinSquare.lcsOrder`, `LatinSquare.lcsOrder_def`,
  `LatinSquare.exists_latinSquare_lcs_eq_lcsOrder`, `LatinSquare.lcs_le_lcsOrder`,
  `LatinSquare.lcsOrder_le_iff`, `LatinSquare.scsOrder_le_lcsOrder`,
  `LatinSquare.Isotopism.lcs_eq`, `LatinSquare.Isotopic.lcs_eq`,
  `LatinSquare.lcs_le_lcsOrder_card`, `LatinSquare.lcs_fin_one`, `LatinSquare.lcsOrder_zero`,
  `LatinSquare.lcsOrder_one`, `LatinSquare.filledCellCount_eq_one_of_isCriticalSet_fin_two`,
  `LatinSquare.lcs_fin_two`, `LatinSquare.lcsOrder_two`.
- **Back-circulant square and Curran–van Rees even-order bound**: `LatinSquare.backCirculant`,
  `LatinSquare.backCirculant_apply`, `LatinSquare.val_backCirculant_apply`,
  `LatinSquare.backCirculant_succ`, `LatinSquare.curranVanReesEvenPartial`,
  `LatinSquare.curranVanReesEvenPartial_def`, `LatinSquare.curranVanReesEvenPartial_apply`,
  `LatinSquare.filledCellCount_curranVanReesEvenPartial`,
  `LatinSquare.isDefiningSet_curranVanReesEvenPartial`,
  `LatinSquare.scs_backCirculant_two_mul_le`, `LatinSquare.scsOrder_two_mul_le`.
- **Nelder's Critical Set Conjecture**: `LatinSquare.NelderCriticalSetConjecture`,
  `LatinSquare.nelderCriticalSetConjecture_def`, `LatinSquare.nelderCriticalSetConjecture_iff`,
  `LatinSquare.EvenNelderCriticalSetConjecture`,
  `LatinSquare.evenNelderCriticalSetConjecture_def`,
  `LatinSquare.evenNelderCriticalSetConjecture_iff`,
  `LatinSquare.NelderCriticalSetConjecture.even`,
  `LatinSquare.evenNelderCriticalSetConjecture_iff_ge`,
  `LatinSquare.evenNelderCriticalSetConjecture_iff_pos_ge`,
  `LatinSquare.evenNelderCriticalSetConjecture_iff_forall_scs_ge`,
  `LatinSquare.scsOrder_eq_sq_div_four_of_le_three`.

## References

* Manuel González-Regadera, Raúl M. Falcón, María Dolores Frau, *Critical sets of Latin squares
  based on autoparatopisms*, arXiv:2609.21532 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace LatinSquare

/-! ### Largest critical-set sizes `lcs` and `lcsOrder` -/

section LargestCriticalSet

theorem bddAbove_criticalSetSizes {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    BddAbove {m : ℕ | ∃ P, IsCriticalSet P L ∧ filledCellCount P = m} := by
  refine ⟨Fintype.card α * Fintype.card α, ?_⟩
  rintro m ⟨P, -, rfl⟩
  exact filledCellCount_le_card_mul P

theorem lcs_le_card_mul {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    L.lcs ≤ Fintype.card α * Fintype.card α := by
  obtain ⟨P, -, hcard⟩ := exists_isCriticalSet_filledCellCount_eq_lcs L
  rw [← hcard]
  exact filledCellCount_le_card_mul P

private lemma exists_latinSquare_fin' (n : ℕ) : Nonempty (LatinSquare (Fin n)) := by
  cases n with
  | zero => exact ⟨⟨fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x⟩⟩
  | succ k => exact ⟨LatinSquare.add (Fin (k + 1))⟩

private lemma bddAbove_lcs_fin (n : ℕ) :
    BddAbove {m : ℕ | ∃ L : LatinSquare (Fin n), L.lcs = m} := by
  refine ⟨n * n, ?_⟩
  rintro m ⟨L, rfl⟩
  simpa using lcs_le_card_mul L

theorem lcsOrder_le_iff {n k : ℕ} :
    lcsOrder n ≤ k ↔ ∀ L : LatinSquare (Fin n), L.lcs ≤ k := by
  refine ⟨fun hk L ↦ (lcs_le_lcsOrder L).trans hk, fun h ↦ ?_⟩
  obtain ⟨L, hL⟩ := exists_latinSquare_lcs_eq_lcsOrder n
  exact hL ▸ h L

private lemma filledCellCount_mapPartial' {α β : Type*} [Fintype α] [Fintype β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : Isotopism L₁ L₂) (P : α → α → Option α) :
    filledCellCount (φ.mapPartial P) = filledCellCount P := by
  rw [filledCellCount_def, filledCellCount_def]
  refine Finset.card_equiv (φ.rowEquiv.symm.prodCongr φ.colEquiv.symm) fun ⟨r, c⟩ ↦ ?_
  simp [Isotopism.mapPartial_apply]

theorem lcs_fin_one (L : LatinSquare (Fin 1)) : L.lcs = 0 := by
  obtain ⟨P, hP, hcard⟩ := exists_isCriticalSet_filledCellCount_eq_lcs L
  rw [← hcard, filledCellCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨r, c⟩ hmem
  rw [mem_filledCells_iff] at hmem
  obtain ⟨L', hne, -⟩ := (isCriticalSet_iff.mp hP).2 r c hmem
  exact hne (ext fun _ _ ↦ Subsingleton.elim _ _)

theorem filledCellCount_eq_one_of_isCriticalSet_fin_two
    {P : Fin 2 → Fin 2 → Option (Fin 2)} {L : LatinSquare (Fin 2)} (hP : IsCriticalSet P L) :
    filledCellCount P = 1 := by
  have hge : 1 ≤ filledCellCount P :=
    (one_le_scs_of_nontrivial L).trans (scs_le_filledCellCount_of_isCriticalSet hP)
  suffices filledCellCount P ≤ 1 by omega
  by_contra hlt
  have hgt : 1 < (filledCells P).card := by rw [← filledCellCount_def]; omega
  obtain ⟨⟨r₀, c₀⟩, h0, ⟨r₁, c₁⟩, h1, hne01⟩ := Finset.one_lt_card.mp hgt
  rw [mem_filledCells_iff] at h0 h1
  obtain ⟨L', hneL, hExt'⟩ := (isCriticalSet_iff.mp hP).2 r₁ c₁ h1
  have hSingleDef :
      IsDefiningSet (fun r c ↦ if r = r₀ ∧ c = c₀ then some (L r₀ c₀) else none) L :=
    (isCriticalSet_single_fin_two L r₀ c₀).isDefiningSet
  have hRef : PartialRefines (fun r c ↦ if r = r₀ ∧ c = c₀ then some (L r₀ c₀) else none)
      (eraseCell P r₁ c₁) := by
    intro r c s hs
    dsimp only at hs
    split_ifs at hs with hrc
    rcases hrc with ⟨rfl, rfl⟩
    cases Option.some.inj hs
    rw [eraseCell_ne P hne01]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h0
    have hLt : L r c = t := (isDefiningSet_iff.mp hP.isDefiningSet).2.1 r c t ht
    exact hLt ▸ ht
  exact hneL ((isDefiningSet_iff.mp hSingleDef).2.2 L' (hRef.partialExtends hExt'))

/-- Every Latin square of order `2` has largest critical-set size `1`. -/
theorem lcs_fin_two (L : LatinSquare (Fin 2)) : L.lcs = 1 := by
  obtain ⟨P, hP, hcard⟩ := exists_isCriticalSet_filledCellCount_eq_lcs L
  rw [← hcard, filledCellCount_eq_one_of_isCriticalSet_fin_two hP]

end LargestCriticalSet

/-! ### Curran–van Rees even-order defining set and upper bound `scs(2m) ≤ m^2` -/

section CurranVanReesEven

private lemma add_mod_eq {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- The cyclic back-circulant Latin square of order `n` on `Fin n`, sending `(i, j)` to
`(i + j) mod n` (valid for all `n : ℕ`, including `n = 0`). -/
def backCirculant (n : ℕ) : LatinSquare (Fin n) :=
  LatinSquare.ofIsLatinRectangle
    (L := fun i j : Fin n ↦ ⟨(i.val + j.val) % n, Nat.mod_lt _ i.pos⟩)
    (isLatinRectangle_iff.mpr
      ⟨fun i j₁ j₂ h ↦ by
        have hv : (i.val + j₁.val) % n = (i.val + j₂.val) % n := congrArg Fin.val h
        rw [add_mod_eq i.isLt j₁.isLt, add_mod_eq i.isLt j₂.isLt] at hv
        ext; split_ifs at hv <;> omega,
       fun j i₁ i₂ h ↦ by
        have hv : (i₁.val + j.val) % n = (i₂.val + j.val) % n := congrArg Fin.val h
        rw [add_mod_eq i₁.isLt j.isLt, add_mod_eq i₂.isLt j.isLt] at hv
        ext; split_ifs at hv <;> omega⟩)

/-- Evaluating `backCirculant n` at `(i, j)` yields `⟨(i.val + j.val) % n, _⟩`. -/
@[simp, grind =]
lemma backCirculant_apply (n : ℕ) (i j : Fin n) :
    backCirculant n i j = ⟨(i.val + j.val) % n, Nat.mod_lt _ i.pos⟩ := by
  rfl

/-- The underlying natural-number value of `backCirculant n i j` is `(i.val + j.val) % n`. -/
lemma val_backCirculant_apply (n : ℕ) (i j : Fin n) :
    (backCirculant n i j).val = (i.val + j.val) % n := by
  rfl

/-- On any positive order `n + 1`, `backCirculant (n + 1)` coincides with the cyclic group
addition table `LatinSquare.add (Fin (n + 1))`. -/
@[simp]
theorem backCirculant_succ (n : ℕ) :
    backCirculant (n + 1) = LatinSquare.add (Fin (n + 1)) := by
  ext i j
  simp [Fin.val_add]

/-- Curran and van Rees's (1979) explicit partial Latin square of even order `2 * m`, filling
the upper-left triangle `i + j < m` and the lower-right triangle `3 * m ≤ i + j` with the
entries `(i + j) mod (2 * m)` of `backCirculant (2 * m)`.

Reference: D. J. Curran and G. H. J. van Rees, *Critical sets in Latin squares*, Congr. Numer.
22 (1979), 153–162. -/
def curranVanReesEvenPartial (m : ℕ) (i j : Fin (2 * m)) : Option (Fin (2 * m)) :=
  if i.val + j.val < m ∨ 3 * m ≤ i.val + j.val then
    some ⟨(i.val + j.val) % (2 * m), Nat.mod_lt _ i.pos⟩
  else none

/-- Definitional unfolding of `LatinSquare.curranVanReesEvenPartial`. -/
lemma curranVanReesEvenPartial_def (m : ℕ) :
    curranVanReesEvenPartial m = fun i j : Fin (2 * m) ↦
      if i.val + j.val < m ∨ 3 * m ≤ i.val + j.val then
        some ⟨(i.val + j.val) % (2 * m), Nat.mod_lt _ i.pos⟩
      else none := by
  rfl

/-- Evaluating `curranVanReesEvenPartial m` at `(i, j)`. -/
@[simp, grind =]
lemma curranVanReesEvenPartial_apply (m : ℕ) (i j : Fin (2 * m)) :
    curranVanReesEvenPartial m i j =
      if i.val + j.val < m ∨ 3 * m ≤ i.val + j.val then
        some ⟨(i.val + j.val) % (2 * m), Nat.mod_lt _ i.pos⟩
      else none := by
  rw [curranVanReesEvenPartial_def]

/-- `curranVanReesEvenPartial m` has exactly `m ^ 2` filled cells. -/
theorem filledCellCount_curranVanReesEvenPartial (m : ℕ) :
    filledCellCount (curranVanReesEvenPartial m) = m ^ 2 := by
  rw [filledCellCount_def]
  have hbij : (filledCells (curranVanReesEvenPartial m)).card =
      (Finset.univ : Finset (Fin m × Fin m)).card := by
    symm
    refine Finset.card_bij
      (fun (p : Fin m × Fin m) _ ↦
        if p.1.val + p.2.val < m then
          (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
        else
          (⟨m + p.1.val, by omega⟩, ⟨m + p.2.val, by omega⟩))
      ?_ ?_ ?_
    · rintro ⟨a, b⟩ _
      rw [mem_filledCells_iff]
      dsimp only
      split_ifs with hab
      · rw [curranVanReesEvenPartial_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hab) h]
        rfl
      · rw [curranVanReesEvenPartial_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by dsimp; omega)) h]
        rfl
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      dsimp only at h
      split_ifs at h with h1 h2 h2 <;> rcases Prod.mk.inj h with ⟨ha, hb⟩
      · exact Prod.ext (Fin.ext (Fin.mk.inj ha)) (Fin.ext (Fin.mk.inj hb))
      · have := Fin.mk.inj ha; omega
      · have := Fin.mk.inj ha; omega
      · have ha' := Fin.mk.inj ha
        have hb' := Fin.mk.inj hb
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · rintro ⟨i, j⟩ hmem
      rw [mem_filledCells_iff] at hmem
      dsimp only at hmem
      rw [curranVanReesEvenPartial_apply] at hmem
      split_ifs at hmem with hcond
      · rcases hcond with hlt | hge
        · refine ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), Finset.mem_univ _, ?_⟩
          dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        · refine ⟨(⟨i.val - m, by omega⟩, ⟨j.val - m, by omega⟩), Finset.mem_univ _, ?_⟩
          have hnot : ¬ ((i.val - m) + (j.val - m) < m) := by omega
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · simp at hmem
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private lemma curranVanRees_forced_low {m : ℕ}
    {L' : LatinSquare (Fin (2 * m))} (hExt : PartialExtends (curranVanReesEvenPartial m) L')
    (i j : Fin (2 * m)) (hij : i.val + j.val < m) : (L' i j).val = i.val + j.val := by
  have hP : curranVanReesEvenPartial m i j =
      some ⟨(i.val + j.val) % (2 * m), Nat.mod_lt _ i.pos⟩ := by
    simp [curranVanReesEvenPartial_apply, hij]
  have hv : (L' i j).val = (i.val + j.val) % (2 * m) := congrArg Fin.val (hExt i j _ hP)
  rw [hv]
  exact Nat.mod_eq_of_lt (by omega)

private lemma curranVanRees_forced_high {m : ℕ}
    {L' : LatinSquare (Fin (2 * m))} (hExt : PartialExtends (curranVanReesEvenPartial m) L')
    (i j : Fin (2 * m)) (hij : 3 * m ≤ i.val + j.val) :
    (L' i j).val = i.val + j.val - 2 * m := by
  have hP : curranVanReesEvenPartial m i j =
      some ⟨(i.val + j.val) % (2 * m), Nat.mod_lt _ i.pos⟩ := by
    simp [curranVanReesEvenPartial_apply, hij]
  have hv : (L' i j).val = (i.val + j.val) % (2 * m) := congrArg Fin.val (hExt i j _ hP)
  rw [hv, add_mod_eq i.isLt j.isLt]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma curranVanRees_forced_upper {m : ℕ}
    {L' : LatinSquare (Fin (2 * m))} (hExt : PartialExtends (curranVanReesEvenPartial m) L') :
    ∀ i j : Fin (2 * m), 2 * m ≤ i.val + j.val → (L' i j).val = i.val + j.val - 2 * m := by
  have hDiag : ∀ u : ℕ, u < m → ∀ i j : Fin (2 * m),
      i.val + j.val = 2 * m + (m - 1 - u) → (L' i j).val = m - 1 - u := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ihu =>
      intro hu
      set s := m - 1 - u
      have hgt_ne : ∀ a b : Fin (2 * m), 2 * m + s < a.val + b.val → (L' a b).val ≠ s := by
        intro a b hab
        by_cases h3 : 3 * m ≤ a.val + b.val
        · rw [curranVanRees_forced_high hExt a b h3]; omega
        · set s' := a.val + b.val - 2 * m
          have hu' : m - 1 - s' < u := by omega
          have heq' : m - 1 - (m - 1 - s') = s' := by omega
          have hval := ihu (m - 1 - s') hu' (by omega) a b (by omega)
          rw [heq'] at hval
          omega
      have hStep : ∀ v : ℕ, ∀ r c : Fin (2 * m),
          v = 2 * m - 1 - r.val → r.val + c.val = 2 * m + s → (L' r c).val = s := by
        intro v
        induction v using Nat.strong_induction_on with
        | ind v ihv =>
          intro r c hv hrc
          obtain ⟨j, hj⟩ := L'.row_surjective r ⟨s, by omega⟩
          have hjv : (L' r j).val = s := congrArg Fin.val hj
          suffices j = c by subst this; exact hjv
          ext
          rcases lt_trichotomy j.val c.val with hjlt | hjeq | hjgt
          · exfalso
            by_cases hjs : j.val ≤ s
            · let r₀ : Fin (2 * m) := ⟨s - j.val, by omega⟩
              have hr₀v : r₀.val = s - j.val := rfl
              have hr₀ : (L' r₀ j).val = s := by
                have := curranVanRees_forced_low hExt r₀ j (by omega)
                omega
              have req : r₀ = r := L'.col_injective j (Fin.ext (hr₀.trans hjv.symm))
              have : r₀.val = r.val := congrArg Fin.val req
              omega
            · let r' : Fin (2 * m) := ⟨2 * m + s - j.val, by omega⟩
              have hr'v : r'.val = 2 * m + s - j.val := rfl
              have hv'lt : 2 * m - 1 - r'.val < v := by omega
              have hr' : (L' r' j).val = s :=
                ihv (2 * m - 1 - r'.val) hv'lt r' j rfl (by omega)
              have req : r' = r := L'.col_injective j (Fin.ext (hr'.trans hjv.symm))
              have : r'.val = r.val := congrArg Fin.val req
              omega
          · exact hjeq
          · exfalso
            exact hgt_ne r j (by omega) hjv
      intro i j hij
      exact hStep (2 * m - 1 - i.val) i j rfl hij
  intro i j hij
  by_cases h3 : 3 * m ≤ i.val + j.val
  · exact curranVanRees_forced_high hExt i j h3
  · set s := i.val + j.val - 2 * m
    have hu : m - 1 - s < m := by omega
    have hs : m - 1 - (m - 1 - s) = s := by omega
    have hval := hDiag (m - 1 - s) hu i j (by omega)
    rw [hs] at hval
    exact hval

private lemma curranVanRees_forced_lower {m : ℕ}
    {L' : LatinSquare (Fin (2 * m))} (hExt : PartialExtends (curranVanReesEvenPartial m) L') :
    ∀ t : ℕ, t < 2 * m - 1 → ∀ i j : Fin (2 * m), i.val + j.val = t → (L' i j).val = t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t iht =>
    intro ht
    by_cases htm : t < m
    · intro i j hij
      rw [curranVanRees_forced_low hExt i j (by omega), hij]
    · have hStep : ∀ r : ℕ, ∀ i c : Fin (2 * m),
          i.val = r → i.val + c.val = t → (L' i c).val = t := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          intro i c hir hic
          obtain ⟨j, hj⟩ := L'.row_surjective i ⟨t, by omega⟩
          have hjv : (L' i j).val = t := congrArg Fin.val hj
          suffices j = c by subst this; exact hjv
          ext
          rcases lt_trichotomy j.val c.val with hjlt | hjeq | hjgt
          · exfalso
            have hval := iht (i.val + j.val) (by omega) (by omega) i j rfl
            omega
          · exact hjeq
          · exfalso
            by_cases hjt : j.val ≤ t
            · let i' : Fin (2 * m) := ⟨t - j.val, by omega⟩
              have hi'v : i'.val = t - j.val := rfl
              have hi' : (L' i' j).val = t :=
                ihr i'.val (by omega) i' j rfl (by omega)
              have req : i' = i := L'.col_injective j (Fin.ext (hi'.trans hjv.symm))
              have : i'.val = i.val := congrArg Fin.val req
              omega
            · let i' : Fin (2 * m) := ⟨2 * m + t - j.val, by omega⟩
              have hi'v : i'.val = 2 * m + t - j.val := rfl
              have hi' : (L' i' j).val = t := by
                have := curranVanRees_forced_high hExt i' j (by omega)
                omega
              have req : i' = i := L'.col_injective j (Fin.ext (hi'.trans hjv.symm))
              have : i'.val = i.val := congrArg Fin.val req
              omega
      intro i j hij
      exact hStep i.val i j rfl hij

/-- Curran–van Rees theorem (1979): for every `m : ℕ`, `curranVanReesEvenPartial m` is a
defining set for `backCirculant (2 * m)`. -/
theorem isDefiningSet_curranVanReesEvenPartial (m : ℕ) :
    IsDefiningSet (curranVanReesEvenPartial m) (backCirculant (2 * m)) := by
  rw [isDefiningSet_iff_partialExtends]
  refine ⟨fun i j s hs ↦ ?_, fun L' hExt ↦ ?_⟩
  · simp only [curranVanReesEvenPartial_apply] at hs
    split_ifs at hs
    exact (backCirculant_apply (2 * m) i j).trans (Option.some.inj hs)
  · obtain rfl | hm := Nat.eq_zero_or_pos m
    · exact ext fun i ↦ Fin.elim0 i
    · have hUpper := curranVanRees_forced_upper hExt
      have hLower := curranVanRees_forced_lower hExt
      have hNeAnti : ∀ i j : Fin (2 * m), i.val + j.val ≠ 2 * m - 1 →
          (L' i j).val ≠ 2 * m - 1 := by
        intro i j hne
        by_cases hlt : i.val + j.val < 2 * m - 1
        · rw [hLower (i.val + j.val) hlt i j rfl]; exact hne
        · rw [hUpper i j (by omega)]; omega
      refine ext fun i j ↦ Fin.ext ?_
      rw [val_backCirculant_apply, add_mod_eq i.isLt j.isLt]
      rcases lt_trichotomy (i.val + j.val) (2 * m - 1) with hlt | heq | hgt
      · rw [hLower (i.val + j.val) hlt i j rfl, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      · obtain ⟨j₀, hj₀⟩ := L'.row_surjective i ⟨2 * m - 1, by omega⟩
        have hj₀v : (L' i j₀).val = 2 * m - 1 := congrArg Fin.val hj₀
        have hj₀sum : i.val + j₀.val = 2 * m - 1 := by
          by_contra hne
          exact hNeAnti i j₀ hne hj₀v
        have hjeq : j = j₀ := Fin.ext (by omega)
        subst hjeq
        rw [hj₀v, hj₀sum, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      · rw [hUpper i j (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Curran–van Rees upper bound on the back-circulant square of even order:
`(backCirculant (2 * m)).scs ≤ m ^ 2`. -/
theorem scs_backCirculant_two_mul_le (m : ℕ) :
    (backCirculant (2 * m)).scs ≤ m ^ 2 :=
  (scs_le_filledCellCount_of_isDefiningSet (isDefiningSet_curranVanReesEvenPartial m)).trans_eq
    (filledCellCount_curranVanReesEvenPartial m)

/-- Curran–van Rees even-order upper bound (1979): for every `m : ℕ`, `scsOrder (2 * m) ≤ m ^ 2`.

Reference: D. J. Curran and G. H. J. van Rees, *Critical sets in Latin squares*, Congr. Numer.
22 (1979), 153–162. -/
theorem scsOrder_two_mul_le (m : ℕ) : scsOrder (2 * m) ≤ m ^ 2 :=
  (scsOrder_le_scs (backCirculant (2 * m))).trans (scs_backCirculant_two_mul_le m)

end CurranVanReesEven

/-! ### Nelder's Critical Set Conjecture -/

section NelderConjecture

/-- Nelder's Critical Set Conjecture (1977): the minimum size `scsOrder n` of a critical set over
all Latin squares of order `n` equals `⌊n^2 / 4⌋` (`n ^ 2 / 4` in `ℕ`) for every `n : ℕ`.

References:
- J. A. Nelder, *Critical sets in Latin squares*, CSIRO Division of Mathematics and Statistics
  Newsletter 38 (1977).
- D. J. Curran and G. H. J. van Rees, *Critical sets in Latin squares*, Congr. Numer. 22 (1979),
  153–162.
- J. A. Bate and G. H. J. van Rees, *The size of the smallest strong critical set in a Latin
  square*, Ars Combin. 53 (1999), 73–83. -/
def NelderCriticalSetConjecture : Prop :=
  ∀ n : ℕ, scsOrder n = n ^ 2 / 4

/-- Definitional unfolding of `LatinSquare.NelderCriticalSetConjecture`. -/
lemma nelderCriticalSetConjecture_def :
    NelderCriticalSetConjecture = (∀ n : ℕ, scsOrder n = n ^ 2 / 4) := by
  rfl

/-- Characterization of `LatinSquare.NelderCriticalSetConjecture`. -/
@[simp, grind =]
lemma nelderCriticalSetConjecture_iff :
    NelderCriticalSetConjecture ↔ ∀ n : ℕ, scsOrder n = n ^ 2 / 4 := by
  rw [nelderCriticalSetConjecture_def]

/-- The even-order restriction of Nelder's Critical Set Conjecture: `scsOrder (2 * m) = m ^ 2`
for every `m : ℕ`.

References:
- J. A. Nelder, *Critical sets in Latin squares*, CSIRO Division of Mathematics and Statistics
  Newsletter 38 (1977).
- D. J. Curran and G. H. J. van Rees, *Critical sets in Latin squares*, Congr. Numer. 22 (1979),
  153–162. -/
def EvenNelderCriticalSetConjecture : Prop :=
  ∀ m : ℕ, scsOrder (2 * m) = m ^ 2

/-- Definitional unfolding of `LatinSquare.EvenNelderCriticalSetConjecture`. -/
lemma evenNelderCriticalSetConjecture_def :
    EvenNelderCriticalSetConjecture = (∀ m : ℕ, scsOrder (2 * m) = m ^ 2) := by
  rfl

/-- Characterization of `LatinSquare.EvenNelderCriticalSetConjecture`. -/
@[simp, grind =]
lemma evenNelderCriticalSetConjecture_iff :
    EvenNelderCriticalSetConjecture ↔ ∀ m : ℕ, scsOrder (2 * m) = m ^ 2 := by
  rw [evenNelderCriticalSetConjecture_def]

/-- Nelder's Critical Set Conjecture implies its even-order specialization. -/
theorem NelderCriticalSetConjecture.even (h : NelderCriticalSetConjecture) :
    EvenNelderCriticalSetConjecture := by
  intro m
  have hm : (2 * m) ^ 2 = 4 * m ^ 2 := by
    rw [sq, sq, Nat.mul_mul_mul_comm]
  rw [h (2 * m), hm, Nat.mul_div_right _ (by decide)]

/-- By Curran and van Rees's upper bound `scsOrder (2 * m) ≤ m ^ 2`, the even-order Nelder
conjecture is equivalent to the matching lower bound `m ^ 2 ≤ scsOrder (2 * m)` for all `m`. -/
theorem evenNelderCriticalSetConjecture_iff_ge :
    EvenNelderCriticalSetConjecture ↔ ∀ m : ℕ, m ^ 2 ≤ scsOrder (2 * m) :=
  ⟨fun h m ↦ (h m).symm.le, fun h m ↦ le_antisymm (scsOrder_two_mul_le m) (h m)⟩

/-- Equivalent positive-order formulation of `EvenNelderCriticalSetConjecture`: it suffices to
establish `m ^ 2 ≤ scsOrder (2 * m)` for all `m > 0`. -/
theorem evenNelderCriticalSetConjecture_iff_pos_ge :
    EvenNelderCriticalSetConjecture ↔ ∀ m : ℕ, 0 < m → m ^ 2 ≤ scsOrder (2 * m) := by
  rw [evenNelderCriticalSetConjecture_iff_ge]
  refine ⟨fun h m _ ↦ h m, fun h m ↦ ?_⟩
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simp [scsOrder_zero]
  · exact h m hm

/-- Equivalent square-by-square formulation of `EvenNelderCriticalSetConjecture`: every Latin
square `L` of even order `2 * m` has smallest critical-set size at least `m ^ 2`. -/
theorem evenNelderCriticalSetConjecture_iff_forall_scs_ge :
    EvenNelderCriticalSetConjecture ↔
      ∀ (m : ℕ) (L : LatinSquare (Fin (2 * m))), m ^ 2 ≤ L.scs := by
  rw [evenNelderCriticalSetConjecture_iff_ge]
  exact forall_congr' fun _ ↦ le_scsOrder_iff

/-- Nelder's formula `scsOrder n = n ^ 2 / 4` holds unconditionally for all small orders
`n ≤ 3`. -/
theorem scsOrder_eq_sq_div_four_of_le_three {n : ℕ} (hn : n ≤ 3) :
    scsOrder n = n ^ 2 / 4 := by
  match n with
  | 0 => simp [scsOrder_zero]
  | 1 => simp [scsOrder_one]
  | 2 => simp [scsOrder_two]
  | 3 => simp [scsOrder_three]
  | _ + 4 => omega

end NelderConjecture

end LatinSquare
