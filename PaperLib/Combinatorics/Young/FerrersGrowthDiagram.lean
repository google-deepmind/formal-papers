module

public import PaperLib.Combinatorics.Young.RectangularGrowth
public import TauCeti.Combinatorics.Young.Corner

/-!
# Ferrers Shape Growth Diagrams and Boundary Bijection

This module develops Fomin–Krattenthaler growth diagrams on arbitrary Ferrers shapes
(`YoungDiagram`), proving Krattenthaler's bijection (`YoungDiagram.ferrersGrowthEquiv`) between
normalized `01`-fillings of a Ferrers shape and boundary growth sequences along its south-east
`down`/`right` boundary word.

All results are proved under standard Lean axioms.

## Main declarations

* `YoungDiagram.FerrersStep`, `YoungDiagram.ferrersBoundaryCorners`, `YoungDiagram.ferrersWord`.
* `YoungDiagram.IsFerrersFilling`, `YoungDiagram.ferrersGrowthBoundary`,
  `YoungDiagram.IsFerrersGrowthSeq`, `YoungDiagram.ferrersGrowthEquiv`.

## References

* Sherry H. F. Yan, *Ascent sequences and 3-nonnesting set partitions*, arXiv:1208.1915 (2012)
  (source licensed under CC BY 3.0).
-/

public section

namespace YoungDiagram

section FerrersBoundary

/-- Step direction along the south-east boundary of a Ferrers shape from `(0, F.colLen 0)` to
`(F.rowLen 0, 0)`. -/
inductive FerrersStep : Type
  | down : FerrersStep
  | right : FerrersStep
  deriving DecidableEq, Repr

private def ferrersTrace (F : YoungDiagram) (X x y : ℕ) : List (ℕ × ℕ) × List FerrersStep :=
  if hy : 0 < y then
    if hx : x < F.rowLen (y - 1) then
      let r := ferrersTrace F X (x + 1) y
      ((x, y) :: r.1, .right :: r.2)
    else
      let r := ferrersTrace F X x (y - 1)
      ((x, y) :: r.1, .down :: r.2)
  else if hx : x < X then
    let r := ferrersTrace F X (x + 1) 0
    ((x, 0) :: r.1, .right :: r.2)
  else
    ([(x, 0)], [])
termination_by (max X (F.rowLen 0) - x) + y
decreasing_by
  · have : F.rowLen (y - 1) ≤ F.rowLen 0 := F.rowLen_anti 0 (y - 1) (Nat.zero_le _)
    omega
  · omega
  · omega

private def IsBoundaryPointIn (F : YoungDiagram) (X x y : ℕ) : Prop :=
  x ≤ X ∧ F.rowLen y ≤ x ∧ (0 < y → x ≤ F.rowLen (y - 1)) ∧ (y = 0 → F.rowLen 0 ≤ x)

private lemma isBoundaryPointIn_start {F : YoungDiagram} {X Y : ℕ}
    (hY : F.colLen 0 ≤ Y) : IsBoundaryPointIn F X 0 Y := by
  refine ⟨Nat.zero_le _, ?_, fun _ ↦ Nat.zero_le _, fun hY0 ↦ ?_⟩
  · rw [F.rowLen_eq_zero_iff.mpr hY]
  · rw [F.rowLen_eq_zero_iff.mpr (by omega)]

private lemma isBoundaryPointIn_step_right {F : YoungDiagram} {X x y : ℕ} (hX : F.rowLen 0 ≤ X)
    (hxy : IsBoundaryPointIn F X x y) (hy : 0 < y) (hx : x < F.rowLen (y - 1)) :
    IsBoundaryPointIn F X (x + 1) y := by
  have hle : F.rowLen (y - 1) ≤ F.rowLen 0 := F.rowLen_anti 0 (y - 1) (Nat.zero_le _)
  exact ⟨by omega, by have := hxy.2.1; omega, fun _ ↦ hx, fun h ↦ by omega⟩

private lemma isBoundaryPointIn_step_down {F : YoungDiagram} {X x y : ℕ}
    (hxy : IsBoundaryPointIn F X x y) (hy : 0 < y) (hx : ¬ x < F.rowLen (y - 1)) :
    IsBoundaryPointIn F X x (y - 1) := by
  have hxeq : x = F.rowLen (y - 1) := by have := hxy.2.2.1 hy; omega
  refine ⟨hxy.1, by omega, fun hy1 ↦ ?_, fun hy1 ↦ ?_⟩
  · rw [hxeq]; exact F.rowLen_anti (y - 2) (y - 1) (by omega)
  · rw [hxeq, show y - 1 = 0 from hy1]

private lemma isBoundaryPointIn_step_base {F : YoungDiagram} {X x : ℕ}
    (hxy : IsBoundaryPointIn F X x 0) (hx : x < X) : IsBoundaryPointIn F X (x + 1) 0 :=
  ⟨hx, by have := hxy.2.2.2 rfl; omega, fun h ↦ by omega, fun _ ↦ by
    have := hxy.2.2.2 rfl; omega⟩

private lemma ferrersTrace_length (F : YoungDiagram) (X : ℕ) (hX : F.rowLen 0 ≤ X) :
    ∀ n x y, (X - x) + y = n → IsBoundaryPointIn F X x y →
      (ferrersTrace F X x y).1.length = n + 1 ∧ (ferrersTrace F X x y).2.length = n := by
  intro n; induction n with
  | zero =>
    intro x y hn hxy
    have hxeq : x = X := by have := hxy.1; omega
    have hy0 : y = 0 := by omega
    subst hxeq; subst hy0
    rw [ferrersTrace]; simp only [lt_self_iff_false, ↓reduceDIte]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro x y hn hxy
    by_cases hy : 0 < y
    · by_cases hx : x < F.rowLen (y - 1)
      · have hnext := isBoundaryPointIn_step_right hX hxy hy hx
        obtain ⟨h1, h2⟩ := ih (x + 1) y (by have := hnext.1; omega) hnext
        rw [ferrersTrace]; simp [hy, hx, h1, h2]
      · have hnext := isBoundaryPointIn_step_down hxy hy hx
        obtain ⟨h1, h2⟩ := ih x (y - 1) (by have := hxy.1; omega) hnext
        rw [ferrersTrace]; simp [hy, hx, h1, h2]
    · have hy0 : y = 0 := by omega
      subst hy0
      have hxX : x < X := by omega
      have hnext := isBoundaryPointIn_step_base hxy hxX
      obtain ⟨h1, h2⟩ := ih (x + 1) 0 (by omega) hnext
      rw [ferrersTrace]; simp [hxX, h1, h2]

private lemma getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {k : ℕ} (h1 : k < l₁.length) (h2 : k < l₂.length) : l₁[k]'h1 = l₂[k]'h2 := by
  subst h; rfl

private lemma ferrersTrace_spec (F : YoungDiagram) (X : ℕ) (hX : F.rowLen 0 ≤ X) :
    ∀ n x y (hn : (X - x) + y = n) (hxy : IsBoundaryPointIn F X x y),
      (ferrersTrace F X x y).1.length = n + 1 ∧
      (ferrersTrace F X x y).2.length = n ∧
      (ferrersTrace F X x y).2.count .down = y ∧
      (ferrersTrace F X x y).2.count .right = X - x ∧
      (∀ (a b : ℕ), (a, b) ∈ (ferrersTrace F X x y).1 ↔
        b ≤ y ∧ x ≤ a ∧ IsBoundaryPointIn F X a b) ∧
      (∀ (a b : ℕ), b ≤ y → x ≤ a → IsBoundaryPointIn F X a b →
        ∃ h : (a - x) + (y - b) < (ferrersTrace F X x y).1.length,
          (ferrersTrace F X x y).1[(a - x) + (y - b)] = (a, b)) ∧
      (∀ (i : ℕ) (hi : i < n + 1),
        let p := (ferrersTrace F X x y).1[i]'(by
          have := ferrersTrace_length F X hX n x y hn hxy; omega)
        (p.1 - x) + (y - p.2) = i) ∧
      (∀ (i : ℕ) (hi : i < n),
        let p := (ferrersTrace F X x y).1[i]'(by
          have := ferrersTrace_length F X hX n x y hn hxy; omega)
        let q := (ferrersTrace F X x y).1[i + 1]'(by
          have := ferrersTrace_length F X hX n x y hn hxy; omega)
        let s := (ferrersTrace F X x y).2[i]'(by
          have := ferrersTrace_length F X hX n x y hn hxy; omega)
        (s = .right ↔ (0 < p.2 ∧ p.1 < F.rowLen (p.2 - 1)) ∨ (p.2 = 0 ∧ p.1 < X)) ∧
        (s = .down ↔ 0 < p.2 ∧ F.rowLen (p.2 - 1) ≤ p.1) ∧
        (s = .right → q = (p.1 + 1, p.2) ∧ p.2 = F.colLen p.1) ∧
        (s = .down → q = (p.1, p.2 - 1) ∧ 0 < p.2 ∧ p.1 = F.rowLen (p.2 - 1))) := by
  intro n; induction n with
  | zero =>
    intro x y hn hxy
    have hxeq : x = X := by have := hxy.1; omega
    have hy0 : y = 0 := by omega
    subst hxeq; subst hy0
    have htr1 : (ferrersTrace F x x 0).1 = [(x, 0)] := by
      rw [ferrersTrace]; simp only [lt_self_iff_false, ↓reduceDIte]
    have htr2 : (ferrersTrace F x x 0).2 = [] := by
      rw [ferrersTrace]; simp only [lt_self_iff_false, ↓reduceDIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htr1]; rfl
    · rw [htr2]; rfl
    · rw [htr2]; rfl
    · rw [htr2]; simp
    · rw [htr1]; intro a b; simp only [List.mem_singleton, Prod.mk.injEq, IsBoundaryPointIn]
      exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl, le_rfl, hxy.2.1, fun h ↦ by omega,
          fun _ ↦ hxy.2.2.2 rfl⟩,
        fun ⟨hb0, hXa, haX, _⟩ ↦ ⟨by omega, by omega⟩⟩
    · rw [htr1]; intro a b hb ha hab
      have haeq : a = x := by have := hab.1; omega
      have hbeq : b = 0 := by omega
      subst haeq; subst hbeq; exact ⟨by simp, by simp⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      dsimp only
      rw [getElem_eq_of_eq htr1 _ (by simp)]
      simp
    · intro i hi; omega
  | succ n ih =>
    intro x y hn hxy
    by_cases hy : 0 < y
    · by_cases hx : x < F.rowLen (y - 1)
      · have hnext := isBoundaryPointIn_step_right hX hxy hy hx
        have hn' : (X - (x + 1)) + y = n := by have := hnext.1; omega
        obtain ⟨hl1, hl2, hcd, hcr, hmem, hget, hidx_eq, hstep⟩ := ih (x + 1) y hn' hnext
        have htr : ferrersTrace F X x y =
            ((x, y) :: (ferrersTrace F X (x + 1) y).1,
              .right :: (ferrersTrace F X (x + 1) y).2) := by
          rw [ferrersTrace]; simp [hy, hx]
        have htr1 : (ferrersTrace F X x y).1 = (x, y) :: (ferrersTrace F X (x + 1) y).1 :=
          congrArg Prod.fst htr
        have htr2 : (ferrersTrace F X x y).2 = .right :: (ferrersTrace F X (x + 1) y).2 :=
          congrArg Prod.snd htr
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htr1]; simp [hl1]
        · rw [htr2]; simp [hl2]
        · rw [htr2]; simp [hcd]
        · rw [htr2]; have hxX : x < X := hnext.1; simp [hcr]; omega
        · rw [htr1]; intro a b
          rw [List.mem_cons, Prod.mk.injEq, hmem a b]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨hby, hax1, hab⟩)
            · exact ⟨le_rfl, le_rfl, hxy⟩
            · exact ⟨hby, by omega, hab⟩
          · rintro ⟨hby, hxa, hab⟩
            by_cases hax : a = x
            · subst hax
              have hbeqy : b = y := by
                by_contra hne
                have hle : b ≤ y - 1 := by omega
                have hrow := F.rowLen_anti b (y - 1) hle
                have := hab.2.1; omega
              exact Or.inl ⟨rfl, hbeqy⟩
            · exact Or.inr ⟨hby, by omega, hab⟩
        · rw [htr1]; intro a b hby hxa hab
          by_cases hax : a = x
          · subst hax
            have hbeqy : b = y := by
              by_contra hne
              have hle : b ≤ y - 1 := by omega
              have hrow := F.rowLen_anti b (y - 1) hle
              have := hab.2.1; omega
            subst hbeqy; exact ⟨by simp, by simp⟩
          · obtain ⟨hidx, hval⟩ := hget a b hby (by omega) hab
            have heq : (a - x) + (y - b) = ((a - (x + 1)) + (y - b)) + 1 := by omega
            refine ⟨by simp only [List.length_cons]; omega, ?_⟩
            simp only [heq, List.getElem_cons_succ]
            exact hval
        · intro i hi
          dsimp only
          rw [getElem_eq_of_eq htr1 _ (by simp [hl1]; omega)]
          cases i with
          | zero => simp
          | succ j =>
            have hj := hidx_eq j (by omega)
            have hlenj : j < (ferrersTrace F X (x + 1) y).1.length := by omega
            have hmemj := (hmem _ _).mp
              (show (((ferrersTrace F X (x + 1) y).1[j]'hlenj).1,
                  ((ferrersTrace F X (x + 1) y).1[j]'hlenj).2) ∈
                  (ferrersTrace F X (x + 1) y).1 from List.getElem_mem hlenj)
            simp only [List.getElem_cons_succ]
            omega
        · intro i hi
          dsimp only
          rw [getElem_eq_of_eq htr1 _ (by simp [hl1]; omega),
            getElem_eq_of_eq htr1 _ (by simp [hl1]; omega),
            getElem_eq_of_eq htr2 _ (by simp [hl2]; omega)]
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            refine ⟨by simp [hy, hx], by simp [hx], fun _ ↦ ⟨?_, ?_⟩, fun h ↦ by cases h⟩
            · cases n with
              | zero => omega
              | succ m =>
                obtain ⟨_, hval⟩ := hget (x + 1) y le_rfl le_rfl hnext
                simpa using hval
            · symm; refine Nat.eq_of_le_of_lt_succ ?_ ?_
              · have : y - 1 < F.colLen x := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hx)
                omega
              · by_contra hlt; push Not at hlt
                have hmemF : (y, x) ∈ F := mem_iff_lt_colLen.mpr (by omega)
                have := mem_iff_lt_rowLen.mp hmemF; have := hxy.2.1; omega
          | succ j =>
            simpa only [List.getElem_cons_succ] using hstep j (by omega)
      · have hnext := isBoundaryPointIn_step_down hxy hy hx
        have hn' : (X - x) + (y - 1) = n := by have := hxy.1; omega
        obtain ⟨hl1, hl2, hcd, hcr, hmem, hget, hidx_eq, hstep⟩ := ih x (y - 1) hn' hnext
        have htr : ferrersTrace F X x y =
            ((x, y) :: (ferrersTrace F X x (y - 1)).1,
              .down :: (ferrersTrace F X x (y - 1)).2) := by
          rw [ferrersTrace]; simp [hy, hx]
        have htr1 : (ferrersTrace F X x y).1 = (x, y) :: (ferrersTrace F X x (y - 1)).1 :=
          congrArg Prod.fst htr
        have htr2 : (ferrersTrace F X x y).2 = .down :: (ferrersTrace F X x (y - 1)).2 :=
          congrArg Prod.snd htr
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htr1]; simp [hl1]
        · rw [htr2]; simp [hl2]
        · rw [htr2]; simp [hcd]; omega
        · rw [htr2]; simp [hcr]
        · rw [htr1]; intro a b
          rw [List.mem_cons, Prod.mk.injEq, hmem a b]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨hby1, hxa, hab⟩)
            · exact ⟨le_rfl, le_rfl, hxy⟩
            · exact ⟨by omega, hxa, hab⟩
          · rintro ⟨hby, hxa, hab⟩
            by_cases hbeqy : b = y
            · subst hbeqy
              have hax : a = x := by have := hxy.2.2.1 hy; have := hab.2.2.1 hy; omega
              exact Or.inl ⟨hax, rfl⟩
            · exact Or.inr ⟨by omega, hxa, hab⟩
        · rw [htr1]; intro a b hby hxa hab
          by_cases hbeqy : b = y
          · subst hbeqy
            have hax : a = x := by have := hxy.2.2.1 hy; have := hab.2.2.1 hy; omega
            subst hax; exact ⟨by simp, by simp⟩
          · obtain ⟨hidx, hval⟩ := hget a b (by omega) hxa hab
            have heq : (a - x) + (y - b) = ((a - x) + ((y - 1) - b)) + 1 := by omega
            refine ⟨by simp only [List.length_cons]; omega, ?_⟩
            simp only [heq, List.getElem_cons_succ]
            exact hval
        · intro i hi
          dsimp only
          rw [getElem_eq_of_eq htr1 _ (by simp [hl1]; omega)]
          cases i with
          | zero => simp
          | succ j =>
            have hj := hidx_eq j (by omega)
            have hlenj : j < (ferrersTrace F X x (y - 1)).1.length := by omega
            have hmemj := (hmem _ _).mp
              (show (((ferrersTrace F X x (y - 1)).1[j]'hlenj).1,
                  ((ferrersTrace F X x (y - 1)).1[j]'hlenj).2) ∈
                  (ferrersTrace F X x (y - 1)).1 from List.getElem_mem hlenj)
            simp only [List.getElem_cons_succ]
            omega
        · intro i hi
          dsimp only
          rw [getElem_eq_of_eq htr1 _ (by simp [hl1]; omega),
            getElem_eq_of_eq htr1 _ (by simp [hl1]; omega),
            getElem_eq_of_eq htr2 _ (by simp [hl2]; omega)]
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hle_row : F.rowLen (y - 1) ≤ x := Nat.not_lt.mp hx
            have hy_ne : y ≠ 0 := Nat.ne_of_gt hy
            refine ⟨by simp [hy, hle_row, hy_ne], by simp [hy, hle_row],
              (fun h ↦ by cases h), fun _ ↦ ⟨?_, hy, ?_⟩⟩
            · obtain ⟨_, hval⟩ := hget x (y - 1) le_rfl le_rfl hnext
              simpa using hval
            · have := hxy.2.2.1 hy; omega
          | succ j =>
            simpa only [List.getElem_cons_succ] using hstep j (by omega)
    · have hy0 : y = 0 := by omega
      subst hy0
      have hxX : x < X := by omega
      have hnext := isBoundaryPointIn_step_base hxy hxX
      have hn' : (X - (x + 1)) + 0 = n := by omega
      obtain ⟨hl1, hl2, hcd, hcr, hmem, hget, hidx_eq, hstep⟩ := ih (x + 1) 0 hn' hnext
      have htr : ferrersTrace F X x 0 =
          ((x, 0) :: (ferrersTrace F X (x + 1) 0).1,
            .right :: (ferrersTrace F X (x + 1) 0).2) := by
        rw [ferrersTrace]; simp [hxX]
      have htr1 : (ferrersTrace F X x 0).1 = (x, 0) :: (ferrersTrace F X (x + 1) 0).1 :=
        congrArg Prod.fst htr
      have htr2 : (ferrersTrace F X x 0).2 = .right :: (ferrersTrace F X (x + 1) 0).2 :=
        congrArg Prod.snd htr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htr1]; simp [hl1]
      · rw [htr2]; simp [hl2]
      · rw [htr2]; simp [hcd]
      · rw [htr2]; simp [hcr]; omega
      · rw [htr1]; intro a b
        rw [List.mem_cons, Prod.mk.injEq, hmem a b]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨hb0, hax1, hab⟩)
          · exact ⟨le_rfl, le_rfl, hxy⟩
          · exact ⟨hb0, by omega, hab⟩
        · rintro ⟨hb0, hxa, hab⟩
          have hb : b = 0 := by omega
          subst hb
          by_cases hax : a = x
          · exact Or.inl ⟨hax, rfl⟩
          · exact Or.inr ⟨le_rfl, by omega, hab⟩
      · rw [htr1]; intro a b hb0 hxa hab
        have hb : b = 0 := by omega
        subst hb
        by_cases hax : a = x
        · subst hax; exact ⟨by simp, by simp⟩
        · obtain ⟨hidx, hval⟩ := hget a 0 le_rfl (by omega) hab
          have heq : (a - x) + (0 - 0) = ((a - (x + 1)) + (0 - 0)) + 1 := by omega
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          simp only [heq, List.getElem_cons_succ]
          exact hval
      · intro i hi
        dsimp only
        rw [getElem_eq_of_eq htr1 _ (by simp [hl1]; omega)]
        cases i with
        | zero => simp
        | succ j =>
          have hj := hidx_eq j (by omega)
          have hlenj : j < (ferrersTrace F X (x + 1) 0).1.length := by omega
          have hmemj := (hmem _ _).mp
            (show (((ferrersTrace F X (x + 1) 0).1[j]'hlenj).1,
                ((ferrersTrace F X (x + 1) 0).1[j]'hlenj).2) ∈
                (ferrersTrace F X (x + 1) 0).1 from List.getElem_mem hlenj)
          simp only [List.getElem_cons_succ]
          omega
      · intro i hi
        dsimp only
        rw [getElem_eq_of_eq htr1 _ (by simp [hl1]; omega),
          getElem_eq_of_eq htr1 _ (by simp [hl1]; omega),
          getElem_eq_of_eq htr2 _ (by simp [hl2]; omega)]
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨by simp [hxX], by simp, fun _ ↦ ⟨?_, ?_⟩, fun h ↦ by cases h⟩
          · obtain ⟨_, hval⟩ := hget (x + 1) 0 le_rfl le_rfl hnext
            simpa using hval
          · symm; rw [← Nat.le_zero]; by_contra hpos
            have hmemF : (0, x) ∈ F := mem_iff_lt_colLen.mpr (by omega)
            have := mem_iff_lt_rowLen.mp hmemF; have := hxy.2.1; omega
        | succ j =>
          simpa only [List.getElem_cons_succ] using hstep j (by omega)

/-- Boundary lattice points along the south-east border of a Ferrers shape `F`, traced from
`(0, F.colLen 0)` to `(F.rowLen 0, 0)`. -/
def ferrersBoundaryCorners (F : YoungDiagram) : List (ℕ × ℕ) :=
  (ferrersTrace F (F.rowLen 0) 0 (F.colLen 0)).1

/-- The `down`/`right` boundary word tracing the south-east border of a Ferrers shape `F` from
`(0, F.colLen 0)` to `(F.rowLen 0, 0)`. -/
def ferrersWord (F : YoungDiagram) : List FerrersStep :=
  (ferrersTrace F (F.rowLen 0) 0 (F.colLen 0)).2

/-- Boundary corners of the empty Ferrers shape `⊥`. -/
@[simp]
theorem ferrersBoundaryCorners_bot : ferrersBoundaryCorners ⊥ = [(0, 0)] := by
  rw [ferrersBoundaryCorners, ferrersTrace]
  simp [rowLen_bot, colLen_bot]

/-- Boundary word of the empty Ferrers shape `⊥`. -/
@[simp]
theorem ferrersWord_bot : ferrersWord ⊥ = [] := by
  rw [ferrersWord, ferrersTrace]
  simp [rowLen_bot, colLen_bot]

/-- Number of lattice corners on the boundary of `F`. -/
@[simp]
theorem length_ferrersBoundaryCorners (F : YoungDiagram) :
    (ferrersBoundaryCorners F).length = F.colLen 0 + F.rowLen 0 + 1 := by
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).1
  simpa [ferrersBoundaryCorners] using h

/-- Length of the `down`/`right` boundary word of `F`. -/
@[simp]
theorem length_ferrersWord (F : YoungDiagram) :
    (ferrersWord F).length = F.colLen 0 + F.rowLen 0 := by
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.1
  simpa [ferrersWord] using h

/-- Number of `down` steps in `ferrersWord F`. -/
@[simp]
theorem count_down_ferrersWord (F : YoungDiagram) : (ferrersWord F).count .down = F.colLen 0 := by
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.2.1
  simpa [ferrersWord] using h

/-- Number of `right` steps in `ferrersWord F`. -/
@[simp]
theorem count_right_ferrersWord (F : YoungDiagram) :
    (ferrersWord F).count .right = F.rowLen 0 := by
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.2.2.1
  simpa [ferrersWord] using h

/-- Characterization of lattice points belonging to `ferrersBoundaryCorners F`. -/
theorem mem_ferrersBoundaryCorners_iff (F : YoungDiagram) (p : ℕ × ℕ) :
    p ∈ ferrersBoundaryCorners F ↔
      p.2 ≤ F.colLen 0 ∧ p.1 ≤ F.rowLen 0 ∧ F.rowLen p.2 ≤ p.1 ∧
        (0 < p.2 → p.1 ≤ F.rowLen (p.2 - 1)) := by
  rcases p with ⟨a, b⟩
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.2.2.2.1 a b
  rw [ferrersBoundaryCorners, h]
  simp only [IsBoundaryPointIn, Nat.zero_le, true_and]
  constructor
  · rintro ⟨hb, haX, hrow, hprev, _⟩
    exact ⟨hb, haX, hrow, hprev⟩
  · rintro ⟨hb, haX, hrow, hprev⟩
    exact ⟨hb, haX, hrow, hprev, fun hb0 ↦ hb0 ▸ hrow⟩

/-- The initial corner of `ferrersBoundaryCorners F` is `(0, F.colLen 0)`. -/
@[simp]
theorem ferrersBoundaryCorners_getElem_zero (F : YoungDiagram) :
    (ferrersBoundaryCorners F)[0]'(by rw [length_ferrersBoundaryCorners]; omega) =
      (0, F.colLen 0) := by
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.2.2.2.2.1 0 (F.colLen 0) le_rfl le_rfl
    (isBoundaryPointIn_start le_rfl)
  obtain ⟨_, hval⟩ := h
  simpa [ferrersBoundaryCorners] using hval

/-- The final corner of `ferrersBoundaryCorners F` is `(F.rowLen 0, 0)`. -/
theorem ferrersBoundaryCorners_getElem_last (F : YoungDiagram) :
    (ferrersBoundaryCorners F)[(ferrersWord F).length]'(by
      rw [length_ferrersBoundaryCorners, length_ferrersWord]; omega) = (F.rowLen 0, 0) := by
  have hlast : IsBoundaryPointIn F (F.rowLen 0) (F.rowLen 0) 0 :=
    ⟨le_rfl, le_rfl, fun h ↦ by omega, fun _ ↦ le_rfl⟩
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.2.2.2.2.1 (F.rowLen 0) 0
    (Nat.zero_le _) (Nat.zero_le _) hlast
  obtain ⟨_, hval⟩ := h
  simpa [ferrersBoundaryCorners, length_ferrersWord, Nat.add_comm] using hval

/-- Any point `p ∈ ferrersBoundaryCorners F` occurs at index `p.1 + (F.colLen 0 - p.2)`. -/
theorem ferrersBoundaryCorners_getElem_of_mem {F : YoungDiagram} {p : ℕ × ℕ}
    (hp : p ∈ ferrersBoundaryCorners F) :
    ∃ h : p.1 + (F.colLen 0 - p.2) < (ferrersBoundaryCorners F).length,
      (ferrersBoundaryCorners F)[p.1 + (F.colLen 0 - p.2)] = p := by
  rcases p with ⟨a, b⟩
  rw [mem_ferrersBoundaryCorners_iff] at hp
  have hab : IsBoundaryPointIn F (F.rowLen 0) a b :=
    ⟨hp.2.1, hp.2.2.1, hp.2.2.2, fun hb0 ↦ hb0 ▸ hp.2.2.1⟩
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.2.2.2.2.1 a b hp.1 (Nat.zero_le _) hab
  simpa [ferrersBoundaryCorners] using h

/-- Every rectangle `[0, x) × [0, y)` rooted at a boundary corner `(x, y)` lies inside `F`. -/
theorem mem_of_mem_ferrersBoundaryCorners {F : YoungDiagram} {x y x' y' : ℕ}
    (hxy : (x, y) ∈ ferrersBoundaryCorners F) (hx' : x' < x) (hy' : y' < y) :
    (y', x') ∈ F := by
  rw [mem_ferrersBoundaryCorners_iff] at hxy
  have hle : y' ≤ y - 1 := by omega
  have hrow : F.rowLen (y - 1) ≤ F.rowLen y' := F.rowLen_anti y' (y - 1) hle
  exact mem_iff_lt_rowLen.mpr (lt_of_lt_of_le (lt_of_lt_of_le hx' (hxy.2.2.2 (by omega))) hrow)

/-- Every cell `(y, x) ∈ F` lies strictly south-west of the boundary corner
`(F.rowLen y, y + 1)`. -/
theorem exists_ferrersBoundaryCorner_gt_of_mem {F : YoungDiagram} {x y : ℕ} (h : (y, x) ∈ F) :
    (F.rowLen y, y + 1) ∈ ferrersBoundaryCorners F ∧ x < F.rowLen y ∧ y < y + 1 := by
  have hy0 : y < F.colLen 0 := lt_colLen_zero_of_mem h
  have hmem : (F.rowLen y, y + 1) ∈ ferrersBoundaryCorners F := by
    rw [mem_ferrersBoundaryCorners_iff]
    exact ⟨hy0, F.rowLen_anti 0 y (Nat.zero_le _), F.rowLen_anti y (y + 1) (Nat.le_succ y),
      fun _ ↦ le_rfl⟩
  exact ⟨hmem, mem_iff_lt_rowLen.mp h, Nat.lt_succ_self y⟩

/-- Characterization of a `.right` step along `ferrersWord F`. -/
theorem ferrersStep_right {F : YoungDiagram} (i : Fin (ferrersWord F).length)
    (hstep : (ferrersWord F)[i] = .right) :
    let p := (ferrersBoundaryCorners F)[i.val]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))
    (ferrersBoundaryCorners F)[i.val + 1]'(Nat.succ_lt_succ i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord])) = (p.1 + 1, p.2) ∧
      p.2 = F.colLen p.1 := by
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.2.2.2.2.2.2 i.val
    (by rw [← length_ferrersWord F]; exact i.isLt)
  exact h.2.2.1 hstep

/-- Characterization of a `.down` step along `ferrersWord F`. -/
theorem ferrersStep_down {F : YoungDiagram} (i : Fin (ferrersWord F).length)
    (hstep : (ferrersWord F)[i] = .down) :
    let p := (ferrersBoundaryCorners F)[i.val]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))
    (ferrersBoundaryCorners F)[i.val + 1]'(Nat.succ_lt_succ i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord])) = (p.1, p.2 - 1) ∧
      0 < p.2 ∧ p.1 = F.rowLen (p.2 - 1) := by
  have h := (ferrersTrace_spec F (F.rowLen 0) le_rfl (F.colLen 0 + F.rowLen 0) 0 (F.colLen 0)
    (by omega) (isBoundaryPointIn_start le_rfl)).2.2.2.2.2.2.2 i.val
    (by rw [← length_ferrersWord F]; exact i.isLt)
  exact h.2.2.2 hstep

end FerrersBoundary

section FerrersGrowthBijection

/-- Normalized `01`-filling of a Ferrers shape `F`: entries take values in `{0, 1}`, are `0`
outside `F`, and only take value `1` inside `F`. -/
def IsFerrersFilling (F : YoungDiagram) (M : ℕ → ℕ → ℕ) : Prop :=
  (∀ x y, M x y ≤ 1) ∧ (∀ x y, M x y = 1 → (y, x) ∈ F) ∧ (∀ x y, (y, x) ∉ F → M x y = 0)

/-- Explicit formula for `YoungDiagram.IsFerrersFilling`. -/
theorem isFerrersFilling_def (F : YoungDiagram) (M : ℕ → ℕ → ℕ) :
    IsFerrersFilling F M =
      ((∀ x y, M x y ≤ 1) ∧ (∀ x y, M x y = 1 → (y, x) ∈ F) ∧
        (∀ x y, (y, x) ∉ F → M x y = 0)) := by rfl

/-- Characterization of `YoungDiagram.IsFerrersFilling`. -/
@[simp]
theorem isFerrersFilling_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ} :
    IsFerrersFilling F M ↔
      (∀ x y, M x y ≤ 1) ∧ (∀ x y, M x y = 1 → (y, x) ∈ F) ∧ (∀ x y, (y, x) ∉ F → M x y = 0) :=
  Iff.rfl

/-- Bound on entries of a Ferrers filling. -/
theorem IsFerrersFilling.le_one {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : IsFerrersFilling F M) (x y : ℕ) : M x y ≤ 1 := hM.1 x y

/-- Any `1`-entry of a Ferrers filling lies in `F`. -/
theorem IsFerrersFilling.mem_of_eq_one {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : IsFerrersFilling F M) {x y : ℕ} (h : M x y = 1) : (y, x) ∈ F := hM.2.1 x y h

/-- Any cell outside `F` has value `0` in a Ferrers filling. -/
theorem IsFerrersFilling.eq_zero_of_notMem {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : IsFerrersFilling F M) {x y : ℕ} (h : (y, x) ∉ F) : M x y = 0 := hM.2.2 x y h

/-- Young diagrams along the boundary of `F` induced by the rectangular growth diagram of `M`. -/
noncomputable def ferrersGrowthBoundary (F : YoungDiagram) (M : ℕ → ℕ → ℕ)
    (i : Fin ((ferrersWord F).length + 1)) : YoungDiagram :=
  let p := (ferrersBoundaryCorners F)[i.val]'(i.isLt.trans_eq
    (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))
  rectGrowth M p.1 p.2

/-- Explicit formula for `YoungDiagram.ferrersGrowthBoundary`. -/
theorem ferrersGrowthBoundary_def (F : YoungDiagram) (M : ℕ → ℕ → ℕ) :
    ferrersGrowthBoundary F M = fun i ↦
      let p := (ferrersBoundaryCorners F)[i.val]'(i.isLt.trans_eq
        (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))
      rectGrowth M p.1 p.2 := by rfl

/-- Evaluation of `YoungDiagram.ferrersGrowthBoundary` at a boundary index `i`. -/
theorem ferrersGrowthBoundary_apply (F : YoungDiagram) (M : ℕ → ℕ → ℕ)
    (i : Fin ((ferrersWord F).length + 1)) :
    ferrersGrowthBoundary F M i =
      rectGrowth M
        ((ferrersBoundaryCorners F)[i.val]'(i.isLt.trans_eq
          (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))).1
        ((ferrersBoundaryCorners F)[i.val]'(i.isLt.trans_eq
          (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))).2 := by rfl

/-- The initial boundary corner of `YoungDiagram.ferrersGrowthBoundary` is `⊥`. -/
@[simp]
theorem ferrersGrowthBoundary_zero (F : YoungDiagram) (M : ℕ → ℕ → ℕ) :
    ferrersGrowthBoundary F M 0 = ⊥ := by
  simp [ferrersGrowthBoundary_apply]

/-- The terminal boundary corner of `YoungDiagram.ferrersGrowthBoundary` is `⊥`. -/
theorem ferrersGrowthBoundary_last (F : YoungDiagram) (M : ℕ → ℕ → ℕ) :
    ferrersGrowthBoundary F M (Fin.last (ferrersWord F).length) = ⊥ := by
  rw [ferrersGrowthBoundary_apply]
  have h : (ferrersBoundaryCorners F)[(Fin.last (ferrersWord F).length).val]'(
      (Fin.last _).isLt.trans_eq (by rw [length_ferrersBoundaryCorners, length_ferrersWord])) =
      (F.rowLen 0, 0) := by
    simpa using ferrersBoundaryCorners_getElem_last F
  rw [h, rectGrowth_zero_right]

/-- Validity predicate for a sequence of Young diagrams along a Ferrers `down`/`right` boundary
word `w`. -/
def IsFerrersGrowthSeq (w : List FerrersStep) (lam : Fin (w.length + 1) → YoungDiagram) : Prop :=
  lam 0 = ⊥ ∧ lam (Fin.last w.length) = ⊥ ∧
    ∀ i : Fin w.length, match w[i] with
      | .right => (lam i.succ).InterlacedBy (lam i.castSucc)
      | .down => (lam i.castSucc).IsVerticalStrip (lam i.succ)

/-- Explicit formula for `YoungDiagram.IsFerrersGrowthSeq`. -/
theorem isFerrersGrowthSeq_def (w : List FerrersStep) (lam : Fin (w.length + 1) → YoungDiagram) :
    IsFerrersGrowthSeq w lam =
      (lam 0 = ⊥ ∧ lam (Fin.last w.length) = ⊥ ∧
        ∀ i : Fin w.length, match w[i] with
          | .right => (lam i.succ).InterlacedBy (lam i.castSucc)
          | .down => (lam i.castSucc).IsVerticalStrip (lam i.succ)) := by rfl

/-- Characterization of `YoungDiagram.IsFerrersGrowthSeq`. -/
@[simp]
theorem isFerrersGrowthSeq_iff {w : List FerrersStep}
    {lam : Fin (w.length + 1) → YoungDiagram} :
    IsFerrersGrowthSeq w lam ↔
      lam 0 = ⊥ ∧ lam (Fin.last w.length) = ⊥ ∧
        ∀ i : Fin w.length, match w[i] with
          | .right => (lam i.succ).InterlacedBy (lam i.castSucc)
          | .down => (lam i.castSucc).IsVerticalStrip (lam i.succ) := Iff.rfl

/-- The boundary growth sequence of any `01`-grid satisfies `IsFerrersGrowthSeq`. -/
theorem isFerrersGrowthSeq_ferrersGrowthBoundary {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) :
    IsFerrersGrowthSeq (ferrersWord F) (ferrersGrowthBoundary F M) := by
  refine ⟨ferrersGrowthBoundary_zero F M, ferrersGrowthBoundary_last F M, fun i ↦ ?_⟩
  cases hstep : (ferrersWord F)[i]
  · simp only
    have hd := ferrersStep_down i hstep
    dsimp only at hd
    rw [ferrersGrowthBoundary_apply, ferrersGrowthBoundary_apply]
    change (rectGrowth M _ _).IsVerticalStrip (rectGrowth M _ _)
    have h1 : (i.castSucc : Fin ((ferrersWord F).length + 1)).val = i.val := rfl
    have h2 : (i.succ : Fin ((ferrersWord F).length + 1)).val = i.val + 1 := rfl
    simp only [h1, h2, hd.1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd.2.1)
    rw [hk, Nat.succ_sub_one]
    exact isVerticalStrip_rectGrowth hM _ k
  · simp only
    have hr := ferrersStep_right i hstep
    dsimp only at hr
    rw [ferrersGrowthBoundary_apply, ferrersGrowthBoundary_apply]
    change (rectGrowth M _ _).InterlacedBy (rectGrowth M _ _)
    have h1 : (i.castSucc : Fin ((ferrersWord F).length + 1)).val = i.val := rfl
    have h2 : (i.succ : Fin ((ferrersWord F).length + 1)).val = i.val + 1 := rfl
    simp only [h1, h2, hr.1]
    exact interlacedBy_rectGrowth hM _ _

private lemma rectGrowth_congr_lt {M₁ M₂ : ℕ → ℕ → ℕ} {X Y : ℕ}
    (h : ∀ x < X, ∀ y < Y, M₁ x y = M₂ x y) :
    rectGrowth M₁ X Y = rectGrowth M₂ X Y := by
  induction Y generalizing X with
  | zero => simp
  | succ Y ihY =>
    induction X with
    | zero => simp
    | succ x ihX =>
      rw [rectGrowth_succ_succ, rectGrowth_succ_succ,
        ihY (fun a ha b hb ↦ h a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb)),
        ihY (fun a ha b hb ↦ h a ha b (Nat.lt_succ_of_lt hb)),
        ihX (fun a ha b hb ↦ h a (Nat.lt_succ_of_lt ha) b hb),
        h x (Nat.lt_succ_self x) Y (Nat.lt_succ_self Y)]

private def IsPaddedGrowthSeq (F : YoungDiagram) (X Y : ℕ) (hX : F.rowLen 0 ≤ X)
    (hY : F.colLen 0 ≤ Y) (lam : Fin (X + Y + 1) → YoungDiagram) : Prop :=
  lam 0 = ⊥ ∧ lam (Fin.last (X + Y)) = ⊥ ∧
    ∀ i : Fin (X + Y),
      let hi := (ferrersTrace_spec F X hX (X + Y) 0 Y (by omega)
        (isBoundaryPointIn_start hY)).2.1
      match (ferrersTrace F X 0 Y).2[i.val]'(i.isLt.trans_eq hi.symm) with
      | .right => (lam i.succ).InterlacedBy (lam i.castSucc)
      | .down => (lam i.castSucc).IsVerticalStrip (lam i.succ)

private noncomputable def paddedBoundaryIn (F : YoungDiagram) (X Y : ℕ) (hX : F.rowLen 0 ≤ X)
    (hY : F.colLen 0 ≤ Y) (M : ℕ → ℕ → ℕ) (i : Fin (X + Y + 1)) : YoungDiagram :=
  let hi := (ferrersTrace_spec F X hX (X + Y) 0 Y (by omega)
    (isBoundaryPointIn_start hY)).1
  let p := (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq hi.symm)
  rectGrowth M p.1 p.2

private lemma isPaddedGrowthSeq_paddedBoundaryIn {F : YoungDiagram} {X Y : ℕ}
    (hX : F.rowLen 0 ≤ X) (hY : F.colLen 0 ≤ Y) {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) :
    IsPaddedGrowthSeq F X Y hX hY (paddedBoundaryIn F X Y hX hY M) := by
  have hspec := ferrersTrace_spec F X hX (X + Y) 0 Y (by omega) (isBoundaryPointIn_start hY)
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · dsimp only [paddedBoundaryIn]
    obtain ⟨_, hget⟩ := hspec.2.2.2.2.2.1 0 Y le_rfl le_rfl (isBoundaryPointIn_start hY)
    have hz : ((0 : Fin (X + Y + 1)).val) = 0 := rfl
    simp only [hz]
    have h0 : ((ferrersTrace F X 0 Y).1[0]'(by omega)) = (0, Y) := by simpa using hget
    rw [h0, rectGrowth_zero_left]
  · dsimp only [paddedBoundaryIn]
    have hlast_bp : IsBoundaryPointIn F X X 0 :=
      ⟨le_rfl, hX, fun h ↦ by omega, fun _ ↦ hX⟩
    obtain ⟨_, hget⟩ := hspec.2.2.2.2.2.1 X 0 (Nat.zero_le _) (Nat.zero_le _) hlast_bp
    have hl : (Fin.last (X + Y)).val = X + Y := rfl
    simp only [hl]
    have hlast : ((ferrersTrace F X 0 Y).1[X + Y]'(by omega)) = (X, 0) := by
      simpa [Nat.sub_zero] using hget
    rw [hlast, rectGrowth_zero_right]
  · have hstep := hspec.2.2.2.2.2.2.2 i.val i.isLt
    dsimp only
    split
    · rename_i hs
      dsimp only [paddedBoundaryIn]
      obtain ⟨hq, _⟩ := hstep.2.2.1 hs
      have h1 : (i.castSucc : Fin (X + Y + 1)).val = i.val := rfl
      have h2 : (i.succ : Fin (X + Y + 1)).val = i.val + 1 := rfl
      simp only [h1, h2, hq]
      exact interlacedBy_rectGrowth hM _ _
    · rename_i hs
      dsimp only [paddedBoundaryIn]
      obtain ⟨hq, hypos, _⟩ := hstep.2.2.2 hs
      have h1 : (i.castSucc : Fin (X + Y + 1)).val = i.val := rfl
      have h2 : (i.succ : Fin (X + Y + 1)).val = i.val + 1 := rfl
      simp only [h1, h2, hq]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hypos)
      rw [hk, Nat.succ_sub_one]
      exact isVerticalStrip_rectGrowth hM _ k

private lemma isPaddedGrowthSeq_bot_eq_bot {X Y : ℕ} (hX : (⊥ : YoungDiagram).rowLen 0 ≤ X)
    (hY : (⊥ : YoungDiagram).colLen 0 ≤ Y) {lam : Fin (X + Y + 1) → YoungDiagram}
    (hlam : IsPaddedGrowthSeq ⊥ X Y hX hY lam) : lam = fun _ ↦ ⊥ := by
  have hspec := ferrersTrace_spec ⊥ X hX (X + Y) 0 Y (by omega) (isBoundaryPointIn_start hY)
  have hstep_eq : ∀ i : Fin (X + Y),
      (i.val < Y → (ferrersTrace ⊥ X 0 Y).2[i.val]'(i.isLt.trans_eq hspec.2.1.symm) = .down) ∧
      (Y ≤ i.val → (ferrersTrace ⊥ X 0 Y).2[i.val]'(i.isLt.trans_eq hspec.2.1.symm) = .right) := by
    intro i
    have hi_lt : i.val < (ferrersTrace ⊥ X 0 Y).1.length := by omega
    have hst := hspec.2.2.2.2.2.2.2 i.val i.isLt
    have hidx := hspec.2.2.2.2.2.2.1 i.val (by omega)
    dsimp only at hst hidx
    set p := (ferrersTrace ⊥ X 0 Y).1[i.val]'hi_lt
    have hbp := ((hspec.2.2.2.2.1 p.1 p.2).mp (List.getElem_mem hi_lt)).2.2
    have hmem_b := ((hspec.2.2.2.2.1 p.1 p.2).mp (List.getElem_mem hi_lt)).1
    have hp_or : p.1 = 0 ∨ p.2 = 0 := by
      by_cases hp2 : p.2 = 0
      · exact Or.inr hp2
      · have hle := hbp.2.2.1 (Nat.pos_of_ne_zero hp2)
        rw [rowLen_bot] at hle; exact Or.inl (Nat.le_zero.mp hle)
    constructor
    · intro hiY
      rcases hp_or with hp1 | hp2
      · have hp2_pos : 0 < p.2 := by omega
        exact hst.2.1.mpr ⟨hp2_pos, by rw [rowLen_bot]; exact hp1.ge⟩
      · omega
    · intro hYi
      rcases hp_or with hp1 | hp2
      · have : p.2 = 0 := by omega
        rw [this] at hidx
        exact hst.1.mpr (Or.inr ⟨this, by omega⟩)
      · exact hst.1.mpr (Or.inr ⟨hp2, by omega⟩)
  have hdown_le : ∀ k : ℕ, (hk : k ≤ Y) →
      lam ⟨k, by omega⟩ = ⊥ := by
    intro k hk; induction k with
    | zero => exact hlam.1
    | succ k ih =>
      have hk' : k < X + Y := by omega
      have hst := hlam.2.2 ⟨k, hk'⟩
      dsimp only at hst
      rw [(hstep_eq ⟨k, hk'⟩).1 hk] at hst
      have hle : lam ⟨k + 1, by omega⟩ ≤ lam ⟨k, by omega⟩ := hst.le
      rw [ih (Nat.le_of_succ_le hk)] at hle
      exact le_bot_iff.mp hle
  have hright_le : ∀ d : ℕ, d ≤ X →
      lam ⟨X + Y - d, by omega⟩ = ⊥ := by
    intro d hd; induction d with
    | zero =>
      have hlast : (⟨X + Y - 0, by omega⟩ : Fin (X + Y + 1)) = Fin.last (X + Y) := by ext; simp
      rw [hlast]; exact hlam.2.1
    | succ d ih =>
      have hidx_lt : X + Y - (d + 1) < X + Y := by omega
      have hst := hlam.2.2 ⟨X + Y - (d + 1), hidx_lt⟩
      dsimp only at hst
      have hY_le : Y ≤ X + Y - (d + 1) := by omega
      rw [(hstep_eq ⟨X + Y - (d + 1), hidx_lt⟩).2 hY_le] at hst
      have hle : lam ⟨X + Y - (d + 1), by omega⟩ ≤
          lam ⟨X + Y - (d + 1) + 1, by omega⟩ := hst.le
      have hsucc : (⟨X + Y - (d + 1) + 1, by omega⟩ : Fin (X + Y + 1)) =
          ⟨X + Y - d, by omega⟩ := by ext; dsimp only; omega
      rw [hsucc, ih (Nat.le_of_succ_le hd)] at hle
      exact le_bot_iff.mp hle
  funext i
  by_cases hiY : i.val ≤ Y
  · exact hdown_le i.val hiY
  · have heq : (⟨X + Y - (X + Y - i.val), by omega⟩ : Fin (X + Y + 1)) = i := by
      ext; dsimp only; have := i.isLt; omega
    rw [← heq]
    exact hright_le (X + Y - i.val) (by omega)

private lemma ferrersTrace_erase_corner {F : YoungDiagram} {c : ℕ × ℕ} (hc : F.IsCorner c)
    {X Y : ℕ} (hX : F.rowLen 0 ≤ X) (hY : F.colLen 0 ≤ Y) :
    let F' := F.erase c
    let k₀ := c.2 + (Y - (c.1 + 1))
    k₀ + 2 ≤ X + Y ∧
    (∀ i : Fin (X + Y + 1),
      let h1 := (ferrersTrace_spec F X hX (X + Y) 0 Y (by omega)
        (isBoundaryPointIn_start hY)).1
      let hX' : F'.rowLen 0 ≤ X := (rowLen_le_of_le (erase_le F c) 0).trans hX
      let hY' : F'.colLen 0 ≤ Y := (colLen_le_of_le (erase_le F c) 0).trans hY
      let h2 := (ferrersTrace_spec F' X hX' (X + Y) 0 Y (by omega)
        (isBoundaryPointIn_start hY')).1
      (i.val = k₀ →
        (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq h1.symm) = (c.2, c.1 + 1) ∧
        (ferrersTrace F' X 0 Y).1[i.val]'(i.isLt.trans_eq h2.symm) = (c.2, c.1 + 1)) ∧
      (i.val = k₀ + 1 →
        (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq h1.symm) = (c.2 + 1, c.1 + 1) ∧
        (ferrersTrace F' X 0 Y).1[i.val]'(i.isLt.trans_eq h2.symm) = (c.2, c.1)) ∧
      (i.val = k₀ + 2 →
        (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq h1.symm) = (c.2 + 1, c.1) ∧
        (ferrersTrace F' X 0 Y).1[i.val]'(i.isLt.trans_eq h2.symm) = (c.2 + 1, c.1)) ∧
      (i.val ≠ k₀ + 1 →
        (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq h1.symm) =
        (ferrersTrace F' X 0 Y).1[i.val]'(i.isLt.trans_eq h2.symm))) ∧
    (∀ i : Fin (X + Y),
      let h1 := (ferrersTrace_spec F X hX (X + Y) 0 Y (by omega)
        (isBoundaryPointIn_start hY)).2.1
      let hX' : F'.rowLen 0 ≤ X := (rowLen_le_of_le (erase_le F c) 0).trans hX
      let hY' : F'.colLen 0 ≤ Y := (colLen_le_of_le (erase_le F c) 0).trans hY
      let h2 := (ferrersTrace_spec F' X hX' (X + Y) 0 Y (by omega)
        (isBoundaryPointIn_start hY')).2.1
      (i.val = k₀ →
        (ferrersTrace F X 0 Y).2[i.val]'(i.isLt.trans_eq h1.symm) = .right ∧
        (ferrersTrace F' X 0 Y).2[i.val]'(i.isLt.trans_eq h2.symm) = .down) ∧
      (i.val = k₀ + 1 →
        (ferrersTrace F X 0 Y).2[i.val]'(i.isLt.trans_eq h1.symm) = .down ∧
        (ferrersTrace F' X 0 Y).2[i.val]'(i.isLt.trans_eq h2.symm) = .right) ∧
      (i.val ≠ k₀ → i.val ≠ k₀ + 1 →
        (ferrersTrace F X 0 Y).2[i.val]'(i.isLt.trans_eq h1.symm) =
        (ferrersTrace F' X 0 Y).2[i.val]'(i.isLt.trans_eq h2.symm))) := by
  intro F' k₀
  have hX' : F'.rowLen 0 ≤ X := (rowLen_le_of_le (erase_le F c) 0).trans hX
  have hY' : F'.colLen 0 ≤ Y := (colLen_le_of_le (erase_le F c) 0).trans hY
  have hy0 : c.1 < F.colLen 0 := hc.fst_lt_colLen_zero
  have hrow_c : F.rowLen c.1 = c.2 + 1 := hc.rowLen_eq_snd_add_one
  have hx0 : c.2 + 1 ≤ X := le_trans (hrow_c ▸ F.rowLen_anti 0 c.1 (Nat.zero_le _)) hX
  have hrow_above : F.rowLen (c.1 + 1) ≤ c.2 := by
    by_contra hlt; push Not at hlt
    exact hc.below_notMem (mem_iff_lt_rowLen.mpr hlt)
  have hrow_erase : ∀ r, F'.rowLen r = if c.1 = r then c.2 else F.rowLen r := fun r ↦ by
    rw [hc.rowLen_erase]
    split_ifs with hr <;> [rw [← hr, hrow_c, Nat.add_sub_cancel]; rfl]
  have hk_bound : k₀ + 2 ≤ X + Y := by omega
  have hspecF := ferrersTrace_spec F X hX (X + Y) 0 Y (by omega) (isBoundaryPointIn_start hY)
  have hspecF' := ferrersTrace_spec F' X hX' (X + Y) 0 Y (by omega)
    (isBoundaryPointIn_start hY')
  have hgetF : ∀ a b, b ≤ Y → IsBoundaryPointIn F X a b →
      ∃ h : a + (Y - b) < (ferrersTrace F X 0 Y).1.length,
        (ferrersTrace F X 0 Y).1[a + (Y - b)] = (a, b) := fun a b hb hab ↦ by
    simpa using hspecF.2.2.2.2.2.1 a b hb (Nat.zero_le _) hab
  have hgetF' : ∀ a b, b ≤ Y → IsBoundaryPointIn F' X a b →
      ∃ h : a + (Y - b) < (ferrersTrace F' X 0 Y).1.length,
        (ferrersTrace F' X 0 Y).1[a + (Y - b)] = (a, b) := fun a b hb hab ↦ by
    simpa using hspecF'.2.2.2.2.2.1 a b hb (Nat.zero_le _) hab
  have hbp_k0 : IsBoundaryPointIn F X c.2 (c.1 + 1) := by
    refine ⟨by omega, hrow_above, fun _ ↦ ?_, fun h ↦ by omega⟩
    rw [Nat.add_sub_cancel, hrow_c]; omega
  have hbp'_k0 : IsBoundaryPointIn F' X c.2 (c.1 + 1) := by
    refine ⟨by omega, ?_, fun _ ↦ ?_, fun h ↦ by omega⟩
    · rw [hrow_erase]; split_ifs with h <;> [omega; exact hrow_above]
    · rw [Nat.add_sub_cancel, hrow_erase]; simp
  have hbp_k1 : IsBoundaryPointIn F X (c.2 + 1) (c.1 + 1) := by
    refine ⟨hx0, le_trans hrow_above (Nat.le_succ _), fun _ ↦ ?_, fun h ↦ by omega⟩
    rw [Nat.add_sub_cancel, hrow_c]
  have hbp'_k1 : IsBoundaryPointIn F' X c.2 c.1 := by
    refine ⟨by omega, ?_, fun hc1 ↦ ?_, fun hc1 ↦ ?_⟩
    · rw [hrow_erase]; simp
    · rw [hrow_erase]; split_ifs with h
      · omega
      · exact calc
          c.2 ≤ c.2 + 1 := Nat.le_succ _
          _ = F.rowLen c.1 := hrow_c.symm
          _ ≤ F.rowLen (c.1 - 1) := F.rowLen_anti (c.1 - 1) c.1 (Nat.sub_le _ _)
    · rw [hrow_erase]; simp only [hc1, ↓reduceIte]; omega
  have hbp_k2 : IsBoundaryPointIn F X (c.2 + 1) c.1 := by
    refine ⟨hx0, hrow_c.le, fun hc1 ↦ ?_, fun hc1 ↦ ?_⟩
    · exact hrow_c ▸ F.rowLen_anti (c.1 - 1) c.1 (Nat.sub_le _ _)
    · rw [hc1] at hrow_c; omega
  have hbp'_k2 : IsBoundaryPointIn F' X (c.2 + 1) c.1 := by
    refine ⟨hx0, ?_, fun hc1 ↦ ?_, fun hc1 ↦ ?_⟩
    · rw [hrow_erase]; simp
    · rw [hrow_erase]; split_ifs with h <;> [omega; exact hrow_c ▸ F.rowLen_anti (c.1 - 1) c.1
        (Nat.sub_le _ _)]
    · rw [hrow_erase]; simp [hc1]
  have hcorners : ∀ i : Fin (X + Y + 1),
      (i.val = k₀ →
        (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq hspecF.1.symm) = (c.2, c.1 + 1) ∧
        (ferrersTrace F' X 0 Y).1[i.val]'(i.isLt.trans_eq hspecF'.1.symm) = (c.2, c.1 + 1)) ∧
      (i.val = k₀ + 1 →
        (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq hspecF.1.symm) = (c.2 + 1, c.1 + 1) ∧
        (ferrersTrace F' X 0 Y).1[i.val]'(i.isLt.trans_eq hspecF'.1.symm) = (c.2, c.1)) ∧
      (i.val = k₀ + 2 →
        (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq hspecF.1.symm) = (c.2 + 1, c.1) ∧
        (ferrersTrace F' X 0 Y).1[i.val]'(i.isLt.trans_eq hspecF'.1.symm) = (c.2 + 1, c.1)) ∧
      (i.val ≠ k₀ + 1 →
        (ferrersTrace F X 0 Y).1[i.val]'(i.isLt.trans_eq hspecF.1.symm) =
        (ferrersTrace F' X 0 Y).1[i.val]'(i.isLt.trans_eq hspecF'.1.symm)) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hik
      obtain ⟨_, hg1⟩ := hgetF c.2 (c.1 + 1) (by omega) hbp_k0
      obtain ⟨_, hg2⟩ := hgetF' c.2 (c.1 + 1) (by omega) hbp'_k0
      exact ⟨by simpa [hik] using hg1, by simpa [hik] using hg2⟩
    · intro hik
      obtain ⟨_, hg1⟩ := hgetF (c.2 + 1) (c.1 + 1) (by omega) hbp_k1
      obtain ⟨_, hg2⟩ := hgetF' c.2 c.1 (by omega) hbp'_k1
      have heq1 : c.2 + 1 + (Y - (c.1 + 1)) = k₀ + 1 := by omega
      have heq2 : c.2 + (Y - c.1) = k₀ + 1 := by omega
      exact ⟨by simpa [hik, heq1] using hg1, by simpa [hik, heq2] using hg2⟩
    · intro hik
      obtain ⟨_, hg1⟩ := hgetF (c.2 + 1) c.1 (by omega) hbp_k2
      obtain ⟨_, hg2⟩ := hgetF' (c.2 + 1) c.1 (by omega) hbp'_k2
      have heq : c.2 + 1 + (Y - c.1) = k₀ + 2 := by omega
      exact ⟨by simpa [hik, heq] using hg1, by simpa [hik, heq] using hg2⟩
    · intro hne
      have hiF : i.val < (ferrersTrace F X 0 Y).1.length := i.isLt.trans_eq hspecF.1.symm
      set p := (ferrersTrace F X 0 Y).1[i.val]'hiF
      have hp_mem := (hspecF.2.2.2.2.1 p.1 p.2).mp (List.getElem_mem hiF)
      have hp_idx := hspecF.2.2.2.2.2.2.1 i.val i.isLt
      dsimp only at hp_idx
      have hp_bp' : IsBoundaryPointIn F' X p.1 p.2 := by
        refine ⟨hp_mem.2.2.1, ?_, fun hp2 ↦ ?_, fun hp2 ↦ ?_⟩
        · rw [hrow_erase]; split_ifs with h
          · have hrowp := hp_mem.2.2.2.1; rw [← h, hrow_c] at hrowp; omega
          · exact hp_mem.2.2.2.1
        · rw [hrow_erase]; split_ifs with h
          · have hp2_eq : p.2 = c.1 + 1 := by omega
            have hle := hp_mem.2.2.2.2.1 hp2
            rw [hp2_eq, Nat.add_sub_cancel, hrow_c] at hle
            have hp1_ne : p.1 ≠ c.2 + 1 := by
              intro heq
              have hidx : p.1 - 0 + (Y - p.2) = i.val := hp_idx
              rw [heq, hp2_eq] at hidx
              dsimp only [k₀] at hne
              omega
            omega
          · exact hp_mem.2.2.2.2.1 hp2
        · rw [hrow_erase]; split_ifs with h
          · have hrowp := hp_mem.2.2.2.2.2 hp2; rw [← h, hrow_c] at hrowp; omega
          · exact hp_mem.2.2.2.2.2 hp2
      obtain ⟨_, hg2⟩ := hgetF' p.1 p.2 hp_mem.1 hp_bp'
      have heq : p.1 + (Y - p.2) = i.val := by simpa using hp_idx
      exact Eq.symm (by simpa [heq] using hg2)
  refine ⟨hk_bound, hcorners, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hik
    have hstF := hspecF.2.2.2.2.2.2.2 i.val i.isLt
    have hstF' := hspecF'.2.2.2.2.2.2.2 i.val i.isLt
    obtain ⟨hc1, hc2⟩ := (hcorners ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).1 hik
    dsimp only at hstF hstF'
    rw [hc1] at hstF; rw [hc2] at hstF'
    refine ⟨hstF.1.mpr (Or.inl ⟨Nat.succ_pos _, ?_⟩),
      hstF'.2.1.mpr ⟨Nat.succ_pos _, ?_⟩⟩
    · rw [Nat.add_sub_cancel, hrow_c]; omega
    · rw [Nat.add_sub_cancel, hrow_erase]; simp
  · intro hik
    have hstF := hspecF.2.2.2.2.2.2.2 i.val i.isLt
    have hstF' := hspecF'.2.2.2.2.2.2.2 i.val i.isLt
    obtain ⟨hc1, hc2⟩ := (hcorners ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).2.1 hik
    dsimp only at hstF hstF'
    rw [hc1] at hstF; rw [hc2] at hstF'
    refine ⟨hstF.2.1.mpr ⟨Nat.succ_pos _, ?_⟩, hstF'.1.mpr ?_⟩
    · rw [Nat.add_sub_cancel, hrow_c]
    · by_cases hc1z : c.1 = 0
      · exact Or.inr ⟨hc1z, by omega⟩
      · refine Or.inl ⟨Nat.pos_of_ne_zero hc1z, ?_⟩
        rw [hrow_erase]; split_ifs with h
        · omega
        · calc
            c.2 < c.2 + 1 := Nat.lt_succ_self _
            _ = F.rowLen c.1 := hrow_c.symm
            _ ≤ F.rowLen (c.1 - 1) := F.rowLen_anti (c.1 - 1) c.1 (Nat.sub_le _ _)
  · intro hne0 hne1
    have hstF := hspecF.2.2.2.2.2.2.2 i.val i.isLt
    have hstF' := hspecF'.2.2.2.2.2.2.2 i.val i.isLt
    have hc_eq := (hcorners ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).2.2.2 hne1
    dsimp only at hstF hstF' hc_eq
    set p := (ferrersTrace F X 0 Y).1[i.val]'((Nat.lt_succ_of_lt i.isLt).trans_eq hspecF.1.symm)
    rw [← hc_eq] at hstF'
    have hp_mem := (hspecF.2.2.2.2.1 p.1 p.2).mp (List.getElem_mem _)
    have hp_idx := hspecF.2.2.2.2.2.2.1 i.val (Nat.lt_succ_of_lt i.isLt)
    change p.1 - 0 + (Y - p.2) = i.val at hp_idx
    have hrow_eq : 0 < p.2 → F'.rowLen (p.2 - 1) = F.rowLen (p.2 - 1) ∨
        (p.2 = c.1 + 1 ∧ p.1 < c.2) := by
      intro hp2
      rw [hrow_erase]; split_ifs with h
      · have hp2_eq : p.2 = c.1 + 1 := by omega
        right; refine ⟨hp2_eq, ?_⟩
        have hle := hp_mem.2.2.2.2.1 hp2
        have hlt : p.1 ≤ c.2 + 1 := by rw [← h, hrow_c] at hle; exact hle
        have hne_c2 : p.1 ≠ c.2 := by
          intro heq; rw [heq, hp2_eq] at hp_idx; dsimp only [k₀] at hne0; omega
        have hne_c21 : p.1 ≠ c.2 + 1 := by
          intro heq; rw [heq, hp2_eq] at hp_idx; dsimp only [k₀] at hne1; omega
        omega
      · exact Or.inl rfl
    cases hsF : (ferrersTrace F X 0 Y).2[i.val]'(i.isLt.trans_eq hspecF.2.1.symm)
    · have hcnd := hstF.2.1.mp hsF
      refine Eq.symm (hstF'.2.1.mpr ⟨hcnd.1, ?_⟩)
      rcases hrow_eq hcnd.1 with heq | ⟨hp2_eq, hlt⟩
      · rw [heq]; exact hcnd.2
      · rw [hrow_erase, hp2_eq, Nat.add_sub_cancel]; simp only [↓reduceIte]
        have hcontra := hcnd.2
        rw [hp2_eq, Nat.add_sub_cancel, hrow_c] at hcontra
        omega
    · have hcnd := hstF.1.mp hsF
      refine Eq.symm (hstF'.1.mpr ?_)
      rcases hcnd with ⟨hp2, hlt⟩ | ⟨hp2, hlt⟩
      · refine Or.inl ⟨hp2, ?_⟩
        rcases hrow_eq hp2 with heq | ⟨hp2_eq, hlt2⟩
        · rw [heq]; exact hlt
        · rw [hrow_erase, hp2_eq, Nat.add_sub_cancel]; simp only [↓reduceIte]; exact hlt2
      · exact Or.inr ⟨hp2, hlt⟩

private lemma corners_erase_avoid_square {F : YoungDiagram} {c : ℕ × ℕ} (hc : F.IsCorner c)
    {X Y : ℕ} (hX : (F.erase c).rowLen 0 ≤ X) (hY : (F.erase c).colLen 0 ≤ Y)
    {p : ℕ × ℕ} (hp : p ∈ (ferrersTrace (F.erase c) X 0 Y).1) :
    p.1 ≤ c.2 ∨ p.2 ≤ c.1 := by
  have hspec := ferrersTrace_spec (F.erase c) X hX (X + Y) 0 Y (by omega)
    (isBoundaryPointIn_start hY)
  have hbp := ((hspec.2.2.2.2.1 p.1 p.2).mp hp).2.2
  by_cases hp2 : p.2 ≤ c.1
  · exact Or.inr hp2
  · left
    have hle : p.1 ≤ (F.erase c).rowLen (p.2 - 1) := hbp.2.2.1 (by omega)
    have hanti : (F.erase c).rowLen (p.2 - 1) ≤ (F.erase c).rowLen c.1 :=
      (F.erase c).rowLen_anti c.1 (p.2 - 1) (by omega)
    have hrow : (F.erase c).rowLen c.1 = c.2 := by
      rw [hc.rowLen_erase, hc.rowLen_eq_snd_add_one]; simp
    omega

private lemma paddedCornerStep_aux {F : YoungDiagram} {c : ℕ × ℕ} (hc : F.IsCorner c)
    {X Y : ℕ} (hX : F.rowLen 0 ≤ X) (hY : F.colLen 0 ≤ Y)
    {lam : Fin (X + Y + 1) → YoungDiagram} (hlam : IsPaddedGrowthSeq F X Y hX hY lam) :
    let htr := ferrersTrace_erase_corner hc hX hY
    let k₀ := c.2 + (Y - (c.1 + 1))
    let ik0 : Fin (X + Y + 1) := ⟨k₀, by have := htr.1; omega⟩
    let ik1 : Fin (X + Y + 1) := ⟨k₀ + 1, by have := htr.1; omega⟩
    let ik2 : Fin (X + Y + 1) := ⟨k₀ + 2, by have := htr.1; omega⟩
    (lam ik1).InterlacedBy (lam ik0) ∧ (lam ik1).IsVerticalStrip (lam ik2) := by
  have htr := ferrersTrace_erase_corner hc hX hY
  let k₀ := c.2 + (Y - (c.1 + 1))
  have hk : k₀ + 2 ≤ X + Y := htr.1
  constructor
  · have hst := hlam.2.2 ⟨k₀, by omega⟩
    dsimp only at hst
    rw [((htr.2.2 ⟨k₀, by omega⟩).1 rfl).1] at hst
    exact hst
  · have hst := hlam.2.2 ⟨k₀ + 1, by omega⟩
    dsimp only at hst
    rw [((htr.2.2 ⟨k₀ + 1, by omega⟩).2.1 rfl).1] at hst
    exact hst

private lemma isPaddedGrowthSeq_erase_corner {F : YoungDiagram} {c : ℕ × ℕ} (hc : F.IsCorner c)
    {X Y : ℕ} (hX : F.rowLen 0 ≤ X) (hY : F.colLen 0 ≤ Y)
    {lam : Fin (X + Y + 1) → YoungDiagram} (hlam : IsPaddedGrowthSeq F X Y hX hY lam)
    (hX' : (F.erase c).rowLen 0 ≤ X) (hY' : (F.erase c).colLen 0 ≤ Y) :
    let htr := ferrersTrace_erase_corner hc hX hY
    let k₀ := c.2 + (Y - (c.1 + 1))
    let ik0 : Fin (X + Y + 1) := ⟨k₀, by have := htr.1; omega⟩
    let ik1 : Fin (X + Y + 1) := ⟨k₀ + 1, by have := htr.1; omega⟩
    let ik2 : Fin (X + Y + 1) := ⟨k₀ + 2, by have := htr.1; omega⟩
    let hstep := paddedCornerStep_aux hc hX hY hlam
    let ρ := ((growthLocalEquiv (lam ik2) (lam ik0)).symm ⟨lam ik1, hstep.2, hstep.1⟩).val.1
    IsPaddedGrowthSeq (F.erase c) X Y hX' hY' (Function.update lam ik1 ρ) := by
  have htr := ferrersTrace_erase_corner hc hX hY
  let k₀ := c.2 + (Y - (c.1 + 1))
  have hk : k₀ + 2 ≤ X + Y := htr.1
  let ik0 : Fin (X + Y + 1) := ⟨k₀, by omega⟩
  let ik1 : Fin (X + Y + 1) := ⟨k₀ + 1, by omega⟩
  let ik2 : Fin (X + Y + 1) := ⟨k₀ + 2, by omega⟩
  have hstep := paddedCornerStep_aux hc hX hY hlam
  let back := (growthLocalEquiv (lam ik2) (lam ik0)).symm ⟨lam ik1, hstep.2, hstep.1⟩
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · have hne0 : (0 : Fin (X + Y + 1)) ≠ ik1 := by intro h; simp [ik1] at h
    rw [Function.update_of_ne hne0]; exact hlam.1
  · have hnel : Fin.last (X + Y) ≠ ik1 := by
      intro h; have := congrArg Fin.val h; dsimp [ik1] at this; omega
    rw [Function.update_of_ne hnel]; exact hlam.2.1
  · by_cases hi0 : i.val = k₀
    · have hi_eq1 : i.succ = ik1 := by ext; simp [ik1, hi0]
      have hi_eq0 : i.castSucc = ik0 := by ext; simp [ik0, hi0]
      rw [(htr.2.2 i).1 hi0 |>.2, hi_eq1, hi_eq0]
      rw [Function.update_self, Function.update_of_ne]
      · exact back.property.2.1
      · intro h; have := congrArg Fin.val h; dsimp [ik0, ik1] at this; omega
    · by_cases hi1 : i.val = k₀ + 1
      · have hi_eq2 : i.succ = ik2 := by ext; simp [ik2, hi1]
        have hi_eq1 : i.castSucc = ik1 := by ext; simp [ik1, hi1]
        rw [(htr.2.2 i).2.1 hi1 |>.2, hi_eq2, hi_eq1]
        rw [Function.update_self, Function.update_of_ne]
        · exact back.property.1
        · intro h; have := congrArg Fin.val h; dsimp [ik2, ik1] at this; omega
      · have hneq_cast : i.castSucc ≠ ik1 := by
          intro h; have := congrArg Fin.val h; dsimp [ik1] at this; omega
        have hneq_succ : i.succ ≠ ik1 := by
          intro h; have := congrArg Fin.val h; dsimp [ik1] at this; omega
        rw [← (htr.2.2 i).2.2 hi0 hi1]
        have hst := hlam.2.2 i
        rw [Function.update_of_ne hneq_succ, Function.update_of_ne hneq_cast]
        exact hst

private noncomputable def paddedInv :
    ∀ n (F : YoungDiagram) (X Y : ℕ), F.card = n → F.rowLen 0 ≤ X → F.colLen 0 ≤ Y →
      {lam : Fin (X + Y + 1) → YoungDiagram //
        ∃ (hX : F.rowLen 0 ≤ X) (hY : F.colLen 0 ≤ Y), IsPaddedGrowthSeq F X Y hX hY lam} →
      {M : ℕ → ℕ → ℕ // IsFerrersFilling F M}
  | 0, _, _, _, _, _, _, _ =>
    ⟨fun _ _ ↦ 0, fun _ _ ↦ Nat.zero_le _, fun _ _ h ↦ by contradiction, fun _ _ _ ↦ rfl⟩
  | n + 1, F, X, Y, hcard, hX, hY, ⟨lam, hlam_ex⟩ => by
    classical
    have hlam : IsPaddedGrowthSeq F X Y hX hY lam := by obtain ⟨_, _, h⟩ := hlam_ex; exact h
    let c := Classical.choose (exists_isCorner (by omega : 0 < F.card))
    have hc : F.IsCorner c := Classical.choose_spec (exists_isCorner (by omega : 0 < F.card))
    let F' := F.erase c
    have hcard' : F'.card = n := by
      have hce := hc.card_erase
      dsimp only [F']
      omega
    have hX' : F'.rowLen 0 ≤ X := (rowLen_le_of_le (erase_le F c) 0).trans hX
    have hY' : F'.colLen 0 ≤ Y := (colLen_le_of_le (erase_le F c) 0).trans hY
    have htr := ferrersTrace_erase_corner hc hX hY
    let k₀ := c.2 + (Y - (c.1 + 1))
    have hk : k₀ + 2 ≤ X + Y := htr.1
    let ik0 : Fin (X + Y + 1) := ⟨k₀, by omega⟩
    let ik1 : Fin (X + Y + 1) := ⟨k₀ + 1, by omega⟩
    let ik2 : Fin (X + Y + 1) := ⟨k₀ + 2, by omega⟩
    have hstep := paddedCornerStep_aux hc hX hY hlam
    let back := (growthLocalEquiv (lam ik2) (lam ik0)).symm ⟨lam ik1, hstep.2, hstep.1⟩
    let ρ := back.val.1
    let m := back.val.2
    have hm : m ≤ 1 := back.property.2.2
    let lam' := Function.update lam ik1 ρ
    have hlam' : IsPaddedGrowthSeq F' X Y hX' hY' lam' :=
      isPaddedGrowthSeq_erase_corner hc hX hY hlam hX' hY'
    let M' := paddedInv n F' X Y hcard' hX' hY' ⟨lam', hX', hY', hlam'⟩
    refine ⟨fun x y ↦ if x = c.2 ∧ y = c.1 then m else M'.val x y, ?_, ?_, ?_⟩
    · intro x y; dsimp only; split_ifs with h
      · exact hm
      · exact M'.property.le_one x y
    · intro x y hxy; dsimp only at hxy; split_ifs at hxy with h
      · rcases h with ⟨rfl, rfl⟩; exact hc.mem
      · exact mem_of_mem_erase (M'.property.mem_of_eq_one hxy)
    · intro x y hnot; dsimp only; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact absurd hc.mem hnot
      · exact M'.property.eq_zero_of_notMem (fun hm' ↦ hnot (mem_of_mem_erase hm'))

private lemma paddedInv_spec :
    ∀ n (F : YoungDiagram) (X Y : ℕ) (hcard : F.card = n) (hX : F.rowLen 0 ≤ X)
      (hY : F.colLen 0 ≤ Y),
      (∀ (M : {M : ℕ → ℕ → ℕ // IsFerrersFilling F M}),
        paddedInv n F X Y hcard hX hY
          ⟨paddedBoundaryIn F X Y hX hY M.val, hX, hY,
            isPaddedGrowthSeq_paddedBoundaryIn hX hY M.property.le_one⟩ = M) ∧
      (∀ (lam : {lam : Fin (X + Y + 1) → YoungDiagram //
          ∃ (hX : F.rowLen 0 ≤ X) (hY : F.colLen 0 ≤ Y), IsPaddedGrowthSeq F X Y hX hY lam}),
        paddedBoundaryIn F X Y hX hY (paddedInv n F X Y hcard hX hY lam).val = lam.val) := by
  intro n; induction n with
  | zero =>
    intro F X Y hcard hX hY
    have hF : F = ⊥ := by
      ext p
      exact ⟨fun hp ↦ absurd (Finset.card_eq_zero.mp hcard ▸ hp) (Finset.notMem_empty _),
        fun hp ↦ absurd hp (notMem_bot _)⟩
    subst hF
    constructor
    · intro M
      ext x y
      dsimp only [paddedInv]
      exact (M.property.eq_zero_of_notMem (notMem_bot (y, x))).symm
    · intro ⟨lam, _, _, hlam⟩
      have hlam_eq := isPaddedGrowthSeq_bot_eq_bot hX hY hlam
      funext i
      dsimp only
      rw [congrFun hlam_eq i]
      dsimp only [paddedBoundaryIn]
      have hspec := ferrersTrace_spec ⊥ X hX (X + Y) 0 Y (by omega)
        (isBoundaryPointIn_start hY)
      have hi_lt : i.val < (ferrersTrace ⊥ X 0 Y).1.length := i.isLt.trans_eq hspec.1.symm
      set p := (ferrersTrace ⊥ X 0 Y).1[i.val]'hi_lt
      have hbp := ((hspec.2.2.2.2.1 p.1 p.2).mp (List.getElem_mem hi_lt)).2.2
      by_cases hp2 : p.2 = 0
      · rw [hp2, rectGrowth_zero_right]
      · have hle := hbp.2.2.1 (Nat.pos_of_ne_zero hp2)
        rw [rowLen_bot] at hle
        rw [Nat.le_zero.mp hle, rectGrowth_zero_left]
  | succ n ih =>
    intro F X Y hcard hX hY
    let c := Classical.choose (exists_isCorner (by omega : 0 < F.card))
    have hc : F.IsCorner c := Classical.choose_spec (exists_isCorner (by omega : 0 < F.card))
    let F' := F.erase c
    have hcard' : F'.card = n := by
      have hce := hc.card_erase
      dsimp only [F']
      omega
    have hX' : F'.rowLen 0 ≤ X := (rowLen_le_of_le (erase_le F c) 0).trans hX
    have hY' : F'.colLen 0 ≤ Y := (colLen_le_of_le (erase_le F c) 0).trans hY
    obtain ⟨ih_left, ih_right⟩ := ih F' X Y hcard' hX' hY'
    have htr := ferrersTrace_erase_corner hc hX hY
    let k₀ := c.2 + (Y - (c.1 + 1))
    have hk : k₀ + 2 ≤ X + Y := htr.1
    let ik0 : Fin (X + Y + 1) := ⟨k₀, by omega⟩
    let ik1 : Fin (X + Y + 1) := ⟨k₀ + 1, by omega⟩
    let ik2 : Fin (X + Y + 1) := ⟨k₀ + 2, by omega⟩
    constructor
    · intro M
      let M₀ : ℕ → ℕ → ℕ := fun x y ↦ if x = c.2 ∧ y = c.1 then 0 else M.val x y
      have hM₀ : IsFerrersFilling F' M₀ := by
        refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y hnot ↦ ?_⟩
        · dsimp only [M₀]; split_ifs <;> [exact Nat.zero_le _; exact M.property.le_one x y]
        · dsimp only [M₀] at h; split_ifs at h with hxy
          exact hc.mem_erase_iff.mpr ⟨M.property.mem_of_eq_one h, fun heq ↦ hxy (by
            have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; exact ⟨h2, h1⟩)⟩
        · dsimp only [M₀]; split_ifs with hxy
          · rfl
          · exact M.property.eq_zero_of_notMem (fun hm ↦ hnot (hc.mem_erase_iff.mpr ⟨hm, fun heq ↦
              hxy (by
                have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
                exact ⟨h2, h1⟩)⟩))
      have hcongr_F' : ∀ x y, (x ≤ c.2 ∨ y ≤ c.1) → rectGrowth M₀ x y = rectGrowth M.val x y := by
        intro x y hxy
        exact rectGrowth_congr_lt fun a ha b hb ↦ by
          dsimp only [M₀]; split_ifs with hab
          · exfalso; rcases hab with ⟨rfl, rfl⟩; omega
          · rfl
      let lam := paddedBoundaryIn F X Y hX hY M.val
      have hlam_k0 : lam ik0 = rectGrowth M.val c.2 (c.1 + 1) := by
        dsimp only [lam, paddedBoundaryIn]
        rw [(htr.2.1 ik0).1 rfl |>.1]
      have hlam_k1 : lam ik1 = rectGrowth M.val (c.2 + 1) (c.1 + 1) := by
        dsimp only [lam, paddedBoundaryIn]
        rw [(htr.2.1 ik1).2.1 rfl |>.1]
      have hlam_k2 : lam ik2 = rectGrowth M.val (c.2 + 1) c.1 := by
        dsimp only [lam, paddedBoundaryIn]
        rw [(htr.2.1 ik2).2.2.1 rfl |>.1]
      have hback : growthBackward (lam ik2) (lam ik0) (lam ik1) =
          (rectGrowth M.val c.2 c.1, M.val c.2 c.1) := by
        rw [hlam_k0, hlam_k1, hlam_k2, rectGrowth_succ_succ]
        exact growthBackward_growthForward (interlacedBy_rectGrowth M.property.le_one c.2 c.1)
          (isVerticalStrip_rectGrowth M.property.le_one c.2 c.1) (M.property.le_one c.2 c.1)
      have hlam'_eq : Function.update lam ik1 (growthBackward (lam ik2) (lam ik0) (lam ik1)).1 =
          paddedBoundaryIn F' X Y hX' hY' M₀ := by
        funext i
        by_cases hik : i = ik1
        · subst hik
          rw [Function.update_self, hback]
          dsimp only [paddedBoundaryIn]
          rw [(htr.2.1 ik1).2.1 rfl |>.2]
          exact (hcongr_F' c.2 c.1 (Or.inl le_rfl)).symm
        · rw [Function.update_of_ne hik]
          have hne : i.val ≠ k₀ + 1 := fun h ↦ hik (Fin.ext h)
          dsimp only [lam, paddedBoundaryIn]
          rw [(htr.2.1 i).2.2.2 hne]
          have hmem' := List.getElem_mem (i.isLt.trans_eq
            (ferrersTrace_spec F' X hX' (X + Y) 0 Y (by omega)
              (isBoundaryPointIn_start hY')).1.symm)
          exact (hcongr_F' _ _ (corners_erase_avoid_square hc hX' hY' hmem')).symm
      ext x y
      dsimp only [paddedInv]
      have hlam'_eq_sub : ∀ l (hl : ∃ h1 h2, IsPaddedGrowthSeq F' X Y h1 h2 l),
          l = paddedBoundaryIn F' X Y hX' hY' M₀ →
          (⟨l, hl⟩ : {l // ∃ h1 h2, IsPaddedGrowthSeq F' X Y h1 h2 l}) =
            ⟨paddedBoundaryIn F' X Y hX' hY' M₀, hX', hY',
              isPaddedGrowthSeq_paddedBoundaryIn hX' hY' hM₀.le_one⟩ :=
        fun _ _ h ↦ Subtype.ext h
      have hrec := ih_left ⟨M₀, hM₀⟩
      split_ifs with hxy
      · rcases hxy with ⟨rfl, rfl⟩
        simpa [growthLocalEquiv_symm_apply_coe] using congrArg Prod.snd hback
      · rw [hlam'_eq_sub _ _ (by simpa [growthLocalEquiv_symm_apply_coe] using hlam'_eq)]
        rw [congrFun (congrFun (congrArg Subtype.val hrec) x) y]
        have hxy' : ¬(x = c.2 ∧ y = c.1) := hxy
        simp [M₀, hxy']
    · rintro ⟨lam, _, _, hlam⟩
      let M := paddedInv (n + 1) F X Y hcard hX hY ⟨lam, hX, hY, hlam⟩
      have hstep := paddedCornerStep_aux hc hX hY hlam
      let back := (growthLocalEquiv (lam ik2) (lam ik0)).symm
        ⟨lam ik1, hstep.2, hstep.1⟩
      let lam' := Function.update lam ik1 back.val.1
      have hlam' : IsPaddedGrowthSeq F' X Y hX' hY' lam' :=
        isPaddedGrowthSeq_erase_corner hc hX hY hlam hX' hY'
      let M' := paddedInv n F' X Y hcard' hX' hY' ⟨lam', hX', hY', hlam'⟩
      have hih : paddedBoundaryIn F' X Y hX' hY' M'.val = lam' :=
        ih_right ⟨lam', hX', hY', hlam'⟩
      have hcongr : ∀ x y, (x ≤ c.2 ∨ y ≤ c.1) → rectGrowth M.val x y = rectGrowth M'.val x y := by
        intro x y hxy
        exact rectGrowth_congr_lt fun a ha b hb ↦ by
          change (if a = c.2 ∧ b = c.1 then back.val.2 else M'.val a b) = M'.val a b
          split_ifs with hab
          · exfalso; rcases hab with ⟨rfl, rfl⟩; omega
          · rfl
      funext i
      by_cases hik : i = ik1
      · subst hik
        dsimp only [paddedBoundaryIn]
        rw [(htr.2.1 ik1).2.1 rfl |>.1, rectGrowth_succ_succ]
        have h_c0 : rectGrowth M.val c.2 c.1 = lam' ik1 := by
          have h1 := congrFun hih ik1
          dsimp only [paddedBoundaryIn] at h1
          rw [(htr.2.1 ik1).2.1 rfl |>.2] at h1
          exact (hcongr c.2 c.1 (Or.inl le_rfl)).trans h1
        have h_c2 : rectGrowth M.val (c.2 + 1) c.1 = lam ik2 := by
          have h2 := congrFun hih ik2
          dsimp only [paddedBoundaryIn] at h2
          rw [(htr.2.1 ik2).2.2.1 rfl |>.2] at h2
          rw [hcongr (c.2 + 1) c.1 (Or.inr le_rfl), h2]
          exact Function.update_of_ne (by
            intro h; have := congrArg Fin.val h; dsimp [ik1, ik2] at this; omega) _ _
        have h_c01 : rectGrowth M.val c.2 (c.1 + 1) = lam ik0 := by
          have h0 := congrFun hih ik0
          dsimp only [paddedBoundaryIn] at h0
          rw [(htr.2.1 ik0).1 rfl |>.2] at h0
          rw [hcongr c.2 (c.1 + 1) (Or.inl le_rfl), h0]
          exact Function.update_of_ne (by
            intro h; have := congrArg Fin.val h; dsimp [ik1, ik0] at this; omega) _ _
        have h_m : M.val c.2 c.1 = back.val.2 := by
          change (if c.2 = c.2 ∧ c.1 = c.1 then back.val.2 else M'.val c.2 c.1) = back.val.2
          simp
        rw [h_c0, h_c2, h_c01, h_m]
        have hlam'_k1 : lam' ik1 = back.val.1 := Function.update_self ..
        rw [hlam'_k1]
        rw [← growthLocalEquiv_apply_coe]
        exact congrArg Subtype.val
          ((growthLocalEquiv (lam ik2) (lam ik0)).apply_symm_apply ⟨lam ik1, hstep.2, hstep.1⟩)
      · have hne : i.val ≠ k₀ + 1 := fun h ↦ hik (Fin.ext h)
        dsimp only [paddedBoundaryIn]
        rw [(htr.2.1 i).2.2.2 hne]
        have hmem' := List.getElem_mem (i.isLt.trans_eq
          (ferrersTrace_spec F' X hX' (X + Y) 0 Y (by omega)
            (isBoundaryPointIn_start hY')).1.symm)
        rw [hcongr _ _ (corners_erase_avoid_square hc hX' hY' hmem')]
        have hi_eq := congrFun hih i
        dsimp only [paddedBoundaryIn] at hi_eq
        rw [hi_eq]
        exact Function.update_of_ne hik _ _

/-- Krattenthaler's Ferrers growth bijection: normalized `01`-fillings of `F` are in canonical
bijection with Ferrers boundary growth sequences along `ferrersWord F`. -/
noncomputable def ferrersGrowthEquiv (F : YoungDiagram) :
    {M : ℕ → ℕ → ℕ // IsFerrersFilling F M} ≃
      {lam : Fin ((ferrersWord F).length + 1) → YoungDiagram //
        IsFerrersGrowthSeq (ferrersWord F) lam} := by
  have heq_len : (ferrersWord F).length = F.rowLen 0 + F.colLen 0 := by
    rw [length_ferrersWord, Nat.add_comm]
  let eFin : Fin ((ferrersWord F).length + 1) ≃ Fin (F.rowLen 0 + F.colLen 0 + 1) :=
    Fin.castOrderIso (by rw [heq_len]) |>.toEquiv
  let X := F.rowLen 0
  let Y := F.colLen 0
  have htr_eq : (ferrersTrace F X 0 Y).2.length = (ferrersWord F).length := by
    rw [ferrersWord]
  let toPad (lam : {lam : Fin ((ferrersWord F).length + 1) → YoungDiagram //
      IsFerrersGrowthSeq (ferrersWord F) lam}) :
      {lam' : Fin (X + Y + 1) → YoungDiagram //
        ∃ (hX : F.rowLen 0 ≤ X) (hY : F.colLen 0 ≤ Y), IsPaddedGrowthSeq F X Y hX hY lam'} := by
    refine ⟨lam.val ∘ eFin.symm, le_rfl, le_rfl, ?_, ?_, fun i ↦ ?_⟩
    · have h0 : eFin.symm 0 = 0 := by ext; rfl
      simpa [Function.comp_apply, h0] using lam.property.1
    · have hl : eFin.symm (Fin.last (X + Y)) = Fin.last (ferrersWord F).length := by
        ext; simp [eFin, heq_len, X, Y]
      simpa [Function.comp_apply, hl] using lam.property.2.1
    · let j : Fin (ferrersWord F).length := ⟨i.val, i.isLt.trans_eq heq_len.symm⟩
      have hst := lam.property.2.2 j
      have hj_eq : (ferrersWord F)[j] = (ferrersTrace F X 0 Y).2[i.val]'(i.isLt.trans_eq
        (ferrersTrace_spec F X le_rfl (X + Y) 0 Y (by omega)
          (isBoundaryPointIn_start le_rfl)).2.1.symm) := rfl
      have hcast : eFin.symm i.castSucc = j.castSucc := by ext; rfl
      have hsucc : eFin.symm i.succ = j.succ := by ext; rfl
      dsimp only [Function.comp_apply]
      rw [hcast, hsucc, ← hj_eq]
      exact hst
  exact
    { toFun := fun M ↦
        ⟨ferrersGrowthBoundary F M.val, isFerrersGrowthSeq_ferrersGrowthBoundary M.property.le_one⟩
      invFun := fun lam ↦ paddedInv F.card F X Y rfl le_rfl le_rfl (toPad lam)
      left_inv := fun M ↦ by
        have hpad_eq : paddedBoundaryIn F X Y le_rfl le_rfl M.val =
            (toPad ⟨ferrersGrowthBoundary F M.val,
              isFerrersGrowthSeq_ferrersGrowthBoundary M.property.le_one⟩).val := by
          funext i
          dsimp only [paddedBoundaryIn, toPad, Function.comp_apply]
          rfl
        have hspec := (paddedInv_spec F.card F X Y rfl le_rfl le_rfl).1 M
        have hsub : toPad ⟨ferrersGrowthBoundary F M.val,
            isFerrersGrowthSeq_ferrersGrowthBoundary M.property.le_one⟩ =
            ⟨paddedBoundaryIn F X Y le_rfl le_rfl M.val, le_rfl, le_rfl,
              isPaddedGrowthSeq_paddedBoundaryIn le_rfl le_rfl M.property.le_one⟩ :=
          Subtype.ext hpad_eq.symm
        rw [show (fun lam ↦ paddedInv F.card F X Y rfl le_rfl le_rfl (toPad lam))
            ⟨ferrersGrowthBoundary F M.val,
              isFerrersGrowthSeq_ferrersGrowthBoundary M.property.le_one⟩ =
            paddedInv F.card F X Y rfl le_rfl le_rfl (toPad ⟨ferrersGrowthBoundary F M.val,
              isFerrersGrowthSeq_ferrersGrowthBoundary M.property.le_one⟩) from rfl, hsub]
        exact hspec
      right_inv := fun lam ↦ by
        refine Subtype.ext (funext fun i ↦ ?_)
        have hspec := (paddedInv_spec F.card F X Y rfl le_rfl le_rfl).2 (toPad lam)
        have hi := congrFun hspec (eFin i)
        dsimp only [paddedBoundaryIn, toPad, Function.comp_apply] at hi ⊢
        simpa [X, Y, ferrersBoundaryCorners, eFin, ferrersGrowthBoundary_apply] using hi }

/-- Coercion of `ferrersGrowthEquiv F M` equals `ferrersGrowthBoundary F M.1`. -/
@[simp]
theorem ferrersGrowthEquiv_apply_coe (F : YoungDiagram)
    (M : {M : ℕ → ℕ → ℕ // IsFerrersFilling F M}) :
    (ferrersGrowthEquiv F M : Fin ((ferrersWord F).length + 1) → YoungDiagram) =
      ferrersGrowthBoundary F M.val := by rfl

/-- Evaluating `ferrersGrowthBoundary` on `(ferrersGrowthEquiv F).symm lam` recovers `lam`. -/
@[simp]
theorem ferrersGrowthBoundary_symm_ferrersGrowthEquiv (F : YoungDiagram)
    (lam : {lam : Fin ((ferrersWord F).length + 1) → YoungDiagram //
      IsFerrersGrowthSeq (ferrersWord F) lam}) :
    ferrersGrowthBoundary F ((ferrersGrowthEquiv F).symm lam).val = lam.val :=
  congrArg Subtype.val ((ferrersGrowthEquiv F).apply_symm_apply lam)

end FerrersGrowthBijection

end YoungDiagram
