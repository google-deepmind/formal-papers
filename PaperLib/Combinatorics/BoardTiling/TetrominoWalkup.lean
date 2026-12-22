module

public import PaperLib.Combinatorics.BoardTiling.Tetromino

import Mathlib.Tactic.Linarith

/-!
# Walkup's Diagonal Classification and Rectangle Tileability Theorem

Diagonal induction proving that every placed T-tetromino in an exact T-tetromino tiling of a
`rectBoard W H` is Walkup-admissible (`Finpartition.IsTetrominoTiling.walkupValid`), together with
Walkup's theorem characterizing T-tetromino-tileable rectangular boards
(`Combinatorics.Grid.isTileableByTetromino_rectBoard_iff`) and positive/negative board witnesses.

## Main declarations

- `Finpartition.IsTetrominoTiling.walkupValid`: every tile in an exact T-tetromino tiling of
  `rectBoard W H` satisfies `Tetromino.IsWalkupValid`.
- `Combinatorics.Grid.isTileableByTetromino_rectBoard_iff`:
  `IsTileableByTetromino (rectBoard W H) ↔ W = 0 ∨ H = 0 ∨ (4 ∣ W ∧ 4 ∣ H)`.
- `Combinatorics.Grid.isTileableByTetromino_rectBoard_eight_twelve`,
  `Combinatorics.Grid.not_isTileableByTetromino_rectBoard_six_six`:
  concrete positive (`8 × 12`) and negative (`6 × 6`) rectangular board witnesses.

## References

* Emily Feller, Robert Hochberg, *T-Tetrominos in Arithmetic Progression*, arXiv:2207.00533
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Combinatorics.Grid

section WalkupTheorem

open Tetromino (mem_cells_d mem_cells_u mem_cells_r mem_cells_l)

private lemma tet_eq {d₁ d₂ : TetrominoDir} {x₁ y₁ x₂ y₂ : ℤ}
    (hd : d₁ = d₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (⟨d₁, (x₁, y₁)⟩ : Tetromino) = ⟨d₂, (x₂, y₂)⟩ := by
  subst hd hx hy; rfl

private lemma eq_of_mem_tetromino_parts {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    {t₁ t₂ : Tetromino} (ht₁ : t₁.cells ∈ P.parts) (ht₂ : t₂.cells ∈ P.parts)
    {p : ℤ × ℤ} (hp₁ : p ∈ t₁.cells) (hp₂ : p ∈ t₂.cells) : t₁ = t₂ :=
  Tetromino.cells_injective (P.eq_of_mem_parts ht₁ ht₂ hp₁ hp₂)

private lemma exists_tetromino_covering {B : Finset (ℤ × ℤ)} {P : Finpartition B}
    (hP : P.IsTetrominoTiling) {p : ℤ × ℤ} (hp : p ∈ B) :
    ∃ t : Tetromino, t.cells ∈ P.parts ∧ p ∈ t.cells := by
  rcases P.exists_mem hp with ⟨part, hpart, hppart⟩
  rcases hP part hpart with ⟨t, rfl⟩
  exact ⟨t, hpart, hppart⟩

private lemma rectBoard_downward_closed {W H : ℕ} {x y x' y' : ℤ}
    (hxy : (x, y) ∈ rectBoard W H) (hx0 : 0 ≤ x') (hxx : x' ≤ x)
    (hy0 : 0 ≤ y') (hyy : y' ≤ y) : (x', y') ∈ rectBoard W H := by
  rw [mem_rectBoard] at hxy ⊢; omega

private noncomputable def swapRectFinpartition {W H : ℕ}
    (P : Finpartition (rectBoard W H)) : Finpartition (rectBoard H W) where
  parts := P.parts.image (Finset.image Prod.swap)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA C hC hAC
    rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨C₀, hC₀, rfl⟩
    change Disjoint (A₀.image Prod.swap) (C₀.image Prod.swap)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, hEq⟩
    exact hAC (by rw [P.eq_of_mem_parts hA₀ hC₀ hq₁ (Prod.swap_injective hEq.symm ▸ hq₂)])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, id_eq, mem_rectBoard]
    refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
    · rintro ⟨B', hB', hpB'⟩
      rcases Finset.mem_image.mp hB' with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hpB' with ⟨⟨a, b⟩, hq, hEq⟩
      have hmem := mem_rectBoard.mp (P.subset hA hq)
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hmem.2.2.1, hmem.2.2.2, hmem.1, hmem.2.1⟩
    · have hyx : (y, x) ∈ rectBoard W H := mem_rectBoard.mpr ⟨h3, h4, h1, h2⟩
      rcases P.exists_mem hyx with ⟨A, hA, hqA⟩
      exact ⟨A.image Prod.swap, Finset.mem_image.mpr ⟨A, hA, rfl⟩,
        Finset.mem_image.mpr ⟨(y, x), hqA, rfl⟩⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨A, hA, hAempty⟩
    exact ((P.nonempty_of_mem_parts hA).image Prod.swap).ne_empty hAempty

private lemma isTetrominoTiling_swapRectFinpartition {W H : ℕ}
    {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling) :
    (swapRectFinpartition P).IsTetrominoTiling := by
  intro part hpart
  change part ∈ P.parts.image (Finset.image Prod.swap) at hpart
  rcases Finset.mem_image.mp hpart with ⟨part₀, hpart₀, rfl⟩
  rcases hP part₀ hpart₀ with ⟨t, rfl⟩
  exact ⟨t.swap, t.cells_swap.symm⟩

private lemma mem_swapRectFinpartition_iff {W H : ℕ} {P : Finpartition (rectBoard W H)}
    (hP : P.IsTetrominoTiling) (t : Tetromino) :
    t.swap.cells ∈ (swapRectFinpartition P).parts ↔ t.cells ∈ P.parts := by
  change t.swap.cells ∈ P.parts.image (Finset.image Prod.swap) ↔ t.cells ∈ P.parts
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_image.mpr ⟨t.cells, h, t.cells_swap.symm⟩⟩
  rcases Finset.mem_image.mp h with ⟨part₀, hpart₀, hEq⟩
  rcases hP part₀ hpart₀ with ⟨s, rfl⟩
  have hts : t.swap = s.swap := Tetromino.cells_injective (hEq.symm.trans s.cells_swap.symm)
  have hts' : t = s := by
    have := congrArg Tetromino.swap hts
    simpa using this
  rwa [hts']

/-! ### Finite Translation-Modulo-`4` Decidability Infrastructure -/

private lemma mem_translate_iff_offset (t : Tetromino) (X Y dx dy : ℤ) :
    (X + dx, Y + dy) ∈ t.cells ↔ (dx, dy) ∈ (t.translate (-X, -Y)).cells := by
  rw [Tetromino.cells_translate, Finset.mem_image]
  constructor
  · intro h
    refine ⟨(X + dx, Y + dy), h, Prod.ext ?_ ?_⟩ <;> dsimp only <;> omega
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have ha : X + (a + (-X, -Y).1) = a := by simp only; omega
    have hb : Y + (b + (-X, -Y).2) = b := by simp only; omega
    rwa [ha, hb]

private lemma translate_translate (t : Tetromino) (v w : ℤ × ℤ) :
    (t.translate v).translate w = t.translate (v.1 + w.1, v.2 + w.2) := by
  ext <;> simp [add_assoc]

private lemma translate_neg_cancel (t : Tetromino) (v : ℤ × ℤ) :
    (t.translate (-v.1, -v.2)).translate v = t := by
  rw [translate_translate]
  ext <;> simp

private def isWalkupShift (ri rj : ℤ) (s : Tetromino) : Bool :=
  let rx := (2 * ri + s.anchor.1) % 4
  let ry := (2 * rj + s.anchor.2) % 4
  match s.dir with
  | .d => (rx == 0 && ry == 0) || (rx == 1 && ry == 0) ||
      (rx == 2 && ry == 2) || (rx == 3 && ry == 2)
  | .u => (rx == 0 && ry == 2) || (rx == 1 && ry == 2) ||
      (rx == 2 && ry == 0) || (rx == 3 && ry == 0)
  | .r => (rx == 0 && ry == 0) || (rx == 0 && ry == 1) ||
      (rx == 2 && ry == 2) || (rx == 2 && ry == 3)
  | .l => (rx == 2 && ry == 0) || (rx == 2 && ry == 1) ||
      (rx == 0 && ry == 2) || (rx == 0 && ry == 3)

private lemma isWalkupValid_iff_shift (t : Tetromino) (i j : ℤ) :
    t.IsWalkupValid ↔
      isWalkupShift (i % 2) (j % 2) (t.translate (-(2 * i), -(2 * j))) = true := by
  rcases t with ⟨dir, ⟨x, y⟩⟩
  have hx : x % 4 = (2 * (i % 2) + (x + -(2 * i))) % 4 := by omega
  have hy : y % 4 = (2 * (j % 2) + (y + -(2 * j))) % 4 := by omega
  cases dir <;>
    simp only [Tetromino.isWalkupValid_def, isWalkupShift, Tetromino.translate_dir,
      Tetromino.translate_anchor, hx, hy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

private lemma not_isWalkupValid_iff_shift (t : Tetromino) (i j : ℤ) :
    ¬ t.IsWalkupValid ↔
      isWalkupShift (i % 2) (j % 2) (t.translate (-(2 * i), -(2 * j))) = false := by
  rw [isWalkupValid_iff_shift, Bool.eq_false_iff, ne_eq]

private def tetCoveringOrigin : List Tetromino :=
  [⟨.d, (0, 0)⟩, ⟨.d, (-1, 0)⟩, ⟨.d, (-2, 0)⟩, ⟨.d, (-1, -1)⟩,
   ⟨.u, (-1, 0)⟩, ⟨.u, (0, -1)⟩, ⟨.u, (-1, -1)⟩, ⟨.u, (-2, -1)⟩,
   ⟨.r, (0, 0)⟩, ⟨.r, (0, -1)⟩, ⟨.r, (0, -2)⟩, ⟨.r, (-1, -1)⟩,
   ⟨.l, (-1, 0)⟩, ⟨.l, (0, -1)⟩, ⟨.l, (-1, -1)⟩, ⟨.l, (-1, -2)⟩]

private lemma mem_tetCoveringOrigin_of_mem_zero {s : Tetromino} (h0 : (0, 0) ∈ s.cells) :
    s ∈ tetCoveringOrigin := by
  rcases s with ⟨dir, ⟨x, y⟩⟩
  cases dir
  · rw [mem_cells_d, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [tet_eq rfl h1.symm h2.symm]; decide
    · rw [tet_eq rfl (by omega : x = -1) h2.symm]; decide
    · rw [tet_eq rfl (by omega : x = -2) h2.symm]; decide
    · rw [tet_eq rfl (by omega : x = -1) (by omega : y = -1)]; decide
  · rw [mem_cells_u, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [tet_eq rfl (by omega : x = -1) h2.symm]; decide
    · rw [tet_eq rfl h1.symm (by omega : y = -1)]; decide
    · rw [tet_eq rfl (by omega : x = -1) (by omega : y = -1)]; decide
    · rw [tet_eq rfl (by omega : x = -2) (by omega : y = -1)]; decide
  · rw [mem_cells_r, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [tet_eq rfl h1.symm h2.symm]; decide
    · rw [tet_eq rfl h1.symm (by omega : y = -1)]; decide
    · rw [tet_eq rfl h1.symm (by omega : y = -2)]; decide
    · rw [tet_eq rfl (by omega : x = -1) (by omega : y = -1)]; decide
  · rw [mem_cells_l, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [tet_eq rfl (by omega : x = -1) h2.symm]; decide
    · rw [tet_eq rfl h1.symm (by omega : y = -1)]; decide
    · rw [tet_eq rfl (by omega : x = -1) (by omega : y = -1)]; decide
    · rw [tet_eq rfl (by omega : x = -1) (by omega : y = -2)]; decide

private lemma mem_shift_of_mem (t : Tetromino) (i j cx cy : ℤ)
    (h : (2 * i + cx, 2 * j + cy) ∈ t.cells) :
    t.translate (-(2 * i), -(2 * j)) ∈ tetCoveringOrigin.map (Tetromino.translate (cx, cy)) := by
  rw [List.mem_map]
  refine ⟨t.translate (-(2 * i + cx), -(2 * j + cy)),
    mem_tetCoveringOrigin_of_mem_zero
      ((mem_translate_iff_offset t (2 * i + cx) (2 * j + cy) 0 0).mp (by simpa using h)), ?_⟩
  rw [translate_translate]
  congr 1; ext <;> dsimp only <;> omega

private def hasCell (s : Tetromino) (p : ℤ × ℤ) : Bool :=
  decide (p ∈ s.cells)

private lemma mem_hasCell {t : Tetromino} {i j : ℤ} (cx cy : ℤ)
    (h : (2 * i + cx, 2 * j + cy) ∈ t.cells) :
    hasCell (t.translate (-(2 * i), -(2 * j))) (cx, cy) = true := by
  rw [hasCell, decide_eq_true_eq, ← mem_translate_iff_offset]; exact h

private lemma not_mem_hasCell {t : Tetromino} {i j : ℤ} (cx cy : ℤ)
    (h : (2 * i + cx, 2 * j + cy) ∉ t.cells) :
    hasCell (t.translate (-(2 * i), -(2 * j))) (cx, cy) = false := by
  rw [hasCell, decide_eq_false_iff_not, ← mem_translate_iff_offset]; exact h

private lemma mem_of_hasCell_true {t : Tetromino} {i j cx cy : ℤ}
    (h : hasCell (t.translate (-(2 * i), -(2 * j))) (cx, cy) = true) :
    (2 * i + cx, 2 * j + cy) ∈ t.cells := by
  rw [hasCell, decide_eq_true_eq, ← mem_translate_iff_offset] at h; exact h

private lemma not_mem_of_hasCell_false {t : Tetromino} {i j cx cy : ℤ}
    (h : hasCell (t.translate (-(2 * i), -(2 * j))) (cx, cy) = false) :
    (2 * i + cx, 2 * j + cy) ∉ t.cells := by
  rw [hasCell, decide_eq_false_iff_not, ← mem_translate_iff_offset] at h; exact h

private lemma eq_of_shift_eq {t : Tetromino} {i j dx dy : ℤ} {dir : TetrominoDir}
    (h : t.translate (-(2 * i), -(2 * j)) = ⟨dir, (dx, dy)⟩) :
    t = ⟨dir, (2 * i + dx, 2 * j + dy)⟩ := by
  have ht := congrArg (Tetromino.translate (2 * i, 2 * j)) h
  rw [translate_neg_cancel] at ht
  rw [ht]
  exact tet_eq rfl (by dsimp only; omega) (by dsimp only; omega)

private lemma mod2_mem_list (k : ℤ) : k % 2 ∈ [(0 : ℤ), 1] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma ge_diag_shift_all {W H : ℕ} {P : Finpartition (rectBoard W H)}
    {t : Tetromino} (ht : t.cells ∈ P.parts) {i j : ℤ} {k : ℤ}
    (hge : ∀ q ∈ t.cells, k ≤ q.1 / 2 + q.2 / 2)
    (hk : k = i + j) (cx cy : ℤ) (hsmall : cx / 2 + cy / 2 < 0) :
    hasCell (t.translate (-(2 * i), -(2 * j))) (cx, cy) = false := by
  apply not_mem_hasCell cx cy
  intro hmem
  have := hge _ hmem
  have := mem_rectBoard.mp (P.subset ht hmem)
  omega

private lemma decide_walkup_even_even :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, 0)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 0 →
        isWalkupShift ri rj s = true →
          s = ⟨.d, (0, 0)⟩ ∨ s = ⟨.r, (0, 0)⟩ ∨ s = ⟨.u, (-1, 0)⟩ ∨ s = ⟨.l, (0, -1)⟩ := by
  decide

private lemma walkupValid_even_even_cases {t : Tetromino} (hv : t.IsWalkupValid) {i j : ℤ}
    (hij : (i + j) % 2 = 0) (hp : (2 * i, 2 * j) ∈ t.cells) :
    t = ⟨.d, (2 * i, 2 * j)⟩ ∨ t = ⟨.r, (2 * i, 2 * j)⟩ ∨
    t = ⟨.u, (2 * i - 1, 2 * j)⟩ ∨ t = ⟨.l, (2 * i, 2 * j - 1)⟩ := by
  have hs := mem_shift_of_mem t i j 0 0 (by simpa using hp)
  have hres := decide_walkup_even_even _ hs _ (mod2_mem_list i) _ (mod2_mem_list j)
    (by omega) ((isWalkupValid_iff_shift t i j).mp hv)
  rcases hres with h | h | h | h <;> have ht := eq_of_shift_eq h
  · left; simpa using ht
  · right; left; simpa using ht
  · right; right; left; simpa [sub_eq_add_neg] using ht
  · right; right; right; simpa [sub_eq_add_neg] using ht

private def DiagInv (k : ℕ) : Prop :=
  ∀ {W H : ℕ} {P : Finpartition (rectBoard W H)}, P.IsTetrominoTiling →
    ∀ t : Tetromino, t.cells ∈ P.parts →
      (∃ p ∈ t.cells, p.1 / 2 + p.2 / 2 < (k : ℤ)) → t.IsWalkupValid

private lemma diagInv_zero : DiagInv 0 := by
  intro W H P _ t ht ⟨p, hp, hlt⟩
  have hmem := mem_rectBoard.mp (P.subset ht hp)
  omega

private lemma decide_even_step_vert_elim :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, 1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 0 →
        isWalkupShift ri rj s = false →
          hasCell s (0, 0) = false → hasCell s (1, 1) = false →
          hasCell s (1, 0) = false → hasCell s (-2, 1) = false →
          hasCell s (-1, 0) = false → hasCell s (-1, 1) = false →
            s = ⟨.u, (-1, 1)⟩ ∨ s = ⟨.l, (-1, 1)⟩ := by
  decide

private lemma decide_even_step_vert_T' :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (-1, 1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 0 →
        isWalkupShift ri rj s = true →
          hasCell s (0, 0) = true ∨ hasCell s (0, 1) = true ∨ hasCell s (-1, 2) = true := by
  decide

private lemma decide_even_step_vert_T0 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, 0)),
      hasCell s (1, 1) = true → hasCell s (1, 0) = true →
        hasCell s (-1, 1) = true → False := by
  decide

private lemma even_step_vert {m : ℕ} (ih : DiagInv (2 * m))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {i j : ℤ} (hij : i + j = 2 * (m : ℤ))
    {T₀ t : Tetromino} (hT₀ : T₀.cells ∈ P.parts) (ht : t.cells ∈ P.parts)
    (h00 : (2 * i, 2 * j) ∈ T₀.cells) (h11 : (2 * i + 1, 2 * j + 1) ∈ T₀.cells)
    (h10_or_01 : (2 * i + 1, 2 * j) ∈ T₀.cells ∨ (2 * i, 2 * j + 1) ∈ T₀.cells)
    (hne : t ≠ T₀) (ht01 : (2 * i, 2 * j + 1) ∈ t.cells)
    (hge : ∀ q ∈ t.cells, 2 * (m : ℤ) ≤ q.1 / 2 + q.2 / 2) : t.IsWalkupValid := by
  by_cases hv : t.IsWalkupValid
  · exact hv
  exfalso
  have h01_not_T₀ : (2 * i, 2 * j + 1) ∉ T₀.cells :=
    fun h ↦ hne (eq_of_mem_tetromino_parts ht hT₀ ht01 h)
  have h10_T₀ : (2 * i + 1, 2 * j) ∈ T₀.cells := h10_or_01.resolve_right h01_not_T₀
  have h01_mem := mem_rectBoard.mp (P.subset ht ht01)
  have h_elim : t = ⟨.u, (2 * i - 1, 2 * j + 1)⟩ ∨ t = ⟨.l, (2 * i - 1, 2 * j + 1)⟩ := by
    have hs := mem_shift_of_mem t i j 0 1 (by simpa using ht01)
    have hres := decide_even_step_vert_elim _ hs _ (mod2_mem_list i) _ (mod2_mem_list j)
      (by omega) ((not_isWalkupValid_iff_shift t i j).mp hv)
      (not_mem_hasCell 0 0 (by simpa using fun h ↦ hne (eq_of_mem_tetromino_parts ht hT₀ h h00)))
      (not_mem_hasCell 1 1 (fun h ↦ hne (eq_of_mem_tetromino_parts ht hT₀ h h11)))
      (not_mem_hasCell 1 0 (by simpa using fun h ↦ hne (eq_of_mem_tetromino_parts ht hT₀ h h10_T₀)))
      (ge_diag_shift_all ht hge hij.symm (-2) 1 (by omega))
      (ge_diag_shift_all ht hge hij.symm (-1) 0 (by omega))
      (ge_diag_shift_all ht hge hij.symm (-1) 1 (by omega))
    rcases hres with h | h <;> have ht' := eq_of_shift_eq h
    · left; simpa [sub_eq_add_neg] using ht'
    · right; simpa [sub_eq_add_neg] using ht'
  have ht_12 : (2 * i - 1, 2 * j + 2) ∈ t.cells := by
    rcases h_elim with rfl | rfl <;> simp <;> omega
  have h_12 : (2 * i - 1, 2 * j + 2) ∈ rectBoard W H := P.subset ht ht_12
  have h_12_mem := mem_rectBoard.mp h_12
  have h_11 : (2 * i - 1, 2 * j + 1) ∈ rectBoard W H :=
    rectBoard_downward_closed h_12 (by omega) (by omega) (by omega) (by omega)
  rcases exists_tetromino_covering hP h_11 with ⟨T', hT', hT'p⟩
  have hv' : T'.IsWalkupValid := ih hP T' hT' ⟨(2 * i - 1, 2 * j + 1), hT'p, by omega⟩
  have hT'_cover : (2 * i, 2 * j) ∈ T'.cells ∨ (2 * i, 2 * j + 1) ∈ T'.cells ∨
      (2 * i - 1, 2 * j + 2) ∈ T'.cells := by
    have hdis := decide_even_step_vert_T' _
      (mem_shift_of_mem T' i j (-1) 1 (by simpa [sub_eq_add_neg] using hT'p))
      _ (mod2_mem_list i) _ (mod2_mem_list j) (by omega) ((isWalkupValid_iff_shift T' i j).mp hv')
    rcases hdis with h1 | h2 | h3
    · left; simpa using mem_of_hasCell_true h1
    · right; left; simpa using mem_of_hasCell_true h2
    · right; right; simpa [sub_eq_add_neg] using mem_of_hasCell_true h3
  rcases hT'_cover with hT'00 | hT'01 | hT'12
  · have hEq : T' = T₀ := eq_of_mem_tetromino_parts hT' hT₀ hT'00 h00
    subst hEq
    exact decide_even_step_vert_T0 _ (mem_shift_of_mem T' i j 0 0 (by simpa using h00))
      (mem_hasCell 1 1 h11) (mem_hasCell 1 0 (by simpa using h10_T₀))
      (mem_hasCell (-1) 1 (by simpa [sub_eq_add_neg] using hT'p))
  · have hEq : T' = t := eq_of_mem_tetromino_parts hT' ht hT'01 ht01
    have := hge (2 * i - 1, 2 * j + 1) (hEq ▸ hT'p); omega
  · have hEq : T' = t := eq_of_mem_tetromino_parts hT' ht hT'12 ht_12
    have := hge (2 * i - 1, 2 * j + 1) (hEq ▸ hT'p); omega

private lemma decide_diagInv_even_hv0 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, 0)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 0 →
        hasCell s (-1, 0) = false → hasCell s (0, -1) = false →
        hasCell s (-1, 1) = false → hasCell s (1, -1) = false →
          isWalkupShift ri rj s = true := by
  decide

private lemma diagInv_even_step (m : ℕ) (ih : DiagInv (2 * m)) : DiagInv (2 * m + 1) := by
  intro W H P hP t ht ⟨p, hp, hlt⟩
  by_cases hlt2m : p.1 / 2 + p.2 / 2 < 2 * (m : ℤ)
  · exact ih hP t ht ⟨p, hp, hlt2m⟩
  by_cases hex : ∃ q ∈ t.cells, q.1 / 2 + q.2 / 2 < 2 * (m : ℤ)
  · exact ih hP t ht hex
  push Not at hex
  have hp_mem := mem_rectBoard.mp (P.subset ht hp)
  set i : ℤ := p.1 / 2
  set j : ℤ := p.2 / 2
  have hij : i + j = 2 * (m : ℤ) := by omega
  have h20 : (2 * i, 2 * j) ∈ rectBoard W H :=
    rectBoard_downward_closed (P.subset ht hp) (by omega) (by omega) (by omega) (by omega)
  rcases exists_tetromino_covering hP h20 with ⟨T₀, hT₀, hT₀p⟩
  have hv₀ : T₀.IsWalkupValid := by
    by_cases hex₀ : ∃ q ∈ T₀.cells, q.1 / 2 + q.2 / 2 < 2 * (m : ℤ)
    · exact ih hP T₀ hT₀ hex₀
    push Not at hex₀
    rw [isWalkupValid_iff_shift T₀ i j]
    exact decide_diagInv_even_hv0 _ (mem_shift_of_mem T₀ i j 0 0 (by simpa using hT₀p))
      _ (mod2_mem_list i) _ (mod2_mem_list j) (by omega)
      (ge_diag_shift_all hT₀ hex₀ hij.symm (-1) 0 (by omega))
      (ge_diag_shift_all hT₀ hex₀ hij.symm 0 (-1) (by omega))
      (ge_diag_shift_all hT₀ hex₀ hij.symm (-1) 1 (by omega))
      (ge_diag_shift_all hT₀ hex₀ hij.symm 1 (-1) (by omega))
  have hT₀_props : (2 * i + 1, 2 * j + 1) ∈ T₀.cells ∧
      ((2 * i + 1, 2 * j) ∈ T₀.cells ∨ (2 * i, 2 * j + 1) ∈ T₀.cells) := by
    rcases walkupValid_even_even_cases hv₀ (by omega) hT₀p with rfl | rfl | rfl | rfl <;>
      simp [mem_cells_d, mem_cells_u, mem_cells_r, mem_cells_l] <;> omega
  by_cases htT₀ : t = T₀
  · exact htT₀ ▸ hv₀
  have h00_not : (2 * i, 2 * j) ∉ t.cells :=
    fun h ↦ htT₀ (eq_of_mem_tetromino_parts ht hT₀ h hT₀p)
  have h11_not : (2 * i + 1, 2 * j + 1) ∉ t.cells :=
    fun h ↦ htT₀ (eq_of_mem_tetromino_parts ht hT₀ h hT₀_props.1)
  have hp_cases : p = (2 * i + 1, 2 * j) ∨ p = (2 * i, 2 * j + 1) := by
    have h1 : p ≠ (2 * i, 2 * j) := fun h ↦ h00_not (h ▸ hp)
    have h2 : p ≠ (2 * i + 1, 2 * j + 1) := fun h ↦ h11_not (h ▸ hp)
    rcases p with ⟨px, py⟩
    have hpx : px / 2 = i := rfl
    have hpy : py / 2 = j := rfl
    simp only [ne_eq, Prod.mk.injEq] at h1 h2 ⊢; omega
  rcases hp_cases with hp_eq | hp_eq
  · rw [← t.isWalkupValid_swap_iff]
    refine even_step_vert ih (isTetrominoTiling_swapRectFinpartition hP)
      (i := j) (j := i) (by omega)
      ((mem_swapRectFinpartition_iff hP T₀).mpr hT₀)
      ((mem_swapRectFinpartition_iff hP t).mpr ht)
      (by simpa [Tetromino.cells_swap] using Finset.mem_image_of_mem Prod.swap hT₀p)
      (by simpa [Tetromino.cells_swap] using Finset.mem_image_of_mem Prod.swap hT₀_props.1)
      (hT₀_props.2.elim
        (fun h ↦ Or.inr (by
          simpa [Tetromino.cells_swap] using Finset.mem_image_of_mem Prod.swap h))
        (fun h ↦ Or.inl (by
          simpa [Tetromino.cells_swap] using Finset.mem_image_of_mem Prod.swap h)))
      (fun h ↦ htT₀ (by have := congrArg Tetromino.swap h; simpa using this))
      (by simpa [Tetromino.cells_swap] using Finset.mem_image_of_mem Prod.swap (hp_eq ▸ hp))
      (fun q hq ↦ ?_)
    rw [Tetromino.cells_swap, Finset.mem_image] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    have := hex q₀ hq₀; simp only [Prod.fst_swap, Prod.snd_swap]; omega
  · exact even_step_vert ih hP hij hT₀ ht hT₀p hT₀_props.1 hT₀_props.2 htT₀ (hp_eq ▸ hp) hex

private lemma decide_odd_step_T2 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, -1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = true →
          s = ⟨.r, (0, -1)⟩ ∨ s = ⟨.r, (0, -2)⟩ ∨
          s = ⟨.u, (-1, -2)⟩ ∨ s = ⟨.u, (-2, -2)⟩ := by
  decide

private lemma decide_odd_step_T1 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (-1, 0)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = true →
          s = ⟨.d, (-1, 0)⟩ ∨ s = ⟨.d, (-2, 0)⟩ ∨
          s = ⟨.l, (-2, -1)⟩ ∨ s = ⟨.l, (-2, -2)⟩ := by
  decide

private lemma odd_step_cover_even_even_aux {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {i j : ℤ} (hi : 0 ≤ i) (hj : 1 ≤ j) (hij : i + j = 2 * (m : ℤ) + 1)
    (h20 : (2 * i, 2 * j) ∈ rectBoard W H) {T₀ : Tetromino}
    (hT₀ : T₀.cells ∈ P.parts) (hT₀p : (2 * i, 2 * j) ∈ T₀.cells) :
    T₀.IsWalkupValid ∧
      (T₀ = ⟨.d, (2 * i - 2, 2 * j)⟩ ∨ T₀ = ⟨.d, (2 * i - 1, 2 * j)⟩ ∨
       T₀ = ⟨.r, (2 * i, 2 * j - 2)⟩ ∨ T₀ = ⟨.r, (2 * i, 2 * j - 1)⟩) := by
  have h2m1 : (2 * i, 2 * j - 1) ∈ rectBoard W H :=
    rectBoard_downward_closed h20 (by omega) (by omega) (by omega) (by omega)
  rcases exists_tetromino_covering hP h2m1 with ⟨T₂, hT₂, hT₂p⟩
  have hv₂ : T₂.IsWalkupValid := ih hP T₂ hT₂ ⟨(2 * i, 2 * j - 1), hT₂p, by omega⟩
  have hT₂_cases : T₂ = ⟨.r, (2 * i, 2 * j - 1)⟩ ∨ T₂ = ⟨.r, (2 * i, 2 * j - 2)⟩ ∨
      T₂ = ⟨.u, (2 * i - 1, 2 * j - 2)⟩ ∨ T₂ = ⟨.u, (2 * i - 2, 2 * j - 2)⟩ := by
    have hs := mem_shift_of_mem T₂ i j 0 (-1) (by simpa [sub_eq_add_neg] using hT₂p)
    have hres := decide_odd_step_T2 _ hs _ (mod2_mem_list i) _ (mod2_mem_list j)
      (by omega) ((isWalkupValid_iff_shift T₂ i j).mp hv₂)
    rcases hres with h | h | h | h <;> have ht' := eq_of_shift_eq h
    · left; simpa [sub_eq_add_neg] using ht'
    · right; left; simpa [sub_eq_add_neg] using ht'
    · right; right; left; simpa [sub_eq_add_neg] using ht'
    · right; right; right; simpa [sub_eq_add_neg] using ht'
  have h_u_case : ∀ a₂, (a₂ = 2 * i - 1 ∨ a₂ = 2 * i - 2) →
      T₂ = ⟨.u, (a₂, 2 * j - 2)⟩ →
      T₀.IsWalkupValid ∧
        (T₀ = ⟨.d, (2 * i - 2, 2 * j)⟩ ∨ T₀ = ⟨.d, (2 * i - 1, 2 * j)⟩ ∨
         T₀ = ⟨.r, (2 * i, 2 * j - 2)⟩ ∨ T₀ = ⟨.r, (2 * i, 2 * j - 1)⟩) := by
    rintro a₂ ha₂ rfl
    have hm11_T₂ : (2 * i - 1, 2 * j - 1) ∈ (⟨.u, (a₂, 2 * j - 2)⟩ : Tetromino).cells := by
      rw [mem_cells_u, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rcases ha₂ with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hi1 : 1 ≤ i := by
      have := (mem_rectBoard.mp (P.subset hT₂ hm11_T₂)).1; omega
    have h1m0 : (2 * i - 1, 2 * j) ∈ rectBoard W H :=
      rectBoard_downward_closed h20 (by omega) (by omega) (by omega) (by omega)
    rcases exists_tetromino_covering hP h1m0 with ⟨T₁, hT₁, hT₁p⟩
    have hv₁ : T₁.IsWalkupValid := ih hP T₁ hT₁ ⟨(2 * i - 1, 2 * j), hT₁p, by omega⟩
    have hT₁_cases : T₁ = ⟨.d, (2 * i - 1, 2 * j)⟩ ∨ T₁ = ⟨.d, (2 * i - 2, 2 * j)⟩ ∨
        T₁ = ⟨.l, (2 * i - 2, 2 * j - 1)⟩ ∨ T₁ = ⟨.l, (2 * i - 2, 2 * j - 2)⟩ := by
      have hs := mem_shift_of_mem T₁ i j (-1) 0 (by simpa [sub_eq_add_neg] using hT₁p)
      have hres := decide_odd_step_T1 _ hs _ (mod2_mem_list i) _ (mod2_mem_list j)
        (by omega) ((isWalkupValid_iff_shift T₁ i j).mp hv₁)
      rcases hres with h | h | h | h <;> have ht' := eq_of_shift_eq h
      · left; simpa [sub_eq_add_neg] using ht'
      · right; left; simpa [sub_eq_add_neg] using ht'
      · right; right; left; simpa [sub_eq_add_neg] using ht'
      · right; right; right; simpa [sub_eq_add_neg] using ht'
    rcases hT₁_cases with rfl | rfl | rfl | rfl
    · have hEq : T₀ = ⟨.d, (2 * i - 1, 2 * j)⟩ :=
        eq_of_mem_tetromino_parts hT₀ hT₁ hT₀p (by simp)
      subst hEq; exact ⟨hv₁, by simp⟩
    · have hEq : T₀ = ⟨.d, (2 * i - 2, 2 * j)⟩ :=
        eq_of_mem_tetromino_parts hT₀ hT₁ hT₀p (by simp)
      subst hEq; exact ⟨hv₁, by simp⟩
    · have hm1 : (2 * i - 1, 2 * j - 1) ∈
          (⟨.l, (2 * i - 2, 2 * j - 1)⟩ : Tetromino).cells := by
        rw [mem_cells_l, Prod.mk.injEq]; exact Or.inl ⟨by omega, rfl⟩
      have hEq := eq_of_mem_tetromino_parts hT₁ hT₂ hm1 hm11_T₂
      cases hEq
    · have hm1 : (2 * i - 1, 2 * j - 1) ∈
          (⟨.l, (2 * i - 2, 2 * j - 2)⟩ : Tetromino).cells := by
        rw [mem_cells_l, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have hEq := eq_of_mem_tetromino_parts hT₁ hT₂ hm1 hm11_T₂
      cases hEq
  rcases hT₂_cases with rfl | rfl | rfl | rfl
  · have hEq : T₀ = ⟨.r, (2 * i, 2 * j - 1)⟩ :=
      eq_of_mem_tetromino_parts hT₀ hT₂ hT₀p (by simp)
    subst hEq; exact ⟨hv₂, by simp⟩
  · have hEq : T₀ = ⟨.r, (2 * i, 2 * j - 2)⟩ :=
      eq_of_mem_tetromino_parts hT₀ hT₂ hT₀p (by simp)
    subst hEq; exact ⟨hv₂, by simp⟩
  · exact h_u_case _ (Or.inl rfl) rfl
  · exact h_u_case _ (Or.inr rfl) rfl

private lemma odd_step_cover_even_even {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i + j = 2 * (m : ℤ) + 1)
    (h20 : (2 * i, 2 * j) ∈ rectBoard W H) {T₀ : Tetromino}
    (hT₀ : T₀.cells ∈ P.parts) (hT₀p : (2 * i, 2 * j) ∈ T₀.cells) :
    T₀.IsWalkupValid ∧
      (T₀ = ⟨.d, (2 * i - 2, 2 * j)⟩ ∨ T₀ = ⟨.d, (2 * i - 1, 2 * j)⟩ ∨
       T₀ = ⟨.r, (2 * i, 2 * j - 2)⟩ ∨ T₀ = ⟨.r, (2 * i, 2 * j - 1)⟩) := by
  by_cases hj1 : 1 ≤ j
  · exact odd_step_cover_even_even_aux ih hP hi hj1 hij h20 hT₀ hT₀p
  have hi1 : 1 ≤ i := by omega
  have hs := odd_step_cover_even_even_aux ih (isTetrominoTiling_swapRectFinpartition hP)
    (i := j) (j := i) hj hi1 (by omega)
    (by
      rcases mem_rectBoard.mp h20 with ⟨h1, h2, h3, h4⟩
      exact mem_rectBoard.mpr ⟨h3, h4, h1, h2⟩)
    ((mem_swapRectFinpartition_iff hP T₀).mpr hT₀)
    (by simpa [Tetromino.cells_swap] using Finset.mem_image_of_mem Prod.swap hT₀p)
  refine ⟨T₀.isWalkupValid_swap_iff.mp hs.1, ?_⟩
  rcases hs.2 with h | h | h | h <;>
    (have h' := congrArg Tetromino.swap h
     rw [Tetromino.swap_swap, Tetromino.swap_def] at h'
     simp only [TetrominoDir.swap_d, TetrominoDir.swap_r] at h'
     simp only [h', true_or, or_true])

private lemma decide_corner_t_no :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, -1)),
      hasCell s (0, 0) = true → hasCell s (1, 0) = true →
        hasCell s (1, -1) = false ∧ hasCell s (1, -2) = false := by
  decide

private lemma decide_corner_T3_h22_wv :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, -1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 0 →
        isWalkupShift ri rj s = true → hasCell s (1, -3) = true →
          hasCell s (0, -1) = false → hasCell s (0, 0) = false →
          hasCell s (1, 0) = false → hasCell s (0, -2) = false →
            hasCell s (2, -1) = true := by
  decide

private lemma decide_corner_T3_h22_no :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, -1)),
      hasCell s (1, -3) = false →
      hasCell s (0, -1) = false → hasCell s (0, 0) = false →
      hasCell s (1, 0) = false → hasCell s (0, -2) = false →
        hasCell s (2, -1) = true := by
  decide

private lemma decide_corner_T2_no13 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, -2)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 0 →
        isWalkupShift ri rj s = true → hasCell s (1, -3) = true →
          hasCell s (0, -1) = false → hasCell s (0, 0) = false →
          hasCell s (0, -2) = false → False := by
  decide

private lemma decide_corner_T2_u :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, -2)),
      hasCell s (1, -3) = false → hasCell s (2, -1) = false →
      hasCell s (1, -1) = false → hasCell s (0, -1) = false →
      hasCell s (0, 0) = false → hasCell s (0, -2) = false →
        s = ⟨.u, (1, -3)⟩ := by
  decide

private lemma decide_corner_T3_final :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, -1)),
      hasCell s (1, -2) = true → hasCell s (2, -1) = true →
      hasCell s (0, -1) = false → hasCell s (0, 0) = false →
      hasCell s (0, -2) = false → hasCell s (1, 0) = true := by
  decide

private lemma odd_step_impossible_corner {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {a b : ℤ} (hab : a + b = 2 * (m : ℤ) + 2) (hb : 1 ≤ b)
    {t : Tetromino} (ht : t.cells ∈ P.parts)
    (hc1 : (2 * a, 2 * b - 1) ∈ t.cells) (hc2 : (2 * a, 2 * b) ∈ t.cells)
    (hc3 : (2 * a + 1, 2 * b) ∈ t.cells)
    (hrec : (⟨.u, (2 * a + 1, 2 * b - 3)⟩ : Tetromino).cells ∉ P.parts) : False := by
  have h21_mem := P.subset ht hc3
  have ha : 0 ≤ a := by rw [mem_rectBoard] at h21_mem; omega
  have h20_b : (2 * a, 2 * b - 2) ∈ rectBoard W H :=
    rectBoard_downward_closed h21_mem (by omega) (by omega) (by omega) (by omega)
  have h21_b : (2 * a + 1, 2 * b - 2) ∈ rectBoard W H :=
    rectBoard_downward_closed h21_mem (by omega) (by omega) (by omega) (by omega)
  have h21_1_b : (2 * a + 1, 2 * b - 1) ∈ rectBoard W H :=
    rectBoard_downward_closed h21_mem (by omega) (by omega) (by omega) (by omega)
  rcases exists_tetromino_covering hP h20_b with ⟨T₁, hT₁, hT₁p⟩
  have hT₁_cases := (odd_step_cover_even_even ih hP ha (by omega : 0 ≤ b - 1) (by omega)
    (by simpa [mul_sub] using h20_b) hT₁ (by simpa [mul_sub] using hT₁p)).2
  have hT₁_sub : T₁ = ⟨.d, (2 * a - 2, 2 * b - 2)⟩ ∨ T₁ = ⟨.r, (2 * a, 2 * b - 4)⟩ := by
    rcases hT₁_cases with rfl | rfl | rfl | rfl
    · left; exact tet_eq rfl rfl (by omega)
    · exact absurd (eq_of_mem_tetromino_parts hT₁ ht
        (by simp; omega) hc1)
        (fun hEq ↦ by subst hEq; simp at hc2; omega)
    · right; exact tet_eq rfl rfl (by omega)
    · exact absurd (eq_of_mem_tetromino_parts hT₁ ht
        (by simp; omega) hc1)
        (fun hEq ↦ by subst hEq; simp at hc2; omega)
  have hT₁_no21 : (2 * a + 1, 2 * b - 2) ∉ T₁.cells := by
    rcases hT₁_sub with rfl | rfl <;> simp [mem_cells_d, mem_cells_r] <;> omega
  rcases exists_tetromino_covering hP h21_b with ⟨T₂, hT₂, hT₂p⟩
  rcases exists_tetromino_covering hP h21_1_b with ⟨T₃, hT₃, hT₃p⟩
  have hT₂ne₁ : T₂ ≠ T₁ := fun h ↦ hT₁_no21 (h ▸ hT₂p)
  have ht_no : (2 * a + 1, 2 * b - 1) ∉ t.cells ∧ (2 * a + 1, 2 * b - 2) ∉ t.cells := by
    have hdis := decide_corner_t_no _
      (mem_shift_of_mem t a b 0 (-1) (by simpa [sub_eq_add_neg] using hc1))
      (mem_hasCell 0 0 (by simpa using hc2)) (mem_hasCell 1 0 (by simpa using hc3))
    refine ⟨?_, ?_⟩
    · simpa [sub_eq_add_neg] using not_mem_of_hasCell_false hdis.1
    · simpa [sub_eq_add_neg] using not_mem_of_hasCell_false hdis.2
  have hT₃_no_c1 : (2 * a, 2 * b - 1) ∉ T₃.cells :=
    fun hm ↦ ht_no.1 (eq_of_mem_tetromino_parts ht hT₃ hc1 hm ▸ hT₃p)
  have hT₃_no_c2 : (2 * a, 2 * b) ∉ T₃.cells :=
    fun hm ↦ hT₃_no_c1 (eq_of_mem_tetromino_parts hT₃ ht hm hc2 ▸ hc1)
  have hT₃_no_c3 : (2 * a + 1, 2 * b) ∉ T₃.cells :=
    fun hm ↦ hT₃_no_c1 (eq_of_mem_tetromino_parts hT₃ ht hm hc3 ▸ hc1)
  have hT₃_no_T₁ : (2 * a, 2 * b - 2) ∉ T₃.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT₃ hT₁ hm hT₁p
    subst hEq
    rcases hT₁_sub with h | h <;> rw [h] at hT₃p <;>
      simp [mem_cells_d, mem_cells_r] at hT₃p <;> omega
  have hT₃_22 : (2 * a + 2, 2 * b - 1) ∈ T₃.cells := by
    have hs := mem_shift_of_mem T₃ a b 1 (-1) (by simpa [sub_eq_add_neg] using hT₃p)
    have hn01 := not_mem_hasCell 0 (-1) (by simpa [sub_eq_add_neg] using hT₃_no_c1)
    have hn00 := not_mem_hasCell 0 0 (by simpa using hT₃_no_c2)
    have hn10 := not_mem_hasCell 1 0 (by simpa using hT₃_no_c3)
    have hn02 := not_mem_hasCell 0 (-2) (by simpa [sub_eq_add_neg] using hT₃_no_T₁)
    by_cases h13 : (2 * a + 1, 2 * b - 3) ∈ T₃.cells
    · have hb13 : 0 ≤ 2 * b - 3 := (mem_rectBoard.mp (P.subset hT₃ h13)).2.2.1
      have hv := ih hP T₃ hT₃ ⟨(2 * a + 1, 2 * b - 3), h13, by omega⟩
      have hres := decide_corner_T3_h22_wv _ hs _ (mod2_mem_list a) _ (mod2_mem_list b)
        (by omega) ((isWalkupValid_iff_shift T₃ a b).mp hv)
        (mem_hasCell 1 (-3) (by simpa [sub_eq_add_neg] using h13)) hn01 hn00 hn10 hn02
      simpa [sub_eq_add_neg] using mem_of_hasCell_true hres
    · have hres := decide_corner_T3_h22_no _ hs
        (not_mem_hasCell 1 (-3) (by simpa [sub_eq_add_neg] using h13)) hn01 hn00 hn10 hn02
      simpa [sub_eq_add_neg] using mem_of_hasCell_true hres
  have hT₂_no_c1 : (2 * a, 2 * b - 1) ∉ T₂.cells :=
    fun hm ↦ ht_no.2 (eq_of_mem_tetromino_parts ht hT₂ hc1 hm ▸ hT₂p)
  have hT₂_no_c2 : (2 * a, 2 * b) ∉ T₂.cells :=
    fun hm ↦ hT₂_no_c1 (eq_of_mem_tetromino_parts hT₂ ht hm hc2 ▸ hc1)
  have hT₂_no_T₁ : (2 * a, 2 * b - 2) ∉ T₂.cells :=
    fun hm ↦ hT₂ne₁ (eq_of_mem_tetromino_parts hT₂ hT₁ hm hT₁p)
  have hT₂_eq_T₃ : T₂ = T₃ := by
    have hs := mem_shift_of_mem T₂ a b 1 (-2) (by simpa [sub_eq_add_neg] using hT₂p)
    have hn01 := not_mem_hasCell 0 (-1) (by simpa [sub_eq_add_neg] using hT₂_no_c1)
    have hn00 := not_mem_hasCell 0 0 (by simpa using hT₂_no_c2)
    have hn02 := not_mem_hasCell 0 (-2) (by simpa [sub_eq_add_neg] using hT₂_no_T₁)
    have h13 : (2 * a + 1, 2 * b - 3) ∉ T₂.cells := by
      intro h13
      have hb13 : 0 ≤ 2 * b - 3 := (mem_rectBoard.mp (P.subset hT₂ h13)).2.2.1
      have hv := ih hP T₂ hT₂ ⟨(2 * a + 1, 2 * b - 3), h13, by omega⟩
      exact decide_corner_T2_no13 _ hs _ (mod2_mem_list a) _ (mod2_mem_list b) (by omega)
        ((isWalkupValid_iff_shift T₂ a b).mp hv)
        (mem_hasCell 1 (-3) (by simpa [sub_eq_add_neg] using h13)) hn01 hn00 hn02
    by_cases h22 : (2 * a + 2, 2 * b - 1) ∈ T₂.cells
    · exact eq_of_mem_tetromino_parts hT₂ hT₃ h22 hT₃_22
    · by_cases h11 : (2 * a + 1, 2 * b - 1) ∈ T₂.cells
      · exact eq_of_mem_tetromino_parts hT₂ hT₃ h11 hT₃p
      · exfalso
        have hT₂_u := eq_of_shift_eq (decide_corner_T2_u _ hs
          (not_mem_hasCell 1 (-3) (by simpa [sub_eq_add_neg] using h13))
          (not_mem_hasCell 2 (-1) (by simpa [sub_eq_add_neg] using h22))
          (not_mem_hasCell 1 (-1) (by simpa [sub_eq_add_neg] using h11))
          hn01 hn00 hn02)
        have hT₂_u' : T₂ = ⟨.u, (2 * a + 1, 2 * b - 3)⟩ := by
          simpa [sub_eq_add_neg] using hT₂_u
        exact hrec (hT₂_u' ▸ hT₂)
  exact hT₃_no_c3 (by
    have hm : (2 * a + 1, 2 * b - 2) ∈ T₃.cells := hT₂_eq_T₃ ▸ hT₂p
    have hres := decide_corner_T3_final _
      (mem_shift_of_mem T₃ a b 1 (-1) (by simpa [sub_eq_add_neg] using hT₃p))
      (mem_hasCell 1 (-2) (by simpa [sub_eq_add_neg] using hm))
      (mem_hasCell 2 (-1) (by simpa [sub_eq_add_neg] using hT₃_22))
      (not_mem_hasCell 0 (-1) (by simpa [sub_eq_add_neg] using hT₃_no_c1))
      (not_mem_hasCell 0 0 (by simpa using hT₃_no_c2))
      (not_mem_hasCell 0 (-2) (by simpa [sub_eq_add_neg] using hT₃_no_T₁))
    simpa using mem_of_hasCell_true hres)

private lemma odd_step_no_u_diag {m : ℕ} (ih : DiagInv (2 * m + 1)) :
    ∀ (n : ℕ) {W H : ℕ} {P : Finpartition (rectBoard W H)}, P.IsTetrominoTiling →
      ∀ a : ℤ, a + (n : ℤ) = 2 * (m : ℤ) + 2 →
        (⟨.u, (2 * a - 1, 2 * (n : ℤ) - 1)⟩ : Tetromino).cells ∉ P.parts
  | 0, W, H, P, _, a, _, hmem => by
    have h0 := (mem_rectBoard.mp (P.subset hmem (by simp : (2 * a, 2 * (0 : ℤ) - 1) ∈ _))).2.2.1
    omega
  | n + 1, W, H, P, hP, a, hab, hmem =>
    odd_step_impossible_corner ih hP (a := a) (b := (n + 1 : ℤ))
      (by exact_mod_cast hab) (by omega) hmem
      (by simp) (by simp)
      (by simp only [mem_cells_u, Prod.mk.injEq]; omega)
      (by
        have hstep : (⟨.u, (2 * a + 1, 2 * ((n + 1 : ℕ) : ℤ) - 3)⟩ : Tetromino) =
            ⟨.u, (2 * (a + 1) - 1, 2 * (n : ℤ) - 1)⟩ :=
          tet_eq rfl (by omega) (by omega)
        change (⟨.u, (2 * a + 1, 2 * ((n + 1 : ℕ) : ℤ) - 3)⟩ : Tetromino).cells ∉ P.parts
        rw [hstep]
        exact odd_step_no_u_diag ih n hP (a + 1) (by omega))

private lemma decide_vb_11_or_20 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, -1)),
      s ≠ ⟨.u, (-1, -1)⟩ → s ≠ ⟨.l, (-1, -1)⟩ →
      hasCell s (0, 0) = true → hasCell s (1, 0) = false →
        hasCell s (-1, -1) = true ∨ hasCell s (0, -2) = true := by
  decide

private lemma decide_vb_h11 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, -1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 0 →
        isWalkupShift ri rj s = true →
          hasCell s (0, 0) = true → hasCell s (-1, -1) = true → False := by
  decide

private lemma decide_vb_h20 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, -1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 0 →
        isWalkupShift ri rj s = true →
          hasCell s (0, 0) = true → hasCell s (0, -2) = true → False := by
  decide

private lemma odd_step_no_vert_bridge {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {a b : ℤ} (hab : a + b = 2 * (m : ℤ) + 2) {t : Tetromino} (ht : t.cells ∈ P.parts)
    (hc1 : (2 * a, 2 * b - 1) ∈ t.cells) (hc2 : (2 * a, 2 * b) ∈ t.cells) : False := by
  have hmem := mem_rectBoard.mp (P.subset ht hc1)
  have hb : 1 ≤ b := by omega
  have ha : 0 ≤ a := by omega
  have hno_u : (⟨.u, (2 * a - 1, 2 * b - 1)⟩ : Tetromino).cells ∉ P.parts := by
    have hno := odd_step_no_u_diag ih b.toNat hP a (by omega)
    have hb_eq : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg (by omega)
    rwa [hb_eq] at hno
  have hno_l : (⟨.l, (2 * a - 1, 2 * b - 1)⟩ : Tetromino).cells ∉ P.parts := by
    intro hl
    have hs := odd_step_no_u_diag ih a.toNat
      (isTetrominoTiling_swapRectFinpartition hP) b (by omega)
    have ha_eq : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha
    rw [ha_eq] at hs
    have hsw : (⟨.l, (2 * a - 1, 2 * b - 1)⟩ : Tetromino).swap =
        ⟨.u, (2 * b - 1, 2 * a - 1)⟩ := rfl
    exact hs (hsw ▸ (mem_swapRectFinpartition_iff hP _).mpr hl)
  have hnot_u : t ≠ ⟨.u, (2 * a - 1, 2 * b - 1)⟩ := fun h ↦ hno_u (h ▸ ht)
  have hnot_l : t ≠ ⟨.l, (2 * a - 1, 2 * b - 1)⟩ := fun h ↦ hno_l (h ▸ ht)
  by_cases hc3 : (2 * a + 1, 2 * b) ∈ t.cells
  · refine odd_step_impossible_corner ih hP hab hb ht hc1 hc2 hc3 ?_
    have hno_u' := odd_step_no_u_diag ih (b - 1).toNat hP (a + 1) (by omega)
    have hb1_eq : (((b - 1).toNat : ℕ) : ℤ) = b - 1 := Int.toNat_of_nonneg (by omega)
    rw [hb1_eq] at hno_u'
    have hstep : (⟨.u, (2 * a + 1, 2 * b - 3)⟩ : Tetromino) =
        ⟨.u, (2 * (a + 1) - 1, 2 * (b - 1) - 1)⟩ :=
      tet_eq rfl (by omega) (by omega)
    rwa [hstep]
  · have hs := mem_shift_of_mem t a b 0 (-1) (by simpa [sub_eq_add_neg] using hc1)
    have hc2_s := mem_hasCell 0 0 (by simpa using hc2)
    have h_11_or_20 : (2 * a - 1, 2 * b - 1) ∈ t.cells ∨ (2 * a, 2 * b - 2) ∈ t.cells := by
      have hnu : t.translate (-(2 * a), -(2 * b)) ≠ ⟨.u, (-1, -1)⟩ := fun h ↦ hnot_u (by
        have ht' := eq_of_shift_eq h; simpa [sub_eq_add_neg] using ht')
      have hnl : t.translate (-(2 * a), -(2 * b)) ≠ ⟨.l, (-1, -1)⟩ := fun h ↦ hnot_l (by
        have ht' := eq_of_shift_eq h; simpa [sub_eq_add_neg] using ht')
      rcases decide_vb_11_or_20 _ hs hnu hnl hc2_s
          (not_mem_hasCell 1 0 (by simpa using hc3)) with h11 | h20
      · left; simpa [sub_eq_add_neg] using mem_of_hasCell_true h11
      · right; simpa [sub_eq_add_neg] using mem_of_hasCell_true h20
    rcases h_11_or_20 with h11 | h20
    · have hv := ih hP t ht ⟨(2 * a - 1, 2 * b - 1), h11, by omega⟩
      exact decide_vb_h11 _ hs _ (mod2_mem_list a) _ (mod2_mem_list b) (by omega)
        ((isWalkupValid_iff_shift t a b).mp hv) hc2_s
        (mem_hasCell (-1) (-1) (by simpa [sub_eq_add_neg] using h11))
    · have hb20 : (2 * a, 2 * b - 2) ∈ rectBoard W H :=
        rectBoard_downward_closed (P.subset ht hc2) (by omega) (by omega) (by omega) (by omega)
      have hv := (odd_step_cover_even_even ih hP ha (by omega : 0 ≤ b - 1) (by omega)
        (by simpa [mul_sub] using hb20) ht (by simpa [mul_sub] using h20)).1
      exact decide_vb_h20 _ hs _ (mod2_mem_list a) _ (mod2_mem_list b) (by omega)
        ((isWalkupValid_iff_shift t a b).mp hv) hc2_s
        (mem_hasCell 0 (-2) (by simpa [sub_eq_add_neg] using h20))

private lemma decide_t3_h1_m1 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, 0)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = true → hasCell s (1, -1) = true →
          hasCell s (0, 0) = false → hasCell s (0, 1) = false →
          hasCell s (1, 1) = false → hasCell s (2, 1) = false → False := by
  decide

private lemma decide_t3_h0_m1 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, 0)),
      hasCell s (0, -1) = true → hasCell s (1, -1) = false → hasCell s (0, 0) = false → False := by
  decide

private lemma decide_t3_rem :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, 0)),
      hasCell s (1, -1) = false → hasCell s (0, -1) = false →
      hasCell s (0, 0) = false → hasCell s (0, 1) = false →
      hasCell s (1, 1) = false → hasCell s (2, 1) = false →
        hasCell s (2, -1) = true ∧ hasCell s (2, 0) = true := by
  decide

private lemma odd_step_local_vert_t3 {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {i j : ℤ} (hij : i + j = 2 * (m : ℤ) + 1)
    {T₃ : Tetromino} (hT₃ : T₃.cells ∈ P.parts) (hT₃p : (2 * i + 1, 2 * j) ∈ T₃.cells)
    (hT₃_no_00 : (2 * i, 2 * j) ∉ T₃.cells) (hT₃_no_01 : (2 * i, 2 * j + 1) ∉ T₃.cells)
    (hT₃_no_11 : (2 * i + 1, 2 * j + 1) ∉ T₃.cells)
    (hT₃_no_21 : (2 * i + 2, 2 * j + 1) ∉ T₃.cells)
    (hT₃_no_vb : ¬((2 * i + 2, 2 * j - 1) ∈ T₃.cells ∧ (2 * i + 2, 2 * j) ∈ T₃.cells)) :
    False := by
  have hs := mem_shift_of_mem T₃ i j 1 0 (by simpa using hT₃p)
  have hn00 := not_mem_hasCell 0 0 (by simpa using hT₃_no_00)
  have hn01 := not_mem_hasCell 0 1 (by simpa using hT₃_no_01)
  have hn11 := not_mem_hasCell 1 1 hT₃_no_11
  have hn21 := not_mem_hasCell 2 1 hT₃_no_21
  by_cases h1_m1 : (2 * i + 1, 2 * j - 1) ∈ T₃.cells
  · have hj1 : 0 ≤ 2 * j - 1 := (mem_rectBoard.mp (P.subset hT₃ h1_m1)).2.2.1
    have hv := ih hP T₃ hT₃ ⟨(2 * i + 1, 2 * j - 1), h1_m1, by omega⟩
    exact decide_t3_h1_m1 _ hs _ (mod2_mem_list i) _ (mod2_mem_list j) (by omega)
      ((isWalkupValid_iff_shift T₃ i j).mp hv)
      (mem_hasCell 1 (-1) (by simpa [sub_eq_add_neg] using h1_m1)) hn00 hn01 hn11 hn21
  · by_cases h0_m1 : (2 * i, 2 * j - 1) ∈ T₃.cells
    · exact decide_t3_h0_m1 _ hs (mem_hasCell 0 (-1) (by simpa [sub_eq_add_neg] using h0_m1))
        (not_mem_hasCell 1 (-1) (by simpa [sub_eq_add_neg] using h1_m1)) hn00
    · have hres := decide_t3_rem _ hs
        (not_mem_hasCell 1 (-1) (by simpa [sub_eq_add_neg] using h1_m1))
        (not_mem_hasCell 0 (-1) (by simpa [sub_eq_add_neg] using h0_m1)) hn00 hn01 hn11 hn21
      refine hT₃_no_vb ⟨?_, ?_⟩
      · simpa [sub_eq_add_neg] using mem_of_hasCell_true hres.1
      · simpa using mem_of_hasCell_true hres.2

private lemma decide_lv_T0 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, 0)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = true → hasCell s (0, 1) = false →
          hasCell s (1, 0) = false ∧ hasCell s (1, 1) = false := by
  decide

private lemma decide_lv_t_cases :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, 1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = false → hasCell s (0, 0) = false →
          ¬(hasCell s (-1, 2) = true ∧ hasCell s (0, 2) = true) →
          hasCell s (-2, 1) = false → hasCell s (-1, 0) = false → hasCell s (-1, 1) = false →
            s = ⟨.d, (0, 1)⟩ ∨ s = ⟨.r, (0, 1)⟩ := by
  decide

private lemma decide_lv_T4_1m1 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, 1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = true → hasCell s (1, -1) = true →
          hasCell s (0, 0) = false → hasCell s (0, 1) = false →
          hasCell s (1, 2) = false → hasCell s (0, 2) = false → False := by
  decide

private lemma decide_lv_T4_21_no10 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, 1)),
      hasCell s (0, 0) = false → hasCell s (0, 1) = false →
      hasCell s (1, 2) = false → hasCell s (0, 2) = false → hasCell s (1, -1) = false →
        hasCell s (2, 1) = true ∧ hasCell s (1, 0) = false := by
  decide

private lemma odd_step_local_vert {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i + j = 2 * (m : ℤ) + 1)
    {T₀ t : Tetromino} (hT₀ : T₀.cells ∈ P.parts) (ht : t.cells ∈ P.parts)
    (hT₀_valid : T₀.IsWalkupValid) (hT₀_00 : (2 * i, 2 * j) ∈ T₀.cells)
    (ht01 : (2 * i, 2 * j + 1) ∈ t.cells) (hnv : ¬ t.IsWalkupValid)
    (hge : ∀ q ∈ t.cells, 2 * (m : ℤ) + 1 ≤ q.1 / 2 + q.2 / 2) : False := by
  have hne : t ≠ T₀ := fun h ↦ hnv (h ▸ hT₀_valid)
  have h00_not : (2 * i, 2 * j) ∉ t.cells :=
    fun hm ↦ hne (eq_of_mem_tetromino_parts ht hT₀ hm hT₀_00)
  have hT₀_no_01 : (2 * i, 2 * j + 1) ∉ T₀.cells :=
    fun hm ↦ hne (eq_of_mem_tetromino_parts ht hT₀ ht01 hm)
  have hT₀_no : (2 * i + 1, 2 * j) ∉ T₀.cells ∧ (2 * i + 1, 2 * j + 1) ∉ T₀.cells := by
    have hres := decide_lv_T0 _ (mem_shift_of_mem T₀ i j 0 0 (by simpa using hT₀_00))
      _ (mod2_mem_list i) _ (mod2_mem_list j) (by omega)
      ((isWalkupValid_iff_shift T₀ i j).mp hT₀_valid)
      (not_mem_hasCell 0 1 (by simpa using hT₀_no_01))
    refine ⟨?_, ?_⟩
    · simpa using not_mem_of_hasCell_false hres.1
    · exact not_mem_of_hasCell_false hres.2
  have h_bridge : ¬((2 * i - 1, 2 * j + 2) ∈ t.cells ∧ (2 * i, 2 * j + 2) ∈ t.cells) := by
    intro hb
    refine odd_step_no_vert_bridge ih (isTetrominoTiling_swapRectFinpartition hP)
      (a := j + 1) (b := i) (by omega) ((mem_swapRectFinpartition_iff hP _).mpr ht) ?_ ?_
    · rw [Tetromino.cells_swap]
      exact Finset.mem_image.mpr
        ⟨(2 * i - 1, 2 * j + 2), hb.1, Prod.ext (by simp only [Prod.fst_swap]; omega) rfl⟩
    · rw [Tetromino.cells_swap]
      exact Finset.mem_image.mpr
        ⟨(2 * i, 2 * j + 2), hb.2, Prod.ext (by simp only [Prod.fst_swap]; omega) rfl⟩
  have h_bridge_s : ¬(hasCell (t.translate (-(2 * i), -(2 * j))) (-1, 2) = true ∧
      hasCell (t.translate (-(2 * i), -(2 * j))) (0, 2) = true) := by
    rintro ⟨h1, h2⟩
    refine h_bridge ⟨?_, ?_⟩
    · simpa [sub_eq_add_neg] using mem_of_hasCell_true h1
    · simpa using mem_of_hasCell_true h2
  have ht_cases : t = ⟨.d, (2 * i, 2 * j + 1)⟩ ∨ t = ⟨.r, (2 * i, 2 * j + 1)⟩ := by
    have hres := decide_lv_t_cases _ (mem_shift_of_mem t i j 0 1 (by simpa using ht01))
      _ (mod2_mem_list i) _ (mod2_mem_list j) (by omega)
      ((not_isWalkupValid_iff_shift t i j).mp hnv)
      (not_mem_hasCell 0 0 (by simpa using h00_not)) h_bridge_s
      (ge_diag_shift_all ht hge hij.symm (-2) 1 (by omega))
      (ge_diag_shift_all ht hge hij.symm (-1) 0 (by omega))
      (ge_diag_shift_all ht hge hij.symm (-1) 1 (by omega))
    rcases hres with h | h <;> have ht' := eq_of_shift_eq h
    · left; simpa using ht'
    · right; simpa using ht'
  have hT₄_exists : ∃ T₄ : Tetromino, T₄.cells ∈ P.parts ∧
      (2 * i + 1, 2 * j + 1) ∈ T₄.cells ∧ (2 * i + 2, 2 * j + 1) ∈ T₄.cells ∧
      (2 * i + 1, 2 * j) ∉ T₄.cells := by
    rcases ht_cases with rfl | rfl
    · refine ⟨⟨.d, (2 * i, 2 * j + 1)⟩, ht, by simp, by simp, ?_⟩
      simp [mem_cells_d]; omega
    · have h12_mem := P.subset ht
        (by simp; omega : (2 * i + 1, 2 * j + 2) ∈ _)
      have h11_b : (2 * i + 1, 2 * j + 1) ∈ rectBoard W H :=
        rectBoard_downward_closed h12_mem (by omega) (by omega) (by omega) (by omega)
      rcases exists_tetromino_covering hP h11_b with ⟨T₄, hT₄, hT₄p⟩
      have hT₄_no_00 : (2 * i, 2 * j) ∉ T₄.cells := fun hm ↦
        hT₀_no.2 ((eq_of_mem_tetromino_parts hT₄ hT₀ hm hT₀_00) ▸ hT₄p)
      have hT₄_no_01 : (2 * i, 2 * j + 1) ∉ T₄.cells := fun hm ↦ by
        have hEq := eq_of_mem_tetromino_parts hT₄ ht hm ht01
        subst hEq; simp at hT₄p
      have hT₄_no_12 : (2 * i + 1, 2 * j + 2) ∉ T₄.cells := fun hm ↦ by
        have hEq := eq_of_mem_tetromino_parts hT₄ ht hm (by simp; omega)
        subst hEq; simp at hT₄p
      have hT₄_no_02 : (2 * i, 2 * j + 2) ∉ T₄.cells := fun hm ↦ by
        have hEq := eq_of_mem_tetromino_parts hT₄ ht hm (by simp; omega)
        subst hEq; simp at hT₄p
      have hs₄ := mem_shift_of_mem T₄ i j 1 1 hT₄p
      have hn00 := not_mem_hasCell 0 0 (by simpa using hT₄_no_00)
      have hn01 := not_mem_hasCell 0 1 (by simpa using hT₄_no_01)
      have hn12 := not_mem_hasCell 1 2 hT₄_no_12
      have hn02 := not_mem_hasCell 0 2 (by simpa using hT₄_no_02)
      have hT₄_1m1 : (2 * i + 1, 2 * j - 1) ∉ T₄.cells := by
        intro h1_m1
        have hj1 : 0 ≤ 2 * j - 1 := (mem_rectBoard.mp (P.subset hT₄ h1_m1)).2.2.1
        have hv := ih hP T₄ hT₄ ⟨(2 * i + 1, 2 * j - 1), h1_m1, by omega⟩
        exact decide_lv_T4_1m1 _ hs₄ _ (mod2_mem_list i) _ (mod2_mem_list j) (by omega)
          ((isWalkupValid_iff_shift T₄ i j).mp hv)
          (mem_hasCell 1 (-1) (by simpa [sub_eq_add_neg] using h1_m1)) hn00 hn01 hn12 hn02
      have hres := decide_lv_T4_21_no10 _ hs₄ hn00 hn01 hn12 hn02
        (not_mem_hasCell 1 (-1) (by simpa [sub_eq_add_neg] using hT₄_1m1))
      refine ⟨T₄, hT₄, hT₄p, ?_, ?_⟩
      · exact mem_of_hasCell_true hres.1
      · simpa using not_mem_of_hasCell_false hres.2
  rcases hT₄_exists with ⟨T₄, hT₄, hT₄_11, hT₄_21, hT₄_no_10⟩
  have h21_mem := P.subset hT₄ hT₄_21
  have h10_b : (2 * i + 1, 2 * j) ∈ rectBoard W H :=
    rectBoard_downward_closed h21_mem (by omega) (by omega) (by omega) (by omega)
  rcases exists_tetromino_covering hP h10_b with ⟨T₃, hT₃, hT₃p⟩
  have hT₃_no_00 : (2 * i, 2 * j) ∉ T₃.cells :=
    fun hm ↦ hT₀_no.1 ((eq_of_mem_tetromino_parts hT₃ hT₀ hm hT₀_00) ▸ hT₃p)
  have hT₃_no_01 : (2 * i, 2 * j + 1) ∉ T₃.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT₃ ht hm ht01
    subst hEq
    rcases ht_cases with h | h <;> rw [h] at hT₃p <;>
      simp [mem_cells_d, mem_cells_r] at hT₃p <;> omega
  have hT₃_no_11 : (2 * i + 1, 2 * j + 1) ∉ T₃.cells :=
    fun hm ↦ hT₄_no_10 ((eq_of_mem_tetromino_parts hT₃ hT₄ hm hT₄_11) ▸ hT₃p)
  have hT₃_no_21 : (2 * i + 2, 2 * j + 1) ∉ T₃.cells :=
    fun hm ↦ hT₄_no_10 ((eq_of_mem_tetromino_parts hT₃ hT₄ hm hT₄_21) ▸ hT₃p)
  have hT₃_no_vb : ¬((2 * i + 2, 2 * j - 1) ∈ T₃.cells ∧ (2 * i + 2, 2 * j) ∈ T₃.cells) :=
    fun h ↦ odd_step_no_vert_bridge ih hP (a := i + 1) (b := j) (by omega) hT₃
      (by simpa [mul_add] using h.1) (by simpa [mul_add] using h.2)
  exact odd_step_local_vert_t3 ih hP hij hT₃ hT₃p
    hT₃_no_00 hT₃_no_01 hT₃_no_11 hT₃_no_21 hT₃_no_vb

private lemma decide_valid_01 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, 1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = true → hasCell s (1, 0) = true := by
  decide

private lemma odd_step_valid_01 {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i + j = 2 * (m : ℤ) + 1)
    {t : Tetromino} (ht : t.cells ∈ P.parts) (ht01 : (2 * i, 2 * j + 1) ∈ t.cells) :
    t.IsWalkupValid ∧ (2 * i + 1, 2 * j) ∈ t.cells := by
  have hv : t.IsWalkupValid := by
    by_cases hex : ∃ q ∈ t.cells, q.1 / 2 + q.2 / 2 < 2 * (m : ℤ) + 1
    · exact ih hP t ht hex
    push Not at hex
    by_contra hnv
    have h20 : (2 * i, 2 * j) ∈ rectBoard W H :=
      rectBoard_downward_closed (P.subset ht ht01) (by omega) (by omega) (by omega) (by omega)
    rcases exists_tetromino_covering hP h20 with ⟨T₀, hT₀, hT₀p⟩
    have hv₀ := (odd_step_cover_even_even ih hP hi hj hij h20 hT₀ hT₀p).1
    exact odd_step_local_vert ih hP hi hj hij hT₀ ht hv₀ hT₀p ht01 hnv hex
  refine ⟨hv, ?_⟩
  have hres := decide_valid_01 _ (mem_shift_of_mem t i j 0 1 (by simpa using ht01))
    _ (mod2_mem_list i) _ (mod2_mem_list j) (by omega) ((isWalkupValid_iff_shift t i j).mp hv)
  simpa using mem_of_hasCell_true hres

private lemma decide_forced_u :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (2, 0)),
      ¬(hasCell s (2, -1) = true ∧ hasCell s (2, 0) = true) →
      hasCell s (1, 0) = false → hasCell s (1, 1) = false →
      hasCell s (2, 1) = false → hasCell s (3, 1) = false →
        s = ⟨.u, (2, -1)⟩ := by
  decide

private lemma odd_step_forced_u {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {i j : ℤ} (hij : i + j = 2 * (m : ℤ) + 1)
    {T₂ : Tetromino} (hT₂ : T₂.cells ∈ P.parts) (hT₂p : (2 * i + 2, 2 * j) ∈ T₂.cells)
    (h10 : (2 * i + 1, 2 * j) ∉ T₂.cells) (h11 : (2 * i + 1, 2 * j + 1) ∉ T₂.cells)
    (h21 : (2 * i + 2, 2 * j + 1) ∉ T₂.cells) (h31 : (2 * i + 3, 2 * j + 1) ∉ T₂.cells) :
    T₂ = ⟨.u, (2 * i + 2, 2 * j - 1)⟩ := by
  have hvb : ¬((2 * i + 2, 2 * j - 1) ∈ T₂.cells ∧ (2 * i + 2, 2 * j) ∈ T₂.cells) :=
    fun h ↦ odd_step_no_vert_bridge ih hP (a := i + 1) (b := j) (by omega) hT₂
      (by simpa [mul_add] using h.1) (by simpa [mul_add] using h.2)
  have hvb_s : ¬(hasCell (T₂.translate (-(2 * i), -(2 * j))) (2, -1) = true ∧
      hasCell (T₂.translate (-(2 * i), -(2 * j))) (2, 0) = true) := by
    rintro ⟨h1, h2⟩
    refine hvb ⟨?_, ?_⟩
    · rw [hasCell, decide_eq_true_eq, ← mem_translate_iff_offset] at h1
      simpa [sub_eq_add_neg] using h1
    · rw [hasCell, decide_eq_true_eq, ← mem_translate_iff_offset] at h2
      simpa using h2
  have ht' := eq_of_shift_eq (decide_forced_u _
    (mem_shift_of_mem T₂ i j 2 0 (by simpa using hT₂p)) hvb_s
    (not_mem_hasCell 1 0 (by simpa using h10)) (not_mem_hasCell 1 1 h11)
    (not_mem_hasCell 2 1 h21) (not_mem_hasCell 3 1 h31))
  simpa [sub_eq_add_neg] using ht'

private lemma decide_no_u_shifted_T1 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (0, 1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = true → hasCell s (1, 0) = true → hasCell s (1, 1) = false →
          hasCell s (2, 1) = false ∧ hasCell s (2, 0) = false := by
  decide

private lemma decide_no_u_shifted_T'2 :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (2, 1)),
      ¬(hasCell s (2, -1) = true ∧ hasCell s (2, 0) = true) →
      hasCell s (1, 1) = false → hasCell s (1, 2) = false →
      hasCell s (2, 2) = false → hasCell s (1, 0) = false →
        s = ⟨.d, (2, 1)⟩ ∨ s = ⟨.l, (2, 0)⟩ ∨ s = ⟨.u, (2, 0)⟩ := by
  decide

private lemma odd_step_no_u_shifted {m : ℕ} (ih : DiagInv (2 * m + 1)) :
    ∀ (n : ℕ) {W H : ℕ} {P : Finpartition (rectBoard W H)}, P.IsTetrominoTiling →
      ∀ i : ℤ, 0 ≤ i → i + (n : ℤ) = 2 * (m : ℤ) + 1 →
        (⟨.u, (2 * i, 2 * (n : ℤ) + 1)⟩ : Tetromino).cells ∉ P.parts := by
  intro n W H P hP i hi hin hmem
  have h22_mem := P.subset hmem
    (by simp; omega : (2 * i + 2, 2 * (n : ℤ) + 2) ∈ _)
  have h01_b : (2 * i, 2 * (n : ℤ) + 1) ∈ rectBoard W H :=
    rectBoard_downward_closed h22_mem (by omega) (by omega) (by omega) (by omega)
  have h21_b : (2 * i + 2, 2 * (n : ℤ) + 1) ∈ rectBoard W H :=
    rectBoard_downward_closed h22_mem (by omega) (by omega) (by omega) (by omega)
  have h20_b : (2 * i + 2, 2 * (n : ℤ)) ∈ rectBoard W H :=
    rectBoard_downward_closed h22_mem (by omega) (by omega) (by omega) (by omega)
  rcases exists_tetromino_covering hP h01_b with ⟨T₁, hT₁, hT₁p⟩
  obtain ⟨hv₁, hT₁_10⟩ := odd_step_valid_01 ih hP hi (by omega) hin hT₁ hT₁p
  have hT₁_ne : T₁ ≠ ⟨.u, (2 * i, 2 * (n : ℤ) + 1)⟩ :=
    fun h ↦ by subst h; simp only [mem_cells_u, Prod.mk.injEq] at hT₁p; omega
  have hT₁_no_11 : (2 * i + 1, 2 * (n : ℤ) + 1) ∉ T₁.cells :=
    fun hm ↦ hT₁_ne (eq_of_mem_tetromino_parts hT₁ hmem hm (by simp))
  have hT₁_no : (2 * i + 2, 2 * (n : ℤ) + 1) ∉ T₁.cells ∧
      (2 * i + 2, 2 * (n : ℤ)) ∉ T₁.cells := by
    have hres := decide_no_u_shifted_T1 _ (mem_shift_of_mem T₁ i n 0 1 (by simpa using hT₁p))
      _ (mod2_mem_list i) _ (mod2_mem_list n) (by omega)
      ((isWalkupValid_iff_shift T₁ i n).mp hv₁)
      (mem_hasCell 1 0 (by simpa using hT₁_10)) (not_mem_hasCell 1 1 hT₁_no_11)
    exact ⟨not_mem_of_hasCell_false hres.1, by simpa using not_mem_of_hasCell_false hres.2⟩
  rcases exists_tetromino_covering hP h21_b with ⟨T'₂, hT'₂, hT'₂p⟩
  have hT'₂_no_11 : (2 * i + 1, 2 * (n : ℤ) + 1) ∉ T'₂.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT'₂ hmem hm (by simp)
    subst hEq; simp at hT'₂p
  have hT'₂_no_12 : (2 * i + 1, 2 * (n : ℤ) + 2) ∉ T'₂.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT'₂ hmem hm (by simp; omega)
    subst hEq; simp at hT'₂p
  have hT'₂_no_22 : (2 * i + 2, 2 * (n : ℤ) + 2) ∉ T'₂.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT'₂ hmem hm (by simp; omega)
    subst hEq; simp at hT'₂p
  have hT'₂_no_10 : (2 * i + 1, 2 * (n : ℤ)) ∉ T'₂.cells := fun hm ↦
    hT₁_no.1 ((eq_of_mem_tetromino_parts hT'₂ hT₁ hm hT₁_10) ▸ hT'₂p)
  have hT'₂_no_vb : ¬((2 * i + 2, 2 * (n : ℤ) - 1) ∈ T'₂.cells ∧
      (2 * i + 2, 2 * (n : ℤ)) ∈ T'₂.cells) :=
    fun h ↦ odd_step_no_vert_bridge ih hP (a := i + 1) (b := (n : ℤ)) (by omega) hT'₂
      (by simpa [mul_add] using h.1) (by simpa [mul_add] using h.2)
  have hT'₂_no_vb_s : ¬(hasCell (T'₂.translate (-(2 * i), -(2 * (n : ℤ)))) (2, -1) = true ∧
      hasCell (T'₂.translate (-(2 * i), -(2 * (n : ℤ)))) (2, 0) = true) := by
    rintro ⟨h1, h2⟩
    exact hT'₂_no_vb ⟨by simpa [sub_eq_add_neg] using mem_of_hasCell_true h1,
      by simpa using mem_of_hasCell_true h2⟩
  have hT'₂_cases : T'₂ = ⟨.d, (2 * i + 2, 2 * (n : ℤ) + 1)⟩ ∨
      T'₂ = ⟨.l, (2 * i + 2, 2 * (n : ℤ))⟩ ∨ T'₂ = ⟨.u, (2 * i + 2, 2 * (n : ℤ))⟩ := by
    have hres := decide_no_u_shifted_T'2 _ (mem_shift_of_mem T'₂ i n 2 1 hT'₂p) hT'₂_no_vb_s
      (not_mem_hasCell 1 1 hT'₂_no_11) (not_mem_hasCell 1 2 hT'₂_no_12)
      (not_mem_hasCell 2 2 hT'₂_no_22) (not_mem_hasCell 1 0 (by simpa using hT'₂_no_10))
    rcases hres with h | h | h <;> have ht' := eq_of_shift_eq h
    · left; exact ht'
    · right; left; simpa using ht'
    · right; right; simpa using ht'
  rcases exists_tetromino_covering hP h20_b with ⟨T₂, hT₂, hT₂p⟩
  have hT₂_no_10 : (2 * i + 1, 2 * (n : ℤ)) ∉ T₂.cells := fun hm ↦
    hT₁_no.2 ((eq_of_mem_tetromino_parts hT₂ hT₁ hm hT₁_10) ▸ hT₂p)
  have hT₂_no_11 : (2 * i + 1, 2 * (n : ℤ) + 1) ∉ T₂.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT₂ hmem hm (by simp)
    subst hEq; simp only [mem_cells_u, Prod.mk.injEq] at hT₂p; omega
  have hT₂_no_21 : (2 * i + 2, 2 * (n : ℤ) + 1) ∉ T₂.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT₂ hT'₂ hm hT'₂p
    subst hEq
    rcases hT'₂_cases with h | h | h <;> rw [h] at hT₂p <;>
      simp [mem_cells_d, mem_cells_l, mem_cells_u] at hT₂p
  have hT₂_no_31 : (2 * i + 3, 2 * (n : ℤ) + 1) ∉ T₂.cells := fun hm ↦ by
    have h31 : (2 * i + 3, 2 * (n : ℤ) + 1) ∈ T'₂.cells := by
      rcases hT'₂_cases with rfl | rfl | rfl <;> simp <;> omega
    exact hT₂_no_21 ((eq_of_mem_tetromino_parts hT₂ hT'₂ hm h31) ▸ hT'₂p)
  have hT₂_eq := odd_step_forced_u ih hP hin hT₂ hT₂p
    hT₂_no_10 hT₂_no_11 hT₂_no_21 hT₂_no_31
  cases n with
  | zero =>
    have hbd := mem_rectBoard.mp
      (P.subset (hT₂_eq ▸ hT₂)
        (by rw [mem_cells_u, Prod.mk.injEq]; exact Or.inl ⟨by omega, rfl⟩ :
          (2 * i + 3, 2 * (0 : ℤ) - 1) ∈ _))
    omega
  | succ k =>
    have hstep : (⟨.u, (2 * i + 2, 2 * ((k + 1 : ℕ) : ℤ) - 1)⟩ : Tetromino) =
        ⟨.u, (2 * (i + 1), 2 * (k : ℤ) + 1)⟩ :=
      tet_eq rfl (by omega) (by omega)
    exact odd_step_no_u_shifted ih k hP (i + 1) (by omega) (by omega)
      (hstep ▸ (hT₂_eq ▸ hT₂))

private lemma odd_step_no_d_corner {m : ℕ} (ih : DiagInv (2 * m + 1))
    {W H : ℕ} {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i + j = 2 * (m : ℤ) + 1)
    (hmem : (⟨.d, (2 * i + 1, 2 * j + 1)⟩ : Tetromino).cells ∈ P.parts) : False := by
  have h21_mem := P.subset hmem
    (by simp; omega : (2 * i + 2, 2 * j + 1) ∈ _)
  have h20_b : (2 * i + 2, 2 * j) ∈ rectBoard W H :=
    rectBoard_downward_closed h21_mem (by omega) (by omega) (by omega) (by omega)
  rcases exists_tetromino_covering hP h20_b with ⟨T₂, hT₂, hT₂p⟩
  have hT₂_no_11 : (2 * i + 1, 2 * j + 1) ∉ T₂.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT₂ hmem hm (by simp)
    subst hEq; simp at hT₂p; omega
  have hT₂_no_21 : (2 * i + 2, 2 * j + 1) ∉ T₂.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT₂ hmem hm (by simp; omega)
    subst hEq; simp at hT₂p; omega
  have hT₂_no_31 : (2 * i + 3, 2 * j + 1) ∉ T₂.cells := fun hm ↦ by
    have hEq := eq_of_mem_tetromino_parts hT₂ hmem hm (by simp; omega)
    subst hEq; simp at hT₂p; omega
  have hT₂_no_10 : (2 * i + 1, 2 * j) ∉ T₂.cells := by
    intro h10
    refine odd_step_no_vert_bridge ih (isTetrominoTiling_swapRectFinpartition hP)
      (a := j) (b := i + 1) (by omega) ((mem_swapRectFinpartition_iff hP _).mpr hT₂) ?_ ?_
    · rw [Tetromino.cells_swap]
      exact Finset.mem_image.mpr
        ⟨(2 * i + 1, 2 * j), h10, Prod.ext rfl (by simp only [Prod.snd_swap]; omega)⟩
    · rw [Tetromino.cells_swap]
      exact Finset.mem_image.mpr
        ⟨(2 * i + 2, 2 * j), hT₂p, Prod.ext rfl (by simp only [Prod.snd_swap]; omega)⟩
  have hT₂_eq := odd_step_forced_u ih hP hij hT₂ hT₂p
    hT₂_no_10 hT₂_no_11 hT₂_no_21 hT₂_no_31
  by_cases hj0 : j = 0
  · subst hj0
    have hbd := mem_rectBoard.mp
      (P.subset (hT₂_eq ▸ hT₂)
        (by rw [mem_cells_u, Prod.mk.injEq]; exact Or.inl ⟨by omega, rfl⟩ :
          (2 * i + 3, 2 * (0 : ℤ) - 1) ∈ _))
    omega
  · have hj1 : 1 ≤ j := by omega
    have hstep : (⟨.u, (2 * i + 2, 2 * j - 1)⟩ : Tetromino) =
        ⟨.u, (2 * (i + 1), 2 * ((j - 1).toNat : ℤ) + 1)⟩ :=
      tet_eq rfl (by omega)
        (by have := Int.toNat_of_nonneg (by omega : 0 ≤ j - 1); omega)
    exact odd_step_no_u_shifted ih (j - 1).toNat hP (i + 1) (by omega)
      (by have := Int.toNat_of_nonneg (by omega : 0 ≤ j - 1); omega)
      (hstep ▸ (hT₂_eq ▸ hT₂))

private lemma decide_odd_step_11_cases :
    ∀ s ∈ tetCoveringOrigin.map (Tetromino.translate (1, 1)),
      ∀ ri ∈ [(0 : ℤ), 1], ∀ rj ∈ [(0 : ℤ), 1], (ri + rj) % 2 = 1 →
        isWalkupShift ri rj s = false → hasCell s (0, 0) = false →
        hasCell s (-1, 1) = false → hasCell s (1, -1) = false →
        hasCell s (0, 1) = false → hasCell s (1, 0) = false →
          s = ⟨.d, (1, 1)⟩ ∨ s = ⟨.u, (0, 1)⟩ ∨ s = ⟨.r, (1, 1)⟩ ∨ s = ⟨.l, (1, 0)⟩ := by
  decide

private lemma diagInv_odd_step (m : ℕ) (ih : DiagInv (2 * m + 1)) : DiagInv (2 * m + 2) := by
  intro W H P hP t ht ⟨p, hp, hlt⟩
  by_cases hlt' : p.1 / 2 + p.2 / 2 < 2 * (m : ℤ) + 1
  · exact ih hP t ht ⟨p, hp, hlt'⟩
  by_cases hex : ∃ q ∈ t.cells, q.1 / 2 + q.2 / 2 < 2 * (m : ℤ) + 1
  · exact ih hP t ht hex
  push Not at hex
  by_cases hv : t.IsWalkupValid
  · exact hv
  exfalso
  have hp_mem := mem_rectBoard.mp (P.subset ht hp)
  set i : ℤ := p.1 / 2
  set j : ℤ := p.2 / 2
  have hi : 0 ≤ i := by omega
  have hj : 0 ≤ j := by omega
  have hij : i + j = 2 * (m : ℤ) + 1 := by omega
  have h20 : (2 * i, 2 * j) ∈ rectBoard W H :=
    rectBoard_downward_closed (P.subset ht hp) (by omega) (by omega) (by omega) (by omega)
  rcases exists_tetromino_covering hP h20 with ⟨T₀, hT₀, hT₀p⟩
  have hv₀ := (odd_step_cover_even_even ih hP hi hj hij h20 hT₀ hT₀p).1
  have htT₀ : t ≠ T₀ := fun h ↦ hv (h ▸ hv₀)
  have h00_not : (2 * i, 2 * j) ∉ t.cells :=
    fun hm ↦ htT₀ (eq_of_mem_tetromino_parts ht hT₀ hm hT₀p)
  by_cases hp11 : p = (2 * i + 1, 2 * j + 1)
  · rw [hp11] at hp
    by_cases h_horiz : (2 * i, 2 * j + 1) ∈ t.cells
    · exact odd_step_local_vert ih hP hi hj hij hT₀ ht hv₀ hT₀p h_horiz hv hex
    by_cases h_vert : (2 * i + 1, 2 * j) ∈ t.cells
    · refine odd_step_local_vert ih (isTetrominoTiling_swapRectFinpartition hP)
        hj hi (by omega) ((mem_swapRectFinpartition_iff hP T₀).mpr hT₀)
        ((mem_swapRectFinpartition_iff hP t).mpr ht)
        (T₀.isWalkupValid_swap_iff.mpr hv₀) ?_ ?_ ?_ ?_
      · rw [Tetromino.cells_swap]
        exact Finset.mem_image.mpr ⟨(2 * i, 2 * j), hT₀p, rfl⟩
      · rw [Tetromino.cells_swap]
        exact Finset.mem_image.mpr ⟨(2 * i + 1, 2 * j), h_vert, rfl⟩
      · rwa [Tetromino.isWalkupValid_swap_iff]
      · intro q hq
        rw [Tetromino.cells_swap, Finset.mem_image] at hq
        rcases hq with ⟨q₀, hq₀, rfl⟩
        have := hex q₀ hq₀; simp only [Prod.fst_swap, Prod.snd_swap]; omega
    have hm11 : (2 * i - 1, 2 * j + 1) ∉ t.cells := fun h ↦ by
      have := hex _ h; have := mem_rectBoard.mp (P.subset ht h); omega
    have h1m1 : (2 * i + 1, 2 * j - 1) ∉ t.cells := fun h ↦ by
      have := hex _ h; have := mem_rectBoard.mp (P.subset ht h); omega
    have ht_cases : t = ⟨.d, (2 * i + 1, 2 * j + 1)⟩ ∨ t = ⟨.u, (2 * i, 2 * j + 1)⟩ ∨
        t = ⟨.r, (2 * i + 1, 2 * j + 1)⟩ ∨ t = ⟨.l, (2 * i + 1, 2 * j)⟩ := by
      have hres := decide_odd_step_11_cases _ (mem_shift_of_mem t i j 1 1 hp)
        _ (mod2_mem_list i) _ (mod2_mem_list j) (by omega)
        ((not_isWalkupValid_iff_shift t i j).mp hv)
        (not_mem_hasCell 0 0 (by simpa using h00_not))
        (not_mem_hasCell (-1) 1 (by simpa [sub_eq_add_neg] using hm11))
        (not_mem_hasCell 1 (-1) (by simpa [sub_eq_add_neg] using h1m1))
        (not_mem_hasCell 0 1 (by simpa using h_horiz))
        (not_mem_hasCell 1 0 (by simpa using h_vert))
      rcases hres with h | h | h | h <;> have ht' := eq_of_shift_eq h
      · left; exact ht'
      · right; left; simpa using ht'
      · right; right; left; exact ht'
      · right; right; right; simpa using ht'
    rcases ht_cases with rfl | rfl | rfl | rfl
    · exact odd_step_no_d_corner ih hP hi hj hij ht
    · have hno := odd_step_no_u_shifted ih j.toNat hP i hi (by omega)
      rw [Int.toNat_of_nonneg hj] at hno
      exact hno ht
    · have hsw : (⟨.r, (2 * i + 1, 2 * j + 1)⟩ : Tetromino).swap =
          ⟨.d, (2 * j + 1, 2 * i + 1)⟩ := rfl
      exact odd_step_no_d_corner ih (isTetrominoTiling_swapRectFinpartition hP) hj hi (by omega)
        (hsw ▸ (mem_swapRectFinpartition_iff hP _).mpr ht)
    · have hsw : (⟨.l, (2 * i + 1, 2 * j)⟩ : Tetromino).swap =
          ⟨.u, (2 * j, 2 * i + 1)⟩ := rfl
      have hno := odd_step_no_u_shifted ih i.toNat
        (isTetrominoTiling_swapRectFinpartition hP) j hj (by omega)
      rw [Int.toNat_of_nonneg hi] at hno
      exact hno (hsw ▸ (mem_swapRectFinpartition_iff hP _).mpr ht)
  have hp_cases : p = (2 * i + 1, 2 * j) ∨ p = (2 * i, 2 * j + 1) := by
    have h00_p : p ≠ (2 * i, 2 * j) := fun h ↦ h00_not (h ▸ hp)
    have hpx : p.1 / 2 = i := rfl
    have hpy : p.2 / 2 = j := rfl
    simp only [Prod.ext_iff, ne_eq] at h00_p hp11 ⊢; omega
  rcases hp_cases with hp_eq | hp_eq
  · refine odd_step_local_vert ih (isTetrominoTiling_swapRectFinpartition hP)
      hj hi (by omega) ((mem_swapRectFinpartition_iff hP T₀).mpr hT₀)
      ((mem_swapRectFinpartition_iff hP t).mpr ht)
      (T₀.isWalkupValid_swap_iff.mpr hv₀) ?_ ?_ ?_ (fun q hq ↦ ?_)
    · rw [Tetromino.cells_swap]
      exact Finset.mem_image.mpr ⟨(2 * i, 2 * j), hT₀p, rfl⟩
    · rw [Tetromino.cells_swap]
      exact Finset.mem_image.mpr ⟨(2 * i + 1, 2 * j), hp_eq ▸ hp, rfl⟩
    · rwa [Tetromino.isWalkupValid_swap_iff]
    · rw [Tetromino.cells_swap, Finset.mem_image] at hq
      rcases hq with ⟨q₀, hq₀, rfl⟩
      have := hex q₀ hq₀; simp only [Prod.fst_swap, Prod.snd_swap]; omega
  · exact odd_step_local_vert ih hP hi hj hij hT₀ ht hv₀ hT₀p (hp_eq ▸ hp) hv hex

private lemma diagInv_all : ∀ k : ℕ, DiagInv k
  | 0 => diagInv_zero
  | 1 => diagInv_even_step 0 diagInv_zero
  | n + 2 =>
    match Nat.even_or_odd n with
    | .inl ⟨m, hm⟩ => by
      have hn : n = 2 * m := by omega
      subst hn; exact diagInv_odd_step m (diagInv_all (2 * m + 1))
    | .inr ⟨m, hm⟩ => by
      have hn : n + 2 = 2 * (m + 1) + 1 := by omega
      have h2 : 2 * (m + 1) = n + 1 := by omega
      have hih : DiagInv (2 * (m + 1)) := h2 ▸ diagInv_all (n + 1)
      exact hn ▸ diagInv_even_step (m + 1) hih

end WalkupTheorem

end Combinatorics.Grid

namespace Finpartition

open Combinatorics.Grid

/-- Walkup's diagonal classification lemma: every placed T-tetromino in an exact T-tetromino
tiling of a rectangular board `rectBoard W H` is Walkup-admissible. -/
theorem IsTetrominoTiling.walkupValid {W H : ℕ}
    {P : Finpartition (rectBoard W H)} (hP : P.IsTetrominoTiling)
    {t : Tetromino} (ht : t.cells ∈ P.parts) : t.IsWalkupValid := by
  rcases t.cells_nonempty with ⟨p, hp⟩
  have hmem := mem_rectBoard.mp (P.subset ht hp)
  exact diagInv_all ((p.1 / 2 + p.2 / 2).toNat + 1) hP t ht ⟨p, hp, by omega⟩

end Finpartition

namespace Combinatorics.Grid

section WalkupTheorem

open Tetromino (mem_cells_d mem_cells_u mem_cells_r mem_cells_l)

private lemma walkupValid_right_edge_elim {W H q r : ℕ} {y : ℤ} (hW : W = 4 * q + r + 1)
    (hr : r < 3) (hy : y = 0 ∨ (r = 2 ∧ y = 1))
    {P : Finpartition (rectBoard W H)} {t : Tetromino} (ht : t.cells ∈ P.parts)
    (hv : t.IsWalkupValid) (hp : (4 * (q : ℤ) + (r : ℤ), y) ∈ t.cells) :
    y = 0 ∧ r = 2 ∧ t = ⟨.d, (4 * (q : ℤ), 0)⟩ := by
  have hsub := P.subset ht
  have hb := fun {p : ℤ × ℤ} (hm : p ∈ t.cells) ↦ mem_rectBoard.mp (hsub hm)
  rcases t with ⟨dir, ⟨ax, ay⟩⟩
  cases dir
  · have hb0 := hb (p := (ax, ay)) (by simp)
    have hb2 := hb (p := (ax + 2, ay)) (by simp)
    rw [Tetromino.isWalkupValid_def] at hv
    simp only [mem_cells_d, Prod.mk.injEq] at hp
    dsimp only at hv hp
    have hres : y = 0 ∧ r = 2 ∧ ax = 4 * (q : ℤ) ∧ ay = 0 := by omega
    exact ⟨hres.1, hres.2.1, tet_eq rfl hres.2.2.1 hres.2.2.2⟩
  · have hb1 := hb (p := (ax + 1, ay)) (by simp)
    have hb2 := hb (p := (ax + 2, ay + 1)) (by simp)
    rw [Tetromino.isWalkupValid_def] at hv
    simp only [mem_cells_u, Prod.mk.injEq] at hp
    dsimp only at hv hp; omega
  · have hb0 := hb (p := (ax, ay)) (by simp)
    have hb1 := hb (p := (ax + 1, ay + 1)) (by simp)
    rw [Tetromino.isWalkupValid_def] at hv
    simp only [mem_cells_r, Prod.mk.injEq] at hp
    dsimp only at hv hp; omega
  · have hb1 := hb (p := (ax + 1, ay)) (by simp)
    have hb2 := hb (p := (ax, ay + 1)) (by simp)
    rw [Tetromino.isWalkupValid_def] at hv
    simp only [mem_cells_l, Prod.mk.injEq] at hp
    dsimp only at hv hp; omega

private lemma four_dvd_width_of_isTileableByTetromino {W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    (htile : IsTileableByTetromino (rectBoard W H)) : 4 ∣ W := by
  rcases htile with ⟨P, hP⟩
  set q : ℕ := (W - 1) / 4
  set r : ℕ := (W - 1) % 4
  have hW_eq : W = 4 * q + r + 1 := by omega
  have hr_lt : r < 4 := Nat.mod_lt _ (by omega)
  have hr_eq3 : r = 3 := by
    by_contra hr_ne3
    have hr3 : r < 3 := by omega
    have hpr : (4 * (q : ℤ) + (r : ℤ), 0) ∈ rectBoard W H := mem_rectBoard.mpr (by omega)
    rcases exists_tetromino_covering hP hpr with ⟨t, ht, htp⟩
    obtain ⟨_, hr2, ht_eq⟩ := walkupValid_right_edge_elim hW_eq hr3 (Or.inl rfl)
      ht (hP.walkupValid ht) htp
    subst ht_eq
    have hH2 : 2 ≤ H := by
      have hm : (4 * (q : ℤ) + 1, 1) ∈ (⟨.d, (4 * (q : ℤ), 0)⟩ : Tetromino).cells := by simp
      have := mem_rectBoard.mp (P.subset ht hm); omega
    have hp21 : (4 * (q : ℤ) + (r : ℤ), 1) ∈ rectBoard W H := mem_rectBoard.mpr (by omega)
    rcases exists_tetromino_covering hP hp21 with ⟨t', ht', ht'p⟩
    obtain ⟨hy0, _, _⟩ := walkupValid_right_edge_elim hW_eq hr3 (Or.inr ⟨hr2, rfl⟩)
      ht' (hP.walkupValid ht') ht'p
    omega
  exact ⟨q + 1, by omega⟩

/-- Walkup's theorem: a rectangular board `rectBoard W H` is tileable by T-tetrominos iff
`W = 0 ∨ H = 0 ∨ (4 ∣ W ∧ 4 ∣ H)`. -/
theorem isTileableByTetromino_rectBoard_iff {W H : ℕ} :
    IsTileableByTetromino (rectBoard W H) ↔ W = 0 ∨ H = 0 ∨ (4 ∣ W ∧ 4 ∣ H) := by
  refine ⟨fun htile ↦ ?_, ?_⟩
  · by_cases hW0 : W = 0
    · exact Or.inl hW0
    by_cases hH0 : H = 0
    · exact Or.inr (Or.inl hH0)
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · exact four_dvd_width_of_isTileableByTetromino (Nat.pos_of_ne_zero hW0)
        (Nat.pos_of_ne_zero hH0) htile
    · exact four_dvd_width_of_isTileableByTetromino (Nat.pos_of_ne_zero hH0)
        (Nat.pos_of_ne_zero hW0) (isTileableByTetromino_rectBoard_swap_iff.mpr htile)
  · rintro (rfl | rfl | ⟨hW, hH⟩)
    · exact isTileableByTetromino_rectBoard_zero_left H
    · exact isTileableByTetromino_rectBoard_zero_right W
    · exact isTileableByTetromino_rectBoard_of_dvd hW hH

end WalkupTheorem

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the `8 × 12` rectangular board is tileable by T-tetrominos. -/
theorem isTileableByTetromino_rectBoard_eight_twelve :
    IsTileableByTetromino (rectBoard 8 12) :=
  isTileableByTetromino_rectBoard_iff.mpr (Or.inr (Or.inr ⟨by decide, by decide⟩))

/-- Negative witness: the `6 × 6` square board has area divisible by `4` yet is not tileable by
T-tetrominos. -/
theorem not_isTileableByTetromino_rectBoard_six_six :
    ¬ IsTileableByTetromino (rectBoard 6 6) := by
  rw [isTileableByTetromino_rectBoard_iff]
  decide

end Witnesses

end Combinatorics.Grid
