module

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf
public import PaperLib.Combinatorics.Young.GrowthDiagramExt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.LongestSubsequence

/-!
# Krattenthaler's Ferrers-Board Duality and the Backelin--West--Xin Shape-Wilf Theorem

This module formalizes Krattenthaler's growth-diagram duality on arbitrary Ferrers boards and
deduces the Backelin--West--Xin theorem establishing the Wilf-equivalence of `12...m ⊕ q` and
`m...21 ⊕ q` for every `m ≥ 1` and every pattern `q : PatternPerm`:

1. **Subset replacement (`Equiv.Perm.replaceSubset`)**: permuting `ω : Equiv.Perm α` on a finite
   subset `S : Finset α` via a bijection `f : S ≃ S.image ω` while fixing `ω` outside `S`.
2. **Krattenthaler's Ferrers-board growth diagram duality (`Equiv.Perm.boardDualDiagram`,
   `Equiv.Perm.boardDualBit`, `Equiv.Perm.boardDualTransversal`, `Equiv.Perm.boardDualPerm`)**:
   - Given `F : Fin n → Fin n → Prop` with `IsFerrersBoard F` and `ω : Equiv.Perm (Fin n)`,
     the downward backward growth diagram `boardDualDiagram F ω i k` applies
     `YoungDiagram.fominBackward` inside `F` and `(Equiv.Perm.growthDiagram ω i k).transpose`
     outside `F`, yielding monotonicity, `+1` step bounds, and `IsFominBackwardSquare` at every
     square of `F`.
   - Telescoping `YoungDiagram.fominBackward_card_conservation` along rows and columns shows that
     the row and column sums of `boardDualBit` are `0` or `1`, matching the active set
     `boardActive F ω` bijectively to `(boardActive F ω).image ω` via a unique board transversal
     `boardDualTransversal`.
   - The resulting permutation `boardDualPerm F hF ω` reproduces `boardDualDiagram F ω` on all
     `IsBoardVertex F i k`, transposes `growthDiagram ω` on every `IsNEBoundaryVertex F i k`, and
     is an involution (`boardDualPerm_involutive`).
3. **Pattern Ferrers board and Backelin--West--Xin theorem (`Equiv.Perm.hasUpperRightPattern`,
   `Equiv.Perm.avoidsDirectSumIncDecEquiv`,
   `PatternPerm.isWilfEquivalent_directSum_increasing_decreasing`)**:
   - The upper-right `q`-board `hasUpperRightPattern q ω` is a Ferrers board satisfying the
     white-witness lemma (`exists_white_hasUpperRightPattern`) and replacement invariance.
   - `ω.AvoidsPattern ((PatternPerm.increasingPerm m hm).directSum q)` is characterized by
     `(growthDiagram ω i k).rowLen 0 < m` on all northeast boundary vertices of
     `hasUpperRightPattern q ω`, and `(PatternPerm.decreasingPerm m hm).directSum q`-avoidance by
     `.colLen 0 < m`.
   - Applying `boardDualPerm` on `hasUpperRightPattern q ω` gives the explicit involution
     equivalence `avoidsDirectSumIncDecEquiv`, cardinality equality
     `card_avoidsFinset_directSum_inc_eq_dec`, Wilf-equivalence
     `PatternPerm.isWilfEquivalent_directSum_increasing_decreasing`, and a concrete `Fin 3`
     witness (`m = 2`, `q = PatternPerm.perm1`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* C. Krattenthaler, *Growth diagrams, increasing and decreasing chains in fillings of Ferrers
  shapes, and a new proof of a theorem of Backelin, West, and Xin*, Adv. in Appl. Math. 37
  (2006), 404–431.
* J. Backelin, J. West, and G. Xin, *Wilf-equivalence for singleton classes*, Adv. in Appl. Math.
  38 (2007), 133–148.
* Miklós Bóna, *Long increasing subsequences and non-algebraicity*, arXiv:2310.13649 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

/-! ### 1. Replacing a Permutation on a Finite Subset -/

section ReplaceSubset

variable {α : Type*} [DecidableEq α]

/-- Replace a permutation `ω : Perm α` on a finite subset `S : Finset α` by a bijection
`f : S ≃ S.image ω`, leaving `ω` unchanged outside `S`. -/
def replaceSubset (ω : Perm α) (S : Finset α) (f : S ≃ S.image ω) : Perm α where
  toFun x := if hx : x ∈ S then (f ⟨x, hx⟩).val else ω x
  invFun y := if hy : y ∈ S.image ω then (f.symm ⟨y, hy⟩).val else ω.symm y
  left_inv x := by
    by_cases hx : x ∈ S
    · have hfx : (f ⟨x, hx⟩).val ∈ S.image ω := (f ⟨x, hx⟩).property
      simp only [hx, ↓reduceDIte, hfx, Subtype.coe_eta, f.symm_apply_apply]
    · have hωx : ω x ∉ S.image ω := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro a ha heq
        exact hx (ω.injective heq ▸ ha)
      simp only [hx, ↓reduceDIte, hωx, ω.symm_apply_apply]
  right_inv y := by
    by_cases hy : y ∈ S.image ω
    · have hfy : (f.symm ⟨y, hy⟩).val ∈ S := (f.symm ⟨y, hy⟩).property
      simp only [hy, ↓reduceDIte, hfy, Subtype.coe_eta, f.apply_symm_apply]
    · have hωy : ω.symm y ∉ S := fun h ↦
        hy (Finset.mem_image.mpr ⟨ω.symm y, h, ω.apply_symm_apply y⟩)
      simp only [hy, ↓reduceDIte, hωy, ω.apply_symm_apply]

/-- Defining formula for `Equiv.Perm.replaceSubset`. -/
theorem replaceSubset_def (ω : Perm α) (S : Finset α) (f : S ≃ S.image ω) (x : α) :
    replaceSubset ω S f x = if hx : x ∈ S then (f ⟨x, hx⟩).val else ω x := by rfl

/-- On `x ∈ S`, `replaceSubset ω S f` evaluates to `(f ⟨x, hx⟩).1`. -/
@[simp] theorem replaceSubset_apply_mem (ω : Perm α) (S : Finset α) (f : S ≃ S.image ω)
    {x : α} (hx : x ∈ S) : replaceSubset ω S f x = (f ⟨x, hx⟩).val := by
  rw [replaceSubset_def, dite_eq_left hx]

/-- Outside `S`, `replaceSubset ω S f` agrees with `ω`. -/
@[simp] theorem replaceSubset_apply_notMem (ω : Perm α) (S : Finset α) (f : S ≃ S.image ω)
    {x : α} (hx : x ∉ S) : replaceSubset ω S f x = ω x := by
  rw [replaceSubset_def, dite_eq_right hx]

/-- On `y ∈ S.image ω`, `(replaceSubset ω S f).symm` evaluates to `(f.symm ⟨y, hy⟩).1`. -/
@[simp] theorem replaceSubset_symm_apply_mem (ω : Perm α) (S : Finset α) (f : S ≃ S.image ω)
    {y : α} (hy : y ∈ S.image ω) :
    (replaceSubset ω S f).symm y = (f.symm ⟨y, hy⟩).val := by
  change (if h : y ∈ S.image ω then (f.symm ⟨y, h⟩).val else ω.symm y) = (f.symm ⟨y, hy⟩).val
  rw [dite_eq_left hy]

/-- Outside `S.image ω`, `(replaceSubset ω S f).symm` agrees with `ω.symm`. -/
@[simp] theorem replaceSubset_symm_apply_notMem (ω : Perm α) (S : Finset α) (f : S ≃ S.image ω)
    {y : α} (hy : y ∉ S.image ω) :
    (replaceSubset ω S f).symm y = ω.symm y := by
  change (if h : y ∈ S.image ω then (f.symm ⟨y, h⟩).val else ω.symm y) = ω.symm y
  rw [dite_eq_right hy]

end ReplaceSubset

/-! ### 2. Krattenthaler's Ferrers-Board Growth Diagram Duality -/

section BoardDualDiagram

private lemma isBoardVertex_of_mem {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    {i k : ℕ} (hi : i < n) (hk : k < n) (hFik : F ⟨i, hi⟩ ⟨k, hk⟩) :
    IsBoardVertex F (i + 1) k ∧ IsBoardVertex F i (k + 1) ∧ IsBoardVertex F (i + 1) (k + 1) := by
  simp only [isBoardVertex_iff]
  exact ⟨⟨hi, hk.le, fun _ ha _ hb ↦
      hF (Fin.le_def.mpr (Nat.lt_succ_iff.mp ha)) (Fin.le_def.mpr hb.le) hFik⟩,
   ⟨hi.le, hk, fun _ ha _ hb ↦
      hF (Fin.le_def.mpr ha.le) (Fin.le_def.mpr (Nat.lt_succ_iff.mp hb)) hFik⟩,
   ⟨hi, hk, fun _ ha _ hb ↦
      hF (Fin.le_def.mpr (Nat.lt_succ_iff.mp ha))
        (Fin.le_def.mpr (Nat.lt_succ_iff.mp hb)) hFik⟩⟩

/-- Downward backward growth diagram on a Ferrers board `F : Fin n → Fin n → Prop` initialized
with `(growthDiagram ω i k).transpose` on and beyond the northeast boundary of `F`. -/
noncomputable def boardDualDiagram {n : ℕ} (F : Fin n → Fin n → Prop) (ω : Perm (Fin n))
    (i k : ℕ) : YoungDiagram :=
  @dite _ (∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩) (Classical.propDecidable _)
    (fun h ↦
      (YoungDiagram.fominBackward
        (boardDualDiagram F ω (i + 1) k)
        (boardDualDiagram F ω i (k + 1))
        (boardDualDiagram F ω (i + 1) (k + 1))).1)
    (fun _ ↦ (growthDiagram ω i k).transpose)
termination_by (n - i) + (n - k)
decreasing_by all_goals (obtain ⟨hi, hk, _⟩ := h; omega)

/-- One-step defining recurrence for `Equiv.Perm.boardDualDiagram`. -/
theorem boardDualDiagram_def {n : ℕ} (F : Fin n → Fin n → Prop) (ω : Perm (Fin n)) (i k : ℕ) :
    boardDualDiagram F ω i k =
      @ite _ (∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩) (Classical.propDecidable _)
        (YoungDiagram.fominBackward
          (boardDualDiagram F ω (i + 1) k)
          (boardDualDiagram F ω i (k + 1))
          (boardDualDiagram F ω (i + 1) (k + 1))).1
        (growthDiagram ω i k).transpose := by
  conv_lhs => rw [boardDualDiagram]
  split_ifs <;> rfl

/-- Inside `F`, `boardDualDiagram` applies `YoungDiagram.fominBackward` to its right, top, and
upper-right neighbors. -/
theorem boardDualDiagram_of_mem {n : ℕ} {F : Fin n → Fin n → Prop} (ω : Perm (Fin n))
    {i k : ℕ} (h : ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩) :
    boardDualDiagram F ω i k =
      (YoungDiagram.fominBackward
        (boardDualDiagram F ω (i + 1) k)
        (boardDualDiagram F ω i (k + 1))
        (boardDualDiagram F ω (i + 1) (k + 1))).1 := by
  rw [boardDualDiagram_def]; split_ifs; rfl

/-- Outside `F`, `boardDualDiagram` equals `(growthDiagram ω i k).transpose`. -/
theorem boardDualDiagram_of_notMem {n : ℕ} {F : Fin n → Fin n → Prop} (ω : Perm (Fin n))
    {i k : ℕ} (h : ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩) :
    boardDualDiagram F ω i k = (growthDiagram ω i k).transpose := by
  rw [boardDualDiagram_def]; split_ifs; rfl

/-- On every northeast boundary vertex of `F`, `boardDualDiagram` equals
`(growthDiagram ω i k).transpose`. -/
theorem boardDualDiagram_neBoundary {n : ℕ} {F : Fin n → Fin n → Prop} (ω : Perm (Fin n))
    {i k : ℕ} (hik : IsNEBoundaryVertex F i k) :
    boardDualDiagram F ω i k = (growthDiagram ω i k).transpose :=
  boardDualDiagram_of_notMem ω ((isNEBoundaryVertex_iff F i k).mp hik).2

/-- On every northeast boundary vertex of `F`, `boardDualDiagram` has the same cardinality as
`growthDiagram`. -/
theorem card_boardDualDiagram_neBoundary {n : ℕ} {F : Fin n → Fin n → Prop} (ω : Perm (Fin n))
    {i k : ℕ} (hik : IsNEBoundaryVertex F i k) :
    (boardDualDiagram F ω i k).card = (growthDiagram ω i k).card := by
  rw [boardDualDiagram_neBoundary ω hik, YoungDiagram.card_transpose]

/-- The dual boolean bit produced by `YoungDiagram.fominBackward` at cell `(i, k)` of `F`. -/
noncomputable def boardDualBit {n : ℕ} (F : Fin n → Fin n → Prop) (ω : Perm (Fin n))
    (i k : Fin n) (_h : F i k) : Bool :=
  (YoungDiagram.fominBackward (boardDualDiagram F ω (i.val + 1) k.val)
    (boardDualDiagram F ω i.val (k.val + 1)) (boardDualDiagram F ω (i.val + 1) (k.val + 1))).2

/-- Defining formula for `Equiv.Perm.boardDualBit`. -/
theorem boardDualBit_def {n : ℕ} (F : Fin n → Fin n → Prop) (ω : Perm (Fin n))
    (i k : Fin n) (h : F i k) :
    boardDualBit F ω i k h = (YoungDiagram.fominBackward (boardDualDiagram F ω (i.val + 1) k.val)
      (boardDualDiagram F ω i.val (k.val + 1)) (boardDualDiagram F ω (i.val + 1) (k.val +
          1))).2 := by rfl

private lemma not_mem_board_succ_left {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    {i k : ℕ} (h : ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩) :
    ¬ ∃ (hi : i + 1 < n) (hk : k < n), F ⟨i + 1, hi⟩ ⟨k, hk⟩ := fun ⟨hi1, hk, hmem⟩ ↦
  h ⟨Nat.lt_of_succ_lt hi1, hk, hF (Fin.le_def.mpr (Nat.le_succ i)) le_rfl hmem⟩

private lemma not_mem_board_succ_right {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    {i k : ℕ} (h : ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩) :
    ¬ ∃ (hi : i < n) (hk : k + 1 < n), F ⟨i, hi⟩ ⟨k + 1, hk⟩ := fun ⟨hi, hk1, hmem⟩ ↦
  h ⟨hi, Nat.lt_of_succ_lt hk1, hF le_rfl (Fin.le_def.mpr (Nat.le_succ k)) hmem⟩

/-- Horizontal monotonicity of `boardDualDiagram` on any Ferrers board `F`. -/
theorem boardDualDiagram_mono_left {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) (i k : ℕ) :
    boardDualDiagram F ω i k ≤ boardDualDiagram F ω (i + 1) k := by
  by_cases h : ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩
  · rw [boardDualDiagram_of_mem ω h]; exact YoungDiagram.fominBackward_le_br _ _ _
  · rw [boardDualDiagram_of_notMem ω h,
      boardDualDiagram_of_notMem ω (not_mem_board_succ_left hF h)]
    exact YoungDiagram.transpose_mono (growthDiagram_mono_left ω i k)

/-- Vertical monotonicity of `boardDualDiagram` on any Ferrers board `F`. -/
theorem boardDualDiagram_mono_right {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) (i k : ℕ) :
    boardDualDiagram F ω i k ≤ boardDualDiagram F ω i (k + 1) := by
  by_cases h : ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩
  · rw [boardDualDiagram_of_mem ω h]; exact YoungDiagram.fominBackward_le_tl _ _ _
  · rw [boardDualDiagram_of_notMem ω h,
      boardDualDiagram_of_notMem ω (not_mem_board_succ_right hF h)]
    exact YoungDiagram.transpose_mono (growthDiagram_mono_right ω i k)

private lemma boardDualDiagram_le_of_le_left {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (k : ℕ) :
    boardDualDiagram F ω i₁ k ≤ boardDualDiagram F ω i₂ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi; clear hi
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc]; exact ih.trans (boardDualDiagram_mono_left hF ω (i₁ + d) k)

private lemma boardDualDiagram_le_of_le_right {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (i : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    boardDualDiagram F ω i k₁ ≤ boardDualDiagram F ω i k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]; exact ih.trans (boardDualDiagram_mono_right hF ω i (k₁ + d))

/-- Left boundary of `boardDualDiagram` vanishes identically. -/
theorem boardDualDiagram_zero_left {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (k : ℕ) :
    boardDualDiagram F ω 0 k = ⊥ := by
  have hn : ∀ m ≥ n, boardDualDiagram F ω 0 m = ⊥ := fun m hm ↦ by
    rw [boardDualDiagram_of_notMem ω (by rintro ⟨_, hlt, _⟩; omega), growthDiagram_zero_left]
    ext ⟨a, b⟩; simp
  rcases le_total k n with hk | hk
  · exact le_bot_iff.mp ((boardDualDiagram_le_of_le_right hF ω 0 hk).trans (hn n le_rfl).le)
  · exact hn k hk

/-- Bottom boundary of `boardDualDiagram` vanishes identically. -/
theorem boardDualDiagram_zero_right {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (i : ℕ) :
    boardDualDiagram F ω i 0 = ⊥ := by
  have hn : ∀ m ≥ n, boardDualDiagram F ω m 0 = ⊥ := fun m hm ↦ by
    rw [boardDualDiagram_of_notMem ω (by rintro ⟨hlt, _⟩; omega), growthDiagram_zero_right]
    ext ⟨a, b⟩; simp
  rcases le_total i n with hi | hi
  · exact le_bot_iff.mp ((boardDualDiagram_le_of_le_left hF ω hi 0).trans (hn n le_rfl).le)
  · exact hn i hi

private lemma card_boardDualDiagram_step_aux {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) :
    ∀ d i k : ℕ, (n - i) + (n - k) = d →
      (boardDualDiagram F ω (i + 1) k).card ≤ (boardDualDiagram F ω i k).card + 1 ∧
      (boardDualDiagram F ω i (k + 1)).card ≤ (boardDualDiagram F ω i k).card + 1 := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i k hd
    by_cases h : ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩
    · obtain ⟨hi, hk, hFik⟩ := h
      have h1 := ih ((n - (i + 1)) + (n - k)) (by omega) (i + 1) k rfl
      have h2 := ih ((n - i) + (n - (k + 1))) (by omega) i (k + 1) rfl
      have hsq := (YoungDiagram.isFominBackwardSquare_iff _ _ _).mpr
        ⟨⟨boardDualDiagram_mono_right hF ω (i + 1) k, h1.2⟩,
         ⟨boardDualDiagram_mono_left hF ω i (k + 1), h2.1⟩⟩
      have hfwd := (YoungDiagram.isFominForwardSquare_iff _ _ _ _).mp
        (YoungDiagram.isFominForwardSquare_fominBackward hsq)
      rw [boardDualDiagram_of_mem ω ⟨hi, hk, hFik⟩]; exact ⟨hfwd.1.2, hfwd.2.1.2⟩
    · rw [boardDualDiagram_of_notMem ω h,
        boardDualDiagram_of_notMem ω (not_mem_board_succ_left hF h),
        boardDualDiagram_of_notMem ω (not_mem_board_succ_right hF h)]
      simp only [YoungDiagram.card_transpose]
      exact ⟨card_growthDiagram_succ_left_le ω i k, card_growthDiagram_succ_right_le ω i k⟩

/-- Stepping right in `boardDualDiagram` increases cardinality by at most `1`. -/
theorem card_boardDualDiagram_succ_left_le {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (i k : ℕ) :
    (boardDualDiagram F ω (i + 1) k).card ≤ (boardDualDiagram F ω i k).card + 1 :=
  (card_boardDualDiagram_step_aux hF ω ((n - i) + (n - k)) i k rfl).1

/-- Stepping up in `boardDualDiagram` increases cardinality by at most `1`. -/
theorem card_boardDualDiagram_succ_right_le {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (i k : ℕ) :
    (boardDualDiagram F ω i (k + 1)).card ≤ (boardDualDiagram F ω i k).card + 1 :=
  (card_boardDualDiagram_step_aux hF ω ((n - i) + (n - k)) i k rfl).2

/-- Every square `(i, k)` in `boardDualDiagram F ω` forms a valid Fomin backward square. -/
theorem isFominBackwardSquare_boardDualDiagram {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (i k : ℕ) :
    YoungDiagram.IsFominBackwardSquare
      (boardDualDiagram F ω (i + 1) k)
      (boardDualDiagram F ω i (k + 1))
      (boardDualDiagram F ω (i + 1) (k + 1)) :=
  (YoungDiagram.isFominBackwardSquare_iff _ _ _).mpr
    ⟨⟨boardDualDiagram_mono_right hF ω (i + 1) k,
        card_boardDualDiagram_succ_right_le hF ω (i + 1) k⟩,
     ⟨boardDualDiagram_mono_left hF ω i (k + 1),
        card_boardDualDiagram_succ_left_le hF ω i (k + 1)⟩⟩

/-- The active columns of `ω : Perm (Fin n)` inside the board `F`. -/
noncomputable def boardActive {n : ℕ} (F : Fin n → Fin n → Prop) (ω : Perm (Fin n)) :
    Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ F i (ω i)) (Classical.decPred _) Finset.univ

/-- Defining formula for `Equiv.Perm.boardActive`. -/
theorem boardActive_def {n : ℕ} (F : Fin n → Fin n → Prop) (ω : Perm (Fin n)) :
    boardActive F ω =
      @Finset.filter (Fin n) (fun i ↦ F i (ω i)) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `Equiv.Perm.boardActive`. -/
@[simp, grind =] theorem mem_boardActive_iff {n : ℕ} (F : Fin n → Fin n → Prop)
    (ω : Perm (Fin n)) (i : Fin n) : i ∈ boardActive F ω ↔ F i (ω i) := by
  classical
  simp [boardActive_def]

/-- Membership characterization for `(boardActive F ω).image ω`. -/
theorem mem_image_boardActive_iff {n : ℕ} (F : Fin n → Fin n → Prop)
    (ω : Perm (Fin n)) (k : Fin n) :
    k ∈ (boardActive F ω).image ω ↔ F (ω.symm k) k := by
  simp only [Finset.mem_image, mem_boardActive_iff]
  exact ⟨fun ⟨i, hi, hik⟩ ↦ by subst hik; simpa using hi,
    fun h ↦ ⟨ω.symm k, by simpa using h, ω.apply_symm_apply k⟩⟩

private noncomputable def colHeight {n : ℕ} (F : Fin n → Fin n → Prop) (i : Fin n) : ℕ :=
  (@Finset.filter (Fin n) (fun k : Fin n ↦ F i k) (Classical.decPred _) Finset.univ).card

private lemma colHeight_le {n : ℕ} (F : Fin n → Fin n → Prop) (i : Fin n) : colHeight F i ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma mem_iff_lt_colHeight {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (i k : Fin n) : F i k ↔ k.val < colHeight F i := by
  classical
  constructor
  · intro hik
    have hcard := Finset.card_le_card (show Finset.Iic k ⊆
        @Finset.filter (Fin n) (F i) (Classical.decPred _) Finset.univ from
      fun _ hk' ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hF le_rfl (Finset.mem_Iic.mp hk') hik⟩)
    rw [Fin.card_Iic] at hcard; exact Nat.lt_of_succ_le hcard
  · intro hk; by_contra hnot
    have hcard := Finset.card_le_card (show
        @Finset.filter (Fin n) (F i) (Classical.decPred _) Finset.univ ⊆ Finset.Iio k from
      fun k' hk' ↦ Finset.mem_Iio.mpr (by
        by_contra hge; exact hnot (hF le_rfl (not_lt.mp hge) (Finset.mem_filter.mp hk').2)))
    rw [Fin.card_Iio] at hcard; exact Nat.not_lt_of_ge hcard hk

private noncomputable def rowWidth {n : ℕ} (F : Fin n → Fin n → Prop) (k : Fin n) : ℕ :=
  (@Finset.filter (Fin n) (fun i : Fin n ↦ F i k) (Classical.decPred _) Finset.univ).card

private lemma rowWidth_le {n : ℕ} (F : Fin n → Fin n → Prop) (k : Fin n) : rowWidth F k ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma mem_iff_lt_rowWidth {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (i k : Fin n) : F i k ↔ i.val < rowWidth F k := by
  classical
  constructor
  · intro hik
    have hcard := Finset.card_le_card (show Finset.Iic i ⊆
        @Finset.filter (Fin n) (fun i' ↦ F i' k) (Classical.decPred _) Finset.univ from
      fun i' hi' ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hF (Finset.mem_Iic.mp hi') le_rfl hik⟩)
    rw [Fin.card_Iic] at hcard; exact Nat.lt_of_succ_le hcard
  · intro hi; by_contra hnot
    have hcard := Finset.card_le_card (show
        @Finset.filter (Fin n) (fun i' ↦ F i' k) (Classical.decPred _) Finset.univ ⊆
          Finset.Iio i from
      fun i' hi' ↦ Finset.mem_Iio.mpr (by
        by_contra hge; exact hnot (hF (not_lt.mp hge) le_rfl (Finset.mem_filter.mp hi').2)))
    rw [Fin.card_Iio] at hcard; exact Nat.not_lt_of_ge hcard hi

private lemma sum_boardDualBit_range_col {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (i : Fin n) (m : ℕ) (hm : m ≤ colHeight F i) :
    (∑ k ∈ Finset.range m,
      if hk : k < n then
        @dite ℕ (F i ⟨k, hk⟩) (Classical.propDecidable _)
          (fun h ↦ if boardDualBit F ω i ⟨k, hk⟩ h then 1 else 0) (fun _ ↦ 0)
      else 0) =
      (boardDualDiagram F ω (i.val + 1) m).card - (boardDualDiagram F ω i.val m).card := by
  classical
  induction m with
  | zero => simp [boardDualDiagram_zero_right hF]
  | succ m ih =>
    have hm_n : m < n := lt_of_lt_of_le hm (colHeight_le F i)
    have hFim : F i ⟨m, hm_n⟩ := (mem_iff_lt_colHeight hF i ⟨m, hm_n⟩).mpr hm
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), dite_eq_left hm_n, dite_eq_left hFim]
    have hcons := YoungDiagram.fominBackward_card_sub_tl
      (isFominBackwardSquare_boardDualDiagram hF ω i.val m)
    rw [boardDualDiagram_of_mem ω ⟨i.isLt, hm_n, hFim⟩, boardDualBit_def]
    exact hcons.symm

private lemma sum_boardDualBit_range_row {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (k : Fin n) (m : ℕ) (hm : m ≤ rowWidth F k) :
    (∑ i ∈ Finset.range m,
      if hi : i < n then
        @dite ℕ (F ⟨i, hi⟩ k) (Classical.propDecidable _)
          (fun h ↦ if boardDualBit F ω ⟨i, hi⟩ k h then 1 else 0) (fun _ ↦ 0)
      else 0) =
      (boardDualDiagram F ω m (k.val + 1)).card - (boardDualDiagram F ω m k.val).card := by
  classical
  induction m with
  | zero => simp [boardDualDiagram_zero_left hF]
  | succ m ih =>
    have hm_n : m < n := lt_of_lt_of_le hm (rowWidth_le F k)
    have hFmk : F ⟨m, hm_n⟩ k := (mem_iff_lt_rowWidth hF ⟨m, hm_n⟩ k).mpr hm
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), dite_eq_left hm_n, dite_eq_left hFmk]
    have hcons := YoungDiagram.fominBackward_card_sub_br
      (isFominBackwardSquare_boardDualDiagram hF ω m k.val)
    rw [boardDualDiagram_of_mem ω ⟨hm_n, k.isLt, hFmk⟩, boardDualBit_def]
    exact hcons.symm

private lemma card_growthDiagram_succ_left_sub {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) (k : ℕ) :
    (growthDiagram ω (i.val + 1) k).card - (growthDiagram ω i.val k).card =
      if (ω i).val < k then 1 else 0 := by
  rw [card_growthDiagram_eq_finset, card_growthDiagram_eq_finset]
  have hsub : (Finset.univ.filter fun a : Fin n ↦ a.val < i.val ∧ (ω a).val < k) ⊆
      Finset.univ.filter fun a : Fin n ↦ a.val < i.val + 1 ∧ (ω a).val < k := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨Nat.lt_succ_of_lt ha.1, ha.2⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  by_cases hω : (ω i).val < k
  · have hsdiff : (Finset.univ.filter fun a : Fin n ↦ a.val < i.val + 1 ∧ (ω a).val < k) \
        (Finset.univ.filter fun a : Fin n ↦ a.val < i.val ∧ (ω a).val < k) = {i} := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨ha1, ha2⟩, hnot⟩ ↦ Fin.ext (by by_contra hne; exact hnot ⟨by omega, ha2⟩),
        fun h ↦ h.symm ▸ ⟨⟨Nat.lt_succ_self _, hω⟩, fun h' ↦ lt_irrefl _ h'.1⟩⟩
    rw [hsdiff]; simp [hω]
  · have hsdiff : (Finset.univ.filter fun a : Fin n ↦ a.val < i.val + 1 ∧ (ω a).val < k) \
        (Finset.univ.filter fun a : Fin n ↦ a.val < i.val ∧ (ω a).val < k) = ∅ := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨ha1, ha2⟩, hnot⟩
      have hne : a ≠ i := by rintro rfl; exact hω ha2
      exact hnot ⟨by have := Fin.val_ne_of_ne hne; omega, ha2⟩
    rw [hsdiff]; simp [hω]

private lemma card_growthDiagram_succ_right_sub {n : ℕ} (ω : Perm (Fin n)) (i : ℕ) (k : Fin n) :
    (growthDiagram ω i (k.val + 1)).card - (growthDiagram ω i k.val).card =
      if (ω.symm k).val < i then 1 else 0 := by
  rw [card_growthDiagram_eq_finset, card_growthDiagram_eq_finset]
  have hsub : (Finset.univ.filter fun a : Fin n ↦ a.val < i ∧ (ω a).val < k.val) ⊆
      Finset.univ.filter fun a : Fin n ↦ a.val < i ∧ (ω a).val < k.val + 1 := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, Nat.lt_succ_of_lt ha.2⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  by_cases hω : (ω.symm k).val < i
  · have hsdiff : (Finset.univ.filter fun a : Fin n ↦ a.val < i ∧ (ω a).val < k.val + 1) \
        (Finset.univ.filter fun a : Fin n ↦ a.val < i ∧ (ω a).val < k.val) = {ω.symm k} := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨ha1, ha2⟩, hnot⟩ ↦ ?_, ?_⟩
      · by_contra hne
        have := Fin.val_ne_of_ne (fun h ↦ hne (by rw [← h, ω.symm_apply_apply]) : ω a ≠ k)
        exact hnot ⟨ha1, by omega⟩
      · rintro rfl; simp only [Equiv.apply_symm_apply]
        exact ⟨⟨hω, Nat.lt_succ_self _⟩, fun h ↦ lt_irrefl _ h.2⟩
    rw [hsdiff]; simp [hω]
  · have hsdiff : (Finset.univ.filter fun a : Fin n ↦ a.val < i ∧ (ω a).val < k.val + 1) \
        (Finset.univ.filter fun a : Fin n ↦ a.val < i ∧ (ω a).val < k.val) = ∅ := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨ha1, ha2⟩, hnot⟩
      have := Fin.val_ne_of_ne (fun h ↦ hω (by rw [← h, ω.symm_apply_apply]; exact ha1) : ω a ≠ k)
      exact hnot ⟨ha1, by omega⟩
    rw [hsdiff]; simp [hω]

private lemma sum_range_eq_sum_univ_of_le {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℕ)
    (hf : ∀ k : Fin n, ¬ k.val < m → f k = 0) :
    (∑ k ∈ Finset.range m, if hk : k < n then f ⟨k, hk⟩ else 0) = ∑ k : Fin n, f k := by
  have hfin : (∑ k : Fin n, f k) =
      ∑ k ∈ Finset.range n, if hk : k < n then f ⟨k, hk⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range _ n]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt]
  rw [hfin]
  refine Finset.sum_subset (Finset.range_mono hm) fun k hk hk_not ↦ ?_
  rw [Finset.mem_range] at hk hk_not; rw [dite_eq_left hk, hf ⟨k, hk⟩ hk_not]

/-- Column sum of `boardDualBit` equals `1` if `i ∈ boardActive F ω` and `0` otherwise. -/
theorem sum_boardDualBit_col {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) (i : Fin n) :
    (∑ k : Fin n,
      @dite ℕ (F i k) (Classical.propDecidable _)
        (fun h ↦ if boardDualBit F ω i k h then 1 else 0) (fun _ ↦ 0)) =
      if i ∈ boardActive F ω then 1 else 0 := by
  classical
  have hcol := sum_boardDualBit_range_col hF ω i (colHeight F i) le_rfl
  have hnot : ¬ ∃ (hi : i.val < n) (hk : colHeight F i < n),
      F ⟨i.val, hi⟩ ⟨colHeight F i, hk⟩ := by
    rintro ⟨hi, hk, hmem⟩
    have hlt := (mem_iff_lt_colHeight hF ⟨i.val, hi⟩ ⟨colHeight F i, hk⟩).mp hmem; simp at hlt
  rw [boardDualDiagram_of_notMem ω hnot,
    boardDualDiagram_of_notMem ω (not_mem_board_succ_left hF hnot),
    YoungDiagram.card_transpose, YoungDiagram.card_transpose,
    card_growthDiagram_succ_left_sub] at hcol
  have hsub := sum_range_eq_sum_univ_of_le (colHeight_le F i)
    (fun k ↦ @dite ℕ (F i k) (Classical.propDecidable _)
      (fun h ↦ if boardDualBit F ω i k h then 1 else 0) (fun _ ↦ 0))
    (fun k hk ↦ dite_eq_right fun hf ↦ hk ((mem_iff_lt_colHeight hF i k).mp hf))
  rw [← hsub, hcol]; simp only [mem_boardActive_iff, mem_iff_lt_colHeight hF]

/-- Row sum of `boardDualBit` equals `1` if `k ∈ (boardActive F ω).image ω` and `0` otherwise. -/
theorem sum_boardDualBit_row {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) (k : Fin n) :
    (∑ i : Fin n,
      @dite ℕ (F i k) (Classical.propDecidable _)
        (fun h ↦ if boardDualBit F ω i k h then 1 else 0) (fun _ ↦ 0)) =
      if k ∈ (boardActive F ω).image ω then 1 else 0 := by
  classical
  have hrow := sum_boardDualBit_range_row hF ω k (rowWidth F k) le_rfl
  have hnot : ¬ ∃ (hi : rowWidth F k < n) (hk : k.val < n),
      F ⟨rowWidth F k, hi⟩ ⟨k.val, hk⟩ := by
    rintro ⟨hi, hk, hmem⟩
    have hlt := (mem_iff_lt_rowWidth hF ⟨rowWidth F k, hi⟩ ⟨k.val, hk⟩).mp hmem; simp at hlt
  rw [boardDualDiagram_of_notMem ω hnot,
    boardDualDiagram_of_notMem ω (not_mem_board_succ_right hF hnot),
    YoungDiagram.card_transpose, YoungDiagram.card_transpose,
    card_growthDiagram_succ_right_sub] at hrow
  have hsub := sum_range_eq_sum_univ_of_le (rowWidth_le F k)
    (fun i ↦ @dite ℕ (F i k) (Classical.propDecidable _)
      (fun h ↦ if boardDualBit F ω i k h then 1 else 0) (fun _ ↦ 0))
    (fun i hi ↦ dite_eq_right fun hf ↦ hi ((mem_iff_lt_rowWidth hF i k).mp hf))
  rw [← hsub, hrow]; simp only [mem_image_boardActive_iff, mem_iff_lt_rowWidth hF]

private lemma sum_ite_boardDualBit_eq_card_filter {n : ℕ} (P : Fin n → Prop)
    (b : ∀ x, P x → Bool) :
    (∑ x : Fin n, @dite ℕ (P x) (Classical.propDecidable _)
      (fun h ↦ if b x h then 1 else 0) (fun _ ↦ 0)) =
      (@Finset.filter (Fin n) (fun x : Fin n ↦ ∃ h : P x, b x h = true)
        (Classical.decPred _) Finset.univ).card := by
  classical
  rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P x
  · cases hb : b x hx <;> simp [hx, hb]
  · simp [hx]

private lemma existsUnique_of_card_filter_eq_one {n : ℕ} {P : Fin n → Prop}
    {b : ∀ x, P x → Bool}
    (hcard : (@Finset.filter (Fin n) (fun x : Fin n ↦ ∃ h : P x, b x h = true)
      (Classical.decPred _) Finset.univ).card = 1) :
    ∃! x : Fin n, ∃ h : P x, b x h = true := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard
  have hx₀mem : x₀ ∈ @Finset.filter (Fin n) (fun x : Fin n ↦ ∃ h : P x, b x h = true)
      (Classical.decPred _) Finset.univ := hx₀.symm ▸ Finset.mem_singleton_self x₀
  refine ⟨x₀, (@Finset.mem_filter (Fin n) _ (Classical.decPred _) _ _ |>.mp hx₀mem).2,
    fun x hx ↦ ?_⟩
  have hmem : x ∈ @Finset.filter (Fin n) (fun x : Fin n ↦ ∃ h : P x, b x h = true)
      (Classical.decPred _) Finset.univ :=
    (@Finset.mem_filter (Fin n) _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hx⟩
  rwa [hx₀, Finset.mem_singleton] at hmem

/-- Every active column `i ∈ boardActive F ω` contains a unique `k : Fin n` with
`boardDualBit F ω i k h = true`. -/
theorem existsUnique_boardDualBit_col {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) {i : Fin n} (hi : i ∈ boardActive F ω) :
    ∃! k : Fin n, ∃ h : F i k, boardDualBit F ω i k h = true := by
  classical
  have hcard := (sum_ite_boardDualBit_eq_card_filter (F i) (boardDualBit F ω i)).symm.trans
    (sum_boardDualBit_col hF ω i)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hcard
  exact existsUnique_of_card_filter_eq_one hcard

/-- Every active image row `k ∈ (boardActive F ω).image ω` contains a unique `i : Fin n` with
`boardDualBit F ω i k h = true`. -/
theorem existsUnique_boardDualBit_row {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) {k : Fin n}
    (hk : k ∈ (boardActive F ω).image ω) :
    ∃! i : Fin n, ∃ h : F i k, boardDualBit F ω i k h = true := by
  classical
  have hcard := (sum_ite_boardDualBit_eq_card_filter (fun i ↦ F i k)
    (fun i ↦ boardDualBit F ω i k)).symm.trans (sum_boardDualBit_row hF ω k)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hcard
  exact existsUnique_of_card_filter_eq_one hcard

/-- Outside `boardActive F ω`, every cell in column `i` has `boardDualBit = false`. -/
theorem boardDualBit_eq_false_of_notMem_boardActive {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) {i k : Fin n} (hi : i ∉ boardActive F ω)
    (h : F i k) : boardDualBit F ω i k h = false := by
  classical
  have hcard := (sum_ite_boardDualBit_eq_card_filter (F i) (boardDualBit F ω i)).symm.trans
    (sum_boardDualBit_col hF ω i)
  rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hi, Finset.card_eq_zero] at hcard
  exact Bool.eq_false_iff.mpr fun ht ↦ by
    have hmem : k ∈ @Finset.filter (Fin n)
        (fun x : Fin n ↦ ∃ h : F i x, boardDualBit F ω i x h = true)
        (Classical.decPred _) Finset.univ :=
      (@Finset.mem_filter (Fin n) _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ k, h, ht⟩
    simp [hcard] at hmem

/-- Outside `(boardActive F ω).image ω`, every cell in row `k` has `boardDualBit = false`. -/
theorem boardDualBit_eq_false_of_notMem_image {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) {i k : Fin n}
    (hk : k ∉ (boardActive F ω).image ω) (h : F i k) :
    boardDualBit F ω i k h = false := by
  classical
  have hcard := (sum_ite_boardDualBit_eq_card_filter (fun i ↦ F i k)
    (fun i ↦ boardDualBit F ω i k)).symm.trans (sum_boardDualBit_row hF ω k)
  rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hk, Finset.card_eq_zero] at hcard
  exact Bool.eq_false_iff.mpr fun ht ↦ by
    have hmem : i ∈ @Finset.filter (Fin n)
        (fun x : Fin n ↦ ∃ h : F x k, boardDualBit F ω x k h = true)
        (Classical.decPred _) Finset.univ :=
      (@Finset.mem_filter (Fin n) _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i, h, ht⟩
    simp [hcard] at hmem

private lemma mem_image_of_boardDualBit_true {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) {i k : Fin n} {h : F i k}
    (hb : boardDualBit F ω i k h = true) : k ∈ (boardActive F ω).image ω := by
  by_contra hnot; have := boardDualBit_eq_false_of_notMem_image hF ω hnot h; simp_all

private lemma mem_boardActive_of_boardDualBit_true {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) {i k : Fin n} {h : F i k}
    (hb : boardDualBit F ω i k h = true) : i ∈ boardActive F ω := by
  by_contra hnot; have := boardDualBit_eq_false_of_notMem_boardActive hF ω hnot h; simp_all

/-- The unique board transversal `boardActive F ω ≃ (boardActive F ω).image ω` determined by the
`true` entries of `boardDualBit`. -/
noncomputable def boardDualTransversal {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) : boardActive F ω ≃ (boardActive F ω).image ω where
  toFun x :=
    let k := Classical.choose (existsUnique_boardDualBit_col hF ω x.property).exists
    have hk := Classical.choose_spec (existsUnique_boardDualBit_col hF ω x.property).exists
    ⟨k, mem_image_of_boardDualBit_true hF ω hk.2⟩
  invFun y :=
    let i := Classical.choose (existsUnique_boardDualBit_row hF ω y.property).exists
    have hi := Classical.choose_spec (existsUnique_boardDualBit_row hF ω y.property).exists
    ⟨i, mem_boardActive_of_boardDualBit_true hF ω hi.2⟩
  left_inv x := Subtype.ext <| by
    have hk := Classical.choose_spec (existsUnique_boardDualBit_col hF ω x.property).exists
    have hy := mem_image_of_boardDualBit_true hF ω hk.2
    exact (existsUnique_boardDualBit_row hF ω hy).unique
      (Classical.choose_spec (existsUnique_boardDualBit_row hF ω hy).exists) hk
  right_inv y := Subtype.ext <| by
    have hi := Classical.choose_spec (existsUnique_boardDualBit_row hF ω y.property).exists
    have hx := mem_boardActive_of_boardDualBit_true hF ω hi.2
    exact (existsUnique_boardDualBit_col hF ω hx).unique
      (Classical.choose_spec (existsUnique_boardDualBit_col hF ω hx).exists) hi

/-- `boardDualTransversal hF ω` is a board transversal of `F`. -/
theorem isBoardTransversal_boardDualTransversal {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) :
    IsBoardTransversal F (boardDualTransversal hF ω) := fun x ↦
  (Classical.choose_spec (existsUnique_boardDualBit_col hF ω x.property).exists).1

/-- Pointwise characterization of `(boardDualTransversal hF ω x).1 = k`. -/
theorem boardDualTransversal_apply_eq_iff {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) (x : boardActive F ω) (k : Fin n) :
    (boardDualTransversal hF ω x).val = k ↔
      ∃ h : F x.val k, boardDualBit F ω x.val k h = true := by
  have hspec := Classical.choose_spec (existsUnique_boardDualBit_col hF ω x.property).exists
  exact ⟨fun heq ↦ heq ▸ hspec, fun hk ↦
      (existsUnique_boardDualBit_col hF ω x.property).unique hspec hk⟩

/-- Exact characterization of `boardDualBit F ω i k h = true`. -/
theorem boardDualBit_eq_true_iff {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) {i k : Fin n} (h : F i k) :
    boardDualBit F ω i k h = true ↔
      ∃ hi : i ∈ boardActive F ω, (boardDualTransversal hF ω ⟨i, hi⟩).val = k :=
  ⟨fun hb ↦ let hi := mem_boardActive_of_boardDualBit_true hF ω hb
    ⟨hi, (boardDualTransversal_apply_eq_iff hF ω ⟨i, hi⟩ k).mpr ⟨h, hb⟩⟩,
   fun ⟨hi, heq⟩ ↦ ((boardDualTransversal_apply_eq_iff hF ω ⟨i, hi⟩ k).mp heq).2⟩

/-- Krattenthaler's Ferrers-board dual permutation obtained by replacing `ω` on `boardActive F ω`
by `boardDualTransversal hF ω`. -/
noncomputable def boardDualPerm {n : ℕ} (F : Fin n → Fin n → Prop) (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) : Perm (Fin n) :=
  replaceSubset ω (boardActive F ω) (boardDualTransversal hF ω)

/-- Defining formula for `Equiv.Perm.boardDualPerm`. -/
theorem boardDualPerm_def {n : ℕ} (F : Fin n → Fin n → Prop) (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) :
    boardDualPerm F hF ω = replaceSubset ω (boardActive F ω) (boardDualTransversal hF ω) := by rfl

/-- On every board vertex `(i, k)` of `F`, the forward growth diagram of
`replaceSubset ω (boardActive F ω) (boardDualTransversal hF ω)` coincides with
`boardDualDiagram F ω i k`. -/
theorem growthDiagram_replaceSubset_boardDualTransversal {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) :
    ∀ {i k : ℕ}, IsBoardVertex F i k →
      growthDiagram (replaceSubset ω (boardActive F ω) (boardDualTransversal hF ω)) i k =
        boardDualDiagram F ω i k := by
  set ω' := replaceSubset ω (boardActive F ω) (boardDualTransversal hF ω)
  have aux : ∀ s i k : ℕ, i + k = s → IsBoardVertex F i k →
      growthDiagram ω' i k = boardDualDiagram F ω i k := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro i k hs hik
      cases i with
      | zero => rw [growthDiagram_zero_left, boardDualDiagram_zero_left hF]
      | succ i =>
        cases k with
        | zero => rw [growthDiagram_zero_right, boardDualDiagram_zero_right hF]
        | succ k =>
          have hik' := (isBoardVertex_iff F (i + 1) (k + 1)).mp hik
          have hi : i < n := hik'.1
          have hk : k < n := hik'.2.1
          have hFik : F ⟨i, hi⟩ ⟨k, hk⟩ :=
            hik'.2.2 ⟨i, hi⟩ (Nat.lt_succ_self i) ⟨k, hk⟩ (Nat.lt_succ_self k)
          have hbl := ih (i + k) (by omega) i k rfl ((isBoardVertex_iff F i k).mpr
            ⟨hi.le, hk.le, fun a ha b hb ↦ hik'.2.2 a (Nat.lt_succ_of_lt ha) b
              (Nat.lt_succ_of_lt hb)⟩)
          have hbr := ih (i + 1 + k) (by omega) (i + 1) k rfl ((isBoardVertex_iff F (i + 1) k).mpr
            ⟨hi, hk.le, fun a ha b hb ↦ hik'.2.2 a ha b (Nat.lt_succ_of_lt hb)⟩)
          have htl := ih (i + (k + 1)) (by omega) i (k + 1) rfl
            ((isBoardVertex_iff F i (k + 1)).mpr
            ⟨hi.le, hk, fun a ha b hb ↦ hik'.2.2 a (Nat.lt_succ_of_lt ha) b hb⟩)
          have hbit : decide (ω' ⟨i, hi⟩ = ⟨k, hk⟩) = boardDualBit F ω ⟨i, hi⟩ ⟨k, hk⟩ hFik := by
            rw [Bool.eq_iff_iff, decide_eq_true_eq, boardDualBit_eq_true_iff hF ω hFik]
            refine ⟨fun hω' ↦ ?_, fun ⟨ha, ht⟩ ↦ by simpa [ω', ha] using ht⟩
            have hi_act : ⟨i, hi⟩ ∈ boardActive F ω := by
              by_contra hnot
              have hω_eq : ω ⟨i, hi⟩ = ⟨k, hk⟩ := by
                simpa [ω', replaceSubset_apply_notMem _ _ _ hnot] using hω'
              exact hnot ((mem_boardActive_iff F ω ⟨i, hi⟩).mpr (hω_eq ▸ hFik))
            exact ⟨hi_act, by simpa [ω', hi_act] using hω'⟩
          rw [growthDiagram_succ_succ ω' hi hk, hbl, hbr, htl, hbit,
            boardDualDiagram_of_mem ω ⟨hi, hk, hFik⟩]
          exact YoungDiagram.fominForward_fominBackward
            (isFominBackwardSquare_boardDualDiagram hF ω i k)
  intro i k hik; exact aux (i + k) i k rfl hik

/-- On every board vertex `(i, k)` of `F`, `growthDiagram (boardDualPerm F hF ω) i k` coincides
with `boardDualDiagram F ω i k`. -/
theorem growthDiagram_boardDualPerm {n : ℕ} (F : Fin n → Fin n → Prop) (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) {i k : ℕ} (hik : IsBoardVertex F i k) :
    growthDiagram (boardDualPerm F hF ω) i k = boardDualDiagram F ω i k := by
  rw [boardDualPerm_def]
  exact growthDiagram_replaceSubset_boardDualTransversal hF ω hik

/-- On every northeast boundary vertex of `F`, `growthDiagram (boardDualPerm F hF ω) i k` is the
transpose of `growthDiagram ω i k`. -/
theorem growthDiagram_boardDualPerm_neBoundary {n : ℕ} (F : Fin n → Fin n → Prop)
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) {i k : ℕ} (hik : IsNEBoundaryVertex F i k) :
    growthDiagram (boardDualPerm F hF ω) i k = (growthDiagram ω i k).transpose := by
  have hik' := (isNEBoundaryVertex_iff F i k).mp hik
  rw [growthDiagram_boardDualPerm F hF ω hik'.1, boardDualDiagram_neBoundary ω hik]

/-- `boardDualPerm` preserves the active set `boardActive F`. -/
theorem boardActive_boardDualPerm {n : ℕ} (F : Fin n → Fin n → Prop) (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) : boardActive F (boardDualPerm F hF ω) = boardActive F ω := by
  ext i
  rw [mem_boardActive_iff, boardDualPerm_def]
  by_cases hi : i ∈ boardActive F ω
  · simp only [replaceSubset_apply_mem _ _ _ hi, hi, iff_true]
    exact isBoardTransversal_boardDualTransversal hF ω ⟨i, hi⟩
  · simp only [replaceSubset_apply_notMem _ _ _ hi, mem_boardActive_iff]

/-- Applying `boardDualDiagram` to `boardDualPerm F hF ω` recovers `growthDiagram ω` at every
board vertex of `F`. -/
theorem boardDualDiagram_boardDualPerm {n : ℕ} (F : Fin n → Fin n → Prop)
    (hF : IsFerrersBoard F) (ω : Perm (Fin n)) :
    ∀ {i k : ℕ}, IsBoardVertex F i k →
      boardDualDiagram F (boardDualPerm F hF ω) i k = growthDiagram ω i k := by
  set ω' := boardDualPerm F hF ω
  have aux : ∀ d i k : ℕ, (n - i) + (n - k) = d → IsBoardVertex F i k →
      boardDualDiagram F ω' i k = growthDiagram ω i k := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i k hd hik
      by_cases hmem : ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩
      · obtain ⟨hi, hk, hFik⟩ := hmem
        obtain ⟨hbr, htl, htr⟩ := isBoardVertex_of_mem hF hi hk hFik
        have h1 := ih ((n - (i + 1)) + (n - k)) (by omega) (i + 1) k rfl hbr
        have h2 := ih ((n - i) + (n - (k + 1))) (by omega) i (k + 1) rfl htl
        have h3 := ih ((n - (i + 1)) + (n - (k + 1))) (by omega) (i + 1) (k + 1) rfl htr
        rw [boardDualDiagram_of_mem ω' ⟨hi, hk, hFik⟩, h1, h2, h3,
          growthDiagram_succ_succ ω hi hk,
          YoungDiagram.fominBackward_fominForward (isFominForwardSquare_growthDiagram ω hi hk)]
      · have hne : IsNEBoundaryVertex F i k := (isNEBoundaryVertex_iff F i k).mpr ⟨hik, hmem⟩
        rw [boardDualDiagram_neBoundary ω' hne,
          growthDiagram_boardDualPerm_neBoundary F hF ω hne, YoungDiagram.transpose_transpose]
  intro i k hik; exact aux ((n - i) + (n - k)) i k rfl hik

/-- On every square `(i, k)` of `F`, `boardDualBit F (boardDualPerm F hF ω) i k h` equals
`decide (ω i = k)`. -/
theorem boardDualBit_boardDualPerm {n : ℕ} (F : Fin n → Fin n → Prop) (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) {i k : Fin n} (hFik : F i k) :
    boardDualBit F (boardDualPerm F hF ω) i k hFik = decide (ω i = k) := by
  obtain ⟨hbr, htl, htr⟩ := isBoardVertex_of_mem hF i.isLt k.isLt hFik
  rw [boardDualBit_def,
    boardDualDiagram_boardDualPerm F hF ω hbr,
    boardDualDiagram_boardDualPerm F hF ω htl,
    boardDualDiagram_boardDualPerm F hF ω htr,
    growthDiagram_succ_succ ω i.isLt k.isLt,
    YoungDiagram.fominBackward_fominForward (isFominForwardSquare_growthDiagram ω i.isLt k.isLt)]

/-- **Krattenthaler's involution duality**: applying `boardDualPerm F hF` twice recovers `ω`. -/
theorem boardDualPerm_involutive {n : ℕ} (F : Fin n → Fin n → Prop) (hF : IsFerrersBoard F)
    (ω : Perm (Fin n)) :
    boardDualPerm F hF (boardDualPerm F hF ω) = ω := by
  set ω' := boardDualPerm F hF ω
  have hact : boardActive F ω' = boardActive F ω := boardActive_boardDualPerm F hF ω
  refine Equiv.ext fun i ↦ ?_
  rw [boardDualPerm_def]
  by_cases hi : i ∈ boardActive F ω
  · have hi' : i ∈ boardActive F ω' := hact ▸ hi
    rw [replaceSubset_apply_mem _ _ _ hi']
    have hFik : F i (ω i) := (mem_boardActive_iff F ω i).mp hi
    have hbit : boardDualBit F ω' i (ω i) hFik = true := by
      rw [boardDualBit_boardDualPerm F hF ω hFik, decide_eq_true rfl]
    have htrans := ((boardDualBit_eq_true_iff hF ω' hFik).mp hbit).2
    simpa only [Subtype.coe_eta] using htrans
  · have hi' : i ∉ boardActive F ω' := hact ▸ hi
    rw [replaceSubset_apply_notMem _ _ _ hi', show ω' i = ω i from by
      dsimp only [ω']; rw [boardDualPerm_def, replaceSubset_apply_notMem _ _ _ hi]]

end BoardDualDiagram

/-! ### 3. Pattern Ferrers Board and the Backelin--West--Xin Theorem -/

section ShapeWilf

/-- Cell `(i, y)` lies in the upper-right `q`-pattern board of `ω : Perm (Fin n)` when there
exists a copy `e : Fin q.size ↪o Fin n` of `q` in `ω` lying strictly northeast of `(i, y)`. -/
def hasUpperRightPattern {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) (i y : Fin n) : Prop :=
  ∃ e : Fin q.size ↪o Fin n,
    i < e ⟨0, q.size_pos⟩ ∧ IsOrderIsomorphic (fun r ↦ ω (e r)) q.perm ∧ ∀ r, y < ω (e r)

/-- Defining formula for `Equiv.Perm.hasUpperRightPattern`. -/
theorem hasUpperRightPattern_def {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) (i y : Fin n) :
    hasUpperRightPattern q ω i y ↔
      ∃ e : Fin q.size ↪o Fin n,
        i < e ⟨0, q.size_pos⟩ ∧ IsOrderIsomorphic (fun r ↦ ω (e r)) q.perm ∧
          ∀ r, y < ω (e r) :=
  Iff.rfl

/-- Equivalence characterization of `Equiv.Perm.hasUpperRightPattern`. -/
@[simp, grind =] theorem hasUpperRightPattern_iff {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n))
    (i y : Fin n) :
    hasUpperRightPattern q ω i y ↔
      ∃ e : Fin q.size ↪o Fin n,
        i < e ⟨0, q.size_pos⟩ ∧ IsOrderIsomorphic (fun r ↦ ω (e r)) q.perm ∧
          ∀ r, y < ω (e r) :=
  Iff.rfl

/-- The upper-right `q`-pattern board of any permutation is a Ferrers board. -/
theorem isFerrersBoard_hasUpperRightPattern {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    IsFerrersBoard (hasUpperRightPattern q ω) := by
  rintro i₁ i₂ y₁ y₂ hi hy ⟨e, hie, hiso, hye⟩
  exact ⟨e, lt_of_le_of_lt hi hie, hiso, fun r ↦ lt_of_le_of_lt hy (hye r)⟩

private noncomputable def embOfCardFinset {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) :
    Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun r ↦ ((S.orderIsoOfFin hS) r).val)
    (fun _ _ hr ↦ (S.orderIsoOfFin hS).strictMono hr)

private lemma embOfCardFinset_map_univ {n m : ℕ} (e : Fin m ↪o Fin n) :
    embOfCardFinset (Finset.univ.map e.toEmbedding) (by simp) = e := by
  let S := Finset.univ.map e.toEmbedding
  have hS : S.card = m := by simp [S]
  let g : Fin m → Fin m := fun r ↦
    (S.orderIsoOfFin hS).symm ⟨e r, Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
  have hg : StrictMono g := fun _ _ hr ↦
    (S.orderIsoOfFin hS).symm.strictMono (show (⟨e _, _⟩ : S) < ⟨e _, _⟩ from e.strictMono hr)
  refine DFunLike.ext _ _ fun r ↦ ?_
  have hr := congrArg (fun x : Fin m ↦ ((S.orderIsoOfFin hS) x).val) (congrFun hg.eq_id r)
  dsimp only [g] at hr
  rw [OrderIso.apply_symm_apply] at hr
  exact hr.symm

/-- **White-witness lemma**: every cell `(i, y)` in `hasUpperRightPattern q ω` is witnessed by a
copy `e` of `q` whose columns all lie outside `boardActive (hasUpperRightPattern q ω) ω`. -/
theorem exists_white_hasUpperRightPattern {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n))
    {i y : Fin n} (h : hasUpperRightPattern q ω i y) :
    ∃ e : Fin q.size ↪o Fin n,
      i < e ⟨0, q.size_pos⟩ ∧ IsOrderIsomorphic (fun r ↦ ω (e r)) q.perm ∧
        (∀ r, y < ω (e r)) ∧ ∀ r, e r ∉ boardActive (hasUpperRightPattern q ω) ω := by
  classical
  let valid : Finset (Finset (Fin n)) :=
    (Finset.powersetCard q.size (Finset.univ : Finset (Fin n))).filter fun S ↦
      if hS : S.card = q.size then
        let e := embOfCardFinset S hS
        i < e ⟨0, q.size_pos⟩ ∧ IsOrderIsomorphic (fun r ↦ ω (e r)) q.perm ∧ ∀ r, y < ω (e r)
      else False
  have hvalid_ne : valid.Nonempty := by
    obtain ⟨e, hie, hiso, hye⟩ := h
    let S : Finset (Fin n) := Finset.univ.map e.toEmbedding
    have hS : S.card = q.size := by simp [S]
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, ?_⟩⟩
    rw [dite_eq_left hS, embOfCardFinset_map_univ e]
    exact ⟨hie, hiso, hye⟩
  let minVal : Finset (Fin n) → Fin n := fun S ↦
    if hS : S.card = q.size then
      have : Nonempty (Fin q.size) := ⟨⟨0, q.size_pos⟩⟩
      Finset.univ.inf' Finset.univ_nonempty fun r ↦ ω (embOfCardFinset S hS r)
    else ⟨0, i.pos⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image valid minVal hvalid_ne
  have hS_card : S.card = q.size := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSmem).1).2
  have hS_prop := (Finset.mem_filter.mp hSmem).2
  rw [dite_eq_left hS_card] at hS_prop
  set e : Fin q.size ↪o Fin n := embOfCardFinset S hS_card
  obtain ⟨hie, hiso, hye⟩ := hS_prop
  refine ⟨e, hie, hiso, hye, fun r₀ hr₀ ↦ ?_⟩
  obtain ⟨e', he'0, he'iso, he'y⟩ := (mem_boardActive_iff _ _ _).mp hr₀
  let S' : Finset (Fin n) := Finset.univ.map e'.toEmbedding
  have hS' : S'.card = q.size := by simp [S']
  have hS'_mem : S' ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'⟩, ?_⟩
    rw [dite_eq_left hS', embOfCardFinset_map_univ e']
    exact ⟨hie.trans ((e.monotone (Fin.le_def.mpr (Nat.zero_le r₀.val))).trans_lt he'0), he'iso,
      fun r ↦ (hye r₀).trans (he'y r)⟩
  have hle := hSmax S' hS'_mem
  have hminS : minVal S ≤ ω (e r₀) := by
    dsimp only [minVal]; rw [dite_eq_left hS_card]
    exact Finset.inf'_le (fun r ↦ ω (e r)) (Finset.mem_univ r₀)
  have hminS' : ω (e r₀) < minVal S' := by
    dsimp only [minVal]; rw [dite_eq_left hS', embOfCardFinset_map_univ e']
    have : Nonempty (Fin q.size) := ⟨⟨0, q.size_pos⟩⟩
    exact (Finset.lt_inf'_iff (s := Finset.univ) Finset.univ_nonempty).mpr fun r _ ↦ he'y r
  exact (hle.trans hminS).not_gt hminS'

/-- Replacing `ω` on `boardActive (hasUpperRightPattern q ω) ω` by any board transversal of
`hasUpperRightPattern q ω` preserves `hasUpperRightPattern q`. -/
theorem hasUpperRightPattern_replaceSubset {n : ℕ} (q : PatternPerm) {ω : Perm (Fin n)}
    {f : boardActive (hasUpperRightPattern q ω) ω ≃
      (boardActive (hasUpperRightPattern q ω) ω).image ω}
    (hf : IsBoardTransversal (hasUpperRightPattern q ω) f) :
    hasUpperRightPattern q
      (replaceSubset ω (boardActive (hasUpperRightPattern q ω) ω) f) =
      hasUpperRightPattern q ω := by
  set ω' := replaceSubset ω (boardActive (hasUpperRightPattern q ω) ω) f
  have hfwd : ∀ i y, hasUpperRightPattern q ω i y → hasUpperRightPattern q ω' i y := by
    intro i y h
    obtain ⟨e, hie, hiso, hye, hwhite⟩ := exists_white_hasUpperRightPattern q ω h
    have heq : ∀ r, ω' (e r) = ω (e r) := fun r ↦ replaceSubset_apply_notMem ω _ f (hwhite r)
    exact ⟨e, hie, by simpa only [heq] using hiso, fun r ↦ by rw [heq]; exact hye r⟩
  ext i y
  refine ⟨fun h ↦ ?_, hfwd i y⟩
  obtain ⟨e', he'i, he'iso, he'y, he'white⟩ := exists_white_hasUpperRightPattern q ω' h
  have hnot : ∀ z : Fin n, z ∉ boardActive (hasUpperRightPattern q ω') ω' →
      z ∉ boardActive (hasUpperRightPattern q ω) ω := by
    intro z hz' hz
    have hz_board : hasUpperRightPattern q ω z (ω' z) := by
      simpa only [ω', replaceSubset_apply_mem _ _ _ hz] using hf ⟨z, hz⟩
    exact hz' ((mem_boardActive_iff _ _ _).mpr (hfwd z _ hz_board))
  have heq : ∀ r, ω (e' r) = ω' (e' r) := fun r ↦
    (replaceSubset_apply_notMem ω _ f (hnot (e' r) (he'white r))).symm
  exact ⟨e', he'i, by simpa only [heq] using he'iso, fun r ↦ by rw [heq]; exact he'y r⟩

/-- Replacing `ω` on `boardActive (hasUpperRightPattern q ω) ω` by any board transversal of
`hasUpperRightPattern q ω` preserves `boardActive (hasUpperRightPattern q ω)`. -/
theorem boardActive_hasUpperRightPattern_replaceSubset {n : ℕ} (q : PatternPerm)
    {ω : Perm (Fin n)}
    {f : boardActive (hasUpperRightPattern q ω) ω ≃
      (boardActive (hasUpperRightPattern q ω) ω).image ω}
    (hf : IsBoardTransversal (hasUpperRightPattern q ω) f) :
    boardActive (hasUpperRightPattern q
        (replaceSubset ω (boardActive (hasUpperRightPattern q ω) ω) f))
        (replaceSubset ω (boardActive (hasUpperRightPattern q ω) ω) f) =
      boardActive (hasUpperRightPattern q ω) ω := by
  ext i
  rw [mem_boardActive_iff, hasUpperRightPattern_replaceSubset q hf]
  by_cases hi : i ∈ boardActive (hasUpperRightPattern q ω) ω
  · simp only [replaceSubset_apply_mem _ _ _ hi, hi, iff_true]
    exact hf ⟨i, hi⟩
  · simp only [replaceSubset_apply_notMem _ _ _ hi, mem_boardActive_iff]

private lemma containsPattern_directSum_iff {n : ℕ} (ρ q : PatternPerm) (ω : Perm (Fin n)) :
    ω.ContainsPattern (ρ.directSum q) ↔
      ∃ (e₁ : Fin ρ.size ↪o Fin n) (e₂ : Fin q.size ↪o Fin n),
        (∀ t r, e₁ t < e₂ r) ∧
        (∀ t r, ω (e₁ t) < ω (e₂ r)) ∧
        IsOrderIsomorphic (fun t ↦ ω (e₁ t)) ρ.perm ∧
        IsOrderIsomorphic (fun r ↦ ω (e₂ r)) q.perm := by
  rw [containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, hiso⟩
    let f₁ : Fin ρ.size ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun t ↦ e ((Fin.castAdd q.size t).cast (PatternPerm.size_directSum ρ q).symm))
      (fun a b hab ↦ e.strictMono (Fin.mk_lt_mk.mpr hab))
    let f₂ : Fin q.size ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun r ↦ e ((Fin.natAdd ρ.size r).cast (PatternPerm.size_directSum ρ q).symm))
      (fun a b hab ↦ e.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab _)))
    refine ⟨f₁, f₂, fun t r ↦ e.strictMono (Fin.lt_def.mpr ?_), fun t r ↦ (hiso _ _).mpr ?_,
      fun a b ↦ (hiso _ _).trans ?_, fun a b ↦ (hiso _ _).trans ?_⟩
    · simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega
    · rw [Fin.lt_def, PatternPerm.val_perm_directSum, PatternPerm.val_perm_directSum]
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, t.isLt, ↓reduceDIte,
        not_lt_of_ge (Nat.le_add_right _ _)]
      have := (ρ.perm t).isLt; omega
    · rw [Fin.lt_def, Fin.lt_def, PatternPerm.val_perm_directSum, PatternPerm.val_perm_directSum]
      simp only [Fin.val_cast, Fin.val_castAdd, a.isLt, b.isLt, ↓reduceDIte]
    · rw [Fin.lt_def, Fin.lt_def, PatternPerm.val_perm_directSum, PatternPerm.val_perm_directSum]
      simp only [Fin.val_cast, Fin.val_natAdd, not_lt_of_ge (Nat.le_add_right _ _), ↓reduceDIte,
        Nat.add_lt_add_iff_left, Nat.add_sub_cancel_left]
  · rintro ⟨e₁, e₂, hpos, hval, hiso₁, hiso₂⟩
    let f : Fin (ρ.directSum q).size → Fin n := fun x ↦
      if hx : x.val < ρ.size then e₁ ⟨x.val, hx⟩
      else e₂ ⟨x.val - ρ.size, by have hxlt : x.val < ρ.size + q.size :=
        PatternPerm.size_directSum ρ q ▸ x.isLt; omega⟩
    have hf : StrictMono f := fun a b hab ↦ by
      have hab' : a.val < b.val := hab
      dsimp only [f]
      split_ifs with ha hb hb
      · exact e₁.strictMono (Fin.lt_def.mpr hab')
      · exact hpos _ _
      · omega
      · exact e₂.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    refine ⟨OrderEmbedding.ofStrictMono f hf, fun a b ↦ ?_⟩
    change ω (f a) < ω (f b) ↔ (ρ.directSum q).perm a < (ρ.directSum q).perm b
    rw [Fin.lt_def (a := (ρ.directSum q).perm a), PatternPerm.val_perm_directSum,
      PatternPerm.val_perm_directSum]
    dsimp only [f]
    split_ifs with ha hb hb
    · rw [← Fin.lt_def]; exact hiso₁ ⟨a.val, ha⟩ ⟨b.val, hb⟩
    · refine iff_of_true (hval _ _) ?_; have := (ρ.perm ⟨a.val, ha⟩).isLt; omega
    · refine iff_of_false (hval ⟨b.val, hb⟩ _).not_gt ?_; have := (ρ.perm ⟨b.val, hb⟩).isLt; omega
    · rw [Nat.add_lt_add_iff_left, ← Fin.lt_def]; exact hiso₂ _ _

private lemma sublist_take_of_orderEmb {n m i : ℕ} (ω : Perm (Fin n)) (hi : i ≤ n)
    (e : Fin m ↪o Fin n) (he : ∀ t : Fin m, (e t).val < i) :
    List.Sublist (List.ofFn (fun t : Fin m ↦ ω (e t))) ((List.ofFn ω).take i) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have hlen : ((List.ofFn ω).take i).length = i := by simp [hi]
  let f : Fin (List.ofFn fun t : Fin m ↦ ω (e t)).length ↪o Fin ((List.ofFn ω).take i).length :=
    OrderEmbedding.ofStrictMono
      (fun t ↦ ⟨(e ⟨t.val, by simpa using t.isLt⟩).val, by rw [hlen]; exact he _⟩)
      (fun a b hab ↦ Fin.mk_lt_mk.mpr (e.strictMono (Fin.mk_lt_mk.mpr hab)))
  refine ⟨f, fun t ↦ ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_take, List.getElem_ofFn,
    List.getElem_ofFn]
  exact congrArg ω (Fin.ext rfl)

private lemma sublist_filter_of_forall {α : Type*} {s w : List α} (p : α → Bool)
    (hs : List.Sublist s w) (hp : ∀ x ∈ s, p x = true) : List.Sublist s (w.filter p) := by
  induction hs with
  | slnil => simp
  | cons a _ ih => rw [List.filter_cons]; split_ifs <;> [exact .cons a (ih hp); exact ih hp]
  | cons_cons a _ ih =>
    rw [List.filter_cons, hp a List.mem_cons_self]
    exact .cons_cons a (ih fun x hx ↦ hp x (List.mem_cons_of_mem a hx))

private lemma orderEmb_of_sublist_take {n m i k : ℕ} (ω : Perm (Fin n)) (hi : i ≤ n)
    {s : List (Fin n)}
    (hs : List.Sublist s (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide (x.val < k)))
    (hlen : s.length = m) :
    ∃ e : Fin m ↪o Fin n,
      (∀ t : Fin m, (e t).val < i) ∧ (∀ t : Fin m, (ω (e t)).val < k) ∧
      (∀ t : Fin m, ω (e t) = s[t.val]'(by omega)) := by
  have hsub := hs.trans List.filter_sublist
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq] at hsub
  obtain ⟨f, hf⟩ := hsub
  have htake : ((List.ofFn ω).take i).length = i := by simp [hi]
  let e : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun t ↦ ⟨(f ⟨t.val, by omega⟩).val,
      lt_of_lt_of_le (lt_of_lt_of_eq (f ⟨t.val, by omega⟩).isLt htake) hi⟩)
    (fun a b hab ↦ Fin.mk_lt_mk.mpr (f.strictMono (Fin.mk_lt_mk.mpr hab)))
  have he_val : ∀ t : Fin m, ω (e t) = s[t.val]'(by omega) := fun t ↦ by
    have h1 := hf ⟨t.val, by omega⟩
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_take, List.getElem_ofFn] at h1
    exact Eq.trans (congrArg ω (Fin.ext rfl)) h1.symm
  refine ⟨e, fun t ↦ lt_of_lt_of_eq (f ⟨t.val, by omega⟩).isLt htake, fun t ↦ ?_, he_val⟩
  rw [he_val t]
  exact of_decide_eq_true (List.mem_filter.mp (hs.subset (List.getElem_mem (by omega)))).2

private lemma rowLen_zero_growthDiagram {n : ℕ} (ω : Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).rowLen 0 =
      ((TauCeti.robinsonSchensted
        (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide (x.val < k))).1.headD []).length := by
  rw [rowLen_growthDiagram]
  cases ((TauCeti.robinsonSchensted
    (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide (x.val < k))).1) <;> rfl

private lemma colLen_zero_le_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) :
    μ.colLen 0 ≤ ν.colLen 0 := by
  by_contra hlt
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp
    (h (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hlt))))

private lemma neBoundary_of_growthDiagram_ne_bot {n : ℕ} {F : Fin n → Fin n → Prop}
    {ω : Perm (Fin n)} {i k : ℕ} (hne : IsNEBoundaryVertex F i k)
    (hdiag : growthDiagram ω i k ≠ ⊥) :
    ∃ (hin : i ≤ n) (hkn : k ≤ n) (hi0 : 0 < i) (hk0 : 0 < k),
      F ⟨i - 1, by omega⟩ ⟨k - 1, by omega⟩ := by
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact hdiag (growthDiagram_zero_left ω k)
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact hdiag (growthDiagram_zero_right ω i)
  obtain ⟨hin, hkn, hmem⟩ :=
    (isBoardVertex_iff F i k).mp ((isNEBoundaryVertex_iff F i k).mp hne).1
  exact ⟨hin, hkn, hi0, hk0,
    hmem ⟨i - 1, by omega⟩ (by dsimp; omega) ⟨k - 1, by omega⟩ (by dsimp; omega)⟩

private lemma directSum_orderEmb_pair {n i k : ℕ} {ρ q : PatternPerm} {ω : Perm (Fin n)}
    (e₁ : Fin ρ.size ↪o Fin n) (e₂ : Fin q.size ↪o Fin n)
    (he₁_i : ∀ t, (e₁ t).val < i) (he₂_i : i - 1 < (e₂ ⟨0, q.size_pos⟩).val)
    (he₁_k : ∀ t, (ω (e₁ t)).val < k) (he₂_y : ∀ r, k - 1 < (ω (e₂ r)).val)
    (hiso₁ : IsOrderIsomorphic (fun t ↦ ω (e₁ t)) ρ.perm)
    (hiso₂ : IsOrderIsomorphic (fun r ↦ ω (e₂ r)) q.perm) :
    ∃ (f₁ : Fin ρ.size ↪o Fin n) (f₂ : Fin q.size ↪o Fin n),
      (∀ t r, f₁ t < f₂ r) ∧ (∀ t r, ω (f₁ t) < ω (f₂ r)) ∧
      IsOrderIsomorphic (fun t ↦ ω (f₁ t)) ρ.perm ∧
      IsOrderIsomorphic (fun r ↦ ω (f₂ r)) q.perm := by
  refine ⟨e₁, e₂, fun t r ↦ ?_, fun t r ↦ ?_, hiso₁, hiso₂⟩
  · have h1 : (⟨0, q.size_pos⟩ : Fin q.size) ≤ r := Fin.le_def.mpr (Nat.zero_le r.val)
    have h2 : (e₂ ⟨0, q.size_pos⟩).val ≤ (e₂ r).val := e₂.monotone h1
    have h3 : (e₁ t).val < i := he₁_i t
    exact Fin.lt_def.mpr (by omega)
  · have h1 : (ω (e₁ t)).val < k := he₁_k t
    have h2 : k - 1 < (ω (e₂ r)).val := he₂_y r
    exact Fin.lt_def.mpr (by omega)

private lemma containsPattern_directSum_increasingPerm_iff {n m : ℕ} (hm : 1 ≤ m)
    (q : PatternPerm) (ω : Perm (Fin n)) :
    ω.ContainsPattern ((PatternPerm.increasingPerm m hm).directSum q) ↔
      ∃ i k : ℕ, IsNEBoundaryVertex (hasUpperRightPattern q ω) i k ∧
        m ≤ (growthDiagram ω i k).rowLen 0 := by
  rw [containsPattern_directSum_iff]
  constructor
  · rintro ⟨e₁, e₂, hpos, hval, hiso₁, hiso₂⟩
    let t₀ : Fin (PatternPerm.increasingPerm m hm).size :=
      ⟨m - 1, by rw [PatternPerm.size_increasingPerm]; omega⟩
    let i₀ : ℕ := (e₁ t₀).val + 1
    let k₀ : ℕ := (ω (e₁ t₀)).val + 1
    have hsm₁ : StrictMono (fun t ↦ ω (e₁ t)) := fun a b hab ↦
      (hiso₁ a b).mpr (by
        rw [PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
        exact Fin.lt_def.mpr hab)
    have hle_e₁ : ∀ t, e₁ t ≤ e₁ t₀ := fun t ↦ e₁.monotone (Fin.le_def.mpr (by
      have ht := lt_of_lt_of_eq t.isLt (PatternPerm.size_increasingPerm m hm); dsimp [t₀]; omega))
    have hle_ω₁ : ∀ t, ω (e₁ t) ≤ ω (e₁ t₀) := fun t ↦ hsm₁.monotone (Fin.le_def.mpr (by
      have ht := lt_of_lt_of_eq t.isLt (PatternPerm.size_increasingPerm m hm); dsimp [t₀]; omega))
    have hvert : IsBoardVertex (hasUpperRightPattern q ω) i₀ k₀ :=
      (isBoardVertex_iff _ _ _).mpr ⟨(e₁ t₀).isLt, (ω (e₁ t₀)).isLt, fun a ha b hb ↦
        ⟨e₂, lt_of_le_of_lt (Fin.le_def.mpr (Nat.lt_succ_iff.mp ha)) (hpos t₀ ⟨0, q.size_pos⟩),
         hiso₂, fun r ↦ lt_of_le_of_lt (Fin.le_def.mpr (Nat.lt_succ_iff.mp hb)) (hval t₀ r)⟩⟩
    let w := ((List.ofFn ω).take i₀).filter fun x : Fin n ↦ decide (x.val < k₀)
    have hw_nodup : w.Nodup :=
      ((List.nodup_ofFn.mpr ω.injective).sublist (List.take_sublist _ _)).filter _
    let s := List.ofFn fun t : Fin (PatternPerm.increasingPerm m hm).size ↦ ω (e₁ t)
    have hs_sub : List.Sublist s w := sublist_filter_of_forall _
      (sublist_take_of_orderEmb ω (e₁ t₀).isLt e₁ fun t ↦ Nat.lt_succ_of_le (hle_e₁ t))
      fun x hx ↦ by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
        exact decide_eq_true (Nat.lt_succ_of_le (hle_ω₁ t))
    have hm_row : m ≤ (growthDiagram ω i₀ k₀).rowLen 0 := by
      rw [rowLen_zero_growthDiagram]
      exact (TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
        w hw_nodup m).mp ⟨s, hs_sub, List.sortedLT_ofFn_iff.mpr hsm₁, by simp [s]⟩
    obtain ⟨i, k, _, _, hne, hle_diag⟩ :=
      exists_isNEBoundaryVertex_ge (isFerrersBoard_hasUpperRightPattern q ω) ω hvert
    exact ⟨i, k, hne, hm_row.trans (YoungDiagram.rowLen_le_of_le hle_diag 0)⟩
  · rintro ⟨i, k, hne, hrow⟩
    have hne_bot : growthDiagram ω i k ≠ ⊥ := fun h0 ↦ by simp [h0] at hrow; omega
    obtain ⟨hin, _, _, _, e₂, he₂_i, hiso₂, he₂_y⟩ :=
      neBoundary_of_growthDiagram_ne_bot hne hne_bot
    let w := ((List.ofFn ω).take i).filter fun x : Fin n ↦ decide (x.val < k)
    have hw_nodup : w.Nodup :=
      ((List.nodup_ofFn.mpr ω.injective).sublist (List.take_sublist _ _)).filter _
    rw [rowLen_zero_growthDiagram] at hrow
    obtain ⟨s, hs_sub, hs_sort, hs_len⟩ :=
      (TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
        w hw_nodup m).mpr hrow
    have hs_len' : s.length = (PatternPerm.increasingPerm m hm).size :=
      hs_len.trans (PatternPerm.size_increasingPerm m hm).symm
    obtain ⟨e₁, he₁_i, he₁_k, he₁_val⟩ := orderEmb_of_sublist_take ω hin hs_sub hs_len'
    have hsm_s : StrictMono s.get := List.sortedLT_iff_strictMono_get.mp hs_sort
    have hiso₁ : IsOrderIsomorphic (fun t ↦ ω (e₁ t)) (PatternPerm.increasingPerm m hm).perm := by
      intro a b; dsimp only
      rw [PatternPerm.perm_increasingPerm, Equiv.Perm.one_apply, Equiv.Perm.one_apply,
        he₁_val a, he₁_val b]
      change s.get ⟨a.val, by omega⟩ < s.get ⟨b.val, by omega⟩ ↔ a < b
      exact (hsm_s.lt_iff_lt (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩)).trans
        (Fin.mk_lt_mk.trans Fin.lt_def.symm)
    exact directSum_orderEmb_pair e₁ e₂ he₁_i he₂_i he₁_k he₂_y hiso₁ hiso₂

private lemma containsPattern_directSum_decreasingPerm_iff {n m : ℕ} (hm : 1 ≤ m)
    (q : PatternPerm) (ω : Perm (Fin n)) :
    ω.ContainsPattern ((PatternPerm.decreasingPerm m hm).directSum q) ↔
      ∃ i k : ℕ, IsNEBoundaryVertex (hasUpperRightPattern q ω) i k ∧
        m ≤ (growthDiagram ω i k).colLen 0 := by
  rw [containsPattern_directSum_iff]
  constructor
  · rintro ⟨e₁, e₂, hpos, hval, hiso₁, hiso₂⟩
    let t₀ : Fin (PatternPerm.decreasingPerm m hm).size :=
      ⟨0, by rw [PatternPerm.size_decreasingPerm]; omega⟩
    let t₁ : Fin (PatternPerm.decreasingPerm m hm).size :=
      ⟨m - 1, by rw [PatternPerm.size_decreasingPerm]; omega⟩
    let i₀ : ℕ := (e₁ t₁).val + 1
    let k₀ : ℕ := (ω (e₁ t₀)).val + 1
    have hsa₁ : StrictAnti (fun t ↦ ω (e₁ t)) := fun a b hab ↦
      (hiso₁ b a).mpr (by
        rw [PatternPerm.perm_decreasingPerm, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
        exact Fin.lt_def.mpr hab)
    have hle_e₁ : ∀ t, e₁ t ≤ e₁ t₁ := fun t ↦ e₁.monotone (Fin.le_def.mpr (by
      have ht := lt_of_lt_of_eq t.isLt (PatternPerm.size_decreasingPerm m hm); dsimp [t₁]; omega))
    have hle_ω₁ : ∀ t, ω (e₁ t) ≤ ω (e₁ t₀) := fun t ↦
      hsa₁.antitone (Fin.le_def.mpr (Nat.zero_le t.val))
    have hvert : IsBoardVertex (hasUpperRightPattern q ω) i₀ k₀ :=
      (isBoardVertex_iff _ _ _).mpr ⟨(e₁ t₁).isLt, (ω (e₁ t₀)).isLt, fun a ha b hb ↦
        ⟨e₂, lt_of_le_of_lt (Fin.le_def.mpr (Nat.lt_succ_iff.mp ha)) (hpos t₁ ⟨0, q.size_pos⟩),
         hiso₂, fun r ↦ lt_of_le_of_lt (Fin.le_def.mpr (Nat.lt_succ_iff.mp hb)) (hval t₀ r)⟩⟩
    let w := ((List.ofFn ω).take i₀).filter fun x : Fin n ↦ decide (x.val < k₀)
    let s := List.ofFn fun t : Fin (PatternPerm.decreasingPerm m hm).size ↦ ω (e₁ t)
    have hs_sub : List.Sublist s w := sublist_filter_of_forall _
      (sublist_take_of_orderEmb ω (e₁ t₁).isLt e₁ fun t ↦ Nat.lt_succ_of_le (hle_e₁ t))
      fun x hx ↦ by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
        exact decide_eq_true (Nat.lt_succ_of_le (hle_ω₁ t))
    have hm_col : m ≤ (growthDiagram ω i₀ k₀).colLen 0 := by
      rw [colLen_zero_growthDiagram]
      exact (show s.length = m by simp [s]) ▸
        List.sublist_length_le_lds hs_sub (List.sortedGT_ofFn_iff.mpr hsa₁)
    obtain ⟨i, k, _, _, hne, hle_diag⟩ :=
      exists_isNEBoundaryVertex_ge (isFerrersBoard_hasUpperRightPattern q ω) ω hvert
    exact ⟨i, k, hne, hm_col.trans (colLen_zero_le_of_le hle_diag)⟩
  · rintro ⟨i, k, hne, hcol⟩
    have hne_bot : growthDiagram ω i k ≠ ⊥ := fun h0 ↦ by simp [h0] at hcol; omega
    obtain ⟨hin, _, _, _, e₂, he₂_i, hiso₂, he₂_y⟩ :=
      neBoundary_of_growthDiagram_ne_bot hne hne_bot
    rw [colLen_zero_growthDiagram] at hcol
    obtain ⟨s, hs_sub, hs_sort, hs_len⟩ :=
      List.exists_sortedGT_sublist_length_eq_iff_le_lds.mpr hcol
    have hs_len' : s.length = (PatternPerm.decreasingPerm m hm).size :=
      hs_len.trans (PatternPerm.size_decreasingPerm m hm).symm
    obtain ⟨e₁, he₁_i, he₁_k, he₁_val⟩ := orderEmb_of_sublist_take ω hin hs_sub hs_len'
    have hsa_s : StrictAnti s.get := List.sortedGT_iff_strictAnti_get.mp hs_sort
    have hiso₁ : IsOrderIsomorphic (fun t ↦ ω (e₁ t)) (PatternPerm.decreasingPerm m hm).perm := by
      intro a b; dsimp only
      rw [PatternPerm.perm_decreasingPerm, Fin.revPerm_apply, Fin.revPerm_apply,
        he₁_val a, he₁_val b, Fin.rev_lt_rev]
      change s.get ⟨a.val, by omega⟩ < s.get ⟨b.val, by omega⟩ ↔ b < a
      exact (hsa_s.lt_iff_gt (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩)).trans
        (Fin.mk_lt_mk.trans Fin.lt_def.symm)
    exact directSum_orderEmb_pair e₁ e₂ he₁_i he₂_i he₁_k he₂_y hiso₁ hiso₂

/-- A permutation `ω : Perm (Fin n)` avoids `(increasingPerm m hm).directSum q` if and only if
the first row of `growthDiagram ω i k` has length strictly less than `m` at every northeast
boundary vertex `(i, k)` of `hasUpperRightPattern q ω`. -/
theorem avoidsPattern_directSum_increasingPerm_iff {n m : ℕ} (hm : 1 ≤ m) (q : PatternPerm)
    (ω : Perm (Fin n)) :
    ω.AvoidsPattern ((PatternPerm.increasingPerm m hm).directSum q) ↔
      ∀ i k : ℕ, IsNEBoundaryVertex (hasUpperRightPattern q ω) i k →
        (growthDiagram ω i k).rowLen 0 < m := by
  rw [avoidsPattern_iff, containsPattern_directSum_increasingPerm_iff hm q ω, not_exists]
  simp only [not_exists, not_and, not_le]

/-- A permutation `ω : Perm (Fin n)` avoids `(decreasingPerm m hm).directSum q` if and only if
the first column of `growthDiagram ω i k` has length strictly less than `m` at every northeast
boundary vertex `(i, k)` of `hasUpperRightPattern q ω`. -/
theorem avoidsPattern_directSum_decreasingPerm_iff {n m : ℕ} (hm : 1 ≤ m) (q : PatternPerm)
    (ω : Perm (Fin n)) :
    ω.AvoidsPattern ((PatternPerm.decreasingPerm m hm).directSum q) ↔
      ∀ i k : ℕ, IsNEBoundaryVertex (hasUpperRightPattern q ω) i k →
        (growthDiagram ω i k).colLen 0 < m := by
  rw [avoidsPattern_iff, containsPattern_directSum_decreasingPerm_iff hm q ω, not_exists]
  simp only [not_exists, not_and, not_le]

private lemma isNEBoundaryVertex_congr {n : ℕ} {F₁ F₂ : Fin n → Fin n → Prop} (hF : F₁ = F₂)
    {i k : ℕ} : IsNEBoundaryVertex F₁ i k ↔ IsNEBoundaryVertex F₂ i k := by
  subst hF; rfl

private lemma boardDualPerm_congr {n : ℕ} {F₁ F₂ : Fin n → Fin n → Prop} (h : F₁ = F₂)
    (hF₁ : IsFerrersBoard F₁) (hF₂ : IsFerrersBoard F₂) (ω : Perm (Fin n)) :
    boardDualPerm F₁ hF₁ ω = boardDualPerm F₂ hF₂ ω := by
  subst h; rfl

private lemma hasUpperRightPattern_boardDualPerm {n : ℕ} (q : PatternPerm) (ω : Perm (Fin n)) :
    hasUpperRightPattern q
        (boardDualPerm (hasUpperRightPattern q ω) (isFerrersBoard_hasUpperRightPattern q ω) ω) =
      hasUpperRightPattern q ω := by
  rw [boardDualPerm_def]
  exact hasUpperRightPattern_replaceSubset q
    (isBoardTransversal_boardDualTransversal (isFerrersBoard_hasUpperRightPattern q ω) ω)

private lemma boardDualPerm_hasUpperRightPattern_involutive {n : ℕ} (q : PatternPerm)
    (ω : Perm (Fin n)) :
    boardDualPerm (hasUpperRightPattern q
        (boardDualPerm (hasUpperRightPattern q ω) (isFerrersBoard_hasUpperRightPattern q ω) ω))
        (isFerrersBoard_hasUpperRightPattern q _)
        (boardDualPerm (hasUpperRightPattern q ω)
          (isFerrersBoard_hasUpperRightPattern q ω) ω) = ω := by
  rw [boardDualPerm_congr (hasUpperRightPattern_boardDualPerm q ω) _
    (isFerrersBoard_hasUpperRightPattern q ω) _, boardDualPerm_involutive]

private lemma avoids_directSum_inc_iff_dual_dec {n m : ℕ} (hm : 1 ≤ m) (q : PatternPerm)
    (ω : Perm (Fin n)) :
    ω.AvoidsPattern ((PatternPerm.increasingPerm m hm).directSum q) ↔
      (boardDualPerm (hasUpperRightPattern q ω) (isFerrersBoard_hasUpperRightPattern q ω)
        ω).AvoidsPattern ((PatternPerm.decreasingPerm m hm).directSum q) := by
  have hF_eq := hasUpperRightPattern_boardDualPerm q ω
  rw [avoidsPattern_directSum_increasingPerm_iff hm q ω,
    avoidsPattern_directSum_decreasingPerm_iff hm q]
  refine ⟨fun h i k hne' ↦ ?_, fun h i k hne ↦ ?_⟩
  · have hne := (isNEBoundaryVertex_congr hF_eq).mp hne'
    rw [growthDiagram_boardDualPerm_neBoundary _ _ ω hne, YoungDiagram.colLen_transpose]
    exact h i k hne
  · have hcol := h i k ((isNEBoundaryVertex_congr hF_eq).mpr hne)
    rwa [growthDiagram_boardDualPerm_neBoundary _ _ ω hne, YoungDiagram.colLen_transpose] at hcol

private lemma avoids_directSum_dec_iff_dual_inc {n m : ℕ} (hm : 1 ≤ m) (q : PatternPerm)
    (ω : Perm (Fin n)) :
    ω.AvoidsPattern ((PatternPerm.decreasingPerm m hm).directSum q) ↔
      (boardDualPerm (hasUpperRightPattern q ω) (isFerrersBoard_hasUpperRightPattern q ω)
        ω).AvoidsPattern ((PatternPerm.increasingPerm m hm).directSum q) := by
  simpa only [boardDualPerm_hasUpperRightPattern_involutive] using
    (avoids_directSum_inc_iff_dual_dec hm q
      (boardDualPerm (hasUpperRightPattern q ω)
        (isFerrersBoard_hasUpperRightPattern q ω) ω)).symm

/-- **Backelin--West--Xin bijection**: explicit involution equivalence between
`(12...m ⊕ q)`-avoiding and `(m...21 ⊕ q)`-avoiding permutations in `Perm (Fin n)` via
Krattenthaler's growth-diagram duality on `hasUpperRightPattern q`. -/
noncomputable def avoidsDirectSumIncDecEquiv (m : ℕ) (hm : 1 ≤ m) (q : PatternPerm) (n : ℕ) :
    avoidsFinset n ((PatternPerm.increasingPerm m hm).directSum q) ≃
      avoidsFinset n ((PatternPerm.decreasingPerm m hm).directSum q) where
  toFun x :=
    ⟨boardDualPerm (hasUpperRightPattern q x.val)
        (isFerrersBoard_hasUpperRightPattern q x.val) x.val,
      mem_avoidsFinset.mpr
        ((avoids_directSum_inc_iff_dual_dec hm q x.val).mp (mem_avoidsFinset.mp x.property))⟩
  invFun y :=
    ⟨boardDualPerm (hasUpperRightPattern q y.val)
        (isFerrersBoard_hasUpperRightPattern q y.val) y.val,
      mem_avoidsFinset.mpr
        ((avoids_directSum_dec_iff_dual_inc hm q y.val).mp (mem_avoidsFinset.mp y.property))⟩
  left_inv x := Subtype.ext (boardDualPerm_hasUpperRightPattern_involutive q x.val)
  right_inv y := Subtype.ext (boardDualPerm_hasUpperRightPattern_involutive q y.val)

/-- Pointwise action of `avoidsDirectSumIncDecEquiv` on `Perm (Fin n)`. -/
@[simp] theorem avoidsDirectSumIncDecEquiv_apply (m : ℕ) (hm : 1 ≤ m) (q : PatternPerm) (n : ℕ)
    (x : avoidsFinset n ((PatternPerm.increasingPerm m hm).directSum q)) :
    ((avoidsDirectSumIncDecEquiv m hm q n x : Perm (Fin n))) =
      boardDualPerm (hasUpperRightPattern q x.val)
        (isFerrersBoard_hasUpperRightPattern q x.val) x.val := by rfl

/-- Pointwise action of `(avoidsDirectSumIncDecEquiv m hm q n).symm` on `Perm (Fin n)`. -/
@[simp] theorem avoidsDirectSumIncDecEquiv_symm_apply (m : ℕ) (hm : 1 ≤ m) (q : PatternPerm)
    (n : ℕ) (y : avoidsFinset n ((PatternPerm.decreasingPerm m hm).directSum q)) :
    (((avoidsDirectSumIncDecEquiv m hm q n).symm y : Perm (Fin n))) =
      boardDualPerm (hasUpperRightPattern q y.val)
        (isFerrersBoard_hasUpperRightPattern q y.val) y.val := by rfl

/-- Cardinality equality `|S_n(12...m ⊕ q)| = |S_n(m...21 ⊕ q)|` for all `m ≥ 1`, `q`, and
`n`. -/
theorem card_avoidsFinset_directSum_inc_eq_dec (m : ℕ) (hm : 1 ≤ m) (q : PatternPerm) (n : ℕ) :
    (avoidsFinset n ((PatternPerm.increasingPerm m hm).directSum q)).card =
      (avoidsFinset n ((PatternPerm.decreasingPerm m hm).directSum q)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (avoidsDirectSumIncDecEquiv m hm q n)

end ShapeWilf

end Equiv.Perm

namespace PatternPerm

/-- **Backelin--West--Xin theorem**: for every `m ≥ 1` and every pattern `q : PatternPerm`,
`(increasingPerm m hm).directSum q` and `(decreasingPerm m hm).directSum q` are
Wilf-equivalent. -/
theorem isWilfEquivalent_directSum_increasing_decreasing (m : ℕ) (hm : 1 ≤ m) (q : PatternPerm) :
    IsWilfEquivalent ((increasingPerm m hm).directSum q)
      ((decreasingPerm m hm).directSum q) :=
  fun n ↦ by
    simpa only [Equiv.Perm.avoidsFinset_def] using
      Equiv.Perm.card_avoidsFinset_directSum_inc_eq_dec m hm q n

end PatternPerm

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 3` -/

namespace Equiv.Perm

section ShapeWilfWitnesses

/-- Concrete `Fin 3` non-vacuity and nontrivial bijection witness for `m = 2` and
`q = PatternPerm.perm1`: `12 ⊕ 1 = 123`, `21 ⊕ 1 = 213`, both avoidance classes in `Perm (Fin 3)`
have size `5`, and `avoidsDirectSumIncDecEquiv` maps `213` (`Equiv.swap 0 1`) to `123` (`1`). -/
theorem shapeWilf_witness_fin3 :
    (PatternPerm.increasingPerm 2 (by decide)).directSum PatternPerm.perm1 = PatternPerm.perm123 ∧
      (PatternPerm.decreasingPerm 2 (by decide)).directSum PatternPerm.perm1 =
        PatternPerm.perm213 ∧
      (Equiv.Perm.avoidsFinset 3
        ((PatternPerm.increasingPerm 2 (by decide)).directSum PatternPerm.perm1)).card = 5 ∧
      (Equiv.Perm.avoidsFinset 3
        ((PatternPerm.decreasingPerm 2 (by decide)).directSum PatternPerm.perm1)).card = 5 ∧
      (Equiv.Perm.avoidsDirectSumIncDecEquiv 2 (by decide) PatternPerm.perm1 3
        ⟨Equiv.swap (0 : Fin 3) 1, Equiv.Perm.mem_avoidsFinset.mpr (by decide)⟩).val = 1 := by
  have h213 : (PatternPerm.decreasingPerm 2 (by decide)).directSum PatternPerm.perm1 =
      PatternPerm.perm213 := by decide
  refine ⟨by decide, h213, by decide, by decide, ?_⟩
  let ω : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let res := Equiv.Perm.avoidsDirectSumIncDecEquiv 2 (by decide) PatternPerm.perm1 3
    ⟨ω, Equiv.Perm.mem_avoidsFinset.mpr (by decide)⟩
  have hres_av : res.val.AvoidsPattern PatternPerm.perm213 :=
    h213 ▸ (Equiv.Perm.mem_avoidsFinset.mp res.property)
  have h2not : (2 : Fin 3) ∉ Equiv.Perm.boardActive
      (Equiv.Perm.hasUpperRightPattern PatternPerm.perm1 ω) ω := by
    rw [Equiv.Perm.mem_boardActive_iff]; rintro ⟨e, he, _, _⟩
    have hlt : (2 : Fin 3) < e ⟨0, PatternPerm.perm1.size_pos⟩ := he; omega
  have hres2 : res.val 2 = 2 := by
    change Equiv.Perm.boardDualPerm _ _ ω 2 = 2
    rw [Equiv.Perm.boardDualPerm_def, Equiv.Perm.replaceSubset_apply_notMem _ _ _ h2not]; decide
  have h01 : res.val 0 ≠ 2 := fun h ↦ absurd (res.val.injective (h.trans hres2.symm)) (by decide)
  have h11 : res.val 1 ≠ 2 := fun h ↦ absurd (res.val.injective (h.trans hres2.symm)) (by decide)
  have hne01 : res.val 1 ≠ res.val 0 := fun h ↦ absurd (res.val.injective h) (by decide)
  have h0_zero : res.val 0 = 0 := by
    by_contra h0ne
    exact (Equiv.Perm.avoidsPattern_perm213_iff res.val).mp hres_av 0 1 2
      (by decide) (by decide)
      ⟨by rw [show res.val 0 = 1 by omega, show res.val 1 = 0 by omega]; decide,
       by rw [show res.val 0 = 1 by omega, hres2]; decide⟩
  have h1_one : res.val 1 = 1 := by omega
  refine Equiv.ext fun i ↦ ?_
  fin_cases i <;> simpa using ‹_›

end ShapeWilfWitnesses

end Equiv.Perm
