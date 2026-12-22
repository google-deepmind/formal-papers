module

public import PaperLib.Combinatorics.PositionalGame.Achievement
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Geometric Lines, Halving Colorings, and Multidimensional Tic-Tac-Toe

Geometric lines in $[n]^d$, direction-word parameterizations and exact line counts, proper and
halving colorings, the geometric and halving Hales–Jewett numbers $\mathrm{HJ}(n)$ and
$\mathrm{HJ}_{1/2}(n)$ with thresholds and base values, and the Maker–Maker $n^d$ Tic-Tac-Toe
achievement game with its soft existential first-player-win criteria.

## Main declarations

- `Combinatorics.IsGeometricLine`, `Combinatorics.isGeometricLine_def`,
  `Combinatorics.isGeometricLine_iff`, `Combinatorics.IsGeometricLine.card_eq`,
  `Combinatorics.column_arithProg_iff_val_zero`, `Combinatorics.column_arithProg_iff_cases`,
  `Combinatorics.geometricLineOfWord`, `Combinatorics.revGeometricWord`,
  `Combinatorics.revGeometricWord_ne_self`, `Combinatorics.geometricLines`,
  `Combinatorics.mem_geometricLines`, `Combinatorics.isGeometricLine_iff_exists_word`,
  `Combinatorics.image_geometricLineOfWord_eq_iff`,
  `Combinatorics.two_mul_card_geometricLines_add_pow`, `Combinatorics.card_geometricLines`,
  `Combinatorics.card_geometricLines_one`, `Combinatorics.isGeometricLine_empty_dim_iff`,
  `Combinatorics.geometricLines_zero`, `Combinatorics.Line.isGeometricLine_image`,
  `Combinatorics.Line.image_mem_geometricLines`
- `Combinatorics.IsProperGeometricColoring`, `Combinatorics.isProperGeometricColoring_def`,
  `Combinatorics.isProperGeometricColoring_iff`, `Combinatorics.not_isProperGeometricColoring_iff`,
  `Combinatorics.isProperGeometricColoring_comp_injective_iff_of_nonempty`,
  `Combinatorics.isProperGeometricColoring_comp_injective_iff`,
  `Combinatorics.IsProperGeometricColoring.comp_injective`,
  `Combinatorics.isProperGeometricColoring_comp_equiv`,
  `Combinatorics.isProperGeometricColoring_not_comp`, `Combinatorics.IsHalvingColoring`,
  `Combinatorics.isHalvingColoring_def`, `Combinatorics.isHalvingColoring_iff`,
  `Combinatorics.isHalvingColoring_iff_card_true`, `Combinatorics.card_filter_isHalvingColoring`
- `Combinatorics.ticTacToeUpperFamily`, `Combinatorics.mem_ticTacToeUpperFamily`,
  `Combinatorics.isUpperSet_ticTacToeUpperFamily`, `Combinatorics.moverDraws_ticTacToe`,
  `Combinatorics.geometricHalesJewett`, `Combinatorics.halvingHalesJewett`,
  `Combinatorics.not_isProperGeometricColoring_geometricHalesJewett`,
  `Combinatorics.not_isProperGeometricColoring_halvingHalesJewett`,
  `Combinatorics.one_le_geometricHalesJewett`, `Combinatorics.one_le_halvingHalesJewett`,
  `Combinatorics.halvingHalesJewett_le_geometricHalesJewett`,
  `Combinatorics.two_le_halvingHalesJewett`, `Combinatorics.two_le_geometricHalesJewett`,
  `Combinatorics.geometricHalesJewett_one`, `Combinatorics.halvingHalesJewett_one`,
  `Combinatorics.geometricHalesJewett_two`, `Combinatorics.halvingHalesJewett_two`,
  `Combinatorics.not_isProperGeometricColoring_of_le`,
  `Combinatorics.not_isProperGeometricColoring_of_geometricHalesJewett_le`,
  `Combinatorics.exists_isProperGeometricColoring_of_lt_geometricHalesJewett`,
  `Combinatorics.exists_isProperGeometricColoring_of_lt_geometricHalesJewett_of_two_le`,
  `Combinatorics.exists_isHalvingColoring_and_isProper_of_lt_halvingHalesJewett`,
  `Combinatorics.exists_partition_of_moverDraws_of_opponentDraws`,
  `Combinatorics.moverWins_ticTacToe_of_forall_isHalvingColoring`,
  `Combinatorics.moverWins_ticTacToe_halvingHalesJewett`,
  `Combinatorics.moverWins_ticTacToe_of_geometricHalesJewett_le`

## References

* Pranav Avadhanam, Siddhartha G. Jena, *Restricted Positional Games*, arXiv:2108.12839 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Geometric Lines, Direction Words, and Exact Enumeration -/

section GeometricLine

/-- A subset $g \subseteq [n]^d$ is a geometric line if its elements can be arranged as the $n$
distinct rows of an $n \times d$ matrix whose columns are arithmetic progressions with common
difference in $\{-1, 0, 1\}$. -/
def IsGeometricLine {n d : ℕ} (g : Finset (Fin d → Fin n)) : Prop :=
  ∃ v : Fin n → (Fin d → Fin n), Function.Injective v ∧ Finset.univ.image v = g ∧
    ∀ j : Fin d, ∃ a δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
      ∀ k : Fin n, ((v k j : ℕ) : ℤ) = a + δ * (k : ℤ)

/-- Definitional unfolding of `Combinatorics.IsGeometricLine`. -/
lemma isGeometricLine_def {n d : ℕ} (g : Finset (Fin d → Fin n)) :
    IsGeometricLine g ↔
      ∃ v : Fin n → (Fin d → Fin n), Function.Injective v ∧ Finset.univ.image v = g ∧
        ∀ j : Fin d, ∃ a δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
          ∀ k : Fin n, ((v k j : ℕ) : ℤ) = a + δ * (k : ℤ) := Iff.rfl

@[simp, grind =]
lemma isGeometricLine_iff {n d : ℕ} {g : Finset (Fin d → Fin n)} :
    IsGeometricLine g ↔
      ∃ v : Fin n → (Fin d → Fin n), Function.Injective v ∧ Finset.univ.image v = g ∧
        ∀ j : Fin d, ∃ a δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
          ∀ k : Fin n, ((v k j : ℕ) : ℤ) = a + δ * (k : ℤ) := Iff.rfl

/-- Every geometric line in $[n]^d$ has cardinality $n$. -/
theorem IsGeometricLine.card_eq {n d : ℕ} {g : Finset (Fin d → Fin n)} (hg : IsGeometricLine g) :
    g.card = n := by
  obtain ⟨v, hv, rfl, -⟩ := hg; rw [Finset.card_image_of_injective _ hv, Finset.card_fin]

/-- For $n \ge 1$, a column `u : Fin n → Fin n` forms an arithmetic progression with step in
`{-1, 0, 1}` if and only if its initial term is `u ⟨0, hn⟩`. -/
theorem column_arithProg_iff_val_zero {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Fin n) :
    (∃ a δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
      ∀ k : Fin n, ((u k : ℕ) : ℤ) = a + δ * (k : ℤ)) ↔
    ∃ δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
      ∀ k : Fin n, ((u k : ℕ) : ℤ) = ((u ⟨0, hn⟩ : ℕ) : ℤ) + δ * (k : ℤ) := by
  refine ⟨?_, fun ⟨δ, hδ, hk⟩ ↦ ⟨((u ⟨0, hn⟩ : ℕ) : ℤ), δ, hδ, hk⟩⟩
  rintro ⟨a, δ, hδ, hk⟩
  have h0 := hk ⟨0, hn⟩; dsimp only at h0
  exact ⟨δ, hδ, fun k ↦ by have hk' := hk k; omega⟩

/-- For $n \ge 1$, a column `u : Fin n → Fin n` forms an arithmetic progression with step in
`{-1, 0, 1}` if and only if it is the identity, the reversal `Fin.rev`, or a constant map. -/
theorem column_arithProg_iff_cases {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Fin n) :
    (∃ a δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
      ∀ k : Fin n, ((u k : ℕ) : ℤ) = a + δ * (k : ℤ)) ↔
    (∀ k : Fin n, u k = k) ∨ (∀ k : Fin n, u k = Fin.rev k) ∨
      (∃ c : Fin n, ∀ k : Fin n, u k = c) := by
  constructor
  · rintro ⟨a, δ, hδ, hk⟩
    have h0 := hk ⟨0, hn⟩
    have h0_lt : (u ⟨0, hn⟩ : ℕ) < n := (u ⟨0, hn⟩).isLt
    have hlast := hk ⟨n - 1, by omega⟩
    have hlast_lt : (u ⟨n - 1, by omega⟩ : ℕ) < n := (u ⟨n - 1, by omega⟩).isLt
    dsimp only at h0 hlast
    rcases hδ with rfl | rfl | rfl
    · exact Or.inr (Or.inl fun k ↦ Fin.ext (by
        have hk' := hk k; have hk_lt := k.isLt; rw [Fin.val_rev]; omega))
    · exact Or.inr (Or.inr ⟨u ⟨0, hn⟩, fun k ↦ Fin.ext (by have hk' := hk k; omega)⟩)
    · exact Or.inl fun k ↦ Fin.ext (by have hk' := hk k; omega)
  · rintro (hId | hRev | ⟨c, hConst⟩)
    · exact ⟨0, 1, Or.inr (Or.inr rfl), fun k ↦ by rw [hId k]; omega⟩
    · exact ⟨(n : ℤ) - 1, -1, Or.inl rfl, fun k ↦ by
        have hk_lt := k.isLt; rw [hRev k, Fin.val_rev]; omega⟩
    · exact ⟨((c : ℕ) : ℤ), 0, Or.inr (Or.inl rfl), fun k ↦ by rw [hConst k]; omega⟩

/-- The parameterized map $[n] \to [n]^d$ associated with a direction word
`w : Fin d → Bool ⊕ Fin n`, sending coordinate `j` to `k` on `Sum.inl true`, `Fin.rev k` on
`Sum.inl false`, and constant `c` on `Sum.inr c`. -/
def geometricLineOfWord {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) (k : Fin n) (j : Fin d) : Fin n :=
  match w j with | Sum.inl true => k | Sum.inl false => Fin.rev k | Sum.inr c => c

/-- Definitional unfolding of `Combinatorics.geometricLineOfWord`. -/
lemma geometricLineOfWord_def {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) (k : Fin n) (j : Fin d) :
    geometricLineOfWord w k j =
      match w j with | Sum.inl true => k | Sum.inl false => Fin.rev k | Sum.inr c => c := rfl

lemma geometricLineOfWord_eq_of_inl_true {n d : ℕ} {w : Fin d → Bool ⊕ Fin n} {j : Fin d}
    (h : w j = Sum.inl true) (k : Fin n) : geometricLineOfWord w k j = k := by
  rw [geometricLineOfWord_def, h]

lemma geometricLineOfWord_eq_of_inl_false {n d : ℕ} {w : Fin d → Bool ⊕ Fin n} {j : Fin d}
    (h : w j = Sum.inl false) (k : Fin n) : geometricLineOfWord w k j = Fin.rev k := by
  rw [geometricLineOfWord_def, h]

lemma geometricLineOfWord_eq_of_inr {n d : ℕ} {w : Fin d → Bool ⊕ Fin n} {j : Fin d} {c : Fin n}
    (h : w j = Sum.inr c) (k : Fin n) : geometricLineOfWord w k j = c := by
  rw [geometricLineOfWord_def, h]

@[simp] lemma geometricLineOfWord_const_inl_true {n d : ℕ} (k : Fin n) (j : Fin d) :
    geometricLineOfWord (fun _ : Fin d ↦ (Sum.inl true : Bool ⊕ Fin n)) k j = k := rfl

@[simp] lemma geometricLineOfWord_const_inl_false {n d : ℕ} (k : Fin n) (j : Fin d) :
    geometricLineOfWord (fun _ : Fin d ↦ (Sum.inl false : Bool ⊕ Fin n)) k j = Fin.rev k := rfl

@[simp] lemma geometricLineOfWord_inr_comp {n d : ℕ} (x : Fin d → Fin n) (k : Fin n) (j : Fin d) :
    geometricLineOfWord (fun i : Fin d ↦ (Sum.inr (x i) : Bool ⊕ Fin n)) k j = x j := rfl

/-- Reversal of a direction word `w : Fin d → Bool ⊕ Fin n`, flipping `Sum.inl true` and
`Sum.inl false` while leaving constant coordinates `Sum.inr c` fixed. -/
def revGeometricWord {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) (j : Fin d) : Bool ⊕ Fin n :=
  match w j with | Sum.inl b => Sum.inl (!b) | Sum.inr c => Sum.inr c

/-- Definitional unfolding of `Combinatorics.revGeometricWord`. -/
lemma revGeometricWord_def {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) (j : Fin d) :
    revGeometricWord w j =
      match w j with | Sum.inl b => Sum.inl (!b) | Sum.inr c => Sum.inr c := rfl

@[simp] lemma revGeometricWord_revGeometricWord {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) :
    revGeometricWord (revGeometricWord w) = w := by
  funext j; rw [revGeometricWord_def, revGeometricWord_def]; rcases w j with (_ | _) | c <;> rfl

@[simp] lemma isLeft_revGeometricWord {n d : ℕ} (w : Fin d → Bool ⊕ Fin n) (j : Fin d) :
    (revGeometricWord w j).isLeft = (w j).isLeft := by
  rw [revGeometricWord_def]; rcases w j with b | c <;> rfl

@[simp] lemma geometricLineOfWord_revGeometricWord {n d : ℕ} (w : Fin d → Bool ⊕ Fin n)
    (k : Fin n) :
    geometricLineOfWord (revGeometricWord w) k = geometricLineOfWord w (Fin.rev k) := by
  funext j
  rw [geometricLineOfWord_def, geometricLineOfWord_def, revGeometricWord_def]
  rcases w j with (_ | _) | c <;> simp

/-- Any non-constant direction word `w : Fin d → Bool ⊕ Fin n` (having at least one `Sum.inl`
coordinate) is distinct from its reversal `revGeometricWord w`. -/
theorem revGeometricWord_ne_self {n d : ℕ} {w : Fin d → Bool ⊕ Fin n}
    (hw : ∃ j, (w j).isLeft) : revGeometricWord w ≠ w := by
  obtain ⟨j, hj⟩ := hw; intro hEq
  have hjEq := congr_fun hEq j; rw [revGeometricWord_def] at hjEq
  rcases h : w j with (_ | _) | c <;> rw [h] at hj hjEq <;> simp at hj hjEq

/-- The finite collection $\mathcal{L}(n, d)$ of all geometric lines in $[n]^d$. -/
noncomputable def geometricLines (n d : ℕ) : Finset (Finset (Fin d → Fin n)) :=
  @Finset.filter (Finset (Fin d → Fin n)) IsGeometricLine (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Combinatorics.geometricLines`. -/
lemma geometricLines_def (n d : ℕ) :
    geometricLines n d =
      @Finset.filter (Finset (Fin d → Fin n)) IsGeometricLine (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_geometricLines {n d : ℕ} {g : Finset (Fin d → Fin n)} :
    g ∈ geometricLines n d ↔ IsGeometricLine g := by
  rw [geometricLines_def, @Finset.mem_filter]; exact and_iff_right (Finset.mem_univ g)

private lemma injective_geometricLineOfWord_of_isLeft {n d : ℕ} {w : Fin d → Bool ⊕ Fin n}
    (hw : ∃ j, (w j).isLeft) : Function.Injective (geometricLineOfWord w) := by
  obtain ⟨j, hj⟩ := hw; intro k₁ k₂ hEq
  have hEqj := congr_fun hEq j
  rw [geometricLineOfWord_def, geometricLineOfWord_def] at hEqj
  rcases h : w j with (_ | _) | c
  · rw [h] at hEqj; exact Fin.rev_injective hEqj
  · rwa [h] at hEqj
  · rw [h] at hj; simp at hj

private lemma isGeometricLine_image_geometricLineOfWord {n d : ℕ} {w : Fin d → Bool ⊕ Fin n}
    (hn : 1 ≤ n) (hw : ∃ j, (w j).isLeft) :
    IsGeometricLine (Finset.univ.image (geometricLineOfWord w)) := by
  refine ⟨geometricLineOfWord w, injective_geometricLineOfWord_of_isLeft hw, rfl, fun j ↦ ?_⟩
  rw [column_arithProg_iff_cases hn]
  rcases h : w j with (_ | _) | c
  · exact Or.inr (Or.inl fun k ↦ geometricLineOfWord_eq_of_inl_false h k)
  · exact Or.inl fun k ↦ geometricLineOfWord_eq_of_inl_true h k
  · exact Or.inr (Or.inr ⟨c, fun k ↦ geometricLineOfWord_eq_of_inr h k⟩)

/-- For $n \ge 2$, geometric lines in $[n]^d$ are precisely the images of non-constant direction
words `w : Fin d → Bool ⊕ Fin n` (having at least one `Sum.inl` coordinate). -/
theorem isGeometricLine_iff_exists_word {n d : ℕ} (hn : 2 ≤ n) {g : Finset (Fin d → Fin n)} :
    IsGeometricLine g ↔
      ∃ w : Fin d → Bool ⊕ Fin n,
        (∃ j, (w j).isLeft) ∧ Finset.univ.image (geometricLineOfWord w) = g := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨?_, fun ⟨w, hw, hg⟩ ↦ hg ▸ isGeometricLine_image_geometricLineOfWord hn1 hw⟩
  rintro ⟨v, hv, rfl, hcol⟩
  have hChoice : ∀ j : Fin d, ∃ s : Bool ⊕ Fin n,
      ∀ k : Fin n, v k j = match s with
        | Sum.inl true => k | Sum.inl false => Fin.rev k | Sum.inr c => c := fun j ↦ by
    rcases (column_arithProg_iff_cases hn1 (fun k ↦ v k j)).mp (hcol j) with
      hId | hRev | ⟨c, hConst⟩
    · exact ⟨Sum.inl true, hId⟩
    · exact ⟨Sum.inl false, hRev⟩
    · exact ⟨Sum.inr c, hConst⟩
  choose w hw using hChoice
  have hvEq : v = geometricLineOfWord w := funext fun k ↦ funext fun j ↦ hw j k
  refine ⟨w, ?_, by rw [hvEq]⟩
  by_contra hNoLeft; push Not at hNoLeft
  have hEq01 : v ⟨0, by omega⟩ = v ⟨1, by omega⟩ := funext fun j ↦ by
    rw [hvEq, geometricLineOfWord_def, geometricLineOfWord_def]
    rcases h : w j with b | c
    · exact absurd (h ▸ rfl : (w j).isLeft = true) (by simp [hNoLeft j])
    · rfl
  have hIdx := hv hEq01
  simp only [Fin.mk.injEq, zero_ne_one] at hIdx

private lemma geometricLineOfWord_injective {n d : ℕ} (hn : 2 ≤ n) :
    Function.Injective (geometricLineOfWord (n := n) (d := d)) := by
  intro w₁ w₂ hEq; funext j
  have h0 : (geometricLineOfWord w₁ ⟨0, by omega⟩ j).val =
      (geometricLineOfWord w₂ ⟨0, by omega⟩ j).val := by rw [hEq]
  have h1 : (geometricLineOfWord w₁ ⟨1, by omega⟩ j).val =
      (geometricLineOfWord w₂ ⟨1, by omega⟩ j).val := by rw [hEq]
  rcases hw₁ : w₁ j with (_ | _) | c₁ <;> rcases hw₂ : w₂ j with (_ | _) | c₂ <;>
    simp only [geometricLineOfWord_def, hw₁, hw₂, Fin.val_rev] at h0 h1
  all_goals first | rfl | exact congr_arg Sum.inr (Fin.ext h0) | omega

/-- For $n \ge 2$ and a non-constant direction word `w₁`, another direction word `w₂` generates the
same geometric line image in $[n]^d$ if and only if `w₂ = w₁` or `w₂ = revGeometricWord w₁`. -/
theorem image_geometricLineOfWord_eq_iff {n d : ℕ} (hn : 2 ≤ n)
    {w₁ w₂ : Fin d → Bool ⊕ Fin n} (hw₁ : ∃ j, (w₁ j).isLeft) :
    Finset.univ.image (geometricLineOfWord w₁) = Finset.univ.image (geometricLineOfWord w₂) ↔
      w₂ = w₁ ∨ w₂ = revGeometricWord w₁ := by
  have hRevImg : ∀ u : Fin d → Bool ⊕ Fin n,
      Finset.univ.image (geometricLineOfWord (revGeometricWord u)) =
        Finset.univ.image (geometricLineOfWord u) := fun u ↦ by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, geometricLineOfWord_revGeometricWord]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.rev, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a.rev, by simpa using ha⟩⟩
  refine ⟨fun hImg ↦ ?_, fun h ↦ h.elim (fun hEq ↦ by rw [hEq]) fun hEq ↦ by rw [hEq, hRevImg]⟩
  obtain ⟨j₀, hj₀⟩ := hw₁
  have hProj : Finset.univ.image (fun k : Fin n ↦ geometricLineOfWord w₁ k j₀) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective, Finset.card_fin, Fintype.card_fin]
    rcases h : w₁ j₀ with (_ | _) | c
    · intro a b hab; dsimp only at hab
      rw [geometricLineOfWord_eq_of_inl_false h, geometricLineOfWord_eq_of_inl_false h] at hab
      exact Fin.rev_injective hab
    · intro a b hab; dsimp only at hab
      rwa [geometricLineOfWord_eq_of_inl_true h, geometricLineOfWord_eq_of_inl_true h] at hab
    · rw [h] at hj₀; simp at hj₀
  have hProj₂ :
      Finset.univ.image (fun k : Fin n ↦ geometricLineOfWord w₂ k j₀) = Finset.univ := by
    have hComp : ∀ w : Fin d → Bool ⊕ Fin n,
        Finset.univ.image (fun k : Fin n ↦ geometricLineOfWord w k j₀) =
          (Finset.univ.image (geometricLineOfWord w)).image (fun x ↦ x j₀) := fun w ↦ by
      rw [Finset.image_image]; rfl
    rw [hComp w₂, ← hImg, ← hComp w₁, hProj]
  have hw₂Left : (w₂ j₀).isLeft := by
    rcases h : w₂ j₀ with b | c
    · rfl
    · exfalso
      have hSub : Finset.univ.image (fun k : Fin n ↦ geometricLineOfWord w₂ k j₀) ⊆ {c} := by
        intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        rw [geometricLineOfWord_eq_of_inr h, Finset.mem_singleton]
      have hCard := Finset.card_le_card hSub
      rw [hProj₂, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hCard; omega
  suffices hMatch : ∀ u : Fin d → Bool ⊕ Fin n,
      Finset.univ.image (geometricLineOfWord u) = Finset.univ.image (geometricLineOfWord w₂) →
      u j₀ = w₂ j₀ → w₂ = u by
    rcases h₁ : w₁ j₀ with b₁ | c₁
    · rcases h₂ : w₂ j₀ with b₂ | c₂
      · by_cases hb : b₁ = b₂
        · exact Or.inl (hMatch w₁ hImg (by rw [h₁, h₂, hb]))
        · refine Or.inr (hMatch (revGeometricWord w₁) (by rw [hRevImg, hImg]) ?_)
          rw [revGeometricWord_def, h₁, h₂]; cases b₁ <;> cases b₂ <;> simp_all
      · rw [h₂] at hw₂Left; simp at hw₂Left
    · rw [h₁] at hj₀; simp at hj₀
  intro u huImg huEq; apply geometricLineOfWord_injective hn; funext k
  obtain ⟨k', -, hk'⟩ := Finset.mem_image.mp
    (huImg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hk'j₀ := congr_fun hk' j₀
  rw [geometricLineOfWord_def, geometricLineOfWord_def, huEq] at hk'j₀
  have hkEq : k' = k := by
    rcases h₂ : w₂ j₀ with (_ | _) | c
    · rw [h₂] at hk'j₀; exact Fin.rev_injective hk'j₀
    · rwa [h₂] at hk'j₀
    · rw [h₂] at hw₂Left; simp at hw₂Left
  rw [← hk', hkEq]

/-- Double-counting identity for geometric lines: for $n \ge 2$ and every $d \in \mathbb{N}$,
$2 |\mathcal{L}(n, d)| + n^d = (n + 2)^d$. -/
theorem two_mul_card_geometricLines_add_pow {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    2 * (geometricLines n d).card + n ^ d = (n + 2) ^ d := by
  classical
  let W : Finset (Fin d → Bool ⊕ Fin n) := Finset.univ
  let WLeft : Finset (Fin d → Bool ⊕ Fin n) := W.filter (fun w ↦ ∃ j, (w j).isLeft)
  let WRight : Finset (Fin d → Bool ⊕ Fin n) := W.filter (fun w ↦ ¬ ∃ j, (w j).isLeft)
  have hWCard : W.card = (n + 2) ^ d := by
    simp only [W, Finset.card_univ, Fintype.card_fun, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_fin, Nat.add_comm 2 n]
  have hSplit : WLeft.card + WRight.card = (n + 2) ^ d := by
    rw [← hWCard]
    exact Finset.card_filter_add_card_filter_not (s := W)
      (fun w : Fin d → Bool ⊕ Fin n ↦ ∃ j, (w j).isLeft)
  have hRightCard : WRight.card = n ^ d := by
    have hBij : WRight = Finset.univ.image (fun (x : Fin d → Fin n) (j : Fin d) ↦
        (Sum.inr (x j) : Bool ⊕ Fin n)) := by
      ext w
      simp only [WRight, W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hNo ↦ ?_, ?_⟩
      · push Not at hNo
        have hInr : ∀ j, ∃ c : Fin n, w j = Sum.inr c := fun j ↦ by
          rcases h : w j with b | c
          · exact absurd (h ▸ rfl : (w j).isLeft = true) (by simp [hNo j])
          · exact ⟨c, rfl⟩
        choose x hx using hInr
        exact ⟨x, funext fun j ↦ (hx j).symm⟩
      · rintro ⟨x, rfl⟩ ⟨j, hj⟩; simp at hj
    rw [hBij, Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    · exact fun x₁ x₂ hEq ↦ funext fun j ↦ Sum.inr.inj (congr_fun hEq j)
  have hLeftCard : WLeft.card = 2 * (geometricLines n d).card := by
    let Φ : (Fin d → Bool ⊕ Fin n) → Finset (Fin d → Fin n) :=
      fun w ↦ Finset.univ.image (geometricLineOfWord w)
    have hMapsTo : ∀ w ∈ WLeft, Φ w ∈ geometricLines n d := fun w hw ↦ by
      rw [mem_geometricLines, isGeometricLine_iff_exists_word hn]
      exact ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hMapsTo]
    have hFiber : ∀ g ∈ geometricLines n d, (WLeft.filter (fun w ↦ Φ w = g)).card = 2 := by
      intro g hg
      rw [mem_geometricLines, isGeometricLine_iff_exists_word hn] at hg
      obtain ⟨w₀, hw₀, rfl⟩ := hg
      have hPair : WLeft.filter (fun w ↦ Φ w = Φ w₀) = {w₀, revGeometricWord w₀} := by
        ext w
        simp only [WLeft, W, Φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨_, hEq⟩ ↦ (image_geometricLineOfWord_eq_iff hn hw₀).mp hEq.symm, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨hw₀, rfl⟩
        · obtain ⟨j, hj⟩ := hw₀
          exact ⟨⟨j, by rwa [isLeft_revGeometricWord]⟩,
            ((image_geometricLineOfWord_eq_iff hn ⟨j, hj⟩).mpr (Or.inr rfl)).symm⟩
      rw [hPair, Finset.card_pair (revGeometricWord_ne_self hw₀).symm]
    rw [Finset.sum_congr rfl hFiber, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  rw [← hLeftCard, ← hRightCard, hSplit]

/-- Exact number of geometric lines in $[n]^d$ for $n \ge 2$:
$|\mathcal{L}(n, d)| = ((n + 2)^d - n^d) / 2$. -/
theorem card_geometricLines {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    (geometricLines n d).card = ((n + 2) ^ d - n ^ d) / 2 := by
  have h := two_mul_card_geometricLines_add_pow hn d; omega

/-- At side length $n = 1$, there is a unique geometric line in $[1]^d$ for every $d$. -/
theorem card_geometricLines_one (d : ℕ) : (geometricLines 1 d).card = 1 := by
  have hEq : geometricLines 1 d = {Finset.univ} := by
    ext g; rw [mem_geometricLines, Finset.mem_singleton]
    refine ⟨fun hg ↦ ?_, ?_⟩
    · apply Finset.eq_univ_of_card
      simp only [hg.card_eq, Fintype.card_fun, Fintype.card_fin, one_pow]
    · rintro rfl
      refine ⟨fun _ _ ↦ 0, Function.injective_of_subsingleton _, ?_,
        fun _ ↦ ⟨0, 0, Or.inr (Or.inl rfl), fun _ ↦ by simp⟩⟩
      ext x; simp only [Finset.mem_image, Finset.mem_univ, iff_true, true_and]
      exact ⟨0, funext fun _ ↦ Subsingleton.elim _ _⟩
  rw [hEq, Finset.card_singleton]

/-- In dimension $d = 0$ with $n \ge 2$, no subset of $[n]^0$ is a geometric line. -/
theorem isGeometricLine_empty_dim_iff {n : ℕ} (hn : 2 ≤ n) {g : Finset (Fin 0 → Fin n)} :
    IsGeometricLine g ↔ False := by
  rw [← mem_geometricLines, iff_false]
  have hCard := card_geometricLines hn 0
  simp only [pow_zero, Nat.sub_self, Nat.zero_div, Finset.card_eq_zero] at hCard
  rw [hCard]; exact Finset.notMem_empty g

/-- In dimension $d = 0$ with $n \ge 2$, the family of geometric lines is empty. -/
theorem geometricLines_zero {n : ℕ} (hn : 2 ≤ n) : geometricLines n 0 = ∅ := by
  ext g; rw [mem_geometricLines, isGeometricLine_empty_dim_iff hn]
  exact ⟨False.elim, fun h ↦ absurd h (Finset.notMem_empty g)⟩

/-- Every combinatorial line `l : Combinatorics.Line (Fin n) (Fin d)` has image forming a geometric
line in $[n]^d$. -/
theorem Line.isGeometricLine_image {n d : ℕ} (l : Line (Fin n) (Fin d)) :
    IsGeometricLine (Finset.univ.image l) := by
  refine ⟨l, ?_, rfl, fun j ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := l.proper; intro k₁ k₂ hEq
    rw [← l.apply_none k₁ j₀ hj₀, ← l.apply_none k₂ j₀ hj₀, hEq]
  · rcases h : l.idxFun j with _ | c
    · exact ⟨0, 1, Or.inr (Or.inr rfl), fun k ↦ by rw [l.apply_none k j h]; omega⟩
    · exact ⟨((c : ℕ) : ℤ), 0, Or.inr (Or.inl rfl), fun k ↦ by rw [l.apply_some h]; omega⟩

/-- Every combinatorial line `l : Combinatorics.Line (Fin n) (Fin d)` belongs (via its image) to
`geometricLines n d`. -/
theorem Line.image_mem_geometricLines {n d : ℕ} (l : Line (Fin n) (Fin d)) :
    Finset.univ.image l ∈ geometricLines n d :=
  mem_geometricLines.mpr l.isGeometricLine_image

end GeometricLine

/-! ### Proper Geometric Colorings and Halving Colorings -/

section Colorings

/-- A coloring `c : (Fin d → Fin n) → κ` of $[n]^d$ is proper if no geometric line in $[n]^d$ is
monochromatic under `c`. -/
def IsProperGeometricColoring {n d : ℕ} {κ : Type*} (c : (Fin d → Fin n) → κ) : Prop :=
  ∀ g ∈ geometricLines n d, ¬ ∃ b : κ, ∀ x ∈ g, c x = b

/-- Definitional unfolding of `Combinatorics.IsProperGeometricColoring`. -/
lemma isProperGeometricColoring_def {n d : ℕ} {κ : Type*} (c : (Fin d → Fin n) → κ) :
    IsProperGeometricColoring c ↔ ∀ g ∈ geometricLines n d, ¬ ∃ b : κ, ∀ x ∈ g, c x = b := Iff.rfl

@[simp, grind =] lemma isProperGeometricColoring_iff {n d : ℕ} {κ : Type*}
    {c : (Fin d → Fin n) → κ} :
    IsProperGeometricColoring c ↔ ∀ g ∈ geometricLines n d, ¬ ∃ b : κ, ∀ x ∈ g, c x = b := Iff.rfl

/-- Negation characterization of `Combinatorics.IsProperGeometricColoring`. -/
theorem not_isProperGeometricColoring_iff {n d : ℕ} {κ : Type*} {c : (Fin d → Fin n) → κ} :
    ¬ IsProperGeometricColoring c ↔ ∃ g ∈ geometricLines n d, ∃ b : κ, ∀ x ∈ g, c x = b := by
  rw [isProperGeometricColoring_def]; push Not; rfl

/-- Whenever the color palette `κ` is nonempty, properness is invariant under post-composing with
any injective map on colors. -/
theorem isProperGeometricColoring_comp_injective_iff_of_nonempty {n d : ℕ} {κ κ' : Type*}
    [Nonempty κ] {f : κ → κ'} (hf : Function.Injective f) (c : (Fin d → Fin n) → κ) :
    IsProperGeometricColoring (f ∘ c) ↔ IsProperGeometricColoring c := by
  rw [isProperGeometricColoring_def, isProperGeometricColoring_def]
  refine forall₂_congr fun g _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨b', hb'⟩
    rcases g.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨Classical.arbitrary κ, fun x hx ↦ False.elim (Finset.notMem_empty x hx)⟩
    · exact ⟨c x₀, fun x hx ↦ hf ((hb' x hx).trans (hb' x₀ hx₀).symm)⟩
  · rintro ⟨b, hb⟩; exact ⟨f b, fun x hx ↦ congr_arg f (hb x hx)⟩

/-- For $n \ge 1$, properness is invariant under post-composing with any injective map on
colors. -/
theorem isProperGeometricColoring_comp_injective_iff {n d : ℕ} {κ κ' : Type*} (hn : 1 ≤ n)
    {f : κ → κ'} (hf : Function.Injective f) (c : (Fin d → Fin n) → κ) :
    IsProperGeometricColoring (f ∘ c) ↔ IsProperGeometricColoring c := by
  have : Nonempty κ := ⟨c fun _ ↦ ⟨0, hn⟩⟩
  exact isProperGeometricColoring_comp_injective_iff_of_nonempty hf c

/-- For $n \ge 1$, post-composing a proper geometric coloring with an injective map on colors
preserves properness. -/
theorem IsProperGeometricColoring.comp_injective {n d : ℕ} {κ κ' : Type*}
    {c : (Fin d → Fin n) → κ} (hc : IsProperGeometricColoring c) (hn : 1 ≤ n) {f : κ → κ'}
    (hf : Function.Injective f) : IsProperGeometricColoring (f ∘ c) :=
  (isProperGeometricColoring_comp_injective_iff hn hf c).mpr hc

/-- Properness is invariant under post-composing with an equivalence on colors. -/
theorem isProperGeometricColoring_comp_equiv {n d : ℕ} {κ κ' : Type*} (e : κ ≃ κ')
    (c : (Fin d → Fin n) → κ) :
    IsProperGeometricColoring (e ∘ c) ↔ IsProperGeometricColoring c := by
  rw [isProperGeometricColoring_def, isProperGeometricColoring_def]
  refine forall₂_congr fun g _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨b', hb'⟩; exact ⟨e.symm b', fun x hx ↦ e.injective (by simpa using hb' x hx)⟩
  · rintro ⟨b, hb⟩; exact ⟨e b, fun x hx ↦ congr_arg e (hb x hx)⟩

/-- Properness of a boolean coloring of $[n]^d$ is invariant under boolean negation (`Bool.not`). -/
theorem isProperGeometricColoring_not_comp {n d : ℕ} (c : (Fin d → Fin n) → Bool) :
    IsProperGeometricColoring ((! ·) ∘ c) ↔ IsProperGeometricColoring c :=
  isProperGeometricColoring_comp_equiv Bool.involutive_not.toPerm c

/-- A boolean coloring `c : X → Bool` of a finite board `X` is a halving coloring if exactly
`⌊|X| / 2⌋` elements are colored `false`. -/
def IsHalvingColoring {X : Type*} [Fintype X] (c : X → Bool) : Prop :=
  (Finset.univ.filter (fun x ↦ c x = false)).card = Fintype.card X / 2

/-- Decidability of `Combinatorics.IsHalvingColoring` on any finite type `X`. -/
instance instDecidablePredIsHalvingColoring {X : Type*} [Fintype X] :
    DecidablePred (IsHalvingColoring (X := X)) := fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- Definitional unfolding of `Combinatorics.IsHalvingColoring`. -/
lemma isHalvingColoring_def {X : Type*} [Fintype X] (c : X → Bool) :
    IsHalvingColoring c ↔
      (Finset.univ.filter (fun x ↦ c x = false)).card = Fintype.card X / 2 := Iff.rfl

@[simp, grind =] lemma isHalvingColoring_iff {X : Type*} [Fintype X] {c : X → Bool} :
    IsHalvingColoring c ↔
      (Finset.univ.filter (fun x ↦ c x = false)).card = Fintype.card X / 2 := Iff.rfl

/-- Complementary cardinality characterization of `Combinatorics.IsHalvingColoring`. -/
theorem isHalvingColoring_iff_card_true {X : Type*} [Fintype X] {c : X → Bool} :
    IsHalvingColoring c ↔
      (Finset.univ.filter (fun x ↦ c x = true)).card = (Fintype.card X + 1) / 2 := by
  rw [isHalvingColoring_def]
  have hFilterEq : Finset.univ.filter (fun x : X ↦ c x = true) =
      Finset.univ.filter (fun x : X ↦ ¬ c x = false) := by ext x; cases c x <;> simp
  have hSum : (Finset.univ.filter (fun x : X ↦ c x = false)).card +
      (Finset.univ.filter (fun x : X ↦ c x = true)).card = Fintype.card X := by
    rw [hFilterEq, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  omega

/-- Count of halving $2$-colorings of `X`: `(Fintype.card X).choose (Fintype.card X / 2)`. -/
theorem card_filter_isHalvingColoring (X : Type*) [DecidableEq X] [Fintype X] :
    (Finset.univ.filter (IsHalvingColoring (X := X))).card =
      (Fintype.card X).choose (Fintype.card X / 2) := by
  classical
  rw [show (Finset.univ.filter (IsHalvingColoring (X := X))).card =
      ((Finset.univ : Finset X).powersetCard (Fintype.card X / 2)).card from
    Finset.card_bij (fun c _ ↦ Finset.univ.filter (fun x ↦ c x = false))
      (fun c hc ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (isHalvingColoring_def c).mp (Finset.mem_filter.mp hc).2⟩)
      (fun c₁ _ c₂ _ hEq ↦ funext fun x ↦ by
        have hx : c₁ x = false ↔ c₂ x = false := by
          simpa [Finset.ext_iff] using congr_arg (x ∈ ·) hEq
        cases h₁ : c₁ x <;> cases h₂ : c₂ x <;> simp_all)
      (fun S hS ↦ by
        rw [Finset.mem_powersetCard] at hS
        let c : X → Bool := fun x ↦ decide (x ∉ S)
        have hFilter : Finset.univ.filter (fun x ↦ c x = false) = S := by ext x; simp [c]
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isHalvingColoring_def c).mpr (hFilter.symm ▸ hS.2)⟩, hFilter⟩),
    Finset.card_powersetCard, Finset.card_univ]

end Colorings

/-! ### Multidimensional Tic-Tac-Toe, Hales–Jewett Numbers, and Soft Existential Wins -/

section TicTacToeAndThresholds

/-- The upward-closed winning family $\mathcal{F}_{n, d}$ of $n^d$ Tic-Tac-Toe, consisting of all
subsets of $[n]^d$ that contain at least one geometric line. -/
def ticTacToeUpperFamily (n d : ℕ) : Set (Finset (Fin d → Fin n)) :=
  {S | ∃ g ∈ geometricLines n d, g ⊆ S}

@[simp, grind =]
lemma mem_ticTacToeUpperFamily {n d : ℕ} {S : Finset (Fin d → Fin n)} :
    S ∈ ticTacToeUpperFamily n d ↔ ∃ g ∈ geometricLines n d, g ⊆ S := Iff.rfl

/-- `Combinatorics.ticTacToeUpperFamily` is upward closed under subset inclusion. -/
theorem isUpperSet_ticTacToeUpperFamily (n d : ℕ) : IsUpperSet (ticTacToeUpperFamily n d) :=
  fun _ _ hSub ⟨g, hg, hgS⟩ ↦ ⟨g, hg, hgS.trans hSub⟩

/-- Strategy-stealing draw guarantee for $n^d$ Tic-Tac-Toe: for all $n, d \in \mathbb{N}$, the
first player can force at least a draw from the empty board. -/
theorem moverDraws_ticTacToe (n d : ℕ) :
    MoverDraws Finset.univ (ticTacToeUpperFamily n d) ∅ ∅ :=
  moverDraws_empty (isUpperSet_ticTacToeUpperFamily n d) Finset.univ

/-- The geometric Hales–Jewett number $\mathrm{HJ}(n)$, defined as the least positive dimension
$d \ge 1$ for which every $2$-coloring of $[n]^d$ contains a monochromatic geometric line. -/
noncomputable def geometricHalesJewett (n : ℕ) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ ∀ c : (Fin d → Fin n) → Bool, ¬ IsProperGeometricColoring c}

/-- Definitional unfolding of `Combinatorics.geometricHalesJewett`. -/
lemma geometricHalesJewett_def (n : ℕ) :
    geometricHalesJewett n =
      sInf {d : ℕ | 1 ≤ d ∧ ∀ c : (Fin d → Fin n) → Bool, ¬ IsProperGeometricColoring c} := rfl

/-- The halving Hales–Jewett number $\mathrm{HJ}_{1/2}(n)$, defined as the least positive dimension
$d \ge 1$ for which every halving $2$-coloring of $[n]^d$ contains a monochromatic geometric
line. -/
noncomputable def halvingHalesJewett (n : ℕ) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧
    ∀ c : (Fin d → Fin n) → Bool, IsHalvingColoring c → ¬ IsProperGeometricColoring c}

/-- Definitional unfolding of `Combinatorics.halvingHalesJewett`. -/
lemma halvingHalesJewett_def (n : ℕ) :
    halvingHalesJewett n =
      sInf {d : ℕ | 1 ≤ d ∧
        ∀ c : (Fin d → Fin n) → Bool, IsHalvingColoring c → ¬ IsProperGeometricColoring c} := rfl

private lemma nonempty_geometricHalesJewett_set (n : ℕ) :
    ({d : ℕ | 1 ≤ d ∧ ∀ c : (Fin d → Fin n) → Bool, ¬ IsProperGeometricColoring c}).Nonempty := by
  obtain ⟨ι, hFin, hHJ⟩ := Line.exists_mono_in_high_dimension (Fin n) Bool
  let _ : Fintype ι := hFin
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hdPos : 1 ≤ Fintype.card ι := by
    obtain ⟨l, -⟩ := hHJ (fun _ ↦ false); obtain ⟨i, -⟩ := l.proper
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨Fintype.card ι, hdPos, fun c ↦ ?_⟩
  obtain ⟨l, b, hb⟩ := hHJ (fun v ↦ c (v ∘ e.symm))
  let lFin : Line (Fin n) (Fin (Fintype.card ι)) :=
    { idxFun := l.idxFun ∘ e.symm, proper := let ⟨i, hi⟩ := l.proper; ⟨e i, by simp [hi]⟩ }
  rw [not_isProperGeometricColoring_iff]
  refine ⟨Finset.univ.image lFin, lFin.image_mem_geometricLines, b, fun x hx ↦ ?_⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx; exact hb k

private lemma nonempty_halvingHalesJewett_set (n : ℕ) :
    ({d : ℕ | 1 ≤ d ∧ ∀ c : (Fin d → Fin n) → Bool,
      IsHalvingColoring c → ¬ IsProperGeometricColoring c}).Nonempty :=
  let ⟨d, hd1, hd⟩ := nonempty_geometricHalesJewett_set n; ⟨d, hd1, fun c _ ↦ hd c⟩

private lemma geometricHalesJewett_mem (n : ℕ) :
    1 ≤ geometricHalesJewett n ∧
      ∀ c : (Fin (geometricHalesJewett n) → Fin n) → Bool, ¬ IsProperGeometricColoring c :=
  Nat.sInf_mem (nonempty_geometricHalesJewett_set n)

private lemma halvingHalesJewett_mem (n : ℕ) :
    1 ≤ halvingHalesJewett n ∧
      ∀ c : (Fin (halvingHalesJewett n) → Fin n) → Bool,
        IsHalvingColoring c → ¬ IsProperGeometricColoring c :=
  Nat.sInf_mem (nonempty_halvingHalesJewett_set n)

/-- For every $n \in \mathbb{N}$, the geometric Hales–Jewett number $\mathrm{HJ}(n)$ is at least
$1$. -/
theorem one_le_geometricHalesJewett (n : ℕ) : 1 ≤ geometricHalesJewett n :=
  (geometricHalesJewett_mem n).1

/-- For every $n \in \mathbb{N}$, every $2$-coloring of $[n]^{\mathrm{HJ}(n)}$ is improper. -/
theorem not_isProperGeometricColoring_geometricHalesJewett {n : ℕ}
    (c : (Fin (geometricHalesJewett n) → Fin n) → Bool) : ¬ IsProperGeometricColoring c :=
  (geometricHalesJewett_mem n).2 c

/-- For every $n \in \mathbb{N}$, the halving Hales–Jewett number $\mathrm{HJ}_{1/2}(n)$ is at
least $1$. -/
theorem one_le_halvingHalesJewett (n : ℕ) : 1 ≤ halvingHalesJewett n :=
  (halvingHalesJewett_mem n).1

/-- For every $n \in \mathbb{N}$, every halving $2$-coloring of $[n]^{\mathrm{HJ}_{1/2}(n)}$ is
improper. -/
theorem not_isProperGeometricColoring_halvingHalesJewett {n : ℕ}
    {c : (Fin (halvingHalesJewett n) → Fin n) → Bool} (hc : IsHalvingColoring c) :
    ¬ IsProperGeometricColoring c :=
  (halvingHalesJewett_mem n).2 c hc

/-- For every $n \in \mathbb{N}$, $\mathrm{HJ}_{1/2}(n) \le \mathrm{HJ}(n)$. -/
theorem halvingHalesJewett_le_geometricHalesJewett (n : ℕ) :
    halvingHalesJewett n ≤ geometricHalesJewett n :=
  Nat.sInf_le ⟨one_le_geometricHalesJewett n,
    fun c _ ↦ not_isProperGeometricColoring_geometricHalesJewett c⟩

private lemma card_filter_not_even_range (n : ℕ) :
    ((Finset.range n).filter (fun m ↦ ¬ Even m)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hEven : Even n
    · simp only [hEven, not_true_eq_false, ↓reduceIte, ih]; obtain ⟨k, rfl⟩ := hEven; omega
    · simp only [hEven, not_false_eq_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_range.mp (Finset.mem_filter.mp h).1).ne
        rfl), ih]
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hEven; omega

/-- For $n \ge 2$, the halving Hales–Jewett number satisfies $\mathrm{HJ}_{1/2}(n) \ge 2$. -/
theorem two_le_halvingHalesJewett {n : ℕ} (hn : 2 ≤ n) : 2 ≤ halvingHalesJewett n := by
  have hGe1 := one_le_halvingHalesJewett n
  suffices hNe1 : halvingHalesJewett n ≠ 1 by omega
  intro hEq1
  let c : (Fin 1 → Fin n) → Bool := fun x ↦ decide (Even (x 0).val)
  have hcHalving : IsHalvingColoring c := by
    rw [isHalvingColoring_def]; simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
    have hBij : (Finset.univ.filter (fun x : Fin 1 → Fin n ↦ c x = false)).card =
        ((Finset.range n).filter (fun m ↦ ¬ Even m)).card := by
      refine Finset.card_bij (fun x _ ↦ (x 0).val) ?_ ?_ ?_
      · intro x hx
        have hxF := (Finset.mem_filter.mp hx).2
        simp only [c, decide_eq_false_iff_not] at hxF
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (x 0).isLt, hxF⟩
      · exact fun x₁ _ x₂ _ hVal ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ Fin.ext hVal
      · intro m hm
        obtain ⟨hmR, hmOdd⟩ := Finset.mem_filter.mp hm
        exact ⟨fun _ ↦ ⟨m, Finset.mem_range.mp hmR⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [c] using hmOdd⟩, rfl⟩
    rw [hBij, card_filter_not_even_range]
  have hcProper : IsProperGeometricColoring c := by
    rw [isProperGeometricColoring_def]; rintro g hg ⟨b, hb⟩
    have hgUniv : g = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp only [(mem_geometricLines.mp hg).card_eq, Fintype.card_fun, Fintype.card_fin, pow_one]
    have h0 := hb (fun _ ↦ ⟨0, by omega⟩) (hgUniv ▸ Finset.mem_univ _)
    have h1 := hb (fun _ ↦ ⟨1, by omega⟩) (hgUniv ▸ Finset.mem_univ _)
    simp only [c, Even.zero, decide_true] at h0
    have hNotEven1 : ¬ Even 1 := by decide
    simp only [c, hNotEven1, decide_false] at h1
    exact Bool.noConfusion (h0.trans h1.symm)
  have hImp := halvingHalesJewett_mem n
  rw [hEq1] at hImp; exact hImp.2 c hcHalving hcProper

/-- For $n \ge 2$, the geometric Hales–Jewett number satisfies $\mathrm{HJ}(n) \ge 2$. -/
theorem two_le_geometricHalesJewett {n : ℕ} (hn : 2 ≤ n) : 2 ≤ geometricHalesJewett n :=
  (two_le_halvingHalesJewett hn).trans (halvingHalesJewett_le_geometricHalesJewett n)

/-- Exact base value $\mathrm{HJ}(1) = 1$. -/
@[simp] theorem geometricHalesJewett_one : geometricHalesJewett 1 = 1 := by
  refine le_antisymm (Nat.sInf_le ⟨le_rfl, fun c ↦ not_isProperGeometricColoring_iff.mpr ?_⟩)
    (one_le_geometricHalesJewett 1)
  refine ⟨Finset.univ, mem_geometricLines.mpr ⟨fun _ _ ↦ 0, Function.injective_of_subsingleton _,
    by ext x; simp [Subsingleton.elim x (fun _ ↦ 0)],
    fun _ ↦ ⟨0, 0, Or.inr (Or.inl rfl), fun _ ↦ by simp⟩⟩, c (fun _ ↦ 0),
    fun x _ ↦ congr_arg c (Subsingleton.elim x _)⟩

/-- Exact base value $\mathrm{HJ}_{1/2}(1) = 1$. -/
@[simp] theorem halvingHalesJewett_one : halvingHalesJewett 1 = 1 := by
  have hLe := halvingHalesJewett_le_geometricHalesJewett 1
  have hGe := one_le_halvingHalesJewett 1; rw [geometricHalesJewett_one] at hLe; omega

/-- Exact base value $\mathrm{HJ}(2) = 2$. -/
@[simp] theorem geometricHalesJewett_two : geometricHalesJewett 2 = 2 := by
  refine le_antisymm (Nat.sInf_le ⟨by omega, fun c ↦ ?_⟩) (two_le_geometricHalesJewett le_rfl)
  obtain ⟨u, v, huv, hcuv⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by decide)
  let f : Fin 2 → (Fin 2 → Fin 2) := fun k ↦ if k = 0 then u else v
  refine not_isProperGeometricColoring_iff.mpr ⟨Finset.univ.image f, ?_, c u, ?_⟩
  · refine mem_geometricLines.mpr ⟨f, fun k₁ k₂ hEq ↦ ?_, rfl, fun j ↦ ?_⟩
    · fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd hEq huv |
        exact absurd hEq.symm huv
    · refine ⟨((u j : ℕ) : ℤ), ((v j : ℕ) : ℤ) - ((u j : ℕ) : ℤ), ?_,
        fun k ↦ by fin_cases k <;> simp [f]⟩
      have hu := (u j).isLt; have hv := (v j).isLt; omega
  · intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases k <;> simp [f, hcuv]

/-- Exact base value $\mathrm{HJ}_{1/2}(2) = 2$. -/
@[simp] theorem halvingHalesJewett_two : halvingHalesJewett 2 = 2 := by
  have hLe := halvingHalesJewett_le_geometricHalesJewett 2
  have hGe := two_le_halvingHalesJewett le_rfl; rw [geometricHalesJewett_two] at hLe; omega

/-- Dimension monotonicity of improperness: if $n \ge 1$, $d \le d'$, and every $2$-coloring of
$[n]^d$ is improper, then every $2$-coloring of $[n]^{d'}$ is improper. -/
theorem not_isProperGeometricColoring_of_le {n d d' : ℕ} (hdd' : d ≤ d') (hn : 1 ≤ n)
    (h : ∀ c : (Fin d → Fin n) → Bool, ¬ IsProperGeometricColoring c)
    (c' : (Fin d' → Fin n) → Bool) : ¬ IsProperGeometricColoring c' := by
  let emb : (Fin d → Fin n) → (Fin d' → Fin n) :=
    fun x j ↦ if hj : j.val < d then x ⟨j.val, hj⟩ else ⟨0, hn⟩
  have hEmbInj : Function.Injective emb := fun x₁ x₂ hEq ↦ funext fun i ↦ by
    simpa [emb, i.isLt] using congr_fun hEq ⟨i.val, i.isLt.trans_le hdd'⟩
  obtain ⟨g, hg, b, hb⟩ := not_isProperGeometricColoring_iff.mp (h (c' ∘ emb))
  obtain ⟨v, hv, rfl, hcol⟩ := mem_geometricLines.mp hg
  refine not_isProperGeometricColoring_iff.mpr ⟨Finset.univ.image (emb ∘ v), ?_, b, ?_⟩
  · refine mem_geometricLines.mpr ⟨emb ∘ v, hEmbInj.comp hv, rfl, fun j ↦ ?_⟩
    by_cases hj : j.val < d
    · obtain ⟨a, δ, hδ, hk⟩ := hcol ⟨j.val, hj⟩
      exact ⟨a, δ, hδ, fun k ↦ by simpa [emb, hj] using hk k⟩
    · exact ⟨0, 0, Or.inr (Or.inl rfl), fun k ↦ by simp [emb, hj]⟩
  · intro y hy; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    exact hb (v k) (Finset.mem_image_of_mem v (Finset.mem_univ k))

/-- Upper threshold property of $\mathrm{HJ}(n)$: for $n \ge 1$ and $d \ge \mathrm{HJ}(n)$, every
$2$-coloring of $[n]^d$ is improper. -/
theorem not_isProperGeometricColoring_of_geometricHalesJewett_le {n d : ℕ} (hn : 1 ≤ n)
    (hd : geometricHalesJewett n ≤ d) (c : (Fin d → Fin n) → Bool) :
    ¬ IsProperGeometricColoring c :=
  not_isProperGeometricColoring_of_le hd hn not_isProperGeometricColoring_geometricHalesJewett c

/-- Lower threshold property of $\mathrm{HJ}(n)$ on positive dimensions: whenever
$1 \le d < \mathrm{HJ}(n)$, there exists a proper $2$-coloring of $[n]^d$. -/
theorem exists_isProperGeometricColoring_of_lt_geometricHalesJewett {n d : ℕ} (hd1 : 1 ≤ d)
    (hd : d < geometricHalesJewett n) :
    ∃ c : (Fin d → Fin n) → Bool, IsProperGeometricColoring c := by
  by_contra hNo; push Not at hNo; exact hd.not_ge (Nat.sInf_le ⟨hd1, hNo⟩)

/-- Unrestricted lower threshold property of $\mathrm{HJ}(n)$ for $n \ge 2$: for every
$d < \mathrm{HJ}(n)$ (including $d = 0$), there exists a proper $2$-coloring of $[n]^d$. -/
theorem exists_isProperGeometricColoring_of_lt_geometricHalesJewett_of_two_le {n d : ℕ}
    (hn : 2 ≤ n) (hd : d < geometricHalesJewett n) :
    ∃ c : (Fin d → Fin n) → Bool, IsProperGeometricColoring c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact ⟨fun _ ↦ false, by rw [isProperGeometricColoring_def]; simp [geometricLines_zero hn]⟩
  · exact exists_isProperGeometricColoring_of_lt_geometricHalesJewett hd1 hd

/-- Lower threshold property of $\mathrm{HJ}_{1/2}(n)$ on positive dimensions: whenever
$1 \le d < \mathrm{HJ}_{1/2}(n)$, there exists a proper halving $2$-coloring of $[n]^d$. -/
theorem exists_isHalvingColoring_and_isProper_of_lt_halvingHalesJewett {n d : ℕ} (hd1 : 1 ≤ d)
    (hd : d < halvingHalesJewett n) :
    ∃ c : (Fin d → Fin n) → Bool, IsHalvingColoring c ∧ IsProperGeometricColoring c := by
  by_contra hNo; push Not at hNo; exact hd.not_ge (Nat.sInf_le ⟨hd1, hNo⟩)

private lemma exists_partition_of_draws_aux {X : Type*} [DecidableEq X] {B : Finset X}
    {ℱ : Set (Finset X)} :
    ∀ k : ℕ, ∀ A₀ C₀ : Finset X,
      (B \ (A₀ ∪ C₀)).card = k → Disjoint A₀ C₀ → A₀ ∪ C₀ ⊆ B →
      A₀ ∉ ℱ → C₀ ∉ ℱ → A₀.card = C₀.card →
      MoverDraws B ℱ A₀ C₀ → OpponentDraws B ℱ A₀ C₀ →
      ∃ A C : Finset X, Disjoint A C ∧ A ∪ C = B ∧ A ∉ ℱ ∧ C ∉ ℱ ∧
        A.card = (B.card + 1) / 2 ∧ C.card = B.card / 2 := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A₀ C₀ hk hDisj hSub hA₀ hC₀ hCardEq hM hO
    obtain ⟨hSafeA, hReply⟩ := opponentDraws_iff.mp hO
    rcases moverDraws_iff.mp hM with hFull | ⟨m, hm, hWin | hOC⟩
    · have hUnion : A₀ ∪ C₀ = B :=
        Finset.Subset.antisymm hSub (Finset.sdiff_eq_empty_iff_subset.mp hFull)
      have hBCard : B.card = A₀.card + C₀.card := by
        rw [← hUnion, Finset.card_union_of_disjoint hDisj]
      exact ⟨A₀, C₀, hDisj, hUnion, hA₀, hC₀, by omega, by omega⟩
    · exact absurd hWin (hSafeA m hm)
    · have hmS := Finset.mem_sdiff.mp hm
      have hmA₀ : m ∉ A₀ := fun h ↦ hmS.2 (Finset.mem_union_left _ h)
      have hmC₀ : m ∉ C₀ := fun h ↦ hmS.2 (Finset.mem_union_right _ h)
      have hA₁NotMem : insert m A₀ ∉ ℱ := hSafeA m hm
      have hDisj₁ : Disjoint (insert m A₀) C₀ := Finset.disjoint_insert_left.mpr ⟨hmC₀, hDisj⟩
      have hSub₁ : insert m A₀ ∪ C₀ ⊆ B :=
        Finset.insert_union m A₀ C₀ ▸ Finset.insert_subset_iff.mpr ⟨hmS.1, hSub⟩
      by_cases hFull₁ : B \ (insert m A₀ ∪ C₀) = ∅
      · have hUnion₁ : insert m A₀ ∪ C₀ = B :=
          Finset.Subset.antisymm hSub₁ (Finset.sdiff_eq_empty_iff_subset.mp hFull₁)
        have hCardA₁ := Finset.card_insert_of_notMem hmA₀
        have hBCard := hUnion₁ ▸ Finset.card_union_of_disjoint hDisj₁
        exact ⟨insert m A₀, C₀, hDisj₁, hUnion₁, hA₁NotMem, hC₀, by omega, by omega⟩
      · obtain ⟨hSafeC, hMovesM⟩ :=
          (opponentDraws_iff_moverDraws.mp hOC).resolve_left (by rwa [Finset.union_comm])
        rcases hReply m hm with hE | ⟨r, hr, hrWin⟩ | ⟨r, hr, hONext⟩
        · exact absurd hE hFull₁
        · exact absurd hrWin (hSafeC r (by rwa [Finset.union_comm]))
        · have hr' : r ∈ B \ (C₀ ∪ insert m A₀) := by rwa [Finset.union_comm]
          have hrS := Finset.mem_sdiff.mp hr
          have hrA₁ : r ∉ insert m A₀ := fun h ↦ hrS.2 (Finset.mem_union_left _ h)
          have hrC₀ : r ∉ C₀ := fun h ↦ hrS.2 (Finset.mem_union_right _ h)
          have hDisj₂ := Finset.disjoint_insert_right.mpr ⟨hrA₁, hDisj₁⟩
          have hSub₂ : insert m A₀ ∪ insert r C₀ ⊆ B :=
            Finset.union_insert r (insert m A₀) C₀ ▸ Finset.insert_subset_iff.mpr ⟨hrS.1, hSub₁⟩
          have hCardLt : (B \ (insert m A₀ ∪ insert r C₀)).card < k := hk ▸ Finset.card_lt_card
            ⟨fun x hx ↦ let hxS := Finset.mem_sdiff.mp hx; Finset.mem_sdiff.mpr ⟨hxS.1, fun hU ↦
              hxS.2 ((Finset.mem_union.mp hU).elim
                (fun hA ↦ Finset.mem_union_left _ (Finset.mem_insert_of_mem hA))
                (fun hC ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem hC)))⟩,
             fun hLe ↦ (Finset.mem_sdiff.mp (hLe hm)).2
              (Finset.mem_union_left _ (Finset.mem_insert_self m _))⟩
          have hCardEq₂ : (insert m A₀).card = (insert r C₀).card := by
            rw [Finset.card_insert_of_notMem hmA₀, Finset.card_insert_of_notMem hrC₀, hCardEq]
          exact ih _ hCardLt (insert m A₀) (insert r C₀) rfl hDisj₂ hSub₂ hA₁NotMem
            (hSafeC r hr') hCardEq₂ (hMovesM r hr') hONext

/-- **Drawn-Game Terminal Partition Theorem**: in any Maker–Maker achievement game on a finite
board `B` with `∅ ∉ ℱ`, if both players can force at least a draw from the empty board `(∅, ∅)`,
then `B` admits a disjoint halving partition `A ∪ C = B` avoiding `ℱ`. -/
theorem exists_partition_of_moverDraws_of_opponentDraws {X : Type*} [DecidableEq X]
    {B : Finset X} {ℱ : Set (Finset X)} (hEmpty : ∅ ∉ ℱ)
    (hM : MoverDraws B ℱ ∅ ∅) (hO : OpponentDraws B ℱ ∅ ∅) :
    ∃ A C : Finset X, Disjoint A C ∧ A ∪ C = B ∧ A ∉ ℱ ∧ C ∉ ℱ ∧
      A.card = (B.card + 1) / 2 ∧ C.card = B.card / 2 :=
  exists_partition_of_draws_aux (B \ (∅ ∪ ∅)).card ∅ ∅ rfl (Finset.disjoint_empty_left ∅)
    (by simp) hEmpty hEmpty rfl hM hO

/-- **Soft Existential First-Player-Win Criterion**: for $n \ge 1$, if every halving $2$-coloring
of $[n]^d$ contains a monochromatic geometric line, then the first player has a winning strategy in
$n^d$ Tic-Tac-Toe from the empty board. -/
theorem moverWins_ticTacToe_of_forall_isHalvingColoring {n d : ℕ} (hn : 1 ≤ n)
    (h : ∀ c : (Fin d → Fin n) → Bool, IsHalvingColoring c → ¬ IsProperGeometricColoring c) :
    MoverWins Finset.univ (ticTacToeUpperFamily n d) ∅ ∅ := by
  by_contra hNotWin
  have hOpp : OpponentDraws Finset.univ (ticTacToeUpperFamily n d) ∅ ∅ :=
    opponentDraws_iff_not_moverWins.mpr hNotWin
  have hEmptyNotMem : (∅ : Finset (Fin d → Fin n)) ∉ ticTacToeUpperFamily n d := by
    rintro ⟨g, hg, hgSub⟩
    have hCard := (mem_geometricLines.mp hg).card_eq
    rw [Finset.subset_empty.mp hgSub, Finset.card_empty] at hCard; omega
  obtain ⟨A, C, -, hUnion, hANot, hCNot, -, hCCard⟩ :=
    exists_partition_of_moverDraws_of_opponentDraws hEmptyNotMem (moverDraws_ticTacToe n d) hOpp
  let c : (Fin d → Fin n) → Bool := fun x ↦ decide (x ∉ C)
  have hFilterC : Finset.univ.filter (fun x ↦ c x = false) = C := by ext x; simp [c]
  have hcHalving : IsHalvingColoring c := by
    rw [isHalvingColoring_def, hFilterC, hCCard, Finset.card_univ]
  have hcProper : IsProperGeometricColoring c := by
    rw [isProperGeometricColoring_def]; rintro g hg ⟨b, hb⟩
    cases b
    · exact hCNot ⟨g, hg, fun x hx ↦ by simpa [c] using hb x hx⟩
    · refine hANot ⟨g, hg, fun x hx ↦ ?_⟩
      have hxNotC : x ∉ C := by simpa [c] using hb x hx
      exact (Finset.mem_union.mp (hUnion ▸ Finset.mem_univ x)).resolve_right hxNotC
  exact h c hcHalving hcProper

/-- For every $n \ge 1$, the first player has a winning strategy on $n^{\mathrm{HJ}_{1/2}(n)}$
Tic-Tac-Toe from the empty board. -/
theorem moverWins_ticTacToe_halvingHalesJewett {n : ℕ} (hn : 1 ≤ n) :
    MoverWins Finset.univ (ticTacToeUpperFamily n (halvingHalesJewett n)) ∅ ∅ :=
  moverWins_ticTacToe_of_forall_isHalvingColoring hn
    fun _ hc ↦ not_isProperGeometricColoring_halvingHalesJewett hc

/-- **Hales–Jewett Soft Existential Win Criterion**: for $n \ge 1$ and every dimension
$d \ge \mathrm{HJ}(n)$, the first player has a winning strategy on $n^d$ Tic-Tac-Toe from the empty
board. -/
theorem moverWins_ticTacToe_of_geometricHalesJewett_le {n d : ℕ} (hn : 1 ≤ n)
    (hd : geometricHalesJewett n ≤ d) :
    MoverWins Finset.univ (ticTacToeUpperFamily n d) ∅ ∅ :=
  moverWins_ticTacToe_of_forall_isHalvingColoring hn
    fun c _ ↦ not_isProperGeometricColoring_of_geometricHalesJewett_le hn hd c

end TicTacToeAndThresholds

end Combinatorics
