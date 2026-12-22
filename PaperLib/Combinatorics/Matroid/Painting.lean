module

public import PaperLib.Combinatorics.Matroid.Coloring

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Online Cooperative Painting of Matroids and the Lasoń–Lubawski Theorem

This module develops the universe-polymorphic theory of online list coloring (the Schauz--Zhu
painting game) on matroid systems in `namespace Matroid`, under standard Lean axioms.

## Main declarations

- `Matroid.IsFeasiblePaintPick`, `Matroid.PaintingWins`, `Matroid.HasCooperativePainting`,
  `Matroid.paintingWins_of_token_guard_invariant`,
  `Matroid.hasCooperativePainting_of_token_guard_invariant`,
  `Matroid.hasCooperativePainting_of_token_guard`, `Matroid.hasCooperativePainting_one_iff`:
  online painting game carrier, token-guard sufficiency criteria, and `k = 1` characterization.
- `Matroid.HasCooperativePainting.exists_list_coloring`,
  `Matroid.HasCooperativeColoring.hasCooperativePainting`,
  `Matroid.HasCooperativePainting.hasCooperativeColoring`,
  `Matroid.hasCooperativePainting_self_iff_hasCooperativeColoring`,
  `Matroid.hasCooperativePainting_equiv_iff`, `Matroid.hasCooperativePainting_mapEquiv_iff`,
  `Matroid.Iso.hasCooperativePainting_const_iff`: offline list-coloring reduction, `(k : k)`
  equivalence with `Matroid.HasCooperativeColoring`, and equivalence/isomorphism invariance.
- `Matroid.Colorable.hasCooperativePainting_const`,
  `Matroid.isChoosable_of_forall_hasCooperativePainting_const`,
  `Matroid.isListColorable_of_forall_hasCooperativePainting_const`,
  `Matroid.chromaticNumber_le_iff_forall_hasCooperativePainting_const`: the Lasoń--Lubawski theorem
  (Discrete Appl. Math. 217 (2017), 353--355) and online recovery of Seymour's theorem.
- `Matroid.CooperativePaintingConjectureFor`, `Matroid.CooperativePaintingConjecture`,
  `Matroid.CooperativePaintingConjecture.for_type`,
  `Matroid.CooperativePaintingConjecture.hasCooperativePainting`,
  `Matroid.not_hasCooperativePainting_unif_one_two_one`,
  `Matroid.hasCooperativePainting_unif_one_two_of_le`,
  `Matroid.hasCooperativePainting_unif_two_three_witness`: open cooperative painting conjecture,
  carrier transport from `ℕ` to arbitrary `α : Type*`, and witnesses on `U_{1,2}` and `U_{2,3}`.

## References

* Tomasz Bartnicki, Sebastian Czerwiński, Jarosław Grytczuk, Zofia Miechowicz, *Cooperative
  coloring of matroids*, arXiv:2303.08776 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped BigOperators

namespace Matroid

/-! ### 1. Online Cooperative Painting Game on Matroid Systems -/

section OnlinePaintingGame
variable {α β : Type*}

/-- Feasibility of Lister's subset choice `B : Set α` in a round of the `(k : t)`-painting game
with `r` further rounds remaining, uncolored set `U`, and prior pick counts `picks : α → ℕ`. -/
def IsFeasiblePaintPick (r k : ℕ) (U : Set α) (picks : α → ℕ) (B : Set α) : Prop :=
  B ⊆ U ∧ (∀ e ∈ B, picks e + 1 ≤ k ∧ k ≤ picks e + 1 + r) ∧ (∀ e ∈ U \ B, k ≤ picks e + r)

lemma isFeasiblePaintPick_def (r k : ℕ) (U : Set α) (picks : α → ℕ) (B : Set α) :
    IsFeasiblePaintPick r k U picks B ↔ B ⊆ U ∧
      (∀ e ∈ B, picks e + 1 ≤ k ∧ k ≤ picks e + 1 + r) ∧ (∀ e ∈ U \ B, k ≤ picks e + r) := Iff.rfl

@[simp, grind =] lemma isFeasiblePaintPick_iff {r k : ℕ} {U : Set α} {picks : α → ℕ} {B : Set α} :
    IsFeasiblePaintPick r k U picks B ↔ B ⊆ U ∧
      (∀ e ∈ B, picks e + 1 ≤ k ∧ k ≤ picks e + 1 + r) ∧ (∀ e ∈ U \ B, k ≤ picks e + r) := Iff.rfl

/-- Every feasible Lister presentation `B` is contained in the uncolored set `U`. -/
lemma IsFeasiblePaintPick.subset {r k : ℕ} {U : Set α} {picks : α → ℕ} {B : Set α}
    (h : IsFeasiblePaintPick r k U picks B) : B ⊆ U := h.1

private lemma isFeasiblePaintPick_congr_picks {r k : ℕ} {U : Set α} {picks₁ picks₂ : α → ℕ}
    {B : Set α} (h : ∀ e ∈ U, picks₁ e = picks₂ e) :
    IsFeasiblePaintPick r k U picks₁ B ↔ IsFeasiblePaintPick r k U picks₂ B :=
  and_congr_right fun hBU ↦ and_congr (forall₂_congr fun e heB ↦ by rw [h e (hBU heB)])
    (forall₂_congr fun e heU ↦ by rw [h e heU.1])

private lemma isFeasiblePaintPick_self {r k : ℕ} {U : Set α} {picks : α → ℕ}
    (hinv : ∀ e ∈ U, picks e < k ∧ k ≤ picks e + (r + 1)) : IsFeasiblePaintPick r k U picks U :=
  ⟨Subset.rfl, fun e heU ↦ by have := hinv e heU; omega, fun _ he ↦ (he.2 he.1).elim⟩

/-- Backward-inductive winning predicate for Painter in the `t`-round `(k : t)`-cooperative
painting game on `M : Fin t → Matroid α` with `r` rounds remaining from `(U, picks)`. -/
def PaintingWins {t : ℕ} (M : Fin t → Matroid α) (k : ℕ) : ℕ → Set α → (α → ℕ) → Prop
  | 0, U, _ => U = ∅
  | r + 1, U, picks => U = ∅ ∨ ((∃ B, IsFeasiblePaintPick r k U picks B) ∧
      ∀ B, IsFeasiblePaintPick r k U picks B → ∃ A ⊆ B,
        (if h : t - (r + 1) < t then (M ⟨t - (r + 1), h⟩).Indep A else False) ∧
        PaintingWins M k r (U \ A)
          (fun e ↦ @ite ℕ (e ∈ B \ A) (Classical.propDecidable _) (picks e + 1) (picks e)))

@[simp, grind =] lemma paintingWins_zero {t : ℕ} (M : Fin t → Matroid α) (k : ℕ) (U : Set α)
    (picks : α → ℕ) : PaintingWins M k 0 U picks ↔ U = ∅ := Iff.rfl

@[simp, grind =] lemma paintingWins_succ {t : ℕ} (M : Fin t → Matroid α) (k r : ℕ) (U : Set α)
    (picks : α → ℕ) : PaintingWins M k (r + 1) U picks ↔
      U = ∅ ∨ ((∃ B, IsFeasiblePaintPick r k U picks B) ∧
        ∀ B, IsFeasiblePaintPick r k U picks B → ∃ A ⊆ B,
          (if h : t - (r + 1) < t then (M ⟨t - (r + 1), h⟩).Indep A else False) ∧
          PaintingWins M k r (U \ A)
            (fun e ↦ @ite ℕ (e ∈ B \ A) (Classical.propDecidable _) (picks e + 1) (picks e))) :=
  Iff.rfl

/-- Unfolding of `PaintingWins` at `r + 1` rounds remaining when `r < t`. -/
theorem paintingWins_succ_of_lt {t : ℕ} (M : Fin t → Matroid α) (k : ℕ) {r : ℕ} (hr : r < t)
    (U : Set α) (picks : α → ℕ) :
    PaintingWins M k (r + 1) U picks ↔ U = ∅ ∨ ((∃ B, IsFeasiblePaintPick r k U picks B) ∧
      ∀ B, IsFeasiblePaintPick r k U picks B → ∃ A ⊆ B, (M ⟨t - (r + 1), by omega⟩).Indep A ∧
        PaintingWins M k r (U \ A)
          (fun e ↦ @ite ℕ (e ∈ B \ A) (Classical.propDecidable _) (picks e + 1) (picks e))) := by
  have hlt : t - (r + 1) < t := by omega
  simp only [paintingWins_succ, dite_eq_left hlt]

/-- Painter wins trivially from an empty uncolored set at any number of remaining rounds. -/
@[simp] theorem paintingWins_empty {t : ℕ} (M : Fin t → Matroid α) (k r : ℕ) (picks : α → ℕ) :
    PaintingWins M k r ∅ picks := by cases r <;> simp

/-- `PaintingWins` depends on `picks` only through its values on the uncolored set `U`. -/
theorem PaintingWins.congr_picks {t k r : ℕ} {M : Fin t → Matroid α} {U : Set α}
    {picks₁ picks₂ : α → ℕ} (h : PaintingWins M k r U picks₁)
    (hpicks : ∀ e ∈ U, picks₁ e = picks₂ e) : PaintingWins M k r U picks₂ := by
  induction r generalizing U picks₁ picks₂ with
  | zero => simpa using h
  | succ r ih =>
    rw [paintingWins_succ] at h ⊢; rcases h with rfl | ⟨⟨B₀, hB₀⟩, hstrat⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨⟨B₀, (isFeasiblePaintPick_congr_picks hpicks).mp hB₀⟩, fun B hB ↦ ?_⟩
      obtain ⟨A, hAB, hind, hwin⟩ := hstrat B ((isFeasiblePaintPick_congr_picks hpicks).mpr hB)
      exact ⟨A, hAB, hind, ih hwin fun e heUA ↦ by rw [hpicks e heUA.1]⟩

/-- Monotonicity of `PaintingWins` when enlarging the independent-set families of `M`. -/
theorem PaintingWins.mono_matroid {t k r : ℕ} {M N : Fin t → Matroid α}
    (hMN : ∀ (i : Fin t) ⦃A : Set α⦄, (M i).Indep A → (N i).Indep A)
    {U : Set α} {picks : α → ℕ} (h : PaintingWins M k r U picks) : PaintingWins N k r U picks := by
  induction r generalizing U picks with
  | zero => simpa using h
  | succ r ih =>
    rw [paintingWins_succ] at h ⊢; rcases h with rfl | ⟨hex, hstrat⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨hex, fun B hB ↦ ?_⟩
      obtain ⟨A, hAB, hind, hwin⟩ := hstrat B hB; refine ⟨A, hAB, ?_, ih hwin⟩
      split_ifs at hind ⊢ with hlt; exact hMN ⟨t - (r + 1), hlt⟩ hind

/-- A `t`-indexed matroid system `M : Fin t → Matroid α` admits a **cooperative `k`-painting** on
`E : Set α` if Painter wins the `t`-round `(k : t)`-painting game from `(E, 0)`. -/
def HasCooperativePainting {t : ℕ} (M : Fin t → Matroid α) (E : Set α) (k : ℕ) : Prop :=
  PaintingWins M k t E (fun _ ↦ 0)

lemma hasCooperativePainting_def {t : ℕ} (M : Fin t → Matroid α) (E : Set α) (k : ℕ) :
    HasCooperativePainting M E k ↔ PaintingWins M k t E (fun _ ↦ 0) := Iff.rfl

@[grind =] lemma hasCooperativePainting_iff {t : ℕ} (M : Fin t → Matroid α) (E : Set α) (k : ℕ) :
    HasCooperativePainting M E k ↔ PaintingWins M k t E (fun _ ↦ 0) := Iff.rfl

/-- Every matroid system admits a cooperative `k`-painting on the empty ground set `∅`. -/
@[simp] theorem hasCooperativePainting_empty {t : ℕ} (M : Fin t → Matroid α) (k : ℕ) :
    HasCooperativePainting M ∅ k := paintingWins_empty M k t (fun _ ↦ 0)

/-- Monotonicity of `HasCooperativePainting` when enlarging independent sets roundwise. -/
theorem HasCooperativePainting.mono_matroid {t k : ℕ} {M N : Fin t → Matroid α} {E : Set α}
    (hMN : ∀ (i : Fin t) ⦃A : Set α⦄, (M i).Indep A → (N i).Indep A)
    (h : HasCooperativePainting M E k) : HasCooperativePainting N E k :=
  PaintingWins.mono_matroid hMN h

/-- Cooperative `0`-painting holds if and only if the ground set `E` is empty. -/
@[simp] theorem hasCooperativePainting_zero_iff {t : ℕ} (M : Fin t → Matroid α) (E : Set α) :
    HasCooperativePainting M E 0 ↔ E = ∅ := by
  refine ⟨fun h ↦ ?_, fun hE ↦ hE ▸ hasCooperativePainting_empty M 0⟩
  have haux : ∀ r (U : Set α) (picks : α → ℕ), PaintingWins M 0 r U picks → U = ∅ := by
    intro r; induction r with
    | zero => intro U _ h0; simpa using h0
    | succ r ih =>
      intro U picks hsucc; rw [paintingWins_succ] at hsucc; rcases hsucc with rfl | ⟨_, hstrat⟩
      · rfl
      · obtain ⟨A, hA, _, hwin⟩ := hstrat ∅
          ⟨empty_subset U, fun _ he ↦ he.elim, fun _ _ ↦ Nat.zero_le _⟩
        rw [subset_empty_iff.mp hA, sdiff_empty] at hwin; exact ih U _ hwin
  exact haux t E (fun _ ↦ 0) h

/-- When `t < k`, no nonempty ground set `E` admits a `t`-round cooperative `k`-painting. -/
theorem not_hasCooperativePainting_of_lt {t k : ℕ} (htk : t < k) {M : Fin t → Matroid α}
    {E : Set α} (hE : E.Nonempty) : ¬ HasCooperativePainting M E k := by
  cases t with
  | zero => rw [hasCooperativePainting_def, paintingWins_zero]; exact hE.ne_empty
  | succ r =>
    obtain ⟨e, heE⟩ := hE; rw [hasCooperativePainting_def, paintingWins_succ]
    rintro (hEq | ⟨⟨B, _, hB_in, hB_out⟩, -⟩)
    · exact notMem_empty e (hEq ▸ heE)
    · by_cases heB : e ∈ B
      · have h2 := (hB_in e heB).2; dsimp only at h2; omega
      · have h2 := hB_out e ⟨heE, heB⟩; dsimp only at h2; omega

/-- **Token-Guard Invariant Sufficiency Lemma** (`PaintingWins` form). -/
theorem paintingWins_of_token_guard_invariant {t k : ℕ} {M : Fin t → Matroid α}
    (Inv : ℕ → Set α → (α → ℕ) → Prop)
    (hstep : ∀ (r : ℕ) (hr : r < t) (U : Set α) (picks : α → ℕ),
      Inv (r + 1) U picks → (∀ e ∈ U, picks e < k ∧ k ≤ picks e + (r + 1)) →
      ∀ B, IsFeasiblePaintPick r k U picks B → ∃ A ⊆ B,
        (M ⟨t - (r + 1), by omega⟩).Indep A ∧ (∀ e ∈ B \ A, picks e + 1 < k) ∧
        Inv r (U \ A)
          (fun e ↦ @ite ℕ (e ∈ B \ A) (Classical.propDecidable _) (picks e + 1) (picks e)))
    {r : ℕ} (hr : r ≤ t) {U : Set α} {picks : α → ℕ}
    (hInv : Inv r U picks) (hbud : ∀ e ∈ U, picks e < k ∧ k ≤ picks e + r) :
    PaintingWins M k r U picks := by
  induction r generalizing U picks with
  | zero =>
    rw [paintingWins_zero, eq_empty_iff_forall_notMem]
    exact fun e heU ↦ by have := hbud e heU; omega
  | succ r ih =>
    have hrt : r < t := Nat.lt_of_succ_le hr; rw [paintingWins_succ_of_lt M k hrt]
    refine Or.inr ⟨⟨U, isFeasiblePaintPick_self hbud⟩, fun B hB ↦ ?_⟩
    obtain ⟨A, hAB, hind, hguard, hInv'⟩ := hstep r hrt U picks hInv hbud B hB
    refine ⟨A, hAB, hind, ih (Nat.le_of_lt hrt) hInv' fun e heUA ↦ ?_⟩
    by_cases heB : e ∈ B
    · rw [ite_eq_left ⟨heB, heUA.2⟩]
      exact ⟨hguard e ⟨heB, heUA.2⟩, by have := (hB.2.1 e heB).2; omega⟩
    · rw [ite_eq_right (fun h ↦ heB h.1)]; exact ⟨(hbud e heUA.1).1, hB.2.2 e ⟨heUA.1, heB⟩⟩

/-- **Token-Guard Invariant Sufficiency Theorem** (`HasCooperativePainting` form). -/
theorem hasCooperativePainting_of_token_guard_invariant {t k : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    {M : Fin t → Matroid α} {E : Set α} (Inv : ℕ → Set α → (α → ℕ) → Prop)
    (h0 : Inv t E (fun _ ↦ 0))
    (hstep : ∀ (r : ℕ) (hr : r < t) (U : Set α) (picks : α → ℕ),
      Inv (r + 1) U picks → (∀ e ∈ U, picks e < k ∧ k ≤ picks e + (r + 1)) →
      ∀ B, IsFeasiblePaintPick r k U picks B → ∃ A ⊆ B,
        (M ⟨t - (r + 1), by omega⟩).Indep A ∧ (∀ e ∈ B \ A, picks e + 1 < k) ∧
        Inv r (U \ A)
          (fun e ↦ @ite ℕ (e ∈ B \ A) (Classical.propDecidable _) (picks e + 1) (picks e))) :
    HasCooperativePainting M E k :=
  paintingWins_of_token_guard_invariant Inv hstep le_rfl h0 fun _ _ ↦ ⟨hk, by omega⟩

/-- Stateless token-guard sufficiency criterion for `HasCooperativePainting`. -/
theorem hasCooperativePainting_of_token_guard {t k : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    {M : Fin t → Matroid α} {E : Set α}
    (hstep : ∀ (r : ℕ) (hr : r < t) (U : Set α), U ⊆ E →
      ∀ (picks : α → ℕ), (∀ e ∈ U, picks e < k ∧ k ≤ picks e + (r + 1)) →
      ∀ B, IsFeasiblePaintPick r k U picks B →
        ∃ A ⊆ B, (M ⟨t - (r + 1), by omega⟩).Indep A ∧ ∀ e ∈ B \ A, picks e + 1 < k) :
    HasCooperativePainting M E k := by
  refine hasCooperativePainting_of_token_guard_invariant hk hkt (fun _ U _ ↦ U ⊆ E) Subset.rfl ?_
  intro r hr U picks hUE hbud B hB
  obtain ⟨A, hAB, hind, hguard⟩ := hstep r hr U hUE picks hbud B hB
  exact ⟨A, hAB, hind, hguard, sdiff_subset.trans hUE⟩

private lemma eq_empty_of_paintingWins_one {t : ℕ} {M : Fin t → Matroid α} :
    ∀ {r : ℕ} {U : Set α} {picks : α → ℕ},
      (∀ e ∈ U, 1 ≤ picks e) → PaintingWins M 1 r U picks → U = ∅
  | 0, _, _, _, hwin => by simpa using hwin
  | r + 1, U, picks, hpicks, hwin => by
    rw [paintingWins_succ] at hwin; rcases hwin with rfl | ⟨_, hstrat⟩
    · rfl
    · obtain ⟨A, hA, _, hnext⟩ := hstrat ∅
        ⟨empty_subset U, fun _ he ↦ he.elim, fun e he ↦ by have := hpicks e he.1; omega⟩
      rcases subset_empty_iff.mp hA with rfl
      simp only [sdiff_empty, mem_empty_iff_false, ↓reduceIte] at hnext
      exact eq_empty_of_paintingWins_one hpicks hnext

/-- For `0 < t`, `M : Fin t → Matroid α` admits a cooperative `1`-painting on `E` iff `E` is
independent in `M i` for every round `i : Fin t`. -/
theorem hasCooperativePainting_one_iff {t : ℕ} (ht : 0 < t) (M : Fin t → Matroid α) (E : Set α) :
    HasCooperativePainting M E 1 ↔ ∀ i : Fin t, (M i).Indep E := by
  refine ⟨fun h i ↦ ?_, fun hind ↦ hasCooperativePainting_of_token_guard zero_lt_one ht
    fun r _ U hUE _ _ B hB ↦ ⟨B, Subset.rfl,
      (hind ⟨t - (r + 1), by omega⟩).subset (hB.1.trans hUE), fun _ he ↦ (he.2 he.1).elim⟩⟩
  have hi_lt : (i : ℕ) < t := i.isLt
  have hpref : ∀ m ≤ (i : ℕ), PaintingWins M 1 (t - m) E (fun _ ↦ 0) := by
    intro m hm; induction m with
    | zero => simpa [hasCooperativePainting_def] using h
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      rw [show t - m = (t - (m + 1)) + 1 by omega, paintingWins_succ] at hprev
      rcases hprev with rfl | ⟨_, hstrat⟩
      · exact paintingWins_empty M 1 _ _
      · obtain ⟨A, hA, _, hnext⟩ := hstrat ∅
          ⟨empty_subset E, fun _ he ↦ he.elim, fun _ _ ↦ by omega⟩
        rcases subset_empty_iff.mp hA with rfl; simpa using hnext
  have hi_win := hpref (i : ℕ) le_rfl; let r : ℕ := t - (i : ℕ) - 1
  rw [show t - (i : ℕ) = r + 1 by omega, paintingWins_succ_of_lt M 1 (by omega : r < t)] at hi_win
  rcases hi_win with rfl | ⟨_, hstrat⟩
  · exact (M i).empty_indep
  · obtain ⟨A, hAE, hindA, hnext⟩ := hstrat E
      ⟨Subset.rfl, fun _ _ ↦ ⟨le_rfl, by omega⟩, fun _ he ↦ (he.2 he.1).elim⟩
    rw [show (⟨t - (r + 1), by omega⟩ : Fin t) = i by ext; dsimp [r]; omega] at hindA
    have hEA : E \ A = ∅ := eq_empty_of_paintingWins_one (fun e he ↦ by rw [ite_eq_left he]) hnext
    exact Subset.antisymm hAE (sdiff_eq_empty.mp hEA) ▸ hindA

/-! #### Offline List-Coloring and `t = k` Cooperative-Coloring Bridges -/

private lemma card_filter_ge_sub_le {t r : ℕ} (hr : r ≤ t) (S : Finset (Fin t)) :
    (S.filter (fun j : Fin t ↦ t - r ≤ (j : ℕ))).card ≤ r := by
  let emb : Fin r ↪ Fin t := ⟨fun x ↦ ⟨t - r + (x : ℕ), by have := x.isLt; omega⟩, fun x y hxy ↦ by
    have hv := congrArg Fin.val hxy; dsimp at hv; ext; omega⟩
  have hsub : S.filter (fun j : Fin t ↦ t - r ≤ (j : ℕ)) ⊆ Finset.univ.map emb := fun j hj ↦ by
    have hjge := (Finset.mem_filter.mp hj).2; have hjlt := j.isLt
    exact Finset.mem_map.mpr ⟨⟨(j : ℕ) - (t - r), by omega⟩, Finset.mem_univ _,
      Fin.ext (show t - r + ((j : ℕ) - (t - r)) = (j : ℕ) by omega)⟩
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map, Finset.card_fin])

private lemma card_filter_lt_sub_step {t r : ℕ} (hrt : r < t) (S : Finset (Fin t)) :
    (S.filter (fun j : Fin t ↦ (j : ℕ) < t - r)).card =
      (S.filter (fun j : Fin t ↦ (j : ℕ) < t - (r + 1))).card +
        @ite ℕ (⟨t - (r + 1), by omega⟩ ∈ S) (Classical.propDecidable _) 1 0 := by
  classical
  let i : Fin t := ⟨t - (r + 1), by omega⟩
  by_cases hiS : i ∈ S
  · rw [ite_eq_left hiS]
    have hfilt : S.filter (fun j : Fin t ↦ (j : ℕ) < t - r) =
        insert i (S.filter (fun j : Fin t ↦ (j : ℕ) < t - (r + 1))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hjS, hjlt⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hjeq : (j : ℕ) = t - (r + 1)
        · exact Or.inl (Fin.ext (show (j : ℕ) = (i : ℕ) from hjeq))
        · exact Or.inr ⟨hjS, by omega⟩
      · rcases h with rfl | ⟨hjS, hjlt⟩ <;> [exact ⟨hiS, by dsimp [i]; omega⟩;
          exact ⟨hjS, by omega⟩]
    rw [hfilt, Finset.card_insert_of_notMem (by simp [i])]
  · rw [ite_eq_right hiS, Nat.add_zero]; congr 1; ext j; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hjS, hjlt⟩ ↦ ⟨hjS, ?_⟩, fun ⟨hjS, hjlt⟩ ↦
      ⟨hjS, lt_of_lt_of_le hjlt (Nat.sub_le_sub_left (Nat.le_succ r) t)⟩⟩
    have hjne : (j : ℕ) ≠ t - (r + 1) :=
      fun hv ↦ hiS (Fin.ext (show (j : ℕ) = (i : ℕ) from hv) ▸ hjS)
    omega

private lemma exists_list_coloring_of_paintingWins {t k : ℕ} {M : Fin t → Matroid α}
    {E : Set α} (L : E → Finset (Fin t)) (hL : ∀ e : E, (L e).card = k) :
    ∀ {r : ℕ}, r ≤ t → ∀ {U : Set α} (hUE : U ⊆ E) {picks : α → ℕ},
      (∀ e (he : e ∈ U),
        picks e = ((L ⟨e, hUE he⟩).filter (fun j : Fin t ↦ (j : ℕ) < t - r)).card) →
      PaintingWins M k r U picks →
      ∃ f : U → Fin t, (∀ x : U, f x ∈ L ⟨x.val, hUE x.property⟩ ∧ t - r ≤ (f x : ℕ)) ∧
        ∀ j : Fin t, t - r ≤ (j : ℕ) → (M j).Indep {e | ∃ hx : e ∈ U, f ⟨e, hx⟩ = j}
  | 0, _, U, _, _, _, hwin => by
    have hU0 : U = ∅ := by simpa using hwin
    exact ⟨fun x ↦ (notMem_empty x.val (hU0 ▸ x.property)).elim,
      fun x ↦ (notMem_empty x.val (hU0 ▸ x.property)).elim,
      fun j _ ↦ (M j).empty_indep.subset (by simp [hU0])⟩
  | r + 1, hr, U, hUE, picks, hpicks, hwin => by
    classical
    have hrt : r < t := Nat.lt_of_succ_le hr; rw [paintingWins_succ_of_lt M k hrt] at hwin
    rcases hwin with rfl | ⟨_, hstrat⟩
    · exact ⟨fun x ↦ (notMem_empty x.val x.property).elim, fun x ↦
        (notMem_empty x.val x.property).elim,
        fun j _ ↦ (M j).empty_indep.subset (by simp)⟩
    · let i : Fin t := ⟨t - (r + 1), by omega⟩
      let B : Set α := {e ∈ U | ∃ he : e ∈ E, i ∈ L ⟨e, he⟩}
      have hsum : ∀ (e : α) (heU : e ∈ U),
          (picks e + @ite ℕ (i ∈ L ⟨e, hUE heU⟩) (Classical.propDecidable _) 1 0) +
            ((L ⟨e, hUE heU⟩).filter (fun j : Fin t ↦ t - r ≤ (j : ℕ))).card = k := by
        intro e heU; let S := L ⟨e, hUE heU⟩
        have h := Finset.card_filter_add_card_filter_not
          (s := S) (p := fun j : Fin t ↦ (j : ℕ) < t - r)
        have hQ : S.filter (fun j : Fin t ↦ ¬ (j : ℕ) < t - r) =
            S.filter (fun j : Fin t ↦ t - r ≤ (j : ℕ)) := by ext j; simp
        rw [hQ, hL ⟨e, hUE heU⟩, card_filter_lt_sub_step hrt S, ← hpicks e heU] at h; exact h
      have hfeas : IsFeasiblePaintPick r k U picks B := by
        refine ⟨fun _ h ↦ h.1, fun e ⟨heU, _, hiL⟩ ↦ ?_, fun e ⟨heU, heB⟩ ↦ ?_⟩
        · have hs := hsum e heU; rw [ite_eq_left hiL] at hs
          have hle := card_filter_ge_sub_le (Nat.le_of_lt hrt) (L ⟨e, hUE heU⟩); omega
        · have hi_not : i ∉ L ⟨e, hUE heU⟩ := fun hiL ↦ heB ⟨heU, hUE heU, hiL⟩
          have hs := hsum e heU; rw [ite_eq_right hi_not] at hs
          have hle := card_filter_ge_sub_le (Nat.le_of_lt hrt) (L ⟨e, hUE heU⟩); omega
      obtain ⟨A, hAB, hindA, hnext⟩ := hstrat B hfeas
      have hUA_sub : U \ A ⊆ E := sdiff_subset.trans hUE
      have hpicks' : ∀ e (he : e ∈ U \ A),
          @ite ℕ (e ∈ B \ A) (Classical.propDecidable _) (picks e + 1) (picks e) =
            ((L ⟨e, hUA_sub he⟩).filter (fun j : Fin t ↦ (j : ℕ) < t - r)).card := by
        intro e heUA; rw [card_filter_lt_sub_step hrt (L ⟨e, hUA_sub heUA⟩), ← hpicks e heUA.1]
        by_cases hiL : i ∈ L ⟨e, hUA_sub heUA⟩
        · rw [ite_eq_left ⟨⟨heUA.1, hUA_sub heUA, hiL⟩, heUA.2⟩, ite_eq_left hiL]
        · rw [ite_eq_right (fun h ↦ hiL h.1.2.2), ite_eq_right hiL, Nat.add_zero]
      obtain ⟨f', hf'L, hf'ind⟩ :=
        exists_list_coloring_of_paintingWins L hL (Nat.le_of_lt hrt) hUA_sub hpicks' hnext
      let f : U → Fin t := fun x ↦ if hxA : x.val ∈ A then i else f' ⟨x.val, x.property, hxA⟩
      refine ⟨f, fun x ↦ ?_, fun j hj ↦ ?_⟩
      · dsimp only [f]; split_ifs with hxA
        · obtain ⟨_, _, hiL⟩ := hAB hxA; exact ⟨hiL, le_rfl⟩
        · obtain ⟨hmem, hge⟩ := hf'L ⟨x.val, x.property, hxA⟩; exact ⟨hmem, by omega⟩
      · by_cases hji : j = i
        · subst hji; refine hindA.subset fun e ⟨hxU, hfe⟩ ↦ by_contra fun hxA ↦ ?_
          have hfe' : f' ⟨e, hxU, hxA⟩ = i := by simpa [f, hxA] using hfe
          have hge := (hf'L ⟨e, hxU, hxA⟩).2; rw [hfe'] at hge; dsimp [i] at hge; omega
        · have hjge : t - r ≤ (j : ℕ) := by
            have := Fin.val_ne_of_ne hji; dsimp [i] at this; omega
          refine (hf'ind j hjge).subset fun e ⟨hxU, hfe⟩ ↦ ?_
          have hxA : e ∉ A := fun hxA ↦ hji (by simpa [f, hxA] using hfe.symm)
          exact ⟨⟨hxU, hxA⟩, by simpa [f, hxA] using hfe⟩

/-- **Offline List-Coloring Reduction**: cooperative `k`-paintability implies offline cooperative
list colorability for every list assignment `L : E → Finset (Fin t)` of uniform size `k`. -/
theorem HasCooperativePainting.exists_list_coloring {t k : ℕ} {M : Fin t → Matroid α} {E : Set α}
    (h : HasCooperativePainting M E k) (L : E → Finset (Fin t)) (hL : ∀ e : E, (L e).card = k) :
    ∃ f : E → Fin t, (∀ e : E, f e ∈ L e) ∧ IsCooperativeColoring M E f := by
  obtain ⟨f, hfL, hfind⟩ := exists_list_coloring_of_paintingWins L hL le_rfl Subset.rfl
    (fun _ _ ↦ by simp) h
  exact ⟨f, fun x ↦ (hfL x).1, (isCooperativeColoring_iff M E f).mpr fun j ↦ hfind j (by simp)⟩

/-- **Cooperative Coloring Implies `(k : k)`-Cooperative Painting**. -/
theorem HasCooperativeColoring.hasCooperativePainting {k : ℕ} {M : Fin k → Matroid α} {E : Set α}
    (h : HasCooperativeColoring M E) : HasCooperativePainting M E k := by
  obtain ⟨f, hf⟩ := (hasCooperativeColoring_iff M E).mp h; rw [isCooperativeColoring_iff] at hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (eq_empty_iff_forall_notMem.mpr fun e he ↦ (f ⟨e, he⟩).elim0) ▸
      hasCooperativePainting_empty M 0
  · let Inv : ℕ → Set α → (α → ℕ) → Prop := fun r U picks ↦ U ⊆ E ∧ ∀ e ∈ U, ∀ he : e ∈ E,
      picks e ≤ if (f ⟨e, he⟩ : ℕ) < k - r then k - r - 1 else k - r
    refine hasCooperativePainting_of_token_guard_invariant hk le_rfl Inv
      ⟨Subset.rfl, fun _ _ _ ↦ by simp⟩ fun r hr U picks ⟨hUE, hpicks⟩ _ B hB ↦ ?_
    let i : Fin k := ⟨k - (r + 1), by omega⟩
    let A : Set α := {e ∈ B | ∃ he : e ∈ E, f ⟨e, he⟩ = i}
    have hguard : ∀ e ∈ B \ A, picks e + 1 < k := fun e ⟨heB, heA⟩ ↦ by
      have heU := hB.1 heB; have heE := hUE heU
      have hne : (f ⟨e, heE⟩ : ℕ) ≠ k - (r + 1) :=
        fun hv ↦ heA ⟨heB, heE, Fin.ext (show (f ⟨e, heE⟩ : ℕ) = (i : ℕ) from hv)⟩
      have hflt := (f ⟨e, heE⟩).isLt; have hp := hpicks e heU heE; split_ifs at hp <;> omega
    refine ⟨A, fun _ h ↦ h.1, (hf i).subset fun _ ⟨_, heE, hfe⟩ ↦ ⟨heE, hfe⟩, hguard,
      sdiff_subset.trans hUE, fun e heUA heE ↦ ?_⟩
    have hp := hpicks e heUA.1 heE; dsimp only
    by_cases heB : e ∈ B
    · have hne : (f ⟨e, heE⟩ : ℕ) ≠ k - (r + 1) :=
        fun hv ↦ heUA.2 ⟨heB, heE, Fin.ext (show (f ⟨e, heE⟩ : ℕ) = (i : ℕ) from hv)⟩
      rw [ite_eq_left ⟨heB, heUA.2⟩]; split_ifs at hp ⊢ <;> omega
    · rw [ite_eq_right (fun h ↦ heB h.1)]; split_ifs at hp ⊢ <;> omega

/-- Conversely, `(k : k)`-cooperative paintability implies `HasCooperativeColoring`. -/
theorem HasCooperativePainting.hasCooperativeColoring {k : ℕ} {M : Fin k → Matroid α} {E : Set α}
    (h : HasCooperativePainting M E k) : HasCooperativeColoring M E := by
  obtain ⟨f, _, hf⟩ := h.exists_list_coloring (fun _ ↦ Finset.univ) fun _ ↦ Finset.card_fin k
  exact (hasCooperativeColoring_iff M E).mpr ⟨f, hf⟩

/-- At `t = k` rounds, cooperative `k`-painting coincides with offline cooperative coloring. -/
theorem hasCooperativePainting_self_iff_hasCooperativeColoring {k : ℕ} (M : Fin k → Matroid α)
    (E : Set α) : HasCooperativePainting M E k ↔ HasCooperativeColoring M E :=
  ⟨HasCooperativePainting.hasCooperativeColoring, HasCooperativeColoring.hasCooperativePainting⟩

/-! #### Ground-Set Equivalence and Isomorphism Invariance -/

private def subImage {E : Set α} {F : Set β} (e : E ≃ F) (X : Set α) : Set β :=
  (↑) '' (e '' (Subtype.val ⁻¹' X))

private lemma subImage_subset {E : Set α} {F : Set β} (e : E ≃ F) (X : Set α) :
    subImage e X ⊆ F := by rintro _ ⟨y, _, rfl⟩; exact y.property

private lemma mem_subImage_iff {E : Set α} {F : Set β} (e : E ≃ F) {X : Set α} (x : E) :
    (e x).val ∈ subImage e X ↔ x.val ∈ X := by
  refine ⟨fun h ↦ ?_, fun hxX ↦ ⟨e x, ⟨x, hxX, rfl⟩, rfl⟩⟩
  rcases h with ⟨_, ⟨w, hwX, rfl⟩, hval⟩; exact e.injective (Subtype.ext hval) ▸ hwX

private lemma subImage_symm_subImage {E : Set α} {F : Set β} (e : E ≃ F) {Y : Set β} (hYF : Y ⊆ F) :
    subImage e (subImage e.symm Y) = Y := by
  ext y; refine ⟨fun h ↦ ?_, fun hyY ↦ ?_⟩
  · rcases h with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (mem_subImage_iff e.symm (e x)).mp (by simpa using hx)
  · let z : F := ⟨y, hYF hyY⟩
    exact ⟨z, ⟨e.symm z, (mem_subImage_iff e.symm z).mpr hyY, e.apply_symm_apply z⟩, rfl⟩

private lemma subImage_self {E : Set α} {F : Set β} (e : E ≃ F) : subImage e E = F := by
  ext y; refine ⟨fun h ↦ subImage_subset e E h, fun hyF ↦ ?_⟩
  let z : F := ⟨y, hyF⟩; exact ⟨z, ⟨e.symm z, (e.symm z).property, e.apply_symm_apply z⟩, rfl⟩

private lemma subImage_sdiff {E : Set α} {F : Set β} (e : E ≃ F) (X Y : Set α) :
    subImage e (X \ Y) = subImage e X \ subImage e Y := by
  ext y; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_, ⟨x, ⟨hxX, hxY⟩, rfl⟩, rfl⟩
    exact ⟨(mem_subImage_iff e x).mpr hxX, fun hyY ↦ hxY ((mem_subImage_iff e x).mp hyY)⟩
  · rcases h with ⟨⟨_, ⟨x, hxX, rfl⟩, rfl⟩, hyY⟩
    exact ⟨e x, ⟨x, ⟨hxX, fun hxY ↦ hyY ((mem_subImage_iff e x).mpr hxY)⟩, rfl⟩, rfl⟩

private lemma paintingWins_of_equiv_on {t k : ℕ} {M : Fin t → Matroid α} {N : Fin t → Matroid β}
    {E : Set α} {F : Set β} (e : E ≃ F)
    (hindep : ∀ (i : Fin t) ⦃A : Set α⦄, A ⊆ E → ((M i).Indep A ↔ (N i).Indep (subImage e A))) :
    ∀ {r : ℕ} {U : Set α}, U ⊆ E → ∀ {picks : α → ℕ} {picks' : β → ℕ},
      (∀ x : E, picks x.val = picks' (e x).val) → PaintingWins M k r U picks →
      PaintingWins N k r (subImage e U) picks'
  | 0, U, _, _, _, _, hwin => by have hU0 : U = ∅ := by simpa using hwin
                                 simp [subImage, hU0]
  | r + 1, U, hUE, picks, picks', hpicks, hwin => by
    rw [paintingWins_succ] at hwin ⊢; rcases hwin with rfl | ⟨⟨B₀, hB₀⟩, hstrat⟩
    · exact Or.inl (by simp [subImage])
    · have hfeas_φ : ∀ {B : Set α}, IsFeasiblePaintPick r k U picks B →
          IsFeasiblePaintPick r k (subImage e U) picks' (subImage e B) := by
        intro B ⟨hBU, hBin, hBout⟩
        refine ⟨image_mono (image_mono (preimage_mono hBU)), ?_, ?_⟩
        · rintro _ ⟨_, ⟨x, hxB, rfl⟩, rfl⟩; exact hpicks x ▸ hBin x.val hxB
        · rintro _ ⟨⟨_, ⟨x, hxU, rfl⟩, rfl⟩, hyB⟩
          exact hpicks x ▸ hBout x.val ⟨hxU, fun hxB ↦ hyB ((mem_subImage_iff e x).mpr hxB)⟩
      refine Or.inr ⟨⟨subImage e B₀, hfeas_φ hB₀⟩, fun B' hB' ↦ ?_⟩
      let B : Set α := subImage e.symm B'; have hBE : B ⊆ E := subImage_subset e.symm B'
      have hφB : subImage e B = B' := subImage_symm_subImage e (hB'.1.trans (subImage_subset e U))
      have hBU : B ⊆ U := fun a haB ↦ by
        let x : E := ⟨a, hBE haB⟩
        exact (mem_subImage_iff e x).mp (hB'.1 (hφB ▸ (mem_subImage_iff e x).mpr haB))
      have hfeas_B : IsFeasiblePaintPick r k U picks B := by
        refine ⟨hBU, fun a haB ↦ ?_, fun a ⟨haU, haB⟩ ↦ ?_⟩
        · let x : E := ⟨a, hBE haB⟩
          exact (hpicks x).symm ▸ hB'.2.1 (e x).val (hφB ▸ (mem_subImage_iff e x).mpr haB)
        · let x : E := ⟨a, hUE haU⟩
          exact (hpicks x).symm ▸ hB'.2.2 (e x).val ⟨(mem_subImage_iff e x).mpr haU,
            fun hmem ↦ haB ((mem_subImage_iff e x).mp (hφB.symm ▸ hmem))⟩
      obtain ⟨A, hAB, hindA, hnext⟩ := hstrat B hfeas_B
      refine ⟨subImage e A, hφB ▸ image_mono (image_mono (preimage_mono hAB)), ?_, ?_⟩
      · split_ifs at hindA ⊢ with hlt; exact (hindep ⟨t - (r + 1), hlt⟩ (hAB.trans hBE)).mp hindA
      · rw [← subImage_sdiff e U A]
        refine paintingWins_of_equiv_on e hindep (sdiff_subset.trans hUE) (fun x ↦ ?_) hnext
        have hiff : x.val ∈ B \ A ↔ (e x).val ∈ B' \ subImage e A := by
          rw [← hφB, ← subImage_sdiff e B A, mem_subImage_iff e x]
        by_cases hx : x.val ∈ B \ A
        · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx), hpicks x]
        · rw [ite_eq_right hx, ite_eq_right (mt hiff.mpr hx), hpicks x]

/-- **Ground-Set Equivalence Invariance** of `HasCooperativePainting`. -/
theorem hasCooperativePainting_equiv_iff {t k : ℕ} {M : Fin t → Matroid α} {N : Fin t → Matroid β}
    {E : Set α} {F : Set β} (e : E ≃ F)
    (hindep : ∀ (i : Fin t) ⦃A : Set α⦄, A ⊆ E →
      ((M i).Indep A ↔ (N i).Indep ((↑) '' (e '' (Subtype.val ⁻¹' A))))) :
    HasCooperativePainting M E k ↔ HasCooperativePainting N F k := by
  refine ⟨fun h ↦ subImage_self e ▸ paintingWins_of_equiv_on e hindep Subset.rfl (fun _ ↦ rfl) h,
    fun h ↦ subImage_self e.symm ▸
      paintingWins_of_equiv_on e.symm (fun i B hBF ↦ ?_) Subset.rfl (fun _ ↦ rfl) h⟩
  have h1 : (M i).Indep (subImage e.symm B) ↔ (N i).Indep (subImage e (subImage e.symm B)) :=
    hindep i (subImage_subset e.symm B)
  rw [subImage_symm_subImage e hBF] at h1; exact h1.symm

/-- Invariance of `HasCooperativePainting` under `Matroid.mapEquiv`. -/
theorem hasCooperativePainting_mapEquiv_iff {t k : ℕ} (M : Fin t → Matroid α) (E : Set α)
    (e : α ≃ β) :
    HasCooperativePainting (fun i ↦ (M i).mapEquiv e) (e '' E) k ↔
      HasCooperativePainting M E k := by
  let eqv : E ≃ (e '' E : Set β) := e.image E
  refine (hasCooperativePainting_equiv_iff eqv fun i A hAE ↦ ?_).symm; rw [mapEquiv_indep_iff]
  have himg : e.symm '' ((↑) '' (eqv '' (Subtype.val ⁻¹' A))) = A := by
    ext x; refine ⟨fun h ↦ ?_, fun hxA ↦ ?_⟩
    · rcases h with ⟨_, ⟨_, ⟨w, hwA, rfl⟩, rfl⟩, rfl⟩; simpa [eqv] using hwA
    · exact ⟨e x, ⟨eqv ⟨x, hAE hxA⟩, ⟨⟨x, hAE hxA⟩, hxA, rfl⟩, rfl⟩, e.symm_apply_apply x⟩
  rw [himg]

/-- Single-matroid isomorphism invariance of `HasCooperativePainting`. -/
theorem Iso.hasCooperativePainting_const_iff {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    (t k : ℕ) : HasCooperativePainting (fun _ : Fin t ↦ M) M.E k ↔
      HasCooperativePainting (fun _ : Fin t ↦ N) N.E k :=
  hasCooperativePainting_equiv_iff e.toEquiv fun _ _ hAE ↦ (e.indep_image_iff hAE).symm

end OnlinePaintingGame

/-! ### 2. Lasoń & Lubawski (2017): Online Paintability of Finite `k`-Colorable Matroids -/

section LasonLubawski
variable {α : Type*}

private def PaintPartitionInv (M : Matroid α) (k : ℕ) (U : Set α) (picks : α → ℕ) : Prop :=
  ∃ C : Fin k → Set α, (∀ j : Fin k, M.Indep (C j)) ∧ Pairwise (Disjoint on C) ∧
    (⋃ j : Fin k, C j) = U ∧ ∀ (j : Fin k), ∀ e ∈ C j, picks e + (j : ℕ) + 1 ≤ k

private lemma sum_fin_split_last {k : ℕ} (hk : 0 < k) (f : Fin k → ℕ) :
    ∑ m : Fin k, f m = (∑ n ∈ Finset.range (k - 1), (if hn : n < k then f ⟨n, hn⟩ else 0)) +
      f ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
  let g : ℕ → ℕ := fun n ↦ if hn : n < k then f ⟨n, hn⟩ else 0
  have h1 : ∑ m : Fin k, f m = ∑ m : Fin k, g m := Finset.sum_congr rfl fun m _ ↦ by simp [g]
  rw [h1, Fin.sum_univ_eq_sum_range g,
    congrArg Finset.range (Nat.sub_add_cancel hk).symm, Finset.sum_range_succ]
  simp [g, Nat.sub_lt hk zero_lt_one]

private lemma ncard_le_sum_rk_paintStep {M : Matroid α} [M.Finite] {k : ℕ} (hk : 0 < k)
    {C : Fin k → Set α} (hC_indep : ∀ j, M.Indep (C j)) (hC_disj : Pairwise (Disjoint on C))
    {B Z : Set α} (hBU : B ⊆ ⋃ j, C j) (hZB : Z ⊆ B) :
    let X : Fin k → Set α := fun j ↦ C j \ B
    let E_up : Fin k → Set α := fun j ↦ ⋃ (m : Fin k) (_ : (j : ℕ) < (m : ℕ)), (C m ∩ B)
    let N : Fin k → Matroid α := fun j ↦ if (j : ℕ) + 1 < k then (M ／ X j) ↾ E_up j else M ↾ B
    Z.ncard ≤ ∑ j : Fin k, (N j).rk Z := by
  classical
  intro X E_up N; let Zp : Fin k → Set α := fun m ↦ Z ∩ C m
  let W : ℕ → Set α := fun n ↦ ⋃ (m : Fin k) (_ : n ≤ (m : ℕ)), Zp m
  have hZp_fin : ∀ m : Fin k, (Zp m).Finite := fun m ↦
    M.ground_finite.subset (inter_subset_right.trans (hC_indep m).subset_ground)
  have hZp_disj : Pairwise (Disjoint on Zp) := fun m₁ m₂ hne ↦
    (hC_disj hne).mono inter_subset_right inter_subset_right
  have hZp_union : (⋃ m : Fin k, Zp m) = Z := by
    rw [← inter_iUnion, inter_eq_self_of_subset_left (hZB.trans hBU)]
  have hZ_ncard : Z.ncard = ∑ m : Fin k, (Zp m).ncard := by
    have hstep : ∀ s : Finset (Fin k), (⋃ m ∈ s, Zp m).ncard = ∑ m ∈ s, (Zp m).ncard := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have hd : Disjoint (Zp a) (⋃ m ∈ s, Zp m) :=
          disjoint_iUnion₂_right.mpr fun m hms ↦ hZp_disj (fun h ↦ has (h ▸ hms))
        rw [Finset.set_biUnion_insert, Finset.sum_insert has,
          ncard_union_eq hd (hZp_fin a) (s.finite_toSet.biUnion fun m _ ↦ hZp_fin m), ih]
    rw [← hZp_union]; simpa only [Finset.mem_univ, iUnion_true] using hstep Finset.univ
  have hW0 : W 0 = Z := by rw [← hZp_union]; ext e; simp [W]
  have hZEup : ∀ j : Fin k, Z ∩ E_up j = W ((j : ℕ) + 1) := fun j ↦ by
    ext e; simp only [E_up, W, Zp, mem_inter_iff, mem_iUnion]
    exact ⟨fun ⟨heZ, m, hjm, heCm, _⟩ ↦ ⟨m, by omega, heZ, heCm⟩,
      fun ⟨m, hjm, heZ, heCm⟩ ↦ ⟨heZ, m, by omega, heCm, hZB heZ⟩⟩
  have hstep_ineq : ∀ (n : ℕ) (hn : n + 1 < k),
      M.rk (W (n + 1)) + (Zp ⟨n, by omega⟩).ncard ≤ (N ⟨n, by omega⟩).rk Z + M.rk (W n) := by
    intro n hn; let j : Fin k := ⟨n, by omega⟩
    change M.rk (W (n + 1)) + (Zp j).ncard ≤ (N j).rk Z + M.rk (W n)
    have hNj_rk : (N j).rk Z + M.rk (X j) = M.rk (W (n + 1) ∪ X j) := by
      rw [show N j = (M ／ X j) ↾ E_up j from ite_eq_left hn, restrict_rk_eq', hZEup j]
      exact M.contract_rk_add_rk_eq (X j) (W (n + 1))
    have hinter : (W (n + 1) ∪ X j) ∩ W n = W (n + 1) := by
      ext e; simp only [mem_inter_iff, mem_union]
      refine ⟨fun ⟨he1, heWn⟩ ↦ he1.elim id fun heXj ↦ ?_, fun he ↦ ⟨Or.inl he, ?_⟩⟩
      · have heZ : e ∈ Z := hW0 ▸ (show W n ⊆ W 0 from
          iUnion₂_mono' fun m _ ↦ ⟨m, Nat.zero_le _, Subset.rfl⟩) heWn
        exact (heXj.2 (hZB heZ)).elim
      · obtain ⟨m, hm, heZp⟩ := mem_iUnion₂.mp he; exact mem_iUnion₂.mpr ⟨m, by omega, heZp⟩
    have hXZp_sub : X j ∪ Zp j ⊆ (W (n + 1) ∪ X j) ∪ W n :=
      union_subset (subset_union_right.trans subset_union_left)
        ((subset_iUnion₂ (s := fun (m : Fin k) (_ : n ≤ (m : ℕ)) ↦ Zp m) j le_rfl).trans
          subset_union_right)
    have hXZp_indep : M.Indep (X j ∪ Zp j) :=
      (hC_indep j).subset (union_subset sdiff_subset inter_subset_right)
    have hXZp_disj : Disjoint (X j) (Zp j) := disjoint_left.mpr fun _ heX heZp ↦ heX.2 (hZB heZp.1)
    have hXj_fin : (X j).Finite :=
      M.ground_finite.subset (sdiff_subset.trans (hC_indep j).subset_ground)
    have hXZp_rk : M.rk (X j) + (Zp j).ncard ≤ M.rk ((W (n + 1) ∪ X j) ∪ W n) := by
      have hrk1 : M.rk (X j ∪ Zp j) = (X j).ncard + (Zp j).ncard := by
        rw [hXZp_indep.rk_eq_ncard, ncard_union_eq hXZp_disj hXj_fin (hZp_fin j)]
      exact ((hC_indep j).subset sdiff_subset).rk_eq_ncard ▸ hrk1 ▸ M.rk_mono hXZp_sub
    have hsubmod := M.rk_submod (W (n + 1) ∪ X j) (W n); rw [hinter] at hsubmod; omega
  have htel : ∀ m ≤ k - 1,
      M.rk (W m) + ∑ n ∈ Finset.range m, (if hn : n < k then (Zp ⟨n, hn⟩).ncard else 0) ≤
        (∑ n ∈ Finset.range m, (if hn : n < k then (N ⟨n, hn⟩).rk Z else 0)) + M.rk (W 0) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m + 1 < k := by omega
      have hmlt_k : m < k := by omega
      have hprev := ih (Nat.le_of_succ_le hm); have hcur := hstep_ineq m hm_lt
      rw [Finset.sum_range_succ, Finset.sum_range_succ, dite_eq_left hmlt_k, dite_eq_left hmlt_k]
      omega
  have hlast_bound := htel (k - 1) le_rfl
  let jLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hW_last : W (k - 1) = Zp jLast := by
    ext e; simp only [W, mem_iUnion]
    exact ⟨fun ⟨m, hm, hem⟩ ↦ (show m = jLast by ext; dsimp [jLast]; omega) ▸ hem,
      fun he ↦ ⟨jLast, le_rfl, he⟩⟩
  have hrk_W_last : M.rk (W (k - 1)) = (Zp jLast).ncard := by
    rw [hW_last]; exact ((hC_indep jLast).subset inter_subset_right).rk_eq_ncard
  have hrk_N_last : (N jLast).rk Z = M.rk (W 0) := by
    have hnot : ¬ ((jLast : ℕ) + 1 < k) := by dsimp [jLast]; omega
    rw [show N jLast = M ↾ B from ite_eq_right hnot, restrict_rk_eq',
      inter_eq_self_of_subset_left hZB, hW0]
  have hsum_Zp := sum_fin_split_last hk (fun m ↦ (Zp m).ncard)
  have hsum_N := sum_fin_split_last hk (fun j ↦ (N j).rk Z)
  change _ = _ + (Zp jLast).ncard at hsum_Zp; change _ = _ + (N jLast).rk Z at hsum_N; omega

private lemma paintPartitionInv_step {M : Matroid α} [M.Finite] {k : ℕ} (hk : 0 < k)
    {U : Set α} {picks : α → ℕ} (hInv : PaintPartitionInv M k U picks) {B : Set α} (hBU : B ⊆ U) :
    ∃ A ⊆ B, M.Indep A ∧ (∀ e ∈ B \ A, picks e + 1 < k) ∧
      PaintPartitionInv M k (U \ A)
        (fun e ↦ @ite ℕ (e ∈ B \ A) (Classical.propDecidable _) (picks e + 1) (picks e)) := by
  obtain ⟨C, hC_indep, hC_disj, hC_union, hC_picks⟩ := hInv
  have hBfin : B.Finite :=
    M.ground_finite.subset (hBU.trans (hC_union ▸ iUnion_subset fun j ↦ (hC_indep j).subset_ground))
  let X : Fin k → Set α := fun j ↦ C j \ B
  let E_up : Fin k → Set α := fun j ↦ ⋃ (m : Fin k) (_ : (j : ℕ) < (m : ℕ)), (C m ∩ B)
  let N : Fin k → Matroid α := fun j ↦ if (j : ℕ) + 1 < k then (M ／ X j) ↾ E_up j else M ↾ B
  have hEup_sub : ∀ j : Fin k, E_up j ⊆ B := fun j ↦ iUnion₂_subset fun _ _ ↦ inter_subset_right
  have _ : ∀ j : Fin k, (N j).Finite := fun j ↦ ⟨by
    dsimp only [N]; split_ifs <;> rw [restrict_ground_eq]
    · exact hBfin.subset (hEup_sub j)
    · exact hBfin⟩
  let jLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hN_ground : (⋃ j : Fin k, (N j).E) = B := by
    refine Subset.antisymm (iUnion_subset fun j ↦ ?_) ?_
    · dsimp only [N]; split_ifs <;> rw [restrict_ground_eq]; exact hEup_sub j
    · have hnot : ¬ ((jLast : ℕ) + 1 < k) := by dsimp [jLast]; omega
      have hNlast : (N jLast).E = B := by simp [N, hnot]
      exact hNlast ▸ subset_iUnion (fun j ↦ (N j).E) jLast
  obtain ⟨Z, hZB, hUrk⟩ := Matroid.exists_finUnion_rk_eq N B; rw [hN_ground, inter_self] at hZB hUrk
  have hZ_le : Z.ncard ≤ ∑ j : Fin k, (N j).rk Z :=
    ncard_le_sum_rk_paintStep hk hC_indep hC_disj (hC_union.symm ▸ hBU) hZB
  have hB_le_rk : B.ncard ≤ (finUnion N).rk B := by
    have := ncard_sdiff_add_ncard_of_subset hZB hBfin; omega
  obtain ⟨I, hI⟩ := (finUnion N).exists_isBasis' B
  have hB_indep : (finUnion N).Indep B :=
    (eq_of_subset_of_ncard_le hI.subset (hI.rk_eq_ncard ▸ hB_le_rk) hBfin) ▸ hI.indep
  obtain ⟨S, hS_indep, hS_disj, hS_union⟩ := (finUnion_indep_iff_pairwiseDisjoint N).mp hB_indep
  let A : Set α := S jLast
  have hA_spec : M.Indep A ∧ A ⊆ B := by
    have hnot : ¬ ((jLast : ℕ) + 1 < k) := by dsimp [jLast]; omega
    have hNlast : N jLast = M ↾ B := ite_eq_right hnot
    exact restrict_indep_iff.mp (hNlast ▸ hS_indep jLast)
  have hS_lt_spec : ∀ (j : Fin k), (j : ℕ) + 1 < k → M.Indep (X j ∪ S j) ∧ S j ⊆ E_up j := by
    intro j hj; have hNj : N j = (M ／ X j) ↾ E_up j := ite_eq_left hj
    obtain ⟨hSc, hSsub⟩ := restrict_indep_iff.mp (hNj ▸ hS_indep j)
    have hXj_indep : M.Indep (X j) := (hC_indep j).subset sdiff_subset
    exact ⟨union_comm (X j) (S j) ▸ ((hXj_indep.isBasis_self.contract_indep_iff).mp hSc).1, hSsub⟩
  let C' : Fin k → Set α := fun j ↦ if (j : ℕ) + 1 < k then X j ∪ S j else X j
  have hBA_mem : ∀ e ∈ B \ A, ∃ j : Fin k, (j : ℕ) + 1 < k ∧ e ∈ S j := fun e ⟨heB, heA⟩ ↦ by
    obtain ⟨j, heSj⟩ := mem_iUnion.mp (hS_union ▸ heB)
    have hj_ne : j ≠ jLast := fun hEq ↦ heA (show e ∈ S jLast from hEq ▸ heSj)
    have hjlt := j.isLt
    have hne_val : (j : ℕ) ≠ k - 1 :=
      fun hval ↦ hj_ne (Fin.ext (show (j : ℕ) = (jLast : ℕ) from hval))
    exact ⟨j, by omega, heSj⟩
  have hguard : ∀ e ∈ B \ A, picks e + 1 < k := fun e heBA ↦ by
    obtain ⟨j, hj, heSj⟩ := hBA_mem e heBA
    obtain ⟨m, hjm, heCm, _⟩ := mem_iUnion₂.mp ((hS_lt_spec j hj).2 heSj)
    have := hC_picks m e heCm; omega
  refine ⟨A, hA_spec.2, hA_spec.1, hguard, C', ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [C']; split_ifs with hj
    · exact (hS_lt_spec j hj).1
    · exact (hC_indep j).subset sdiff_subset
  · intro i j hij
    have hCi : C' i ⊆ X i ∪ S i := by
      dsimp [C']; split_ifs <;> [exact Subset.rfl; exact subset_union_left]
    have hCj : C' j ⊆ X j ∪ S j := by
      dsimp [C']; split_ifs <;> [exact Subset.rfl; exact subset_union_left]
    have hSiB : S i ⊆ B := hS_union ▸ subset_iUnion S i
    have hSjB : S j ⊆ B := hS_union ▸ subset_iUnion S j
    have hXX : Disjoint (X i) (X j) := (hC_disj hij).mono sdiff_subset sdiff_subset
    have hXS : Disjoint (X i) (S j) := disjoint_left.mpr fun _ hx hs ↦ hx.2 (hSjB hs)
    have hSX : Disjoint (S i) (X j) := disjoint_left.mpr fun _ hs hx ↦ hx.2 (hSiB hs)
    exact Disjoint.mono hCi hCj ((hXX.union_left hSX).union_right (hXS.union_left (hS_disj hij)))
  · ext e; simp only [mem_iUnion, mem_sdiff]; refine ⟨?_, fun ⟨heU, heA⟩ ↦ ?_⟩
    · rintro ⟨j, heCj'⟩; dsimp only [C'] at heCj'; split_ifs at heCj' with hj
      · rcases heCj' with heXj | heSj
        · exact ⟨hC_union ▸ mem_iUnion.mpr ⟨j, heXj.1⟩, fun heA ↦ heXj.2 (hA_spec.2 heA)⟩
        · have hj_ne : j ≠ jLast := fun hEq ↦ by subst hEq; dsimp [jLast] at hj; omega
          exact ⟨hBU (hS_union ▸ mem_iUnion.mpr ⟨j, heSj⟩),
            fun heA ↦ disjoint_left.mp (hS_disj hj_ne) heSj heA⟩
      · exact ⟨hC_union ▸ mem_iUnion.mpr ⟨j, heCj'.1⟩, fun heA ↦ heCj'.2 (hA_spec.2 heA)⟩
    · by_cases heB : e ∈ B
      · obtain ⟨j, hj, heSj⟩ := hBA_mem e ⟨heB, heA⟩; exact ⟨j, by simp [C', hj, heSj]⟩
      · obtain ⟨j, heCj⟩ := mem_iUnion.mp (hC_union.symm ▸ heU)
        exact ⟨j, by dsimp [C']; split_ifs <;> simp [X, heCj, heB]⟩
  · intro j e heCj'; dsimp only [C'] at heCj' ⊢; split_ifs at heCj' with hj
    · rcases heCj' with heXj | heSj
      · rw [ite_eq_right (fun h ↦ heXj.2 h.1)]; exact hC_picks j e heXj.1
      · have hj_ne : j ≠ jLast := fun hEq ↦ by subst hEq; dsimp [jLast] at hj; omega
        rw [ite_eq_left ⟨hS_union ▸ mem_iUnion.mpr ⟨j, heSj⟩,
          fun heA ↦ disjoint_left.mp (hS_disj hj_ne) heSj heA⟩]
        obtain ⟨m, hjm, heCm, _⟩ := mem_iUnion₂.mp ((hS_lt_spec j hj).2 heSj)
        have := hC_picks m e heCm; omega
    · rw [ite_eq_right (fun h ↦ heCj'.2 h.1)]; exact hC_picks j e heCj'.1

/-- **Lasoń--Lubawski Matroid Painting Theorem** (Discrete Appl. Math. 217 (2017), 353--355):
every finite `k`-colorable matroid `M` admits an online `(k : t)`-painting for all `0 < k ≤ t`. -/
theorem Colorable.hasCooperativePainting_const {M : Matroid α} [M.Finite]
    {t k : ℕ} (hk : 0 < k) (hkt : k ≤ t) (hcol : M.Colorable k) :
    HasCooperativePainting (fun _ : Fin t ↦ M) M.E k := by
  obtain ⟨C, hC_indep, hC_disj, hC_union⟩ :=
    (colorable_iff_exists_pairwiseDisjoint_indep M k).mp hcol
  have h0 : PaintPartitionInv M k M.E (fun _ ↦ 0) :=
    ⟨C, hC_indep, hC_disj, hC_union, fun j _ _ ↦ by dsimp only; have := j.isLt; omega⟩
  exact hasCooperativePainting_of_token_guard_invariant hk hkt
    (fun _ U picks ↦ PaintPartitionInv M k U picks) h0 fun _ _ _ _ hInv _ _ hB ↦
      paintPartitionInv_step hk hInv hB.1

/-- Online cooperative painting on a constant finite matroid `M` for all `t ≥ k` implies offline
`k`-choosability `M.IsChoosable k`, recovering Seymour's matroid list-coloring theorem. -/
theorem isChoosable_of_forall_hasCooperativePainting_const {M : Matroid α} [M.Finite] {k : ℕ}
    (h : ∀ t, k ≤ t → HasCooperativePainting (fun _ : Fin t ↦ M) M.E k) :
    M.IsChoosable k := by
  classical
  rw [isChoosable_iff]
  intro L hL
  rcases eq_or_ne M.E ∅ with hE | hEne
  · refine ⟨fun _ ↦ 0, fun _ he ↦ by simp [hE] at he, fun _ ↦ by rw [hE]; simp⟩
  · obtain ⟨e₀, he₀⟩ := ne_empty_iff_nonempty.mp hEne
    let S : Finset ℕ := M.ground_finite.toFinset.biUnion L
    have hkt : k ≤ S.card := hL e₀ he₀ ▸ Finset.card_le_card fun c hc ↦
      Finset.mem_biUnion.mpr ⟨e₀, M.ground_finite.mem_toFinset.mpr he₀, hc⟩
    let eqv : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    let L' : M.E → Finset (Fin S.card) := fun e ↦ (L e.val).attach.image fun c ↦
      eqv ⟨c.val, Finset.mem_biUnion.mpr ⟨e.val, M.ground_finite.mem_toFinset.mpr e.property,
          c.property⟩⟩
    have hL' : ∀ e : M.E, (L' e).card = k := fun e ↦ by
      have hinj : Function.Injective (fun c : {x // x ∈ L e.val} ↦
          eqv ⟨c.val, Finset.mem_biUnion.mpr ⟨e.val, M.ground_finite.mem_toFinset.mpr e.property,
              c.property⟩⟩) :=
        fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) (eqv.injective hab))
      rw [Finset.card_image_of_injective
          (L e.val).attach hinj, Finset.card_attach, hL e.val e.property]
    obtain ⟨f', hf'L, hf'ind⟩ := (h S.card hkt).exists_list_coloring L' hL'
    rw [isCooperativeColoring_iff] at hf'ind
    let c : α → ℕ := fun e ↦ if he : e ∈ M.E then (eqv.symm (f' ⟨e, he⟩)).val else 0
    refine ⟨c, fun e he ↦ ?_, fun g ↦ ?_⟩
    · have hmem := hf'L ⟨e, he⟩
      simp only [L', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨x, hxL, hxeq⟩ := hmem
      have hsub : eqv.symm (f' ⟨e, he⟩) =
          ⟨x, Finset.mem_biUnion.mpr ⟨e, M.ground_finite.mem_toFinset.mpr he, hxL⟩⟩ :=
        (eqv.symm_apply_eq).mpr hxeq.symm
      simpa only [c, dite_eq_left he, hsub] using hxL
    · by_cases hg : g ∈ S
      · let i : Fin S.card := eqv ⟨g, hg⟩
        refine (hf'ind i).subset fun e ⟨he, hce⟩ ↦ ⟨he, ?_⟩
        simp only [c, dite_eq_left he] at hce
        exact eqv.symm_apply_eq.mp (Subtype.ext hce)
      · have hemp : {e ∈ M.E | c e = g} = ∅ := by
          ext e
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨he, hce⟩
          simp only [c, dite_eq_left he] at hce
          exact hg (hce ▸ (eqv.symm (f' ⟨e, he⟩)).property)
        rw [hemp]
        exact M.empty_indep

/-- Online cooperative painting on a constant finite matroid `M` for all `t ≥ k` implies offline
`L`-list colorability for every list assignment `L : α → Finset C` into a nonempty type `C` with
`k ≤ (L e).card` on `M.E`. -/
theorem isListColorable_of_forall_hasCooperativePainting_const {M : Matroid α} [M.Finite]
    {C : Type*} [Nonempty C] {k : ℕ}
    (h : ∀ t, k ≤ t → HasCooperativePainting (fun _ : Fin t ↦ M) M.E k)
    {L : α → Finset C} (hL : ∀ e ∈ M.E, k ≤ (L e).card) :
    M.IsListColorable L :=
  (isChoosable_of_forall_hasCooperativePainting_const h).isListColorable_of_le hL

/-- Equivalence of `M.chromaticNumber ≤ k` (`0 < k`) and online `(k : t)`-paintability of `M` for
all `t ≥ k` on any finite matroid `M`. -/
theorem chromaticNumber_le_iff_forall_hasCooperativePainting_const {M : Matroid α} [M.Finite]
    {k : ℕ} (hk : 0 < k) : M.chromaticNumber ≤ (k : ℕ∞) ↔
      ∀ t, k ≤ t → HasCooperativePainting (fun _ : Fin t ↦ M) M.E k := by
  rw [chromaticNumber_le_iff_colorable]
  exact ⟨fun hcol _ hkt ↦ hcol.hasCooperativePainting_const hk hkt,
    fun h ↦ (isChoosable_of_forall_hasCooperativePainting_const h).colorable⟩

end LasonLubawski

/-! ### 3. Open Cooperative Matroid Painting Conjecture and Concrete Witnesses -/

section ConjectureAndWitnesses

/-- Carrier-specialized **Cooperative Matroid Painting Conjecture** on `α : Type*`. -/
def CooperativePaintingConjectureFor (α : Type*) : Prop :=
  ∀ {t k : ℕ}, 0 < k → k ≤ t → ∀ (E : Set α) (M : Fin t → Matroid α) [∀ i, (M i).Finite],
    (∀ i, (M i).E = E) → (∀ i, (M i).Colorable k) → HasCooperativePainting M E k

lemma cooperativePaintingConjectureFor_def (α : Type*) :
    CooperativePaintingConjectureFor α ↔ ∀ {t k : ℕ}, 0 < k → k ≤ t →
      ∀ (E : Set α) (M : Fin t → Matroid α) [∀ i, (M i).Finite],
        (∀ i, (M i).E = E) → (∀ i, (M i).Colorable k) → HasCooperativePainting M E k := Iff.rfl

@[simp, grind =] lemma cooperativePaintingConjectureFor_iff (α : Type*) :
    CooperativePaintingConjectureFor α ↔ ∀ {t k : ℕ}, 0 < k → k ≤ t →
      ∀ (E : Set α) (M : Fin t → Matroid α) [∀ i, (M i).Finite],
        (∀ i, (M i).E = E) → (∀ i, (M i).Colorable k) → HasCooperativePainting M E k := Iff.rfl

/-- Canonical **Cooperative Matroid Painting Conjecture** (stated on `ℕ`, and equivalent to
`CooperativePaintingConjectureFor α` for every type `α` via `for_type`). -/
def CooperativePaintingConjecture : Prop := CooperativePaintingConjectureFor ℕ

lemma cooperativePaintingConjecture_def :
    CooperativePaintingConjecture ↔ CooperativePaintingConjectureFor ℕ := Iff.rfl

@[simp, grind =] lemma cooperativePaintingConjecture_iff :
    CooperativePaintingConjecture ↔ ∀ {t k : ℕ}, 0 < k → k ≤ t →
      ∀ (E : Set ℕ) (M : Fin t → Matroid ℕ) [∀ i, (M i).Finite],
        (∀ i, (M i).E = E) → (∀ i, (M i).Colorable k) → HasCooperativePainting M E k := Iff.rfl

private theorem hasCooperativePainting_of_embedding_nat {α : Type*} {t k : ℕ} {E : Set α}
    [Finite E] (emb : E ↪ ℕ) {M : Fin t → Matroid α}
    (hME : ∀ i, (M i).E = E) (hcol : ∀ i, (M i).Colorable k)
    (hN : ∀ (F : Set ℕ) (N : Fin t → Matroid ℕ) [∀ i, (N i).Finite],
      (∀ i, (N i).E = F) → (∀ i, (N i).Colorable k) → HasCooperativePainting N F k) :
    HasCooperativePainting M E k := by
  have hNE : ∀ i : Fin t, (((M i).restrictSubtype E).mapEmbedding emb).E = Set.range emb :=
    fun _ ↦ by simp [Set.image_univ]
  have _ : ∀ i : Fin t, (((M i).restrictSubtype E).mapEmbedding emb).Finite :=
    fun i ↦ ⟨hNE i ▸ Set.finite_range emb⟩
  have hindep : ∀ (i : Fin t) ⦃A : Set α⦄, A ⊆ E →
      ((M i).Indep A ↔ (((M i).restrictSubtype E).mapEmbedding emb).Indep
        ((↑) '' ((Equiv.ofInjective emb emb.injective) '' (Subtype.val ⁻¹' A)))) := by
    intro i A hAE
    change (M i).Indep A ↔ (((M i).restrictSubtype E).mapEmbedding emb).Indep
      (subImage (Equiv.ofInjective emb emb.injective) A)
    rw [mapEmbedding_indep_iff,
      and_iff_left (subImage_subset (Equiv.ofInjective emb emb.injective) A)]
    have hpre : emb ⁻¹' subImage (Equiv.ofInjective emb emb.injective) A = Subtype.val ⁻¹' A := by
      ext x; refine ⟨fun hx ↦ ?_, fun hxA ↦ ⟨Equiv.ofInjective emb emb.injective x,
        ⟨x, hxA, rfl⟩, rfl⟩⟩
      obtain ⟨_, ⟨w, hwA, rfl⟩, hval⟩ := hx; exact emb.injective hval ▸ hwA
    rw [hpre]
    have hsub := restrictSubtype_indep_iff_of_subset (M := M i) (hME i ▸ hAE)
    rw [hME i] at hsub; exact hsub.symm
  have hNcol : ∀ i : Fin t, (((M i).restrictSubtype E).mapEmbedding emb).Colorable k := fun i ↦ by
    obtain ⟨Is, hIs_ind, hIs_union⟩ := (colorable_iff).mp (hcol i)
    rw [colorable_iff, hNE i]
    refine ⟨fun j ↦ subImage (Equiv.ofInjective emb emb.injective) (Is j),
      fun j ↦ (hindep i (hME i ▸ (hIs_ind j).subset_ground)).mp (hIs_ind j), ?_⟩
    ext y; simp only [mem_iUnion]; refine ⟨fun ⟨j, hy⟩ ↦ subImage_subset _ (Is j) hy, fun hyF ↦ ?_⟩
    let e := Equiv.ofInjective emb emb.injective; let x : E := e.symm ⟨y, hyF⟩
    have hxM : x.val ∈ (M i).E := (hME i).symm ▸ x.property; rw [← hIs_union] at hxM
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxM
    have hxy : (e x).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyF⟩)
    exact ⟨j, hxy ▸ (mem_subImage_iff e x).mpr hj⟩
  exact (hasCooperativePainting_equiv_iff (Equiv.ofInjective emb emb.injective) hindep).mpr
    (hN (Set.range emb) (fun i ↦ ((M i).restrictSubtype E).mapEmbedding emb) hNE hNcol)

/-- Universe-polymorphic carrier transport: `CooperativePaintingConjecture` (on `ℕ`) implies
`CooperativePaintingConjectureFor α` for every carrier type `α : Type*`. -/
theorem CooperativePaintingConjecture.for_type {α : Type*} (h : CooperativePaintingConjecture) :
    CooperativePaintingConjectureFor α := by
  classical
  intro t k hk hkt E M hfin hME hcol; have ht : 0 < t := lt_of_lt_of_le hk hkt
  let _ : Fintype E := (hME ⟨0, ht⟩ ▸ (M ⟨0, ht⟩).ground_finite).fintype
  exact hasCooperativePainting_of_embedding_nat
    ((Fintype.equivFin E).toEmbedding.trans Fin.valEmbedding) hME hcol fun F N _ hNE hNcol ↦
      h hk hkt F N hNE hNcol

/-- Conditional application of `CooperativePaintingConjecture` on an arbitrary carrier type `α`. -/
theorem CooperativePaintingConjecture.hasCooperativePainting {α : Type*}
    (h : CooperativePaintingConjecture) {t k : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    {E : Set α} {M : Fin t → Matroid α} [∀ i, (M i).Finite]
    (hME : ∀ i, (M i).E = E) (hcol : ∀ i, (M i).Colorable k) :
    HasCooperativePainting M E k := h.for_type hk hkt E M hME hcol

/-- Concrete negative witness on `Fin 2`: `unif 1 2` ($U_{1,2}$) is `2`-colorable, yet two copies
of `unif 1 2` do not admit a `1`-painting in `2` rounds. -/
theorem not_hasCooperativePainting_unif_one_two_one :
    ¬ HasCooperativePainting (fun _ : Fin 2 ↦ unif 1 2) Set.univ 1 := by
  rw [hasCooperativePainting_one_iff (by omega)]; intro h; have hind := h 0
  rw [unif_indep_iff, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hind
  norm_num at hind

/-- Sharpness companion: `unif 1 2` is `(2 : t)`-paintable for all `2 ≤ t`. -/
theorem hasCooperativePainting_unif_one_two_of_le {t : ℕ} (ht : 2 ≤ t) :
    HasCooperativePainting (fun _ : Fin t ↦ unif 1 2) Set.univ 2 := by
  have hcol : (unif 1 2).Colorable 2 := by
    have _ : (unif 1 2).Loopless := by
      rw [loopless_iff_forall_isNonloop]
      intro x _; rw [← indep_singleton, unif_indep_iff, encard_singleton]; exact le_rfl
    simpa [Set.ncard_univ, Nat.card_fin] using Loopless.colorable_ncard (unif 1 2)
  simpa using hcol.hasCooperativePainting_const (by omega : 0 < 2) ht

/-- Concrete positive and sharpness witness on `Fin 3` for `unif 2 3` ($U_{2,3}$) at
`k = 2, t = 3`. -/
theorem hasCooperativePainting_unif_two_three_witness :
    (unif 2 3).Colorable 2 ∧ ¬ (unif 2 3).Colorable 1 ∧
      HasCooperativePainting (fun _ : Fin 3 ↦ unif 2 3) Set.univ 2 ∧
      ¬ HasCooperativePainting (fun _ : Fin 3 ↦ unif 2 3) Set.univ 1 := by
  have hcol2 : (unif 2 3).Colorable 2 := by
    rw [colorable_iff, unif_ground]
    refine ⟨![({0, 1} : Set (Fin 3)), {2}], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, unif_indep_iff]
        rw [encard_pair (by decide : (0 : Fin 3) ≠ 1)]; exact le_rfl
      · simp [unif_indep_iff]
    · ext x; simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]; fin_cases x <;> simp
  have hnot1 : ¬ (unif 2 3).Colorable 1 := by
    rw [colorable_one_iff, unif_ground, unif_indep_iff, encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num
  refine ⟨hcol2, hnot1,
    by simpa using hcol2.hasCooperativePainting_const (by omega : 0 < 2) (by omega : 2 ≤ 3), ?_⟩
  rw [hasCooperativePainting_one_iff (by omega)]; intro h; have hind := h 0
  rw [unif_indep_iff, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hind
  norm_num at hind

end ConjectureAndWitnesses
end Matroid
