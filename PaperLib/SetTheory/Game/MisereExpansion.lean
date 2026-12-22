module

public import PaperLib.SetTheory.Game.MisereUniverse

import Mathlib.Tactic.Linarith

/-!
# $\mathcal{U}$-Expansions and Additive Congruence in Misère Game Theory

This module formalizes A. N. Siegel's theory of $\mathcal{U}$-expansions ($\hat{\mathcal{U}}$) and
local reduction predicates for augmented short game forms (`SetTheory.AugGame`) modulo a misère
universe `SetTheory.MisereUniverse`:

1. **Local reduction predicates (`IsLeftReversible`, `IsRightReversible`,
   `IsLeftDominated`, `IsRightDominated`, `HasUnnecessaryLeftTomb`,
   `HasUnnecessaryRightTomb`)**: $\mathcal{U}$-reversibility, $\mathcal{U}$-domination,
   and unnecessary Left/Right tombstones, together with conjugation symmetries and
   tombstone/option independence of Left/Right $\mathcal{U}$-strength (`isLeftStrong_mk_iff`,
   `isRightStrong_mk_iff`).
2. **$\mathcal{U}$-expansions (`AugGame.HasExpansion`, $\hat{\mathcal{U}}$)**: augmented
   forms whose subpositions are $\equiv_{\mathcal{U}}$-equivalent to elements of
   $\mathcal{U}$ and whose end-like subpositions admit plain end bounds in $\mathcal{U}$.
   Includes closure under conjugation and addition (`HasExpansion.conj`,
   `HasExpansion.add`), pomonoid monotonicity (`hasExpansion_add_le_add`), and additive
   congruence (`hasExpansion_add_congr`, Siegel [2024, Theorem 5.23]).

## Main declarations

- `SetTheory.AugGame.IsLeftReversible`, `SetTheory.AugGame.IsRightReversible`:
  $\mathcal{U}$-reversibility.
- `SetTheory.AugGame.IsLeftDominated`, `SetTheory.AugGame.IsRightDominated`:
  $\mathcal{U}$-domination.
- `SetTheory.AugGame.HasUnnecessaryLeftTomb`, `SetTheory.AugGame.HasUnnecessaryRightTomb`:
  redundancy of Left and Right tombstones.
- `SetTheory.AugGame.HasExpansion`, `SetTheory.AugGame.HasExpansion.add`: membership and
  additive closure of $\hat{\mathcal{U}}$.
- `SetTheory.AugGame.hasExpansion_add_le_add`, `SetTheory.AugGame.hasExpansion_add_congr`:
  pomonoid monotonicity and additive congruence on $\hat{\mathcal{U}}$.

## References

* Alfie Davies, Vishal Yadav, *Invertibility in the Misère Multiverse*, arXiv:2410.06924 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace SetTheory

namespace AugGame

/-! ### 1. Reversibility, Domination, and Unnecessary Tombstones -/

private theorem outcome_le_iff {G H : AugGame} :
    G.outcome ≤ H.outcome ↔ (G.winsLeft → H.winsLeft) ∧ (H.winsRight → G.winsRight) := by
  rw [outcome_le_outcome_iff, outcomeL_le_outcomeL_iff, outcomeR_le_outcomeR_iff]

theorem isLeftEndLike_iff_empty_or_tomb (G : AugGame) :
    G.IsLeftEndLike ↔ G.leftOpts = ∅ ∨ G.hasLeftTomb = true := by
  rw [← mk_eta G, isLeftEndLike_mk, leftOpts_mk, hasLeftTomb_mk]

theorem isRightEndLike_iff_empty_or_tomb (G : AugGame) :
    G.IsRightEndLike ↔ G.rightOpts = ∅ ∨ G.hasRightTomb = true := by
  rw [← mk_eta G, isRightEndLike_mk, rightOpts_mk, hasRightTomb_mk]

theorem leftOpts_eq_empty_of_mem_and_isLeftEndLike {U : MisereUniverse}
    {X : AugGame} (hXU : X ∈ U) (hXL : X.IsLeftEndLike) : X.leftOpts = ∅ := by
  have hp := isPlain_iff.mp (U.plain_mem hXU)
  rw [← mk_eta X, hp.1, isLeftEndLike_mk, Bool.false_eq_true, or_false] at hXL
  exact hXL

theorem rightOpts_eq_empty_of_mem_and_isRightEndLike {U : MisereUniverse}
    {X : AugGame} (hXU : X ∈ U) (hXR : X.IsRightEndLike) : X.rightOpts = ∅ := by
  have hp := isPlain_iff.mp (U.plain_mem hXU)
  rw [← mk_eta X, hp.2.1, isRightEndLike_mk, Bool.false_eq_true, or_false] at hXR
  exact hXR

/-- A Left option `x ∈ G.leftOpts` is `U`-reversible if some Right option `xR ∈ x.rightOpts`
satisfies `G ≥[U] xR`. -/
@[expose] def IsLeftReversible (U : MisereUniverse) (G x : AugGame) : Prop :=
  x ∈ G.leftOpts ∧ ∃ xR ∈ x.rightOpts, MisereLE U G xR

/-- A Right option `y ∈ G.rightOpts` is `U`-reversible if some Left option `yL ∈ y.leftOpts`
satisfies `yL ≥[U] G`. -/
@[expose] def IsRightReversible (U : MisereUniverse) (G y : AugGame) : Prop :=
  y ∈ G.rightOpts ∧ ∃ yL ∈ y.leftOpts, MisereLE U yL G

/-- A Left option `x ∈ G.leftOpts` is `U`-dominated if some distinct `x' ∈ G.leftOpts`
satisfies `x' ≥[U] x`. -/
@[expose] def IsLeftDominated (U : MisereUniverse) (G x : AugGame) : Prop :=
  x ∈ G.leftOpts ∧ ∃ x' ∈ G.leftOpts, x' ≠ x ∧ MisereLE U x' x

/-- A Right option `y ∈ G.rightOpts` is `U`-dominated if some distinct `y' ∈ G.rightOpts`
satisfies `y ≥[U] y'`. -/
@[expose] def IsRightDominated (U : MisereUniverse) (G y : AugGame) : Prop :=
  y ∈ G.rightOpts ∧ ∃ y' ∈ G.rightOpts, y' ≠ y ∧ MisereLE U y y'

/-- The Left tombstone of `G` is unnecessary modulo `U` if `G.hasLeftTomb = true` and
removing it already yields a Left `U`-strong form. -/
@[expose] def HasUnnecessaryLeftTomb (U : MisereUniverse) (G : AugGame) : Prop :=
  G.hasLeftTomb = true ∧ IsLeftStrong U (mk G.leftOpts G.rightOpts false G.hasRightTomb)

/-- The Right tombstone of `G` is unnecessary modulo `U` if `G.hasRightTomb = true` and
removing it already yields a Right `U`-strong form. -/
@[expose] def HasUnnecessaryRightTomb (U : MisereUniverse) (G : AugGame) : Prop :=
  G.hasRightTomb = true ∧ IsRightStrong U (mk G.leftOpts G.rightOpts G.hasLeftTomb false)

@[simp] theorem not_hasUnnecessaryLeftTomb_zero (U : MisereUniverse) :
    ¬ HasUnnecessaryLeftTomb U 0 := by
  simp [HasUnnecessaryLeftTomb]

@[simp] theorem not_hasUnnecessaryRightTomb_zero (U : MisereUniverse) :
    ¬ HasUnnecessaryRightTomb U 0 := by
  simp [HasUnnecessaryRightTomb]

theorem isRightReversible_conj_iff {U : MisereUniverse} {G x : AugGame} :
    IsRightReversible U (conj G) (conj x) ↔ IsLeftReversible U G x := by
  simp only [IsRightReversible, IsLeftReversible, rightOpts_conj, leftOpts_conj,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨x', hx', hxx'⟩, ⟨z, ⟨w, hw, hwz⟩, hle⟩⟩
    have hxEq : x' = x := by
      have := congrArg conj hxx'
      simpa [conj_conj] using this
    subst hxEq; subst hwz
    exact ⟨hx', w, hw, (misereLE_conj_iff U.conjClosed).mp hle⟩
  · rintro ⟨hx, w, hw, hle⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨conj w, ⟨w, hw, rfl⟩, (misereLE_conj_iff U.conjClosed).mpr hle⟩⟩

theorem isLeftReversible_conj_iff {U : MisereUniverse} {G y : AugGame} :
    IsLeftReversible U (conj G) (conj y) ↔ IsRightReversible U G y := by
  rw [← conj_conj G, ← conj_conj y, isRightReversible_conj_iff, conj_conj, conj_conj]

theorem isRightDominated_conj_iff {U : MisereUniverse} {G x : AugGame} :
    IsRightDominated U (conj G) (conj x) ↔ IsLeftDominated U G x := by
  simp only [IsRightDominated, IsLeftDominated, rightOpts_conj, Finset.mem_image]
  constructor
  · rintro ⟨⟨x', hx', hxx'⟩, ⟨z, ⟨w, hw, hwz⟩, hne, hle⟩⟩
    have hxEq : x' = x := by
      have := congrArg conj hxx'
      simpa [conj_conj] using this
    subst hxEq; subst hwz
    refine ⟨hx', w, hw, fun hwx ↦ hne (congrArg conj hwx), ?_⟩
    exact (misereLE_conj_iff U.conjClosed).mp hle
  · rintro ⟨hx, w, hw, hne, hle⟩
    refine ⟨⟨x, hx, rfl⟩, ⟨conj w, ⟨w, hw, rfl⟩, fun hcw ↦ hne ?_, ?_⟩⟩
    · have := congrArg conj hcw; simpa [conj_conj] using this
    · exact (misereLE_conj_iff U.conjClosed).mpr hle

theorem isLeftDominated_conj_iff {U : MisereUniverse} {G y : AugGame} :
    IsLeftDominated U (conj G) (conj y) ↔ IsRightDominated U G y := by
  rw [← conj_conj G, ← conj_conj y, isRightDominated_conj_iff, conj_conj, conj_conj]

theorem isLeftStrong_conj_iff {A : Set AugGame} (hConj : IsConjClosedSet A) {G : AugGame} :
    IsLeftStrong A (conj G) ↔ IsRightStrong A G := by
  rw [← conj_conj G, isRightStrong_conj_iff hConj, conj_conj]

theorem hasUnnecessaryRightTomb_conj_iff {U : MisereUniverse} {G : AugGame} :
    HasUnnecessaryRightTomb U (conj G) ↔ HasUnnecessaryLeftTomb U G := by
  simp only [HasUnnecessaryRightTomb, HasUnnecessaryLeftTomb, hasRightTomb_conj,
    leftOpts_conj, rightOpts_conj, hasLeftTomb_conj]
  have hmk : mk (G.rightOpts.image conj) (G.leftOpts.image conj) G.hasRightTomb false =
      conj (mk G.leftOpts G.rightOpts false G.hasRightTomb) := by
    rw [conj_mk]
  rw [hmk, isRightStrong_conj_iff U.conjClosed]

theorem hasUnnecessaryLeftTomb_conj_iff {U : MisereUniverse} {G : AugGame} :
    HasUnnecessaryLeftTomb U (conj G) ↔ HasUnnecessaryRightTomb U G := by
  rw [← conj_conj G, hasUnnecessaryRightTomb_conj_iff, conj_conj]

theorem isLeftStrong_of_isLeftEndLike {A : Set AugGame} {G : AugGame}
    (hG : G.IsLeftEndLike) : IsLeftStrong A G := by
  intro X _ hXL
  rw [winsLeft_iff]
  exact Or.inl (isLeftEndLike_add.mpr ⟨hG, hXL⟩)

theorem isRightStrong_of_isRightEndLike {A : Set AugGame} {G : AugGame}
    (hG : G.IsRightEndLike) : IsRightStrong A G := by
  intro X _ hXR
  rw [winsRight_iff]
  exact Or.inl (isRightEndLike_add.mpr ⟨hG, hXR⟩)

/-- Over any misère universe `U`, `IsLeftStrong U (mk L R tL tR)` depends only on `L` and
`tL`. -/
theorem isLeftStrong_mk_iff {U : MisereUniverse} {L R₁ R₂ : Finset AugGame}
    {tL tR₁ tR₂ : Bool} :
    IsLeftStrong U (mk L R₁ tL tR₁) ↔ IsLeftStrong U (mk L R₂ tL tR₂) := by
  constructor
  · intro h X hXU hXL
    have hX0 := leftOpts_eq_empty_of_mem_and_isLeftEndLike hXU hXL
    have hw := h X hXU hXL
    rw [winsLeft_iff, isLeftEndLike_add, isLeftEndLike_mk, leftOpts_add, leftOpts_mk, hX0,
      Finset.image_empty, Finset.union_empty] at hw ⊢
    exact hw
  · intro h X hXU hXL
    have hX0 := leftOpts_eq_empty_of_mem_and_isLeftEndLike hXU hXL
    have hw := h X hXU hXL
    rw [winsLeft_iff, isLeftEndLike_add, isLeftEndLike_mk, leftOpts_add, leftOpts_mk, hX0,
      Finset.image_empty, Finset.union_empty] at hw ⊢
    exact hw

/-- Over any misère universe `U`, `IsRightStrong U (mk L R tL tR)` depends only on `R` and
`tR`. -/
theorem isRightStrong_mk_iff {U : MisereUniverse} {L₁ L₂ R : Finset AugGame}
    {tL₁ tL₂ tR : Bool} :
    IsRightStrong U (mk L₁ R tL₁ tR) ↔ IsRightStrong U (mk L₂ R tL₂ tR) := by
  rw [← isLeftStrong_conj_iff U.conjClosed, ← isLeftStrong_conj_iff U.conjClosed,
    conj_mk, conj_mk]
  exact isLeftStrong_mk_iff

/-! ### 2. $\mathcal{U}$-Expansions ($\hat{\mathcal{U}}$), Pomonoid Monotonicity, and Congruence -/

/-- An augmented form `G` has a `U`-expansion (`G ∈ \hat{\mathcal{U}}`) if `G` is
`≡[U]`-equivalent to an element of `U`, any Left/Right end-like behavior of `G` is witnessed
by a plain Left/Right end bound in `U`, and every ordinary option of `G` recursively has a
`U`-expansion. -/
def HasExpansion (U : MisereUniverse) : AugGame → Prop
  | G =>
      (∃ G' ∈ U, MisereEquiv U G G') ∧
      (G.IsLeftEndLike → ∃ E ∈ U, E.leftOpts = ∅ ∧ MisereLE U G E) ∧
      (G.IsRightEndLike → ∃ E ∈ U, E.rightOpts = ∅ ∧ MisereLE U E G) ∧
      (∀ x ∈ G.leftOpts, HasExpansion U x) ∧
      (∀ y ∈ G.rightOpts, HasExpansion U y)
termination_by G => G.formalBirthday
decreasing_by
  all_goals
    first
    | exact formalBirthday_lt_of_mem_left ‹_›
    | exact formalBirthday_lt_of_mem_right ‹_›

theorem hasExpansion_iff {U : MisereUniverse} {G : AugGame} :
    HasExpansion U G ↔
      (∃ G' ∈ U, MisereEquiv U G G') ∧
      (G.IsLeftEndLike → ∃ E ∈ U, E.leftOpts = ∅ ∧ MisereLE U G E) ∧
      (G.IsRightEndLike → ∃ E ∈ U, E.rightOpts = ∅ ∧ MisereLE U E G) ∧
      (∀ x ∈ G.leftOpts, HasExpansion U x) ∧
      (∀ y ∈ G.rightOpts, HasExpansion U y) := by
  rw [HasExpansion]

theorem equiv_mem_of_hasExpansion {U : MisereUniverse} {G : AugGame}
    (hG : HasExpansion U G) : ∃ G' ∈ U, MisereEquiv U G G' :=
  (hasExpansion_iff.mp hG).1

@[simp] theorem hasExpansion_zero (U : MisereUniverse) : HasExpansion U 0 := by
  rw [hasExpansion_iff]
  refine ⟨⟨0, U.zero_mem, misereEquiv_refl _ _⟩,
    fun _ ↦ ⟨0, U.zero_mem, leftOpts_zero, misereLE_refl _ _⟩,
    fun _ ↦ ⟨0, U.zero_mem, rightOpts_zero, misereLE_refl _ _⟩, ?_, ?_⟩ <;> simp

theorem hasExpansion_of_mem {U : MisereUniverse} {G : AugGame} (hG : G ∈ U) :
    HasExpansion U G := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    rw [hasExpansion_iff]
    refine ⟨⟨G, hG, misereEquiv_refl _ _⟩,
      fun hL ↦ ⟨G, hG, leftOpts_eq_empty_of_mem_and_isLeftEndLike hG hL,
        misereLE_refl _ _⟩,
      fun hR ↦ ⟨G, hG, rightOpts_eq_empty_of_mem_and_isRightEndLike hG hR,
        misereLE_refl _ _⟩,
      fun x hx ↦ ihL x hx (U.leftOpts_mem hG hx),
      fun y hy ↦ ihR y hy (U.rightOpts_mem hG hy)⟩

theorem hasExpansion_of_mem_left {U : MisereUniverse} {G : AugGame}
    (hG : HasExpansion U G) {x : AugGame} (hx : x ∈ G.leftOpts) : HasExpansion U x :=
  (hasExpansion_iff.mp hG).2.2.2.1 x hx

theorem hasExpansion_of_mem_right {U : MisereUniverse} {G : AugGame}
    (hG : HasExpansion U G) {y : AugGame} (hy : y ∈ G.rightOpts) : HasExpansion U y :=
  (hasExpansion_iff.mp hG).2.2.2.2 y hy

theorem HasExpansion.conj {U : MisereUniverse} {G : AugGame} (hG : HasExpansion U G) :
    HasExpansion U (AugGame.conj G) := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    rw [hasExpansion_iff] at hG ⊢
    rcases hG with ⟨⟨G', hG', heq⟩, hEL, hER, hL, hR⟩
    refine ⟨⟨AugGame.conj G', U.conj_mem hG',
        (misereEquiv_conj_iff U.conjClosed).mpr heq⟩, ?_, ?_, ?_, ?_⟩
    · intro hcL
      obtain ⟨E, hEU, hE0, hle⟩ := hER (isLeftEndLike_conj.mp hcL)
      refine ⟨AugGame.conj E, U.conj_mem hEU, ?_,
        (misereLE_conj_iff U.conjClosed).mpr hle⟩
      rw [leftOpts_conj, Finset.image_eq_empty]; exact hE0
    · intro hcR
      obtain ⟨E, hEU, hE0, hle⟩ := hEL (isRightEndLike_conj.mp hcR)
      refine ⟨AugGame.conj E, U.conj_mem hEU, ?_,
        (misereLE_conj_iff U.conjClosed).mpr hle⟩
      rw [rightOpts_conj, Finset.image_eq_empty]; exact hE0
    · intro x hx
      rw [leftOpts_conj, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ihR y hy (hR y hy)
    · intro y hy
      rw [rightOpts_conj, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ihL x hx (hL x hx)

private theorem hasExpansion_add_ge_mem_aux {U : MisereUniverse} :
    ∀ (M : ℕ) (G H : AugGame),
      G.formalBirthday + H.formalBirthday ≤ M →
      HasExpansion U G → HasExpansion U H →
      (∀ G' ∈ U, ∀ H' ∈ U, MisereLE U G G' → MisereLE U H H' →
        MisereLE U (G + H) (G' + H')) ∧
      (∀ G' ∈ U, ∀ H' ∈ U, MisereLE U G' G → MisereLE U H' H →
        MisereLE U (G' + H') (G + H)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ihM =>
    intro G H hM hG hH
    have hGe : ∀ (K : ℕ) (A B A' B' : AugGame),
        A.formalBirthday + B.formalBirthday ≤ M →
        A'.formalBirthday + B'.formalBirthday ≤ K →
        HasExpansion U A → HasExpansion U B → A' ∈ U → B' ∈ U →
        MisereLE U A A' → MisereLE U B B' → MisereLE U (A + B) (A' + B') := by
      intro K
      induction K using Nat.strong_induction_on with
      | ind K ihK =>
        intro A B A' B' hAB hA'B' hA hB hA'U hB'U hAA' hBB'
        refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
        · intro u hu
          rw [rightOpts_add, Finset.mem_union] at hu
          rcases hu with hu | hu
          · obtain ⟨aR, haR, rfl⟩ := Finset.mem_image.mp hu
            have hbaR := formalBirthday_lt_of_mem_right haR
            have haRExp := hasExpansion_of_mem_right hA haR
            rcases (misereLE_iff.mp hAA').1 aR haR with
              ⟨a'R, ha'R, hle⟩ | ⟨aRL, haRL, hle⟩
            · left
              refine ⟨a'R + B', ?_, (ihM (aR.formalBirthday + B.formalBirthday) (by omega)
                aR B (le_refl _) haRExp hB).1 a'R (U.rightOpts_mem hA'U ha'R) B' hB'U hle
                hBB'⟩
              rw [rightOpts_add]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + B') ha'R)
            · right
              have hbaRL := formalBirthday_lt_of_mem_left haRL
              have haRLExp := hasExpansion_of_mem_left haRExp haRL
              refine ⟨aRL + B, ?_, (ihM (aRL.formalBirthday + B.formalBirthday) (by omega)
                aRL B (le_refl _) haRLExp hB).1 A' hA'U B' hB'U hle hBB'⟩
              rw [leftOpts_add]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + B) haRL)
          · obtain ⟨bR, hbR, rfl⟩ := Finset.mem_image.mp hu
            have hbbR := formalBirthday_lt_of_mem_right hbR
            have hbRExp := hasExpansion_of_mem_right hB hbR
            rcases (misereLE_iff.mp hBB').1 bR hbR with
              ⟨b'R, hb'R, hle⟩ | ⟨bRL, hbRL, hle⟩
            · left
              refine ⟨A' + b'R, ?_, (ihM (A.formalBirthday + bR.formalBirthday) (by omega)
                A bR (le_refl _) hA hbRExp).1 A' hA'U b'R (U.rightOpts_mem hB'U hb'R) hAA'
                hle⟩
              rw [rightOpts_add]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem (A' + ·) hb'R)
            · right
              have hbbRL := formalBirthday_lt_of_mem_left hbRL
              have hbRLExp := hasExpansion_of_mem_left hbRExp hbRL
              refine ⟨A + bRL, ?_, (ihM (A.formalBirthday + bRL.formalBirthday) (by omega)
                A bRL (le_refl _) hA hbRLExp).1 A' hA'U B' hB'U hAA' hle⟩
              rw [leftOpts_add]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem (A + ·) hbRL)
        · intro v hv
          rw [leftOpts_add, Finset.mem_union] at hv
          rcases hv with hv | hv
          · obtain ⟨a'L, ha'L, rfl⟩ := Finset.mem_image.mp hv
            have hba'L := formalBirthday_lt_of_mem_left ha'L
            have ha'LU := U.leftOpts_mem hA'U ha'L
            rcases (misereLE_iff.mp hAA').2.1 a'L ha'L with
              ⟨aL, haL, hle⟩ | ⟨a'LR, ha'LR, hle⟩
            · left
              have hbaL := formalBirthday_lt_of_mem_left haL
              refine ⟨aL + B, ?_, (ihM (aL.formalBirthday + B.formalBirthday) (by omega)
                aL B (le_refl _) (hasExpansion_of_mem_left hA haL) hB).1
                a'L ha'LU B' hB'U hle hBB'⟩
              rw [leftOpts_add]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + B) haL)
            · right
              have hba'LR := formalBirthday_lt_of_mem_right ha'LR
              refine ⟨a'LR + B', ?_, ihK (a'LR.formalBirthday + B'.formalBirthday)
                (by omega) A B a'LR B' hAB (le_refl _) hA hB
                (U.rightOpts_mem ha'LU ha'LR) hB'U hle hBB'⟩
              rw [rightOpts_add]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + B') ha'LR)
          · obtain ⟨b'L, hb'L, rfl⟩ := Finset.mem_image.mp hv
            have hbb'L := formalBirthday_lt_of_mem_left hb'L
            have hb'LU := U.leftOpts_mem hB'U hb'L
            rcases (misereLE_iff.mp hBB').2.1 b'L hb'L with
              ⟨bL, hbL, hle⟩ | ⟨b'LR, hb'LR, hle⟩
            · left
              have hbbL := formalBirthday_lt_of_mem_left hbL
              refine ⟨A + bL, ?_, (ihM (A.formalBirthday + bL.formalBirthday) (by omega)
                A bL (le_refl _) hA (hasExpansion_of_mem_left hB hbL)).1
                A' hA'U b'L hb'LU hAA' hle⟩
              rw [leftOpts_add]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem (A + ·) hbL)
            · right
              have hbb'LR := formalBirthday_lt_of_mem_right hb'LR
              refine ⟨A' + b'LR, ?_, ihK (A'.formalBirthday + b'LR.formalBirthday)
                (by omega) A B A' b'LR hAB (le_refl _) hA hB hA'U
                (U.rightOpts_mem hb'LU hb'LR) hAA' hle⟩
              rw [rightOpts_add]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem (A' + ·) hb'LR)
        · intro hEnd X hXU hXL
          rw [isLeftEndLike_add] at hEnd
          have hA'0 := leftOpts_eq_empty_of_mem_and_isLeftEndLike hA'U hEnd.1
          have hB'0 := leftOpts_eq_empty_of_mem_and_isLeftEndLike hB'U hEnd.2
          have hX0 := leftOpts_eq_empty_of_mem_and_isLeftEndLike hXU hXL
          by_cases hABEnd : (A + B).IsLeftEndLike
          · rw [winsLeft_iff]
            exact Or.inl (isLeftEndLike_add.mpr ⟨hABEnd, hXL⟩)
          · rw [isLeftEndLike_add, not_and_or] at hABEnd
            rcases hABEnd with hnotA | hnotB
            · have hSLA : IsLeftStrong U A := isLeftStrong_of_misereLE hAA' hEnd.1
              have hB'X : B' + X ∈ U := U.add_mem hB'U hXU
              have hB'XL : (B' + X).IsLeftEndLike := isLeftEndLike_add.mpr ⟨hEnd.2, hXL⟩
              have hw := hSLA (B' + X) hB'X hB'XL
              rw [winsLeft_iff] at hw
              rcases hw with hEndAB'X | ⟨u, hu, hnotR⟩
              · exact absurd (isLeftEndLike_add.mp hEndAB'X).1 hnotA
              · rw [leftOpts_add, leftOpts_add, hB'0, hX0] at hu
                simp only [Finset.image_empty, Finset.union_empty] at hu
                obtain ⟨aL, haL, rfl⟩ := Finset.mem_image.mp hu
                have hbaL := formalBirthday_lt_of_mem_left haL
                have haLExp := hasExpansion_of_mem_left hA haL
                obtain ⟨aL₁, haL₁U, haL₁eq⟩ := equiv_mem_of_hasExpansion haLExp
                have hle1 : MisereLE U (aL + B) (aL₁ + B') :=
                  (ihM (aL.formalBirthday + B.formalBirthday) (by omega)
                    aL B (le_refl _) haLExp hB).1 aL₁ haL₁U B' hB'U haL₁eq.1 hBB'
                have hle2 : MisereLE U (aL₁ + B') (aL + B') :=
                  misereLE_add_right U.additive hB'U haL₁eq.2
                have hle : MisereLE U (aL + B) (aL + B') := misereLE_trans hle1 hle2
                rw [← add_assoc] at hnotR
                have hnotR' : ¬ (aL + B + X).winsRight :=
                  fun hr ↦ hnotR ((outcome_le_iff.mp (hle X hXU)).2 hr)
                rw [winsLeft_iff]
                right
                refine ⟨aL + B + X, ?_, hnotR'⟩
                rw [leftOpts_add]
                apply Finset.mem_union_left
                rw [leftOpts_add]
                exact Finset.mem_image_of_mem (· + X)
                  (Finset.mem_union_left _ (Finset.mem_image_of_mem (· + B) haL))
            · have hSLB : IsLeftStrong U B := isLeftStrong_of_misereLE hBB' hEnd.2
              have hA'X : A' + X ∈ U := U.add_mem hA'U hXU
              have hA'XL : (A' + X).IsLeftEndLike := isLeftEndLike_add.mpr ⟨hEnd.1, hXL⟩
              have hw := hSLB (A' + X) hA'X hA'XL
              rw [winsLeft_iff] at hw
              rcases hw with hEndBA'X | ⟨u, hu, hnotR⟩
              · exact absurd (isLeftEndLike_add.mp hEndBA'X).1 hnotB
              · rw [leftOpts_add, leftOpts_add, hA'0, hX0] at hu
                simp only [Finset.image_empty, Finset.union_empty] at hu
                obtain ⟨bL, hbL, rfl⟩ := Finset.mem_image.mp hu
                have hbbL := formalBirthday_lt_of_mem_left hbL
                have hbLExp := hasExpansion_of_mem_left hB hbL
                obtain ⟨bL₁, hbL₁U, hbL₁eq⟩ := equiv_mem_of_hasExpansion hbLExp
                have hle1 : MisereLE U (A + bL) (A' + bL₁) :=
                  (ihM (A.formalBirthday + bL.formalBirthday) (by omega)
                    A bL (le_refl _) hA hbLExp).1 A' hA'U bL₁ hbL₁U hAA' hbL₁eq.1
                have hle2 : MisereLE U (A' + bL₁) (A' + bL) :=
                  misereLE_add_left U.additive hA'U hbL₁eq.2
                have hle : MisereLE U (A + bL) (A' + bL) := misereLE_trans hle1 hle2
                have hnotR₁ : ¬ (A' + bL + X).winsRight := by
                  rwa [add_comm A' bL, add_assoc]
                have hnotR' : ¬ (A + bL + X).winsRight :=
                  fun hr ↦ hnotR₁ ((outcome_le_iff.mp (hle X hXU)).2 hr)
                rw [winsLeft_iff]
                right
                refine ⟨A + bL + X, ?_, hnotR'⟩
                rw [leftOpts_add]
                apply Finset.mem_union_left
                rw [leftOpts_add]
                exact Finset.mem_image_of_mem (· + X)
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem (A + ·) hbL))
        · intro hABEnd
          rw [isRightEndLike_add] at hABEnd
          obtain ⟨E₁, hE₁U, hE₁0, hE₁A⟩ := (hasExpansion_iff.mp hA).2.2.1 hABEnd.1
          obtain ⟨E₂, hE₂U, hE₂0, hE₂B⟩ := (hasExpansion_iff.mp hB).2.2.1 hABEnd.2
          have hE₁A' : MisereLE U E₁ A' := misereLE_trans hE₁A hAA'
          have hE₂B' : MisereLE U E₂ B' := misereLE_trans hE₂B hBB'
          have hle : MisereLE U (E₁ + E₂) (A' + B') :=
            misereLE_add U.additive hE₂U hA'U hE₁A' hE₂B'
          have hEndE : (E₁ + E₂).IsRightEndLike := by
            rw [isRightEndLike_add, isRightEndLike_iff_empty_or_tomb,
              isRightEndLike_iff_empty_or_tomb]
            exact ⟨Or.inl hE₁0, Or.inl hE₂0⟩
          exact isRightStrong_of_misereLE hle hEndE
    refine ⟨fun G' hG'U H' hH'U hGG' hHH' ↦
      hGe (G'.formalBirthday + H'.formalBirthday) G H G' H' hM (le_refl _) hG hH hG'U hH'U
        hGG' hHH',
      fun G' hG'U H' hH'U hG'G hH'H ↦ ?_⟩
    rw [← misereLE_conj_iff U.conjClosed, conj_add, conj_add]
    exact hGe ((AugGame.conj G').formalBirthday + (AugGame.conj H').formalBirthday)
      (AugGame.conj G) (AugGame.conj H) (AugGame.conj G') (AugGame.conj H')
      (by simpa using hM) (le_refl _) hG.conj hH.conj
      (U.conj_mem hG'U) (U.conj_mem hH'U)
      ((misereLE_conj_iff U.conjClosed).mpr hG'G)
      ((misereLE_conj_iff U.conjClosed).mpr hH'H)

/-- $\hat{\mathcal{U}}$ is closed under disjunctive sum `+`. -/
theorem HasExpansion.add {U : MisereUniverse} {G H : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) : HasExpansion U (G + H) := by
  have hAux : ∀ (N : ℕ) (A B : AugGame),
      A.formalBirthday + B.formalBirthday ≤ N →
      HasExpansion U A → HasExpansion U B → HasExpansion U (A + B) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro A B hN hA hB
      rw [hasExpansion_iff]
      obtain ⟨A', hA'U, heqA⟩ := equiv_mem_of_hasExpansion hA
      obtain ⟨B', hB'U, heqB⟩ := equiv_mem_of_hasExpansion hB
      have hPair := hasExpansion_add_ge_mem_aux (A.formalBirthday + B.formalBirthday) A B
        (le_refl _) hA hB
      refine ⟨⟨A' + B', U.add_mem hA'U hB'U,
        ⟨hPair.1 A' hA'U B' hB'U heqA.1 heqB.1,
          hPair.2 A' hA'U B' hB'U heqA.2 heqB.2⟩⟩, ?_, ?_, ?_, ?_⟩
      · intro hEnd
        rw [isLeftEndLike_add] at hEnd
        obtain ⟨E₁, hE₁U, hE₁0, hAE₁⟩ := (hasExpansion_iff.mp hA).2.1 hEnd.1
        obtain ⟨E₂, hE₂U, hE₂0, hBE₂⟩ := (hasExpansion_iff.mp hB).2.1 hEnd.2
        refine ⟨E₁ + E₂, U.add_mem hE₁U hE₂U, ?_, hPair.1 E₁ hE₁U E₂ hE₂U hAE₁ hBE₂⟩
        rw [leftOpts_add, hE₁0, hE₂0]; simp
      · intro hEnd
        rw [isRightEndLike_add] at hEnd
        obtain ⟨E₁, hE₁U, hE₁0, hE₁A⟩ := (hasExpansion_iff.mp hA).2.2.1 hEnd.1
        obtain ⟨E₂, hE₂U, hE₂0, hE₂B⟩ := (hasExpansion_iff.mp hB).2.2.1 hEnd.2
        refine ⟨E₁ + E₂, U.add_mem hE₁U hE₂U, ?_, hPair.2 E₁ hE₁U E₂ hE₂U hE₁A hE₂B⟩
        rw [rightOpts_add, hE₁0, hE₂0]; simp
      · intro x hx
        rw [leftOpts_add, Finset.mem_union] at hx
        rcases hx with hx | hx
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          have := formalBirthday_lt_of_mem_left ha
          exact ih (a.formalBirthday + B.formalBirthday) (by omega) a B (le_refl _)
            (hasExpansion_of_mem_left hA ha) hB
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
          have := formalBirthday_lt_of_mem_left hb
          exact ih (A.formalBirthday + b.formalBirthday) (by omega) A b (le_refl _)
            hA (hasExpansion_of_mem_left hB hb)
      · intro y hy
        rw [rightOpts_add, Finset.mem_union] at hy
        rcases hy with hy | hy
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          have := formalBirthday_lt_of_mem_right ha
          exact ih (a.formalBirthday + B.formalBirthday) (by omega) a B (le_refl _)
            (hasExpansion_of_mem_right hA ha) hB
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
          have := formalBirthday_lt_of_mem_right hb
          exact ih (A.formalBirthday + b.formalBirthday) (by omega) A b (le_refl _)
            hA (hasExpansion_of_mem_right hB hb)
  exact hAux (G.formalBirthday + H.formalBirthday) G H (le_refl _) hG hH

/-- **Pomonoid monotonicity on $\hat{\mathcal{U}}$**: if `G, H, J` have `U`-expansions and
`G ≥[U] H`, then `G + J ≥[U] H + J`. -/
theorem hasExpansion_add_le_add {U : MisereUniverse} {G H J : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) (hJ : HasExpansion U J)
    (hle : MisereLE U G H) : MisereLE U (G + J) (H + J) := by
  obtain ⟨G', hG'U, heqG⟩ := equiv_mem_of_hasExpansion hG
  obtain ⟨H', hH'U, heqH⟩ := equiv_mem_of_hasExpansion hH
  obtain ⟨J', hJ'U, heqJ⟩ := equiv_mem_of_hasExpansion hJ
  have hPairG := hasExpansion_add_ge_mem_aux (G.formalBirthday + J.formalBirthday) G J
    (le_refl _) hG hJ
  have hPairH := hasExpansion_add_ge_mem_aux (H.formalBirthday + J.formalBirthday) H J
    (le_refl _) hH hJ
  have hGJ : MisereLE U (G + J) (G' + J') :=
    hPairG.1 G' hG'U J' hJ'U heqG.1 heqJ.1
  have hHJ : MisereLE U (H' + J') (H + J) :=
    hPairH.2 H' hH'U J' hJ'U heqH.2 heqJ.2
  have hG'H' : MisereLE U G' H' :=
    misereLE_trans heqG.2 (misereLE_trans hle heqH.1)
  exact misereLE_trans hGJ (misereLE_trans (misereLE_add_right U.additive hJ'U hG'H') hHJ)

/-- **Siegel's Additive Congruence Theorem on $\hat{\mathcal{U}}$**
(Siegel [2024, Theorem 5.23]): if `G, H, J` have `U`-expansions and `G ≡[U] H`, then
`G + J ≡[U] H + J`. -/
theorem hasExpansion_add_congr {U : MisereUniverse} {G H J : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) (hJ : HasExpansion U J)
    (heq : MisereEquiv U G H) : MisereEquiv U (G + J) (H + J) :=
  ⟨hasExpansion_add_le_add hG hH hJ heq.1, hasExpansion_add_le_add hH hG hJ heq.2⟩

end AugGame

end SetTheory
