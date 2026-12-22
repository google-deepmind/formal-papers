module

public import PaperLib.SetTheory.Game.MisereForm

/-!
# Misère Universes, Modulo-$\mathcal{A}$ Equivalence, and Siegel's Comparison Theorem

This module formalizes A. N. Siegel's ambient universe framework for misère combinatorial game
theory, the modulo-$\mathcal{A}$ outcome preorder and equivalence relation on `SetTheory.AugGame`,
the structural conditions of Left/Right maintenance and Left/Right strength, and Siegel's
Comparison Theorem characterizing $G \ge_{\mathcal{U}} H$ over any misère universe $\mathcal{U}$:

1. **Misère universes (`SetTheory.MisereUniverse`)**: nonempty sets of plain short forms
   (`AugGame.IsPlain`) closed under disjunctive sum `+`, role-swapping conjugation `AugGame.conj`,
   taking Left/Right options, and dicotic game formation `AugGame.mk L R false false` for nonempty
   finite `L, R ⊆ U`. Includes canonical universes `MisereUniverse.full` ($\mathcal{M}$),
   `MisereUniverse.dicot` ($\mathcal{D}$), and `MisereUniverse.deadEnding` ($\mathcal{E}$), together
   with general `Set AugGame` closure predicates.
2. **Modulo-$\mathcal{A}$ preorder and equivalence (`SetTheory.AugGame.MisereLE`, `MisereEquiv`)**:
   $G \ge_{\mathcal{A}} H$ iff $o(G + X) \ge o(H + X)$ for every $X \in \mathcal{A}$, forming an
   additive preorder compatible with conjugation and outcome comparison.
3. **Maintenance and Left/Right strength (`IsLeftMaintained`, `IsRightMaintained`, `IsLeftStrong`,
   `IsRightStrong`)**: the local structural conditions comparing options and characterizing behavior
   on end-like games.
4. **Siegel's Comparison Theorem (`AugGame.misereLE_of_maintained_and_strong`,
   `AugGame.maintained_and_strong_of_misereLE`, `AugGame.misereLE_iff`)**: sufficiency of
   maintenance and end-like strength provisos over any hereditary $\mathcal{A} \subseteq
   \mathcal{M}_{\mathrm{aug}}$, and full equivalence over any misère universe $\mathcal{U}$ via
   dicotic Left- and Right-killer sequences and outcome separators.

## Main declarations

- `SetTheory.MisereUniverse`, `SetTheory.MisereUniverse.full`, `SetTheory.MisereUniverse.dicot`,
  `SetTheory.MisereUniverse.deadEnding`: misère universes and standard subuniverses.
- `SetTheory.AugGame.MisereLE`, `SetTheory.AugGame.MisereEquiv`: modulo-$\mathcal{A}$ preorder and
  equivalence.
- `SetTheory.AugGame.IsLeftMaintained`, `SetTheory.AugGame.IsRightMaintained`,
  `SetTheory.AugGame.IsLeftStrong`, `SetTheory.AugGame.IsRightStrong`: maintenance and Left/Right
  strength predicates.
- `SetTheory.AugGame.misereLE_of_maintained_and_strong`,
  `SetTheory.AugGame.maintained_and_strong_of_misereLE`, `SetTheory.AugGame.misereLE_iff`: Siegel's
  Comparison Theorem.

## References

* Alfie Davies, Vishal Yadav, *Invertibility in the Misère Multiverse*, arXiv:2410.06924 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace SetTheory

/-! ### 1. General Closure Predicates and Misère Universes -/

/-- A subset `A : Set AugGame` is hereditary if it is closed under taking Left and Right
ordinary options. -/
@[expose] def IsHereditarySet (A : Set AugGame) : Prop :=
  ∀ G ∈ A, ∀ G' ∈ G.leftOpts ∪ G.rightOpts, G' ∈ A

/-- A subset `A : Set AugGame` is closed under disjunctive sum `+`. -/
@[expose] def IsAdditiveSet (A : Set AugGame) : Prop :=
  ∀ G ∈ A, ∀ H ∈ A, G + H ∈ A

/-- A subset `A : Set AugGame` is closed under role-swapping conjugation `AugGame.conj`. -/
@[expose] def IsConjClosedSet (A : Set AugGame) : Prop :=
  ∀ G ∈ A, AugGame.conj G ∈ A

/-- A subset `A : Set AugGame` is closed under forming plain dicotic games `{L | R}` from
nonempty finite subsets `L, R ⊆ A`. -/
@[expose] def IsDicoticClosedSet (A : Set AugGame) : Prop :=
  ∀ L R : Finset AugGame, L.Nonempty → R.Nonempty →
    (∀ x ∈ L, x ∈ A) → (∀ y ∈ R, y ∈ A) → AugGame.mk L R false false ∈ A

/-- A misère universe `U`: a nonempty set of plain augmented game forms closed under addition,
conjugation, taking options, and dicotic game formation. -/
structure MisereUniverse where
  /-- Underlying set of game forms in the universe. -/
  carrier : Set AugGame
  /-- Every member of a misère universe is a plain (tombstone-free) game. -/
  plain_mem : ∀ ⦃G⦄, G ∈ carrier → G.IsPlain
  /-- The zero game belongs to every misère universe. -/
  zero_mem' : (0 : AugGame) ∈ carrier
  /-- Closure under disjunctive sum. -/
  add_mem' : ∀ ⦃G H⦄, G ∈ carrier → H ∈ carrier → G + H ∈ carrier
  /-- Closure under role-swapping conjugation. -/
  conj_mem' : ∀ ⦃G⦄, G ∈ carrier → AugGame.conj G ∈ carrier
  /-- Closure under Left ordinary options. -/
  leftOpts_mem' : ∀ ⦃G⦄, G ∈ carrier → ∀ x ∈ G.leftOpts, x ∈ carrier
  /-- Closure under Right ordinary options. -/
  rightOpts_mem' : ∀ ⦃G⦄, G ∈ carrier → ∀ y ∈ G.rightOpts, y ∈ carrier
  /-- Closure under forming plain dicotic games from nonempty finite subsets. -/
  dicotic_mem' : ∀ ⦃L R : Finset AugGame⦄, L.Nonempty → R.Nonempty →
    (∀ x ∈ L, x ∈ carrier) → (∀ y ∈ R, y ∈ carrier) → AugGame.mk L R false false ∈ carrier

namespace AugGame

private theorem leftOpts_eq_empty_of_birthday_zero {G : AugGame}
    (hb : G.formalBirthday = 0) : G.leftOpts = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have := formalBirthday_lt_of_mem_left hx
  omega

private theorem rightOpts_eq_empty_of_birthday_zero {G : AugGame}
    (hb : G.formalBirthday = 0) : G.rightOpts = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro hy
  have := formalBirthday_lt_of_mem_right hy
  omega

private theorem eq_zero_of_birthday_zero {G : AugGame} (h : G.formalBirthday = 0) : G = 0 := by
  have hL := leftOpts_eq_empty_of_birthday_zero h
  have hR := rightOpts_eq_empty_of_birthday_zero h
  have htL : G.hasLeftTomb = false := by
    by_cases ht : G.hasLeftTomb
    · have h1 := h; rw [← mk_eta G, formalBirthday_mk, ht] at h1; simp at h1
    · exact Bool.eq_false_iff.mpr ht
  have htR : G.hasRightTomb = false := by
    by_cases ht : G.hasRightTomb
    · have h1 := h; rw [← mk_eta G, formalBirthday_mk, ht] at h1; simp at h1
    · exact Bool.eq_false_iff.mpr ht
  ext <;> simp [hL, hR, htL, htR]

end AugGame

namespace MisereUniverse

instance instSetLike : SetLike MisereUniverse AugGame where
  coe U := U.carrier
  coe_injective U V h := by
    cases U; cases V; simp only [mk.injEq]; exact h

@[ext] theorem ext {U V : MisereUniverse} (h : ∀ G, G ∈ U ↔ G ∈ V) : U = V :=
  SetLike.ext h

theorem isPlain {U : MisereUniverse} {G : AugGame} (hG : G ∈ U) : G.IsPlain :=
  U.plain_mem hG

theorem zero_mem (U : MisereUniverse) : (0 : AugGame) ∈ U :=
  U.zero_mem'

theorem add_mem {U : MisereUniverse} {G H : AugGame} (hG : G ∈ U) (hH : H ∈ U) : G + H ∈ U :=
  U.add_mem' hG hH

theorem conj_mem {U : MisereUniverse} {G : AugGame} (hG : G ∈ U) : AugGame.conj G ∈ U :=
  U.conj_mem' hG

theorem leftOpts_mem {U : MisereUniverse} {G : AugGame} (hG : G ∈ U) {x : AugGame}
    (hx : x ∈ G.leftOpts) : x ∈ U :=
  U.leftOpts_mem' hG x hx

theorem rightOpts_mem {U : MisereUniverse} {G : AugGame} (hG : G ∈ U) {y : AugGame}
    (hy : y ∈ G.rightOpts) : y ∈ U :=
  U.rightOpts_mem' hG y hy

theorem dicotic_mem {U : MisereUniverse} {L R : Finset AugGame}
    (hL : L.Nonempty) (hR : R.Nonempty)
    (hLU : ∀ x ∈ L, x ∈ U) (hRU : ∀ y ∈ R, y ∈ U) : AugGame.mk L R false false ∈ U :=
  U.dicotic_mem' hL hR hLU hRU

theorem hereditary (U : MisereUniverse) : IsHereditarySet (U : Set AugGame) := by
  intro G hG G' hG'
  rcases Finset.mem_union.mp hG' with hL | hR
  · exact U.leftOpts_mem hG hL
  · exact U.rightOpts_mem hG hR

theorem additive (U : MisereUniverse) : IsAdditiveSet (U : Set AugGame) :=
  fun _ hG _ hH ↦ U.add_mem hG hH

theorem conjClosed (U : MisereUniverse) : IsConjClosedSet (U : Set AugGame) :=
  fun _ hG ↦ U.conj_mem hG

theorem dicoticClosed (U : MisereUniverse) : IsDicoticClosedSet (U : Set AugGame) :=
  fun _ _ hL hR hLU hRU ↦ U.dicotic_mem hL hR hLU hRU

/-- The star game `{0 | 0}` belongs to every misère universe. -/
theorem mk_zero_zero_mem (U : MisereUniverse) :
    AugGame.mk {0} {0} false false ∈ U :=
  U.dicotic_mem ⟨0, Finset.mem_singleton_self 0⟩ ⟨0, Finset.mem_singleton_self 0⟩
    (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact U.zero_mem)
    (fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact U.zero_mem)

/-- The full universe $\mathcal{M}$ of all plain augmented game forms. -/
def full : MisereUniverse where
  carrier := {G | G.IsPlain}
  plain_mem _ hG := hG
  zero_mem' := AugGame.isPlain_zero
  add_mem' _ _ hG hH := hG.add hH
  conj_mem' _ hG := hG.conj
  leftOpts_mem' _ hG x hx := (AugGame.isPlain_iff.mp hG).2.2.1 x hx
  rightOpts_mem' _ hG y hy := (AugGame.isPlain_iff.mp hG).2.2.2 y hy
  dicotic_mem' _ _ _ _ hL hR := AugGame.isPlain_mk_iff.mpr ⟨rfl, rfl, hL, hR⟩

@[simp] theorem mem_full_iff {G : AugGame} : G ∈ full ↔ G.IsPlain :=
  Iff.rfl

/-- Hereditarily dicotic plain game forms: `0`, or forms `{L | R}` with both `L` and `R` nonempty
whose options are all hereditarily dicotic. -/
def IsDicotic : AugGame → Prop
  | G => G.IsPlain ∧ (G = 0 ∨ (G.leftOpts.Nonempty ∧ G.rightOpts.Nonempty)) ∧
      (∀ x ∈ G.leftOpts, IsDicotic x) ∧ (∀ y ∈ G.rightOpts, IsDicotic y)
termination_by G => G.formalBirthday
decreasing_by
  all_goals
    first
    | exact AugGame.formalBirthday_lt_of_mem_left ‹_›
    | exact AugGame.formalBirthday_lt_of_mem_right ‹_›

theorem isDicotic_iff {G : AugGame} :
    IsDicotic G ↔ G.IsPlain ∧ (G = 0 ∨ (G.leftOpts.Nonempty ∧ G.rightOpts.Nonempty)) ∧
      (∀ x ∈ G.leftOpts, IsDicotic x) ∧ (∀ y ∈ G.rightOpts, IsDicotic y) := by
  rw [IsDicotic]

@[simp] theorem isDicotic_zero : IsDicotic 0 := by
  rw [isDicotic_iff]
  refine ⟨AugGame.isPlain_zero, Or.inl rfl, ?_, ?_⟩ <;> simp

theorem isDicotic_mk {L R : Finset AugGame} (hL : L.Nonempty) (hR : R.Nonempty)
    (hLd : ∀ x ∈ L, IsDicotic x) (hRd : ∀ y ∈ R, IsDicotic y) :
    IsDicotic (AugGame.mk L R false false) := by
  rw [isDicotic_iff]
  refine ⟨AugGame.isPlain_mk_iff.mpr
      ⟨rfl, rfl, fun x hx ↦ (isDicotic_iff.mp (hLd x hx)).1,
        fun y hy ↦ (isDicotic_iff.mp (hRd y hy)).1⟩,
    Or.inr ⟨by simpa using hL, by simpa using hR⟩, ?_, ?_⟩
  · intro x hx; rw [AugGame.leftOpts_mk] at hx; exact hLd x hx
  · intro y hy; rw [AugGame.rightOpts_mk] at hy; exact hRd y hy

theorem isDicotic_of_mem_left {G : AugGame} (hG : IsDicotic G) {x : AugGame}
    (hx : x ∈ G.leftOpts) : IsDicotic x :=
  (isDicotic_iff.mp hG).2.2.1 x hx

theorem isDicotic_of_mem_right {G : AugGame} (hG : IsDicotic G) {y : AugGame}
    (hy : y ∈ G.rightOpts) : IsDicotic y :=
  (isDicotic_iff.mp hG).2.2.2 y hy

theorem isDicotic_conj {G : AugGame} (hG : IsDicotic G) : IsDicotic (AugGame.conj G) := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    rw [isDicotic_iff] at hG ⊢
    rcases hG with ⟨hp, h0, hL, hR⟩
    refine ⟨hp.conj, ?_, ?_, ?_⟩
    · rcases h0 with rfl | ⟨hLn, hRn⟩
      · exact Or.inl AugGame.conj_zero
      · right
        rw [AugGame.leftOpts_conj, AugGame.rightOpts_conj]
        exact ⟨hRn.image _, hLn.image _⟩
    · intro x hx
      rw [AugGame.leftOpts_conj, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ihR y hy (hR y hy)
    · intro y hy
      rw [AugGame.rightOpts_conj, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ihL x hx (hL x hx)

private theorem isDicotic_add_aux :
    ∀ (n : ℕ) (G H : AugGame),
      G.formalBirthday + H.formalBirthday ≤ n →
      IsDicotic G → IsDicotic H → IsDicotic (G + H) := by
  intro n
  induction n with
  | zero =>
    intro G H hb _ hH
    have hG0 : G = 0 := AugGame.eq_zero_of_birthday_zero (by omega)
    subst hG0
    simpa using hH
  | succ n ih =>
    intro G H hb hG hH
    rw [isDicotic_iff] at hG hH ⊢
    rcases hG with ⟨hpG, h0G, hLG, hRG⟩
    rcases hH with ⟨hpH, h0H, hLH, hRH⟩
    have hG' : IsDicotic G := by rw [isDicotic_iff]; exact ⟨hpG, h0G, hLG, hRG⟩
    have hH' : IsDicotic H := by rw [isDicotic_iff]; exact ⟨hpH, h0H, hLH, hRH⟩
    refine ⟨hpG.add hpH, ?_, ?_, ?_⟩
    · rcases h0G with rfl | ⟨hGL, hGR⟩
      · simpa using h0H
      · right
        rw [AugGame.leftOpts_add, AugGame.rightOpts_add]
        exact ⟨Finset.Nonempty.inl (hGL.image _), Finset.Nonempty.inl (hGR.image _)⟩
    · intro x hx
      rw [AugGame.leftOpts_add, Finset.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        have := AugGame.formalBirthday_lt_of_mem_left hg
        exact ih g H (by omega) (hLG g hg) hH'
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
        have := AugGame.formalBirthday_lt_of_mem_left hh
        exact ih G h (by omega) hG' (hLH h hh)
    · intro y hy
      rw [AugGame.rightOpts_add, Finset.mem_union] at hy
      rcases hy with hy | hy
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
        have := AugGame.formalBirthday_lt_of_mem_right hg
        exact ih g H (by omega) (hRG g hg) hH'
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        have := AugGame.formalBirthday_lt_of_mem_right hh
        exact ih G h (by omega) hG' (hRH h hh)

theorem isDicotic_add {G H : AugGame} (hG : IsDicotic G) (hH : IsDicotic H) :
    IsDicotic (G + H) :=
  isDicotic_add_aux (G.formalBirthday + H.formalBirthday) G H (le_refl _) hG hH

/-- The dicot misère universe $\mathcal{D}$ of all hereditarily dicotic plain games. -/
def dicot : MisereUniverse where
  carrier := {G | IsDicotic G}
  plain_mem _ hG := (isDicotic_iff.mp hG).1
  zero_mem' := isDicotic_zero
  add_mem' _ _ hG hH := isDicotic_add hG hH
  conj_mem' _ hG := isDicotic_conj hG
  leftOpts_mem' _ hG x hx := (isDicotic_iff.mp hG).2.2.1 x hx
  rightOpts_mem' _ hG y hy := (isDicotic_iff.mp hG).2.2.2 y hy
  dicotic_mem' _ _ hL hR hLd hRd := isDicotic_mk hL hR hLd hRd

/-- Every hereditarily dicotic game belongs to every misère universe `U`. -/
theorem mem_of_isDicotic (U : MisereUniverse) {G : AugGame} (hG : IsDicotic G) : G ∈ U := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    rw [isDicotic_iff] at hG
    rcases hG with ⟨hp, h0, hL, hR⟩
    rcases h0 with rfl | ⟨hLn, hRn⟩
    · exact U.zero_mem
    · have hp' := AugGame.isPlain_iff.mp hp
      rw [← AugGame.mk_eta G, hp'.1, hp'.2.1]
      exact U.dicotic_mem hLn hRn (fun x hx ↦ ihL x hx (hL x hx)) (fun y hy ↦ ihR y hy (hR y hy))

theorem dicot_le (U : MisereUniverse) : (dicot : Set AugGame) ⊆ (U : Set AugGame) :=
  fun _ hG ↦ mem_of_isDicotic U hG

/-- Hereditarily dead-ending plain game forms: whenever Left (respectively Right) has no moves,
no Right (respectively Left) option offers Left (respectively Right) any moves either. -/
def IsDeadEnding : AugGame → Prop
  | G => G.IsPlain ∧
      (G.leftOpts = ∅ → ∀ y ∈ G.rightOpts, y.leftOpts = ∅) ∧
      (G.rightOpts = ∅ → ∀ x ∈ G.leftOpts, x.rightOpts = ∅) ∧
      (∀ x ∈ G.leftOpts, IsDeadEnding x) ∧
      (∀ y ∈ G.rightOpts, IsDeadEnding y)
termination_by G => G.formalBirthday
decreasing_by
  all_goals
    first
    | exact AugGame.formalBirthday_lt_of_mem_left ‹_›
    | exact AugGame.formalBirthday_lt_of_mem_right ‹_›

theorem isDeadEnding_iff {G : AugGame} :
    IsDeadEnding G ↔ G.IsPlain ∧
      (G.leftOpts = ∅ → ∀ y ∈ G.rightOpts, y.leftOpts = ∅) ∧
      (G.rightOpts = ∅ → ∀ x ∈ G.leftOpts, x.rightOpts = ∅) ∧
      (∀ x ∈ G.leftOpts, IsDeadEnding x) ∧
      (∀ y ∈ G.rightOpts, IsDeadEnding y) := by
  rw [IsDeadEnding]

@[simp] theorem isDeadEnding_zero : IsDeadEnding 0 := by
  rw [isDeadEnding_iff]
  refine ⟨AugGame.isPlain_zero, ?_, ?_, ?_, ?_⟩ <;> simp

theorem isDeadEnding_conj {G : AugGame} (hG : IsDeadEnding G) :
    IsDeadEnding (AugGame.conj G) := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    rw [isDeadEnding_iff] at hG ⊢
    rcases hG with ⟨hp, hEL, hER, hL, hR⟩
    refine ⟨hp.conj, ?_, ?_, ?_, ?_⟩
    · intro h0 y hy
      rw [AugGame.leftOpts_conj, Finset.image_eq_empty] at h0
      rw [AugGame.rightOpts_conj, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [AugGame.leftOpts_conj, Finset.image_eq_empty]
      exact hER h0 x hx
    · intro h0 x hx
      rw [AugGame.rightOpts_conj, Finset.image_eq_empty] at h0
      rw [AugGame.leftOpts_conj, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [AugGame.rightOpts_conj, Finset.image_eq_empty]
      exact hEL h0 y hy
    · intro x hx
      rw [AugGame.leftOpts_conj, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ihR y hy (hR y hy)
    · intro y hy
      rw [AugGame.rightOpts_conj, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ihL x hx (hL x hx)

private theorem isDeadEnding_add_aux :
    ∀ (n : ℕ) (G H : AugGame),
      G.formalBirthday + H.formalBirthday ≤ n →
      IsDeadEnding G → IsDeadEnding H → IsDeadEnding (G + H) := by
  intro n
  induction n with
  | zero =>
    intro G H hb _ hH
    have hG0 : G = 0 := AugGame.eq_zero_of_birthday_zero (by omega)
    subst hG0
    simpa using hH
  | succ n ih =>
    intro G H hb hG hH
    rw [isDeadEnding_iff] at hG hH ⊢
    rcases hG with ⟨hpG, hELG, hERG, hLG, hRG⟩
    rcases hH with ⟨hpH, hELH, hERH, hLH, hRH⟩
    have hG' : IsDeadEnding G := by rw [isDeadEnding_iff]; exact ⟨hpG, hELG, hERG, hLG, hRG⟩
    have hH' : IsDeadEnding H := by rw [isDeadEnding_iff]; exact ⟨hpH, hELH, hERH, hLH, hRH⟩
    refine ⟨hpG.add hpH, ?_, ?_, ?_, ?_⟩
    · intro h0 y hy
      rw [AugGame.leftOpts_add, Finset.union_eq_empty, Finset.image_eq_empty,
        Finset.image_eq_empty] at h0
      rw [AugGame.rightOpts_add, Finset.mem_union] at hy
      rcases hy with hy | hy
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
        rw [AugGame.leftOpts_add, Finset.union_eq_empty, Finset.image_eq_empty,
          Finset.image_eq_empty]
        exact ⟨hELG h0.1 g hg, h0.2⟩
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        rw [AugGame.leftOpts_add, Finset.union_eq_empty, Finset.image_eq_empty,
          Finset.image_eq_empty]
        exact ⟨h0.1, hELH h0.2 h hh⟩
    · intro h0 x hx
      rw [AugGame.rightOpts_add, Finset.union_eq_empty, Finset.image_eq_empty,
        Finset.image_eq_empty] at h0
      rw [AugGame.leftOpts_add, Finset.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        rw [AugGame.rightOpts_add, Finset.union_eq_empty, Finset.image_eq_empty,
          Finset.image_eq_empty]
        exact ⟨hERG h0.1 g hg, h0.2⟩
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
        rw [AugGame.rightOpts_add, Finset.union_eq_empty, Finset.image_eq_empty,
          Finset.image_eq_empty]
        exact ⟨h0.1, hERH h0.2 h hh⟩
    · intro x hx
      rw [AugGame.leftOpts_add, Finset.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        have := AugGame.formalBirthday_lt_of_mem_left hg
        exact ih g H (by omega) (hLG g hg) hH'
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
        have := AugGame.formalBirthday_lt_of_mem_left hh
        exact ih G h (by omega) hG' (hLH h hh)
    · intro y hy
      rw [AugGame.rightOpts_add, Finset.mem_union] at hy
      rcases hy with hy | hy
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
        have := AugGame.formalBirthday_lt_of_mem_right hg
        exact ih g H (by omega) (hRG g hg) hH'
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        have := AugGame.formalBirthday_lt_of_mem_right hh
        exact ih G h (by omega) hG' (hRH h hh)

theorem isDeadEnding_add {G H : AugGame} (hG : IsDeadEnding G) (hH : IsDeadEnding H) :
    IsDeadEnding (G + H) :=
  isDeadEnding_add_aux (G.formalBirthday + H.formalBirthday) G H (le_refl _) hG hH

/-- The dead-ending misère universe $\mathcal{E}$ of all hereditarily dead-ending plain games. -/
def deadEnding : MisereUniverse where
  carrier := {G | IsDeadEnding G}
  plain_mem _ hG := (isDeadEnding_iff.mp hG).1
  zero_mem' := isDeadEnding_zero
  add_mem' _ _ hG hH := isDeadEnding_add hG hH
  conj_mem' _ hG := isDeadEnding_conj hG
  leftOpts_mem' _ hG x hx := (isDeadEnding_iff.mp hG).2.2.2.1 x hx
  rightOpts_mem' _ hG y hy := (isDeadEnding_iff.mp hG).2.2.2.2 y hy
  dicotic_mem' L R hL hR hLd hRd := by
    change IsDeadEnding (AugGame.mk L R false false)
    rw [isDeadEnding_iff]
    refine ⟨AugGame.isPlain_mk_iff.mpr
        ⟨rfl, rfl, fun x hx ↦ (isDeadEnding_iff.mp (hLd x hx)).1,
          fun y hy ↦ (isDeadEnding_iff.mp (hRd y hy)).1⟩,
      ?_, ?_, ?_, ?_⟩
    · intro h0; rw [AugGame.leftOpts_mk] at h0; exact absurd h0 hL.ne_empty
    · intro h0; rw [AugGame.rightOpts_mk] at h0; exact absurd h0 hR.ne_empty
    · intro x hx; rw [AugGame.leftOpts_mk] at hx; exact hLd x hx
    · intro y hy; rw [AugGame.rightOpts_mk] at hy; exact hRd y hy

@[simp] theorem mem_dicot_iff {G : AugGame} : G ∈ dicot ↔ IsDicotic G :=
  Iff.rfl

@[simp] theorem mem_deadEnding_iff {G : AugGame} : G ∈ deadEnding ↔ IsDeadEnding G :=
  Iff.rfl

end MisereUniverse

/-! ### 2. Modulo-$\mathcal{A}$ Preorder, Equivalence, Maintenance, and Strength -/

namespace AugGame

private theorem outcome_le_iff {G H : AugGame} :
    G.outcome ≤ H.outcome ↔ (G.winsLeft → H.winsLeft) ∧ (H.winsRight → G.winsRight) := by
  rw [outcome_le_outcome_iff, outcomeL_le_outcomeL_iff, outcomeR_le_outcomeR_iff]

/-- Modulo-`A` misère preorder `G ≥[A] H` (`MisereLE A G H`): for every `X ∈ A`, Left prefers
`G + X` over `H + X` (`(H + X).outcome ≤ (G + X).outcome`). Note the argument order:
`MisereLE A G H` denotes `G ≥[A] H`, while `G ≤[A] H` is `MisereLE A H G`. -/
@[expose] def MisereLE (A : Set AugGame) (G H : AugGame) : Prop :=
  ∀ X ∈ A, (H + X).outcome ≤ (G + X).outcome

/-- Modulo-`A` misère equivalence `G ≡[A] H`: `G ≥[A] H` and `H ≥[A] G`. -/
@[expose] def MisereEquiv (A : Set AugGame) (G H : AugGame) : Prop :=
  MisereLE A G H ∧ MisereLE A H G

/-- Scoped notation `G ≥[A] H` for `SetTheory.AugGame.MisereLE A G H`. -/
scoped[SetTheory] notation:50 G " ≥[" A "] " H => SetTheory.AugGame.MisereLE A G H

/-- Scoped notation `G ≤[A] H` for `SetTheory.AugGame.MisereLE A H G`. -/
scoped[SetTheory] notation:50 G " ≤[" A "] " H => SetTheory.AugGame.MisereLE A H G

/-- Scoped notation `G ≡[A] H` for `SetTheory.AugGame.MisereEquiv A G H`. -/
scoped[SetTheory] notation:50 G " ≡[" A "] " H => SetTheory.AugGame.MisereEquiv A G H

@[simp] theorem misereLE_refl (A : Set AugGame) (G : AugGame) : MisereLE A G G :=
  fun _ _ ↦ le_refl _

theorem misereLE_trans {A : Set AugGame} {G H K : AugGame}
    (hGH : MisereLE A G H) (hHK : MisereLE A H K) : MisereLE A G K :=
  fun X hX ↦ le_trans (hHK X hX) (hGH X hX)

@[simp] theorem misereEquiv_refl (A : Set AugGame) (G : AugGame) : MisereEquiv A G G :=
  ⟨misereLE_refl A G, misereLE_refl A G⟩

theorem misereEquiv_symm {A : Set AugGame} {G H : AugGame} (h : MisereEquiv A G H) :
    MisereEquiv A H G :=
  ⟨h.2, h.1⟩

theorem misereEquiv_trans {A : Set AugGame} {G H K : AugGame}
    (hGH : MisereEquiv A G H) (hHK : MisereEquiv A H K) : MisereEquiv A G K :=
  ⟨misereLE_trans hGH.1 hHK.1, misereLE_trans hHK.2 hGH.2⟩

theorem misereLE_of_subset {A B : Set AugGame} (hAB : A ⊆ B) {G H : AugGame}
    (h : MisereLE B G H) : MisereLE A G H :=
  fun X hX ↦ h X (hAB hX)

theorem misereEquiv_of_subset {A B : Set AugGame} (hAB : A ⊆ B) {G H : AugGame}
    (h : MisereEquiv B G H) : MisereEquiv A G H :=
  ⟨misereLE_of_subset hAB h.1, misereLE_of_subset hAB h.2⟩

theorem misereLE_outcome_le {A : Set AugGame} (h0 : (0 : AugGame) ∈ A) {G H : AugGame}
    (h : MisereLE A G H) : H.outcome ≤ G.outcome := by
  simpa using h 0 h0

theorem misereLE_add_right {A : Set AugGame} (hAdd : IsAdditiveSet A) {G H K : AugGame}
    (hK : K ∈ A) (h : MisereLE A G H) : MisereLE A (G + K) (H + K) := by
  intro X hX
  rw [add_assoc, add_assoc]
  exact h (K + X) (hAdd K hK X hX)

theorem misereLE_add_left {A : Set AugGame} (hAdd : IsAdditiveSet A) {G H K : AugGame}
    (hK : K ∈ A) (h : MisereLE A G H) : MisereLE A (K + G) (K + H) := by
  rw [add_comm K G, add_comm K H]
  exact misereLE_add_right hAdd hK h

theorem misereLE_add {A : Set AugGame} (hAdd : IsAdditiveSet A) {G₁ H₁ G₂ H₂ : AugGame}
    (hG₂ : G₂ ∈ A) (hH₁ : H₁ ∈ A) (h₁ : MisereLE A G₁ H₁) (h₂ : MisereLE A G₂ H₂) :
    MisereLE A (G₁ + G₂) (H₁ + H₂) :=
  misereLE_trans (misereLE_add_right hAdd hG₂ h₁) (misereLE_add_left hAdd hH₁ h₂)

theorem misereEquiv_add_right {A : Set AugGame} (hAdd : IsAdditiveSet A) {G H K : AugGame}
    (hK : K ∈ A) (h : MisereEquiv A G H) : MisereEquiv A (G + K) (H + K) :=
  ⟨misereLE_add_right hAdd hK h.1, misereLE_add_right hAdd hK h.2⟩

theorem misereEquiv_add_left {A : Set AugGame} (hAdd : IsAdditiveSet A) {G H K : AugGame}
    (hK : K ∈ A) (h : MisereEquiv A G H) : MisereEquiv A (K + G) (K + H) :=
  ⟨misereLE_add_left hAdd hK h.1, misereLE_add_left hAdd hK h.2⟩

theorem misereLE_conj_iff {A : Set AugGame} (hConj : IsConjClosedSet A) {G H : AugGame} :
    MisereLE A (conj H) (conj G) ↔ MisereLE A G H := by
  constructor
  · intro h X hX
    have h1 := h (conj X) (hConj X hX)
    rw [← conj_add, ← conj_add, outcome_conj, outcome_conj, MisereOutcome.conj_le_conj_iff] at h1
    exact h1
  · intro h X hX
    have h1 := h (conj X) (hConj X hX)
    rw [← MisereOutcome.conj_le_conj_iff, ← outcome_conj, ← outcome_conj, conj_add, conj_add,
      conj_conj] at h1
    exact h1

theorem misereEquiv_conj_iff {A : Set AugGame} (hConj : IsConjClosedSet A) {G H : AugGame} :
    MisereEquiv A (conj G) (conj H) ↔ MisereEquiv A G H := by
  constructor
  · intro h; exact ⟨(misereLE_conj_iff hConj).mp h.2, (misereLE_conj_iff hConj).mp h.1⟩
  · intro h; exact ⟨(misereLE_conj_iff hConj).mpr h.2, (misereLE_conj_iff hConj).mpr h.1⟩

/-- Left `A`-maintenance: every Right option `Gᴿ` of `G` is dominated modulo `A` by some Right
option `Hᴿ` of `H`, or admits a Left reversal `Gᴿᴸ` dominating `H` modulo `A`. -/
@[expose] def IsLeftMaintained (A : Set AugGame) (G H : AugGame) : Prop :=
  ∀ G' ∈ G.rightOpts, (∃ H' ∈ H.rightOpts, MisereLE A G' H') ∨
    (∃ G'' ∈ G'.leftOpts, MisereLE A G'' H)

/-- Right `A`-maintenance: every Left option `Hᴸ` of `H` dominates modulo `A` some Left option
`Gᴸ` of `G`, or admits a Right reversal `Hᴸᴿ` dominated by `G` modulo `A`. -/
@[expose] def IsRightMaintained (A : Set AugGame) (G H : AugGame) : Prop :=
  ∀ H' ∈ H.leftOpts, (∃ G' ∈ G.leftOpts, MisereLE A G' H') ∨
    (∃ H'' ∈ H'.rightOpts, MisereLE A G H'')

/-- Left `A`-strength: Left wins `G + X` moving first (`o^L(G + X) = L`) for every Left
end-like `X ∈ A`. -/
@[expose] def IsLeftStrong (A : Set AugGame) (G : AugGame) : Prop :=
  ∀ X ∈ A, X.IsLeftEndLike → (G + X).winsLeft

/-- Right `A`-strength: Right wins `H + X` moving first (`o^R(H + X) = R`) for every Right
end-like `X ∈ A`. -/
@[expose] def IsRightStrong (A : Set AugGame) (H : AugGame) : Prop :=
  ∀ X ∈ A, X.IsRightEndLike → (H + X).winsRight

theorem isRightMaintained_conj_iff {A : Set AugGame} (hConj : IsConjClosedSet A)
    {G H : AugGame} :
    IsRightMaintained A (conj H) (conj G) ↔ IsLeftMaintained A G H := by
  constructor
  · intro h G' hG'
    have hmem : conj G' ∈ (conj G).leftOpts := by
      rw [leftOpts_conj]; exact Finset.mem_image_of_mem conj hG'
    rcases h (conj G') hmem with ⟨H'c, hH'c, hle⟩ | ⟨G''c, hG''c, hle⟩
    · rw [leftOpts_conj, Finset.mem_image] at hH'c
      obtain ⟨H', hH', rfl⟩ := hH'c
      rw [misereLE_conj_iff hConj] at hle
      exact Or.inl ⟨H', hH', hle⟩
    · rw [rightOpts_conj, Finset.mem_image] at hG''c
      obtain ⟨G'', hG'', rfl⟩ := hG''c
      rw [misereLE_conj_iff hConj] at hle
      exact Or.inr ⟨G'', hG'', hle⟩
  · intro h G'c hG'c
    rw [leftOpts_conj, Finset.mem_image] at hG'c
    obtain ⟨G', hG', rfl⟩ := hG'c
    rcases h G' hG' with ⟨H', hH', hle⟩ | ⟨G'', hG'', hle⟩
    · left
      refine ⟨conj H', ?_, (misereLE_conj_iff hConj).mpr hle⟩
      rw [leftOpts_conj]; exact Finset.mem_image_of_mem conj hH'
    · right
      refine ⟨conj G'', ?_, (misereLE_conj_iff hConj).mpr hle⟩
      rw [rightOpts_conj]; exact Finset.mem_image_of_mem conj hG''

theorem isRightStrong_conj_iff {A : Set AugGame} (hConj : IsConjClosedSet A) {G : AugGame} :
    IsRightStrong A (conj G) ↔ IsLeftStrong A G := by
  constructor
  · intro h X hX hXL
    have h1 := h (conj X) (hConj X hX) (by rw [isRightEndLike_conj]; exact hXL)
    rw [← conj_add, winsRight_conj_iff] at h1
    exact h1
  · intro h X hX hXR
    have h1 := h (conj X) (hConj X hX) (by rw [isLeftEndLike_conj]; exact hXR)
    rw [← winsRight_conj_iff, conj_add, conj_conj] at h1
    exact h1

/-! ### 3. Sufficiency of Maintenance and End-Like Provisos (Comparison Theorem, $\Leftarrow$) -/

private theorem wins_of_maintained_and_strong_aux (A : Set AugGame) (hHer : IsHereditarySet A) :
    ∀ (n : ℕ) (G H X : AugGame),
      G.formalBirthday + H.formalBirthday + X.formalBirthday ≤ n →
      X ∈ A →
      IsLeftMaintained A G H →
      IsRightMaintained A G H →
      (H.IsLeftEndLike → IsLeftStrong A G) →
      (G.IsRightEndLike → IsRightStrong A H) →
      ((H + X).winsLeft → (G + X).winsLeft) ∧
        ((G + X).winsRight → (H + X).winsRight) := by
  intro n
  induction n with
  | zero =>
    intro G H X hb hX _ _ hSL hSR
    have hG0 : G = 0 := eq_zero_of_birthday_zero (by omega)
    have hH0 : H = 0 := eq_zero_of_birthday_zero (by omega)
    have hX0 : X = 0 := eq_zero_of_birthday_zero (by omega)
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · exact hSL (by rw [hH0]; exact isLeftEndLike_zero) X hX
        (by rw [hX0]; exact isLeftEndLike_zero)
    · exact hSR (by rw [hG0]; exact isRightEndLike_zero) X hX
        (by rw [hX0]; exact isRightEndLike_zero)
  | succ n ih =>
    intro G H X hb hX hML hMR hSL hSR
    refine ⟨?_, ?_⟩
    · intro hHW
      rw [winsLeft_iff] at hHW
      rcases hHW with hEnd | ⟨u, hu, hnotR⟩
      · rw [isLeftEndLike_add] at hEnd
        exact hSL hEnd.1 X hX hEnd.2
      · rw [leftOpts_add, Finset.mem_union] at hu
        rcases hu with hu | hu
        · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hu
          rcases hMR h hh with ⟨g, hg, hle⟩ | ⟨h', hh', hle⟩
          · rw [winsLeft_iff]
            right
            refine ⟨g + X, ?_, fun hRgX ↦ ?_⟩
            · rw [leftOpts_add]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + X) hg)
            · exact hnotR ((outcome_le_iff.mp (hle X hX)).2 hRgX)
          · apply (outcome_le_iff.mp (hle X hX)).1
            by_contra hnotLh'
            apply hnotR
            rw [winsRight_iff]
            right
            refine ⟨h' + X, ?_, hnotLh'⟩
            rw [rightOpts_add]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + X) hh')
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          have hbx : x.formalBirthday < X.formalBirthday := formalBirthday_lt_of_mem_left hx
          have hxA : x ∈ A := hHer X hX x (Finset.mem_union_left _ hx)
          have hih := (ih G H x (by omega) hxA hML hMR hSL hSR).2
          rw [winsLeft_iff]
          right
          refine ⟨G + x, ?_, fun hRGx ↦ hnotR (hih hRGx)⟩
          rw [leftOpts_add]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem (G + ·) hx)
    · intro hGW
      rw [winsRight_iff] at hGW
      rcases hGW with hEnd | ⟨u, hu, hnotL⟩
      · rw [isRightEndLike_add] at hEnd
        exact hSR hEnd.1 X hX hEnd.2
      · rw [rightOpts_add, Finset.mem_union] at hu
        rcases hu with hu | hu
        · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
          rcases hML g hg with ⟨h, hh, hle⟩ | ⟨g', hg', hle⟩
          · rw [winsRight_iff]
            right
            refine ⟨h + X, ?_, fun hLhX ↦ ?_⟩
            · rw [rightOpts_add]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + X) hh)
            · exact hnotL ((outcome_le_iff.mp (hle X hX)).1 hLhX)
          · apply (outcome_le_iff.mp (hle X hX)).2
            by_contra hnotRg'
            apply hnotL
            rw [winsLeft_iff]
            right
            refine ⟨g' + X, ?_, hnotRg'⟩
            rw [leftOpts_add]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + X) hg')
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          have hbx : x.formalBirthday < X.formalBirthday := formalBirthday_lt_of_mem_right hx
          have hxA : x ∈ A := hHer X hX x (Finset.mem_union_right _ hx)
          have hih := (ih G H x (by omega) hxA hML hMR hSL hSR).1
          rw [winsRight_iff]
          right
          refine ⟨H + x, ?_, fun hLHx ↦ hnotL (hih hLHx)⟩
          rw [rightOpts_add]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem (H + ·) hx)

/-- **Siegel's Comparison Theorem ($\Leftarrow$)**: For any hereditary set `A`, if `G` and `H`
satisfy Left and Right `A`-maintenance and the Left/Right end-like strength provisos, then
`G ≥[A] H`. -/
theorem misereLE_of_maintained_and_strong {A : Set AugGame} (hHer : IsHereditarySet A)
    {G H : AugGame}
    (hML : IsLeftMaintained A G H) (hMR : IsRightMaintained A G H)
    (hSL : H.IsLeftEndLike → IsLeftStrong A G) (hSR : G.IsRightEndLike → IsRightStrong A H) :
    MisereLE A G H := by
  intro X hX
  rw [outcome_le_iff]
  exact wins_of_maintained_and_strong_aux A hHer
    (G.formalBirthday + H.formalBirthday + X.formalBirthday) G H X (le_refl _) hX hML hMR hSL hSR

/-- Proviso (c) of Siegel's Comparison Theorem holds for any set `A` (no universe closure
required). -/
theorem isLeftStrong_of_misereLE {A : Set AugGame} {G H : AugGame}
    (h : MisereLE A G H) (hH : H.IsLeftEndLike) : IsLeftStrong A G := by
  intro X hX hXL
  have hHX : (H + X).winsLeft := by
    rw [winsLeft_iff]
    exact Or.inl (isLeftEndLike_add.mpr ⟨hH, hXL⟩)
  exact (outcome_le_iff.mp (h X hX)).1 hHX

/-- Proviso (d) of Siegel's Comparison Theorem holds for any set `A` (no universe closure
required). -/
theorem isRightStrong_of_misereLE {A : Set AugGame} {G H : AugGame}
    (h : MisereLE A G H) (hG : G.IsRightEndLike) : IsRightStrong A H := by
  intro X hX hXR
  have hGX : (G + X).winsRight := by
    rw [winsRight_iff]
    exact Or.inl (isRightEndLike_add.mpr ⟨hG, hXR⟩)
  exact (outcome_le_iff.mp (h X hX)).2 hGX

/-! ### 4. Dicotic Left/Right Killers, Outcome Separators, and Necessity ($\Rightarrow$) -/

private noncomputable def starAug : AugGame :=
  mk {0} {0} false false

private noncomputable def killerBase : AugGame :=
  mk {0} {starAug} false false

/-- Dicotic Left-killer sequence `L_n` (`L_0 = {0 | *}`, `L_{n+1} = {L_n | {0 | L_n}}`):
for every plain `K` and `m ≥ K.formalBirthday`, `o(K + L_m) = R` (`winsRight ∧ ¬ winsLeft`). -/
noncomputable def leftKiller : ℕ → AugGame
  | 0 => killerBase
  | n + 1 => mk {leftKiller n} {mk {0} {leftKiller n} false false} false false

/-- Dicotic Right-killer sequence `conj (L_n)`: for every plain `K` and
`m ≥ K.formalBirthday`, `o(K + conj (L_m)) = L` (`winsLeft ∧ ¬ winsRight`). -/
noncomputable def rightKiller (n : ℕ) : AugGame :=
  conj (leftKiller n)

private theorem isDicotic_starAug : MisereUniverse.IsDicotic starAug :=
  MisereUniverse.isDicotic_mk ⟨0, Finset.mem_singleton_self 0⟩ ⟨0, Finset.mem_singleton_self 0⟩
    (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact MisereUniverse.isDicotic_zero)
    (fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact MisereUniverse.isDicotic_zero)

private theorem isDicotic_killerBase : MisereUniverse.IsDicotic killerBase :=
  MisereUniverse.isDicotic_mk ⟨0, Finset.mem_singleton_self 0⟩
    ⟨starAug, Finset.mem_singleton_self starAug⟩
    (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact MisereUniverse.isDicotic_zero)
    (fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact isDicotic_starAug)

theorem isDicotic_leftKiller : ∀ n : ℕ, MisereUniverse.IsDicotic (leftKiller n)
  | 0 => isDicotic_killerBase
  | n + 1 =>
    MisereUniverse.isDicotic_mk
      ⟨leftKiller n, Finset.mem_singleton_self _⟩
      ⟨mk {0} {leftKiller n} false false, Finset.mem_singleton_self _⟩
      (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact isDicotic_leftKiller n)
      (fun y hy ↦ by
        rw [Finset.mem_singleton.mp hy]
        exact MisereUniverse.isDicotic_mk
          ⟨0, Finset.mem_singleton_self 0⟩
          ⟨leftKiller n, Finset.mem_singleton_self _⟩
          (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact MisereUniverse.isDicotic_zero)
          (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact isDicotic_leftKiller n))

theorem leftKiller_mem (U : MisereUniverse) (n : ℕ) : leftKiller n ∈ U :=
  MisereUniverse.mem_of_isDicotic U (isDicotic_leftKiller n)

theorem rightKiller_mem (U : MisereUniverse) (n : ℕ) : rightKiller n ∈ U :=
  U.conj_mem (leftKiller_mem U n)

private theorem leftKiller_not_isLeftEndLike (n : ℕ) : ¬ (leftKiller n).IsLeftEndLike := by
  cases n <;> simp [leftKiller, killerBase]

private theorem starAug_not_isLeftEndLike : ¬ starAug.IsLeftEndLike := by
  simp [starAug]

private theorem wins_killer_all :
    ∀ n : ℕ,
      (∀ K : AugGame, 2 * K.formalBirthday ≤ n → ¬ (K + leftKiller n).winsLeft) ∧
      (∀ K : AugGame, 2 * K.formalBirthday ≤ n + 1 → (K + leftKiller n).winsRight) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro K hbK
      have hKL := leftOpts_eq_empty_of_birthday_zero (G := K) (by omega)
      have hKR := rightOpts_eq_empty_of_birthday_zero (G := K) (by omega)
      rw [winsLeft_iff]
      push Not
      refine ⟨?_, ?_⟩
      · rw [isLeftEndLike_add]
        exact fun h ↦ leftKiller_not_isLeftEndLike 0 h.2
      · intro u hu
        rw [leftOpts_add, hKL, Finset.image_empty, Finset.empty_union] at hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
        simp only [leftKiller, killerBase, leftOpts_mk, Finset.mem_singleton] at hu hw
        subst hw
        rw [add_zero, winsRight_iff, ← mk_eta K, isRightEndLike_mk]
        exact Or.inl (Or.inl hKR)
    · intro K hbK
      have hKL := leftOpts_eq_empty_of_birthday_zero (G := K) (by omega)
      have hKR := rightOpts_eq_empty_of_birthday_zero (G := K) (by omega)
      rw [winsRight_iff]
      right
      refine ⟨K + starAug, ?_, ?_⟩
      · rw [rightOpts_add]
        apply Finset.mem_union_right
        simp only [leftKiller, killerBase, rightOpts_mk]
        exact Finset.mem_image_of_mem (K + ·) (Finset.mem_singleton_self _)
      · rw [winsLeft_iff]
        push Not
        refine ⟨?_, ?_⟩
        · rw [isLeftEndLike_add]
          exact fun h ↦ starAug_not_isLeftEndLike h.2
        · intro u hu
          rw [leftOpts_add, hKL, Finset.image_empty, Finset.empty_union] at hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          simp only [starAug, leftOpts_mk, Finset.mem_singleton] at hw
          subst hw
          rw [add_zero, winsRight_iff, ← mk_eta K, isRightEndLike_mk]
          exact Or.inl (Or.inl hKR)
  | succ n ih =>
    have h1 : ∀ (b : ℕ) (K : AugGame),
        K.formalBirthday ≤ b → 2 * K.formalBirthday ≤ n + 1 →
        ¬ (K + leftKiller (n + 1)).winsLeft := by
      intro b
      induction b with
      | zero =>
        intro K hb0 hnK
        have hKL := leftOpts_eq_empty_of_birthday_zero (G := K) (by omega)
        rw [winsLeft_iff]
        push Not
        refine ⟨?_, ?_⟩
        · rw [isLeftEndLike_add]
          exact fun h ↦ leftKiller_not_isLeftEndLike (n + 1) h.2
        · intro u hu
          rw [leftOpts_add, hKL, Finset.image_empty, Finset.empty_union] at hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          simp only [leftKiller, leftOpts_mk, Finset.mem_singleton] at hw
          subst hw
          exact ih.2 K hnK
      | succ b ihb =>
        intro K hbK hnK
        rw [winsLeft_iff]
        push Not
        refine ⟨?_, ?_⟩
        · rw [isLeftEndLike_add]
          exact fun h ↦ leftKiller_not_isLeftEndLike (n + 1) h.2
        · intro u hu
          rw [leftOpts_add, Finset.mem_union] at hu
          rcases hu with hu | hu
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
            have hbk := formalBirthday_lt_of_mem_left hk
            rw [winsRight_iff]
            right
            by_cases hkR : k.rightOpts.Nonempty
            · obtain ⟨y, hy⟩ := hkR
              have hby := formalBirthday_lt_of_mem_right hy
              refine ⟨y + leftKiller (n + 1), ?_, ihb y (by omega) (by omega)⟩
              rw [rightOpts_add]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + leftKiller (n + 1)) hy)
            · rw [Finset.not_nonempty_iff_eq_empty] at hkR
              refine ⟨k + mk {0} {leftKiller n} false false, ?_, ?_⟩
              · rw [rightOpts_add]
                apply Finset.mem_union_right
                simp only [leftKiller, rightOpts_mk]
                exact Finset.mem_image_of_mem (k + ·) (Finset.mem_singleton_self _)
              · rw [winsLeft_iff]
                push Not
                refine ⟨?_, ?_⟩
                · rw [isLeftEndLike_add]
                  intro h
                  simp at h
                · intro v hv
                  rw [leftOpts_add, Finset.mem_union] at hv
                  rcases hv with hv | hv
                  · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hv
                    have hbk' := formalBirthday_lt_of_mem_left hk'
                    rw [winsRight_iff]
                    right
                    refine ⟨k' + leftKiller n, ?_, ih.1 k' (by omega)⟩
                    rw [rightOpts_add]
                    apply Finset.mem_union_right
                    rw [rightOpts_mk]
                    exact Finset.mem_image_of_mem (k' + ·) (Finset.mem_singleton_self _)
                  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
                    rw [leftOpts_mk, Finset.mem_singleton] at hw
                    subst hw
                    rw [add_zero, winsRight_iff, ← mk_eta k, isRightEndLike_mk]
                    exact Or.inl (Or.inl hkR)
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
            simp only [leftKiller, leftOpts_mk, Finset.mem_singleton] at hw
            subst hw
            exact ih.2 K hnK
    have h1' : ∀ K : AugGame, 2 * K.formalBirthday ≤ n + 1 →
        ¬ (K + leftKiller (n + 1)).winsLeft :=
      fun K hnK ↦ h1 K.formalBirthday K (le_refl _) hnK
    refine ⟨h1', ?_⟩
    intro K hnK
    rw [winsRight_iff]
    right
    by_cases hKR : K.rightOpts.Nonempty
    · obtain ⟨y, hy⟩ := hKR
      have hby := formalBirthday_lt_of_mem_right hy
      refine ⟨y + leftKiller (n + 1), ?_, h1' y (by omega)⟩
      rw [rightOpts_add]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + leftKiller (n + 1)) hy)
    · rw [Finset.not_nonempty_iff_eq_empty] at hKR
      refine ⟨K + mk {0} {leftKiller n} false false, ?_, ?_⟩
      · rw [rightOpts_add]
        apply Finset.mem_union_right
        simp only [leftKiller, rightOpts_mk]
        exact Finset.mem_image_of_mem (K + ·) (Finset.mem_singleton_self _)
      · rw [winsLeft_iff]
        push Not
        refine ⟨?_, ?_⟩
        · rw [isLeftEndLike_add]
          intro h
          simp at h
        · intro v hv
          rw [leftOpts_add, Finset.mem_union] at hv
          rcases hv with hv | hv
          · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hv
            have hbk' := formalBirthday_lt_of_mem_left hk'
            rw [winsRight_iff]
            right
            refine ⟨k' + leftKiller n, ?_, ih.1 k' (by omega)⟩
            rw [rightOpts_add]
            apply Finset.mem_union_right
            rw [rightOpts_mk]
            exact Finset.mem_image_of_mem (k' + ·) (Finset.mem_singleton_self _)
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            rw [leftOpts_mk, Finset.mem_singleton] at hw
            subst hw
            rw [add_zero, winsRight_iff, ← mk_eta K, isRightEndLike_mk]
            exact Or.inl (Or.inl hKR)

/-- For every `K : AugGame` and `m ≥ 2 * K.formalBirthday`, `K + leftKiller m` is a
Right win (`winsRight ∧ ¬ winsLeft`). -/
theorem wins_add_leftKiller {K : AugGame} {m : ℕ}
    (hm : 2 * K.formalBirthday ≤ m) :
    (K + leftKiller m).winsRight ∧ ¬ (K + leftKiller m).winsLeft :=
  ⟨(wins_killer_all m).2 K (by omega), (wins_killer_all m).1 K hm⟩

/-- For every `K : AugGame` and `m ≥ 2 * K.formalBirthday`, `K + rightKiller m` is a
Left win (`winsLeft ∧ ¬ winsRight`). -/
theorem wins_add_rightKiller {K : AugGame} {m : ℕ}
    (hm : 2 * K.formalBirthday ≤ m) :
    (K + rightKiller m).winsLeft ∧ ¬ (K + rightKiller m).winsRight := by
  have h := wins_add_leftKiller (K := conj K) (by simpa using hm)
  have h1 : (conj (conj K + leftKiller m)).winsLeft := (winsLeft_conj_iff _).mpr h.1
  have h2 : ¬ (conj (conj K + leftKiller m)).winsRight :=
    fun hw ↦ h.2 ((winsRight_conj_iff _).mp hw)
  unfold rightKiller
  rw [conj_add, conj_conj] at h1 h2
  exact ⟨h1, h2⟩

/-- **Left Outcome Separation Lemma**: if `A ≱[U] B` over a misère universe `U`, there exists
`Z ∈ U` such that `B + Z` is a Left-first win while `A + Z` is not. -/
theorem exists_left_separator {U : MisereUniverse} {A B : AugGame}
    (h : ¬ MisereLE U A B) :
    ∃ Z ∈ U, (B + Z).winsLeft ∧ ¬ (A + Z).winsLeft := by
  simp only [MisereLE, not_forall] at h
  obtain ⟨X, hX, hnot⟩ := h
  rw [outcome_le_iff, not_and_or] at hnot
  rcases hnot with hL | hR
  · rw [not_imp] at hL
    exact ⟨X, hX, hL.1, hL.2⟩
  · rw [not_imp] at hR
    let m := 2 * max (A + X).formalBirthday (B + X).formalBirthday
    let Z := mk {X} {X + leftKiller m} false false
    have hZU : Z ∈ U := U.dicotic_mem ⟨X, Finset.mem_singleton_self X⟩
      ⟨X + leftKiller m, Finset.mem_singleton_self _⟩
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hX)
      (fun v hv ↦ by
        rw [Finset.mem_singleton.mp hv]
        exact U.add_mem hX (leftKiller_mem U m))
    refine ⟨Z, hZU, ?_, ?_⟩
    · rw [winsLeft_iff]
      right
      refine ⟨B + X, ?_, hR.2⟩
      rw [leftOpts_add]
      apply Finset.mem_union_right
      rw [leftOpts_mk]
      exact Finset.mem_image_of_mem (B + ·) (Finset.mem_singleton_self X)
    · rw [winsLeft_iff]
      push Not
      refine ⟨?_, ?_⟩
      · rw [isLeftEndLike_add]
        intro hEnd
        simp [Z] at hEnd
      · intro u hu
        rw [leftOpts_add, Finset.mem_union] at hu
        rcases hu with hu | hu
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
          rw [winsRight_iff]
          right
          refine ⟨(a + X) + leftKiller m, ?_, ?_⟩
          · rw [add_assoc, rightOpts_add]
            apply Finset.mem_union_right
            rw [rightOpts_mk]
            exact Finset.mem_image_of_mem (a + ·) (Finset.mem_singleton_self (X + leftKiller m))
          · have hba : (a + X).formalBirthday ≤ (A + X).formalBirthday := by
              have hmem : a + X ∈ (A + X).leftOpts := by
                rw [leftOpts_add]
                exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + X) ha)
              exact le_of_lt (formalBirthday_lt_of_mem_left hmem)
            have hm' : 2 * (a + X).formalBirthday ≤ m := by
              have := le_max_left (A + X).formalBirthday (B + X).formalBirthday
              omega
            exact (wins_add_leftKiller hm').2
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
          rw [leftOpts_mk, Finset.mem_singleton] at hz
          subst hz
          exact hR.1

/-- **Right Outcome Separation Lemma**: if `A ≱[U] B` over a misère universe `U`, there exists
`W ∈ U` such that `A + W` is a Right-first win while `B + W` is not. -/
theorem exists_right_separator {U : MisereUniverse} {A B : AugGame}
    (h : ¬ MisereLE U A B) :
    ∃ W ∈ U, (A + W).winsRight ∧ ¬ (B + W).winsRight := by
  have h' : ¬ MisereLE U (conj B) (conj A) := by
    rwa [misereLE_conj_iff U.conjClosed]
  obtain ⟨Z, hZU, hLZ, hnotLZ⟩ := exists_left_separator h'
  refine ⟨conj Z, U.conj_mem hZU, ?_, ?_⟩
  · rw [← winsLeft_conj_iff, conj_add, conj_conj]; exact hLZ
  · rw [← winsLeft_conj_iff, conj_add, conj_conj]; exact hnotLZ

/-- Condition (a) of Siegel's Comparison Theorem: over any misère universe `U`, `G ≥[U] H` implies
Left `U`-maintenance for all augmented forms `G, H`. -/
theorem isLeftMaintained_of_misereLE {U : MisereUniverse} {G H : AugGame}
    (h : MisereLE U G H) : IsLeftMaintained U G H := by
  intro g' hg'
  by_contra hnone
  push Not at hnone
  obtain ⟨hnoH, hnoG⟩ := hnone
  choose W hWU hWg' hWh using fun (h' : {h' // h' ∈ H.rightOpts}) ↦
    exists_right_separator (hnoH h'.val h'.property)
  choose Z hZU hZH hZg'' using fun (g'' : {g'' // g'' ∈ g'.leftOpts}) ↦
    exists_left_separator (hnoG g''.val g''.property)
  let mL := H.rightOpts.attach.sup (fun h' ↦ (g' + W h').formalBirthday)
  let mR := g'.leftOpts.attach.sup (fun g'' ↦ (g' + Z g'').formalBirthday)
  let m := 2 * max (max g'.formalBirthday H.formalBirthday) (max mL mR) + 2
  let TL : Finset AugGame :=
    insert (leftKiller m)
      ((g'.leftOpts.attach.image (fun g'' ↦ Z g'' + leftKiller m)) ∪
        (H.rightOpts.attach.image W))
  let TR : Finset AugGame :=
    insert (rightKiller m) (g'.leftOpts.attach.image Z)
  let T := mk TL TR false false
  have hTU : T ∈ U := by
    refine U.dicotic_mem ⟨leftKiller m, Finset.mem_insert_self _ _⟩
      ⟨rightKiller m, Finset.mem_insert_self _ _⟩ ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact leftKiller_mem U m
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨g'', _, rfl⟩ := Finset.mem_image.mp hx
          exact U.add_mem (hZU g'') (leftKiller_mem U m)
        · obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hx
          exact hWU h'
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact rightKiller_mem U m
      · obtain ⟨g'', _, rfl⟩ := Finset.mem_image.mp hy
        exact hZU g''
  have hRGT : (G + T).winsRight := by
    rw [winsRight_iff]
    right
    refine ⟨g' + T, ?_, ?_⟩
    · rw [rightOpts_add]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem (· + T) hg')
    · rw [winsLeft_iff]
      push Not
      refine ⟨?_, ?_⟩
      · rw [isLeftEndLike_add]
        intro hEnd
        have hTL := hEnd.2
        simp only [T, isLeftEndLike_mk, Bool.false_eq_true, or_false] at hTL
        exact (Finset.insert_nonempty _ _).ne_empty hTL
      · intro u hu
        rw [leftOpts_add, Finset.mem_union] at hu
        rcases hu with hu | hu
        · obtain ⟨g'', hg'', rfl⟩ := Finset.mem_image.mp hu
          rw [winsRight_iff]
          right
          refine ⟨g'' + Z ⟨g'', hg''⟩, ?_, hZg'' ⟨g'', hg''⟩⟩
          rw [rightOpts_add]
          apply Finset.mem_union_right
          rw [rightOpts_mk]
          apply Finset.mem_image_of_mem (g'' + ·)
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image_of_mem Z (Finset.mem_attach _ ⟨g'', hg''⟩)
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
          rw [leftOpts_mk] at ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · have hm' : 2 * g'.formalBirthday ≤ m := by
              have := le_max_left (max g'.formalBirthday H.formalBirthday) (max mL mR)
              have := le_max_left g'.formalBirthday H.formalBirthday
              omega
            exact (wins_add_leftKiller hm').1
          · rcases Finset.mem_union.mp ht with ht | ht
            · obtain ⟨g'', _, rfl⟩ := Finset.mem_image.mp ht
              rw [← add_assoc]
              have hle : (g' + Z g'').formalBirthday ≤ mR :=
                Finset.le_sup (f := fun x ↦ (g' + Z x).formalBirthday) (Finset.mem_attach _ g'')
              have hm' : 2 * (g' + Z g'').formalBirthday ≤ m := by
                have := le_max_right (max g'.formalBirthday H.formalBirthday) (max mL mR)
                have := le_max_right mL mR
                omega
              exact (wins_add_leftKiller hm').1
            · obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp ht
              exact hWg' h'
  have hnotRHT : ¬ (H + T).winsRight := by
    rw [winsRight_iff]
    push Not
    refine ⟨?_, ?_⟩
    · rw [isRightEndLike_add]
      intro hEnd
      have hTR := hEnd.2
      simp only [T, isRightEndLike_mk, Bool.false_eq_true, or_false] at hTR
      exact (Finset.insert_nonempty _ _).ne_empty hTR
    · intro u hu
      rw [rightOpts_add, Finset.mem_union] at hu
      rcases hu with hu | hu
      · obtain ⟨h', hh', rfl⟩ := Finset.mem_image.mp hu
        rw [winsLeft_iff]
        right
        refine ⟨h' + W ⟨h', hh'⟩, ?_, hWh ⟨h', hh'⟩⟩
        rw [leftOpts_add]
        apply Finset.mem_union_right
        rw [leftOpts_mk]
        apply Finset.mem_image_of_mem (h' + ·)
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_right
        exact Finset.mem_image_of_mem W (Finset.mem_attach _ ⟨h', hh'⟩)
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
        rw [rightOpts_mk] at ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · have hm' : 2 * H.formalBirthday ≤ m := by
            have := le_max_left (max g'.formalBirthday H.formalBirthday) (max mL mR)
            have := le_max_right g'.formalBirthday H.formalBirthday
            omega
          exact (wins_add_rightKiller hm').1
        · obtain ⟨g'', _, rfl⟩ := Finset.mem_image.mp ht
          exact hZH g''
  exact hnotRHT ((outcome_le_iff.mp (h T hTU)).2 hRGT)

/-- Condition (b) of Siegel's Comparison Theorem: over any misère universe `U`, `G ≥[U] H` implies
Right `U`-maintenance for all augmented forms `G, H`. -/
theorem isRightMaintained_of_misereLE {U : MisereUniverse} {G H : AugGame}
    (h : MisereLE U G H) : IsRightMaintained U G H := by
  rw [← conj_conj G, ← conj_conj H, isRightMaintained_conj_iff U.conjClosed]
  exact isLeftMaintained_of_misereLE ((misereLE_conj_iff U.conjClosed).mpr h)

/-- **Siegel's Comparison Theorem ($\Rightarrow$)**: over any misère universe `U`, `G ≥[U] H`
implies Left and Right `U`-maintenance and the Left and Right end-like strength provisos
for all augmented forms `G, H`. -/
theorem maintained_and_strong_of_misereLE {U : MisereUniverse} {G H : AugGame}
    (h : MisereLE U G H) :
    IsLeftMaintained U G H ∧ IsRightMaintained U G H ∧
      (H.IsLeftEndLike → IsLeftStrong U G) ∧ (G.IsRightEndLike → IsRightStrong U H) :=
  ⟨isLeftMaintained_of_misereLE h,
    isRightMaintained_of_misereLE h,
    isLeftStrong_of_misereLE h, isRightStrong_of_misereLE h⟩

/-- **Siegel's Comparison Theorem**: over any misère universe `U` and any augmented forms `G, H`,
`G ≥[U] H` holds if and only if `G` and `H` satisfy Left and Right `U`-maintenance and the
Left/Right end-like strength provisos. -/
theorem misereLE_iff {U : MisereUniverse} {G H : AugGame} :
    MisereLE U G H ↔
      IsLeftMaintained U G H ∧ IsRightMaintained U G H ∧
        (H.IsLeftEndLike → IsLeftStrong U G) ∧ (G.IsRightEndLike → IsRightStrong U H) :=
  ⟨maintained_and_strong_of_misereLE, fun ⟨hML, hMR, hSL, hSR⟩ ↦
    misereLE_of_maintained_and_strong U.hereditary hML hMR hSL hSR⟩

end AugGame

end SetTheory
