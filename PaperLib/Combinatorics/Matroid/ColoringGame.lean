module

public import PaperLib.Combinatorics.Matroid.Coloring

import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Sequential Coloring Games on Matroid Systems

This module develops two-player sequential coloring games on heterogeneous matroid systems
`M : C → Matroid α` over a ground subset `E : Set α`, proved under standard Lean axioms:

- **Sequential play-history primitives**: `Matroid.playColoredSet`, `Matroid.playColorClass`, and
  `Matroid.IsLegalColoringMove` for move histories `h : List (α × C)`.
- **Indicated coloring game and Lasoń's theorem (Lasoń, 2014)**: `Matroid.IndicatedColoringWins`,
  `Matroid.HasCooperativeIndicatedColoring`, explicit strategy play `Matroid.indicatedPlayFrom` and
  `Matroid.indicatedPlay` with Zermelo equivalence
  `Matroid.hasCooperativeIndicatedColoring_iff_exists_strategy`, and
  `Matroid.hasCooperativeIndicatedColoring_iff_hasCooperativeColoring` proving equivalence with
  offline cooperative colorability on finite matroid systems via minimal tight sets and rank
  submodularity.
- **Maker–Breaker coloring game and Lasoń's two-cover criterion (Lasoń, 2017)**:
  `Matroid.GameColoringWins`, `Matroid.HasCooperativeGameColoring`, explicit strategy play
  `Matroid.gamePlayFrom` and `Matroid.gamePlay` with Zermelo equivalence
  `Matroid.hasCooperativeGameColoring_iff_exists_strategy`, basis-exchange pairing theorem
  `Matroid.hasCooperativeGameColoring_of_two_cover` for `2`-coverings by independent sets, and the
  `4`-element dihedral parallel-pair counterexample
  `Matroid.exists_hasCooperativeColoring_not_hasCooperativeGameColoring`.

## Main declarations

- `Matroid.playColoredSet`, `Matroid.playColorClass`, `Matroid.IsLegalColoringMove`.
- `Matroid.IndicatedColoringWins`, `Matroid.HasCooperativeIndicatedColoring`,
  `Matroid.IsAdmissibleIndicatedReply`, `Matroid.indicatedPlayFrom`, `Matroid.indicatedPlay`,
  `Matroid.hasCooperativeIndicatedColoring_iff_exists_strategy`,
  `Matroid.HasCooperativeIndicatedColoring.hasCooperativeColoring`,
  `Matroid.hasCooperativeIndicatedColoring_iff_hasCooperativeColoring`.
- `Matroid.GameColoringWins`, `Matroid.GameColoringWinsAnn`, `Matroid.GameColoringWinsBen`,
  `Matroid.HasCooperativeGameColoring`, `Matroid.IsAdmissibleGameReply`,
  `Matroid.gamePlayFrom`, `Matroid.gamePlay`,
  `Matroid.hasCooperativeGameColoring_iff_exists_strategy`,
  `Matroid.HasCooperativeGameColoring.hasCooperativeColoring`,
  `Matroid.HasCooperativeGameColoring.hasCooperativeIndicatedColoring`,
  `Matroid.hasCooperativeGameColoring_of_two_cover`,
  `Matroid.exists_hasCooperativeColoring_not_hasCooperativeGameColoring`.

## References

* Tomasz Bartnicki, Sebastian Czerwiński, Jarosław Grytczuk, Zofia Miechowicz, *Cooperative
  coloring of matroids*, arXiv:2303.08776 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped BigOperators Function

namespace Matroid

/-! ### 1. Shared Sequential Play-History Primitives -/

section PlayHistory

variable {α C : Type*}

/-- The set of ground elements already colored along a sequential move history `h : List (α × C)`.
-/
def playColoredSet (h : List (α × C)) : Set α :=
  {e : α | ∃ c : C, (e, c) ∈ h}

theorem playColoredSet_def (h : List (α × C)) :
    playColoredSet h = {e : α | ∃ c : C, (e, c) ∈ h} := by rfl

@[simp, grind =]
theorem mem_playColoredSet_iff {h : List (α × C)} {e : α} :
    e ∈ playColoredSet h ↔ ∃ c : C, (e, c) ∈ h := Iff.rfl

@[simp]
theorem playColoredSet_nil : playColoredSet ([] : List (α × C)) = ∅ := by
  ext e; simp

@[simp]
theorem playColoredSet_cons (p : α × C) (h : List (α × C)) :
    playColoredSet (p :: h) = insert p.1 (playColoredSet h) := by
  ext e
  simp only [mem_playColoredSet_iff, List.mem_cons, mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hEq | hmem⟩
    · exact Or.inl (congrArg Prod.fst hEq)
    · exact Or.inr ⟨c, hmem⟩
  · rintro (rfl | ⟨c, hmem⟩)
    · exact ⟨p.2, Or.inl (Prod.eta p).symm⟩
    · exact ⟨c, Or.inr hmem⟩

@[simp]
theorem playColoredSet_append (h₁ h₂ : List (α × C)) :
    playColoredSet (h₁ ++ h₂) = playColoredSet h₁ ∪ playColoredSet h₂ := by
  ext e; simp [exists_or]

/-- The set of elements colored along any finite move history `h` is finite. -/
theorem playColoredSet_finite (h : List (α × C)) : (playColoredSet h).Finite := by
  induction h with
  | nil => simp
  | cons p _ ih => rw [playColoredSet_cons]; exact ih.insert p.1

/-- The set of elements assigned color `c : C` along a sequential move history `h : List (α × C)`.
-/
def playColorClass (h : List (α × C)) (c : C) : Set α :=
  {e : α | (e, c) ∈ h}

theorem playColorClass_def (h : List (α × C)) (c : C) :
    playColorClass h c = {e : α | (e, c) ∈ h} := by rfl

@[simp, grind =]
theorem mem_playColorClass_iff {h : List (α × C)} {c : C} {e : α} :
    e ∈ playColorClass h c ↔ (e, c) ∈ h := Iff.rfl

@[simp]
theorem playColorClass_nil (c : C) : playColorClass ([] : List (α × C)) c = ∅ := by
  ext e; simp

@[simp]
theorem playColorClass_cons [DecidableEq C] (p : α × C) (h : List (α × C)) (c : C) :
    playColorClass (p :: h) c =
      if p.2 = c then insert p.1 (playColorClass h c) else playColorClass h c := by
  ext e
  split_ifs with hpc
  · simp only [mem_playColorClass_iff, List.mem_cons, mem_insert_iff]
    refine ⟨fun h' ↦ h'.elim (fun hEq ↦ Or.inl (congrArg Prod.fst hEq)) Or.inr, ?_⟩
    rintro (rfl | hmem)
    · exact Or.inl (Prod.ext rfl hpc.symm)
    · exact Or.inr hmem
  · simp only [mem_playColorClass_iff, List.mem_cons]
    exact ⟨fun h' ↦ h'.elim (fun hEq ↦ (hpc (congrArg Prod.snd hEq).symm).elim) id, Or.inr⟩

@[simp]
theorem playColorClass_append (h₁ h₂ : List (α × C)) (c : C) :
    playColorClass (h₁ ++ h₂) c = playColorClass h₁ c ∪ playColorClass h₂ c := by
  ext e; simp

/-- Every color class of `h` is contained in `playColoredSet h`. -/
theorem playColorClass_subset_playColoredSet (h : List (α × C)) (c : C) :
    playColorClass h c ⊆ playColoredSet h :=
  fun _ he ↦ ⟨c, he⟩

/-- Each color class of a finite move history `h` is finite. -/
theorem playColorClass_finite (h : List (α × C)) (c : C) : (playColorClass h c).Finite :=
  (playColoredSet_finite h).subset (playColorClass_subset_playColoredSet h c)

/-- The union of all color classes of `h` equals `playColoredSet h`. -/
@[simp]
theorem iUnion_playColorClass (h : List (α × C)) :
    (⋃ c : C, playColorClass h c) = playColoredSet h := by
  ext e; simp

private lemma playColoredSet_snoc (h : List (α × C)) (e : α) (c : C) :
    playColoredSet (h ++ [(e, c)]) = insert e (playColoredSet h) := by
  ext x; simp

private lemma playColorClass_snoc_eq (h : List (α × C)) (e : α) (c : C) :
    playColorClass (h ++ [(e, c)]) c = insert e (playColorClass h c) := by
  classical
  ext x; simp

private lemma playColorClass_snoc_of_ne (h : List (α × C)) (e : α) {c₀ c : C} (hne : c₀ ≠ c) :
    playColorClass (h ++ [(e, c₀)]) c = playColorClass h c := by
  classical
  ext x; simp [hne]

private lemma ncard_sdiff_playColoredSet_snoc_lt {E : Set α} (hE : E.Finite) (h : List (α × C))
    {e : α} (heE : e ∈ E) (heU : e ∉ playColoredSet h) (c : C) :
    (E \ playColoredSet (h ++ [(e, c)])).ncard < (E \ playColoredSet h).ncard := by
  refine ncard_lt_ncard ⟨fun x hx ↦ ⟨hx.1, fun hcol ↦ hx.2 ?_⟩, fun hsub ↦ ?_⟩ hE.sdiff
  · rw [playColoredSet_snoc]; exact mem_insert_of_mem e hcol
  · exact (hsub ⟨heE, heU⟩).2 (by rw [playColoredSet_snoc]; exact mem_insert e _)

private lemma indep_playColorClass_snoc {M : C → Matroid α} {h : List (α × C)}
    (hind : ∀ c : C, (M c).Indep (playColorClass h c)) {e : α} {c₀ : C}
    (he : (M c₀).Indep (insert e (playColorClass h c₀))) (c : C) :
    (M c).Indep (playColorClass (h ++ [(e, c₀)]) c) := by
  by_cases hEq : c₀ = c
  · subst hEq; rwa [playColorClass_snoc_eq]
  · rw [playColorClass_snoc_of_ne h e hEq]; exact hind c

private lemma hasCooperativeColoring_of_cov {M : C → Matroid α} {E : Set α} {h : List (α × C)}
    (hcov : E ⊆ playColoredSet h) (hind : ∀ c : C, (M c).Indep (playColorClass h c)) :
    HasCooperativeColoring M E := by
  simp only [hasCooperativeColoring_iff, isCooperativeColoring_iff]
  let f : E → C := fun x ↦ Classical.choose (mem_playColoredSet_iff.mp (hcov x.property))
  refine ⟨f, fun c ↦ (hind c).subset fun e ⟨heE, hfe⟩ ↦ ?_⟩
  have hspec : (e, f ⟨e, heE⟩) ∈ h := Classical.choose_spec (mem_playColoredSet_iff.mp (hcov heE))
  rwa [hfe] at hspec

/-- A move `(e, c)` is legal at history `h` for the matroid system `M : C → Matroid α` on `E` if
`e` is an uncolored element of `E` whose addition to color class `c` preserves independence in
`M c`. -/
def IsLegalColoringMove (M : C → Matroid α) (E : Set α) (h : List (α × C)) (e : α) (c : C) :
    Prop :=
  e ∈ E ∧ e ∉ playColoredSet h ∧ (M c).Indep (insert e (playColorClass h c))

theorem isLegalColoringMove_def (M : C → Matroid α) (E : Set α) (h : List (α × C)) (e : α)
    (c : C) :
    IsLegalColoringMove M E h e c ↔
      e ∈ E ∧ e ∉ playColoredSet h ∧ (M c).Indep (insert e (playColorClass h c)) := Iff.rfl

@[simp, grind =]
theorem isLegalColoringMove_iff {M : C → Matroid α} {E : Set α} {h : List (α × C)} {e : α}
    {c : C} :
    IsLegalColoringMove M E h e c ↔
      e ∈ E ∧ e ∉ playColoredSet h ∧ (M c).Indep (insert e (playColorClass h c)) := Iff.rfl

end PlayHistory

/-! ### 2. Indicated Coloring Game, Zermelo Strategy Equivalence, and Lasoń's Theorem -/

section IndicatedColoring

variable {α : Type*}

/-- Inductive game-tree winning predicate for Ann in the **indicated coloring game** on a matroid
system `M : C → Matroid α` over `E : Set α` starting from move history `h : List (α × C)`:
Ann wins if `E` is already colored, or if she can indicate an uncolored element `e ∈ E` admitting
at least one legal color and win against every legal color choice `c : C` by Ben. -/
inductive IndicatedColoringWins {C : Type*} (M : C → Matroid α) (E : Set α) :
    List (α × C) → Prop where
  | done {h : List (α × C)} (hcov : E ⊆ playColoredSet h) :
      IndicatedColoringWins M E h
  | step {h : List (α × C)} (e : α) (heE : e ∈ E) (heU : e ∉ playColoredSet h)
      (hex : ∃ c : C, (M c).Indep (insert e (playColorClass h c)))
      (hall : ∀ c : C, (M c).Indep (insert e (playColorClass h c)) →
        IndicatedColoringWins M E (h ++ [(e, c)])) :
      IndicatedColoringWins M E h

/-- A matroid system `M : C → Matroid α` has a **cooperative indicated coloring** on `E` if Ann
has a winning game tree from the empty history `[]`. -/
def HasCooperativeIndicatedColoring {C : Type*} (M : C → Matroid α) (E : Set α) : Prop :=
  IndicatedColoringWins M E []

theorem hasCooperativeIndicatedColoring_def {C : Type*} (M : C → Matroid α) (E : Set α) :
    HasCooperativeIndicatedColoring M E ↔ IndicatedColoringWins M E [] := Iff.rfl

@[simp, grind =]
theorem hasCooperativeIndicatedColoring_iff {C : Type*} {M : C → Matroid α} {E : Set α} :
    HasCooperativeIndicatedColoring M E ↔ IndicatedColoringWins M E [] := Iff.rfl

/-- A Ben reply strategy `τ` in the indicated coloring game is **admissible** if whenever Ann
indicates an element `e` admitting at least one legal color at history `h`, Ben selects a legal
color for `e`. -/
def IsAdmissibleIndicatedReply {C : Type*} (M : C → Matroid α) (E : Set α)
    (τ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C) : Prop :=
  ∀ (h : List (α × C)) (e : α) (hex : ∃ c : C, IsLegalColoringMove M E h e c),
    IsLegalColoringMove M E h e (τ h e hex)

theorem isAdmissibleIndicatedReply_def {C : Type*} (M : C → Matroid α) (E : Set α)
    (τ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C) :
    IsAdmissibleIndicatedReply M E τ ↔
      ∀ (h : List (α × C)) (e : α) (hex : ∃ c : C, IsLegalColoringMove M E h e c),
        IsLegalColoringMove M E h e (τ h e hex) := Iff.rfl

@[simp, grind =]
theorem isAdmissibleIndicatedReply_iff {C : Type*} {M : C → Matroid α} {E : Set α}
    {τ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C} :
    IsAdmissibleIndicatedReply M E τ ↔
      ∀ (h : List (α × C)) (e : α) (hex : ∃ c : C, IsLegalColoringMove M E h e c),
        IsLegalColoringMove M E h e (τ h e hex) := Iff.rfl

/-- Advance `n` rounds of the indicated coloring game from history `h` under Ann strategy
`σ : List (α × C) → α` and Ben reply strategy `τ`. -/
noncomputable def indicatedPlayFrom {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α)
    (τ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C) :
    ℕ → List (α × C) → List (α × C)
  | 0, h => h
  | n + 1, h =>
    @ite _ (E ⊆ playColoredSet h) (Classical.propDecidable _) h
      (@dite _ (∃ c : C, IsLegalColoringMove M E h (σ h) c) (Classical.propDecidable _)
        (fun hex ↦ indicatedPlayFrom M E σ τ n (h ++ [(σ h, τ h (σ h) hex)]))
        (fun _ ↦ h))

@[simp]
theorem indicatedPlayFrom_zero {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α)
    (τ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C)
    (h : List (α × C)) :
    indicatedPlayFrom M E σ τ 0 h = h := by rfl

/-- Advance `n` rounds of the indicated coloring game from the initial empty history `[]`. -/
noncomputable def indicatedPlay {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α)
    (τ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C)
    (n : ℕ) : List (α × C) :=
  indicatedPlayFrom M E σ τ n []

theorem indicatedPlay_def {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α)
    (τ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C)
    (n : ℕ) :
    indicatedPlay M E σ τ n = indicatedPlayFrom M E σ τ n [] := by rfl

@[simp]
theorem indicatedPlay_apply {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α)
    (τ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C)
    (n : ℕ) :
    indicatedPlay M E σ τ n = indicatedPlayFrom M E σ τ n [] := by rfl

private lemma indicatedColoringWins_exists_step {C : Type*} {M : C → Matroid α} {E : Set α}
    {h : List (α × C)} (hw : IndicatedColoringWins M E h) (hnot : ¬ E ⊆ playColoredSet h) :
    ∃ e : α, (∃ c : C, IsLegalColoringMove M E h e c) ∧
      ∀ c : C, IsLegalColoringMove M E h e c → IndicatedColoringWins M E (h ++ [(e, c)]) := by
  rcases hw with ⟨hcov⟩ | ⟨e, heE, heU, ⟨c₀, hc₀⟩, hall⟩
  · exact (hnot hcov).elim
  · exact ⟨e, ⟨c₀, heE, heU, hc₀⟩, fun c hc ↦ hall c hc.2.2⟩

private lemma indicatedPlayFrom_congr_of_lt_length {C : Type*} {M : C → Matroid α} {E : Set α}
    {σ : List (α × C) → α}
    {τ₁ τ₂ : ∀ (h : List (α × C)) (e : α), (∃ c : C, IsLegalColoringMove M E h e c) → C}
    {k : ℕ} (hEq : ∀ (h : List (α × C)) (e : α) (hex : ∃ c : C, IsLegalColoringMove M E h e c),
      k < h.length → τ₁ h e hex = τ₂ h e hex) :
    ∀ (n : ℕ) (h : List (α × C)), k < h.length →
      indicatedPlayFrom M E σ τ₁ n h = indicatedPlayFrom M E σ τ₂ n h
  | 0, _, _ => rfl
  | n + 1, h, hlen => by
    classical
    simp only [indicatedPlayFrom]
    split_ifs with hcov hex
    · rfl
    · rw [hEq h (σ h) hex hlen]
      refine indicatedPlayFrom_congr_of_lt_length hEq n _ ?_
      rw [List.length_append, List.length_singleton]; omega
    · rfl

private lemma indicatedColoringWins_of_forall_reply {C : Type*} {M : C → Matroid α} {E : Set α}
    {σ : List (α × C) → α} :
    ∀ {n : ℕ} {h : List (α × C)},
      (∀ τ, IsAdmissibleIndicatedReply M E τ →
        E ⊆ playColoredSet (indicatedPlayFrom M E σ τ n h)) →
      IndicatedColoringWins M E h
  | 0, h, hyp =>
    IndicatedColoringWins.done
      (hyp (fun _ _ hex ↦ Classical.choose hex) (fun _ _ hex ↦ Classical.choose_spec hex))
  | n + 1, h, hyp => by
    classical
    by_cases hcov : E ⊆ playColoredSet h
    · exact IndicatedColoringWins.done hcov
    · have hex : ∃ c : C, IsLegalColoringMove M E h (σ h) c := by
        by_contra hno
        have hwin := hyp (fun _ _ hex ↦ Classical.choose hex)
          (fun _ _ hex ↦ Classical.choose_spec hex)
        simp only [indicatedPlayFrom, hcov, ↓reduceIte, hno, ↓reduceDIte] at hwin
      have ⟨c₀, heE, heU, hc₀⟩ := hex
      refine IndicatedColoringWins.step (σ h) heE heU ⟨c₀, hc₀⟩ fun c hc ↦
        indicatedColoringWins_of_forall_reply (σ := σ) (n := n) fun τ hτ ↦ ?_
      let τ' : ∀ (h₁ : List (α × C)) (e₁ : α),
          (∃ c₁ : C, IsLegalColoringMove M E h₁ e₁ c₁) → C :=
        fun h₁ e₁ hex₁ ↦ if h₁ = h ∧ e₁ = σ h then c else τ h₁ e₁ hex₁
      have hτ' : IsAdmissibleIndicatedReply M E τ' := fun h₁ e₁ hex₁ ↦ by
        dsimp only [τ']
        split_ifs with hEq
        · exact ⟨hEq.2 ▸ heE, hEq.1.symm ▸ hEq.2 ▸ heU, hEq.1.symm ▸ hEq.2 ▸ hc⟩
        · exact hτ h₁ e₁ hex₁
      have hwin := hyp τ' hτ'
      simp only [indicatedPlayFrom, hcov, ↓reduceIte, hex, ↓reduceDIte] at hwin
      have hτ'_at : τ' h (σ h) hex = c := by simp [τ']
      rw [hτ'_at] at hwin
      have hcongr : indicatedPlayFrom M E σ τ' n (h ++ [(σ h, c)]) =
          indicatedPlayFrom M E σ τ n (h ++ [(σ h, c)]) :=
        indicatedPlayFrom_congr_of_lt_length (k := h.length)
          (fun h₁ _ _ hlt ↦ by
            have hne : h₁ ≠ h := fun hEq ↦ by subst hEq; omega
            simp [τ', hne])
          n _ (by rw [List.length_append, List.length_singleton]; omega)
      rwa [hcongr] at hwin

/-- **Zermelo Equivalence for the Indicated Coloring Game**: on a nonempty ground type `α` and a
finite subset `E ⊆ α`, `HasCooperativeIndicatedColoring M E` holds if and only if Ann has a
history-based strategy `σ : List (α × C) → α` that colors all of `E` within `E.ncard` rounds
against every admissible Ben reply strategy `τ`. -/
theorem hasCooperativeIndicatedColoring_iff_exists_strategy {C : Type*} [Nonempty α]
    (M : C → Matroid α) {E : Set α} (hE : E.Finite) :
    HasCooperativeIndicatedColoring M E ↔
      ∃ σ : List (α × C) → α, ∀ τ, IsAdmissibleIndicatedReply M E τ →
        E ⊆ playColoredSet (indicatedPlay M E σ τ E.ncard) := by
  classical
  refine ⟨fun hwin ↦ ?_, fun ⟨σ, hσ⟩ ↦ indicatedColoringWins_of_forall_reply hσ⟩
  let σ : List (α × C) → α := fun h ↦
    if hcov : E ⊆ playColoredSet h then Classical.arbitrary α
    else if hw : IndicatedColoringWins M E h then
      Classical.choose (indicatedColoringWins_exists_step hw hcov)
    else Classical.arbitrary α
  have hstep : ∀ (n : ℕ) (h : List (α × C)),
      (E \ playColoredSet h).ncard ≤ n → IndicatedColoringWins M E h →
      ∀ τ, IsAdmissibleIndicatedReply M E τ →
        E ⊆ playColoredSet (indicatedPlayFrom M E σ τ n h) := by
    intro n
    induction n with
    | zero =>
      intro h hle _ _ _
      exact sdiff_eq_empty.mp ((ncard_eq_zero (hs := hE.sdiff)).mp (Nat.eq_zero_of_le_zero hle))
    | succ n ih =>
      intro h hle hw τ hτ
      simp only [indicatedPlayFrom]
      split_ifs with hcov hex
      · exact hcov
      · have hσ_eq : σ h = Classical.choose (indicatedColoringWins_exists_step hw hcov) := by
          simp [σ, hcov, hw]
        have hspec := Classical.choose_spec (indicatedColoringWins_exists_step hw hcov)
        rw [← hσ_eq] at hspec
        have hleg := hτ h (σ h) hex
        have hlt := ncard_sdiff_playColoredSet_snoc_lt hE h hleg.1 hleg.2.1 (τ h (σ h) hex)
        exact ih _ (by omega) (hspec.2 _ hleg) τ hτ
      · have hσ_eq : σ h = Classical.choose (indicatedColoringWins_exists_step hw hcov) := by
          simp [σ, hcov, hw]
        have hspec := (Classical.choose_spec (indicatedColoringWins_exists_step hw hcov)).1
        rw [← hσ_eq] at hspec
        exact (hex hspec).elim
  exact ⟨σ, fun τ hτ ↦ hstep E.ncard [] (by simp) hwin τ hτ⟩

private lemma indicatedColoringWins_imp_hasCooperativeColoring {C : Type*} {M : C → Matroid α}
    {E : Set α} {h : List (α × C)} (hw : IndicatedColoringWins M E h)
    (hind : ∀ c : C, (M c).Indep (playColorClass h c)) :
    HasCooperativeColoring M E := by
  induction hw with
  | done hcov => exact hasCooperativeColoring_of_cov hcov hind
  | step _ _ _ hex _ ih =>
    obtain ⟨c₀, hc₀⟩ := hex
    exact ih c₀ hc₀ (indep_playColorClass_snoc hind hc₀)

/-- Every cooperative indicated coloring win on `E` yields an offline cooperative coloring on `E`.
-/
theorem HasCooperativeIndicatedColoring.hasCooperativeColoring {C : Type*}
    {M : C → Matroid α} {E : Set α} (h : HasCooperativeIndicatedColoring M E) :
    HasCooperativeColoring M E :=
  indicatedColoringWins_imp_hasCooperativeColoring h fun c ↦ by simp

private lemma restrict_contract_indep_iff {M : Matroid α} {I U S : Set α}
    (hI : M.Indep I) (hdisj : Disjoint U I) :
    ((M ／ I) ↾ U).Indep S ↔ S ⊆ U ∧ M.Indep (S ∪ I) := by
  rw [restrict_indep_iff, hI.contract_indep_iff]
  exact ⟨fun ⟨⟨_, hSU⟩, hSU'⟩ ↦ ⟨hSU', hSU⟩,
    fun ⟨hSU', hSU⟩ ↦ ⟨⟨hdisj.mono_left hSU', hSU⟩, hSU'⟩⟩

private lemma ncard_iUnion_le_sum_fin {t : ℕ} {Is : Fin t → Set α} :
    (⋃ i, Is i).ncard ≤ ∑ i : Fin t, (Is i).ncard := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hsplit : (⋃ i : Fin (m + 1), Is i) = Is 0 ∪ ⋃ i : Fin m, Is i.succ := by
      ext x; simp [Fin.exists_fin_succ]
    rw [hsplit, Fin.sum_univ_succ]
    exact (ncard_union_le _ _).trans (add_le_add_right (ih (Is := fun i ↦ Is i.succ)) _)

private lemma ncard_le_sum_rk_of_finUnion_indep {t : ℕ} {N : Fin t → Matroid α}
    [∀ i, (N i).Finite] {U Y : Set α} (hU : (finUnion N).Indep U) (hYU : Y ⊆ U) :
    Y.ncard ≤ ∑ i : Fin t, (N i).rk Y := by
  obtain ⟨Is, hIs, _, rfl⟩ := (finUnion_indep_iff_pairwiseDisjoint N).mp (hU.subset hYU)
  exact ncard_iUnion_le_sum_fin.trans (Finset.sum_le_sum fun i _ ↦
    (hIs i).rk_eq_ncard ▸ (N i).rk_mono (subset_iUnion Is i))

private lemma residual_contract_insert_rk_add_one {M : Matroid α} [M.Finite]
    {I U X : Set α} {e : α} (hI : M.Indep I) (hIe : M.Indep (insert e I))
    (hdisj : Disjoint U I) (heU : e ∈ U) (hXU : X ⊆ U \ {e}) :
    (((M ／ insert e I) ↾ (U \ {e})).rk X) + 1 = ((M ／ I) ↾ U).rk (insert e X) := by
  have heI : e ∉ I := disjoint_left.mp hdisj heU
  have hinsU : insert e X ⊆ U := insert_subset heU (hXU.trans sdiff_subset)
  rw [restrict_rk_eq', inter_eq_self_of_subset_left hXU,
    restrict_rk_eq', inter_eq_self_of_subset_left hinsU]
  have hc1 := M.contract_rk_add_rk_eq (insert e I) X
  have hc2 := M.contract_rk_add_rk_eq I (insert e X)
  have hrkI : M.rk I = I.ncard := hI.rk_eq_ncard
  have hrkIe : M.rk (insert e I) = I.ncard + 1 := by
    rw [hIe.rk_eq_ncard, ncard_insert_of_notMem heI hI.finite]
  have hunion : X ∪ insert e I = insert e X ∪ I := by ext z; simp [or_assoc]
  rw [hunion] at hc1
  omega

private lemma indicatedColoringWins_of_finUnion_residual {t : ℕ} (M : Fin t → Matroid α)
    [∀ i, (M i).Finite] {E : Set α} (hE : E.Finite) :
    ∀ (n : ℕ) (h : List (α × Fin t)),
      (E \ playColoredSet h).ncard = n →
      (∀ i : Fin t, (M i).Indep (playColorClass h i)) →
      (let N : Fin t → Matroid α :=
          fun i ↦ ((M i) ／ (playColorClass h i)) ↾ (E \ playColoredSet h)
        have _ : ∀ i, (N i).Finite := fun _ ↦ restrict_finite hE.sdiff
        (finUnion N).Indep (E \ playColoredSet h)) →
      IndicatedColoringWins M E h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h hn hind hU_ind
    let U : Set α := E \ playColoredSet h
    have hUfin : U.Finite := hE.sdiff
    let N : Fin t → Matroid α := fun i ↦ ((M i) ／ (playColorClass h i)) ↾ U
    let _ : ∀ i, (N i).Finite := fun _ ↦ restrict_finite hUfin
    change (finUnion N).Indep U at hU_ind
    rcases eq_empty_or_nonempty U with hUemp | hUne
    · exact IndicatedColoringWins.done (sdiff_eq_empty.mp hUemp)
    · have hdisj : ∀ i : Fin t, Disjoint U (playColorClass h i) := fun i ↦
        disjoint_sdiff_left.mono_right (playColorClass_subset_playColoredSet h i)
      have hle_rk : ∀ Y ⊆ U, Y.ncard ≤ ∑ i : Fin t, (N i).rk Y :=
        fun _ hYU ↦ ncard_le_sum_rk_of_finUnion_indep hU_ind hYU
      let Tight : Set α → Prop := fun X ↦
        X ⊆ U ∧ X.Nonempty ∧ ∑ i : Fin t, (N i).rk X = X.ncard
      have hex_elem : ∃ e ∈ U, ∀ X, Tight X →
          ∃ X₀, Tight X₀ ∧ e ∈ X₀ ∧ ∀ Z, Tight Z → X₀.ncard ≤ Z.ncard := by
        by_cases hT : ∃ X, Tight X
        · obtain ⟨X₀, hX₀T, hX₀min_eq⟩ := Nat.sInf_mem
            (s := Set.ncard '' {X : Set α | Tight X})
            (let ⟨X, hX⟩ := hT; ⟨X.ncard, X, hX, rfl⟩)
          obtain ⟨e, heX₀⟩ := hX₀T.2.1
          exact ⟨e, hX₀T.1 heX₀, fun _ _ ↦ ⟨X₀, hX₀T, heX₀,
            fun Z hZ ↦ hX₀min_eq ▸ Nat.sInf_le ⟨Z, hZ, rfl⟩⟩⟩
        · obtain ⟨e, heU⟩ := hUne
          exact ⟨e, heU, fun X hX ↦ (hT ⟨X, hX⟩).elim⟩
      obtain ⟨e, heU_mem, hmin_tight⟩ := hex_elem
      have hex_color : ∃ j : Fin t, (M j).Indep (insert e (playColorClass h j)) := by
        obtain ⟨Is, hIs, hEq⟩ :=
          (finUnion_indep_iff N).mp (hU_ind.subset (singleton_subset_iff.mpr heU_mem))
        obtain ⟨j, hej⟩ := mem_iUnion.mp (hEq ▸ mem_singleton e)
        have hNj : (N j).Indep {e} := (hIs j).subset (singleton_subset_iff.mpr hej)
        simpa only [singleton_union] using
          ⟨j, ((restrict_contract_indep_iff (hind j) (hdisj j)).mp hNj).2⟩
      refine IndicatedColoringWins.step e heU_mem.1 heU_mem.2 hex_color fun j hj_ind ↦ ?_
      let h' : List (α × Fin t) := h ++ [(e, j)]
      have hU'_eq : E \ playColoredSet h' = U \ {e} := by
        rw [playColoredSet_snoc]; ext x
        simp only [U, mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
      let U' : Set α := E \ playColoredSet h'
      have hU'fin : U'.Finite := hE.sdiff
      have hn' : U'.ncard < n :=
        hn ▸ ncard_sdiff_playColoredSet_snoc_lt hE h heU_mem.1 heU_mem.2 j
      have hind' : ∀ i : Fin t, (M i).Indep (playColorClass h' i) :=
        indep_playColorClass_snoc hind hj_ind
      let N' : Fin t → Matroid α := fun i ↦ ((M i) ／ (playColorClass h' i)) ↾ U'
      let _ : ∀ i, (N' i).Finite := fun _ ↦ restrict_finite hU'fin
      have hN'_rk_le : ∀ X ⊆ U', X.ncard ≤ ∑ i : Fin t, (N' i).rk X := by
        intro X hXU'
        have hX_sub_Ue : X ⊆ U \ {e} := hU'_eq ▸ hXU'
        have hXU : X ⊆ U := hX_sub_Ue.trans sdiff_subset
        have heX : e ∉ X := fun heX ↦ (hX_sub_Ue heX).2 rfl
        have hrk_ne : ∀ i : Fin t, i ≠ j → (N' i).rk X = (N i).rk X := fun i hij ↦ by
          change (((M i) ／ (playColorClass h' i)) ↾ U').rk X =
            (((M i) ／ (playColorClass h i)) ↾ U).rk X
          rw [playColorClass_snoc_of_ne h e hij.symm, restrict_rk_eq', restrict_rk_eq',
            inter_eq_self_of_subset_left hXU', inter_eq_self_of_subset_left hXU]
        have hrk_j : (N' j).rk X + 1 = (N j).rk (insert e X) := by
          change (((M j) ／ (playColorClass h' j)) ↾ (E \ playColoredSet h')).rk X + 1 =
            (((M j) ／ (playColorClass h j)) ↾ U).rk (insert e X)
          rw [playColorClass_snoc_eq, hU'_eq]
          exact residual_contract_insert_rk_add_one (hind j) hj_ind (hdisj j) heU_mem hX_sub_Ue
        have hsum_add : (∑ i : Fin t, (N' i).rk X) + 1 =
            (∑ i ∈ Finset.univ.erase j, (N i).rk X) + (N j).rk (insert e X) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hcongr : ∑ i ∈ Finset.univ.erase j, (N' i).rk X =
              ∑ i ∈ Finset.univ.erase j, (N i).rk X :=
            Finset.sum_congr rfl fun i hi ↦ hrk_ne i (Finset.ne_of_mem_erase hi)
          omega
        have hsum_orig : ∑ i : Fin t, (N i).rk X =
            (∑ i ∈ Finset.univ.erase j, (N i).rk X) + (N j).rk X := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
        have hmono_j : (N j).rk X ≤ (N j).rk (insert e X) := (N j).rk_mono (subset_insert e X)
        by_contra hlt
        push Not at hlt
        have hXne : X.Nonempty := ne_empty_iff_nonempty.mp (by rintro rfl; simp at hlt)
        have hX_base := hle_rk X hXU
        have hX_tight_eq : ∑ i : Fin t, (N i).rk X = X.ncard := by omega
        have hrk_ins_eq : (N j).rk (insert e X) = (N j).rk X := by omega
        obtain ⟨X₀, hX₀T, heX₀, hX₀min⟩ := hmin_tight X ⟨hXU, hXne, hX_tight_eq⟩
        have hsub_i : ∀ i ∈ (Finset.univ : Finset (Fin t)),
            (N i).rk (X ∩ X₀) + (N i).rk (X ∪ X₀) ≤ (N i).rk X + (N i).rk X₀ :=
          fun i _ ↦ (N i).rk_submod X X₀
        have hsum_sub : (∑ i : Fin t, (N i).rk (X ∩ X₀)) + (∑ i : Fin t, (N i).rk (X ∪ X₀)) ≤
            (∑ i : Fin t, (N i).rk X) + (∑ i : Fin t, (N i).rk X₀) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hsub_i
        have hcard_iu := ncard_inter_add_ncard_union X X₀ (hUfin.subset hXU) (hUfin.subset hX₀T.1)
        have hle_inter := hle_rk (X ∩ X₀) (inter_subset_left.trans hXU)
        have hle_union := hle_rk (X ∪ X₀) (union_subset hXU hX₀T.1)
        have hX₀_eq := hX₀T.2.2
        have hinter_tight_eq : ∑ i : Fin t, (N i).rk (X ∩ X₀) = (X ∩ X₀).ncard := by omega
        have hsum_eq_both : ∑ i : Fin t, ((N i).rk (X ∩ X₀) + (N i).rk (X ∪ X₀)) =
            ∑ i : Fin t, ((N i).rk X + (N i).rk X₀) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; omega
        have hj_eq := (Finset.sum_eq_sum_iff_of_le hsub_i).mp hsum_eq_both j (Finset.mem_univ j)
        have hinter_emp : X ∩ X₀ = ∅ := by
          rcases eq_empty_or_nonempty (X ∩ X₀) with hemp | hne_int
          · exact hemp
          · have hmin_le := hX₀min (X ∩ X₀) ⟨inter_subset_left.trans hXU, hne_int, hinter_tight_eq⟩
            have hlt_card := ncard_lt_ncard
              ⟨inter_subset_right, fun hsub ↦ heX (hsub heX₀).1⟩ (hUfin.subset hX₀T.1)
            omega
        have hrk_emp : (N j).rk (X ∩ X₀) = 0 := by rw [hinter_emp]; simp
        have hunion_j : (N j).rk (X ∪ X₀) = (N j).rk X + (N j).rk X₀ := by omega
        have hNj_e : (N j).Indep {e} := by
          rw [show N j = ((M j) ／ (playColorClass h j)) ↾ U from rfl,
            restrict_contract_indep_iff (hind j) (hdisj j)]
          simpa only [singleton_subset_iff, singleton_union] using ⟨heU_mem, hj_ind⟩
        have hrk_e : 1 ≤ (N j).rk (insert e X ∩ X₀) := by
          have h1 : (N j).rk {e} = 1 := by rw [hNj_e.rk_eq_ncard, ncard_singleton]
          exact h1 ▸ (N j).rk_mono (singleton_subset_iff.mpr ⟨mem_insert e X, heX₀⟩)
        have hins_union : insert e X ∪ X₀ = X ∪ X₀ := by
          rw [insert_union, insert_eq_of_mem (Or.inr heX₀)]
        have hsub_ins := (N j).rk_submod (insert e X) X₀
        rw [hins_union, hunion_j, hrk_ins_eq] at hsub_ins
        omega
      have hU'_ind : (finUnion N').Indep U' := by
        obtain ⟨A, hA_sub, hUrk⟩ := exists_finUnion_rk_eq N' U'
        have hN'_ground : (⋃ i : Fin t, (N' i).E) = U' := by
          ext x; simp only [N', restrict_ground_eq, mem_iUnion]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨j, hx⟩⟩
        rw [hN'_ground, inter_self] at hA_sub hUrk
        have hA_le := hN'_rk_le A hA_sub
        have hsplit := ncard_sdiff_add_ncard_of_subset hA_sub hU'fin
        obtain ⟨B, hB⟩ := (finUnion N').exists_isBasis' U'
        have hB_eq : B = U' :=
          eq_of_subset_of_ncard_le hB.subset (hB.rk_eq_ncard ▸ by omega) hU'fin
        exact hB_eq ▸ hB.indep
      exact ih U'.ncard hn' h' rfl hind' hU'_ind

/-- **Lasoń's Indicated Coloring Theorem** (Lasoń, 2014): for any finite system
`M : Fin t → Matroid α` of finite matroids and any finite subset `E ⊆ α`, `M` admits a cooperative
indicated coloring on `E` if and only if `M` admits an offline cooperative coloring on `E`. -/
theorem hasCooperativeIndicatedColoring_iff_hasCooperativeColoring {t : ℕ}
    (M : Fin t → Matroid α) [∀ i, (M i).Finite] {E : Set α} (hE : E.Finite) :
    HasCooperativeIndicatedColoring M E ↔ HasCooperativeColoring M E := by
  refine ⟨HasCooperativeIndicatedColoring.hasCooperativeColoring, fun hcoop ↦ ?_⟩
  have hU_ind : (finUnion M).Indep E := (hasCooperativeColoring_iff_finUnion_indep M).mp hcoop
  obtain ⟨Is, hIs, hEq⟩ := (finUnion_indep_iff M).mp hU_ind
  let h₀ : List (α × Fin t) := []
  refine indicatedColoringWins_of_finUnion_residual M hE (E \ playColoredSet h₀).ncard h₀ rfl
    (fun i ↦ by simp [h₀]) ?_
  let N : Fin t → Matroid α := fun i ↦ ((M i) ／ (playColorClass h₀ i)) ↾ (E \ playColoredSet h₀)
  let _ : ∀ i, (N i).Finite := fun _ ↦ restrict_finite hE.sdiff
  change (finUnion N).Indep (E \ playColoredSet h₀)
  have hE_diff : E \ playColoredSet h₀ = E := by simp [h₀]
  rw [finUnion_indep_iff]
  refine ⟨Is, fun i ↦ ?_, hE_diff.trans hEq⟩
  change (((M i) ／ (playColorClass h₀ i)) ↾ (E \ playColoredSet h₀)).Indep (Is i)
  rw [playColorClass_nil, contract_empty, hE_diff, restrict_indep_iff]
  exact ⟨hIs i, (subset_iUnion Is i).trans hEq.symm.subset⟩

end IndicatedColoring

/-! ### 3. Maker–Breaker Coloring Game, Lasoń's Two-Cover Criterion, and Counterexample -/

section GameColoring

variable {α : Type*}

/-- Turn-alternating inductive game-tree winning predicate for Ann in the **Maker–Breaker coloring
game** on a matroid system `M : C → Matroid α` over `E : Set α` (`true` = Ann's turn,
`false` = Ben's turn). -/
inductive GameColoringWins {C : Type*} (M : C → Matroid α) (E : Set α) :
    Bool → List (α × C) → Prop where
  | done {b : Bool} {h : List (α × C)} (hcov : E ⊆ playColoredSet h) :
      GameColoringWins M E b h
  | ann {h : List (α × C)} (e : α) (c : C) (hleg : IsLegalColoringMove M E h e c)
      (hnext : GameColoringWins M E false (h ++ [(e, c)])) :
      GameColoringWins M E true h
  | ben {h : List (α × C)} (hex : ∃ e c, IsLegalColoringMove M E h e c)
      (hall : ∀ e c, IsLegalColoringMove M E h e c →
        GameColoringWins M E true (h ++ [(e, c)])) :
      GameColoringWins M E false h

/-- Winning predicate for Ann when it is Ann's turn to move at history `h`. -/
abbrev GameColoringWinsAnn {C : Type*} (M : C → Matroid α) (E : Set α) (h : List (α × C)) :
    Prop :=
  GameColoringWins M E true h

/-- Winning predicate for Ann when it is Ben's turn to move at history `h`. -/
abbrev GameColoringWinsBen {C : Type*} (M : C → Matroid α) (E : Set α) (h : List (α × C)) :
    Prop :=
  GameColoringWins M E false h

/-- A matroid system `M : C → Matroid α` has a **cooperative game coloring** on `E` if Ann has a
winning strategy starting first from `[]` in the Maker–Breaker coloring game. -/
def HasCooperativeGameColoring {C : Type*} (M : C → Matroid α) (E : Set α) : Prop :=
  GameColoringWins M E true []

theorem hasCooperativeGameColoring_def {C : Type*} (M : C → Matroid α) (E : Set α) :
    HasCooperativeGameColoring M E ↔ GameColoringWins M E true [] := Iff.rfl

@[simp, grind =]
theorem hasCooperativeGameColoring_iff {C : Type*} {M : C → Matroid α} {E : Set α} :
    HasCooperativeGameColoring M E ↔ GameColoringWins M E true [] := Iff.rfl

/-- A Ben strategy `τ` in the Maker–Breaker coloring game is **admissible** if whenever at least
one legal move exists at history `h`, `τ h hex` returns a legal move `(e, c)`. -/
def IsAdmissibleGameReply {C : Type*} (M : C → Matroid α) (E : Set α)
    (τ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C) : Prop :=
  ∀ (h : List (α × C)) (hex : ∃ e c, IsLegalColoringMove M E h e c),
    IsLegalColoringMove M E h (τ h hex).1 (τ h hex).2

theorem isAdmissibleGameReply_def {C : Type*} (M : C → Matroid α) (E : Set α)
    (τ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C) :
    IsAdmissibleGameReply M E τ ↔
      ∀ (h : List (α × C)) (hex : ∃ e c, IsLegalColoringMove M E h e c),
        IsLegalColoringMove M E h (τ h hex).1 (τ h hex).2 := Iff.rfl

@[simp, grind =]
theorem isAdmissibleGameReply_iff {C : Type*} {M : C → Matroid α} {E : Set α}
    {τ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C} :
    IsAdmissibleGameReply M E τ ↔
      ∀ (h : List (α × C)) (hex : ∃ e c, IsLegalColoringMove M E h e c),
        IsLegalColoringMove M E h (τ h hex).1 (τ h hex).2 := Iff.rfl

/-- Advance `n` half-moves (turns) of the Maker–Breaker coloring game from turn `b` and history `h`
under Ann strategy `σ : List (α × C) → α × C` and Ben strategy `τ`. -/
noncomputable def gamePlayFrom {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α × C)
    (τ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C) :
    Bool → ℕ → List (α × C) → List (α × C)
  | _, 0, h => h
  | true, n + 1, h =>
    @ite _ (E ⊆ playColoredSet h) (Classical.propDecidable _) h
      (@ite _ (IsLegalColoringMove M E h (σ h).1 (σ h).2) (Classical.propDecidable _)
        (gamePlayFrom M E σ τ false n (h ++ [σ h])) h)
  | false, n + 1, h =>
    @ite _ (E ⊆ playColoredSet h) (Classical.propDecidable _) h
      (@dite _ (∃ e c, IsLegalColoringMove M E h e c) (Classical.propDecidable _)
        (fun hex ↦ gamePlayFrom M E σ τ true n (h ++ [τ h hex])) (fun _ ↦ h))

@[simp]
theorem gamePlayFrom_zero {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α × C)
    (τ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C)
    (b : Bool) (h : List (α × C)) :
    gamePlayFrom M E σ τ b 0 h = h := by rfl

/-- Advance `n` turns of the Maker–Breaker coloring game with Ann moving first from `[]`. -/
noncomputable def gamePlay {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α × C)
    (τ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C)
    (n : ℕ) : List (α × C) :=
  gamePlayFrom M E σ τ true n []

theorem gamePlay_def {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α × C)
    (τ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C)
    (n : ℕ) :
    gamePlay M E σ τ n = gamePlayFrom M E σ τ true n [] := by rfl

@[simp]
theorem gamePlay_apply {C : Type*} (M : C → Matroid α) (E : Set α)
    (σ : List (α × C) → α × C)
    (τ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C)
    (n : ℕ) :
    gamePlay M E σ τ n = gamePlayFrom M E σ τ true n [] := by rfl

private lemma gameColoringWins_exists_ann {C : Type*} {M : C → Matroid α} {E : Set α}
    {h : List (α × C)} (hw : GameColoringWins M E true h) (hnot : ¬ E ⊆ playColoredSet h) :
    ∃ p : α × C, IsLegalColoringMove M E h p.1 p.2 ∧
      GameColoringWins M E false (h ++ [p]) := by
  cases hw with
  | done hcov => exact (hnot hcov).elim
  | ann e c hleg hnext => exact ⟨(e, c), hleg, hnext⟩

private lemma gameColoringWins_exists_ben {C : Type*} {M : C → Matroid α} {E : Set α}
    {h : List (α × C)} (hw : GameColoringWins M E false h) (hnot : ¬ E ⊆ playColoredSet h) :
    (∃ e c, IsLegalColoringMove M E h e c) ∧
      ∀ e c, IsLegalColoringMove M E h e c → GameColoringWins M E true (h ++ [(e, c)]) := by
  cases hw with
  | done hcov => exact (hnot hcov).elim
  | ben hex hall => exact ⟨hex, hall⟩

private lemma gamePlayFrom_congr_of_lt_length {C : Type*} {M : C → Matroid α} {E : Set α}
    {σ : List (α × C) → α × C}
    {τ₁ τ₂ : ∀ (h : List (α × C)), (∃ e c, IsLegalColoringMove M E h e c) → α × C}
    {k : ℕ} (hEq : ∀ (h : List (α × C)) (hex : ∃ e c, IsLegalColoringMove M E h e c),
      k < h.length → τ₁ h hex = τ₂ h hex) :
    ∀ (n : ℕ) (b : Bool) (h : List (α × C)), k < h.length →
      gamePlayFrom M E σ τ₁ b n h = gamePlayFrom M E σ τ₂ b n h
  | 0, _, _, _ => rfl
  | n + 1, true, h, hlen => by
    classical
    simp only [gamePlayFrom]
    split_ifs with hcov hleg
    · rfl
    · exact gamePlayFrom_congr_of_lt_length hEq n false _
        (by rw [List.length_append, List.length_singleton]; omega)
    · rfl
  | n + 1, false, h, hlen => by
    classical
    simp only [gamePlayFrom]
    split_ifs with hcov hex
    · rfl
    · rw [hEq h hex hlen]
      exact gamePlayFrom_congr_of_lt_length hEq n true _
        (by rw [List.length_append, List.length_singleton]; omega)
    · rfl

private lemma gameColoringWins_of_forall_reply {C : Type*} {M : C → Matroid α} {E : Set α}
    {σ : List (α × C) → α × C} :
    ∀ {n : ℕ} {b : Bool} {h : List (α × C)},
      (∀ τ, IsAdmissibleGameReply M E τ →
        E ⊆ playColoredSet (gamePlayFrom M E σ τ b n h)) →
      GameColoringWins M E b h
  | 0, _, h, hyp =>
    GameColoringWins.done (hyp
      (fun _ hex ↦ (Classical.choose hex, Classical.choose (Classical.choose_spec hex)))
      (fun _ hex ↦ Classical.choose_spec (Classical.choose_spec hex)))
  | n + 1, true, h, hyp => by
    classical
    by_cases hcov : E ⊆ playColoredSet h
    · exact GameColoringWins.done hcov
    · have hleg : IsLegalColoringMove M E h (σ h).1 (σ h).2 := by
        by_contra hno
        have hwin := hyp
          (fun _ hex ↦ (Classical.choose hex, Classical.choose (Classical.choose_spec hex)))
          (fun _ hex ↦ Classical.choose_spec (Classical.choose_spec hex))
        simp only [gamePlayFrom, hcov, ↓reduceIte, hno] at hwin
      refine GameColoringWins.ann (σ h).1 (σ h).2 hleg ?_
      rw [Prod.eta]
      exact gameColoringWins_of_forall_reply (σ := σ) (n := n) fun τ hτ ↦ by
        simpa only [gamePlayFrom, hcov, ↓reduceIte, hleg] using hyp τ hτ
  | n + 1, false, h, hyp => by
    classical
    by_cases hcov : E ⊆ playColoredSet h
    · exact GameColoringWins.done hcov
    · have hex : ∃ e c, IsLegalColoringMove M E h e c := by
        by_contra hno
        have hwin := hyp
          (fun _ hex ↦ (Classical.choose hex, Classical.choose (Classical.choose_spec hex)))
          (fun _ hex ↦ Classical.choose_spec (Classical.choose_spec hex))
        simp only [gamePlayFrom, hcov, ↓reduceIte, hno, ↓reduceDIte] at hwin
      refine GameColoringWins.ben hex fun e c hleg ↦
        gameColoringWins_of_forall_reply (σ := σ) (n := n) fun τ hτ ↦ ?_
      let τ' : ∀ (h₁ : List (α × C)), (∃ e₁ c₁, IsLegalColoringMove M E h₁ e₁ c₁) → α × C :=
        fun h₁ hex₁ ↦ if h₁ = h then (e, c) else τ h₁ hex₁
      have hτ' : IsAdmissibleGameReply M E τ' := fun h₁ hex₁ ↦ by
        dsimp only [τ']
        split_ifs with hEq
        · subst hEq; exact hleg
        · exact hτ h₁ hex₁
      have hwin := hyp τ' hτ'
      simp only [gamePlayFrom, hcov, ↓reduceIte, hex, ↓reduceDIte] at hwin
      have hτ'_at : τ' h hex = (e, c) := by simp [τ']
      rw [hτ'_at] at hwin
      have hcongr : gamePlayFrom M E σ τ' true n (h ++ [(e, c)]) =
          gamePlayFrom M E σ τ true n (h ++ [(e, c)]) :=
        gamePlayFrom_congr_of_lt_length (k := h.length)
          (fun h₁ _ hlt ↦ by
            have hne : h₁ ≠ h := fun hEq ↦ by subst hEq; omega
            simp [τ', hne])
          n true _ (by rw [List.length_append, List.length_singleton]; omega)
      rwa [hcongr] at hwin

/-- **Zermelo Equivalence for the Maker–Breaker Coloring Game**: on nonempty `α` and `C` and a
finite subset `E ⊆ α`, `HasCooperativeGameColoring M E` holds if and only if Ann has a
history-based strategy `σ : List (α × C) → α × C` that colors all of `E` within `E.ncard` turns
against every admissible Ben strategy `τ`. -/
theorem hasCooperativeGameColoring_iff_exists_strategy {C : Type*} [Nonempty α] [Nonempty C]
    (M : C → Matroid α) {E : Set α} (hE : E.Finite) :
    HasCooperativeGameColoring M E ↔
      ∃ σ : List (α × C) → α × C, ∀ τ, IsAdmissibleGameReply M E τ →
        E ⊆ playColoredSet (gamePlay M E σ τ E.ncard) := by
  classical
  refine ⟨fun hwin ↦ ?_, fun ⟨σ, hσ⟩ ↦ gameColoringWins_of_forall_reply hσ⟩
  let dflt : α × C := (Classical.arbitrary α, Classical.arbitrary C)
  let σ : List (α × C) → α × C := fun h ↦
    if hcov : E ⊆ playColoredSet h then dflt
    else if hw : GameColoringWins M E true h then
      Classical.choose (gameColoringWins_exists_ann hw hcov)
    else dflt
  have hstep : ∀ (n : ℕ) (b : Bool) (h : List (α × C)),
      (E \ playColoredSet h).ncard ≤ n → GameColoringWins M E b h →
      ∀ τ, IsAdmissibleGameReply M E τ →
        E ⊆ playColoredSet (gamePlayFrom M E σ τ b n h) := by
    intro n
    induction n with
    | zero =>
      intro _ h hle _ _ _
      exact sdiff_eq_empty.mp ((ncard_eq_zero (hs := hE.sdiff)).mp (Nat.eq_zero_of_le_zero hle))
    | succ n ih =>
      intro b h hle hw τ hτ
      cases b with
      | true =>
        simp only [gamePlayFrom]
        split_ifs with hcov hleg
        · exact hcov
        · have hσ_eq : σ h = Classical.choose (gameColoringWins_exists_ann hw hcov) := by
            simp [σ, hcov, hw]
          have hspec := Classical.choose_spec (gameColoringWins_exists_ann hw hcov)
          rw [← hσ_eq] at hspec
          have hlt : (E \ playColoredSet (h ++ [σ h])).ncard < (E \ playColoredSet h).ncard := by
            rw [← Prod.eta (σ h)]
            exact ncard_sdiff_playColoredSet_snoc_lt hE h hleg.1 hleg.2.1 (σ h).2
          exact ih false _ (by omega) hspec.2 τ hτ
        · have hσ_eq : σ h = Classical.choose (gameColoringWins_exists_ann hw hcov) := by
            simp [σ, hcov, hw]
          have hspec := (Classical.choose_spec (gameColoringWins_exists_ann hw hcov)).1
          rw [← hσ_eq] at hspec
          exact (hleg hspec).elim
      | false =>
        simp only [gamePlayFrom]
        split_ifs with hcov hex
        · exact hcov
        · obtain ⟨_, hall⟩ := gameColoringWins_exists_ben hw hcov
          have hleg := hτ h hex
          have hw' := hall (τ h hex).1 (τ h hex).2 hleg
          rw [Prod.eta] at hw'
          have hlt : (E \ playColoredSet (h ++ [τ h hex])).ncard <
              (E \ playColoredSet h).ncard := by
            rw [← Prod.eta (τ h hex)]
            exact ncard_sdiff_playColoredSet_snoc_lt hE h hleg.1 hleg.2.1 (τ h hex).2
          exact ih true _ (by omega) hw' τ hτ
        · exact (hex (gameColoringWins_exists_ben hw hcov).1).elim
  exact ⟨σ, fun τ hτ ↦ hstep E.ncard true [] (by simp) hwin τ hτ⟩

private lemma gameColoringWins_imp_hasCooperativeColoring {C : Type*} {M : C → Matroid α}
    {E : Set α} {b : Bool} {h : List (α × C)} (hw : GameColoringWins M E b h)
    (hind : ∀ c : C, (M c).Indep (playColorClass h c)) :
    HasCooperativeColoring M E := by
  induction hw with
  | done hcov => exact hasCooperativeColoring_of_cov hcov hind
  | ann _ _ hleg _ ih => exact ih (indep_playColorClass_snoc hind hleg.2.2)
  | ben hex _ ih =>
    obtain ⟨e₀, c₀, hleg₀⟩ := hex
    exact ih e₀ c₀ hleg₀ (indep_playColorClass_snoc hind hleg₀.2.2)

/-- Every winning strategy for Ann in the Maker–Breaker coloring game on `E` yields an offline
cooperative coloring on `E`. -/
theorem HasCooperativeGameColoring.hasCooperativeColoring {C : Type*}
    {M : C → Matroid α} {E : Set α} (h : HasCooperativeGameColoring M E) :
    HasCooperativeColoring M E :=
  gameColoringWins_imp_hasCooperativeColoring h fun c ↦ by simp

/-- On any finite matroid system `M : Fin t → Matroid α` and finite subset `E ⊆ α`, Maker–Breaker
game colorability implies cooperative indicated colorability. -/
theorem HasCooperativeGameColoring.hasCooperativeIndicatedColoring {t : ℕ}
    {M : Fin t → Matroid α} [∀ i, (M i).Finite] {E : Set α} (hE : E.Finite)
    (h : HasCooperativeGameColoring M E) :
    HasCooperativeIndicatedColoring M E :=
  (hasCooperativeIndicatedColoring_iff_hasCooperativeColoring M hE).mpr h.hasCooperativeColoring

private lemma exists_unique_drop_of_not_indep_insert {M : Matroid α} {I B : Set α} {e : α}
    (hI_fin : I.Finite) (hB_fin : B.Finite) (heI : e ∉ I)
    (hIB : M.Indep (I ∪ B)) (hIe : M.Indep (insert e I))
    (hnot : ¬ M.Indep (insert e (I ∪ B))) :
    ∃ f ∈ B, f ≠ e ∧ M.Indep (insert e I ∪ (B \ {f})) := by
  have heB : e ∉ B := fun heB ↦ hnot (by rwa [insert_eq_of_mem (Or.inr heB)])
  let K : Set α := I ∪ B
  let M₀ : Matroid α := M ↾ insert e K
  let _ : M₀.Finite := restrict_finite ((hI_fin.union hB_fin).insert e)
  have hK_base : M₀.IsBase K := by
    rw [isBase_iff_maximal_indep]
    refine ⟨restrict_indep_iff.mpr ⟨hIB, subset_insert e K⟩, fun T hT hKT ↦ ?_⟩
    have hTX : T ⊆ insert e K := (restrict_indep_iff.mp hT).2
    by_cases heT : e ∈ T
    · have hEq : T = insert e K := Subset.antisymm hTX (insert_subset heT hKT)
      exact (hnot (hEq ▸ (restrict_indep_iff.mp hT).1)).elim
    · exact fun x hx ↦ (hTX hx).elim (fun hxe ↦ (heT (hxe ▸ hx)).elim) id
  have hIe_ind : M₀.Indep (insert e I) :=
    restrict_indep_iff.mpr ⟨hIe, insert_subset_insert subset_union_left⟩
  obtain ⟨J, hJ_base, hIeJ⟩ := hIe_ind.exists_isBase_superset
  have hJK : J \ K = {e} := by
    ext x; simp only [mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨hxJ, hxK⟩ ↦ (hJ_base.subset_ground hxJ).elim id fun hxK' ↦ (hxK hxK').elim, ?_⟩
    intro hxe
    rw [hxe]
    exact ⟨hIeJ (mem_insert e I), fun hxK ↦ hxK.elim heI heB⟩
  have hKJ_eq : K \ J = B \ J := by
    ext x; simp only [K, mem_sdiff, mem_union]
    exact ⟨fun ⟨hx, hxJ⟩ ↦ ⟨hx.elim (fun hxI ↦ (hxJ (hIeJ (mem_insert_of_mem e hxI))).elim) id,
      hxJ⟩, fun ⟨hxB, hxJ⟩ ↦ ⟨Or.inr hxB, hxJ⟩⟩
  have hcard1 : (B \ J).ncard = 1 := by
    rw [← hKJ_eq, hK_base.ncard_sdiff_eq hJ_base, hJK, ncard_singleton]
  obtain ⟨f, hfEq⟩ := ncard_eq_one.mp hcard1
  have hf_mem : f ∈ B \ J := hfEq ▸ mem_singleton f
  refine ⟨f, hf_mem.1, fun hfe ↦ heB (hfe ▸ hf_mem.1),
    ((restrict_indep_iff.mp hJ_base.indep).1).subset (union_subset hIeJ fun x ⟨hxB, hxf⟩ ↦ ?_)⟩
  by_contra hxJ
  exact hxf (hfEq ▸ ⟨hxB, hxJ⟩)

private lemma gameColoringWins_both_of_two_cover_pair {C : Type*}
    (M : C → Matroid α) {E : Set α} (hE : E.Finite) :
    ∀ (n : ℕ) (h : List (α × C)) (B : C → Set α),
      (E \ playColoredSet h).ncard = n →
      (∀ c : C, B c ⊆ E \ playColoredSet h) →
      (∀ c : C, (M c).Indep (playColorClass h c ∪ B c)) →
      (∀ x ∈ E \ playColoredSet h, ∃ c₁ c₂ : C, c₁ ≠ c₂ ∧ x ∈ B c₁ ∧ x ∈ B c₂) →
      GameColoringWins M E true h ∧ GameColoringWins M E false h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h B hn hBU hBI hBcov
    let U : Set α := E \ playColoredSet h
    have hUfin : U.Finite := hE.sdiff
    rcases eq_empty_or_nonempty U with hUemp | hUne
    · have hcov : E ⊆ playColoredSet h := sdiff_eq_empty.mp hUemp
      exact ⟨GameColoringWins.done hcov, GameColoringWins.done hcov⟩
    · have hstep_single : ∀ {e : α} {i : C}, e ∈ U →
          (M i).Indep (insert e (playColorClass h i ∪ B i)) →
          GameColoringWins M E true (h ++ [(e, i)]) ∧
            GameColoringWins M E false (h ++ [(e, i)]) := by
        intro e i heU hind_ext
        let h₁ := h ++ [(e, i)]
        let B₁ : C → Set α := fun c ↦ B c \ {e}
        have hU₁_eq : E \ playColoredSet h₁ = U \ {e} := by
          rw [playColoredSet_snoc]; ext x
          simp only [U, mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
        have hn₁ : (E \ playColoredSet h₁).ncard < n :=
          hn ▸ ncard_sdiff_playColoredSet_snoc_lt hE h heU.1 heU.2 i
        have hB₁U : ∀ c : C, B₁ c ⊆ E \ playColoredSet h₁ := fun c ↦
          hU₁_eq ▸ sdiff_subset_sdiff_left (hBU c)
        have hB₁I : ∀ c : C, (M c).Indep (playColorClass h₁ c ∪ B₁ c) := fun c ↦ by
          by_cases hEq : i = c
          · subst hEq; rw [playColorClass_snoc_eq]
            refine hind_ext.subset fun x hx ↦ ?_
            rcases hx with (hxe | hxI) | ⟨hxB, _⟩
            · rw [hxe]; exact mem_insert e _
            · exact mem_insert_of_mem e (Or.inl hxI)
            · exact mem_insert_of_mem e (Or.inr hxB)
          · rw [playColorClass_snoc_of_ne h e hEq]
            exact (hBI c).subset (union_subset_union_right _ sdiff_subset)
        have hB₁cov : ∀ x ∈ E \ playColoredSet h₁,
            ∃ c₁ c₂ : C, c₁ ≠ c₂ ∧ x ∈ B₁ c₁ ∧ x ∈ B₁ c₂ := fun x hx ↦ by
          have hx' : x ∈ U \ {e} := hU₁_eq ▸ hx
          obtain ⟨c₁, c₂, hcne, hx₁, hx₂⟩ := hBcov x hx'.1
          exact ⟨c₁, c₂, hcne, ⟨hx₁, hx'.2⟩, ⟨hx₂, hx'.2⟩⟩
        exact ih _ hn₁ h₁ B₁ rfl hB₁U hB₁I hB₁cov
      obtain ⟨e₀, he₀U⟩ := hUne
      obtain ⟨c₀, _, _, he₀Bc₀, _⟩ := hBcov e₀ he₀U
      have hleg₀ : IsLegalColoringMove M E h e₀ c₀ :=
        ⟨he₀U.1, he₀U.2, (hBI c₀).subset (insert_subset (Or.inr he₀Bc₀) subset_union_left)⟩
      have hann : GameColoringWins M E true h := by
        have hind₀ : (M c₀).Indep (insert e₀ (playColorClass h c₀ ∪ B c₀)) := by
          rw [insert_eq_of_mem (Or.inr he₀Bc₀)]; exact hBI c₀
        exact GameColoringWins.ann e₀ c₀ hleg₀ (hstep_single he₀U hind₀).2
      refine ⟨hann, GameColoringWins.ben ⟨e₀, c₀, hleg₀⟩ fun e i hleg ↦ ?_⟩
      have heU : e ∈ U := ⟨hleg.1, hleg.2.1⟩
      by_cases hind_ext : (M i).Indep (insert e (playColorClass h i ∪ B i))
      · exact (hstep_single heU hind_ext).1
      · have heI : e ∉ playColorClass h i :=
          fun heI ↦ hleg.2.1 (playColorClass_subset_playColoredSet h i heI)
        obtain ⟨f, hfBi, hfe, hf_ind⟩ := exists_unique_drop_of_not_indep_insert
          (playColorClass_finite h i) (hUfin.subset (hBU i)) heI (hBI i) hleg.2.2 hind_ext
        have hfU : f ∈ U := hBU i hfBi
        obtain ⟨c₁, c₂, hcne, hfc₁, hfc₂⟩ := hBcov f hfU
        obtain ⟨j, hfBj, hji⟩ : ∃ j : C, f ∈ B j ∧ j ≠ i := by
          by_cases h₁ : c₁ = i
          · exact ⟨c₂, hfc₂, h₁ ▸ hcne.symm⟩
          · exact ⟨c₁, hfc₁, h₁⟩
        let h₁ := h ++ [(e, i)]
        have hf_not_col₁ : f ∉ playColoredSet h₁ := by
          rw [playColoredSet_snoc]
          exact fun h' ↦ h'.elim hfe hfU.2
        have hleg_fj : IsLegalColoringMove M E h₁ f j := ⟨hfU.1, hf_not_col₁, by
          rw [playColorClass_snoc_of_ne h e hji.symm]
          exact (hBI j).subset (insert_subset (Or.inr hfBj) subset_union_left)⟩
        let h₂ := h₁ ++ [(f, j)]
        let B₂ : C → Set α := fun c ↦ B c \ {e, f}
        have hU₂_eq : E \ playColoredSet h₂ = (U \ {e}) \ {f} := by
          simp only [h₂, h₁, playColoredSet_snoc]; ext x
          simp only [U, mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
        have hn₂ : (E \ playColoredSet h₂).ncard < n :=
          (ncard_sdiff_playColoredSet_snoc_lt hE h₁ hfU.1 hf_not_col₁ j).trans
            (hn ▸ ncard_sdiff_playColoredSet_snoc_lt hE h heU.1 heU.2 i)
        have hB₂U : ∀ c : C, B₂ c ⊆ E \ playColoredSet h₂ := fun c x ⟨hxB, hxef⟩ ↦ by
          rw [hU₂_eq]
          simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff] at hxef ⊢
          exact ⟨⟨hBU c hxB, fun hxe ↦ hxef (Or.inl hxe)⟩, fun hxf ↦ hxef (Or.inr hxf)⟩
        have hB₂I : ∀ c : C, (M c).Indep (playColorClass h₂ c ∪ B₂ c) := fun c ↦ by
          by_cases hjc : j = c
          · subst hjc
            rw [playColorClass_snoc_eq, playColorClass_snoc_of_ne h e hji.symm]
            refine (hBI j).subset fun x hx ↦ ?_
            rcases hx with (hxf | hxI) | ⟨hxB, _⟩
            · rw [hxf]; exact Or.inr hfBj
            · exact Or.inl hxI
            · exact Or.inr hxB
          · rw [playColorClass_snoc_of_ne h₁ f hjc]
            by_cases hic : i = c
            · subst hic; rw [playColorClass_snoc_eq]
              exact hf_ind.subset (union_subset_union_right _ fun x ⟨hxB, hxef⟩ ↦
                ⟨hxB, fun hxf ↦ hxef (Or.inr hxf)⟩)
            · rw [playColorClass_snoc_of_ne h e hic]
              exact (hBI c).subset (union_subset_union_right _ sdiff_subset)
        have hB₂cov : ∀ x ∈ E \ playColoredSet h₂,
            ∃ c₁ c₂ : C, c₁ ≠ c₂ ∧ x ∈ B₂ c₁ ∧ x ∈ B₂ c₂ := fun x hx ↦ by
          have hx' : x ∈ (U \ {e}) \ {f} := hU₂_eq ▸ hx
          obtain ⟨d₁, d₂, hdne, hx₁, hx₂⟩ := hBcov x hx'.1.1
          have hnot_ef : x ∉ ({e, f} : Set α) := fun h' ↦ h'.elim hx'.1.2 hx'.2
          exact ⟨d₁, d₂, hdne, ⟨hx₁, hnot_ef⟩, ⟨hx₂, hnot_ef⟩⟩
        exact GameColoringWins.ann f j hleg_fj
          (ih _ hn₂ h₂ B₂ rfl hB₂U hB₂I hB₂cov).2

/-- **Lasoń's Matroid Coloring Game Criterion** (Lasoń, 2017): if a finite color set `C` indexes a
matroid system `M : C → Matroid α` on a finite subset `E ⊆ α` and `A : C → Set α` is a family of
sets with `(M c).Indep (A c)` covering every element `e ∈ E` at least twice, then Ann has a winning
strategy in the Maker–Breaker coloring game (`HasCooperativeGameColoring M E`). -/
theorem hasCooperativeGameColoring_of_two_cover {C : Type*} [Fintype C]
    (M : C → Matroid α) (E : Set α) (hE : E.Finite)
    (A : C → Set α) [∀ e, DecidablePred (fun c : C ↦ e ∈ A c)]
    (hA : ∀ c : C, (M c).Indep (A c))
    (hcov : ∀ e ∈ E, 2 ≤ (Finset.univ.filter (fun c : C ↦ e ∈ A c)).card) :
    HasCooperativeGameColoring M E := by
  let B : C → Set α := fun c ↦ A c ∩ E
  refine (gameColoringWins_both_of_two_cover_pair M hE (E \ playColoredSet []).ncard [] B rfl
    (fun c ↦ by simp [B]) (fun c ↦ ?_) (fun e he ↦ ?_)).1
  · rw [playColorClass_nil, empty_union]
    exact (hA c).subset inter_subset_left
  · obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ :=
      Finset.one_lt_card.mp (lt_of_lt_of_le (by omega : 1 < 2) (hcov e he.1))
    exact ⟨c₁, c₂, hcne, ⟨(Finset.mem_filter.mp hc₁).2, he.1⟩,
      ⟨(Finset.mem_filter.mp hc₂).2, he.1⟩⟩

private lemma not_gameColoringWins_of_blocked {C : Type*} {M : C → Matroid α} {E : Set α}
    {b : Bool} {h : List (α × C)} (hw : GameColoringWins M E b h)
    {x : α} (hxE : x ∈ E) (hxU : x ∉ playColoredSet h)
    (hblk : ∀ c : C, ¬ (M c).Indep (insert x (playColorClass h c))) : False := by
  induction hw with
  | done hcov => exact hxU (hcov hxE)
  | @ann h₁ e c hleg _ ih =>
    have hex : e ≠ x := fun hEq ↦ hblk c (hEq ▸ hleg.2.2)
    have hxU' : x ∉ playColoredSet (h₁ ++ [(e, c)]) := by
      rw [playColoredSet_snoc]
      exact fun h' ↦ h'.elim (fun hxe ↦ hex hxe.symm) hxU
    refine ih hxU' fun c' hc' ↦ hblk c' (hc'.subset (insert_subset_insert ?_))
    rw [playColorClass_append]; exact subset_union_left
  | @ben h₁ hex_b _ ih =>
    obtain ⟨e, c, hleg⟩ := hex_b
    have hex : e ≠ x := fun hEq ↦ hblk c (hEq ▸ hleg.2.2)
    have hxU' : x ∉ playColoredSet (h₁ ++ [(e, c)]) := by
      rw [playColoredSet_snoc]
      exact fun h' ↦ h'.elim (fun hxe ↦ hex hxe.symm) hxU
    refine ih e c hleg hxU' fun c' hc' ↦ hblk c' (hc'.subset (insert_subset_insert ?_))
    rw [playColorClass_append]; exact subset_union_left

/-- **Dihedral Parallel-Pair Counterexample on `Fin 4`** (Lasoń, 2017): there exists a pair
`M : Fin 2 → Matroid (Fin 4)` of `2`-colorable matroids on `Set.univ` (`M 0` with parallel pairs
`{0, 1}, {2, 3}` and `M 1` with parallel pairs `{1, 2}, {3, 0}`) that admits both a cooperative
coloring and a cooperative indicated coloring on `Set.univ`, yet admits no winning Ann strategy in
the Maker–Breaker coloring game (`¬ HasCooperativeGameColoring M Set.univ`). -/
theorem exists_hasCooperativeColoring_not_hasCooperativeGameColoring :
    ∃ M : Fin 2 → Matroid (Fin 4),
      (∀ i, (M i).E = Set.univ) ∧ (∀ i, (M i).Colorable 2) ∧
      HasCooperativeColoring M Set.univ ∧
      HasCooperativeIndicatedColoring M Set.univ ∧
      ¬ HasCooperativeGameColoring M Set.univ := by
  let P₀ : Fin 2 → Set (Fin 4) := ![{0, 1}, {2, 3}]
  let P₁ : Fin 2 → Set (Fin 4) := ![{1, 2}, {3, 0}]
  have hP₀ : Pairwise (Disjoint on P₀) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp_all [P₀]
    · exact disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp_all [P₀]
    · exact (hij rfl).elim
  have hP₁ : Pairwise (Disjoint on P₁) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp_all [P₁]
    · exact disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp_all [P₁]
    · exact (hij rfl).elim
  have hcov₀ : (Set.univ : Set (Fin 4)) ⊆ ⋃ i, P₀ i := fun x _ ↦ by
    simp only [mem_iUnion, Fin.exists_fin_two]; fin_cases x <;> simp [P₀]
  have hcov₁ : (Set.univ : Set (Fin 4)) ⊆ ⋃ i, P₁ i := fun x _ ↦ by
    simp only [mem_iUnion, Fin.exists_fin_two]; fin_cases x <;> simp [P₁]
  let M₀ : Matroid (Fin 4) := partitionMatroid Set.univ P₀ (fun _ ↦ 1) hP₀
  let M₁ : Matroid (Fin 4) := partitionMatroid Set.univ P₁ (fun _ ↦ 1) hP₁
  let M : Fin 2 → Matroid (Fin 4) := ![M₀, M₁]
  have hground : ∀ i, (M i).E = Set.univ := fun i ↦ by
    fin_cases i <;> simp [M, M₀, M₁, partitionMatroid_ground]
  have hind₀_02 : M₀.Indep {0, 2} :=
    (partitionMatroid_indep_iff_of_subset hcov₀).mpr ⟨subset_univ _, fun i ↦
      encard_le_one_iff.mpr fun a b ha hb ↦ by
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [P₀]⟩
  have hind₀_13 : M₀.Indep {1, 3} :=
    (partitionMatroid_indep_iff_of_subset hcov₀).mpr ⟨subset_univ _, fun i ↦
      encard_le_one_iff.mpr fun a b ha hb ↦ by
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [P₀]⟩
  have hind₁_02 : M₁.Indep {0, 2} :=
    (partitionMatroid_indep_iff_of_subset hcov₁).mpr ⟨subset_univ _, fun i ↦
      encard_le_one_iff.mpr fun a b ha hb ↦ by
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [P₁]⟩
  have hind₁_13 : M₁.Indep {1, 3} :=
    (partitionMatroid_indep_iff_of_subset hcov₁).mpr ⟨subset_univ _, fun i ↦
      encard_le_one_iff.mpr fun a b ha hb ↦ by
        fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [P₁]⟩
  have hunion_02_13 : (⋃ j : Fin 2, (![{0, 2}, {1, 3}] : Fin 2 → Set (Fin 4)) j) = Set.univ := by
    ext x; simp only [mem_iUnion, Fin.exists_fin_two, mem_univ, iff_true]; fin_cases x <;> simp
  have hcol : ∀ i, (M i).Colorable 2 := fun i ↦ by
    rw [colorable_iff, hground i]
    fin_cases i
    · exact ⟨![{0, 2}, {1, 3}], fun j ↦ by
        fin_cases j <;> [exact hind₀_02; exact hind₀_13], hunion_02_13⟩
    · exact ⟨![{0, 2}, {1, 3}], fun j ↦ by
        fin_cases j <;> [exact hind₁_02; exact hind₁_13], hunion_02_13⟩
  have hcoop : HasCooperativeColoring M Set.univ := by
    simp only [hasCooperativeColoring_iff, isCooperativeColoring_iff]
    refine ⟨fun x ↦ if x.val = 0 ∨ x.val = 2 then 0 else 1, fun i ↦ ?_⟩
    fin_cases i
    · exact hind₀_02.subset fun x ⟨_, hx⟩ ↦ by fin_cases x <;> simp_all
    · exact hind₁_13.subset fun x ⟨_, hx⟩ ↦ by fin_cases x <;> simp_all
  have hind_coop : HasCooperativeIndicatedColoring M Set.univ :=
    (hasCooperativeIndicatedColoring_iff_hasCooperativeColoring M finite_univ).mpr hcoop
  have hsingle_ind : ∀ (i : Fin 2) (x : Fin 4), (M i).Indep {x} := fun i x ↦ by
    fin_cases i
    · simp only [M, Fin.zero_eta, Matrix.cons_val_zero]
      rw [partitionMatroid_indep_iff_of_subset hcov₀]
      exact ⟨subset_univ _, fun _ ↦ encard_le_one_iff.mpr fun _ _ ha hb ↦
        (mem_singleton_iff.mp ha.1).trans (mem_singleton_iff.mp hb.1).symm⟩
    · simp only [M, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [partitionMatroid_indep_iff_of_subset hcov₁]
      exact ⟨subset_univ _, fun _ ↦ encard_le_one_iff.mpr fun _ _ ha hb ↦
        (mem_singleton_iff.mp ha.1).trans (mem_singleton_iff.mp hb.1).symm⟩
  have hnot_dep₀ : ∀ {a b : Fin 4} (hab : a ≠ b) {j : Fin 2},
      a ∈ P₀ j → b ∈ P₀ j → ¬ M₀.Indep {a, b} := fun {a b} hab {j} haP hbP hind ↦
    hab (encard_le_one_iff.mp (((partitionMatroid_indep_iff_of_subset hcov₀).mp hind).2 j)
      a b ⟨mem_insert a {b}, haP⟩ ⟨mem_insert_of_mem a (mem_singleton b), hbP⟩)
  have hnot_dep₁ : ∀ {a b : Fin 4} (hab : a ≠ b) {j : Fin 2},
      a ∈ P₁ j → b ∈ P₁ j → ¬ M₁.Indep {a, b} := fun {a b} hab {j} haP hbP hind ↦
    hab (encard_le_one_iff.mp (((partitionMatroid_indep_iff_of_subset hcov₁).mp hind).2 j)
      a b ⟨mem_insert a {b}, haP⟩ ⟨mem_insert_of_mem a (mem_singleton b), hbP⟩)
  have hnot_game : ¬ HasCooperativeGameColoring M Set.univ := by
    intro hwin
    rw [hasCooperativeGameColoring_iff] at hwin
    cases hwin with
    | done hcov_nil =>
      exact notMem_empty (0 : Fin 4) (by simpa using hcov_nil (mem_univ 0))
    | ann e₁ c₁ _ hben =>
      cases hben with
      | done hcov_one =>
        have hmem := hcov_one (mem_univ (e₁ + 1))
        simp only [List.nil_append, playColoredSet_cons, playColoredSet_nil, insert_empty_eq,
          mem_singleton_iff] at hmem
        exact absurd hmem (by fin_cases e₁ <;> decide)
      | ben _ hall =>
        let e₂ : Fin 4 := e₁ + 2
        let c₂ : Fin 2 := 1 - c₁
        have hleg₂ : IsLegalColoringMove M Set.univ ([] ++ [(e₁, c₁)]) e₂ c₂ := by
          refine ⟨mem_univ e₂, ?_, ?_⟩
          · simp only [List.nil_append, playColoredSet_cons, playColoredSet_nil, insert_empty_eq,
              mem_singleton_iff, e₂]
            fin_cases e₁ <;> decide
          · have hne : c₁ ≠ c₂ := by dsimp only [c₂]; fin_cases c₁ <;> decide
            rw [playColorClass_snoc_of_ne [] e₁ hne, playColorClass_nil, insert_empty_eq]
            exact hsingle_ind c₂ e₂
        have hw₂ := hall e₂ c₂ hleg₂
        let x : Fin 4 := if c₁ = 0 then (if e₁ = 0 then 1 else if e₁ = 1 then 0
            else if e₁ = 2 then 3 else 2)
          else (if e₁ = 0 then 3 else if e₁ = 1 then 2 else if e₁ = 2 then 1 else 0)
        have hxU : x ∉ playColoredSet (([] ++ [(e₁, c₁)]) ++ [(e₂, c₂)]) := by
          simp only [List.nil_append, List.cons_append, playColoredSet_cons, playColoredSet_nil,
            mem_insert_iff, mem_empty_iff_false, or_false, x, e₂]
          fin_cases c₁ <;> fin_cases e₁ <;> decide
        refine not_gameColoringWins_of_blocked hw₂ (mem_univ x) hxU fun c hc_ind ↦ ?_
        fin_cases c
        · simp only [M, Fin.zero_eta, Matrix.cons_val_zero] at hc_ind
          fin_cases c₁ <;> fin_cases e₁
          · exact hnot_dep₀ (a := 1) (b := 0) (by decide) (j := 0) (by simp [P₀]) (by simp [P₀])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₀ (a := 0) (b := 1) (by decide) (j := 0) (by simp [P₀]) (by simp [P₀])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₀ (a := 3) (b := 2) (by decide) (j := 1) (by simp [P₀]) (by simp [P₀])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₀ (a := 2) (b := 3) (by decide) (j := 1) (by simp [P₀]) (by simp [P₀])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₀ (a := 3) (b := 2) (by decide) (j := 1) (by simp [P₀]) (by simp [P₀])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₀ (a := 2) (b := 3) (by decide) (j := 1) (by simp [P₀]) (by simp [P₀])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₀ (a := 1) (b := 0) (by decide) (j := 0) (by simp [P₀]) (by simp [P₀])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₀ (a := 0) (b := 1) (by decide) (j := 0) (by simp [P₀]) (by simp [P₀])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
        · simp only [M, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc_ind
          fin_cases c₁ <;> fin_cases e₁
          · exact hnot_dep₁ (a := 1) (b := 2) (by decide) (j := 0) (by simp [P₁]) (by simp [P₁])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₁ (a := 0) (b := 3) (by decide) (j := 1) (by simp [P₁]) (by simp [P₁])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₁ (a := 3) (b := 0) (by decide) (j := 1) (by simp [P₁]) (by simp [P₁])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₁ (a := 2) (b := 1) (by decide) (j := 0) (by simp [P₁]) (by simp [P₁])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₁ (a := 3) (b := 0) (by decide) (j := 1) (by simp [P₁]) (by simp [P₁])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₁ (a := 2) (b := 1) (by decide) (j := 0) (by simp [P₁]) (by simp [P₁])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₁ (a := 1) (b := 2) (by decide) (j := 0) (by simp [P₁]) (by simp [P₁])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
          · exact hnot_dep₁ (a := 0) (b := 3) (by decide) (j := 1) (by simp [P₁]) (by simp [P₁])
              (hc_ind.subset fun z hz ↦ by simpa [x, e₂, c₂] using hz)
  exact ⟨M, hground, hcol, hcoop, hind_coop, hnot_game⟩

end GameColoring

end Matroid
