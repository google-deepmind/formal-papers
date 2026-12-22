module

public import PaperLib.ModelTheory.Arithmetic.RobinsonDiagonal

/-!
# $\omega$-Consistency, $\Pi_3$-Soundness, and Kreisel's False $\Sigma_3$ Sentence

This module develops syntactic $\omega$-consistency (`FirstOrder.Language.Theory.OmegaConsistent`)
for theories in `Language.arithmetic`, proves $\Pi_3$-soundness for every $\omega$-consistent
extension of Robinson's `robinsonQ`, and constructs Kreisel's false `IsArithSigma 3` sentence
`kreiselSentence` for which `PA + K` remains $\omega$-consistent:

1. **$\omega$-Consistency API and Separations**: defines `Theory.OmegaConsistent` with unfolding
   lemmas (`omegaConsistent_def`, `omegaConsistent_iff`, `omegaConsistent_iff_all`,
   `omegaConsistent_iff_substBound`), proves `.isSyntacticallyConsistent`, `.isSatisfiable`,
   `.of_models_nat`, and `.mono`, and exhibits `insert (∼peanoPresentation.conSentence) peanoTheory`
   as a satisfiable (consistent) theory that is not $\omega$-consistent.
2. **$\Pi_3$-Soundness for $\omega$-Consistent Extensions of `robinsonQ`**: proves $\Sigma_1$- and
   $\Pi_1$-completeness over `theoryR`/`robinsonQ` for syntactic `IsArithSigma 1` and
   `IsArithPi 1` formulas, proves standard-numeral splitting of sums `x + y = evalNumeral M n` in
   every `M ⊨ robinsonQ`, lifts witness elimination to `IsArithSigma 2` and `IsArithPi 2`, reduces
   false `IsArithPi 3` sentences to false `IsArithSigma 2` sentences over `robinsonQ`, and deduces
   `realize_of_models_isArithPi_three_of_robinsonQ` (and its `peanoTheory` specialization
   `realize_of_models_isArithPi_three`).
3. **Arithmetized $\omega$-Consistency and Kreisel's False $\Sigma_3$ Sentence**: constructs
   `ArithTheoryPresentation.omegaConAddCodeFormula` (`IsArithPi 3`) expressing $\omega$-consistency
   of `P + a` over `ℕ`, diagonalizes its negation over `peanoTheory` to obtain `kreiselSentence`
   (`IsArithSigma 3`), and proves `¬ (ℕ ⊨ kreiselSentence)` while
   `(insert kreiselSentence peanoTheory).OmegaConsistent`.

## Main declarations

- `FirstOrder.Language.Theory.OmegaConsistent`,
  `FirstOrder.Language.Theory.omegaConsistent_def`,
  `FirstOrder.Language.Theory.omegaConsistent_iff`,
  `FirstOrder.Language.Theory.omegaConsistent_iff_all`,
  `FirstOrder.Language.Theory.omegaConsistent_iff_substBound`,
  `FirstOrder.Language.Theory.OmegaConsistent.isSyntacticallyConsistent`,
  `FirstOrder.Language.Theory.OmegaConsistent.isSatisfiable`,
  `FirstOrder.Language.Theory.OmegaConsistent.of_models_nat`,
  `FirstOrder.Language.Theory.OmegaConsistent.mono`,
  `FirstOrder.Arithmetic.not_omegaConsistent_peano_not_conSentence`:
  $\omega$-consistency API and consistency-vs-$\omega$-consistency separation.
- `FirstOrder.Arithmetic.realize_of_models_isArithPi_three_of_robinsonQ`,
  `FirstOrder.Arithmetic.realize_of_models_isArithPi_three`:
  $\Pi_3$-soundness for $\omega$-consistent extensions of `robinsonQ` and `peanoTheory`.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.omegaConAddCodeFormula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.isArithPi_three_omegaConAddCodeFormula`,
  `FirstOrder.Arithmetic.kreiselSentence`,
  `FirstOrder.Arithmetic.isArithSigma_three_kreiselSentence`,
  `FirstOrder.Arithmetic.not_realize_kreiselSentence`,
  `FirstOrder.Arithmetic.omegaConsistent_insert_kreiselSentence_peanoTheory`:
  Kreisel's $\Sigma_3$ sentence separating $\omega$-consistency from soundness.

## References

* Kaave Lajevardi, Saeed Salehi, *On a fallacy concerning I-am-unprovable sentences: what to
  take home from Goedel's introduction*, arXiv:2311.06568 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace FirstOrder.Language.Theory

open FirstOrder FirstOrder.Arithmetic FirstOrder.Language Structure BoundedFormula
open PaperLib.FirstOrder.Language.Theory
  (HilbertProves IsSyntacticallyConsistent isSyntacticallyConsistent_iff_isSatisfiable)

/-- A `Language.arithmetic.Theory` `T` is *$\omega$-consistent* (`T.OmegaConsistent`) if there is
no unary formula `φ` such that `T ⊨ᵇ ∃' φ` while `T ⊨ᵇ ∼(substNumeral φ n)` for every `n : ℕ`.
-/
def OmegaConsistent (T : Language.arithmetic.Theory) : Prop :=
  ¬ ∃ φ : Language.arithmetic.BoundedFormula Empty 1,
    (T ⊨ᵇ ∃' φ) ∧ ∀ n : ℕ, T ⊨ᵇ ∼(substNumeral φ n)

/-- Definitional equation unfolding `Theory.OmegaConsistent`. -/
theorem omegaConsistent_def (T : Language.arithmetic.Theory) :
    T.OmegaConsistent =
      (¬ ∃ φ : Language.arithmetic.BoundedFormula Empty 1,
        (T ⊨ᵇ ∃' φ) ∧ ∀ n : ℕ, T ⊨ᵇ ∼(substNumeral φ n)) := rfl

/-- Unfolding characterization of `Theory.OmegaConsistent`. -/
@[grind =]
theorem omegaConsistent_iff {T : Language.arithmetic.Theory} :
    T.OmegaConsistent ↔
      ∀ φ : Language.arithmetic.BoundedFormula Empty 1,
        (T ⊨ᵇ ∃' φ) → ¬ ∀ n : ℕ, T ⊨ᵇ ∼(substNumeral φ n) := by
  rw [omegaConsistent_def, not_exists]
  exact forall_congr' fun _ ↦ not_and

/-- Universal-quantifier formulation of `Theory.OmegaConsistent`: no unary formula `ξ` has
`T ⊨ᵇ substNumeral ξ n` for all `n : ℕ` while `T ⊨ᵇ ∼(∀' ξ)` (Gödel 1931). -/
theorem omegaConsistent_iff_all {T : Language.arithmetic.Theory} :
    T.OmegaConsistent ↔
      ∀ ξ : Language.arithmetic.BoundedFormula Empty 1,
        (∀ n : ℕ, T ⊨ᵇ substNumeral ξ n) → ¬ (T ⊨ᵇ ∼(∀' ξ)) := by
  rw [omegaConsistent_iff]
  constructor
  · intro h ξ hall hex
    refine h (∼ξ) ?_ (fun n ↦ ?_)
    · exact Theory.models_sentence_iff.mpr fun M ↦ by
        have hm := hex.realize_sentence M
        rw [Sentence.realize_not] at hm
        simp only [Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_all, not_forall] at hm
        simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
          BoundedFormula.realize_not]
        convert hm
    · exact Theory.models_sentence_iff.mpr fun M ↦ by
        have hm := (hall n).realize_sentence M
        rw [realize_substNumeral_evalNumeral_iff] at hm
        rw [Sentence.realize_not, realize_substNumeral_evalNumeral_iff,
          BoundedFormula.realize_not, not_not]
        exact hm
  · intro h φ hex hall
    refine h (∼φ) (fun n ↦ ?_) ?_
    · exact Theory.models_sentence_iff.mpr fun M ↦ by
        have hm := (hall n).realize_sentence M
        rw [Sentence.realize_not, realize_substNumeral_evalNumeral_iff] at hm
        rw [realize_substNumeral_evalNumeral_iff, BoundedFormula.realize_not]
        exact hm
    · exact Theory.models_sentence_iff.mpr fun M ↦ by
        have hm := hex.realize_sentence M
        simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at hm
        rw [Sentence.realize_not]
        simp only [Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_all, BoundedFormula.realize_not, not_forall, not_not]
        convert hm

private lemma models_substNumeral_iff_substBound {T : Language.arithmetic.Theory}
    (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    (T ⊨ᵇ substNumeral φ n) ↔
      (T ⊨ᵇ φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))]) := by
  simp only [Theory.models_sentence_iff]
  refine forall_congr' fun M ↦ ?_
  have h1 : (M ⊨ substNumeral φ n) ↔ φ.Realize Empty.elim ![evalNumeral M n] :=
    realize_substNumeral_evalNumeral_iff φ n
  have h2 : (M ⊨ φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))]) ↔
      φ.Realize Empty.elim ![evalNumeral M n] := by
    simp only [Sentence.Realize, Formula.Realize, realize_substBound,
      Subsingleton.elim (default : Empty → M) Empty.elim]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
    ext i; fin_cases i
    simp [realize_natCast_eq_evalNumeral]
  exact h1.trans h2.symm

private lemma models_not_substNumeral_iff_substBound {T : Language.arithmetic.Theory}
    (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    (T ⊨ᵇ ∼(substNumeral φ n)) ↔
      (T ⊨ᵇ ∼(φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))])) := by
  simp only [Theory.models_sentence_iff]
  refine forall_congr' fun M ↦ ?_
  have h1 : (M ⊨ ∼(substNumeral φ n)) ↔ ¬ φ.Realize Empty.elim ![evalNumeral M n] := by
    rw [Sentence.realize_not, realize_substNumeral_evalNumeral_iff]
  have h2 : (M ⊨ ∼(φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))])) ↔
      ¬ φ.Realize Empty.elim ![evalNumeral M n] := by
    rw [Sentence.realize_not]
    refine not_congr ?_
    simp only [Sentence.Realize, Formula.Realize, realize_substBound,
      Subsingleton.elim (default : Empty → M) Empty.elim]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
    ext i; fin_cases i
    simp [realize_natCast_eq_evalNumeral]
  exact h1.trans h2.symm

/-- Direct-term-substitution characterization of `Theory.OmegaConsistent`. -/
theorem omegaConsistent_iff_substBound {T : Language.arithmetic.Theory} :
    T.OmegaConsistent ↔
      ∀ φ : Language.arithmetic.BoundedFormula Empty 1,
        (T ⊨ᵇ ∃' φ) →
        ¬ ∀ n : ℕ, T ⊨ᵇ ∼(φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))]) := by
  rw [omegaConsistent_iff]
  refine forall_congr' fun φ ↦ imp_congr Iff.rfl (not_congr (forall_congr' fun n ↦ ?_))
  exact models_not_substNumeral_iff_substBound φ n

/-- Every $\omega$-consistent theory is syntactically consistent. -/
theorem OmegaConsistent.isSyntacticallyConsistent {T : Language.arithmetic.Theory}
    (h : T.OmegaConsistent) : IsSyntacticallyConsistent T := by
  intro hbot
  have hbotM : T ⊨ᵇ (⊥ : Language.arithmetic.Sentence) := HilbertProves.models hbot
  refine (omegaConsistent_iff.mp h) ⊥ ?_ fun _ ↦ ?_
  · exact Theory.models_sentence_iff.mpr fun M ↦
      False.elim (by simpa using hbotM.realize_sentence M)
  · exact Theory.models_sentence_iff.mpr fun M ↦
      False.elim (by simpa using hbotM.realize_sentence M)

/-- Every $\omega$-consistent theory is satisfiable (has a model). -/
theorem OmegaConsistent.isSatisfiable {T : Language.arithmetic.Theory}
    (h : T.OmegaConsistent) : T.IsSatisfiable :=
  isSyntacticallyConsistent_iff_isSatisfiable.mp h.isSyntacticallyConsistent

/-- Every theory true in the standard model `ℕ` is $\omega$-consistent. -/
theorem OmegaConsistent.of_models_nat (T : Language.arithmetic.Theory) [ℕ ⊨ T] :
    T.OmegaConsistent := by
  rw [omegaConsistent_iff]
  intro φ hex hall
  have hnat_ex : ℕ ⊨ ∃' φ := hex.realize_sentence ℕ
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex] at hnat_ex
  obtain ⟨n, hn⟩ := hnat_ex
  have hnat_not : ℕ ⊨ ∼(substNumeral φ n) := (hall n).realize_sentence ℕ
  rw [Sentence.realize_not, realize_substNumeral_nat_iff] at hnat_not
  refine hnat_not ?_
  convert hn using 1
  ext i; fin_cases i; rfl

/-- $\omega$-consistency is downward monotone under theory inclusion. -/
theorem OmegaConsistent.mono {T₁ T₂ : Language.arithmetic.Theory} (hsub : T₁ ⊆ T₂)
    (h : T₂.OmegaConsistent) : T₁.OmegaConsistent := by
  rw [omegaConsistent_iff] at h ⊢
  intro φ hex hall
  have hmono : ∀ {σ : Language.arithmetic.Sentence}, (T₁ ⊨ᵇ σ) → (T₂ ⊨ᵇ σ) := fun hσ ↦
    Theory.models_sentence_iff.mpr fun M ↦ by
      have : ↑M ⊨ T₁ := (M.is_model).mono hsub
      exact hσ.realize_sentence M
  exact h φ (hmono hex) fun n ↦ hmono (hall n)

end FirstOrder.Language.Theory

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language Structure BoundedFormula
open PaperLib.FirstOrder.Language.BoundedFormula (weakenLast realize_weakenLast)
open PaperLib.FirstOrder.Language.Theory (hilbertProves_iff_models)

/-! ### 2. $\Pi_3$-Soundness for $\omega$-Consistent Extensions of `robinsonQ` -/

section Pi3Soundness

private def substNumTuple {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k)
    (xs : Fin k → ℕ) : Language.arithmetic.Sentence :=
  φ.substBound (fun i ↦ ((xs i : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0)))

private lemma realize_substNumTuple_iff {M : Type*} [Language.arithmetic.Structure M]
    {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) (xs : Fin k → ℕ) :
    (M ⊨ substNumTuple φ xs) ↔ φ.Realize Empty.elim (fun i ↦ evalNumeral M (xs i)) := by
  simp only [substNumTuple, Sentence.Realize, Formula.Realize, realize_substBound,
    Subsingleton.elim (default : Empty → M) Empty.elim]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext i; simp [realize_natCast_eq_evalNumeral]

private lemma realize_substNumTuple_nat_iff {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) (xs : Fin k → ℕ) :
    (ℕ ⊨ substNumTuple φ xs) ↔ φ.Realize Empty.elim xs := by
  simpa [evalNumeral_nat] using realize_substNumTuple_iff (M := ℕ) φ xs

private lemma isArithDepth_substBound_le {L : Language} [L.IsOrdered] {α : Type*} :
    ∀ {n m : ℕ} (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)),
      (arithDepth (φ.substBound σ)).1 ≤ (arithDepth φ).1 ∧
      (arithDepth (φ.substBound σ)).2 ≤ (arithDepth φ).2
  | _, _, .falsum, _ | _, _, .equal _ _, _ | _, _, .rel _ _, _ => ⟨le_rfl, le_rfl⟩
  | _, _, .imp φ₁ φ₂, σ => by
    by_cases hd : (φ₁.imp φ₂).IsOrderDelta0
    · simp [arithDepth, collapseDepth_of _ (hd.substBound σ)]
    · have i1 := isArithDepth_substBound_le φ₁ σ
      have i2 := isArithDepth_substBound_le φ₂ σ
      by_cases hs : ((φ₁.imp φ₂).substBound σ).IsOrderDelta0
      · simp [arithDepth, collapseDepth_of _ hs]
      · simp only [arithDepth_def, substBound] at hs hd ⊢
        rw [collapseDepth_imp_of_not _ hs, collapseDepth_imp_of_not _ hd]
        exact ⟨max_le_max i1.2 i2.1, max_le_max i1.1 i2.2⟩
  | _, m, .all φ, σ => by
    by_cases hd : φ.all.IsOrderDelta0
    · simp [arithDepth, collapseDepth_of _ (hd.substBound σ)]
    · have ih := isArithDepth_substBound_le φ (Fin.snoc
        (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (Term.var (.inr (Fin.last m))))
      by_cases hs : (φ.all.substBound σ).IsOrderDelta0
      · simp [arithDepth, collapseDepth_of _ hs]
      · simp only [arithDepth_def, substBound] at hs hd ⊢
        rw [collapseDepth_all_of_not _ hs, collapseDepth_all_of_not _ hd]
        exact ⟨Nat.add_le_add_right (max_le_max le_rfl ih.2) 1, max_le_max le_rfl ih.2⟩

private lemma isArithSigma_substBound {n m d : ℕ} {φ : Language.arithmetic.BoundedFormula Empty n}
    (σ : Fin n → Language.arithmetic.Term (Empty ⊕ Fin m)) (hφ : φ.IsArithSigma d) :
    (φ.substBound σ).IsArithSigma d :=
  le_trans (isArithDepth_substBound_le φ σ).1 hφ

private lemma isArithSigma_substNumeral {n : ℕ} (hn : 1 ≤ n)
    {φ : Language.arithmetic.BoundedFormula Empty 1} (hφ : φ.IsArithSigma n) (c : ℕ) :
    (substNumeral φ c).IsArithSigma n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [substNumeral_def]
  exact ((IsAtomic.equal _ _).isOrderDelta0.isArithSigma (m + 1) |>.inf hφ).ex

private lemma isArithSigma_substNumTuple {k d : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsArithSigma d)
    (xs : Fin k → ℕ) : (substNumTuple φ xs).IsArithSigma d :=
  le_trans (isArithDepth_substBound_le φ _).1 hφ

private lemma isArithPi_substNumTuple {k d : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsArithPi d)
    (xs : Fin k → ℕ) : (substNumTuple φ xs).IsArithPi d :=
  le_trans (isArithDepth_substBound_le φ _).2 hφ

private lemma realize_isArithSigma_one_and_pi_one :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) (xs : Fin k → ℕ),
      (φ.IsArithSigma 1 → φ.Realize Empty.elim xs → theoryR ⊨ᵇ substNumTuple φ xs) ∧
      (φ.IsArithPi 1 → ¬ φ.Realize Empty.elim xs → theoryR ⊨ᵇ ∼(substNumTuple φ xs)) := by
  intro k φ
  induction φ with
  | falsum =>
    intro xs
    refine ⟨fun _ h ↦ h.elim, fun _ _ ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
    rw [Sentence.realize_not, realize_substNumTuple_iff]
    exact BoundedFormula.realize_bot.mp
  | equal t₁ t₂ =>
    intro xs
    refine ⟨fun _ h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_,
      fun _ h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
    · have _ : M ⊨ theoryR := M.is_model
      rw [realize_substNumTuple_iff]
      exact (realize_isOrderDelta0_evalNumeral_iff (M := M)
        (IsAtomic.equal t₁ t₂).isOrderDelta0 xs).mpr h
    · have _ : M ⊨ theoryR := M.is_model
      rw [Sentence.realize_not, realize_substNumTuple_iff]
      intro hm
      exact h ((realize_isOrderDelta0_evalNumeral_iff (M := M)
        (IsAtomic.equal t₁ t₂).isOrderDelta0 xs).mp hm)
  | rel R ts =>
    intro xs
    refine ⟨fun _ h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_,
      fun _ h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
    · have _ : M ⊨ theoryR := M.is_model
      rw [realize_substNumTuple_iff]
      exact (realize_isOrderDelta0_evalNumeral_iff (M := M)
        (IsAtomic.rel R ts).isOrderDelta0 xs).mpr h
    · have _ : M ⊨ theoryR := M.is_model
      rw [Sentence.realize_not, realize_substNumTuple_iff]
      intro hm
      exact h ((realize_isOrderDelta0_evalNumeral_iff (M := M)
        (IsAtomic.rel R ts).isOrderDelta0 xs).mp hm)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    by_cases hd : (φ₁.imp φ₂).IsOrderDelta0
    · refine ⟨fun _ h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_,
        fun _ h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
      · have _ : M ⊨ theoryR := M.is_model
        rw [realize_substNumTuple_iff]
        exact (realize_isOrderDelta0_evalNumeral_iff (M := M) hd xs).mpr h
      · have _ : M ⊨ theoryR := M.is_model
        rw [Sentence.realize_not, realize_substNumTuple_iff]
        intro hm
        exact h ((realize_isOrderDelta0_evalNumeral_iff (M := M) hd xs).mp hm)
    · constructor
      · intro hsig hreal
        have h1p : φ₁.IsArithPi 1 := by
          rw [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] at hsig
          exact le_trans (le_max_left _ _) hsig
        have h2s : φ₂.IsArithSigma 1 := by
          rw [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] at hsig
          exact le_trans (le_max_right _ _) hsig
        rw [BoundedFormula.realize_imp] at hreal
        by_cases h1 : φ₁.Realize Empty.elim xs
        · have hent := (ih₂ xs).1 h2s (hreal h1)
          exact Theory.models_sentence_iff.mpr fun M ↦ by
            have hm := hent.realize_sentence M
            rw [realize_substNumTuple_iff] at hm ⊢
            exact fun _ ↦ hm
        · have hent := (ih₁ xs).2 h1p h1
          exact Theory.models_sentence_iff.mpr fun M ↦ by
            have hm := hent.realize_sentence M
            rw [Sentence.realize_not, realize_substNumTuple_iff] at hm
            rw [realize_substNumTuple_iff]
            exact fun hM ↦ False.elim (hm hM)
      · intro hpi hreal
        have h1s : φ₁.IsArithSigma 1 := by
          rw [isArithPi_iff, arithPiDepth_imp_of_not hd] at hpi
          exact le_trans (le_max_left _ _) hpi
        have h2p : φ₂.IsArithPi 1 := by
          rw [isArithPi_iff, arithPiDepth_imp_of_not hd] at hpi
          exact le_trans (le_max_right _ _) hpi
        rw [BoundedFormula.realize_imp, not_imp] at hreal
        have he1 := (ih₁ xs).1 h1s hreal.1
        have he2 := (ih₂ xs).2 h2p hreal.2
        exact Theory.models_sentence_iff.mpr fun M ↦ by
          have hm1 := he1.realize_sentence M
          have hm2 := he2.realize_sentence M
          rw [realize_substNumTuple_iff] at hm1
          rw [Sentence.realize_not, realize_substNumTuple_iff] at hm2
          rw [Sentence.realize_not, realize_substNumTuple_iff]
          exact fun himp ↦ hm2 (himp hm1)
  | @all k ψ ih =>
    intro xs
    by_cases hd : ψ.all.IsOrderDelta0
    · refine ⟨fun _ h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_,
        fun _ h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
      · have _ : M ⊨ theoryR := M.is_model
        rw [realize_substNumTuple_iff]
        exact (realize_isOrderDelta0_evalNumeral_iff (M := M) hd xs).mpr h
      · have _ : M ⊨ theoryR := M.is_model
        rw [Sentence.realize_not, realize_substNumTuple_iff]
        intro hm
        exact h ((realize_isOrderDelta0_evalNumeral_iff (M := M) hd xs).mp hm)
    · constructor
      · intro hsig
        rw [isArithSigma_iff, arithSigmaDepth_all_of_not hd] at hsig
        omega
      · intro hpi hreal
        have hψp : ψ.IsArithPi 1 := by
          rw [isArithPi_iff, arithPiDepth_all_of_not hd] at hpi
          exact le_trans (le_max_right _ _) hpi
        rw [BoundedFormula.realize_all, not_forall] at hreal
        obtain ⟨a, ha⟩ := hreal
        have he := (ih (Fin.snoc xs a)).2 hψp ha
        exact Theory.models_sentence_iff.mpr fun M ↦ by
          have hm := he.realize_sentence M
          rw [Sentence.realize_not, realize_substNumTuple_iff] at hm
          rw [Sentence.realize_not, realize_substNumTuple_iff]
          intro hall
          have hMa := BoundedFormula.realize_all.mp hall (evalNumeral M a)
          refine hm ?_
          convert hMa using 1
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma robinsonQ_models_of_theoryR {σ : Language.arithmetic.Sentence}
    (h : theoryR ⊨ᵇ σ) : robinsonQ ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
    exact h.realize_sentence M

private lemma fin_snoc_default1 {α : Type*} (a : α) : Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {M : Type*} [Language.arithmetic.Structure M] {m : ℕ}
    (vs : Fin m → M) (i : Fin m) :
    Term.realize (Sum.elim Empty.elim vs) (&i : Language.arithmetic.Term (Empty ⊕ Fin m)) =
      vs i := rfl

private lemma exists_evalNumeral_add_of_models_robinsonQ {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ robinsonQ] {x y : M} {n : ℕ}
    (hxy : Structure.funMap addFunc ![x, y] = evalNumeral M n) :
    ∃ k ≤ n, x = evalNumeral M (n - k) ∧ y = evalNumeral M k := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
  have hm := (inferInstance : M ⊨ robinsonQ)
  rw [robinsonQ_def, Theory.model_iff] at hm
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    Term.realize_le, realize_add, realize_mul, realize_zero, realize_one, fin_snoc_default1,
    fin_snoc_single, fin_snoc_pair, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  rcases hm with ⟨h1, h2, _, h4, h5, _, _, h8⟩
  have hle : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
      ![y, evalNumeral M n] := by
    rw [← leOfStructure_le_iff]
    exact (h8 y (evalNumeral M n)).mpr ⟨x, hxy⟩
  obtain ⟨k, _, rfl⟩ := (relMap_le_evalNumeral_iff y n).mp hle
  have hsplit : ∀ (k n : ℕ) (u : M),
      u + evalNumeral M k = evalNumeral M n → k ≤ n ∧ u = evalNumeral M (n - k) := by
    intro k
    induction k with
    | zero =>
      intro n u hu
      rw [evalNumeral_zero] at hu
      change u + (0 : M) = evalNumeral M n at hu
      rw [h4 u] at hu
      exact ⟨Nat.zero_le n, hu⟩
    | succ k ih =>
      intro n u hu
      have hsucc : u + (evalNumeral M k + 1) = evalNumeral M n := by
        simpa [evalNumeral_succ, one_def] using hu
      rw [h5 u (evalNumeral M k)] at hsucc
      cases n with
      | zero =>
        rw [evalNumeral_zero] at hsucc
        exact absurd hsucc (h1 _)
      | succ m =>
        have hm' : evalNumeral M (m + 1) = evalNumeral M m + 1 := by
          simpa [one_def] using evalNumeral_succ M m
        rw [hm'] at hsucc
        obtain ⟨hkm, hu'⟩ := ih m u (h2 _ _ hsucc)
        exact ⟨Nat.succ_le_succ hkm, by simpa [Nat.succ_sub_succ_eq_sub] using hu'⟩
  obtain ⟨hkn, rfl⟩ := hsplit k n x hxy
  exact ⟨k, hkn, rfl, rfl⟩

private lemma fun_evalNumeral_snoc_castSucc {M : Type*} [Language.arithmetic.Structure M]
    {k : ℕ} (xs : Fin k → ℕ) (n : ℕ) :
    (fun i : Fin (k + 1) ↦ evalNumeral M (Fin.snoc (α := fun _ ↦ ℕ) xs n i)) ∘ Fin.castSucc =
      fun i ↦ evalNumeral M (xs i) := by
  ext i; simp

private lemma fun_snoc_castSucc_eq {α : Type*} {k : ℕ} (xs : Fin k → α) (z : α) :
    (Fin.snoc (α := fun _ ↦ α) xs z) ∘ Fin.castSucc = xs := by
  ext i; simp

private lemma realize_isArithSigma_two_and_pi_two :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
      (φ.IsArithSigma 2 → ∃ Θ : Language.arithmetic.BoundedFormula Empty (k + 1),
        (∀ (M : Type) [Language.arithmetic.Structure M] [M ⊨ robinsonQ] (xs : Fin k → M),
          φ.Realize Empty.elim xs → ∃ z : M, Θ.Realize Empty.elim (Fin.snoc xs z)) ∧
        (∀ (xs : Fin k → ℕ), ¬ φ.Realize Empty.elim xs → ∀ n : ℕ,
          robinsonQ ⊨ᵇ ∼(substNumTuple Θ (Fin.snoc xs n)))) ∧
      (φ.IsArithPi 2 → ∃ Θ : Language.arithmetic.BoundedFormula Empty (k + 1),
        (∀ (M : Type) [Language.arithmetic.Structure M] [M ⊨ robinsonQ] (xs : Fin k → M),
          ¬ φ.Realize Empty.elim xs → ∃ z : M, Θ.Realize Empty.elim (Fin.snoc xs z)) ∧
        (∀ (xs : Fin k → ℕ), φ.Realize Empty.elim xs → ∀ n : ℕ,
          robinsonQ ⊨ᵇ ∼(substNumTuple Θ (Fin.snoc xs n)))) := by
  intro k φ
  induction φ with
  | falsum =>
    refine ⟨fun _ ↦ ⟨⊥, fun M _ _ _ h ↦ False.elim h, fun _ _ n ↦
      Theory.models_sentence_iff.mpr fun M ↦ ?_⟩,
      fun _ ↦ ⟨⊤, fun M _ _ _ _ ↦ ⟨evalNumeral M 0, BoundedFormula.realize_top.mpr trivial⟩,
        fun _ h ↦ False.elim h⟩⟩
    rw [Sentence.realize_not, realize_substNumTuple_iff]
    exact BoundedFormula.realize_bot.mp
  | @equal k t₁ t₂ =>
    refine ⟨fun _ ↦ ⟨weakenLast (t₁.bdEqual t₂), fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩,
      fun xs h n ↦ ?_⟩, fun _ ↦ ⟨weakenLast (∼(t₁.bdEqual t₂)),
      fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩, fun xs h n ↦ ?_⟩⟩
    · rwa [realize_weakenLast, fun_snoc_castSucc_eq]
    · have hq := robinsonQ_models_of_theoryR ((realize_isArithSigma_one_and_pi_one
        (t₁.bdEqual t₂) xs).2 ((IsAtomic.equal t₁ t₂).isOrderDelta0.isArithPi 1) h)
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have hm := hq.realize_sentence M
      rw [Sentence.realize_not, realize_substNumTuple_iff] at hm ⊢
      rwa [realize_weakenLast, fun_evalNumeral_snoc_castSucc]
    · rwa [realize_weakenLast, BoundedFormula.realize_not, fun_snoc_castSucc_eq]
    · have hq := robinsonQ_models_of_theoryR ((realize_isArithSigma_one_and_pi_one
        (t₁.bdEqual t₂) xs).1 ((IsAtomic.equal t₁ t₂).isOrderDelta0.isArithSigma 1) h)
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have hm := hq.realize_sentence M
      rw [realize_substNumTuple_iff] at hm
      rw [Sentence.realize_not, realize_substNumTuple_iff, realize_weakenLast,
        BoundedFormula.realize_not, fun_evalNumeral_snoc_castSucc]
      exact fun hc ↦ hc hm
  | @rel k l R ts =>
    refine ⟨fun _ ↦ ⟨weakenLast (rel R ts), fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩,
      fun xs h n ↦ ?_⟩, fun _ ↦ ⟨weakenLast (∼(rel R ts)),
      fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩, fun xs h n ↦ ?_⟩⟩
    · rwa [realize_weakenLast, fun_snoc_castSucc_eq]
    · have hq := robinsonQ_models_of_theoryR ((realize_isArithSigma_one_and_pi_one
        (rel R ts) xs).2 ((IsAtomic.rel R ts).isOrderDelta0.isArithPi 1) h)
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have hm := hq.realize_sentence M
      rw [Sentence.realize_not, realize_substNumTuple_iff] at hm ⊢
      rwa [realize_weakenLast, fun_evalNumeral_snoc_castSucc]
    · rwa [realize_weakenLast, BoundedFormula.realize_not, fun_snoc_castSucc_eq]
    · have hq := robinsonQ_models_of_theoryR ((realize_isArithSigma_one_and_pi_one
        (rel R ts) xs).1 ((IsAtomic.rel R ts).isOrderDelta0.isArithSigma 1) h)
      refine Theory.models_sentence_iff.mpr fun M ↦ ?_
      have hm := hq.realize_sentence M
      rw [realize_substNumTuple_iff] at hm
      rw [Sentence.realize_not, realize_substNumTuple_iff, realize_weakenLast,
        BoundedFormula.realize_not, fun_evalNumeral_snoc_castSucc]
      exact fun hc ↦ hc hm
  | @imp k φ₁ φ₂ ih₁ ih₂ =>
    by_cases hd : (φ₁.imp φ₂).IsOrderDelta0
    · refine ⟨fun _ ↦ ⟨weakenLast (φ₁.imp φ₂), fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩,
        fun xs h n ↦ ?_⟩, fun _ ↦ ⟨weakenLast (∼(φ₁.imp φ₂)),
        fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩, fun xs h n ↦ ?_⟩⟩
      · rwa [realize_weakenLast, fun_snoc_castSucc_eq]
      · have hq := robinsonQ_models_of_theoryR
          ((realize_isArithSigma_one_and_pi_one (φ₁.imp φ₂) xs).2 (hd.isArithPi 1) h)
        refine Theory.models_sentence_iff.mpr fun M ↦ ?_
        have hm := hq.realize_sentence M
        rw [Sentence.realize_not, realize_substNumTuple_iff] at hm ⊢
        rwa [realize_weakenLast, fun_evalNumeral_snoc_castSucc]
      · rwa [realize_weakenLast, BoundedFormula.realize_not, fun_snoc_castSucc_eq]
      · have hq := robinsonQ_models_of_theoryR
          ((realize_isArithSigma_one_and_pi_one (φ₁.imp φ₂) xs).1 (hd.isArithSigma 1) h)
        refine Theory.models_sentence_iff.mpr fun M ↦ ?_
        have hm := hq.realize_sentence M
        rw [realize_substNumTuple_iff] at hm
        rw [Sentence.realize_not, realize_substNumTuple_iff, realize_weakenLast,
          BoundedFormula.realize_not, fun_evalNumeral_snoc_castSucc]
        exact fun hc ↦ hc hm
    · constructor
      · intro hsig
        have h1p : φ₁.IsArithPi 2 := by
          rw [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] at hsig
          exact le_trans (le_max_left _ _) hsig
        have h2s : φ₂.IsArithSigma 2 := by
          rw [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] at hsig
          exact le_trans (le_max_right _ _) hsig
        obtain ⟨Θ₁, hΘ₁_sat, hΘ₁_ref⟩ := ih₁.2 h1p
        obtain ⟨Θ₂, hΘ₂_sat, hΘ₂_ref⟩ := ih₂.1 h2s
        refine ⟨Θ₁ ⊔ Θ₂, fun M _ _ xs himp ↦ ?_, fun xs hnimp n ↦ ?_⟩
        · rw [BoundedFormula.realize_imp] at himp
          by_cases h1 : φ₁.Realize Empty.elim xs
          · obtain ⟨z, hz⟩ := hΘ₂_sat M xs (himp h1)
            exact ⟨z, BoundedFormula.realize_sup.mpr (Or.inr hz)⟩
          · obtain ⟨z, hz⟩ := hΘ₁_sat M xs h1
            exact ⟨z, BoundedFormula.realize_sup.mpr (Or.inl hz)⟩
        · rw [BoundedFormula.realize_imp, not_imp] at hnimp
          have hq1 := hΘ₁_ref xs hnimp.1 n
          have hq2 := hΘ₂_ref xs hnimp.2 n
          refine Theory.models_sentence_iff.mpr fun M ↦ ?_
          have hm1 := hq1.realize_sentence M
          have hm2 := hq2.realize_sentence M
          rw [Sentence.realize_not, realize_substNumTuple_iff] at hm1 hm2 ⊢
          rw [BoundedFormula.realize_sup]
          exact fun h ↦ h.elim hm1 hm2
      · intro hpi
        have h1s : φ₁.IsArithSigma 2 := by
          rw [isArithPi_iff, arithPiDepth_imp_of_not hd] at hpi
          exact le_trans (le_max_left _ _) hpi
        have h2p : φ₂.IsArithPi 2 := by
          rw [isArithPi_iff, arithPiDepth_imp_of_not hd] at hpi
          exact le_trans (le_max_right _ _) hpi
        obtain ⟨Θ₁, hΘ₁_sat, hΘ₁_ref⟩ := ih₁.1 h1s
        obtain ⟨Θ₂, hΘ₂_sat, hΘ₂_ref⟩ := ih₂.2 h2p
        let σ₁ : Fin (k + 1) → Language.arithmetic.Term (Empty ⊕ Fin (k + 3)) :=
          Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
            (&(Fin.castSucc (Fin.last (k + 1))))
        let σ₂ : Fin (k + 1) → Language.arithmetic.Term (Empty ⊕ Fin (k + 3)) :=
          Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
            (&(Fin.last (k + 2)))
        let Θ : Language.arithmetic.BoundedFormula Empty (k + 1) :=
          ∃' ∃' (((&(Fin.castSucc (Fin.castSucc (Fin.last k))) :
              Language.arithmetic.Term (Empty ⊕ Fin (k + 3))) ='
            (&(Fin.castSucc (Fin.last (k + 1))) + &(Fin.last (k + 2)))) ⊓
            Θ₁.substBound σ₁ ⊓ Θ₂.substBound σ₂)
        have hΘ_M : ∀ {M : Type} [Language.arithmetic.Structure M] (xs : Fin k → M) (z : M),
            Θ.Realize Empty.elim (Fin.snoc xs z) ↔
              ∃ z₁ z₂ : M, z = Structure.funMap addFunc ![z₁, z₂] ∧
                Θ₁.Realize Empty.elim (Fin.snoc xs z₁) ∧
                Θ₂.Realize Empty.elim (Fin.snoc xs z₂) := fun {M} _ xs z ↦ by
          simp only [Θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
            BoundedFormula.realize_bdEqual, realize_substBound]
          refine exists_congr fun z₁ ↦ exists_congr fun z₂ ↦ ?_
          have hvarz : (Term.realize (Sum.elim Empty.elim
              (Fin.snoc (Fin.snoc (Fin.snoc xs z) z₁) z₂))
              (&(Fin.castSucc (Fin.castSucc (Fin.last k))) :
                Language.arithmetic.Term (Empty ⊕ Fin (k + 3)))) = z := by
            simp
          have hvar12 : (Term.realize (Sum.elim Empty.elim
              (Fin.snoc (Fin.snoc (Fin.snoc xs z) z₁) z₂))
              (&(Fin.castSucc (Fin.last (k + 1))) + &(Fin.last (k + 2)) :
                Language.arithmetic.Term (Empty ⊕ Fin (k + 3)))) =
              Structure.funMap addFunc ![z₁, z₂] := by
            rw [add_def, Term.realize_functions_apply₂]
            congr 1; ext i; fin_cases i <;> simp
          have hσ1 : (fun i ↦ (σ₁ i).realize
              (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xs z) z₁) z₂))) =
              Fin.snoc xs z₁ :=
            funext fun i ↦ Fin.lastCases (by simp [σ₁]) (fun _ ↦ by simp [σ₁]) i
          have hσ2 : (fun i ↦ (σ₂ i).realize
              (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xs z) z₁) z₂))) =
              Fin.snoc xs z₂ :=
            funext fun i ↦ Fin.lastCases (by simp [σ₂]) (fun _ ↦ by simp [σ₂]) i
          rw [hvarz, hvar12, hσ1, hσ2, and_assoc]
        refine ⟨Θ, fun M _ _ xs hnimp ↦ ?_, fun xs himp n ↦ ?_⟩
        · rw [BoundedFormula.realize_imp, not_imp] at hnimp
          obtain ⟨z₁, hz₁⟩ := hΘ₁_sat M xs hnimp.1
          obtain ⟨z₂, hz₂⟩ := hΘ₂_sat M xs hnimp.2
          exact ⟨Structure.funMap addFunc ![z₁, z₂], (hΘ_M xs _).mpr ⟨z₁, z₂, rfl, hz₁, hz₂⟩⟩
        · refine Theory.models_sentence_iff.mpr fun M ↦ ?_
          have _ : M ⊨ robinsonQ := M.is_model
          rw [Sentence.realize_not, realize_substNumTuple_iff]
          have heq : (fun i : Fin (k + 1) ↦ evalNumeral M (Fin.snoc (α := fun _ ↦ ℕ) xs n i)) =
              Fin.snoc (fun i ↦ evalNumeral M (xs i)) (evalNumeral M n) := by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          rw [heq, hΘ_M]
          rintro ⟨z₁, z₂, hadd, hz₁, hz₂⟩
          obtain ⟨m, _, rfl, rfl⟩ := exists_evalNumeral_add_of_models_robinsonQ hadd.symm
          rw [BoundedFormula.realize_imp] at himp
          by_cases h1 : φ₁.Realize Empty.elim xs
          · have hq2 := (hΘ₂_ref xs (himp h1) m).realize_sentence M
            rw [Sentence.realize_not, realize_substNumTuple_iff] at hq2
            refine hq2 ?_
            convert hz₂ using 1
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          · have hq1 := (hΘ₁_ref xs h1 (n - m)).realize_sentence M
            rw [Sentence.realize_not, realize_substNumTuple_iff] at hq1
            refine hq1 ?_
            convert hz₁ using 1
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  | @all k ψ ih =>
    by_cases hd : ψ.all.IsOrderDelta0
    · refine ⟨fun _ ↦ ⟨weakenLast ψ.all, fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩,
        fun xs h n ↦ ?_⟩, fun _ ↦ ⟨weakenLast (∼ψ.all),
        fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩, fun xs h n ↦ ?_⟩⟩
      · rwa [realize_weakenLast, fun_snoc_castSucc_eq]
      · have hq := robinsonQ_models_of_theoryR
          ((realize_isArithSigma_one_and_pi_one ψ.all xs).2 (hd.isArithPi 1) h)
        refine Theory.models_sentence_iff.mpr fun M ↦ ?_
        have hm := hq.realize_sentence M
        rw [Sentence.realize_not, realize_substNumTuple_iff] at hm ⊢
        rwa [realize_weakenLast, fun_evalNumeral_snoc_castSucc]
      · rwa [realize_weakenLast, BoundedFormula.realize_not, fun_snoc_castSucc_eq]
      · have hq := robinsonQ_models_of_theoryR
          ((realize_isArithSigma_one_and_pi_one ψ.all xs).1 (hd.isArithSigma 1) h)
        refine Theory.models_sentence_iff.mpr fun M ↦ ?_
        have hm := hq.realize_sentence M
        rw [realize_substNumTuple_iff] at hm
        rw [Sentence.realize_not, realize_substNumTuple_iff, realize_weakenLast,
          BoundedFormula.realize_not, fun_evalNumeral_snoc_castSucc]
        exact fun hc ↦ hc hm
    · constructor
      · intro hsig
        have hψp : ψ.IsArithPi 1 := by
          rw [isArithSigma_iff, arithSigmaDepth_all_of_not hd] at hsig
          exact le_trans (le_max_right _ _) (Nat.succ_le_succ_iff.mp hsig)
        refine ⟨weakenLast ψ.all, fun M _ _ xs h ↦ ⟨evalNumeral M 0, ?_⟩, fun xs h n ↦ ?_⟩
        · rwa [realize_weakenLast, fun_snoc_castSucc_eq]
        · have hq := robinsonQ_models_of_theoryR
            ((realize_isArithSigma_one_and_pi_one ψ.all xs).2 hψp.all h)
          refine Theory.models_sentence_iff.mpr fun M ↦ ?_
          have hm := hq.realize_sentence M
          rw [Sentence.realize_not, realize_substNumTuple_iff] at hm ⊢
          rwa [realize_weakenLast, fun_evalNumeral_snoc_castSucc]
      · intro hpi
        have hψp : ψ.IsArithPi 2 := by
          rw [isArithPi_iff, arithPiDepth_all_of_not hd] at hpi
          exact le_trans (le_max_right _ _) hpi
        obtain ⟨Θ₁, hΘ₁_sat, hΘ₁_ref⟩ := ih.2 hψp
        let σ : Fin (k + 2) → Language.arithmetic.Term (Empty ⊕ Fin (k + 3)) :=
          Fin.snoc (Fin.snoc (fun i : Fin k ↦
              &(Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
            (&(Fin.castSucc (Fin.last (k + 1))))) (&(Fin.last (k + 2)))
        let Θ : Language.arithmetic.BoundedFormula Empty (k + 1) :=
          ∃' ∃' (((&(Fin.castSucc (Fin.castSucc (Fin.last k))) :
              Language.arithmetic.Term (Empty ⊕ Fin (k + 3))) ='
            (&(Fin.castSucc (Fin.last (k + 1))) + &(Fin.last (k + 2)))) ⊓ Θ₁.substBound σ)
        have hΘ_M : ∀ {M : Type} [Language.arithmetic.Structure M] (xs : Fin k → M) (z : M),
            Θ.Realize Empty.elim (Fin.snoc xs z) ↔
              ∃ y w : M, z = Structure.funMap addFunc ![y, w] ∧
                Θ₁.Realize Empty.elim (Fin.snoc (Fin.snoc xs y) w) := fun {M} _ xs z ↦ by
          simp only [Θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
            BoundedFormula.realize_bdEqual, realize_substBound]
          refine exists_congr fun y ↦ exists_congr fun w ↦ ?_
          have hvarz : (Term.realize (Sum.elim Empty.elim
              (Fin.snoc (Fin.snoc (Fin.snoc xs z) y) w))
              (&(Fin.castSucc (Fin.castSucc (Fin.last k))) :
                Language.arithmetic.Term (Empty ⊕ Fin (k + 3)))) = z := by
            simp
          have hvar12 : (Term.realize (Sum.elim Empty.elim
              (Fin.snoc (Fin.snoc (Fin.snoc xs z) y) w))
              (&(Fin.castSucc (Fin.last (k + 1))) + &(Fin.last (k + 2)) :
                Language.arithmetic.Term (Empty ⊕ Fin (k + 3)))) =
              Structure.funMap addFunc ![y, w] := by
            rw [add_def, Term.realize_functions_apply₂]
            congr 1; ext i; fin_cases i <;> simp
          have hσ : (fun i ↦ (σ i).realize
              (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xs z) y) w))) =
              Fin.snoc (Fin.snoc xs y) w :=
            funext fun i ↦ Fin.lastCases (by simp [σ])
              (fun j ↦ Fin.lastCases (by simp [σ]) (fun _ ↦ by simp [σ]) j) i
          rw [hvarz, hvar12, hσ]
        refine ⟨Θ, fun M _ _ xs hnall ↦ ?_, fun xs hall n ↦ ?_⟩
        · rw [BoundedFormula.realize_all, not_forall] at hnall
          obtain ⟨y, hy⟩ := hnall
          obtain ⟨w, hw⟩ := hΘ₁_sat M (Fin.snoc xs y) hy
          exact ⟨Structure.funMap addFunc ![y, w], (hΘ_M xs _).mpr ⟨y, w, rfl, hw⟩⟩
        · refine Theory.models_sentence_iff.mpr fun M ↦ ?_
          have _ : M ⊨ robinsonQ := M.is_model
          rw [Sentence.realize_not, realize_substNumTuple_iff]
          have heq : (fun i : Fin (k + 1) ↦ evalNumeral M (Fin.snoc (α := fun _ ↦ ℕ) xs n i)) =
              Fin.snoc (fun i ↦ evalNumeral M (xs i)) (evalNumeral M n) := by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          rw [heq, hΘ_M]
          rintro ⟨y, w, hadd, hw⟩
          obtain ⟨m, _, rfl, rfl⟩ := exists_evalNumeral_add_of_models_robinsonQ hadd.symm
          rw [BoundedFormula.realize_all] at hall
          have hq := (hΘ₁_ref (Fin.snoc xs (n - m)) (hall (n - m)) m).realize_sentence M
          rw [Sentence.realize_not, realize_substNumTuple_iff] at hq
          refine hq ?_
          convert hw using 1
          ext i; refine Fin.lastCases ?_
            (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) i <;> simp

private lemma not_models_isArithSigma_two_of_omegaConsistent {T : Language.arithmetic.Theory}
    (hsub : robinsonQ ⊆ T) (hω : T.OmegaConsistent) {χ : Language.arithmetic.Sentence}
    (hχ : χ.IsArithSigma 2) (hfalse : ¬ (ℕ ⊨ χ)) (hmod : T ⊨ᵇ χ) : False := by
  obtain ⟨Θ, hsat, href⟩ := (realize_isArithSigma_two_and_pi_two χ).1 hχ
  have hex : T ⊨ᵇ ∃' Θ := Theory.models_sentence_iff.mpr fun M ↦ by
    have hM_T : M ⊨ T := M.is_model
    have hM_Q : M ⊨ robinsonQ := hM_T.mono hsub
    have hMχ : BoundedFormula.Realize χ (Empty.elim : Empty → ↑M) finZeroElim := by
      have hm := hmod.realize_sentence M
      rw [Sentence.Realize, Formula.Realize] at hm
      convert hm
    obtain ⟨z, hz⟩ := hsat (↑M) finZeroElim hMχ
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    exact ⟨z, by
      convert hz using 1
      ext i; fin_cases i; rfl⟩
  have hnot_false : ¬ BoundedFormula.Realize χ (Empty.elim : Empty → ℕ) finZeroElim :=
    fun hc ↦ hfalse <| by
      rw [Sentence.Realize, Formula.Realize]
      convert hc
  refine (Theory.omegaConsistent_iff.mp hω) Θ hex fun n ↦ ?_
  have hqn := href finZeroElim hnot_false n
  refine Theory.models_sentence_iff.mpr fun M ↦ ?_
  have hM_Q : ↑M ⊨ robinsonQ := (M.is_model).mono hsub
  have hm := hqn.realize_sentence M
  rw [Sentence.realize_not, realize_substNumeral_evalNumeral_iff]
  rw [Sentence.realize_not, realize_substNumTuple_iff] at hm
  intro hc
  refine hm ?_
  convert hc using 1
  ext i; fin_cases i; rfl

private lemma reduce_isArithPi_three_and_sigma_three :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) (xs : Fin k → ℕ),
      (φ.IsArithPi 3 → ¬ φ.Realize Empty.elim xs → ∃ χ : Language.arithmetic.Sentence,
        χ.IsArithSigma 2 ∧ ¬ (ℕ ⊨ χ) ∧ robinsonQ ⊨ᵇ (substNumTuple φ xs ⟹ χ)) ∧
      (φ.IsArithSigma 3 → φ.Realize Empty.elim xs → ∃ χ : Language.arithmetic.Sentence,
        χ.IsArithSigma 2 ∧ ¬ (ℕ ⊨ χ) ∧ robinsonQ ⊨ᵇ (∼(substNumTuple φ xs) ⟹ χ)) := by
  intro k φ
  induction φ with
  | falsum =>
    intro xs
    refine ⟨fun _ _ ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
      Theory.models_sentence_iff.mpr fun M ↦ ?_⟩, fun _ h ↦ h.elim⟩
    rw [Sentence.realize_imp, realize_substNumTuple_iff]
    exact fun hc ↦ False.elim (BoundedFormula.realize_bot.mp hc)
  | @equal k t₁ t₂ =>
    intro xs
    refine ⟨fun _ h ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
        robinsonQ_models_of_theoryR <| by
          have hq := (realize_isArithSigma_one_and_pi_one (t₁.bdEqual t₂) xs).2
            ((IsAtomic.equal t₁ t₂).isOrderDelta0.isArithPi 1) h
          exact Theory.models_sentence_iff.mpr fun M ↦ by
            have hm := hq.realize_sentence M
            rw [Sentence.realize_not] at hm
            rw [Sentence.realize_imp]; exact fun hc ↦ False.elim (hm hc)⟩,
      fun _ h ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
        robinsonQ_models_of_theoryR <| by
          have hq := (realize_isArithSigma_one_and_pi_one (t₁.bdEqual t₂) xs).1
            ((IsAtomic.equal t₁ t₂).isOrderDelta0.isArithSigma 1) h
          exact Theory.models_sentence_iff.mpr fun M ↦ by
            have hm := hq.realize_sentence M
            rw [Sentence.realize_imp, Sentence.realize_not]
            exact fun hnc ↦ False.elim (hnc hm)⟩⟩
  | @rel k l R ts =>
    intro xs
    refine ⟨fun _ h ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
        robinsonQ_models_of_theoryR <| by
          have hq := (realize_isArithSigma_one_and_pi_one (rel R ts) xs).2
            ((IsAtomic.rel R ts).isOrderDelta0.isArithPi 1) h
          exact Theory.models_sentence_iff.mpr fun M ↦ by
            have hm := hq.realize_sentence M
            rw [Sentence.realize_not] at hm
            rw [Sentence.realize_imp]; exact fun hc ↦ False.elim (hm hc)⟩,
      fun _ h ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
        robinsonQ_models_of_theoryR <| by
          have hq := (realize_isArithSigma_one_and_pi_one (rel R ts) xs).1
            ((IsAtomic.rel R ts).isOrderDelta0.isArithSigma 1) h
          exact Theory.models_sentence_iff.mpr fun M ↦ by
            have hm := hq.realize_sentence M
            rw [Sentence.realize_imp, Sentence.realize_not]
            exact fun hnc ↦ False.elim (hnc hm)⟩⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    by_cases hd : (φ₁.imp φ₂).IsOrderDelta0
    · refine ⟨fun _ h ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
          robinsonQ_models_of_theoryR <| by
            have hq := (realize_isArithSigma_one_and_pi_one (φ₁.imp φ₂) xs).2 (hd.isArithPi 1) h
            exact Theory.models_sentence_iff.mpr fun M ↦ by
              have hm := hq.realize_sentence M
              rw [Sentence.realize_not] at hm
              rw [Sentence.realize_imp]; exact fun hc ↦ False.elim (hm hc)⟩,
        fun _ h ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
          robinsonQ_models_of_theoryR <| by
            have hq := (realize_isArithSigma_one_and_pi_one (φ₁.imp φ₂) xs).1
              (hd.isArithSigma 1) h
            exact Theory.models_sentence_iff.mpr fun M ↦ by
              have hm := hq.realize_sentence M
              rw [Sentence.realize_imp, Sentence.realize_not]
              exact fun hnc ↦ False.elim (hnc hm)⟩⟩
    · constructor
      · intro hpi hnot
        have h1s : φ₁.IsArithSigma 3 := by
          rw [isArithPi_iff, arithPiDepth_imp_of_not hd] at hpi
          exact le_trans (le_max_left _ _) hpi
        have h2p : φ₂.IsArithPi 3 := by
          rw [isArithPi_iff, arithPiDepth_imp_of_not hd] at hpi
          exact le_trans (le_max_right _ _) hpi
        rw [BoundedFormula.realize_imp, not_imp] at hnot
        obtain ⟨χ₁, hχ₁s, hχ₁f, hχ₁q⟩ := (ih₁ xs).2 h1s hnot.1
        obtain ⟨χ₂, hχ₂s, hχ₂f, hχ₂q⟩ := (ih₂ xs).1 h2p hnot.2
        refine ⟨χ₁ ⊔ χ₂, hχ₁s.sup hχ₂s, fun hsup ↦ ?_,
          Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
        · simp only [Sentence.realize_sup] at hsup
          exact hsup.elim hχ₁f hχ₂f
        · have h1 := hχ₁q.realize_sentence M
          have h2 := hχ₂q.realize_sentence M
          simp only [Sentence.realize_imp, Sentence.realize_not, Sentence.realize_sup] at h1 h2 ⊢
          intro himp
          rw [realize_substNumTuple_iff, BoundedFormula.realize_imp] at himp
          simp only [realize_substNumTuple_iff] at h1 h2
          by_cases hM1 : φ₁.Realize Empty.elim (fun i ↦ evalNumeral M (xs i))
          · exact Or.inr (h2 (himp hM1))
          · exact Or.inl (h1 hM1)
      · intro hsig hreal
        have h1p : φ₁.IsArithPi 3 := by
          rw [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] at hsig
          exact le_trans (le_max_left _ _) hsig
        have h2s : φ₂.IsArithSigma 3 := by
          rw [isArithSigma_iff, arithSigmaDepth_imp_of_not hd] at hsig
          exact le_trans (le_max_right _ _) hsig
        rw [BoundedFormula.realize_imp] at hreal
        by_cases h1 : φ₁.Realize Empty.elim xs
        · obtain ⟨χ₂, hχ₂s, hχ₂f, hχ₂q⟩ := (ih₂ xs).2 h2s (hreal h1)
          refine ⟨χ₂, hχ₂s, hχ₂f, Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
          have h2 := hχ₂q.realize_sentence M
          simp only [Sentence.realize_imp, Sentence.realize_not] at h2 ⊢
          intro hnimp
          simp only [realize_substNumTuple_iff] at h2
          rw [realize_substNumTuple_iff, BoundedFormula.realize_imp] at hnimp
          exact h2 fun hM2 ↦ hnimp fun _ ↦ hM2
        · obtain ⟨χ₁, hχ₁s, hχ₁f, hχ₁q⟩ := (ih₁ xs).1 h1p h1
          refine ⟨χ₁, hχ₁s, hχ₁f, Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
          have h1' := hχ₁q.realize_sentence M
          simp only [Sentence.realize_imp, Sentence.realize_not] at h1' ⊢
          intro hnimp
          simp only [realize_substNumTuple_iff] at h1'
          rw [realize_substNumTuple_iff, BoundedFormula.realize_imp] at hnimp
          exact h1' (by_contra fun hn1 ↦ hnimp fun hM1 ↦ False.elim (hn1 hM1))
  | @all k ψ ih =>
    intro xs
    by_cases hd : ψ.all.IsOrderDelta0
    · refine ⟨fun _ h ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
          robinsonQ_models_of_theoryR <| by
            have hq := (realize_isArithSigma_one_and_pi_one ψ.all xs).2 (hd.isArithPi 1) h
            exact Theory.models_sentence_iff.mpr fun M ↦ by
              have hm := hq.realize_sentence M
              rw [Sentence.realize_not] at hm
              rw [Sentence.realize_imp]; exact fun hc ↦ False.elim (hm hc)⟩,
        fun _ h ↦ ⟨⊥, IsOrderDelta0.falsum.isArithSigma 2, by simp,
          robinsonQ_models_of_theoryR <| by
            have hq := (realize_isArithSigma_one_and_pi_one ψ.all xs).1 (hd.isArithSigma 1) h
            exact Theory.models_sentence_iff.mpr fun M ↦ by
              have hm := hq.realize_sentence M
              rw [Sentence.realize_imp, Sentence.realize_not]
              exact fun hnc ↦ False.elim (hnc hm)⟩⟩
    · constructor
      · intro hpi hnot
        have hψp : ψ.IsArithPi 3 := by
          rw [isArithPi_iff, arithPiDepth_all_of_not hd] at hpi
          exact le_trans (le_max_right _ _) hpi
        rw [BoundedFormula.realize_all, not_forall] at hnot
        obtain ⟨m, hm⟩ := hnot
        obtain ⟨χ, hχs, hχf, hχq⟩ := (ih (Fin.snoc xs m)).1 hψp hm
        refine ⟨χ, hχs, hχf, Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
        have hqM := hχq.realize_sentence M
        rw [Sentence.realize_imp] at hqM ⊢
        intro hall
        rw [realize_substNumTuple_iff, BoundedFormula.realize_all] at hall
        refine hqM ?_
        rw [realize_substNumTuple_iff]
        have hm' := hall (evalNumeral M m)
        convert hm' using 1
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      · intro hsig hreal
        have hψp2 : ψ.IsArithPi 2 := by
          rw [isArithSigma_iff, arithSigmaDepth_all_of_not hd] at hsig
          exact le_trans (le_max_right _ _) (Nat.succ_le_succ_iff.mp hsig)
        have hallp2 : ψ.all.IsArithPi 2 := hψp2.all
        refine ⟨∼(substNumTuple ψ.all xs),
          (isArithPi_substNumTuple hallp2 xs).not, fun hnot ↦ ?_,
          Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
        · rw [Sentence.realize_not, realize_substNumTuple_nat_iff] at hnot
          exact hnot hreal
        · rw [Sentence.realize_imp]; exact id

/-- **$\Pi_3$-Soundness for $\omega$-Consistent Extensions of Robinson's `robinsonQ`**:
if `robinsonQ ⊆ T` and `T.OmegaConsistent`, then every `T`-provable `IsArithPi 3` sentence is
true in `ℕ`. -/
theorem realize_of_models_isArithPi_three_of_robinsonQ {T : Language.arithmetic.Theory}
    (hsub : robinsonQ ⊆ T) (hω : T.OmegaConsistent) {σ : Language.arithmetic.Sentence}
    (hσ : σ.IsArithPi 3) (hmod : T ⊨ᵇ σ) : ℕ ⊨ σ := by
  by_contra hnot
  have hnot' : ¬ BoundedFormula.Realize σ (Empty.elim : Empty → ℕ) finZeroElim :=
    fun hc ↦ hnot <| by
      rw [Sentence.Realize, Formula.Realize]
      convert hc
  obtain ⟨χ, hχs, hχf, hχq⟩ := (reduce_isArithPi_three_and_sigma_three σ finZeroElim).1 hσ hnot'
  have hχT : T ⊨ᵇ χ := Theory.models_sentence_iff.mpr fun M ↦ by
    have hMQ : ↑M ⊨ robinsonQ := (M.is_model).mono hsub
    have himp := hχq.realize_sentence M
    rw [Sentence.realize_imp] at himp
    have hσM : M ⊨ σ := hmod.realize_sentence M
    rw [Sentence.Realize, Formula.Realize] at hσM
    refine himp ?_
    simp only [substNumTuple, Sentence.Realize, Formula.Realize, realize_substBound]
    convert hσM
  exact not_models_isArithSigma_two_of_omegaConsistent hsub hω hχs hχf hχT

/-- **$\Pi_3$-Soundness for $\omega$-Consistent Extensions of Peano Arithmetic `peanoTheory`**:
if `peanoTheory ⊆ T` and `T.OmegaConsistent`, then every `T`-provable `IsArithPi 3` sentence is
true in `ℕ`. -/
theorem realize_of_models_isArithPi_three {T : Language.arithmetic.Theory}
    (hsub : peanoTheory ⊆ T) (hω : T.OmegaConsistent) {σ : Language.arithmetic.Sentence}
    (hσ : σ.IsArithPi 3) (hmod : T ⊨ᵇ σ) : ℕ ⊨ σ := by
  have hQT : T ⊨ᵇ σ := hmod
  let T' : Language.arithmetic.Theory := robinsonQ ∪ T
  have hω' : T'.OmegaConsistent := by
    rw [Theory.omegaConsistent_iff]
    intro φ hex hall
    have htr : ∀ {τ : Language.arithmetic.Sentence}, (T' ⊨ᵇ τ) → (T ⊨ᵇ τ) := fun hτ ↦
      Theory.models_sentence_iff.mpr fun M ↦ by
        have hM_T : M ⊨ T := M.is_model
        have hM_PA : M ⊨ peanoTheory := hM_T.mono hsub
        have hM_paMinus : M ⊨ paMinusTheory := hM_PA.mono paMinusTheory_subset_peanoTheory
        have hM_Q : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
        have _ : M ⊨ T' := Theory.model_union_iff.mpr ⟨hM_Q, hM_T⟩
        exact hτ.realize_sentence M
    exact (Theory.omegaConsistent_iff.mp hω) φ (htr hex) fun n ↦ htr (hall n)
  exact realize_of_models_isArithPi_three_of_robinsonQ Set.subset_union_left hω' hσ
    (Theory.models_sentence_iff.mpr fun M ↦ by
      have _ : ↑M ⊨ T := (M.is_model).mono Set.subset_union_right
      exact hQT.realize_sentence M)

end Pi3Soundness

/-- Separation witness (via $\Pi_3$-soundness): `PA + ¬Con(PA)` is satisfiable (consistent) yet
not $\omega$-consistent. -/
theorem not_omegaConsistent_peano_not_conSentence :
    (insert (∼peanoPresentation.conSentence) peanoTheory).IsSatisfiable ∧
      ¬ Theory.OmegaConsistent (insert (∼peanoPresentation.conSentence) peanoTheory) := by
  refine ⟨isSatisfiable_insert_not_conSentence_peanoTheory, fun hω ↦ ?_⟩
  let T : Language.arithmetic.Theory := insert (∼peanoPresentation.conSentence) peanoTheory
  have hsubPA : peanoTheory ⊆ T := Set.subset_insert _ _
  have hbotProv : T ⊨ᵇ substNumeral peanoPresentation.provSigma1Formula botCode := by
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have _ : M ⊨ peanoTheory := (M.is_model).mono hsubPA
    have hnot : M ⊨ ∼peanoPresentation.conSentence :=
      Theory.realize_sentence_of_mem T (Set.mem_insert _ _)
    rw [Sentence.realize_not, peanoPresentation.conSentence_def, Sentence.realize_not, not_not,
      realize_substNumeral_evalNumeral_iff] at hnot
    have heq := (peanoPresentation.peanoTheory_models_provSigma1Formula_iff.realize_sentence M)
    rw [ArithTheoryPresentation.realize_all1_M] at heq
    have heq_bot := (BoundedFormula.realize_iff).mp (heq (evalNumeral M botCode))
    rw [realize_substNumeral_evalNumeral_iff]
    exact heq_bot.mpr hnot
  have hpi3 : (substNumeral peanoPresentation.provSigma1Formula botCode).IsArithPi 3 :=
    (isArithSigma_substNumeral (by decide)
      peanoPresentation.isArithSigma_one_provSigma1Formula botCode).isArithPi_succ.mono
      (by decide)
  have hnat := realize_of_models_isArithPi_three hsubPA hω hpi3 hbotProv
  rw [realize_substNumeral_nat_iff, botCode_eq_encodeSentence_bot,
    peanoPresentation.realize_provSigma1Formula_iff] at hnat
  exact peanoTheory_isSyntacticallyConsistent (by simpa [peanoPresentation_def] using hnat)

/-! ### 3. Arithmetized $\omega$-Consistency and Kreisel's False $\Sigma_3$ Sentence -/

section KreiselSentence

/-- Unpaired `subCode` is primitive recursive. -/
theorem primrec_subCode_unpair : Primrec (fun p : ℕ ↦ subCode p.unpair.1 p.unpair.2) :=
  Primrec₂.comp primrec₂_subCode (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

/-- Syntactic `IsArithSigma 1` formula representing `IsFormulaCode k c`. -/
noncomputable def isFormulaCodeSigma1Formula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    ArithTheoryPresentation.isOrderSigma1_isFormulaCodeFormula).choose

/-- Definitional equation unfolding `isFormulaCodeSigma1Formula`. -/
theorem isFormulaCodeSigma1Formula_def :
    isFormulaCodeSigma1Formula =
      ∃' (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
        ArithTheoryPresentation.isOrderSigma1_isFormulaCodeFormula).choose := rfl

private lemma isArithSigma_one_isFormulaCodeSigma1 : isFormulaCodeSigma1Formula.IsArithSigma 1 :=
  ((isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    ArithTheoryPresentation.isOrderSigma1_isFormulaCodeFormula).choose_spec.1.isArithSigma 1).ex

/-- Over `ℕ`, `isFormulaCodeSigma1Formula` characterizes `IsFormulaCode k c`. -/
@[simp, grind =]
theorem realize_isFormulaCodeSigma1_nat_iff (k c : ℕ) :
    isFormulaCodeSigma1Formula.Realize Empty.elim ![k, c] ↔ IsFormulaCode k c := by
  have hspec := (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    ArithTheoryPresentation.isOrderSigma1_isFormulaCodeFormula).choose_spec.2
  have hM := (realize_alls_iff (M := ℕ) _).mp (hspec.realize_sentence ℕ) ![k, c]
  rw [BoundedFormula.realize_iff] at hM
  have hnat : isFormulaCodeSigma1Formula.Realize Empty.elim ![k, c] ↔
      ArithTheoryPresentation.isFormulaCodeFormula.Realize Empty.elim ![k, c] := by
    simpa [isFormulaCodeSigma1Formula] using hM.symm
  exact hnat.trans (ArithTheoryPresentation.realize_isFormulaCodeFormula_iff k c)

/-- Syntactic `IsArithSigma 1` graph formula for `subCode p.unpair.1 p.unpair.2 = y`. -/
noncomputable def subCodeGraphSigma1Formula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    (exists_isOrderSigma1_graph_of_primrec primrec_subCode_unpair).choose_spec.1).choose

/-- Definitional equation unfolding `subCodeGraphSigma1Formula`. -/
theorem subCodeGraphSigma1Formula_def :
    subCodeGraphSigma1Formula =
      ∃' (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
        (exists_isOrderSigma1_graph_of_primrec primrec_subCode_unpair).choose_spec.1).choose :=
  rfl

private lemma isArithSigma_one_subCodeGraphSigma1 : subCodeGraphSigma1Formula.IsArithSigma 1 :=
  ((isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    (exists_isOrderSigma1_graph_of_primrec
      primrec_subCode_unpair).choose_spec.1).choose_spec.1.isArithSigma 1).ex

/-- Syntactic `IsArithSigma 1` ternary formula (`&0 = c, &1 = n, &2 = s`) representing
`subCode c n = s` over `ℕ`. -/
noncomputable def subCodeSigma1Formula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' (pairFormula.substBound ![&0, &1, &3] ⊓ subCodeGraphSigma1Formula.substBound ![&3, &2])

/-- Definitional equation unfolding `subCodeSigma1Formula`. -/
theorem subCodeSigma1Formula_def :
    subCodeSigma1Formula =
      ∃' (pairFormula.substBound ![&0, &1, &3] ⊓
        subCodeGraphSigma1Formula.substBound ![&3, &2]) := rfl

private lemma isArithSigma_one_subCodeSigma1Formula : subCodeSigma1Formula.IsArithSigma 1 :=
  ((isOrderDelta0_pairFormula.substBound _).isArithSigma 1 |>.inf
    (isArithSigma_substBound _ isArithSigma_one_subCodeGraphSigma1)).ex

/-- Over `ℕ`, `subCodeSigma1Formula` defines the graph `subCode c n = s`. -/
@[simp, grind =]
theorem realize_subCodeSigma1Formula_nat_iff (c n s : ℕ) :
    subCodeSigma1Formula.Realize Empty.elim ![c, n, s] ↔ subCode c n = s := by
  have hprim := exists_isOrderSigma1_graph_of_primrec primrec_subCode_unpair
  have hspec := (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    hprim.choose_spec.1).choose_spec.2
  have hgraph : ∀ p y : ℕ, subCodeGraphSigma1Formula.Realize Empty.elim ![p, y] ↔
      subCode p.unpair.1 p.unpair.2 = y := fun p y ↦ by
    have hM := (realize_alls_iff (M := ℕ) _).mp (hspec.realize_sentence ℕ) ![p, y]
    rw [BoundedFormula.realize_iff] at hM
    have hM' : subCodeGraphSigma1Formula.Realize Empty.elim ![p, y] ↔
        hprim.choose.Realize Empty.elim ![p, y] := by
      simpa [subCodeGraphSigma1Formula] using hM.symm
    exact hM'.trans (hprim.choose_spec.2 p y)
  simp only [subCodeSigma1Formula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_substBound]
  have hfin : ∀ u : ℕ,
      (fun i : Fin 3 ↦ (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 4)), &1, &3] i).realize
        (Sum.elim Empty.elim (Fin.snoc ![c, n, s] u))) = ![c, n, u] := fun u ↦ by
    ext i; fin_cases i <;> simp
  have hfin2 : ∀ u : ℕ,
      (fun i : Fin 2 ↦ (![(&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)), &2] i).realize
        (Sum.elim Empty.elim (Fin.snoc ![c, n, s] u))) = ![u, s] := fun u ↦ by
    ext i; fin_cases i <;> simp
  simp_rw [hfin, hfin2, realize_pairFormula_iff, hgraph]
  exact ⟨fun ⟨_, rfl, hu⟩ ↦ by simpa [Nat.unpair_pair] using hu,
    fun h ↦ ⟨Nat.pair c n, rfl, by simpa [Nat.unpair_pair]⟩⟩

/-- Syntactic `IsArithSigma 1` binary formula (`&0 = c, &1 = ex_c`) representing
`negCode (allCode (negCode c)) = ex_c`. -/
def exCodeFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' ∃' (negCodeFormula.substBound ![&0, &2] ⊓
    pairFormula.substBound ![1 + 1 + 1 + 1, &2, &3] ⊓
    negCodeFormula.substBound ![&3, &1])

/-- Definitional equation unfolding `exCodeFormula`. -/
theorem exCodeFormula_def :
    exCodeFormula =
      ∃' ∃' (negCodeFormula.substBound ![&0, &2] ⊓
        pairFormula.substBound ![1 + 1 + 1 + 1, &2, &3] ⊓
        negCodeFormula.substBound ![&3, &1]) := rfl

private lemma isArithSigma_one_exCodeFormula : exCodeFormula.IsArithSigma 1 :=
  (((isOrderDelta0_negCodeFormula.substBound _).isArithSigma 1 |>.inf
    ((isOrderDelta0_pairFormula.substBound _).isArithSigma 1)).inf
    ((isOrderDelta0_negCodeFormula.substBound _).isArithSigma 1)).ex.ex

/-- Over `ℕ`, `exCodeFormula` defines `negCode (allCode (negCode c)) = ex_c`. -/
@[simp, grind =]
theorem realize_exCodeFormula_nat_iff (c ex_c : ℕ) :
    exCodeFormula.Realize Empty.elim ![c, ex_c] ↔ negCode (allCode (negCode c)) = ex_c := by
  simp only [exCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_substBound]
  have h1 : ∀ u v : ℕ,
      (fun i : Fin 2 ↦ (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 4)), &2] i).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![c, ex_c] u) v))) = ![c, u] := fun _ _ ↦ by
    ext i; fin_cases i <;> simp
  have h2 : ∀ u v : ℕ,
      (fun i : Fin 3 ↦ (![(1 + 1 + 1 + 1 : Language.arithmetic.Term (Empty ⊕ Fin 4)),
        &2, &3] i).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![c, ex_c] u) v))) = ![4, u, v] := fun _ _ ↦ by
    ext i; fin_cases i <;> simp
  have h3 : ∀ u v : ℕ,
      (fun i : Fin 2 ↦ (![(&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)), &1] i).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![c, ex_c] u) v))) = ![v, ex_c] := fun _ _ ↦ by
    ext i; fin_cases i <;> simp
  simp_rw [h1, h2, h3, realize_negCodeFormula_iff, realize_pairFormula_iff, allCode_def]
  exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ ↦ h,
    fun h ↦ ⟨negCode c, Nat.pair 4 (negCode c), ⟨rfl, rfl⟩, h⟩⟩

namespace ArithTheoryPresentation

/-- Arithmetized $\omega$-consistency formula `P.omegaConAddCodeFormula` (`&0 = a`) in
`IsArithPi 3`, asserting over `ℕ` that for every unary formula code `c` (`IsFormulaCode 1 c`),
if `P + a` proves `∃' c`, then there exists `n` such that `P + a` does not prove `∼(c[n̄])`. -/
noncomputable def omegaConAddCodeFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∀' ∀'
    ((isFormulaCodeSigma1Formula.substBound ![1, &1] ⊓
      exCodeFormula.substBound ![&1, &2] ⊓
      P.provAddCodeSigma1Formula.substBound ![&0, &2]) ⟹
     ∃' ∃' ∃'
       (subCodeSigma1Formula.substBound ![&1, &3, &4] ⊓
        negCodeFormula.substBound ![&4, &5] ⊓
        ∼(P.provAddCodeSigma1Formula.substBound ![&0, &5])))

/-- Definitional equation unfolding `omegaConAddCodeFormula`. -/
theorem omegaConAddCodeFormula_def (P : ArithTheoryPresentation) :
    P.omegaConAddCodeFormula =
      ∀' ∀'
        ((isFormulaCodeSigma1Formula.substBound ![1, &1] ⊓
          exCodeFormula.substBound ![&1, &2] ⊓
          P.provAddCodeSigma1Formula.substBound ![&0, &2]) ⟹
         ∃' ∃' ∃'
           (subCodeSigma1Formula.substBound ![&1, &3, &4] ⊓
            negCodeFormula.substBound ![&4, &5] ⊓
            ∼(P.provAddCodeSigma1Formula.substBound ![&0, &5]))) := rfl

/-- `P.omegaConAddCodeFormula` is syntactically `IsArithPi 3`. -/
theorem isArithPi_three_omegaConAddCodeFormula (P : ArithTheoryPresentation) :
    P.omegaConAddCodeFormula.IsArithPi 3 := by
  have hant : (isFormulaCodeSigma1Formula.substBound
      ![(1 : Language.arithmetic.Term (Empty ⊕ Fin 3)), &1] ⊓
      exCodeFormula.substBound ![&1, &2] ⊓
      P.provAddCodeSigma1Formula.substBound ![&0, &2]).IsArithSigma 3 := by
    have h1 := isArithSigma_substBound (m := 3)
      ![(1 : Language.arithmetic.Term (Empty ⊕ Fin 3)), &1] isArithSigma_one_isFormulaCodeSigma1
    have h2 := isArithSigma_substBound (m := 3)
      ![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 3)), &2] isArithSigma_one_exCodeFormula
    have h3 := isArithSigma_substBound (m := 3)
      ![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)), &2]
      P.isArithSigma_one_provAddCodeSigma1Formula
    exact ((h1.inf h2).inf h3).mono (by decide)
  have hbody : (subCodeSigma1Formula.substBound
      ![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 6)), &3, &4] ⊓
      negCodeFormula.substBound ![&4, &5] ⊓
      ∼(P.provAddCodeSigma1Formula.substBound ![&0, &5])).IsArithSigma 2 := by
    have h1 := (isArithSigma_substBound (m := 6)
      ![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 6)), &3, &4]
      isArithSigma_one_subCodeSigma1Formula).mono (n := 2) (by decide)
    have h2 := (isOrderDelta0_negCodeFormula.substBound
      ![(&4 : Language.arithmetic.Term (Empty ⊕ Fin 6)), &5]).isArithSigma 2
    have h3 := (isArithSigma_substBound (m := 6)
      ![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 6)), &5]
      P.isArithSigma_one_provAddCodeSigma1Formula).not.isArithSigma_succ
    exact (h1.inf h2).inf h3
  have hcons : (∃' ∃' ∃'
      (subCodeSigma1Formula.substBound
        ![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 6)), &3, &4] ⊓
       negCodeFormula.substBound ![&4, &5] ⊓
       ∼(P.provAddCodeSigma1Formula.substBound ![&0, &5]))).IsArithPi 3 :=
    hbody.ex.ex.ex.isArithPi_succ
  exact IsArithPi.all (IsArithPi.all (IsArithPi.imp hant hcons))

/-- Over `ℕ`, `P.omegaConAddCodeFormula` at `encodeSentence θ` holds iff `(P.addSentence θ).theory`
is $\omega$-consistent. -/
@[simp, grind =]
theorem realize_omegaConAddCodeFormula_nat_iff (P : ArithTheoryPresentation)
    (θ : Language.arithmetic.Sentence) :
    P.omegaConAddCodeFormula.Realize Empty.elim ![encodeSentence θ] ↔
      (P.addSentence θ).theory.OmegaConsistent := by
  have hunf : P.omegaConAddCodeFormula.Realize Empty.elim ![encodeSentence θ] ↔
      ∀ c ex_c : ℕ,
        (IsFormulaCode 1 c ∧ negCode (allCode (negCode c)) = ex_c ∧
          P.provAddCodeSigma1Formula.Realize Empty.elim ![encodeSentence θ, ex_c]) →
        ∃ n sub_cn nsub : ℕ,
          subCode c n = sub_cn ∧ negCode sub_cn = nsub ∧
            ¬ P.provAddCodeSigma1Formula.Realize Empty.elim ![encodeSentence θ, nsub] := by
    simp only [omegaConAddCodeFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_not,
      realize_substBound, and_assoc]
    refine forall₂_congr fun c ex_c ↦ imp_congr (and_congr ?_ (and_congr ?_ ?_)) ?_
    · have hfn : (fun i : Fin 2 ↦ (![(1 : Language.arithmetic.Term (Empty ⊕ Fin 3)), &1] i).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![encodeSentence θ] c) ex_c))) = ![1, c] := by
        ext i; fin_cases i <;> simp
      rw [hfn, realize_isFormulaCodeSigma1_nat_iff]
    · have hfn : (fun i : Fin 2 ↦ (![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 3)), &2] i).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![encodeSentence θ] c) ex_c))) = ![c, ex_c] := by
        ext i; fin_cases i <;> simp
      rw [hfn, realize_exCodeFormula_nat_iff]
    · have hfn : (fun i : Fin 2 ↦ (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)), &2] i).realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ![encodeSentence θ] c) ex_c))) =
          ![encodeSentence θ, ex_c] := by
        ext i; fin_cases i <;> simp
      rw [hfn]
    · refine exists_congr fun n ↦ exists_congr fun sub_cn ↦ exists_congr fun nsub ↦
        and_congr ?_ (and_congr ?_ ?_)
      · have hfn :
            (fun i : Fin 3 ↦ (![(&1 : Language.arithmetic.Term (Empty ⊕ Fin 6)), &3, &4] i).realize
              (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc
                (Fin.snoc (Fin.snoc ![encodeSentence θ] c) ex_c) n) sub_cn) nsub))) =
              ![c, n, sub_cn] := by
          ext i; fin_cases i <;> simp
        rw [hfn, realize_subCodeSigma1Formula_nat_iff]
      · have hfn :
            (fun i : Fin 2 ↦ (![(&4 : Language.arithmetic.Term (Empty ⊕ Fin 6)), &5] i).realize
              (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc
                (Fin.snoc (Fin.snoc ![encodeSentence θ] c) ex_c) n) sub_cn) nsub))) =
              ![sub_cn, nsub] := by
          ext i; fin_cases i <;> simp
        rw [hfn, realize_negCodeFormula_iff, ← negCode_def]
      · have hfn :
            (fun i : Fin 2 ↦ (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 6)), &5] i).realize
              (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc
                (Fin.snoc (Fin.snoc ![encodeSentence θ] c) ex_c) n) sub_cn) nsub))) =
              ![encodeSentence θ, nsub] := by
          ext i; fin_cases i <;> simp
        rw [hfn]
  rw [hunf, Theory.omegaConsistent_iff]
  constructor
  · intro h φ hex hall
    have hprov_ex : P.provAddCodeSigma1Formula.Realize Empty.elim
        ![encodeSentence θ, encodeSentence (∃' φ)] :=
      (P.realize_provAddCodeSigma1Formula_iff θ (∃' φ)).mpr
        (hilbertProves_iff_models.mpr hex)
    have hex_eq : negCode (allCode (negCode (encodeFormula1 φ))) = encodeSentence (∃' φ) := by
      rw [encodeFormula1_def, encodeSentence_def, BoundedFormula.ex,
        negCode_encodeBoundedFormula, allCode_encodeBoundedFormula, negCode_encodeBoundedFormula]
    obtain ⟨n, sub_cn, nsub, hsub, hneg, hnprov⟩ :=
      h (encodeFormula1 φ) (encodeSentence (∃' φ)) ⟨⟨φ, rfl⟩, hex_eq, hprov_ex⟩
    rw [subCode_encodeFormula1] at hsub
    subst hsub
    rw [encodeSentence_def, negCode_encodeBoundedFormula] at hneg
    subst hneg
    exact hnprov ((P.realize_provAddCodeSigma1Formula_iff θ (∼(substNumeral φ n))).mpr
      (hilbertProves_iff_models.mpr (hall n)))
  · rintro h c ex_c ⟨⟨φ, hφ⟩, hhex, hprov⟩
    subst hφ
    subst hhex
    have hex_eq : negCode (allCode (negCode (encodeBoundedFormula φ))) = encodeSentence (∃' φ) := by
      rw [encodeSentence_def, BoundedFormula.ex, negCode_encodeBoundedFormula,
        allCode_encodeBoundedFormula, negCode_encodeBoundedFormula]
    rw [hex_eq, P.realize_provAddCodeSigma1Formula_iff, hilbertProves_iff_models] at hprov
    have hnotall := h φ hprov
    rw [not_forall] at hnotall
    obtain ⟨n, hn⟩ := hnotall
    refine ⟨n, encodeSentence (substNumeral φ n), encodeSentence (∼(substNumeral φ n)),
      by simpa [encodeFormula1_def] using subCode_encodeFormula1 φ n,
      by rw [encodeSentence_def, negCode_encodeBoundedFormula, ← encodeSentence_def], ?_⟩
    rw [P.realize_provAddCodeSigma1Formula_iff, hilbertProves_iff_models]
    exact hn

end ArithTheoryPresentation

/-- **Kreisel's False $\Sigma_3$ Sentence** (`kreiselSentence`, Isaacson 2011 Proposition 19):
a diagonal sentence `K` of complexity `IsArithSigma 3` asserting that `PA + K` is
$\omega$-inconsistent. It is false in `ℕ` while `insert K peanoTheory` remains $\omega$-consistent.
-/
noncomputable def kreiselSentence : Language.arithmetic.Sentence :=
  (exists_pa_diagonal_fixedPoint_isArithSigma (n := 3) (by decide)
    peanoPresentation.isArithPi_three_omegaConAddCodeFormula.not).choose

/-- Definitional equation unfolding `kreiselSentence`. -/
theorem kreiselSentence_def :
    kreiselSentence =
      (exists_pa_diagonal_fixedPoint_isArithSigma (n := 3) (by decide)
        peanoPresentation.isArithPi_three_omegaConAddCodeFormula.not).choose := rfl

/-- `kreiselSentence` has syntactic complexity `IsArithSigma 3`. -/
theorem isArithSigma_three_kreiselSentence : kreiselSentence.IsArithSigma 3 :=
  (exists_pa_diagonal_fixedPoint_isArithSigma (n := 3) (by decide)
    peanoPresentation.isArithPi_three_omegaConAddCodeFormula.not).choose_spec.1

/-- Fixed-point equivalence for `kreiselSentence` in `peanoTheory`. -/
theorem peanoTheory_models_kreiselSentence_iff :
    peanoTheory ⊨ᵇ
      (kreiselSentence ⇔
        substNumeral (∼peanoPresentation.omegaConAddCodeFormula)
          (encodeSentence kreiselSentence)) :=
  (exists_pa_diagonal_fixedPoint_isArithSigma (n := 3) (by decide)
    peanoPresentation.isArithPi_three_omegaConAddCodeFormula.not).choose_spec.2

/-- The extension `PA + kreiselSentence` is $\omega$-consistent. -/
theorem omegaConsistent_insert_kreiselSentence_peanoTheory :
    Theory.OmegaConsistent (insert kreiselSentence peanoTheory) := by
  by_contra hnω
  have hth : (peanoPresentation.addSentence kreiselSentence).theory =
      insert kreiselSentence peanoTheory := by
    rw [peanoPresentation.addSentence_def, peanoPresentation_def]
  have hK_nat : ℕ ⊨ kreiselSentence := by
    have hdiag := peanoTheory_models_kreiselSentence_iff.realize_sentence ℕ
    rw [Sentence.realize_iff, realize_substNumeral_nat_iff, BoundedFormula.realize_not,
      peanoPresentation.realize_omegaConAddCodeFormula_nat_iff, hth] at hdiag
    exact hdiag.mpr hnω
  have _ : ℕ ⊨ (insert kreiselSentence peanoTheory : Language.arithmetic.Theory) :=
    Theory.model_insert_iff.mpr ⟨hK_nat, inferInstance⟩
  exact hnω (Theory.OmegaConsistent.of_models_nat _)

/-- `kreiselSentence` is false in the standard model `ℕ`. -/
theorem not_realize_kreiselSentence : ¬ (ℕ ⊨ kreiselSentence) := by
  have hth : (peanoPresentation.addSentence kreiselSentence).theory =
      insert kreiselSentence peanoTheory := by
    rw [peanoPresentation.addSentence_def, peanoPresentation_def]
  have hdiag := peanoTheory_models_kreiselSentence_iff.realize_sentence ℕ
  rw [Sentence.realize_iff, realize_substNumeral_nat_iff, BoundedFormula.realize_not,
    peanoPresentation.realize_omegaConAddCodeFormula_nat_iff, hth] at hdiag
  rw [hdiag, not_not]
  exact omegaConsistent_insert_kreiselSentence_peanoTheory

end KreiselSentence

end FirstOrder.Arithmetic
