module

public import PaperLib.ModelTheory.Arithmetic.LobIncompleteness
public import PaperLib.ModelTheory.SequentialTheory.Hierarchy
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import TauCeti.ModelTheory.Semantics

/-!
# Diagonalization in Weak Arithmetic, $\Sigma_1$ Normal Form, and Parameterized Provability

This module bridges `PaperLib.ModelTheory.Arithmetic` and
`PaperLib.ModelTheory.SequentialTheory` across three foundational developments:

1. **Diagonal Lemma over `theoryR`, `robinsonQ`, and `paMinusTheory` (including $\Sigma_n/\Pi_n$
   preservation)**: proves the Gödel–Carnap Diagonal Lemma semantically entailed by
   Tarski–Mostowski–Robinson's `theoryR`, Robinson's `robinsonQ`, and `paMinusTheory`, together with
   bounded-minimization `IsArithSigma 1` strong representation of `diagSub` preserving
   `IsArithSigma n` and `IsArithPi n` for all `1 ≤ n`.
2. **$\mathsf{PA}$-provable $\Sigma_1$ normal form and
   `ArithTheoryPresentation.provSigma1Formula`**: proves that every `IsOrderSigma1` formula is
   `peanoTheory`-provably equivalent to `∃' Δ` for an `IsOrderDelta0` formula `Δ`, yielding a
   canonical syntactic `IsArithSigma 1` provability predicate `P.provSigma1Formula` for every
   `P : ArithTheoryPresentation` satisfying exactness over `ℕ`, HBL 1 over `theoryR` / `robinsonQ`,
   and HBL 2 and Löb's Theorem over `peanoTheory`.
3. **Parameterized single-axiom provability `P.provAddCodeFormula` and
   `P.provAddCodeSigma1Formula`**: equates `P.provAddCodeFormula` at `encodeSentence θ` with
   `(P.addSentence θ).provFormula` in every compatible structure (and hence over `paMinusTheory`
   and `ℕ`).

## Main declarations

- `FirstOrder.Arithmetic.realize_substNumeral_evalNumeral_iff`: realization of `substNumeral`
  via `evalNumeral` in any `Language.arithmetic`-structure.
- `FirstOrder.Arithmetic.exists_theoryR_diagonal_fixedPoint`,
  `FirstOrder.Arithmetic.exists_robinsonQ_diagonal_fixedPoint`,
  `FirstOrder.Arithmetic.exists_paMinus_diagonal_fixedPoint`: Gödel–Carnap Diagonal Lemma over
  `theoryR`, `robinsonQ`, and `paMinusTheory`.
- `FirstOrder.Arithmetic.exists_theoryR_diagonal_fixedPoint_isArithSigma`,
  `FirstOrder.Arithmetic.exists_robinsonQ_diagonal_fixedPoint_isArithSigma`,
  `FirstOrder.Arithmetic.exists_pa_diagonal_fixedPoint_isArithSigma`,
  `FirstOrder.Arithmetic.exists_theoryR_diagonal_fixedPoint_isArithPi`,
  `FirstOrder.Arithmetic.exists_robinsonQ_diagonal_fixedPoint_isArithPi`,
  `FirstOrder.Arithmetic.exists_pa_diagonal_fixedPoint_isArithPi`: $\Sigma_n$- and
  $\Pi_n$-preserving Diagonal Lemmas for `1 ≤ n`.
- `FirstOrder.Arithmetic.isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory`:
  $\mathsf{PA}$-provable normal form reducing `IsOrderSigma1` to `∃' Δ` with `Δ.IsOrderDelta0`.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.provSigma1Formula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.isArithSigma_one_provSigma1Formula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.isArithPi_one_not_provSigma1Formula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.peanoTheory_models_provSigma1Formula_iff`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provSigma1Formula_iff`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.models_theoryR_provSigma1Formula_of_models`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.models_robinsonQ_provSigma1Formula_of_models`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.models_of_models_provSigma1Formula_imp`:
  syntactic `IsArithSigma 1` provability predicate and HBL/Löb interface.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.provAddCodeFormula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.provAddCodeSigma1Formula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provAddCodeFormula_eq_addSentence`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provAddCodeFormula_iff`:
  parameterized provability for single-sentence extensions `P + θ`.

## References

* Kaave Lajevardi, Saeed Salehi, *On a fallacy concerning I-am-unprovable sentences: what to
  take home from Goedel's introduction*, arXiv:2311.06568 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language Structure BoundedFormula
open PaperLib.FirstOrder.Language.Theory (HilbertProves hilbertProves_iff_models)

/-! ### 1. General Numerals and Structure Helpers -/

section Helpers

private lemma fin_snoc_default1 {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_1 {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_2 {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma realize_subst1_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 1)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k; rfl))

private lemma realize_subst2_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma realize_subst3_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

/-- Realization of `substNumeral φ n` in any `Language.arithmetic`-structure `M` agrees with
realizing `φ` at `evalNumeral M n`. -/
@[simp, grind =]
theorem realize_substNumeral_evalNumeral_iff {M : Type*} [Language.arithmetic.Structure M]
    (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    (M ⊨ substNumeral φ n) ↔ φ.Realize Empty.elim ![evalNumeral M n] := by
  rw [substNumeral_def]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_natCast_eq_evalNumeral,
    Subsingleton.elim (default : Empty → M) Empty.elim, fin_snoc_default1]
  exact ⟨fun ⟨a, ha, hφ⟩ ↦ ha ▸ hφ, fun hφ ↦ ⟨evalNumeral M n, rfl, hφ⟩⟩

private lemma models_of_models_theoryR {σ : Language.arithmetic.Sentence}
    (h : theoryR ⊨ᵇ σ) : robinsonQ ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
    exact h.realize_sentence M

private lemma paMinus_models_of_models_robinsonQ {σ : Language.arithmetic.Sentence}
    (h : robinsonQ ⊨ᵇ σ) : paMinusTheory ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    exact h.realize_sentence M

private lemma peano_models_of_models_paMinus {σ : Language.arithmetic.Sentence}
    (h : paMinusTheory ⊨ᵇ σ) : peanoTheory ⊨ᵇ σ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : M ⊨ paMinusTheory :=
      (inferInstance : M ⊨ peanoTheory).mono paMinusTheory_subset_peanoTheory
    exact h.realize_sentence M

end Helpers

/-! ### 2. Weak-Arithmetic $\Sigma_1$ Normal Form (Over `ℕ` and `peanoTheory`) -/

section Sigma1NormalForm

private lemma nat_forall_le_exists_iff {P : ℕ → ℕ → Prop} (T : ℕ) :
    (∀ x ≤ T, ∃ y, P x y) ↔ ∃ w : ℕ, ∀ x ≤ T, ∃ y ≤ w, P x y := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ x hx ↦ let ⟨y, _, hy⟩ := hw x hx; ⟨y, hy⟩⟩
  induction T with
  | zero =>
    obtain ⟨y, hy⟩ := h 0 le_rfl; exact ⟨y, fun x hx ↦ ⟨y, le_rfl, (Nat.le_zero.mp hx) ▸ hy⟩⟩
  | succ T ih =>
    obtain ⟨w₁, hw₁⟩ := ih fun x hx ↦ h x (Nat.le_succ_of_le hx)
    obtain ⟨y, hy⟩ := h (T + 1) le_rfl; refine ⟨max w₁ y, fun x hx ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hx with hlt | heq
    · obtain ⟨y', hy'w, hy'⟩ := hw₁ x (Nat.lt_succ_iff.mp hlt)
      exact ⟨y', le_trans hy'w (le_max_left _ _), hy'⟩
    · exact ⟨y, le_max_right _ _, heq ▸ hy⟩

private def sigma1Shift2 {α : Type*} (k : ℕ) :
    Fin (k + 2) → Language.arithmetic.Term (α ⊕ Fin (k + 3)) :=
  Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
    (&(Fin.castSucc (Fin.last (k + 1))))) (&(Fin.last (k + 2)))

private lemma realize_sigma1Shift2 {α M : Type*} [Language.arithmetic.Structure M]
    {k : ℕ} (v : α → M) (xs : Fin k → M) (w a b : M) :
    (fun i ↦ Term.realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs w) a) b))
      (sigma1Shift2 k i)) = Fin.snoc (Fin.snoc xs a) b := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) i
  · simp [sigma1Shift2]
  · simp [sigma1Shift2]
  · simp [sigma1Shift2]

private lemma realize_term_relabel_castSucc {α M : Type*} [Language.arithmetic.Structure M]
    {k : ℕ} (t : Language.arithmetic.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) (w : M) :
    (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs w)) =
      t.realize (Sum.elim v xs) := by
  rw [Term.realize_relabel]
  exact congrArg (Term.realize · t) (funext fun | .inl _ => rfl | .inr _ => by simp)

private lemma isOrderSigma1_exists_isOrderDelta0_nat {α : Type*} :
    ∀ {k : ℕ} {φ : Language.arithmetic.BoundedFormula α k}, φ.IsOrderSigma1 →
      ∃ Δ : Language.arithmetic.BoundedFormula α (k + 1), Δ.IsOrderDelta0 ∧
        ∀ (v : α → ℕ) (xs : Fin k → ℕ),
          φ.Realize v xs ↔ ∃ w : ℕ, Δ.Realize v (Fin.snoc xs w) := by
  intro k φ hφ
  induction hφ with
  | @of_isOrderDelta0 k φ h0 =>
    refine ⟨φ.substBound (fun i : Fin k ↦ &(Fin.castSucc i)), h0.substBound _, fun v xs ↦ ?_⟩
    simp only [realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc]
    exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | @inf k φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, h₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, h₂⟩ := ih₂
    let σ (t : Language.arithmetic.Term (α ⊕ Fin (k + 3))) :
        Fin (k + 1) → Language.arithmetic.Term (α ⊕ Fin (k + 3)) :=
      Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) t
    refine ⟨bdExLe (&(Fin.last k)) (bdExLe (&(Fin.castSucc (Fin.last k)))
      (Δ₁.substBound (σ (&(Fin.castSucc (Fin.last (k + 1))))) ⊓
        Δ₂.substBound (σ (&(Fin.last (k + 2)))))),
      .bdExLe _ (.bdExLe _ ((hΔ₁.substBound _).inf (hΔ₂.substBound _))), fun v xs ↦ ?_⟩
    have hσ : ∀ (t : Language.arithmetic.Term (α ⊕ Fin (k + 3))) (w w₁ w₂ : ℕ),
        (fun i ↦ (σ t i).realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂))) =
          Fin.snoc xs (t.realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂))) :=
      fun _ _ _ _ ↦ funext fun i ↦ Fin.lastCases (by simp [σ]) (fun _ ↦ by simp [σ]) i
    simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_substBound, hσ, h₁, h₂,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨fun ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ↦ ⟨max w₁ w₂, w₁, le_max_left _ _, w₂, le_max_right _ _,
      hw₁, hw₂⟩, fun ⟨_, w₁, _, w₂, _, hw₁, hw₂⟩ ↦ ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩⟩
  | @sup k φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, h₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, h₂⟩ := ih₂
    refine ⟨Δ₁ ⊔ Δ₂, hΔ₁.sup hΔ₂, fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_sup, h₁, h₂, exists_or]
  | @bdAllLe k t φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    refine ⟨bdAllLe (t.relabel (Sum.map id Fin.castSucc))
      (bdExLe (&(Fin.castSucc (Fin.last k))) (Δ.substBound (sigma1Shift2 k))),
      .bdAllLe _ (.bdExLe _ (hΔ.substBound _)), fun v xs ↦ ?_⟩
    simp only [realize_bdAllLe, realize_bdExLe, realize_substBound,
      realize_term_relabel_castSucc t v xs, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [realize_sigma1Shift2, h]
    exact nat_forall_le_exists_iff _
  | @bdExLe k t φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    let σ : Fin (k + 2) → Language.arithmetic.Term (α ⊕ Fin (k + 2)) :=
      Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc i)))
        (&(Fin.last (k + 1)))) (&(Fin.castSucc (Fin.last k)))
    refine ⟨bdExLe (t.relabel (Sum.map id Fin.castSucc)) (Δ.substBound σ),
      .bdExLe _ (hΔ.substBound _), fun v xs ↦ ?_⟩
    have hσ : ∀ w x : ℕ, (fun i ↦ (σ i).realize (Sum.elim v (Fin.snoc (Fin.snoc xs w) x))) =
        Fin.snoc (Fin.snoc xs x) w := fun w x ↦ funext fun i ↦
      Fin.lastCases (by simp [σ]) (fun j ↦ Fin.lastCases (by simp [σ]) (fun _ ↦ by simp [σ]) j) i
    simp only [realize_bdExLe, realize_substBound, realize_term_relabel_castSucc t v xs, hσ, h]
    exact ⟨fun ⟨x, hx, w, hw⟩ ↦ ⟨w, x, hx, hw⟩, fun ⟨w, x, hx, hw⟩ ↦ ⟨x, hx, w, hw⟩⟩
  | @ex k φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    refine ⟨bdExLe (&(Fin.last k))
      (bdExLe (&(Fin.castSucc (Fin.last k))) (Δ.substBound (sigma1Shift2 k))),
      .bdExLe _ (.bdExLe _ (hΔ.substBound _)), fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_ex, realize_bdExLe, realize_substBound,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    simp_rw [realize_sigma1Shift2, h]
    exact ⟨fun ⟨x, y, hxy⟩ ↦ ⟨max x y, x, le_max_left _ _, y, le_max_right _ _, hxy⟩,
      fun ⟨_, x, _, y, _, hxy⟩ ↦ ⟨x, y, hxy⟩⟩

private lemma pa_bdAllLe_exists_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k : ℕ}
    (Δ : Language.arithmetic.BoundedFormula Empty (k + 2)) (xs : Fin k → M) (bound : M) :
    (∀ y ≤ bound, ∃ w : M, Δ.Realize Empty.elim (Fin.snoc (Fin.snoc xs y) w)) ↔
      ∃ W : M, ∀ y ≤ bound, ∃ w ≤ W, Δ.Realize Empty.elim (Fin.snoc (Fin.snoc xs y) w) := by
  refine ⟨fun hall ↦ ?_, fun ⟨_, hW⟩ y hy ↦ let ⟨w, _, hw⟩ := hW y hy; ⟨w, hw⟩⟩
  let σ₁ : Fin (k + 2) → Language.arithmetic.Term (Empty ⊕ Fin (k + 3)) :=
    Fin.snoc (Fin.snoc (fun i : Fin k ↦
        (&(i.castSucc.castSucc.castSucc) : Language.arithmetic.Term (Empty ⊕ Fin (k + 3))))
      (&(Fin.castSucc (Fin.last (k + 1))))) (&(Fin.last (k + 2)))
  let σ₂ : Fin (k + 2) → Language.arithmetic.Term (Empty ⊕ Fin (k + 4)) :=
    Fin.snoc (Fin.snoc (fun i : Fin k ↦
        (&(i.castSucc.castSucc.castSucc.castSucc) : Language.arithmetic.Term (Empty ⊕ Fin (k + 4))))
      (&(Fin.castSucc (Fin.last (k + 2))))) (&(Fin.last (k + 3)))
  let indF : Language.arithmetic.BoundedFormula Empty (k + 1) :=
    bdAllLe (&(Fin.last k)) (∃' Δ.substBound σ₁) ⟹
      ∃' (bdAllLe (&(Fin.castSucc (Fin.last k)))
        (bdExLe (&(Fin.castSucc (Fin.last (k + 1)))) (Δ.substBound σ₂)))
  have h1 : ∀ u y w : M,
      (fun i ↦ Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xs u) y) w))
        (σ₁ i)) = Fin.snoc (Fin.snoc xs y) w := fun u y w ↦ funext fun i ↦
    Fin.lastCases (by simp [σ₁]) (fun j ↦ Fin.lastCases (by simp [σ₁]) (fun _ ↦ by simp [σ₁]) j) i
  have h2 : ∀ u W y w : M,
      (fun i ↦ Term.realize (Sum.elim Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs u) W) y) w)) (σ₂ i)) =
        Fin.snoc (Fin.snoc xs y) w := fun u W y w ↦ funext fun i ↦
    Fin.lastCases (by simp [σ₂]) (fun j ↦ Fin.lastCases (by simp [σ₂]) (fun _ ↦ by simp [σ₂]) j) i
  have hindF : ∀ u : M, indF.Realize Empty.elim (Fin.snoc xs u) ↔
      (∀ y ≤ u, ∃ w : M, Δ.Realize Empty.elim (Fin.snoc (Fin.snoc xs y) w)) →
        ∃ W : M, ∀ y ≤ u, ∃ w ≤ W, Δ.Realize Empty.elim (Fin.snoc (Fin.snoc xs y) w) := by
    intro u
    simp only [indF, BoundedFormula.realize_imp, realize_bdAllLe, BoundedFormula.realize_ex,
      realize_bdExLe, realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc]
    simp_rw [h1, h2]
  have hbase : indF.Realize Empty.elim (Fin.snoc xs 0) := (hindF 0).mpr fun h0 ↦ by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    obtain ⟨w, hw⟩ := h0 0 le_rfl
    exact ⟨w, fun y hy ↦ by
      have hy0 : y = 0 := le_antisymm hy zero_le
      subst hy0; exact ⟨w, le_rfl, hw⟩⟩
  have hstep : ∀ u : M, indF.Realize Empty.elim (Fin.snoc xs u) →
      indF.Realize Empty.elim (Fin.snoc xs (u + 1)) := fun u hu ↦ (hindF (u + 1)).mpr fun h1' ↦ by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    obtain ⟨W₁, hW₁⟩ := (hindF u).mp hu fun y hy ↦ h1' y (hy.trans le_self_add)
    obtain ⟨w₂, hw₂⟩ := h1' (u + 1) le_rfl
    refine ⟨max W₁ w₂, fun y hy ↦ ?_⟩
    rcases lt_or_eq_of_le hy with hlt | rfl
    · obtain ⟨w, hwW, hw⟩ := hW₁ y (Order.lt_add_one_iff.mp hlt)
      exact ⟨w, hwW.trans (le_max_left _ _), hw⟩
    · exact ⟨w₂, le_max_right _ _, hw₂⟩
  exact (hindF bound).mp (ArithTheoryPresentation.pa_induction indF xs hbase hstep bound) hall

/-- **$\mathsf{PA}$-Provable $\Sigma_1$ Normal Form**: every `IsOrderSigma1` formula `φ` over
`Language.arithmetic` admits an `IsOrderDelta0` formula `Δ` such that `peanoTheory` semantically
entails the universal closure of `φ ⇔ ∃' Δ` (and `∃' Δ` satisfies `IsArithSigma 1`). -/
theorem isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory :
    ∀ {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}, φ.IsOrderSigma1 →
      ∃ Δ : Language.arithmetic.BoundedFormula Empty (k + 1), Δ.IsOrderDelta0 ∧
        peanoTheory ⊨ᵇ BoundedFormula.alls (φ ⇔ ∃' Δ) := by
  intro k φ hφ
  induction hφ with
  | @of_isOrderDelta0 k φ h0 =>
    refine ⟨φ.substBound (fun i : Fin k ↦ &(Fin.castSucc i)), h0.substBound _, ?_⟩
    rw [Theory.models_sentence_iff]; intro M
    let _ := commSemiringOfPaMinus M
    rw [realize_alls_iff]; intro xs
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_ex, realize_substBound,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc]
    exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | @inf k φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, h₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, h₂⟩ := ih₂
    let σ (t : Language.arithmetic.Term (Empty ⊕ Fin (k + 3))) :
        Fin (k + 1) → Language.arithmetic.Term (Empty ⊕ Fin (k + 3)) :=
      Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) t
    refine ⟨bdExLe (&(Fin.last k)) (bdExLe (&(Fin.castSucc (Fin.last k)))
      (Δ₁.substBound (σ (&(Fin.castSucc (Fin.last (k + 1))))) ⊓
        Δ₂.substBound (σ (&(Fin.last (k + 2)))))),
      .bdExLe _ (.bdExLe _ ((hΔ₁.substBound _).inf (hΔ₂.substBound _))), ?_⟩
    rw [Theory.models_sentence_iff]; intro M
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    have hM₁ := (realize_alls_iff (M := M) (φ₁ ⇔ ∃' Δ₁)).mp (h₁.realize_sentence M)
    have hM₂ := (realize_alls_iff (M := M) (φ₂ ⇔ ∃' Δ₂)).mp (h₂.realize_sentence M)
    rw [realize_alls_iff]; intro xs
    have hσ : ∀ (t : Language.arithmetic.Term (Empty ⊕ Fin (k + 3))) (w w₁ w₂ : M),
        (fun i ↦ (σ t i).realize (Sum.elim Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂))) =
          Fin.snoc xs (t.realize (Sum.elim Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂))) :=
      fun _ _ _ _ ↦ funext fun i ↦ Fin.lastCases (by simp [σ]) (fun _ ↦ by simp [σ]) i
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      realize_bdExLe, realize_substBound, hσ, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    have h1' : φ₁.Realize Empty.elim xs ↔ ∃ w : M, Δ₁.Realize Empty.elim (Fin.snoc xs w) := by
      simpa [BoundedFormula.realize_iff, BoundedFormula.realize_ex] using hM₁ xs
    have h2' : φ₂.Realize Empty.elim xs ↔ ∃ w : M, Δ₂.Realize Empty.elim (Fin.snoc xs w) := by
      simpa [BoundedFormula.realize_iff, BoundedFormula.realize_ex] using hM₂ xs
    rw [h1', h2']
    exact ⟨fun ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ↦ ⟨max w₁ w₂, w₁, le_max_left _ _, w₂, le_max_right _ _,
      hw₁, hw₂⟩, fun ⟨_, w₁, _, w₂, _, hw₁, hw₂⟩ ↦ ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩⟩
  | @sup k φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, h₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, h₂⟩ := ih₂
    refine ⟨Δ₁ ⊔ Δ₂, hΔ₁.sup hΔ₂, ?_⟩
    rw [Theory.models_sentence_iff]; intro M
    have hM₁ := (realize_alls_iff (M := M) (φ₁ ⇔ ∃' Δ₁)).mp (h₁.realize_sentence M)
    have hM₂ := (realize_alls_iff (M := M) (φ₂ ⇔ ∃' Δ₂)).mp (h₂.realize_sentence M)
    rw [realize_alls_iff]; intro xs
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_ex]
    have h1' : φ₁.Realize Empty.elim xs ↔ ∃ w : M, Δ₁.Realize Empty.elim (Fin.snoc xs w) := by
      simpa [BoundedFormula.realize_iff, BoundedFormula.realize_ex] using hM₁ xs
    have h2' : φ₂.Realize Empty.elim xs ↔ ∃ w : M, Δ₂.Realize Empty.elim (Fin.snoc xs w) := by
      simpa [BoundedFormula.realize_iff, BoundedFormula.realize_ex] using hM₂ xs
    rw [h1', h2', exists_or]
  | @bdAllLe k t φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    refine ⟨bdAllLe (t.relabel (Sum.map id Fin.castSucc))
      (bdExLe (&(Fin.castSucc (Fin.last k))) (Δ.substBound (sigma1Shift2 k))),
      .bdAllLe _ (.bdExLe _ (hΔ.substBound _)), ?_⟩
    rw [Theory.models_sentence_iff]; intro M
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have _ : M ⊨ peanoTheory := inferInstance
    have hM := (realize_alls_iff (M := M) (φ ⇔ ∃' Δ)).mp (h.realize_sentence M)
    rw [realize_alls_iff]; intro xs
    simp only [BoundedFormula.realize_iff, realize_bdAllLe, BoundedFormula.realize_ex,
      realize_bdExLe, realize_substBound, realize_term_relabel_castSucc t Empty.elim xs,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [realize_sigma1Shift2]
    have hM' : ∀ y : M, φ.Realize Empty.elim (Fin.snoc xs y) ↔
        ∃ w : M, Δ.Realize Empty.elim (Fin.snoc (Fin.snoc xs y) w) := fun y ↦ by
      simpa [BoundedFormula.realize_iff, BoundedFormula.realize_ex] using hM (Fin.snoc xs y)
    simp_rw [hM']
    exact pa_bdAllLe_exists_iff Δ xs (t.realize (Sum.elim Empty.elim xs))
  | @bdExLe k t φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    let σ : Fin (k + 2) → Language.arithmetic.Term (Empty ⊕ Fin (k + 2)) :=
      Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc i)))
        (&(Fin.last (k + 1)))) (&(Fin.castSucc (Fin.last k)))
    refine ⟨bdExLe (t.relabel (Sum.map id Fin.castSucc)) (Δ.substBound σ),
      .bdExLe _ (hΔ.substBound _), ?_⟩
    rw [Theory.models_sentence_iff]; intro M
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have hM := (realize_alls_iff (M := M) (φ ⇔ ∃' Δ)).mp (h.realize_sentence M)
    rw [realize_alls_iff]; intro xs
    have hσ : ∀ w x : M, (fun i ↦ (σ i).realize (Sum.elim Empty.elim
        (Fin.snoc (Fin.snoc xs w) x))) = Fin.snoc (Fin.snoc xs x) w := fun w x ↦ funext fun i ↦
      Fin.lastCases (by simp [σ]) (fun j ↦ Fin.lastCases (by simp [σ]) (fun _ ↦ by simp [σ]) j) i
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_ex, realize_bdExLe,
      realize_substBound, realize_term_relabel_castSucc t Empty.elim xs]
    simp_rw [hσ]
    have hM' : ∀ y : M, φ.Realize Empty.elim (Fin.snoc xs y) ↔
        ∃ w : M, Δ.Realize Empty.elim (Fin.snoc (Fin.snoc xs y) w) := fun y ↦ by
      simpa [BoundedFormula.realize_iff, BoundedFormula.realize_ex] using hM (Fin.snoc xs y)
    simp_rw [hM']
    exact ⟨fun ⟨x, hx, w, hw⟩ ↦ ⟨w, x, hx, hw⟩, fun ⟨w, x, hx, hw⟩ ↦ ⟨x, hx, w, hw⟩⟩
  | @ex k φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    refine ⟨bdExLe (&(Fin.last k))
      (bdExLe (&(Fin.castSucc (Fin.last k))) (Δ.substBound (sigma1Shift2 k))),
      .bdExLe _ (.bdExLe _ (hΔ.substBound _)), ?_⟩
    rw [Theory.models_sentence_iff]; intro M
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    have hM := (realize_alls_iff (M := M) (φ ⇔ ∃' Δ)).mp (h.realize_sentence M)
    rw [realize_alls_iff]; intro xs
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_ex, realize_bdExLe,
      realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc]
    simp_rw [realize_sigma1Shift2]
    have hM' : ∀ y : M, φ.Realize Empty.elim (Fin.snoc xs y) ↔
        ∃ w : M, Δ.Realize Empty.elim (Fin.snoc (Fin.snoc xs y) w) := fun y ↦ by
      simpa [BoundedFormula.realize_iff, BoundedFormula.realize_ex] using hM (Fin.snoc xs y)
    simp_rw [hM']
    exact ⟨fun ⟨x, y, hxy⟩ ↦ ⟨max x y, x, le_max_left _ _, y, le_max_right _ _, hxy⟩,
      fun ⟨_, x, _, y, _, hxy⟩ ↦ ⟨x, y, hxy⟩⟩

end Sigma1NormalForm

/-! ### 3. Diagonal Lemma in `theoryR`, `robinsonQ`, and `paMinusTheory` -/

section WeakDiagonal

private noncomputable def delta0DiagFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  let φ0 := (exists_isOrderSigma1_graph_of_primrec primrec_diagSub).choose
  let hφ0 : φ0.IsOrderSigma1 :=
    (exists_isOrderSigma1_graph_of_primrec primrec_diagSub).choose_spec.1
  (isOrderSigma1_exists_isOrderDelta0_nat hφ0).choose

private lemma isOrderDelta0_delta0DiagFormula : delta0DiagFormula.IsOrderDelta0 :=
  (isOrderSigma1_exists_isOrderDelta0_nat
    (exists_isOrderSigma1_graph_of_primrec primrec_diagSub).choose_spec.1).choose_spec.1

private lemma realize_delta0DiagFormula_nat (c d : ℕ) :
    diagSub c = d ↔ ∃ w : ℕ, delta0DiagFormula.Realize Empty.elim ![c, d, w] := by
  have h1 := (exists_isOrderSigma1_graph_of_primrec primrec_diagSub).choose_spec.2 c d
  have h2 := (isOrderSigma1_exists_isOrderDelta0_nat
    (exists_isOrderSigma1_graph_of_primrec primrec_diagSub).choose_spec.1).choose_spec.2
    Empty.elim ![c, d]
  simp only [fin_snoc_2] at h2
  exact h1.symm.trans h2

/-- Bounded-minimization `IsArithSigma 1` formula (`&0 = c, &1 = y`) strongly representing
`diagSub c = y` at standard numerals across every model of `theoryR`. -/
private noncomputable def diagFunSigma1Formula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' (Term.le (L := Language.arithmetic) (&1) (&2) ⊓
    bdExLe (&2) (delta0DiagFormula.substBound ![&0, &1, &3]) ⊓
    bdAllLe (&2) (((&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' &2) ⊔
      bdAllLe (&3) (bdAllLe (&3) (delta0DiagFormula.substBound ![&0, &4, &5]).not)))

private lemma isArithSigma_one_diagFunSigma1Formula : diagFunSigma1Formula.IsArithSigma 1 := by
  have hd : (Term.le (L := Language.arithmetic) (&1) (&2) ⊓
      bdExLe (&2) (delta0DiagFormula.substBound ![&0, &1, &3]) ⊓
      bdAllLe (&2) (((&3 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' &2) ⊔
        bdAllLe (&3)
          (bdAllLe (&3) (delta0DiagFormula.substBound ![&0, &4, &5]).not))).IsOrderDelta0 :=
    ((IsAtomic.rel leSymb _).isOrderDelta0.inf
      (.bdExLe _ (isOrderDelta0_delta0DiagFormula.substBound _))).inf
      (.bdAllLe _ ((IsAtomic.equal _ _).isOrderDelta0.sup
        (.bdAllLe _ (.bdAllLe _ (isOrderDelta0_delta0DiagFormula.substBound _).not))))
  exact (hd.isArithSigma 1).ex

private lemma realize_diagFunSigma1Formula_evalNumeral_iff {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ theoryR] (c : ℕ) (y : M) :
    diagFunSigma1Formula.Realize Empty.elim ![evalNumeral M c, y] ↔
      y = evalNumeral M (diagSub c) := by
  let _ := leOfStructure M
  obtain ⟨w₀, hw₀⟩ := (realize_delta0DiagFormula_nat c (diagSub c)).mp rfl
  let P : ℕ → Prop := fun u ↦
    ∃ d ≤ u, ∃ w ≤ u, delta0DiagFormula.Realize Empty.elim ![c, d, w]
  have hPex : ∃ u : ℕ, P u := ⟨max (diagSub c) w₀, diagSub c, le_max_left _ _, w₀,
    le_max_right _ _, hw₀⟩
  classical
  let u₀ := Nat.find hPex
  obtain ⟨d₀, hd₀u, w₀', hw₀u, hδ₀⟩ := Nat.find_spec hPex
  have hd₀_eq : d₀ = diagSub c := ((realize_delta0DiagFormula_nat c d₀).mpr ⟨w₀', hδ₀⟩).symm
  have hmin : ∀ k < u₀, ∀ a ≤ k, ∀ b ≤ k, ¬ delta0DiagFormula.Realize Empty.elim ![c, a, b] :=
    fun k hk a hak b hbk hkab ↦ Nat.find_min hPex hk ⟨a, hak, b, hbk, hkab⟩
  have hdelta_eval : ∀ a b : ℕ,
      delta0DiagFormula.Realize Empty.elim ![evalNumeral M c, evalNumeral M a, evalNumeral M b] ↔
        delta0DiagFormula.Realize Empty.elim ![c, a, b] := fun a b ↦ by
    have h := realize_isOrderDelta0_evalNumeral_iff (M := M) isOrderDelta0_delta0DiagFormula
      ![c, a, b]
    rwa [show (fun i ↦ evalNumeral M (![c, a, b] i)) =
        ![evalNumeral M c, evalNumeral M a, evalNumeral M b] by ext i; fin_cases i <;> rfl] at h
  have hunf : ∀ y' : M, diagFunSigma1Formula.Realize Empty.elim ![evalNumeral M c, y'] ↔
      ∃ u : M,
        (Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![y', u] ∧
          ∃ w : M, Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![w, u] ∧
            delta0DiagFormula.Realize Empty.elim ![evalNumeral M c, y', w]) ∧
        ∀ v : M, Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![v, u] →
          v = u ∨ ∀ y₁ : M,
            Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![y₁, v] →
            ∀ w₁ : M, Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![w₁, v] →
              ¬ delta0DiagFormula.Realize Empty.elim ![evalNumeral M c, y₁, w₁] := fun y' ↦ by
    simp only [diagFunSigma1Formula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_bdExLe, realize_bdAllLe, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_not, realize_subst3_M, Term.realize_le, realize_bvar_M,
      leOfStructure_le_iff]
    refine exists_congr fun u ↦ and_congr (and_congr (by simp) (exists_congr fun w ↦
      and_congr (by simp) (iff_of_eq (congrArg (delta0DiagFormula.Realize Empty.elim)
        (by ext i; fin_cases i <;> simp))))) (forall_congr' fun v ↦ imp_congr (by simp)
      (or_congr (by simp) (forall_congr' fun y₁ ↦ imp_congr (by simp) (forall_congr' fun w₁ ↦
        imp_congr (by simp) (not_congr (iff_of_eq (congrArg (delta0DiagFormula.Realize Empty.elim)
          (by ext i; fin_cases i <;> simp))))))))
  rw [hunf]
  constructor
  · rintro ⟨u, ⟨hyu, w, hwu, hδ⟩, hmin_u⟩
    rcases relMap_le_evalNumeral_or u u₀ with hle | hge
    · obtain ⟨k, _, rfl⟩ := (relMap_le_evalNumeral_iff u u₀).mp hle
      obtain ⟨a, _, rfl⟩ := (relMap_le_evalNumeral_iff y k).mp hyu
      obtain ⟨b, _, rfl⟩ := (relMap_le_evalNumeral_iff w k).mp hwu
      have ha : diagSub c = a :=
        (realize_delta0DiagFormula_nat c a).mpr ⟨b, (hdelta_eval a b).mp hδ⟩
      rw [ha]
    · by_cases heq : u = evalNumeral M u₀
      · subst heq
        obtain ⟨a, _, rfl⟩ := (relMap_le_evalNumeral_iff y u₀).mp hyu
        obtain ⟨b, _, rfl⟩ := (relMap_le_evalNumeral_iff w u₀).mp hwu
        have ha : diagSub c = a :=
          (realize_delta0DiagFormula_nat c a).mpr ⟨b, (hdelta_eval a b).mp hδ⟩
        rw [ha]
      · exfalso
        have hcontr := hmin_u (evalNumeral M u₀) hge
        rcases hcontr with hvu | hnot
        · exact heq hvu.symm
        · exact hnot (evalNumeral M d₀)
            ((evalNumeral_le_evalNumeral_iff d₀ u₀).mpr hd₀u) (evalNumeral M w₀')
            ((evalNumeral_le_evalNumeral_iff w₀' u₀).mpr hw₀u) ((hdelta_eval d₀ w₀').mpr hδ₀)
  · rintro rfl
    refine ⟨evalNumeral M u₀, ⟨(evalNumeral_le_evalNumeral_iff _ _).mpr (hd₀_eq ▸ hd₀u),
      evalNumeral M w₀', (evalNumeral_le_evalNumeral_iff _ _).mpr hw₀u,
      (hdelta_eval _ _).mpr (hd₀_eq ▸ hδ₀)⟩, fun v hv ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := (relMap_le_evalNumeral_iff v u₀).mp hv
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · right; intro y₁ hy₁ w₁ hw₁
      obtain ⟨a, hak, rfl⟩ := (relMap_le_evalNumeral_iff y₁ k).mp hy₁
      obtain ⟨b, hbk, rfl⟩ := (relMap_le_evalNumeral_iff w₁ k).mp hw₁
      rw [hdelta_eval]
      exact hmin k hlt a hak b hbk
    · exact Or.inl rfl

private lemma realize_pairFormula_evalNumeral_iff {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ theoryR] (m n : ℕ) (p : M) :
    pairFormula.Realize Empty.elim ![evalNumeral M m, evalNumeral M n, p] ↔
      p = evalNumeral M (Nat.pair m n) := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  have hlt : (evalNumeral M m ≤ evalNumeral M n ∧ ¬ evalNumeral M n ≤ evalNumeral M m) ↔ m < n := by
    rw [leOfStructure_le_iff, leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff,
      evalNumeral_le_evalNumeral_iff]
    omega
  have hle : evalNumeral M n ≤ evalNumeral M m ↔ n ≤ m := by
    rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
  rw [pairFormula_def]
  simp only [Term.lt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, Term.realize_le, BoundedFormula.realize_bdEqual, realize_add,
    realize_mul, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hm : ∀ a b : ℕ, evalNumeral M a * evalNumeral M b = evalNumeral M (a * b) := evalNumeral_mul
  have ha : ∀ a b : ℕ, evalNumeral M a + evalNumeral M b = evalNumeral M (a + b) := evalNumeral_add
  rw [hlt, hle, hm, ha, hm, ha, ha, Nat.pair]
  split_ifs with h
  · exact ⟨fun h1 ↦ h1.elim And.right fun ⟨hl, _⟩ ↦ absurd hl (Nat.not_le_of_lt h),
      fun hp ↦ Or.inl ⟨h, hp⟩⟩
  · exact ⟨fun h1 ↦ h1.elim (fun ⟨hl, _⟩ ↦ (h hl).elim) And.right,
      fun hp ↦ Or.inr ⟨Nat.le_of_not_lt h, hp⟩⟩

private lemma realize_negCodeFormula_evalNumeral_iff {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ theoryR] (c : ℕ) (y : M) :
    negCodeFormula.Realize Empty.elim ![evalNumeral M c, y] ↔
      y = evalNumeral M (Nat.pair 3 (Nat.pair c (Nat.pair 0 0))) := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  let oneM : M := Structure.funMap oneFunc ![]
  have h3 : Structure.funMap addFunc ![Structure.funMap addFunc ![oneM, oneM], oneM] =
      evalNumeral M 3 := by
    have hone : oneM = evalNumeral M 1 := evalNumeral_one
    rw [hone, evalNumeral_add, evalNumeral_add]
  have h0 : Structure.funMap zeroFunc ![] = evalNumeral M 0 := (evalNumeral_zero M).symm
  rw [negCodeFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, realize_zero,
    realize_add, realize_one, realize_bvar_M, fin_snoc_2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hunf : ∀ u : M,
      (pairFormula.Realize Empty.elim ![evalNumeral M c, (0 : M), u] ∧
        pairFormula.Realize Empty.elim ![((1 : M) + 1 + 1), u, y]) ↔
      (pairFormula.Realize Empty.elim ![evalNumeral M c, evalNumeral M 0, u] ∧
        pairFormula.Realize Empty.elim ![evalNumeral M 3, u, y]) := fun u ↦ by
    change (pairFormula.Realize Empty.elim ![evalNumeral M c, Structure.funMap zeroFunc ![], u] ∧
      pairFormula.Realize Empty.elim
        ![Structure.funMap addFunc ![Structure.funMap addFunc ![oneM, oneM], oneM], u, y]) ↔ _
    rw [h0, h3]
  constructor
  · rintro ⟨u, _, hu⟩
    obtain ⟨hp1, hp2⟩ := (hunf u).mp hu
    rw [realize_pairFormula_evalNumeral_iff] at hp1
    subst hp1
    rw [realize_pairFormula_evalNumeral_iff] at hp2
    exact hp2
  · rintro rfl
    refine ⟨evalNumeral M (Nat.pair c 0), ?_, (hunf _).mpr ?_⟩
    · rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
      exact (Nat.right_le_pair 3 (Nat.pair c 0))
    · rw [realize_pairFormula_evalNumeral_iff, realize_pairFormula_evalNumeral_iff]
      exact ⟨rfl, rfl⟩

/-- **Gödel–Carnap Diagonal Lemma over `theoryR`**: for every unary formula `ψ` in
`Language.arithmetic`, there exists a sentence `σ` such that `theoryR` semantically entails
`σ ⇔ substNumeral ψ (encodeSentence σ)`. -/
theorem exists_theoryR_diagonal_fixedPoint (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    ∃ σ : Language.arithmetic.Sentence,
      theoryR ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) := by
  let θ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (diagFunSigma1Formula.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
  let σ : Language.arithmetic.Sentence := substNumeral θ (encodeFormula1 θ)
  refine ⟨σ, Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
  have _ : M ⊨ theoryR := M.is_model
  rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff,
    realize_substNumeral_evalNumeral_iff]
  simp only [σ, θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
    realize_subst1_M, realize_bvar_M, fin_snoc_1, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_diagFunSigma1Formula_evalNumeral_iff]
  rw [← diagSub_encodeFormula1 θ]
  exact ⟨fun ⟨_, hy, hψy⟩ ↦ hy ▸ hψy, fun hψd ↦ ⟨evalNumeral M (diagSub _), rfl, hψd⟩⟩

/-- **Gödel–Carnap Diagonal Lemma over `robinsonQ`**: for every unary formula `ψ` in
`Language.arithmetic`, there exists a sentence `σ` such that `robinsonQ` semantically entails
`σ ⇔ substNumeral ψ (encodeSentence σ)`. -/
theorem exists_robinsonQ_diagonal_fixedPoint (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    ∃ σ : Language.arithmetic.Sentence,
      robinsonQ ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) :=
  let ⟨σ, hσ⟩ := exists_theoryR_diagonal_fixedPoint ψ; ⟨σ, models_of_models_theoryR hσ⟩

/-- **Gödel–Carnap Diagonal Lemma over `paMinusTheory`**: for every unary formula `ψ` in
`Language.arithmetic`, there exists a sentence `σ` such that `paMinusTheory` semantically entails
`σ ⇔ substNumeral ψ (encodeSentence σ)`. -/
theorem exists_paMinus_diagonal_fixedPoint (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    ∃ σ : Language.arithmetic.Sentence,
      paMinusTheory ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) :=
  let ⟨σ, hσ⟩ := exists_robinsonQ_diagonal_fixedPoint ψ
  ⟨σ, paMinus_models_of_models_robinsonQ hσ⟩

private lemma isArithSigma_substBound {L : Language} [L.IsOrdered] {α : Type*} :
    ∀ {n m d : ℕ} {φ : L.BoundedFormula α n} (σ : Fin n → L.Term (α ⊕ Fin m)),
      (φ.IsArithSigma d → (φ.substBound σ).IsArithSigma d) ∧
      (φ.IsArithPi d → (φ.substBound σ).IsArithPi d) := by
  intro n m d φ σ
  have hc : ∀ {n m : ℕ} (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)),
      (arithDepth (φ.substBound σ)).1 ≤ (arithDepth φ).1 ∧
      (arithDepth (φ.substBound σ)).2 ≤ (arithDepth φ).2 := by
    intro n m φ; induction φ generalizing m with
    | falsum | equal _ _ | rel _ _ => intro _; simp [arithDepth, substBound, collapseDepth]
    | imp φ₁ φ₂ ih₁ ih₂ =>
      intro σ; by_cases hd : (φ₁.imp φ₂).IsOrderDelta0
      · simp [arithDepth, collapseDepth_of _ (hd.substBound σ)]
      · have i1 := ih₁ σ; have i2 := ih₂ σ
        by_cases hs : ((φ₁.imp φ₂).substBound σ).IsOrderDelta0
        · simp [arithDepth, collapseDepth_of _ hs]
        · simp only [arithDepth_def, substBound] at hs hd ⊢
          rw [collapseDepth_imp_of_not _ hs, collapseDepth_imp_of_not _ hd]
          exact ⟨max_le_max i1.2 i2.1, max_le_max i1.1 i2.2⟩
    | all φ ih =>
      intro σ; by_cases hd : φ.all.IsOrderDelta0
      · simp [arithDepth, collapseDepth_of _ (hd.substBound σ)]
      · have ih' := ih (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))
        by_cases hs : (φ.all.substBound σ).IsOrderDelta0
        · simp [arithDepth, collapseDepth_of _ hs]
        · simp only [arithDepth_def, substBound] at hs hd ⊢
          rw [collapseDepth_all_of_not _ hs, collapseDepth_all_of_not _ hd]
          exact ⟨Nat.add_le_add_right (max_le_max le_rfl ih'.2) 1, max_le_max le_rfl ih'.2⟩
  exact ⟨fun h ↦ le_trans (hc φ σ).1 h, fun h ↦ le_trans (hc φ σ).2 h⟩

private lemma isArithSigma_substNumeral {n : ℕ} (hn : 1 ≤ n)
    {φ : Language.arithmetic.BoundedFormula Empty 1} (hφ : φ.IsArithSigma n) (c : ℕ) :
    (substNumeral φ c).IsArithSigma n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [substNumeral_def]
  exact ((IsAtomic.equal _ _).isOrderDelta0.isArithSigma (m + 1) |>.inf hφ).ex

/-- **$\Sigma_n$-Preserving Diagonal Lemma over `theoryR`** (for all `1 ≤ n`). -/
theorem exists_theoryR_diagonal_fixedPoint_isArithSigma {n : ℕ} (hn : 1 ≤ n)
    {ψ : Language.arithmetic.BoundedFormula Empty 1} (hψ : ψ.IsArithSigma n) :
    ∃ σ : Language.arithmetic.Sentence, σ.IsArithSigma n ∧
      theoryR ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) := by
  let θ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (diagFunSigma1Formula.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
  let σ : Language.arithmetic.Sentence := substNumeral θ (encodeFormula1 θ)
  have hθ : θ.IsArithSigma n := by
    rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    have hD : (diagFunSigma1Formula.substBound
        ![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)), &1]).IsArithSigma (m + 1) :=
      ((isArithSigma_substBound _).1 isArithSigma_one_diagFunSigma1Formula).mono (by omega)
    exact (hD.inf ((isArithSigma_substBound _).1 hψ)).ex
  refine ⟨σ, isArithSigma_substNumeral hn hθ _, Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
  have _ : M ⊨ theoryR := M.is_model
  rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff,
    realize_substNumeral_evalNumeral_iff]
  simp only [σ, θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
    realize_subst1_M, realize_bvar_M, fin_snoc_1, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_diagFunSigma1Formula_evalNumeral_iff]
  rw [← diagSub_encodeFormula1 θ]
  exact ⟨fun ⟨_, hy, hψy⟩ ↦ hy ▸ hψy, fun hψd ↦ ⟨evalNumeral M (diagSub _), rfl, hψd⟩⟩

/-- **$\Sigma_n$-Preserving Diagonal Lemma over `robinsonQ`** (for all `1 ≤ n`). -/
theorem exists_robinsonQ_diagonal_fixedPoint_isArithSigma {n : ℕ} (hn : 1 ≤ n)
    {ψ : Language.arithmetic.BoundedFormula Empty 1} (hψ : ψ.IsArithSigma n) :
    ∃ σ : Language.arithmetic.Sentence, σ.IsArithSigma n ∧
      robinsonQ ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) :=
  let ⟨σ, hσ, hmod⟩ := exists_theoryR_diagonal_fixedPoint_isArithSigma hn hψ
  ⟨σ, hσ, models_of_models_theoryR hmod⟩

/-- **$\Sigma_n$-Preserving Diagonal Lemma over `peanoTheory`** (for all `1 ≤ n`). -/
theorem exists_pa_diagonal_fixedPoint_isArithSigma {n : ℕ} (hn : 1 ≤ n)
    {ψ : Language.arithmetic.BoundedFormula Empty 1} (hψ : ψ.IsArithSigma n) :
    ∃ σ : Language.arithmetic.Sentence, σ.IsArithSigma n ∧
      peanoTheory ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) :=
  let ⟨σ, hσ, hmod⟩ := exists_robinsonQ_diagonal_fixedPoint_isArithSigma hn hψ
  ⟨σ, hσ, peano_models_of_models_paMinus (paMinus_models_of_models_robinsonQ hmod)⟩

/-- **$\Pi_n$-Preserving Diagonal Lemma over `theoryR`** (for all `1 ≤ n`). -/
theorem exists_theoryR_diagonal_fixedPoint_isArithPi {n : ℕ} (hn : 1 ≤ n)
    {ψ : Language.arithmetic.BoundedFormula Empty 1} (hψ : ψ.IsArithPi n) :
    ∃ σ : Language.arithmetic.Sentence, σ.IsArithPi n ∧
      theoryR ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) := by
  let ψ' : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (negCodeFormula.substBound ![&0, &1] ⊓ (∼ψ).substBound ![&1])
  have hψ' : ψ'.IsArithSigma n := by
    rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    have hneg : (negCodeFormula.substBound
        ![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 2)), &1]).IsArithSigma (m + 1) :=
      (isOrderDelta0_negCodeFormula.substBound _).isArithSigma (m + 1)
    exact (hneg.inf ((isArithSigma_substBound _).1 hψ.not)).ex
  obtain ⟨σ, hσ, hmod⟩ := exists_theoryR_diagonal_fixedPoint_isArithSigma hn hψ'
  refine ⟨∼σ, hσ.not, Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
  have _ : M ⊨ theoryR := M.is_model
  have hM := hmod.realize_sentence M
  rw [Sentence.realize_iff, realize_substNumeral_evalNumeral_iff] at hM
  rw [Sentence.realize_iff, Sentence.realize_not, realize_substNumeral_evalNumeral_iff]
  have hneg_code :
      encodeSentence (∼σ) = Nat.pair 3 (Nat.pair (encodeSentence σ) (Nat.pair 0 0)) := by
    rw [encodeSentence_def, ← negCode_encodeBoundedFormula σ, negCode]
    rfl
  have hψ'_real : ψ'.Realize Empty.elim ![evalNumeral M (encodeSentence σ)] ↔
      ¬ ψ.Realize Empty.elim ![evalNumeral M (encodeSentence (∼σ))] := by
    simp only [ψ', BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
      realize_subst1_M, BoundedFormula.realize_not, realize_bvar_M, fin_snoc_1,
      Matrix.cons_val_zero, Matrix.cons_val_one, realize_negCodeFormula_evalNumeral_iff, hneg_code]
    exact ⟨fun ⟨_, hy, hnot⟩ ↦ hy ▸ hnot,
      fun hnot ↦ ⟨evalNumeral M (Nat.pair 3 (Nat.pair (encodeSentence σ) (Nat.pair 0 0))),
        rfl, hnot⟩⟩
  rw [hψ'_real] at hM
  exact (not_congr hM).trans not_not

/-- **$\Pi_n$-Preserving Diagonal Lemma over `robinsonQ`** (for all `1 ≤ n`). -/
theorem exists_robinsonQ_diagonal_fixedPoint_isArithPi {n : ℕ} (hn : 1 ≤ n)
    {ψ : Language.arithmetic.BoundedFormula Empty 1} (hψ : ψ.IsArithPi n) :
    ∃ σ : Language.arithmetic.Sentence, σ.IsArithPi n ∧
      robinsonQ ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) :=
  let ⟨σ, hσ, hmod⟩ := exists_theoryR_diagonal_fixedPoint_isArithPi hn hψ
  ⟨σ, hσ, models_of_models_theoryR hmod⟩

/-- **$\Pi_n$-Preserving Diagonal Lemma over `peanoTheory`** (for all `1 ≤ n`). -/
theorem exists_pa_diagonal_fixedPoint_isArithPi {n : ℕ} (hn : 1 ≤ n)
    {ψ : Language.arithmetic.BoundedFormula Empty 1} (hψ : ψ.IsArithPi n) :
    ∃ σ : Language.arithmetic.Sentence, σ.IsArithPi n ∧
      peanoTheory ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) :=
  let ⟨σ, hσ, hmod⟩ := exists_robinsonQ_diagonal_fixedPoint_isArithPi hn hψ
  ⟨σ, hσ, peano_models_of_models_paMinus (paMinus_models_of_models_robinsonQ hmod)⟩

end WeakDiagonal

/-! ### 4. Syntactic `IsArithSigma 1` Provability Predicate `provSigma1Formula` -/

namespace ArithTheoryPresentation

/-- Canonical syntactic `IsArithSigma 1` (`∃' Δ` with `Δ.IsOrderDelta0`) provability predicate
associated to `P : ArithTheoryPresentation`, provably equivalent to `P.provFormula` in
`peanoTheory`. -/
noncomputable def provSigma1Formula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory P.isOrderSigma1_provFormula).choose

/-- Definitional equation unfolding `provSigma1Formula`. -/
theorem provSigma1Formula_def (P : ArithTheoryPresentation) :
    P.provSigma1Formula =
      ∃' (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
        P.isOrderSigma1_provFormula).choose := rfl

/-- `P.provSigma1Formula` is syntactically `IsArithSigma 1`. -/
theorem isArithSigma_one_provSigma1Formula (P : ArithTheoryPresentation) :
    P.provSigma1Formula.IsArithSigma 1 :=
  ((isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    P.isOrderSigma1_provFormula).choose_spec.1.isArithSigma 1).ex

/-- `∼P.provSigma1Formula` is syntactically `IsArithPi 1`. -/
theorem isArithPi_one_not_provSigma1Formula (P : ArithTheoryPresentation) :
    (∼P.provSigma1Formula).IsArithPi 1 :=
  P.isArithSigma_one_provSigma1Formula.not

/-- `P.provSigma1Formula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_provSigma1Formula (P : ArithTheoryPresentation) :
    P.provSigma1Formula.IsOrderSigma1 :=
  (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    P.isOrderSigma1_provFormula).choose_spec.1.isOrderSigma1.ex

/-- In `peanoTheory`, `P.provSigma1Formula` is provably equivalent to `P.provFormula`. -/
theorem peanoTheory_models_provSigma1Formula_iff (P : ArithTheoryPresentation) :
    peanoTheory ⊨ᵇ ∀' (P.provSigma1Formula ⇔ P.provFormula) := by
  have hspec := (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    P.isOrderSigma1_provFormula).choose_spec.2
  rw [Theory.models_sentence_iff] at hspec ⊢
  intro M
  have hM := (realize_alls_iff (M := M) _).mp (hspec M)
  rw [realize_all1_M]; intro x
  have hMx := hM ![x]
  rw [BoundedFormula.realize_iff] at hMx ⊢
  exact hMx.symm

/-- Over `ℕ`, `P.provSigma1Formula` defines exact Hilbert provability `HilbertProves P.theory`. -/
@[simp, grind =]
theorem realize_provSigma1Formula_iff (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    P.provSigma1Formula.Realize Empty.elim ![encodeSentence σ] ↔ HilbertProves P.theory σ := by
  have hM := (realize_all1_M (M := ℕ) _).mp
    (P.peanoTheory_models_provSigma1Formula_iff.realize_sentence ℕ) (encodeSentence σ)
  rw [BoundedFormula.realize_iff] at hM
  exact hM.trans (P.realize_provFormula_iff σ)

/-- Over `ℕ`, `P.provSigma1Formula` defines exact semantic entailment `P.theory ⊨ᵇ σ`. -/
theorem realize_provSigma1Formula_iff_models (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    P.provSigma1Formula.Realize Empty.elim ![encodeSentence σ] ↔ P.theory ⊨ᵇ σ := by
  rw [P.realize_provSigma1Formula_iff, hilbertProves_iff_models]

/-- **Weak HBL Derivability Condition 1 (over `theoryR`)**: if `P.theory ⊨ᵇ σ`, then `theoryR`
entails `substNumeral P.provSigma1Formula (encodeSentence σ)`. -/
theorem models_theoryR_provSigma1Formula_of_models {P : ArithTheoryPresentation}
    {σ : Language.arithmetic.Sentence} (h : P.theory ⊨ᵇ σ) :
    theoryR ⊨ᵇ substNumeral P.provSigma1Formula (encodeSentence σ) := by
  have hnat : P.provSigma1Formula.Realize Empty.elim ![encodeSentence σ] :=
    (P.realize_provSigma1Formula_iff_models σ).mpr h
  exact Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : M ⊨ theoryR := M.is_model
    rw [realize_substNumeral_evalNumeral_iff]
    have hM := realize_isOrderSigma1_evalNumeral (M := M) P.isOrderSigma1_provSigma1Formula hnat
    rwa [show (fun i : Fin 1 ↦ evalNumeral M (![encodeSentence σ] i)) =
        ![evalNumeral M (encodeSentence σ)] by ext i; fin_cases i; rfl] at hM

/-- **Weak HBL Derivability Condition 1 (over `robinsonQ`)**: if `P.theory ⊨ᵇ σ`, then `robinsonQ`
entails `substNumeral P.provSigma1Formula (encodeSentence σ)`. -/
theorem models_robinsonQ_provSigma1Formula_of_models {P : ArithTheoryPresentation}
    {σ : Language.arithmetic.Sentence} (h : P.theory ⊨ᵇ σ) :
    robinsonQ ⊨ᵇ substNumeral P.provSigma1Formula (encodeSentence σ) :=
  models_of_models_theoryR (P.models_theoryR_provSigma1Formula_of_models h)

/-- **Weak HBL Derivability Condition 1 for `P.provFormula` (over `robinsonQ`)**: if
`P.theory ⊨ᵇ σ`, then `robinsonQ` entails `substNumeral P.provFormula (encodeSentence σ)`. -/
theorem models_robinsonQ_provFormula_of_models {P : ArithTheoryPresentation}
    {σ : Language.arithmetic.Sentence} (h : P.theory ⊨ᵇ σ) :
    robinsonQ ⊨ᵇ substNumeral P.provFormula (encodeSentence σ) := by
  have hnat : P.provFormula.Realize Empty.elim ![encodeSentence σ] :=
    (P.realize_provFormula_iff_models σ).mpr h
  exact models_of_models_theoryR <| Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : M ⊨ theoryR := M.is_model
    rw [realize_substNumeral_evalNumeral_iff]
    have hM := realize_isOrderSigma1_evalNumeral (M := M) P.isOrderSigma1_provFormula hnat
    rwa [show (fun i : Fin 1 ↦ evalNumeral M (![encodeSentence σ] i)) =
        ![evalNumeral M (encodeSentence σ)] by ext i; fin_cases i; rfl] at hM

private lemma models_peano_substNumeral_provSigma1Formula_iff (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    peanoTheory ⊨ᵇ
      (substNumeral P.provSigma1Formula (encodeSentence σ) ⇔
        substNumeral P.provFormula (encodeSentence σ)) :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have hM := (realize_all1_M (M := M) _).mp
      (P.peanoTheory_models_provSigma1Formula_iff.realize_sentence M) (encodeSentence σ : M)
    rw [Sentence.realize_iff, realize_substNumeral_iff, realize_substNumeral_iff]
    rw [BoundedFormula.realize_iff] at hM
    exact hM

/-- **HBL Derivability Condition 2 for `P.provSigma1Formula`** in `peanoTheory`. -/
theorem models_provSigma1Formula_mp {P : ArithTheoryPresentation}
    {σ τ : Language.arithmetic.Sentence} :
    peanoTheory ⊨ᵇ
      (substNumeral P.provSigma1Formula (encodeSentence (σ ⟹ τ)) ⟹
        substNumeral P.provSigma1Formula (encodeSentence σ) ⟹
        substNumeral P.provSigma1Formula (encodeSentence τ)) :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have hmp := P.models_provFormula_mp (σ := σ) (τ := τ) |>.realize_sentence M
    have he1 := (P.models_peano_substNumeral_provSigma1Formula_iff (σ ⟹ τ)).realize_sentence M
    have he2 := (P.models_peano_substNumeral_provSigma1Formula_iff σ).realize_sentence M
    have he3 := (P.models_peano_substNumeral_provSigma1Formula_iff τ).realize_sentence M
    simp only [Sentence.realize_imp, Sentence.realize_iff] at hmp he1 he2 he3 ⊢
    exact fun h1 h2 ↦ he3.mpr (hmp (he1.mp h1) (he2.mp h2))

/-- **Löb's Theorem for `P.provSigma1Formula`** (external form). -/
theorem models_of_models_provSigma1Formula_imp {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory)
    (hPA : peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    {σ : Language.arithmetic.Sentence}
    (h : P.theory ⊨ᵇ (substNumeral P.provSigma1Formula (encodeSentence σ) ⟹ σ)) :
    P.theory ⊨ᵇ σ := by
  refine P.models_of_models_provFormula_imp hsub hPA (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  have _ : M ⊨ peanoTheory := (M.is_model).mono hsub
  have h1 := (P.models_peano_substNumeral_provSigma1Formula_iff σ).realize_sentence M
  have h2 := h.realize_sentence M
  simp only [Sentence.realize_imp, Sentence.realize_iff] at h1 h2 ⊢
  exact fun hp ↦ h2 (h1.mpr hp)

end ArithTheoryPresentation

/-! ### 5. Parameterized Provability `provAddCodeFormula` -/

namespace ArithTheoryPresentation

/-- Parameterized arithmetized Hilbert provability formula `P.provAddCodeFormula`
(`&0 = a, &1 = x`): `∃ p, P.prfAddCodeFormula a x p`. -/
noncomputable def provAddCodeFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' P.prfAddCodeFormula

/-- Definitional equation unfolding `provAddCodeFormula`. -/
theorem provAddCodeFormula_def (P : ArithTheoryPresentation) :
    P.provAddCodeFormula = ∃' P.prfAddCodeFormula := rfl

/-- `P.provAddCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_provAddCodeFormula (P : ArithTheoryPresentation) :
    P.provAddCodeFormula.IsOrderSigma1 :=
  P.isOrderSigma1_prfAddCodeFormula.ex

/-- Canonical syntactic `IsArithSigma 1` (`∃' Δ` with `Δ.IsOrderDelta0`) version of
`P.provAddCodeFormula`. -/
noncomputable def provAddCodeSigma1Formula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    P.isOrderSigma1_provAddCodeFormula).choose

/-- Definitional equation unfolding `provAddCodeSigma1Formula`. -/
theorem provAddCodeSigma1Formula_def (P : ArithTheoryPresentation) :
    P.provAddCodeSigma1Formula =
      ∃' (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
        P.isOrderSigma1_provAddCodeFormula).choose := rfl

/-- `P.provAddCodeSigma1Formula` is syntactically `IsArithSigma 1`. -/
theorem isArithSigma_one_provAddCodeSigma1Formula (P : ArithTheoryPresentation) :
    P.provAddCodeSigma1Formula.IsArithSigma 1 :=
  ((isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    P.isOrderSigma1_provAddCodeFormula).choose_spec.1.isArithSigma 1).ex

/-- In `peanoTheory`, `P.provAddCodeSigma1Formula` is provably equivalent to
`P.provAddCodeFormula`. -/
theorem peanoTheory_models_provAddCodeSigma1Formula_iff (P : ArithTheoryPresentation) :
    peanoTheory ⊨ᵇ BoundedFormula.alls (P.provAddCodeSigma1Formula ⇔ P.provAddCodeFormula) := by
  have hspec := (isOrderSigma1_exists_isOrderDelta0_of_models_peanoTheory
    P.isOrderSigma1_provAddCodeFormula).choose_spec.2
  rw [Theory.models_sentence_iff] at hspec ⊢
  intro M
  have hM := (realize_alls_iff (M := M) _).mp (hspec M)
  rw [realize_alls_iff]; intro xs
  have hMxs := hM xs
  rw [BoundedFormula.realize_iff] at hMxs ⊢
  exact hMxs.symm

/-- Exact correspondence between `P.provAddCodeFormula` at `(encodeSentence θ : M)` and
`(P.addSentence θ).provFormula` in every compatible linearly ordered semiring `M`. -/
theorem realize_provAddCodeFormula_eq_addSentence (P : ArithTheoryPresentation)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (θ : Language.arithmetic.Sentence) (x : M) :
    P.provAddCodeFormula.Realize Empty.elim ![(encodeSentence θ : M), x] ↔
      (P.addSentence θ).provFormula.Realize Empty.elim ![x] := by
  rw [provAddCodeFormula_def, provFormula_def]
  simp only [BoundedFormula.realize_ex, fin_snoc_1, fin_snoc_2]
  refine exists_congr fun p ↦ ?_
  rw [P.realize_prfAddCodeFormula_M, (P.addSentence θ).prfFormula_def, realize_prfFormulaOf_M]
  refine exists_congr fun L ↦ and_congr Iff.rfl (exists_congr fun c ↦ and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun i _ ↦
      exists_congr fun e ↦ exists_congr fun k ↦ exists_congr fun f ↦
      and_congr Iff.rfl (and_congr Iff.rfl ?_)))))
  rw [realize_prfStepWith_M]
  have hax : (P.addSentence θ).axiomFormula.Realize Empty.elim ![f] ↔
      P.axiomFormula.Realize Empty.elim ![f] ∨ f = (encodeSentence θ : M) := by
    rw [P.addSentence_def]
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bvar_M,
      realize_natCast, Matrix.cons_val_zero]
  simp only [hax]

/-- Over `ℕ`, `P.provAddCodeFormula` at `![encodeSentence θ, encodeSentence φ]` characterizes
`HilbertProves (P.addSentence θ).theory φ`. -/
@[simp, grind =]
theorem realize_provAddCodeFormula_iff (P : ArithTheoryPresentation)
    (θ φ : Language.arithmetic.Sentence) :
    P.provAddCodeFormula.Realize Empty.elim ![encodeSentence θ, encodeSentence φ] ↔
      HilbertProves (P.addSentence θ).theory φ := by
  have h := P.realize_provAddCodeFormula_eq_addSentence (M := ℕ) θ (encodeSentence φ)
  simpa using h.trans ((P.addSentence θ).realize_provFormula_iff φ)

/-- Over `ℕ`, `P.provAddCodeSigma1Formula` at `![encodeSentence θ, encodeSentence φ]` characterizes
`HilbertProves (P.addSentence θ).theory φ`. -/
@[simp, grind =]
theorem realize_provAddCodeSigma1Formula_iff (P : ArithTheoryPresentation)
    (θ φ : Language.arithmetic.Sentence) :
    P.provAddCodeSigma1Formula.Realize Empty.elim ![encodeSentence θ, encodeSentence φ] ↔
      HilbertProves (P.addSentence θ).theory φ := by
  have hM := (realize_alls_iff (M := ℕ) _).mp
    (P.peanoTheory_models_provAddCodeSigma1Formula_iff.realize_sentence ℕ)
    ![encodeSentence θ, encodeSentence φ]
  rw [BoundedFormula.realize_iff] at hM
  exact hM.trans (P.realize_provAddCodeFormula_iff θ φ)

/-- In `paMinusTheory`, `P.provAddCodeFormula` instantiated at numeral `encodeSentence θ` is
equivalent to `(P.addSentence θ).provFormula`. -/
theorem paMinus_models_provAddCodeFormula_iff_addSentence (P : ArithTheoryPresentation)
    (θ : Language.arithmetic.Sentence) :
    paMinusTheory ⊨ᵇ
      ∀' (P.provAddCodeFormula.substBound
          ![((encodeSentence θ : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 1)), &0] ⇔
        (P.addSentence θ).provFormula) := by
  refine Theory.models_sentence_iff.mpr fun M ↦ ?_
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  rw [realize_all1_M]; intro x
  rw [BoundedFormula.realize_iff, realize_subst2_M, realize_natCast, realize_bvar_M]
  exact P.realize_provAddCodeFormula_eq_addSentence θ x

end ArithTheoryPresentation

end FirstOrder.Arithmetic
