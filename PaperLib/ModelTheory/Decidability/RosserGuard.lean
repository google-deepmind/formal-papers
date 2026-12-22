module

public import PaperLib.ModelTheory.Decidability.StrictArithmetic

import PaperLib.Computability.Primrec.NormalForm

/-!
# Rosser-Guarded Representability in Strict Robinson Arithmetic $\mathsf{Q}_<$

Establishes normal-form existential $\Delta_0$-collapsing over `ℕ` for `IsOrderSigma1` formulas in
`FirstOrder.Language.arithmetic` and constructs Rosser-guarded functional and strong
representations (`FirstOrder.StrictArithmetic.rosserGraphFormula`) in `robinsonQLt`
($\mathsf{Q}_<$), including unconditional single-valuedness across all models `M ⊨ robinsonQLt`,
partial c.e. single-valued functional representability, and computable/primitive-recursive total
function and predicate representability.

## Main declarations

- `FirstOrder.Language.BoundedFormula.IsOrderSigma1.exists_isOrderDelta0_ex_nat`,
  `FirstOrder.StrictArithmetic.exists_isOrderDelta0_ex_of_primrec`,
  `FirstOrder.StrictArithmetic.exists_isOrderDelta0_ex_of_rePred`,
  `FirstOrder.StrictArithmetic.exists_isOrderDelta0_ex_of_primrecPred`,
  `FirstOrder.StrictArithmetic.exists_isOrderDelta0_ex_of_rePred₂`,
  `FirstOrder.StrictArithmetic.arithToStrictBetaFormula`.
- `FirstOrder.StrictArithmetic.rosserGraphFormula`,
  `FirstOrder.StrictArithmetic.rosserGraphFormula_unique`,
  `FirstOrder.StrictArithmetic.realize_rosserGraphFormula_evalNumeral_iff`,
  `FirstOrder.StrictArithmetic.rePred₂GraphFormula`,
  `FirstOrder.StrictArithmetic.rePred₂GraphFormula_unique`,
  `FirstOrder.StrictArithmetic.realize_rePred₂GraphFormula_evalNumeral_iff`,
  `FirstOrder.StrictArithmetic.strongRep₁Formula`,
  `FirstOrder.StrictArithmetic.realize_strongRep₁Formula_evalNumeral_iff`,
  `FirstOrder.StrictArithmetic.strongRep₂Formula`,
  `FirstOrder.StrictArithmetic.realize_strongRep₂Formula_evalNumeral_iff`,
  `FirstOrder.StrictArithmetic.strongRep₃Formula`,
  `FirstOrder.StrictArithmetic.realize_strongRep₃Formula_evalNumeral_iff`,
  `FirstOrder.StrictArithmetic.exists_functional_rep_of_isOrderDelta0_graph`,
  `FirstOrder.StrictArithmetic.exists_functional_rep_of_rePred_partial`,
  `FirstOrder.StrictArithmetic.exists_functional_rep_robinsonQLt_of_computable`,
  `FirstOrder.StrictArithmetic.exists_strong_rep_of_primrec`,
  `FirstOrder.StrictArithmetic.exists_strong_rep_robinsonQLt_of_computablePred`,
  `FirstOrder.StrictArithmetic.exists_strong_rep₂_robinsonQLt_of_computablePred`,
  `FirstOrder.StrictArithmetic.exists_functional_rep₂_robinsonQLt_of_computable₂`,
  `FirstOrder.StrictArithmetic.exists_strong_rep₃_robinsonQLt_of_computablePred`,
  `FirstOrder.StrictArithmetic.provable_strong_rep_of_computablePred`.

## References

* Saeed Salehi, *A Reunion of Gödel, Tarski, Carnap, and Rosser* (`A Reunion of Godel, Tarski,
  Carnap, and Rosser`)*, arXiv:2210.04502 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder

namespace Language.BoundedFormula

open FirstOrder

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

private lemma realize_sigma1Shift2 {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ) (w a b : ℕ) :
    (fun i ↦ (sigma1Shift2 k i).realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs w) a) b))) =
      Fin.snoc (Fin.snoc xs a) b :=
  funext fun i ↦ Fin.lastCases (by simp [sigma1Shift2])
    (fun j ↦ Fin.lastCases (by simp [sigma1Shift2]) (fun _ ↦ by simp [sigma1Shift2]) j) i

/-- Every `IsOrderSigma1` bounded formula in `Language.arithmetic` is equivalent over `ℕ` to a
single existential quantifier over an `IsOrderDelta0` matrix. -/
theorem IsOrderSigma1.exists_isOrderDelta0_ex_nat {α : Type*} :
    ∀ {k : ℕ} {φ : Language.arithmetic.BoundedFormula α k}, φ.IsOrderSigma1 →
      ∃ δ : Language.arithmetic.BoundedFormula α (k + 1), δ.IsOrderDelta0 ∧
        ∀ (v : α → ℕ) (xs : Fin k → ℕ),
          φ.Realize v xs ↔ ∃ w : ℕ, δ.Realize v (Fin.snoc xs w) := by
  intro k φ hφ
  have hrel : ∀ {k} (t : Language.arithmetic.Term (α ⊕ Fin k)) (v : α → ℕ) (xs : Fin k → ℕ) (w : ℕ),
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs w)) =
        t.realize (Sum.elim v xs) := fun t v xs w ↦ by
    rw [Term.realize_relabel]
    exact congrArg (Term.realize · t) (funext fun | .inl _ => rfl | .inr _ => by simp)
  induction hφ with
  | @of_isOrderDelta0 k φ h0 =>
    refine ⟨φ.substBound (fun i : Fin k ↦ &(Fin.castSucc i)), h0.substBound _, fun v xs ↦ ?_⟩
    simp only [realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc]; exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | @inf k φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, h₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, h₂⟩ := ih₂
    let σ (t : Language.arithmetic.Term (α ⊕ Fin (k + 3))) :
        Fin (k + 1) → Language.arithmetic.Term (α ⊕ Fin (k + 3)) :=
      Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) t
    refine ⟨BoundedFormula.bdExLe (&(Fin.last k)) (BoundedFormula.bdExLe
      (&(Fin.castSucc (Fin.last k))) (Δ₁.substBound (σ (&(Fin.castSucc (Fin.last (k + 1))))) ⊓
        Δ₂.substBound (σ (&(Fin.last (k + 2)))))),
      IsOrderDelta0.bdExLe _ (IsOrderDelta0.bdExLe _ ((hΔ₁.substBound _).inf (hΔ₂.substBound _))),
      fun v xs ↦ ?_⟩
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
    exact ⟨Δ₁ ⊔ Δ₂, hΔ₁.sup hΔ₂,
      fun v xs ↦ by simp only [BoundedFormula.realize_sup, h₁, h₂, exists_or]⟩
  | @bdAllLe k t φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    refine ⟨BoundedFormula.bdAllLe (t.relabel (Sum.map id Fin.castSucc))
      (BoundedFormula.bdExLe (&(Fin.castSucc (Fin.last k))) (Δ.substBound (sigma1Shift2 k))),
      IsOrderDelta0.bdAllLe _ (IsOrderDelta0.bdExLe _ (hΔ.substBound _)), fun v xs ↦ ?_⟩
    simp only [realize_bdAllLe, realize_bdExLe, realize_substBound, hrel t v xs,
      realize_sigma1Shift2, h, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last]; exact nat_forall_le_exists_iff _
  | @bdExLe k t φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    let σ : Fin (k + 2) → Language.arithmetic.Term (α ⊕ Fin (k + 2)) :=
      Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc i)))
        (&(Fin.last (k + 1)))) (&(Fin.castSucc (Fin.last k)))
    refine ⟨BoundedFormula.bdExLe (t.relabel (Sum.map id Fin.castSucc)) (Δ.substBound σ),
      IsOrderDelta0.bdExLe _ (hΔ.substBound _), fun v xs ↦ ?_⟩
    have hσ : ∀ w x : ℕ, (fun i ↦ (σ i).realize (Sum.elim v (Fin.snoc (Fin.snoc xs w) x))) =
        Fin.snoc (Fin.snoc xs x) w := fun w x ↦ funext fun i ↦
      Fin.lastCases (by simp [σ]) (fun j ↦ Fin.lastCases (by simp [σ]) (fun _ ↦ by simp [σ]) j) i
    simp only [realize_bdExLe, realize_substBound, hrel t v xs, hσ, h]
    exact ⟨fun ⟨x, hx, w, hw⟩ ↦ ⟨w, x, hx, hw⟩, fun ⟨w, x, hx, hw⟩ ↦ ⟨x, hx, w, hw⟩⟩
  | @ex k φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    refine ⟨BoundedFormula.bdExLe (&(Fin.last k))
      (BoundedFormula.bdExLe (&(Fin.castSucc (Fin.last k))) (Δ.substBound (sigma1Shift2 k))),
      IsOrderDelta0.bdExLe _ (IsOrderDelta0.bdExLe _ (hΔ.substBound _)), fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_ex, realize_bdExLe, realize_substBound, realize_sigma1Shift2,
      h, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨fun ⟨x, y, hxy⟩ ↦ ⟨max x y, x, le_max_left _ _, y, le_max_right _ _, hxy⟩,
      fun ⟨_, x, _, y, _, hxy⟩ ↦ ⟨x, y, hxy⟩⟩

end Language.BoundedFormula

namespace StrictArithmetic

open Language Language.Structure BoundedFormula

private lemma fin_snoc_default1 {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma realize_one_funMap {M α : Type*}
    [Language.strictArithmetic.Structure M] (v : α → M) :
    (1 : Language.strictArithmetic.Term α).realize v = funMap oneFunc ![] := by
  rw [one_def, Constants.term, Term.realize_func]
  exact congrArg (funMap oneFunc) (Subsingleton.elim _ _)

private lemma realize_add_funMap {M α : Type*} [Language.strictArithmetic.Structure M]
    (t₁ t₂ : Language.strictArithmetic.Term α) (v : α → M) :
    (t₁ + t₂).realize v = funMap addFunc ![t₁.realize v, t₂.realize v] := by
  rw [add_def, Functions.apply₂, Term.realize_func]
  exact congrArg (funMap addFunc) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_mul_funMap {M α : Type*} [Language.strictArithmetic.Structure M]
    (t₁ t₂ : Language.strictArithmetic.Term α) (v : α → M) :
    (t₁ * t₂).realize v = funMap mulFunc ![t₁.realize v, t₂.realize v] := by
  rw [mul_def, Functions.apply₂, Term.realize_func]
  exact congrArg (funMap mulFunc) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_bdLt_strict {M : Type*} [Language.strictArithmetic.Structure M]
    {k : ℕ} (t₁ t₂ : Language.strictArithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (t₁.bdLt t₂).Realize Empty.elim xs ↔
      RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  let _ : LT M := Language.ltOfStructure Language.strictArithmetic M
  have _ : Language.strictArithmetic.StrictOrderedStructure M :=
    Language.strictOrderedStructure_ltOfStructure Language.strictArithmetic M
  rw [Term.realize_bdLt]; rfl

private lemma realize_bdLe_strict {M : Type*} [Language.strictArithmetic.Structure M]
    {k : ℕ} (t₁ t₂ : Language.strictArithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (t₁.bdLe t₂).Realize Empty.elim xs ↔
      RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] ∨
      t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) := by
  rw [Term.bdLe_def, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_bdLt_strict]

/-- Every `Primrec` function has a single-existential `IsOrderDelta0` graph over `ℕ`. -/
theorem exists_isOrderDelta0_ex_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ δ : Language.arithmetic.BoundedFormula Empty 3, δ.IsOrderDelta0 ∧
      ∀ x y : ℕ, f x = y ↔ ∃ w : ℕ, δ.Realize Empty.elim ![x, y, w] := by
  obtain ⟨φ, hφ_s1, hφ_nat⟩ := Arithmetic.exists_isOrderSigma1_graph_of_primrec hf
  obtain ⟨δ, hδ, hδ_nat⟩ := hφ_s1.exists_isOrderDelta0_ex_nat; refine ⟨δ, hδ, fun x y ↦ ?_⟩
  have h := hδ_nat Empty.elim ![x, y]; simp only [fin_snoc_pair] at h; rw [← hφ_nat x y, h]

/-- Every `REPred` predicate has a single-existential `IsOrderDelta0` presentation over `ℕ`. -/
theorem exists_isOrderDelta0_ex_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    ∃ δ : Language.arithmetic.BoundedFormula Empty 2, δ.IsOrderDelta0 ∧
      ∀ n : ℕ, P n ↔ ∃ w : ℕ, δ.Realize Empty.elim ![n, w] := by
  obtain ⟨φ, hφ_s1, hφ_nat⟩ := Arithmetic.exists_isOrderSigma1_of_rePred hP
  obtain ⟨δ, hδ, hδ_nat⟩ := hφ_s1.exists_isOrderDelta0_ex_nat; refine ⟨δ, hδ, fun n ↦ ?_⟩
  have h := hδ_nat Empty.elim ![n]; simp only [fin_snoc_single] at h; rw [← hφ_nat n, h]

/-- Every `PrimrecPred` predicate has a single-existential `IsOrderDelta0` presentation over `ℕ`. -/
theorem exists_isOrderDelta0_ex_of_primrecPred {P : ℕ → Prop} (hP : PrimrecPred P) :
    ∃ δ : Language.arithmetic.BoundedFormula Empty 2, δ.IsOrderDelta0 ∧
      ∀ n : ℕ, P n ↔ ∃ w : ℕ, δ.Realize Empty.elim ![n, w] :=
  exists_isOrderDelta0_ex_of_rePred hP.computablePred.to_re

/-- Every binary `REPred` relation has a single-existential `IsOrderDelta0` presentation over `ℕ`.
-/
theorem exists_isOrderDelta0_ex_of_rePred₂ {R : ℕ → ℕ → Prop}
    (hR : REPred fun p : ℕ × ℕ ↦ R p.1 p.2) :
    ∃ δ : Language.arithmetic.BoundedFormula Empty 3, δ.IsOrderDelta0 ∧
      ∀ a b : ℕ, R a b ↔ ∃ w : ℕ, δ.Realize Empty.elim ![a, b, w] := by
  have hRu : REPred fun n : ℕ ↦ R n.unpair.1 n.unpair.2 :=
    Partrec.comp (f := fun p : ℕ × ℕ ↦ Part.assert (R p.1 p.2) fun _ ↦ Part.some ())
      hR Primrec.unpair.to_comp
  obtain ⟨φ, hφ_s1, hφ_nat⟩ := Arithmetic.exists_isOrderSigma1_of_rePred hRu
  let ψ : Language.arithmetic.BoundedFormula Empty 2 :=
    ∃' (Arithmetic.pairFormula.substBound ![&0, &1, &2] ⊓ φ.substBound ![&2])
  have hψ_s1 : ψ.IsOrderSigma1 :=
    ((Arithmetic.isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf (hφ_s1.substBound _)).ex
  obtain ⟨δ, hδ, hδ_nat⟩ := hψ_s1.exists_isOrderDelta0_ex_nat; refine ⟨δ, hδ, fun a b ↦ ?_⟩
  have h := hδ_nat Empty.elim ![a, b]; simp only [fin_snoc_pair] at h; rw [← h]
  simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_substBound]
  have hsub : ∀ p : ℕ,
      (Arithmetic.pairFormula.Realize Empty.elim (fun i ↦ (![(&0 : Language.arithmetic.Term
          (Empty ⊕ Fin 3)), &1, &2] i).realize (Sum.elim Empty.elim (Fin.snoc ![a, b] p))) ∧
        φ.Realize Empty.elim (fun i ↦ (![(&2 : Language.arithmetic.Term
          (Empty ⊕ Fin 3))] i).realize (Sum.elim Empty.elim (Fin.snoc ![a, b] p)))) ↔
      Nat.pair a b = p ∧ R p.unpair.1 p.unpair.2 := fun p ↦ by
    rw [show (fun i : Fin 3 ↦ (![(&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)), &1, &2]
        i).realize (Sum.elim Empty.elim (Fin.snoc ![a, b] p))) = ![a, b, p] by
        ext i; fin_cases i <;> rfl,
      show (fun i : Fin 1 ↦ (![(&2 : Language.arithmetic.Term (Empty ⊕ Fin 3))] i).realize
        (Sum.elim Empty.elim (Fin.snoc ![a, b] p))) = ![p] by ext i; fin_cases i; rfl,
      Arithmetic.realize_pairFormula_iff, hφ_nat]
  simp_rw [hsub]
  exact ⟨fun h ↦ ⟨Nat.pair a b, rfl, by simpa only [Nat.unpair_pair] using h⟩,
    fun ⟨_, rfl, hp⟩ ↦ by simpa only [Nat.unpair_pair] using hp⟩

/-- Strict-arithmetic translation of Gödel's $\Delta_0$ $\beta$-function formula. -/
@[expose]
def arithToStrictBetaFormula : Language.strictArithmetic.BoundedFormula Empty 3 :=
  arithToStrictBoundedFormula Arithmetic.betaFormula

/-- Definitional equation unfolding `arithToStrictBetaFormula`. -/
theorem arithToStrictBetaFormula_def :
    arithToStrictBetaFormula = arithToStrictBoundedFormula Arithmetic.betaFormula := rfl

/-- Exactness of `arithToStrictBetaFormula` at standard numerals in every `M ⊨ robinsonQLt`. -/
@[simp]
theorem realize_arithToStrictBetaFormula_evalNumeral_iff {M : Type*}
    [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (c i r : ℕ) :
    arithToStrictBetaFormula.Realize Empty.elim
        ![evalNumeral M c, evalNumeral M i, evalNumeral M r] ↔ Nat.beta c i = r := by
  rw [arithToStrictBetaFormula_def,
    show ![evalNumeral M c, evalNumeral M i, evalNumeral M r] =
      fun j : Fin 3 ↦ evalNumeral M (![c, i, r] j) by ext j; fin_cases j <;> rfl,
    realize_arithToStrict_isOrderDelta0_evalNumeral_iff Arithmetic.isOrderDelta0_betaFormula,
    Arithmetic.realize_betaFormula_iff]

/-! ### Rosser-Guarded Functional and Strong Representability in `robinsonQLt` -/

private def rosserBoundBody (δ : Language.arithmetic.BoundedFormula Empty 3) :
    Language.strictArithmetic.BoundedFormula Empty 3 :=
  ((&1 : Language.strictArithmetic.Term _).bdLe &2) ⊓
    ∃' (((&3 : Language.strictArithmetic.Term _).bdLe &2) ⊓
      (arithToStrictBoundedFormula δ).substBound ![&0, &1, &3])

/-- Rosser-guarded bounded formula associated to a ternary `Language.arithmetic`-formula `δ`. -/
def rosserGraphFormula (δ : Language.arithmetic.BoundedFormula Empty 3) :
    Language.strictArithmetic.BoundedFormula Empty 2 :=
  ∃' (rosserBoundBody δ ⊓
    (∀' ((&3 : Language.strictArithmetic.Term _).bdLt &2 ⟹
      ∀' ((&4 : Language.strictArithmetic.Term _).bdLe &3 ⟹
        ∼((rosserBoundBody δ).substBound ![&0, &4, &3])))) ⊓
    (∀' ((&3 : Language.strictArithmetic.Term _).bdLe &2 ⟹
      ((rosserBoundBody δ).substBound ![&0, &3, &2] ⟹ (&3 =' &1)))))

private lemma realize_subst1 {M : Type*} [Language.strictArithmetic.Structure M] {k : ℕ}
    (φ : Language.strictArithmetic.BoundedFormula Empty 1)
    (t₀ : Language.strictArithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl))

private lemma realize_subst2 {M : Type*} [Language.strictArithmetic.Structure M] {k : ℕ}
    (φ : Language.strictArithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.strictArithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_subst3 {M : Type*} [Language.strictArithmetic.Structure M] {k : ℕ}
    (φ : Language.strictArithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.strictArithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_rosserBoundBody {M : Type*} [Language.strictArithmetic.Structure M]
    (δ : Language.arithmetic.BoundedFormula Empty 3) (a b v : M) :
    (rosserBoundBody δ).Realize Empty.elim ![a, b, v] ↔
      (RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![b, v] ∨ b = v) ∧
      ∃ w : M, (RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![w, v] ∨ w = v) ∧
        (arithToStrictBoundedFormula δ).Realize Empty.elim ![a, b, w] := by
  rw [rosserBoundBody, BoundedFormula.realize_inf, realize_bdLe_strict, BoundedFormula.realize_ex]
  refine and_congr Iff.rfl (exists_congr fun w ↦ ?_)
  rw [fin_snoc_triple, BoundedFormula.realize_inf, realize_bdLe_strict, realize_subst3]; rfl

private lemma realize_rosserGraphFormula_iff {M : Type*} [Language.strictArithmetic.Structure M]
    (δ : Language.arithmetic.BoundedFormula Empty 3) (a b : M) :
    (rosserGraphFormula δ).Realize Empty.elim ![a, b] ↔
      ∃ v : M, (rosserBoundBody δ).Realize Empty.elim ![a, b, v] ∧
        (∀ v' : M, RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![v', v] →
          ∀ b' : M, (RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![b', v'] ∨ b' = v') →
            ¬ (rosserBoundBody δ).Realize Empty.elim ![a, b', v']) ∧
        (∀ b' : M, (RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![b', v] ∨ b' = v) →
          (rosserBoundBody δ).Realize Empty.elim ![a, b', v] → b' = b) := by
  rw [rosserGraphFormula, BoundedFormula.realize_ex]
  refine exists_congr fun v ↦ ?_
  simp only [fin_snoc_pair, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_bdLt_strict, realize_bdLe_strict,
    BoundedFormula.realize_not, realize_subst3, BoundedFormula.realize_bdEqual,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, and_assoc]; rfl

/-- Unconditional single-valuedness of `rosserGraphFormula δ` across every `M ⊨ robinsonQLt`. -/
theorem rosserGraphFormula_unique {M : Type*} [Language.strictArithmetic.Structure M]
    [M ⊨ robinsonQLt] (δ : Language.arithmetic.BoundedFormula Empty 3) (a y₁ y₂ : M)
    (h₁ : (rosserGraphFormula δ).Realize Empty.elim ![a, y₁])
    (h₂ : (rosserGraphFormula δ).Realize Empty.elim ![a, y₂]) : y₁ = y₂ := by
  obtain ⟨v₁, hB₁, hmin₁, huniq₁⟩ := (realize_rosserGraphFormula_iff δ a y₁).mp h₁
  obtain ⟨v₂, hB₂, hmin₂, _⟩ := (realize_rosserGraphFormula_iff δ a y₂).mp h₂
  rcases relMap_lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact False.elim (hmin₂ v₁ hlt y₁ ((realize_rosserBoundBody δ a y₁ v₁).mp hB₁).1 hB₁)
  · exact (huniq₁ y₂ ((realize_rosserBoundBody δ a y₂ v₁).mp hB₂).1 hB₂).symm
  · exact False.elim (hmin₁ v₂ hgt y₂ ((realize_rosserBoundBody δ a y₂ v₂).mp hB₂).1 hB₂)

/-- Exact evaluation of `rosserGraphFormula δ` at standard numerals `a, b₀ : ℕ` across every model
`M ⊨ robinsonQLt`. -/
theorem realize_rosserGraphFormula_evalNumeral_iff {M : Type*}
    [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt]
    {δ : Language.arithmetic.BoundedFormula Empty 3} (hδ : δ.IsOrderDelta0)
    {a b₀ : ℕ} (hex : ∃ w₀ : ℕ, δ.Realize Empty.elim ![a, b₀, w₀])
    (huniq : ∀ x w : ℕ, δ.Realize Empty.elim ![a, x, w] → x = b₀) (y : M) :
    (rosserGraphFormula δ).Realize Empty.elim ![evalNumeral M a, y] ↔ y = evalNumeral M b₀ := by
  classical
  have hMain : (rosserGraphFormula δ).Realize Empty.elim ![evalNumeral M a, evalNumeral M b₀] := by
    obtain ⟨w₀, hw₀⟩ := hex
    let Q (v : ℕ) : Prop := ∃ b ≤ v, ∃ w ≤ v, δ.Realize Empty.elim ![a, b, w]
    have hQ : ∃ v : ℕ, Q v := ⟨max b₀ w₀, b₀, le_max_left _ _, w₀, le_max_right _ _, hw₀⟩
    let vmin := Nat.find hQ; obtain ⟨b₁, hb₁_le, w₁, hw₁_le, hw₁⟩ := Nat.find_spec hQ
    have hb₁_eq : b₁ = b₀ := huniq b₁ w₁ hw₁; subst b₁
    have hδ_eval : ∀ x w : ℕ, (arithToStrictBoundedFormula δ).Realize Empty.elim
        ![evalNumeral M a, evalNumeral M x, evalNumeral M w] ↔ δ.Realize Empty.elim ![a, x, w] :=
      fun x w ↦ by
        rw [show ![evalNumeral M a, evalNumeral M x, evalNumeral M w] =
            fun i : Fin 3 ↦ evalNumeral M (![a, x, w] i) by ext i; fin_cases i <;> rfl]
        exact realize_arithToStrict_isOrderDelta0_evalNumeral_iff hδ ![a, x, w]
    have hB_eval : ∀ x v : ℕ, (rosserBoundBody δ).Realize Empty.elim
        ![evalNumeral M a, evalNumeral M x, evalNumeral M v] ↔
        x ≤ v ∧ ∃ w ≤ v, δ.Realize Empty.elim ![a, x, w] := fun x v ↦ by
      rw [realize_rosserBoundBody, evalNumeral_le_evalNumeral_iff]
      refine and_congr Iff.rfl ⟨fun ⟨w, hw_le, hw_δ⟩ ↦ ?_, fun ⟨w, hw_le, hw_δ⟩ ↦ ?_⟩
      · obtain ⟨k, hk_le, rfl⟩ := (relMap_le_evalNumeral_iff w v).mp hw_le
        exact ⟨k, hk_le, (hδ_eval x k).mp hw_δ⟩
      · exact ⟨evalNumeral M w, (evalNumeral_le_evalNumeral_iff w v).mpr hw_le,
          (hδ_eval x w).mpr hw_δ⟩
    rw [realize_rosserGraphFormula_iff]
    refine ⟨evalNumeral M vmin, (hB_eval b₀ vmin).mpr ⟨hb₁_le, w₁, hw₁_le, hw₁⟩,
      fun v' hv' b' hb' hB' ↦ ?_, fun b' hb' hB' ↦ ?_⟩
    · obtain ⟨k, hk, rfl⟩ := (relMap_lt_evalNumeral_iff v' vmin).mp hv'
      obtain ⟨b'', hb'', rfl⟩ := (relMap_le_evalNumeral_iff b' k).mp hb'
      obtain ⟨_, w'', hw'', hδ''⟩ := (hB_eval b'' k).mp hB'
      exact Nat.find_min hQ hk ⟨b'', hb'', w'', hw'', hδ''⟩
    · obtain ⟨b'', hb'', rfl⟩ := (relMap_le_evalNumeral_iff b' vmin).mp hb'
      obtain ⟨_, w'', hw'', hδ''⟩ := (hB_eval b'' vmin).mp hB'
      exact congrArg (evalNumeral M) (huniq b'' w'' hδ'')
  exact ⟨fun hy ↦ rosserGraphFormula_unique δ (evalNumeral M a) y (evalNumeral M b₀) hy hMain,
    fun hy ↦ hy ▸ hMain⟩

/-- Named Rosser-guarded graph formula for a binary `REPred` relation `P : ℕ → ℕ → Prop`,
with universe-polymorphic representability and single-valuedness across every `M ⊨ robinsonQLt`. -/
noncomputable def rePred₂GraphFormula {P : ℕ → ℕ → Prop}
    (hP : REPred fun p : ℕ × ℕ ↦ P p.1 p.2) : Language.strictArithmetic.BoundedFormula Empty 2 :=
  rosserGraphFormula (exists_isOrderDelta0_ex_of_rePred₂ hP).choose

/-- Unconditional single-valuedness of `rePred₂GraphFormula hP` in every model `M ⊨ robinsonQLt`.
-/
theorem rePred₂GraphFormula_unique {P : ℕ → ℕ → Prop}
    (hP : REPred fun p : ℕ × ℕ ↦ P p.1 p.2) {M : Type*}
    [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (a y₁ y₂ : M)
    (h₁ : (rePred₂GraphFormula hP).Realize Empty.elim ![a, y₁])
    (h₂ : (rePred₂GraphFormula hP).Realize Empty.elim ![a, y₂]) : y₁ = y₂ :=
  rosserGraphFormula_unique _ a y₁ y₂ h₁ h₂

/-- Exact evaluation of `rePred₂GraphFormula hP` at standard numerals `a, b₀ : ℕ` across every
model `M ⊨ robinsonQLt` whenever `P` is single-valued and `P a b₀` holds. -/
theorem realize_rePred₂GraphFormula_evalNumeral_iff {P : ℕ → ℕ → Prop}
    (hP : REPred fun p : ℕ × ℕ ↦ P p.1 p.2)
    (huniq : ∀ a b₁ b₂ : ℕ, P a b₁ → P a b₂ → b₁ = b₂) {a b₀ : ℕ} (hab₀ : P a b₀)
    {M : Type*} [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (y : M) :
    (rePred₂GraphFormula hP).Realize Empty.elim ![evalNumeral M a, y] ↔ y = evalNumeral M b₀ :=
  realize_rosserGraphFormula_evalNumeral_iff
    (exists_isOrderDelta0_ex_of_rePred₂ hP).choose_spec.1
    (((exists_isOrderDelta0_ex_of_rePred₂ hP).choose_spec.2 a b₀).mp hab₀)
    (fun x w hxw ↦ huniq a x b₀
      (((exists_isOrderDelta0_ex_of_rePred₂ hP).choose_spec.2 a x).mpr ⟨w, hxw⟩) hab₀) y

private noncomputable def computableFuncGraphFormula {f : ℕ → ℕ} (hf : Computable f) :
    Language.strictArithmetic.BoundedFormula Empty 2 :=
  rePred₂GraphFormula (P := fun a b ↦ f a = b)
    (Computable.computablePred
      (Primrec.eq.decide.to_comp.comp (hf.comp Computable.fst) Computable.snd)).to_re

private lemma realize_computableFuncGraphFormula {f : ℕ → ℕ} (hf : Computable f)
    {M : Type*} [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (n : ℕ) (y : M) :
    (computableFuncGraphFormula hf).Realize Empty.elim ![evalNumeral M n, y] ↔
      y = evalNumeral M (f n) :=
  realize_rePred₂GraphFormula_evalNumeral_iff (P := fun a b ↦ f a = b) _
    (fun _ _ _ (h₁ : f _ = _) (h₂ : f _ = _) ↦ h₁.symm.trans h₂) rfl y

private def strongRep₁Indicator (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  cond (decide (P n)) 1 0

private lemma computable_strongRep₁Indicator {P : ℕ → Prop} (hP : ComputablePred P) :
    @Computable _ _ _ _ (@strongRep₁Indicator P hP.choose) := by
  let _ : DecidablePred P := hP.choose
  change Computable fun n ↦ cond (decide (P n)) 1 0
  exact Computable.cond hP.decide (Computable.const 1) (Computable.const 0)

/-- Named unary strong-representability formula in `robinsonQLt` for a computable predicate `P`. -/
noncomputable def strongRep₁Formula {P : ℕ → Prop} (hP : ComputablePred P) :
    Language.strictArithmetic.BoundedFormula Empty 1 :=
  (computableFuncGraphFormula (computable_strongRep₁Indicator hP)).substBound ![&0, 1]

/-- Universe-polymorphic evaluation of `strongRep₁Formula hP` across every `M ⊨ robinsonQLt`. -/
@[simp]
theorem realize_strongRep₁Formula_evalNumeral_iff {P : ℕ → Prop} (hP : ComputablePred P)
    {M : Type*} [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (n : ℕ) :
    (strongRep₁Formula hP).Realize Empty.elim ![evalNumeral M n] ↔ P n := by
  let _ : DecidablePred P := hP.choose
  rw [strongRep₁Formula, realize_subst2]
  change (computableFuncGraphFormula (computable_strongRep₁Indicator hP)).Realize Empty.elim
    ![evalNumeral M n, (1 : Language.strictArithmetic.Term _).realize _] ↔ _
  rw [realize_one_funMap, ← evalNumeral_one M, realize_computableFuncGraphFormula,
    evalNumeral_eq_iff]
  by_cases h : P n <;> simp [strongRep₁Indicator, h]

universe w

/-- **Rosser-Guarded Functional Representability from a $\Delta_0$ Graph**. -/
theorem exists_functional_rep_of_isOrderDelta0_graph {f : ℕ → ℕ}
    {δ : Language.arithmetic.BoundedFormula Empty 3} (hδ : δ.IsOrderDelta0)
    (hex : ∀ a : ℕ, ∃ w : ℕ, δ.Realize Empty.elim ![a, f a, w])
    (huniq : ∀ a x w : ℕ, δ.Realize Empty.elim ![a, x, w] → x = f a) :
    ∃ σ : Language.strictArithmetic.BoundedFormula Empty 2,
      (∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (a y₁ y₂ : M),
        σ.Realize Empty.elim ![a, y₁] → σ.Realize Empty.elim ![a, y₂] → y₁ = y₂) ∧
      (∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (a : ℕ) (x : M),
        σ.Realize Empty.elim ![evalNumeral M a, x] ↔ x = evalNumeral M (f a)) :=
  ⟨rosserGraphFormula δ, fun _ _ _ a y₁ y₂ ↦ rosserGraphFormula_unique δ a y₁ y₂,
    fun _ _ _ a x ↦ realize_rosserGraphFormula_evalNumeral_iff hδ (hex a) (huniq a) x⟩

/-- **Partial C.E. Single-Valued Rosser Guard Theorem**. -/
theorem exists_functional_rep_of_rePred_partial {P : ℕ → ℕ → Prop}
    (hP : REPred fun p : ℕ × ℕ ↦ P p.1 p.2)
    (huniq : ∀ a b₁ b₂ : ℕ, P a b₁ → P a b₂ → b₁ = b₂) :
    ∃ θ : Language.strictArithmetic.BoundedFormula Empty 2,
      (∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (a y₁ y₂ : M),
        θ.Realize Empty.elim ![a, y₁] → θ.Realize Empty.elim ![a, y₂] → y₁ = y₂) ∧
      (∀ (a b₀ : ℕ), P a b₀ →
        ∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (y : M),
          θ.Realize Empty.elim ![evalNumeral M a, y] ↔ y = evalNumeral M b₀) :=
  ⟨rePred₂GraphFormula hP, fun _ _ _ a y₁ y₂ ↦ rePred₂GraphFormula_unique hP a y₁ y₂,
    fun _ _ hab₀ _ _ _ y ↦ realize_rePred₂GraphFormula_evalNumeral_iff hP huniq hab₀ y⟩

/-- **Unary Functional Representability in `robinsonQLt`**. -/
theorem exists_functional_rep_robinsonQLt_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ φ : Language.strictArithmetic.BoundedFormula Empty 2,
      ∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (n : ℕ) (y : M),
        φ.Realize Empty.elim ![evalNumeral M n, y] ↔ y = evalNumeral M (f n) :=
  ⟨computableFuncGraphFormula hf, fun _ _ _ n y ↦ realize_computableFuncGraphFormula hf n y⟩

/-- **Strong Functional Representability of `Primrec` in `robinsonQLt`**. -/
theorem exists_strong_rep_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ φ : Language.strictArithmetic.BoundedFormula Empty 2,
      ∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (n : ℕ) (y : M),
        φ.Realize Empty.elim ![evalNumeral M n, y] ↔ y = evalNumeral M (f n) :=
  exists_functional_rep_robinsonQLt_of_computable hf.to_comp

/-- **Unary Strong Representability in `robinsonQLt`** (`ComputablePred P`). -/
theorem exists_strong_rep_robinsonQLt_of_computablePred {P : ℕ → Prop} (hP : ComputablePred P) :
    ∃ φ : Language.strictArithmetic.BoundedFormula Empty 1,
      ∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (n : ℕ),
        φ.Realize Empty.elim ![evalNumeral M n] ↔ P n :=
  ⟨strongRep₁Formula hP, fun _ _ _ n ↦ realize_strongRep₁Formula_evalNumeral_iff hP n⟩

private lemma realize_arithToStrict_pairFormula_evalNumeral {M : Type*}
    [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (a b : ℕ) (p : M) :
    (arithToStrictBoundedFormula Arithmetic.pairFormula).Realize Empty.elim
        ![evalNumeral M a, evalNumeral M b, p] ↔ p = evalNumeral M (Nat.pair a b) := by
  have hlt : (RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![evalNumeral M a, evalNumeral M b] ∨ evalNumeral M a = evalNumeral M b) ∧
      ¬ (RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![evalNumeral M b, evalNumeral M a] ∨ evalNumeral M b = evalNumeral M a) ↔ a < b := by
    rw [evalNumeral_le_evalNumeral_iff, evalNumeral_le_evalNumeral_iff]; omega
  have hle : (RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![evalNumeral M b, evalNumeral M a] ∨ evalNumeral M b = evalNumeral M a) ↔ b ≤ a :=
    evalNumeral_le_evalNumeral_iff b a
  rw [Arithmetic.pairFormula_def]
  simp only [arithToStrictBoundedFormula_sup, arithToStrictBoundedFormula_inf,
    arithToStrictBoundedFormula_not, arithToStrictBoundedFormula_le,
    arithToStrictBoundedFormula_equal, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_bdLe_strict, BoundedFormula.realize_bdEqual, Term.lt,
    Function.comp_apply, arithToStrictTerm_var, arithToStrictTerm_add, arithToStrictTerm_mul,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, realize_add_funMap, realize_mul_funMap]
  rw [hlt, hle, evalNumeral_mul, evalNumeral_add, evalNumeral_mul, evalNumeral_add,
    evalNumeral_add, Nat.pair]
  split_ifs with h
  · exact ⟨fun h1 ↦ h1.elim And.right fun ⟨hle', _⟩ ↦ absurd hle' (Nat.not_le_of_lt h),
      fun hp ↦ Or.inl ⟨h, hp⟩⟩
  · exact ⟨fun h1 ↦ h1.elim (fun ⟨hlt', _⟩ ↦ (h hlt').elim) And.right,
      fun hp ↦ Or.inr ⟨Nat.le_of_not_lt h, hp⟩⟩

/-- Named binary strong-representability formula in `robinsonQLt` for `P : ℕ × ℕ → Prop`. -/
noncomputable def strongRep₂Formula {P : ℕ × ℕ → Prop} (hP : ComputablePred P) :
    Language.strictArithmetic.BoundedFormula Empty 2 :=
  let _ : DecidablePred P := hP.choose
  ∃' (arithToStrictBoundedFormula Arithmetic.pairFormula ⊓
    (strongRep₁Formula
      (Computable.computablePred (hP.decide.comp Primrec.unpair.to_comp))).substBound ![&2])

/-- Universe-polymorphic evaluation of `strongRep₂Formula hP` across every `M ⊨ robinsonQLt`. -/
@[simp]
theorem realize_strongRep₂Formula_evalNumeral_iff {P : ℕ × ℕ → Prop} (hP : ComputablePred P)
    {M : Type*} [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (m n : ℕ) :
    (strongRep₂Formula hP).Realize Empty.elim ![evalNumeral M m, evalNumeral M n] ↔ P (m, n) := by
  let _ : DecidablePred P := hP.choose
  rw [strongRep₂Formula]
  simp only [BoundedFormula.realize_ex, fin_snoc_pair, BoundedFormula.realize_inf,
    realize_arithToStrict_pairFormula_evalNumeral, realize_subst1, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]
  exact ⟨by rintro ⟨_, rfl, hp⟩; simpa only [Nat.unpair_pair] using
      (realize_strongRep₁Formula_evalNumeral_iff _ (Nat.pair m n)).mp hp,
    fun hmn ↦ ⟨_, rfl, (realize_strongRep₁Formula_evalNumeral_iff _ (Nat.pair m n)).mpr
      (by simpa only [Nat.unpair_pair])⟩⟩

/-- **Binary Strong Representability in `robinsonQLt`** (`ComputablePred` on `ℕ × ℕ`). -/
theorem exists_strong_rep₂_robinsonQLt_of_computablePred {P : ℕ × ℕ → Prop}
    (hP : ComputablePred P) :
    ∃ φ : Language.strictArithmetic.BoundedFormula Empty 2,
      ∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (m n : ℕ),
        φ.Realize Empty.elim ![evalNumeral M m, evalNumeral M n] ↔ P (m, n) :=
  ⟨strongRep₂Formula hP, fun _ _ _ m n ↦ realize_strongRep₂Formula_evalNumeral_iff hP m n⟩

/-- **Binary Functional Representability in `robinsonQLt`**. -/
theorem exists_functional_rep₂_robinsonQLt_of_computable₂ {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ φ : Language.strictArithmetic.BoundedFormula Empty 3,
      ∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt]
        (a b : ℕ) (y : M),
        φ.Realize Empty.elim ![evalNumeral M a, evalNumeral M b, y] ↔
          y = evalNumeral M (f a b) := by
  have hcomp : Computable fun p : ℕ ↦ f p.unpair.1 p.unpair.2 :=
    hf.comp (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨ψ, hψ⟩ := exists_functional_rep_robinsonQLt_of_computable.{w} hcomp
  refine ⟨∃' ((arithToStrictBoundedFormula Arithmetic.pairFormula).substBound ![&0, &1, &3] ⊓
    ψ.substBound ![&3, &2]), fun M _ _ a b y ↦ ?_⟩
  simp only [BoundedFormula.realize_ex, fin_snoc_triple, BoundedFormula.realize_inf,
    realize_subst3, realize_subst2, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, realize_arithToStrict_pairFormula_evalNumeral]
  exact ⟨by rintro ⟨_, rfl, h⟩; simpa only [Nat.unpair_pair] using (hψ M (Nat.pair a b) y).mp h,
    fun hy ↦ ⟨_, rfl, (hψ M (Nat.pair a b) y).mpr (by simpa only [Nat.unpair_pair] using hy)⟩⟩

/-- Named ternary strong-representability formula in `robinsonQLt` for `P : (ℕ × ℕ) × ℕ → Prop`.
-/
noncomputable def strongRep₃Formula {P : (ℕ × ℕ) × ℕ → Prop} (hP : ComputablePred P) :
    Language.strictArithmetic.BoundedFormula Empty 3 :=
  let _ : DecidablePred P := hP.choose
  ∃' ((arithToStrictBoundedFormula Arithmetic.pairFormula).substBound ![&0, &1, &3] ⊓
    (strongRep₂Formula (Computable.computablePred
      (hP.decide.comp
        ((Primrec.unpair.to_comp.comp Computable.fst).pair Computable.snd)))).substBound
      ![&3, &2])

/-- Universe-polymorphic evaluation of `strongRep₃Formula hP` across every `M ⊨ robinsonQLt`. -/
@[simp]
theorem realize_strongRep₃Formula_evalNumeral_iff {P : (ℕ × ℕ) × ℕ → Prop} (hP : ComputablePred P)
    {M : Type*} [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (a b c : ℕ) :
    (strongRep₃Formula hP).Realize Empty.elim ![evalNumeral M a, evalNumeral M b, evalNumeral M c] ↔
      P ((a, b), c) := by
  let _ : DecidablePred P := hP.choose
  rw [strongRep₃Formula]
  simp only [BoundedFormula.realize_ex, fin_snoc_triple, BoundedFormula.realize_inf,
    realize_subst3, realize_subst2, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, realize_arithToStrict_pairFormula_evalNumeral]
  exact ⟨by rintro ⟨_, rfl, h⟩; simpa only [Nat.unpair_pair] using
      (realize_strongRep₂Formula_evalNumeral_iff _ (Nat.pair a b) c).mp h,
    fun habc ↦ ⟨_, rfl, (realize_strongRep₂Formula_evalNumeral_iff _ (Nat.pair a b) c).mpr
      (by simpa only [Nat.unpair_pair])⟩⟩

/-- **Ternary Strong Representability in `robinsonQLt`** (`ComputablePred` on `(ℕ × ℕ) × ℕ`). -/
theorem exists_strong_rep₃_robinsonQLt_of_computablePred {P : (ℕ × ℕ) × ℕ → Prop}
    (hP : ComputablePred P) :
    ∃ φ : Language.strictArithmetic.BoundedFormula Empty 3,
      ∀ (M : Type w) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] (a b c : ℕ),
        φ.Realize Empty.elim ![evalNumeral M a, evalNumeral M b, evalNumeral M c] ↔
          P ((a, b), c) :=
  ⟨strongRep₃Formula hP, fun _ _ _ a b c ↦ realize_strongRep₃Formula_evalNumeral_iff hP a b c⟩

/-- **Syntactic Strong Representability in `robinsonQLt`** via `BoundedFormula.substLast`. -/
theorem provable_strong_rep_of_computablePred {P : ℕ → Prop} (hP : ComputablePred P) :
    ∃ φ : Language.strictArithmetic.BoundedFormula Empty 1,
      (∀ n : ℕ, P n → robinsonQLt.Provable (φ.substLast (numeralTerm n))) ∧
      (∀ n : ℕ, ¬ P n → robinsonQLt.Provable (∼(φ.substLast (numeralTerm n)))) := by
  refine ⟨strongRep₁Formula hP, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
    simp only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      BoundedFormula.realize_substLast, fin_snoc_default1, realize_numeralTerm_eq_evalNumeral]
    exact (realize_strongRep₁Formula_evalNumeral_iff hP n).mpr hn
  · rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
    simp only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      BoundedFormula.realize_not, BoundedFormula.realize_substLast, fin_snoc_default1,
      realize_numeralTerm_eq_evalNumeral]
    exact fun hM ↦ hn ((realize_strongRep₁Formula_evalNumeral_iff hP n).mp hM)

end StrictArithmetic

end FirstOrder
