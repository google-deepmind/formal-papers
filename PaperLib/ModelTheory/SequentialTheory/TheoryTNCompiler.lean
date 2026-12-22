module

public import PaperLib.Computability.Halting.Completeness
public import PaperLib.ModelTheory.SequentialTheory.TheoryTN

/-!
# Normal-Form Compiler from $\Sigma_1$ Arithmetic and C.E. Predicates to Pure $\Sigma_1$

Formalizes Visser's pure-$\Sigma_1$ normal form compiler over `Language.tn`: constructive
`IsOrderSigma1` to `IsOrderDelta0` reduction (`orderSigma1ToDelta0`), witness-tower compilation of
`IsOrderDelta0` formulas (`compileOrderDelta0Body`, `compileOrderSigma1`), and computable bracket
axiom families for `IsOrderSigma1` / `REPred` predicates (`tnNumeralFormulaAt`, `pureSigma1Family`).

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder
namespace Arithmetic

open FirstOrder.Language FirstOrder.Language.BoundedFormula

private lemma fin2_eq {α : Type*} (ts : Fin 2 → α) : ts = ![ts 0, ts 1] :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

private lemma listInf_isPureDelta0 {α : Type*} {k : ℕ}
    {fs : List (Language.tn.BoundedFormula α k)} (hfs : ∀ φ ∈ fs, φ.IsPureDelta0) :
    (BoundedFormula.listInf fs).IsPureDelta0 := by
  induction fs with
  | nil => exact isPureDelta0_top
  | cons φ _ ih =>
    exact (hfs φ (List.mem_cons_self ..)).inf (ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem _ hψ))

/-! ### 1. Constructive $\Sigma_1$-to-$\exists\Delta_0$ Reduction -/
section Sigma1ToDelta0

private def arithFormulaSize : ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 1
  | _, .imp φ₁ φ₂ => arithFormulaSize φ₁ + arithFormulaSize φ₂ + 1
  | _, .all φ => arithFormulaSize φ + 1

private def unliftLastTerm? {k : ℕ} :
    Language.arithmetic.Term (Empty ⊕ Fin (k + 1)) →
      Option (Language.arithmetic.Term (Empty ⊕ Fin k))
  | .var (.inl e) => e.elim
  | .var (.inr i) => Fin.lastCases none (fun j ↦ some (.var (.inr j))) i
  | .func (.inl .zero) _ => some (.func zeroFunc default)
  | .func (.inl .one) _ => some (.func oneFunc default)
  | .func (.inl .add) ts => Option.map₂ (fun a b ↦ .func addFunc ![a, b])
      (unliftLastTerm? (ts 0)) (unliftLastTerm? (ts 1))
  | .func (.inl .mul) ts => Option.map₂ (fun a b ↦ .func mulFunc ![a, b])
      (unliftLastTerm? (ts 0)) (unliftLastTerm? (ts 1))
  | .func (.inr f) _ => f.elim

private lemma unliftLastTerm?_relabel_castSucc {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    unliftLastTerm? (t.relabel (Sum.map id Fin.castSucc)) = some t := by
  induction t with
  | var x => rcases x with e | _; exacts [e.elim, (by simp [Term.relabel, unliftLastTerm?])]
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero | one => exact congrArg some (congrArg (Term.func _) (Subsingleton.elim _ _))
      | add | mul => rw [fin2_eq ts]; simp [Term.relabel, unliftLastTerm?, ih]
    · exact f.elim

private lemma relabel_castSucc_of_unliftLastTerm? {k : ℕ}
    {u : Language.arithmetic.Term (Empty ⊕ Fin (k + 1))}
    {t : Language.arithmetic.Term (Empty ⊕ Fin k)} (hu : unliftLastTerm? u = some t) :
    t.relabel (Sum.map id Fin.castSucc) = u := by
  induction u generalizing t with
  | var x =>
    rcases x with e | i; · exact e.elim
    refine Fin.lastCases (fun h ↦ by simp [unliftLastTerm?] at h) (fun j h ↦ ?_) i hu
    simp only [unliftLastTerm?, Fin.lastCases_castSucc, Option.some.injEq] at h; subst h; rfl
  | func f ts ih =>
    rcases f with f | f; · cases f with
      | zero | one =>
        simp only [unliftLastTerm?, Option.some.injEq] at hu; subst hu
        exact congrArg (Term.func _) (Subsingleton.elim _ _)
      | add | mul =>
        simp only [unliftLastTerm?, Option.map₂_eq_some_iff, Option.mem_def] at hu
        rcases hu with ⟨a, b, ha, hb, rfl⟩; rw [fin2_eq ts, Term.relabel]
        exact congrArg (Term.func _) (funext (Fin.forall_fin_two.mpr ⟨ih 0 ha, ih 1 hb⟩))
    · exact f.elim

private def matchLeLast? {k : ℕ} : Language.arithmetic.BoundedFormula Empty (k + 1) →
    Option (Language.arithmetic.Term (Empty ⊕ Fin k))
  | .rel (.inr .le) ts => match ts 0 with
    | .var (.inr i) => if i = Fin.last k then unliftLastTerm? (ts 1) else none
    | _ => none
  | _ => none

private lemma matchLeLast?_le {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    matchLeLast? ((Term.var (Sum.inr (Fin.last k))).le
      (t.relabel (Sum.map id Fin.castSucc))) = some t := by
  change matchLeLast? (BoundedFormula.rel (L := Language.arithmetic) (Sum.inr orderRel.le)
    ![Term.var (Sum.inr (Fin.last k)), t.relabel (Sum.map id Fin.castSucc)]) = some t
  simp [matchLeLast?, unliftLastTerm?_relabel_castSucc]

private lemma eq_le_of_matchLeLast? {k : ℕ} {θ : Language.arithmetic.BoundedFormula Empty (k + 1)}
    {t : Language.arithmetic.Term (Empty ⊕ Fin k)} (h : matchLeLast? θ = some t) :
    θ = (Term.var (Sum.inr (Fin.last k))).le (t.relabel (Sum.map id Fin.castSucc)) := by
  cases θ with
  | rel R ts =>
    rcases R with r | r; · exact r.elim
    cases r; simp only [matchLeLast?] at h
    cases h0 : ts 0 with
    | var x =>
      rcases x with e | i; · exact e.elim
      rw [h0] at h; dsimp only at h; split_ifs at h with hi; subst hi
      exact congrArg (BoundedFormula.rel (L := Language.arithmetic) (Sum.inr orderRel.le))
        (funext (Fin.forall_fin_two.mpr ⟨h0, (relabel_castSucc_of_unliftLastTerm? h).symm⟩))
    | func _ _ => rw [h0] at h; simp at h
  | falsum | equal _ _ | imp _ _ | all _ => simp [matchLeLast?] at h

private def matchBdQuant? {k : ℕ} : Language.arithmetic.BoundedFormula Empty k →
    Option (Bool × Language.arithmetic.Term (Empty ⊕ Fin k) ×
      Language.arithmetic.BoundedFormula Empty (k + 1))
  | .all (.imp bound ψ) => (matchLeLast? bound).map (true, ·, ψ)
  | .imp (.all (.imp (.imp (.imp bound (.imp ψ .falsum)) .falsum) .falsum)) .falsum =>
    (matchLeLast? bound).map (false, ·, ψ)
  | _ => none

private lemma bdExLe_eq_raw {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    bdExLe t ψ = .imp (.all (.imp (.imp (.imp ((Term.var (Sum.inr (Fin.last k))).le
      (t.relabel (Sum.map id Fin.castSucc))) (.imp ψ .falsum)) .falsum) .falsum)) .falsum := by
  rw [bdExLe_def]; rfl

private lemma matchBdQuant?_bdAllLe {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    matchBdQuant? (bdAllLe t ψ) = some (true, t, ψ) := by
  rw [bdAllLe_def, matchBdQuant?, matchLeLast?_le]; rfl

private lemma matchBdQuant?_bdExLe {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    matchBdQuant? (bdExLe t ψ) = some (false, t, ψ) := by
  rw [bdExLe_eq_raw, matchBdQuant?, matchLeLast?_le]; rfl

private lemma eq_bdQuant_of_matchBdQuant? {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}
    {isAll : Bool} {t : Language.arithmetic.Term (Empty ⊕ Fin k)}
    {ψ : Language.arithmetic.BoundedFormula Empty (k + 1)}
    (h : matchBdQuant? φ = some (isAll, t, ψ)) :
    (if isAll then φ = bdAllLe t ψ else φ = bdExLe t ψ) ∧
      arithFormulaSize ψ < arithFormulaSize φ := by
  fun_cases matchBdQuant? φ <;>
    simp only [matchBdQuant?, Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq] at h
  · rcases h with ⟨u, hu, rfl, rfl, rfl⟩
    exact ⟨by simp [bdAllLe_def, eq_le_of_matchLeLast? hu], by simp [arithFormulaSize]; omega⟩
  · rcases h with ⟨u, hu, rfl, rfl, rfl⟩
    exact ⟨by simp [bdExLe_eq_raw, eq_le_of_matchLeLast? hu], by simp [arithFormulaSize]; omega⟩

private lemma matchBdQuant?_imp_of_isOrderDelta0 {k : ℕ}
    {φ₁ φ₂ : Language.arithmetic.BoundedFormula Empty k} (h₁ : φ₁.IsOrderDelta0) :
    matchBdQuant? (φ₁.imp φ₂) = none := by
  by_contra hne; obtain ⟨⟨isAll, _, _⟩, h⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hEq, _⟩ := eq_bdQuant_of_matchBdQuant? h; cases isAll
  · rw [bdExLe_eq_raw] at hEq
    cases (BoundedFormula.imp.inj hEq).1 ▸ h₁ with | of_isAtomic ha => cases ha
  · rw [bdAllLe_def] at hEq; cases hEq

/-- Computable decision procedure recognizing `IsOrderDelta0` formulas in
`Language.arithmetic`. -/
def isOrderDelta0Bool : ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k → Bool
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => true
  | _, .imp φ₁ φ₂ => match _hm : matchBdQuant? (φ₁.imp φ₂) with
    | some (_, _, ψ) => isOrderDelta0Bool ψ
    | none => isOrderDelta0Bool φ₁ && isOrderDelta0Bool φ₂
  | _, .all φ => match _hm : matchBdQuant? (.all φ) with
    | some (_, _, ψ) => isOrderDelta0Bool ψ
    | none => false
termination_by _ φ => arithFormulaSize φ
decreasing_by
  all_goals first
    | exact (eq_bdQuant_of_matchBdQuant? _hm).2
    | (simp only [arithFormulaSize]; omega)

private lemma isOrderDelta0_of_bdQuant {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}
    {isAll : Bool} {t : Language.arithmetic.Term (Empty ⊕ Fin k)}
    {ψ : Language.arithmetic.BoundedFormula Empty (k + 1)}
    (hm : matchBdQuant? φ = some (isAll, t, ψ)) (hψ : ψ.IsOrderDelta0) : φ.IsOrderDelta0 := by
  obtain ⟨hEq, _⟩ := eq_bdQuant_of_matchBdQuant? hm
  cases isAll; exacts [hEq ▸ .bdExLe t hψ, hEq ▸ .bdAllLe t hψ]

private lemma isOrderDelta0_of_isOrderDelta0Bool :
    ∀ {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k),
      isOrderDelta0Bool φ = true → φ.IsOrderDelta0
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, _ => (IsAtomic.equal t₁ t₂).isOrderDelta0
  | _, .rel R ts, _ => (IsAtomic.rel R ts).isOrderDelta0
  | _, .imp φ₁ φ₂, hb => by
    rw [isOrderDelta0Bool.eq_def] at hb; dsimp only at hb
    match hm : matchBdQuant? (φ₁.imp φ₂) with
    | some (_, _, ψ) =>
      rw [hm] at hb; exact isOrderDelta0_of_bdQuant hm (isOrderDelta0_of_isOrderDelta0Bool ψ hb)
    | none =>
      rw [hm, Bool.and_eq_true] at hb
      exact (isOrderDelta0_of_isOrderDelta0Bool φ₁ hb.1).imp
        (isOrderDelta0_of_isOrderDelta0Bool φ₂ hb.2)
  | _, .all body, hb => by
    rw [isOrderDelta0Bool.eq_def] at hb; dsimp only at hb
    match hm : matchBdQuant? (.all body) with
    | some (_, _, ψ) =>
      rw [hm] at hb; exact isOrderDelta0_of_bdQuant hm (isOrderDelta0_of_isOrderDelta0Bool ψ hb)
    | none => rw [hm] at hb; simp at hb
termination_by _ φ => arithFormulaSize φ
decreasing_by
  all_goals first
    | exact (eq_bdQuant_of_matchBdQuant? hm).2
    | (simp only [arithFormulaSize]; omega)

private lemma isOrderDelta0Bool_of_isOrderDelta0 {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsOrderDelta0) :
    isOrderDelta0Bool φ = true := by
  induction hφ with
  | falsum => rw [isOrderDelta0Bool.eq_def]
  | of_isAtomic ha => cases ha <;> (rw [isOrderDelta0Bool.eq_def]; rfl)
  | @imp _ φ₁ φ₂ h₁ _ ih₁ ih₂ =>
    rw [isOrderDelta0Bool.eq_def]; dsimp only
    rw [matchBdQuant?_imp_of_isOrderDelta0 h₁]; simp [ih₁, ih₂]
  | @bdAllLe _ t ψ _ ih =>
    have hm := matchBdQuant?_bdAllLe t ψ; rw [bdAllLe_def] at hm ⊢
    change isOrderDelta0Bool (.all (.imp _ ψ)) = true
    rw [isOrderDelta0Bool.eq_def]; dsimp only; rw [hm]; exact ih
  | @bdExLe _ t ψ _ ih =>
    have hm := matchBdQuant?_bdExLe t ψ; rw [bdExLe_eq_raw] at hm ⊢
    rw [isOrderDelta0Bool.eq_def]; dsimp only; rw [hm]; exact ih

/-- Equivalence between `isOrderDelta0Bool φ = true` and `φ.IsOrderDelta0`. -/
@[simp, grind =]
theorem isOrderDelta0Bool_eq_true_iff {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty k) :
    isOrderDelta0Bool φ = true ↔ φ.IsOrderDelta0 :=
  ⟨isOrderDelta0_of_isOrderDelta0Bool φ, isOrderDelta0Bool_of_isOrderDelta0⟩

private def liftVarTerm {k m : ℕ} (g : Fin k → Fin m)
    (t : Language.arithmetic.Term (Empty ⊕ Fin m)) :
    Fin (k + 1) → Language.arithmetic.Term (Empty ⊕ Fin m) :=
  Fin.snoc (fun i ↦ Term.var (.inr (g i))) t

private def sigma1Shift2 (k : ℕ) : Fin (k + 2) → Language.arithmetic.Term (Empty ⊕ Fin (k + 3)) :=
  Fin.snoc (liftVarTerm (fun i ↦ i.castSucc.castSucc.castSucc)
    (&(Fin.castSucc (Fin.last (k + 1))))) (&(Fin.last (k + 2)))

private lemma realize_sigma1Shift2 {k : ℕ} (xs : Fin k → ℕ) (w a b : ℕ) :
    (fun i ↦ (sigma1Shift2 k i).realize
      (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xs w) a) b))) =
      Fin.snoc (Fin.snoc xs a) b :=
  funext fun i ↦ Fin.lastCases (by simp [sigma1Shift2])
    (fun j ↦ Fin.lastCases (by simp [sigma1Shift2, liftVarTerm])
      (fun _ ↦ by simp [sigma1Shift2, liftVarTerm]) j) i

private def sigma1BdExShift {k : ℕ} (body : Language.arithmetic.BoundedFormula Empty (k + 2)) :
    Language.arithmetic.BoundedFormula Empty (k + 2) :=
  bdExLe (&(Fin.castSucc (Fin.last k))) (body.substBound (sigma1Shift2 k))

private lemma realize_sigma1BdExShift {k : ℕ}
    (body : Language.arithmetic.BoundedFormula Empty (k + 2)) (xs : Fin k → ℕ) (w a : ℕ) :
    (sigma1BdExShift body).Realize Empty.elim (Fin.snoc (Fin.snoc xs w) a) ↔
      ∃ y ≤ w, body.Realize Empty.elim (Fin.snoc (Fin.snoc xs a) y) := by
  simp only [sigma1BdExShift, realize_bdExLe, realize_substBound, realize_sigma1Shift2,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]

private lemma nat_exists_pair_bound {P : ℕ → ℕ → Prop} :
    (∃ x y, P x y) ↔ ∃ w : ℕ, ∃ x ≤ w, ∃ y ≤ w, P x y :=
  ⟨fun ⟨x, y, h⟩ ↦ ⟨max x y, x, le_max_left _ _, y, le_max_right _ _, h⟩,
    fun ⟨_, x, _, y, _, h⟩ ↦ ⟨x, y, h⟩⟩

private lemma nat_forall_le_exists_iff {P : ℕ → ℕ → Prop} (T : ℕ) :
    (∀ x ≤ T, ∃ y, P x y) ↔ ∃ w : ℕ, ∀ x ≤ T, ∃ y ≤ w, P x y := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ x hx ↦ let ⟨y, _, hy⟩ := hw x hx; ⟨y, hy⟩⟩
  induction T with
  | zero => obtain ⟨y, hy⟩ := h 0 le_rfl; exact ⟨y, fun _ hx ↦ ⟨y, le_rfl, Nat.le_zero.mp hx ▸ hy⟩⟩
  | succ T ih =>
    obtain ⟨w₁, hw₁⟩ := ih fun x hx ↦ h x (Nat.le_succ_of_le hx); obtain ⟨y, hy⟩ := h (T + 1) le_rfl
    refine ⟨max w₁ y, fun x hx ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hx with hlt | rfl
    · obtain ⟨y', hy'w, hy'⟩ := hw₁ x (Nat.lt_succ_iff.mp hlt)
      exact ⟨y', le_trans hy'w (le_max_left _ _), hy'⟩
    · exact ⟨y, le_max_right _ _, hy⟩

private def sigma1InfCombinator {k : ℕ}
    (Δ₁ Δ₂ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.arithmetic.BoundedFormula Empty (k + 1) :=
  bdExLe (&(Fin.last k)) (bdExLe (&(Fin.castSucc (Fin.last k)))
    (Δ₁.substBound (liftVarTerm (fun i : Fin k ↦ i.castSucc.castSucc.castSucc)
        (&(Fin.castSucc (Fin.last (k + 1))))) ⊓
     Δ₂.substBound (liftVarTerm (fun i : Fin k ↦ i.castSucc.castSucc.castSucc)
        (&(Fin.last (k + 2))))))

private lemma realize_sigma1InfCombinator {k : ℕ}
    (Δ₁ Δ₂ : Language.arithmetic.BoundedFormula Empty (k + 1)) (xs : Fin k → ℕ) (w : ℕ) :
    (sigma1InfCombinator Δ₁ Δ₂).Realize Empty.elim (Fin.snoc xs w) ↔
      ∃ w₁ ≤ w, ∃ w₂ ≤ w,
        Δ₁.Realize Empty.elim (Fin.snoc xs w₁) ∧ Δ₂.Realize Empty.elim (Fin.snoc xs w₂) := by
  have hσ (t : Language.arithmetic.Term (Empty ⊕ Fin (k + 3))) (w₁ w₂ : ℕ) :
      (fun i ↦ (liftVarTerm (fun i : Fin k ↦ i.castSucc.castSucc.castSucc) t i).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂))) =
        Fin.snoc xs (t.realize
          (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) w₂))) :=
    funext fun i ↦ Fin.lastCases (by simp [liftVarTerm]) (fun _ ↦ by simp [liftVarTerm]) i
  simp only [sigma1InfCombinator, realize_bdExLe, BoundedFormula.realize_inf,
    realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, hσ]

private lemma realize_relabel_castSucc_snoc {m : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin m)) (xs : Fin m → ℕ) (w : ℕ) :
    (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim Empty.elim (Fin.snoc xs w)) =
      t.realize (Sum.elim Empty.elim xs) := by
  rw [Term.realize_relabel]
  exact congrArg (Term.realize · t) (funext fun | .inl e => e.elim | .inr _ => by simp)

/-- Constructive syntactic pass reducing any `IsOrderSigma1` formula `φ` of
`Language.arithmetic` to an `IsOrderDelta0` formula with one additional witness variable. -/
def orderSigma1ToDelta0 :
    ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k →
      Language.arithmetic.BoundedFormula Empty (k + 1)
  | k, φ =>
    if isOrderDelta0Bool φ then φ.substBound (fun i : Fin k ↦ &(Fin.castSucc i))
    else match φ with
    | .imp (.imp φ₁ (.imp φ₂ .falsum)) .falsum =>
      sigma1InfCombinator (orderSigma1ToDelta0 φ₁) (orderSigma1ToDelta0 φ₂)
    | .imp (.imp φ₁ .falsum) φ₂ => orderSigma1ToDelta0 φ₁ ⊔ orderSigma1ToDelta0 φ₂
    | .imp (.all (.imp ψ .falsum)) .falsum =>
      bdExLe (&(Fin.last k)) (sigma1BdExShift (orderSigma1ToDelta0 ψ))
    | .all (.imp bound ψ) => match matchLeLast? bound with
      | some t => bdAllLe (t.relabel (Sum.map id Fin.castSucc))
          (sigma1BdExShift (orderSigma1ToDelta0 ψ))
      | none => ⊥
    | _ => ⊥
termination_by _ φ => arithFormulaSize φ
decreasing_by all_goals (simp only [arithFormulaSize]; omega)

private lemma isOrderDelta0_orderSigma1ToDelta0_and_realize :
    ∀ (n k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty k),
      arithFormulaSize φ ≤ n → φ.IsOrderSigma1 →
      (orderSigma1ToDelta0 φ).IsOrderDelta0 ∧
        ∀ xs : Fin k → ℕ, φ.Realize Empty.elim xs ↔
          ∃ w : ℕ, (orderSigma1ToDelta0 φ).Realize Empty.elim (Fin.snoc xs w)
  | 0, _, φ, hsz, _ => by cases φ <;> simp [arithFormulaSize] at hsz
  | n + 1, k, φ, hsz, hφ => by
    by_cases hb : isOrderDelta0Bool φ = true
    · rw [orderSigma1ToDelta0.eq_def]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      refine ⟨((isOrderDelta0Bool_eq_true_iff _).mp hb).substBound _, fun xs ↦ ?_⟩
      simp only [realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        Fin.snoc_castSucc]; exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · have hex_step (ψ : Language.arithmetic.BoundedFormula Empty (k + 1))
          (hψsz : arithFormulaSize ψ ≤ n) (hψ : ψ.IsOrderSigma1)
          (hbex : ¬ isOrderDelta0Bool ψ.ex = true) :
          (orderSigma1ToDelta0 ψ.ex).IsOrderDelta0 ∧
            ∀ xs : Fin k → ℕ, ψ.ex.Realize Empty.elim xs ↔
              ∃ w : ℕ, (orderSigma1ToDelta0 ψ.ex).Realize Empty.elim (Fin.snoc xs w) := by
        have ihψ := isOrderDelta0_orderSigma1ToDelta0_and_realize n (k + 1) ψ hψsz hψ
        have hEq : orderSigma1ToDelta0 ψ.ex =
            bdExLe (&(Fin.last k)) (sigma1BdExShift (orderSigma1ToDelta0 ψ)) := by
          change orderSigma1ToDelta0 ((ψ.imp .falsum).all.imp .falsum) = _
          rw [orderSigma1ToDelta0.eq_def]; dsimp only
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hbex
        rw [hEq]; refine ⟨.bdExLe _ (.bdExLe _ (ihψ.1.substBound _)), fun xs ↦ ?_⟩
        simp only [BoundedFormula.realize_ex, realize_bdExLe, realize_sigma1BdExShift, ihψ.2,
          Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
        exact nat_exists_pair_bound
      cases hφ with
      | of_isOrderDelta0 h0 => exact absurd (isOrderDelta0Bool_of_isOrderDelta0 h0) hb
      | @inf _ φ₁ φ₂ h₁ h₂ =>
        change arithFormulaSize ((φ₁.imp (φ₂.imp .falsum)).imp .falsum) ≤ n + 1 at hsz
        have ih₁ := isOrderDelta0_orderSigma1ToDelta0_and_realize n k φ₁
          (by simp only [arithFormulaSize] at hsz; omega) h₁
        have ih₂ := isOrderDelta0_orderSigma1ToDelta0_and_realize n k φ₂
          (by simp only [arithFormulaSize] at hsz; omega) h₂
        have hEq : orderSigma1ToDelta0 (φ₁ ⊓ φ₂) =
            sigma1InfCombinator (orderSigma1ToDelta0 φ₁) (orderSigma1ToDelta0 φ₂) := by
          change orderSigma1ToDelta0 ((φ₁.imp (φ₂.imp .falsum)).imp .falsum) = _
          rw [orderSigma1ToDelta0.eq_def]; dsimp only
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
        rw [hEq]
        refine ⟨.bdExLe _ (.bdExLe _ ((ih₁.1.substBound _).inf (ih₂.1.substBound _))), fun xs ↦ ?_⟩
        simp only [BoundedFormula.realize_inf, realize_sigma1InfCombinator, ih₁.2, ih₂.2]
        exact ⟨fun ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩ ↦ ⟨max w₁ w₂, w₁, le_max_left _ _, w₂,
          le_max_right _ _, h₁, h₂⟩, fun ⟨_, w₁, _, w₂, _, h₁, h₂⟩ ↦ ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩⟩
      | @sup _ φ₁ φ₂ h₁ h₂ =>
        change arithFormulaSize ((φ₁.imp .falsum).imp φ₂) ≤ n + 1 at hsz
        have ih₁ := isOrderDelta0_orderSigma1ToDelta0_and_realize n k φ₁
          (by simp only [arithFormulaSize] at hsz; omega) h₁
        have ih₂ := isOrderDelta0_orderSigma1ToDelta0_and_realize n k φ₂
          (by simp only [arithFormulaSize] at hsz; omega) h₂
        have hEq : orderSigma1ToDelta0 (φ₁ ⊔ φ₂) =
            orderSigma1ToDelta0 φ₁ ⊔ orderSigma1ToDelta0 φ₂ := by
          change orderSigma1ToDelta0 ((φ₁.imp .falsum).imp φ₂) = _
          rw [orderSigma1ToDelta0.eq_def]; dsimp only
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
        rw [hEq]; refine ⟨ih₁.1.sup ih₂.1, fun xs ↦ ?_⟩
        simp only [BoundedFormula.realize_sup, ih₁.2, ih₂.2, exists_or]
      | @bdAllLe _ t ψ hψ =>
        have ihψ := isOrderDelta0_orderSigma1ToDelta0_and_realize n (k + 1) ψ
          (by simp only [bdAllLe_def, arithFormulaSize] at hsz; omega) hψ
        have hEq : orderSigma1ToDelta0 (bdAllLe t ψ) =
            bdAllLe (t.relabel (Sum.map id Fin.castSucc))
              (sigma1BdExShift (orderSigma1ToDelta0 ψ)) := by
          rw [bdAllLe_def, orderSigma1ToDelta0.eq_def]; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (bdAllLe_def t ψ ▸ h) hb, matchLeLast?_le]
        rw [hEq]; refine ⟨.bdAllLe _ (.bdExLe _ (ihψ.1.substBound _)), fun xs ↦ ?_⟩
        simp only [realize_bdAllLe, realize_sigma1BdExShift, realize_relabel_castSucc_snoc, ihψ.2]
        exact nat_forall_le_exists_iff _
      | @bdExLe _ t ψ hψ =>
        let inner := ((Term.var (Sum.inr (Fin.last k))).le
          (t.relabel (Sum.map id Fin.castSucc))) ⊓ ψ
        have hsz' : arithFormulaSize inner ≤ n := by
          rw [bdExLe_eq_raw] at hsz
          dsimp only [inner, Min.min, BoundedFormula.not, arithFormulaSize] at hsz ⊢; omega
        have hres := hex_step inner hsz' (((IsAtomic.rel _ _).isOrderDelta0.isOrderSigma1).inf hψ)
          (by simpa [bdExLe_def] using hb)
        rw [bdExLe_def]
        exact ⟨hres.1, fun xs ↦ by
          simpa [BoundedFormula.realize_ex, inner, realize_relabel_castSucc_snoc] using hres.2 xs⟩
      | @ex _ ψ hψ =>
        have hψsz : arithFormulaSize ψ ≤ n := by
          change arithFormulaSize ((ψ.imp .falsum).all.imp .falsum) ≤ n + 1 at hsz
          simp only [arithFormulaSize] at hsz; omega
        exact hex_step ψ hψsz hψ hb

/-- Every `IsOrderSigma1` formula is mapped by `orderSigma1ToDelta0` to an `IsOrderDelta0`
formula. -/
theorem isOrderDelta0_orderSigma1ToDelta0 {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsOrderSigma1) :
    (orderSigma1ToDelta0 φ).IsOrderDelta0 :=
  (isOrderDelta0_orderSigma1ToDelta0_and_realize (arithFormulaSize φ) k φ le_rfl hφ).1

/-- Soundness and completeness in `ℕ` for `orderSigma1ToDelta0` on any `IsOrderSigma1` formula. -/
theorem realize_orderSigma1ToDelta0_iff {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsOrderSigma1) (xs : Fin k → ℕ) :
    φ.Realize Empty.elim xs ↔
      ∃ w : ℕ, (orderSigma1ToDelta0 φ).Realize Empty.elim (Fin.snoc xs w) :=
  (isOrderDelta0_orderSigma1ToDelta0_and_realize (arithFormulaSize φ) k φ le_rfl hφ).2 xs

end Sigma1ToDelta0

/-! ### 2. Pure $\Delta_0$ Compilation via Polynomial Witness Towers -/
section Delta0TowerCompiler

/-- Pure $\Delta_0$-formula asserting `x = 0` via `(∀ y < x) ⊥`. -/
def isZeroFormula {α : Type*} {k : ℕ} (x : α ⊕ Fin k) : Language.tn.BoundedFormula α k :=
  tnBdAllLt (Term.var x) ⊥

theorem isZeroFormula_def {α : Type*} {k : ℕ} (x : α ⊕ Fin k) :
    isZeroFormula x = tnBdAllLt (Term.var x) ⊥ := by rw [isZeroFormula]

theorem isPureDelta0_isZeroFormula {α : Type*} {k : ℕ} (x : α ⊕ Fin k) :
    (isZeroFormula x).IsPureDelta0 := by rw [isZeroFormula_def]; exact .bdAllLt x .falsum

@[simp, grind =] theorem realize_isZeroFormula_iff {α : Type*} {k : ℕ}
    (x : α ⊕ Fin k) (v : α → ℕ) (xs : Fin k → ℕ) :
    (isZeroFormula x).Realize v xs ↔ Sum.elim v xs x = 0 := by
  simp only [isZeroFormula_def, realize_tnBdAllLt, Term.realize_var, relMap_tn_nat_lt,
    Matrix.cons_val_zero, Matrix.cons_val_one, BoundedFormula.realize_bot]
  exact ⟨fun h ↦ Nat.eq_zero_of_not_pos fun hp ↦ h 0 hp, fun h _ hy ↦ by omega⟩

private lemma sum_elim_map_castSucc {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (y : ℕ) (x : α ⊕ Fin k) :
    Sum.elim v (Fin.snoc xs y) (Sum.map id Fin.castSucc x) = Sum.elim v xs x := by
  rcases x with _ | _ <;> simp

/-- Pure $\Delta_0$-formula asserting `x = 1` via `∃ y < x, (∀ z < y, ⊥) ∧ S y = x`. -/
def isOneFormula {α : Type*} {k : ℕ} (x : α ⊕ Fin k) : Language.tn.BoundedFormula α k :=
  tnBdExLt (Term.var x) (isZeroFormula (Sum.inr (Fin.last k)) ⊓
    (tnSucc (&(Fin.last k)) =' Term.var (Sum.map id Fin.castSucc x)))

theorem isOneFormula_def {α : Type*} {k : ℕ} (x : α ⊕ Fin k) :
    isOneFormula x = tnBdExLt (Term.var x) (isZeroFormula (Sum.inr (Fin.last k)) ⊓
      (tnSucc (&(Fin.last k)) =' Term.var (Sum.map id Fin.castSucc x))) := by rw [isOneFormula]

theorem isPureDelta0_isOneFormula {α : Type*} {k : ℕ} (x : α ⊕ Fin k) :
    (isOneFormula x).IsPureDelta0 := by
  rw [isOneFormula_def]; exact .bdExLt x ((isPureDelta0_isZeroFormula _).inf (.succEq _ _))

@[simp, grind =] theorem realize_isOneFormula_iff {α : Type*} {k : ℕ}
    (x : α ⊕ Fin k) (v : α → ℕ) (xs : Fin k → ℕ) :
    (isOneFormula x).Realize v xs ↔ Sum.elim v xs x = 1 := by
  simp only [isOneFormula_def, realize_tnBdExLt, BoundedFormula.realize_inf,
    realize_isZeroFormula_iff, BoundedFormula.realize_bdEqual, realize_tnSucc,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, funMap_tn_nat_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one, relMap_tn_nat_lt, sum_elim_map_castSucc]
  exact ⟨fun ⟨_, _, h0, h1⟩ ↦ by omega, fun h ↦ ⟨0, by omega, rfl, by omega⟩⟩

private def termRelBin {α : Type*} {m : ℕ} (isMul : Bool) (B v : α ⊕ Fin m)
    (φ₀ φ₁ : Language.tn.BoundedFormula α (m + 2)) : Language.tn.BoundedFormula α m :=
  let lift2 : α ⊕ Fin m → α ⊕ Fin (m + 2) := Sum.map id (Fin.castSucc ∘ Fin.castSucc)
  let u₀ : α ⊕ Fin (m + 2) := Sum.inr (Fin.castSucc (Fin.last m))
  let u₁ : α ⊕ Fin (m + 2) := Sum.inr (Fin.last (m + 1))
  let eqF := if isMul then tnMul (.var u₀) (.var u₁) =' .var (lift2 v)
    else tnAdd (.var u₀) (.var u₁) =' .var (lift2 v)
  tnBdExLt (.var B) (tnBdExLt (.var (Sum.map id Fin.castSucc B)) (φ₀ ⊓ φ₁ ⊓ eqF))

private def termRelAux {α : Type*} {k : ℕ} : ∀ {m : ℕ}, (Fin k → Fin m) → (α ⊕ Fin m) →
    Language.arithmetic.Term (α ⊕ Fin k) → (α ⊕ Fin m) → Language.tn.BoundedFormula α m
  | _, g, _, .var x, v => Term.var (Sum.map id g x) =' Term.var v
  | _, _, _, .func (.inl .zero) _, v => isZeroFormula v
  | _, _, _, .func (.inl .one) _, v => isOneFormula v
  | m, g, B, .func (.inl .add) ts, v =>
    let lift2 : α ⊕ Fin m → α ⊕ Fin (m + 2) := Sum.map id (Fin.castSucc ∘ Fin.castSucc)
    termRelBin false B v
      (termRelAux (Fin.castSucc ∘ Fin.castSucc ∘ g) (lift2 B) (ts 0)
        (Sum.inr (Fin.castSucc (Fin.last m))))
      (termRelAux (Fin.castSucc ∘ Fin.castSucc ∘ g) (lift2 B) (ts 1) (Sum.inr (Fin.last (m + 1))))
  | m, g, B, .func (.inl .mul) ts, v =>
    let lift2 : α ⊕ Fin m → α ⊕ Fin (m + 2) := Sum.map id (Fin.castSucc ∘ Fin.castSucc)
    termRelBin true B v
      (termRelAux (Fin.castSucc ∘ Fin.castSucc ∘ g) (lift2 B) (ts 0)
        (Sum.inr (Fin.castSucc (Fin.last m))))
      (termRelAux (Fin.castSucc ∘ Fin.castSucc ∘ g) (lift2 B) (ts 1) (Sum.inr (Fin.last (m + 1))))
  | _, _, _, .func (.inr f) _, _ => f.elim

/-- Pure $\Delta_0$-formula over `Language.tn` expressing `⟦t⟧ = v` using intermediate subterm
witnesses bounded by `B`. -/
def termRelFormula {α : Type*} {m : ℕ} (B : α ⊕ Fin m)
    (t : Language.arithmetic.Term (α ⊕ Fin m)) (v : α ⊕ Fin m) : Language.tn.BoundedFormula α m :=
  termRelAux id B t v

private lemma isPureDelta0_termRelAux {α : Type*} {k : ℕ}
    (t : Language.arithmetic.Term (α ⊕ Fin k)) :
    ∀ {m : ℕ} (g : Fin k → Fin m) (B v : α ⊕ Fin m), (termRelAux g B t v).IsPureDelta0 := by
  induction t with
  | var x => intro _ _ _ _; exact .varEq _ _
  | func f ts ih =>
    rcases f with f | f; · cases f with
      | zero => intro _ _ _ _; exact isPureDelta0_isZeroFormula _
      | one => intro _ _ _ _; exact isPureDelta0_isOneFormula _
      | add | mul =>
        intro m g B v; refine .bdExLt B (.bdExLt _ (((ih 0 ..).inf (ih 1 ..)).inf ?_))
        first | exact .addEq _ _ _ | exact .mulEq _ _ _
    · exact f.elim

theorem isPureDelta0_termRelFormula {α : Type*} {m : ℕ} (B : α ⊕ Fin m)
    (t : Language.arithmetic.Term (α ⊕ Fin m)) (v : α ⊕ Fin m) :
    (termRelFormula B t v).IsPureDelta0 := isPureDelta0_termRelAux t id B v

/-- Semantic subterm bound condition ensuring all strict subterms of `t` evaluate strictly below
`M` in `ℕ`. -/
def SubtermsLt {α : Type*} {m : ℕ} (M : ℕ) (ρ : α → ℕ) (xs : Fin m → ℕ) :
    Language.arithmetic.Term (α ⊕ Fin m) → Prop
  | .var _ | .func (.inl .zero) _ | .func (.inl .one) _ => True
  | .func (.inl .add) ts | .func (.inl .mul) ts =>
      (ts 0).realize (Sum.elim ρ xs) < M ∧ (ts 1).realize (Sum.elim ρ xs) < M ∧
      SubtermsLt M ρ xs (ts 0) ∧ SubtermsLt M ρ xs (ts 1)
  | .func (.inr f) _ => f.elim

private lemma subtermsLt_mono {α : Type*} {m : ℕ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (ρ : α → ℕ) (xs : Fin m → ℕ) {t : Language.arithmetic.Term (α ⊕ Fin m)}
    (ht : SubtermsLt M₁ ρ xs t) : SubtermsLt M₂ ρ xs t := by
  induction t with
  | var _ => trivial
  | func f _ ih =>
    rcases f with f | f; · cases f with
      | zero | one => trivial
      | add | mul =>
        exact ⟨lt_of_lt_of_le ht.1 hM, lt_of_lt_of_le ht.2.1 hM, ih 0 ht.2.2.1, ih 1 ht.2.2.2⟩
    · exact f.elim

private lemma realize_termRelBin_iff {α : Type*} {m : ℕ} (isMul : Bool)
    (B v : α ⊕ Fin m) (val₀ val₁ : ℕ)
    (φ₀ φ₁ : Language.tn.BoundedFormula α (m + 2)) (ρ : α → ℕ) (xs : Fin m → ℕ)
    (ht₀ : val₀ < Sum.elim ρ xs B) (ht₁ : val₁ < Sum.elim ρ xs B)
    (h₀ : ∀ a b : ℕ, φ₀.Realize ρ (Fin.snoc (Fin.snoc xs a) b) ↔ val₀ = a)
    (h₁ : ∀ a b : ℕ, φ₁.Realize ρ (Fin.snoc (Fin.snoc xs a) b) ↔ val₁ = b) :
    (termRelBin isMul B v φ₀ φ₁).Realize ρ xs ↔
      (if isMul then val₀ * val₁ else val₀ + val₁) = Sum.elim ρ xs v := by
  have heq_v (a b : ℕ) : Sum.elim ρ (Fin.snoc (Fin.snoc xs a) b)
      (Sum.map id (Fin.castSucc ∘ Fin.castSucc) v) = Sum.elim ρ xs v := by
    rcases v with _ | _ <;> simp
  simp only [termRelBin, realize_tnBdExLt, Term.realize_var, relMap_tn_nat_lt,
    Matrix.cons_val_zero, Matrix.cons_val_one, sum_elim_map_castSucc, BoundedFormula.realize_inf]
  cases isMul <;> simp only [↓reduceIte, Bool.false_eq_true, BoundedFormula.realize_bdEqual,
    realize_tnAdd, realize_tnMul, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
    funMap_tn_nat_add, funMap_tn_nat_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
  · refine ⟨fun ⟨a, _, b, _, ⟨ha, hb⟩, hab⟩ ↦ ?_, fun heq ↦
      ⟨_, ht₀, _, ht₁, ⟨(h₀ _ _).mpr rfl, (h₁ _ _).mpr rfl⟩, by rwa [heq_v]⟩⟩
    rwa [heq_v a b, ← (h₀ a b).mp ha, ← (h₁ a b).mp hb] at hab

private lemma realize_termRelAux_iff {α : Type*} {k : ℕ}
    (t : Language.arithmetic.Term (α ⊕ Fin k)) :
    ∀ {m : ℕ} (g : Fin k → Fin m) (B v : α ⊕ Fin m) (ρ : α → ℕ) (xs : Fin m → ℕ),
      SubtermsLt (Sum.elim ρ xs B) ρ (xs ∘ g) t →
      ((termRelAux g B t v).Realize ρ xs ↔ t.realize (Sum.elim ρ (xs ∘ g)) = Sum.elim ρ xs v) := by
  induction t with
  | var x =>
    intro _ g _ _ ρ xs _; rw [termRelAux, BoundedFormula.realize_bdEqual, Term.realize_var,
      Term.realize_var, Term.realize_var]; rcases x with _ | _ <;> rfl
  | func f ts ih =>
    rcases f with f | f; · cases f with
      | zero =>
        intro _ _ _ _ _ _ _; rw [termRelAux, realize_isZeroFormula_iff]
        simp [Term.realize, funMap_zero, eq_comm]
      | one =>
        intro _ _ _ _ _ _ _; rw [termRelAux, realize_isOneFormula_iff]
        simp [Term.realize, funMap_one, eq_comm]
      | add | mul =>
        intro m g B v ρ xs ht
        let lift2 : α ⊕ Fin m → α ⊕ Fin (m + 2) := Sum.map id (Fin.castSucc ∘ Fin.castSucc)
        have hstep (idx : Fin 2) (hs : SubtermsLt (Sum.elim ρ xs B) ρ (xs ∘ g) (ts idx))
            (w : Fin (m + 2)) (a b : ℕ) :
            (termRelAux (Fin.castSucc ∘ Fin.castSucc ∘ g) (lift2 B) (ts idx) (.inr w)).Realize ρ
              (Fin.snoc (Fin.snoc xs a) b) ↔
              (ts idx).realize (Sum.elim ρ (xs ∘ g)) =
                (Fin.snoc (Fin.snoc xs a) b : Fin (m + 2) → ℕ) w := by
          let ys : Fin (m + 2) → ℕ := Fin.snoc (Fin.snoc xs a) b
          have heqB : Sum.elim ρ ys (lift2 B) = Sum.elim ρ xs B := by
            rcases B with _ | _ <;> simp [lift2, ys]
          have heqg : ys ∘ (Fin.castSucc ∘ Fin.castSucc ∘ g) = xs ∘ g := funext fun _ ↦ by simp [ys]
          have h' : SubtermsLt (Sum.elim ρ ys (lift2 B)) ρ
              (ys ∘ (Fin.castSucc ∘ Fin.castSucc ∘ g)) (ts idx) := by rwa [heqB, heqg]
          rw [ih idx _ (lift2 B) (.inr w) ρ ys h', heqg]; rfl
        rw [termRelAux]
        exact realize_termRelBin_iff _ B v _ _ _ _ ρ xs ht.1 ht.2.1
          (fun a b ↦ by simpa using hstep 0 ht.2.2.1 (Fin.castSucc (Fin.last m)) a b)
          (fun a b ↦ by simpa using hstep 1 ht.2.2.2 (Fin.last (m + 1)) a b)
    · exact f.elim

/-- Exact graph soundness of `termRelFormula` in `ℕ` whenever all proper subterms of `t` evaluate
strictly below `Sum.elim ρ xs B`. -/
theorem realize_termRelFormula_iff {α : Type*} {m : ℕ} (B : α ⊕ Fin m)
    (t : Language.arithmetic.Term (α ⊕ Fin m)) (v : α ⊕ Fin m) (ρ : α → ℕ) (xs : Fin m → ℕ)
    (ht : SubtermsLt (Sum.elim ρ xs B) ρ xs t) :
    (termRelFormula B t v).Realize ρ xs ↔ t.realize (Sum.elim ρ xs) = Sum.elim ρ xs v :=
  realize_termRelAux_iff t id B v ρ xs ht

/-- Syntactic operation-nesting height of a term in `Language.arithmetic`. -/
def arithTermHeight {α : Type*} : Language.arithmetic.Term α → ℕ
  | .var _ | .func (.inl .zero) _ | .func (.inl .one) _ => 0
  | .func (.inl .add) ts | .func (.inl .mul) ts =>
    max (arithTermHeight (ts 0)) (arithTermHeight (ts 1)) + 1
  | .func (.inr f) _ => f.elim

/-- Witness-tower predicate on `B : Fin (D + 1) → ℕ`: `2 ≤ B₀` and `B_j * B_j < B_{j+1}`. -/
def IsWitnessTower (D : ℕ) (B : Fin (D + 1) → ℕ) : Prop :=
  2 ≤ B 0 ∧ ∀ j : Fin D, B j.castSucc * B j.castSucc < B j.succ

theorem isWitnessTower_def (D : ℕ) (B : Fin (D + 1) → ℕ) :
    IsWitnessTower D B = (2 ≤ B 0 ∧ ∀ j : Fin D, B j.castSucc * B j.castSucc < B j.succ) := by
  rw [IsWitnessTower]

private lemma two_le_of_isWitnessTower {D : ℕ} {B : Fin (D + 1) → ℕ}
    (hB : IsWitnessTower D B) : ∀ j : Fin (D + 1), 2 ≤ B j := by
  intro ⟨j, hj⟩; induction j with
  | zero => exact hB.1
  | succ j ih =>
    have hp := ih (Nat.lt_of_succ_lt hj)
    exact le_trans (by decide) (le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul hp hp)
      (hB.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩)))

private lemma mono_of_isWitnessTower {D : ℕ} {B : Fin (D + 1) → ℕ}
    (hB : IsWitnessTower D B) : Monotone B :=
  (Fin.strictMono_iff_lt_succ.mpr fun i ↦
    have _ := two_le_of_isWitnessTower hB i.castSucc
    lt_trans (Nat.lt_mul_self_iff.mpr (by omega)) (hB.2 i)).monotone

private lemma realize_lt_and_subtermsLt_of_isWitnessTower {D : ℕ} {B : Fin (D + 1) → ℕ}
    (hB : IsWitnessTower D B) {k : ℕ} (xs : Fin k → ℕ)
    (s : ℕ) (hs : s ≤ D) (hxs : ∀ i : Fin k, xs i < B ⟨s, Nat.lt_succ_of_le hs⟩)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) (ht : s + arithTermHeight t ≤ D) :
    t.realize (Sum.elim Empty.elim xs) < B ⟨s + arithTermHeight t, Nat.lt_succ_of_le ht⟩ ∧
      SubtermsLt (B ⟨s + arithTermHeight t, Nat.lt_succ_of_le ht⟩) Empty.elim xs t := by
  induction t with
  | var x => rcases x with e | i; exacts [e.elim, ⟨hxs i, trivial⟩]
  | func f ts ih =>
    rcases f with f | f; · cases f with
      | zero | one =>
        exact ⟨lt_of_lt_of_le (by show _ < 2; simp) (two_le_of_isWitnessTower hB _), trivial⟩
      | add | mul =>
        have hht0 : s + arithTermHeight (ts 0) ≤ D := by simp [arithTermHeight] at ht; omega
        have hht1 : s + arithTermHeight (ts 1) ≤ D := by simp [arithTermHeight] at ht; omega
        have h0 := ih 0 hht0; have h1 := ih 1 hht1
        let hm := max (arithTermHeight (ts 0)) (arithTermHeight (ts 1))
        have hhm : s + hm < D + 1 := by simp [arithTermHeight] at ht; omega
        let A := B ⟨s + hm, hhm⟩
        have hle0 : B ⟨s + arithTermHeight (ts 0), Nat.lt_succ_of_le hht0⟩ ≤ A :=
          mono_of_isWitnessTower hB (by simp [Fin.le_def, hm])
        have hle1 : B ⟨s + arithTermHeight (ts 1), Nat.lt_succ_of_le hht1⟩ ≤ A :=
          mono_of_isWitnessTower hB (by simp [Fin.le_def, hm])
        have hAM : A ≤ B ⟨s + arithTermHeight _, Nat.lt_succ_of_le ht⟩ :=
          mono_of_isWitnessTower hB (by simp [Fin.le_def, arithTermHeight, hm])
        have hv0 := lt_of_lt_of_le h0.1 hle0; have hv1 := lt_of_lt_of_le h1.1 hle1
        refine ⟨lt_trans ?_ (hB.2 ⟨s + hm, by simp [arithTermHeight] at ht; omega⟩),
          lt_of_lt_of_le hv0 hAM, lt_of_lt_of_le hv1 hAM,
          subtermsLt_mono (le_trans hle0 hAM) _ _ h0.2,
          subtermsLt_mono (le_trans hle1 hAM) _ _ h1.2⟩
        first
        | exact Nat.mul_lt_mul_of_lt_of_lt hv0 hv1
        | exact lt_of_lt_of_le (by change (ts 0).realize _ + (ts 1).realize _ < 2 * A; omega)
            (Nat.mul_le_mul_right A (two_le_of_isWitnessTower hB ⟨s + hm, hhm⟩))
    · exact f.elim

/-- Witness-tower depth required to compile a bounded arithmetic formula `Δ`. -/
def delta0TowerDepth : ∀ {k : ℕ}, Language.arithmetic.BoundedFormula Empty k → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => max (arithTermHeight t₁) (arithTermHeight t₂)
  | _, .rel (.inr .le) ts => max (arithTermHeight (ts 0)) (arithTermHeight (ts 1))
  | _, .rel (.inl r) _ => r.elim
  | _, .imp φ₁ φ₂ => match _hm : matchBdQuant? (φ₁.imp φ₂) with
    | some (_, t, ψ) => arithTermHeight t + delta0TowerDepth ψ
    | none => max (delta0TowerDepth φ₁) (delta0TowerDepth φ₂)
  | _, .all body => match _hm : matchBdQuant? (.all body) with
    | some (_, t, ψ) => arithTermHeight t + delta0TowerDepth ψ
    | none => 0
termination_by _ φ => arithFormulaSize φ
decreasing_by
  all_goals first
    | exact (eq_bdQuant_of_matchBdQuant? _hm).2
    | (simp only [arithFormulaSize]; omega)

private lemma delta0TowerDepth_bdQuant {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    delta0TowerDepth (bdAllLe t ψ) = arithTermHeight t + delta0TowerDepth ψ ∧
      delta0TowerDepth (bdExLe t ψ) = arithTermHeight t + delta0TowerDepth ψ := by
  refine ⟨?_, ?_⟩
  · have hm := matchBdQuant?_bdAllLe t ψ; rw [bdAllLe_def] at hm ⊢
    change delta0TowerDepth (.all _) = _; rw [delta0TowerDepth.eq_def]; dsimp only; rw [hm]
  · have hm := matchBdQuant?_bdExLe t ψ; rw [bdExLe_eq_raw] at hm ⊢
    rw [delta0TowerDepth.eq_def]; dsimp only; rw [hm]

private def dropPenult (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.lastCases (Fin.last (n + 1)) (fun j ↦ j.castSucc.castSucc)

private lemma realize_substBound_dropPenult {n : ℕ}
    (φ : Language.tn.BoundedFormula Empty (n + 1)) (env : Fin n → ℕ) (u y : ℕ) :
    (φ.substBound (fun i ↦ Term.var (.inr (dropPenult n i)))).Realize Empty.elim
      (Fin.snoc (Fin.snoc env u) y) ↔ φ.Realize Empty.elim (Fin.snoc env y) := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
  by_cases hi : i = Fin.last n
  · subst hi; simp [dropPenult]
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; simp [dropPenult]

private def compileOrderBdQuant (isAll : Bool) (D s k : ℕ)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (body0 : Language.tn.BoundedFormula Empty (D + 1 + (k + 1))) :
    Language.tn.BoundedFormula Empty (D + 1 + k) :=
  let b : Fin (D + 1 + k) := Fin.castAdd k ⟨min (s + arithTermHeight t) D,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let g1 : Fin k → Fin (D + 1 + k + 1) := fun i ↦ (Fin.natAdd (D + 1) i).castSucc
  let body := body0.substBound (fun i ↦ Term.var (.inr (dropPenult (D + 1 + k) i)))
  let cmp := tnLt (&(Fin.last (D + 1 + k + 1))) (&(Fin.last (D + 1 + k)).castSucc) ⊔
    (&(Fin.last (D + 1 + k + 1)) =' &(Fin.last (D + 1 + k)).castSucc)
  tnBdExLt (&b) (termRelAux g1 (Sum.inr b.castSucc) t (Sum.inr (Fin.last (D + 1 + k))) ⊓
    (if isAll then tnBdAllLt (&b.castSucc) (cmp ⟹ body) else tnBdExLt (&b.castSucc) (cmp ⊓ body)))

private lemma isPureDelta0_compileOrderBdQuant (isAll : Bool) (D s k : ℕ)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    {body0 : Language.tn.BoundedFormula Empty (D + 1 + (k + 1))} (hb : body0.IsPureDelta0) :
    (compileOrderBdQuant isAll D s k t body0).IsPureDelta0 := by
  refine .bdExLt _ ((isPureDelta0_termRelAux t ..).inf ?_)
  cases isAll <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact .bdExLt _ (((IsPureDelta0.varLt _ _).sup (.varEq _ _)).inf (hb.substBound_var _))
  · exact .bdAllLt _ (((IsPureDelta0.varLt _ _).sup (.varEq _ _)).imp (hb.substBound_var _))

private def compileBinAtom (isEq : Bool) (D s : ℕ) {k : ℕ}
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    Language.tn.BoundedFormula Empty (D + 1 + k) :=
  let b : Fin (D + 1 + k) := Fin.castAdd k
    ⟨min (s + max (arithTermHeight t₀) (arithTermHeight t₁)) D,
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let g2 : Fin k → Fin (D + 1 + k + 2) := fun i ↦ (Fin.natAdd (D + 1) i).castSucc.castSucc
  let u₁ : Empty ⊕ Fin (D + 1 + k + 2) := Sum.inr (Fin.last (D + 1 + k)).castSucc
  let u₂ : Empty ⊕ Fin (D + 1 + k + 2) := Sum.inr (Fin.last (D + 1 + k + 1))
  let cmp := if isEq then Term.var u₁ =' Term.var u₂
    else tnLt (Term.var u₁) (Term.var u₂) ⊔ (Term.var u₁ =' Term.var u₂)
  tnBdExLt (&b) (tnBdExLt (&b.castSucc)
    (termRelAux g2 (Sum.inr b.castSucc.castSucc) t₀ u₁ ⊓
     termRelAux g2 (Sum.inr b.castSucc.castSucc) t₁ u₂ ⊓ cmp))

private lemma isPureDelta0_compileBinAtom (isEq : Bool) (D s : ℕ) {k : ℕ}
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (compileBinAtom isEq D s t₀ t₁).IsPureDelta0 := by
  refine .bdExLt _ (.bdExLt _ (((isPureDelta0_termRelAux t₀ ..).inf
    (isPureDelta0_termRelAux t₁ ..)).inf ?_))
  cases isEq; exacts [(IsPureDelta0.varLt _ _).sup (.varEq _ _), .varEq _ _]

/-- Compiles any bounded formula `Δ` of `Language.arithmetic` into a pure $\Delta_0$-formula over
`Language.tn` with `D + 1` witness-tower variables `(B₀, ..., B_D)` prepended to the `k` variables
of `Δ`, starting evaluation at tower index `s`. -/
def compileOrderDelta0Body (D : ℕ) :
    ∀ (s : ℕ) {k : ℕ}, Language.arithmetic.BoundedFormula Empty k →
      Language.tn.BoundedFormula Empty (D + 1 + k)
  | _, _, .falsum => ⊥
  | s, _, .equal t₁ t₂ => compileBinAtom true D s t₁ t₂
  | s, _, .rel (.inr .le) ts => compileBinAtom false D s (ts 0) (ts 1)
  | _, _, .rel (.inl r) _ => r.elim
  | s, k, .imp φ₁ φ₂ => match _hm : matchBdQuant? (φ₁.imp φ₂) with
    | some (isAll, t, ψ) => compileOrderBdQuant isAll D s k t
        (compileOrderDelta0Body D (s + arithTermHeight t) ψ)
    | none => (compileOrderDelta0Body D s φ₁).imp (compileOrderDelta0Body D s φ₂)
  | s, k, .all body => match _hm : matchBdQuant? (.all body) with
    | some (isAll, t, ψ) => compileOrderBdQuant isAll D s k t
        (compileOrderDelta0Body D (s + arithTermHeight t) ψ)
    | none => ⊥
termination_by _ _ Δ => arithFormulaSize Δ
decreasing_by
  all_goals first
    | exact (eq_bdQuant_of_matchBdQuant? _hm).2
    | (simp only [arithFormulaSize]; omega)

/-- `compileOrderDelta0Body` always produces a pure $\Delta_0$-formula over `Language.tn`. -/
theorem isPureDelta0_compileOrderDelta0Body (D : ℕ) :
    ∀ (s : ℕ) {k : ℕ} (Δ : Language.arithmetic.BoundedFormula Empty k),
      (compileOrderDelta0Body D s Δ).IsPureDelta0
  | _, _, .falsum => by rw [compileOrderDelta0Body.eq_def]; exact .falsum
  | _, _, .equal _ _ => by rw [compileOrderDelta0Body.eq_def]; exact isPureDelta0_compileBinAtom ..
  | _, _, .rel (.inr .le) _ => by
    rw [compileOrderDelta0Body.eq_def]; exact isPureDelta0_compileBinAtom ..
  | _, _, .rel (.inl r) _ => r.elim
  | s, _, .imp φ₁ φ₂ => by
    rw [compileOrderDelta0Body.eq_def]; dsimp only
    match hm : matchBdQuant? (φ₁.imp φ₂) with
    | some (isAll, _, ψ) =>
      exact isPureDelta0_compileOrderBdQuant isAll _ _ _ _
        (isPureDelta0_compileOrderDelta0Body D _ ψ)
    | none =>
      exact (isPureDelta0_compileOrderDelta0Body D s φ₁).imp
        (isPureDelta0_compileOrderDelta0Body D s φ₂)
  | _, _, .all body => by
    rw [compileOrderDelta0Body.eq_def]; dsimp only
    match hm : matchBdQuant? (.all body) with
    | some (isAll, _, ψ) =>
      exact isPureDelta0_compileOrderBdQuant isAll _ _ _ _
        (isPureDelta0_compileOrderDelta0Body D _ ψ)
    | none => exact .falsum
termination_by _ _ Δ => arithFormulaSize Δ
decreasing_by
  all_goals first
    | exact (eq_bdQuant_of_matchBdQuant? hm).2
    | (simp only [arithFormulaSize]; omega)

private lemma snoc_castAdd {D k : ℕ} (env : Fin (D + 1 + k) → ℕ) (y : ℕ) (j : Fin (D + 1)) :
    (Fin.snoc env y : Fin (D + 1 + (k + 1)) → ℕ) (Fin.castAdd (k + 1) j) =
      env (Fin.castAdd k j) := by
  rw [show Fin.castAdd (k + 1) j = (Fin.castAdd k j).castSucc from rfl, Fin.snoc_castSucc]

private lemma snoc_natAdd_castSucc {D k : ℕ} (env : Fin (D + 1 + k) → ℕ) (y : ℕ) (i : Fin k) :
    (Fin.snoc env y : Fin (D + 1 + (k + 1)) → ℕ) (Fin.natAdd (m := k + 1) (D + 1) i.castSucc) =
      env (Fin.natAdd (D + 1) i) := by
  rw [show Fin.natAdd (m := k + 1) (D + 1) i.castSucc = (Fin.natAdd (D + 1) i).castSucc from rfl,
    Fin.snoc_castSucc]

private lemma natAdd_snoc_eq {D k : ℕ} (env : Fin (D + 1 + k) → ℕ) (y : ℕ) :
    (fun i : Fin (k + 1) ↦
      (Fin.snoc env y : Fin (D + 1 + (k + 1)) → ℕ) (Fin.natAdd (m := k + 1) (D + 1) i)) =
      Fin.snoc (fun i ↦ env (Fin.natAdd (D + 1) i)) y := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [show Fin.natAdd (m := k + 1) (D + 1) (Fin.last k) = Fin.last (D + 1 + k) from rfl,
      Fin.snoc_last]; exact @Fin.snoc_last _ (fun _ ↦ ℕ) y env
  · rw [snoc_natAdd_castSucc, Fin.snoc_castSucc]

private lemma realize_term_aux_tower {D s k idx r : ℕ} {env : Fin (D + 1 + k) → ℕ}
    {env' : Fin (D + 1 + k + r) → ℕ} (g : Fin k → Fin (D + 1 + k + r))
    (hg : env' ∘ g = fun i ↦ env (Fin.natAdd (D + 1) i))
    (hB : IsWitnessTower D fun j ↦ env (Fin.castAdd k j))
    (hsD : s ≤ D) (hidx_le : idx ≤ D) (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (hle : s + arithTermHeight t ≤ idx) (hxs : ∀ i : Fin k, env (Fin.natAdd (D + 1) i) <
      env (Fin.castAdd k ⟨s, Nat.lt_succ_of_le hsD⟩))
    (b' v : Fin (D + 1 + k + r))
    (hb' : env' b' = env (Fin.castAdd k ⟨idx, Nat.lt_succ_of_le hidx_le⟩)) :
    t.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))) < env' b' ∧
      ((termRelAux g (Sum.inr b') t (Sum.inr v)).Realize Empty.elim env' ↔
        t.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))) = env' v) := by
  have hb := realize_lt_and_subtermsLt_of_isWitnessTower hB (fun i ↦ env (Fin.natAdd (D + 1) i))
    s hsD hxs t (le_trans hle hidx_le)
  have hM : env (Fin.castAdd k ⟨s + arithTermHeight t,
      Nat.lt_succ_of_le (le_trans hle hidx_le)⟩) ≤ env' b' := by
    rw [hb']; exact mono_of_isWitnessTower hB (by simp [Fin.le_def, hle])
  refine ⟨lt_of_lt_of_le hb.1 hM, ?_⟩
  rw [realize_termRelAux_iff t g (Sum.inr b') (Sum.inr v) Empty.elim env' (by
    change SubtermsLt (env' b') Empty.elim (env' ∘ g) t
    rw [hg]; exact subtermsLt_mono hM _ _ hb.2), hg]; rfl

private lemma realize_compileOrderBdQuant {D s k : ℕ} (isAll : Bool)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (ψ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (body0 : Language.tn.BoundedFormula Empty (D + 1 + (k + 1))) (env : Fin (D + 1 + k) → ℕ)
    (hB : IsWitnessTower D fun j ↦ env (Fin.castAdd k j))
    (hsD : s ≤ D) (hs'D : s + arithTermHeight t ≤ D) (hxs : ∀ i : Fin k,
      env (Fin.natAdd (D + 1) i) < env (Fin.castAdd k ⟨s, Nat.lt_succ_of_le hsD⟩))
    (hih : ∀ (env' : Fin (D + 1 + (k + 1)) → ℕ),
      IsWitnessTower D (fun j ↦ env' (Fin.castAdd (k + 1) j)) →
      (∀ i : Fin (k + 1), env' (Fin.natAdd (m := k + 1) (D + 1) i) <
        env' (Fin.castAdd (k + 1) ⟨s + arithTermHeight t, Nat.lt_succ_of_le hs'D⟩)) →
      (body0.Realize Empty.elim env' ↔
        ψ.Realize Empty.elim (fun i ↦ env' (Fin.natAdd (m := k + 1) (D + 1) i)))) :
    (compileOrderBdQuant isAll D s k t body0).Realize Empty.elim env ↔
      (if isAll then ∀ y ≤ t.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))),
          ψ.Realize Empty.elim (Fin.snoc (fun i ↦ env (Fin.natAdd (D + 1) i)) y)
       else ∃ y ≤ t.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))),
          ψ.Realize Empty.elim (Fin.snoc (fun i ↦ env (Fin.natAdd (D + 1) i)) y)) := by
  let s' := s + arithTermHeight t; let xs : Fin k → ℕ := fun i ↦ env (Fin.natAdd (D + 1) i)
  let b : Fin (D + 1 + k) := Fin.castAdd k ⟨min s' D, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have htr (u : ℕ) := realize_term_aux_tower (idx := min s' D)
    (env' := (Fin.snoc env u : Fin (D + 1 + k + 1) → ℕ))
    (fun i ↦ (Fin.natAdd (D + 1) i).castSucc)
    (funext fun i ↦ by dsimp only [Function.comp_apply]; rw [Fin.snoc_castSucc])
    hB hsD (Nat.min_le_right _ _) t (by simp [s', min_eq_left hs'D]) hxs b.castSucc (Fin.last _)
    (by rw [Fin.snoc_castSucc])
  have hM_lt : t.realize (Sum.elim Empty.elim xs) < env b := by
    have h0 := (htr 0).1; rwa [Fin.snoc_castSucc] at h0
  have hih_y (y : ℕ) (hy : y < env b) :
      body0.Realize Empty.elim (Fin.snoc env y) ↔ ψ.Realize Empty.elim (Fin.snoc xs y) := by
    have hB' : IsWitnessTower D fun j ↦ (Fin.snoc env y : Fin (D + 1 + (k + 1)) → ℕ)
        (Fin.castAdd (k + 1) j) := by simpa only [snoc_castAdd] using hB
    have hxs' : ∀ i : Fin (k + 1), (Fin.snoc env y : Fin (D + 1 + (k + 1)) → ℕ)
        (Fin.natAdd (m := k + 1) (D + 1) i) <
        (Fin.snoc env y : Fin (D + 1 + (k + 1)) → ℕ)
          (Fin.castAdd (k + 1) ⟨s', Nat.lt_succ_of_le hs'D⟩) := by
      rw [snoc_castAdd, show env (Fin.castAdd k ⟨s', Nat.lt_succ_of_le hs'D⟩) = env b from
        congrArg env (congrArg (Fin.castAdd k) (Fin.ext (min_eq_left hs'D).symm))]
      refine Fin.lastCases (by simpa [Fin.snoc_last] using hy) (fun j ↦ ?_)
      rw [snoc_natAdd_castSucc]
      exact lt_of_lt_of_le (hxs j) (mono_of_isWitnessTower hB (by simp [Fin.le_def, s', hsD]))
    rw [hih (Fin.snoc env y) hB' hxs', natAdd_snoc_eq]
  cases isAll <;> simp only [compileOrderBdQuant, ↓reduceIte, Bool.false_eq_true,
    realize_tnBdExLt, realize_tnBdAllLt, realize_tnLt, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, relMap_tn_nat_lt, Matrix.cons_val_zero, Matrix.cons_val_one,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, Fin.snoc_castSucc, Fin.snoc_last] <;> change _ ↔ _
  · refine ⟨fun ⟨u, _, hu, y, hy, hle_or, hbody⟩ ↦ ?_,
      fun ⟨y, hy_le, hψy⟩ ↦ let hy_lt := lt_of_le_of_lt hy_le hM_lt; ⟨_, hM_lt,
        (htr _).2.mpr (by rw [Fin.snoc_last]), y, hy_lt, Nat.lt_or_eq_of_le hy_le,
        (realize_substBound_dropPenult body0 env _ y).mpr ((hih_y y hy_lt).mpr hψy)⟩⟩
    have hu_eq := (htr u).2.mp hu; rw [Fin.snoc_last] at hu_eq
    exact ⟨y, hu_eq ▸ le_of_lt_or_eq hle_or,
      (hih_y y hy).mp ((realize_substBound_dropPenult body0 env u y).mp hbody)⟩
  · refine ⟨fun ⟨u, _, hu, hbody⟩ y hy_le ↦ ?_, fun hAll ↦
      ⟨_, hM_lt, (htr _).2.mpr (by rw [Fin.snoc_last]), fun y hy hle_or ↦
        (realize_substBound_dropPenult body0 env _ y).mpr
          ((hih_y y hy).mpr (hAll y (le_of_lt_or_eq hle_or)))⟩⟩
    have hy_lt := lt_of_le_of_lt hy_le hM_lt
    have hu_eq := (htr u).2.mp hu; rw [Fin.snoc_last] at hu_eq
    exact (hih_y y hy_lt).mp ((realize_substBound_dropPenult body0 env u y).mp
      (hbody y hy_lt (Nat.lt_or_eq_of_le (hu_eq ▸ hy_le))))

private lemma realize_compileBinAtom (isEq : Bool) {D s k : ℕ}
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin k)) (env : Fin (D + 1 + k) → ℕ)
    (hB : IsWitnessTower D fun j ↦ env (Fin.castAdd k j))
    (hsD : s ≤ D) (hs' : s + max (arithTermHeight t₀) (arithTermHeight t₁) ≤ D)
    (hxs : ∀ i : Fin k,
      env (Fin.natAdd (D + 1) i) < env (Fin.castAdd k ⟨s, Nat.lt_succ_of_le hsD⟩)) :
    (compileBinAtom isEq D s t₀ t₁).Realize Empty.elim env ↔
      (if isEq then t₀.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))) =
          t₁.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i)))
       else t₀.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))) ≤
          t₁.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i)))) := by
  let idx := min (s + max (arithTermHeight t₀) (arithTermHeight t₁)) D
  have hidx : idx = s + max (arithTermHeight t₀) (arithTermHeight t₁) := min_eq_left hs'
  have hs0 : s + arithTermHeight t₀ ≤ idx := hidx ▸ Nat.add_le_add_left (le_max_left _ _) s
  have hs1 : s + arithTermHeight t₁ ≤ idx := hidx ▸ Nat.add_le_add_left (le_max_right _ _) s
  have htr (t : Language.arithmetic.Term (Empty ⊕ Fin k)) (hle : s + arithTermHeight t ≤ idx)
      (v : Fin (D + 1 + k + 2)) (u₁ u₂ : ℕ) :=
    realize_term_aux_tower (k := k) (idx := idx) (r := 2)
      (env' := (Fin.snoc (Fin.snoc env u₁) u₂ : Fin (D + 1 + k + 2) → ℕ))
      (fun i ↦ (Fin.natAdd (D + 1) i).castSucc.castSucc)
      (funext fun i ↦ by rw [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_castSucc])
      hB hsD (Nat.min_le_right _ _) t hle hxs
      (Fin.castAdd k ⟨idx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).castSucc.castSucc
      v (by rw [Fin.snoc_castSucc, Fin.snoc_castSucc])
  have hv0 : t₀.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))) <
      env (Fin.castAdd k ⟨idx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) := by
    have h := (htr t₀ hs0 (Fin.last _).castSucc 0 0).1
    rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
  have hv1 : t₁.realize (Sum.elim Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))) <
      env (Fin.castAdd k ⟨idx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) := by
    have h := (htr t₁ hs1 (Fin.last _) 0 0).1
    rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
  cases isEq <;> simp only [compileBinAtom, ↓reduceIte, Bool.false_eq_true, realize_tnBdExLt,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, relMap_tn_nat_lt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.snoc_castSucc, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_tnLt, Fin.snoc_last] <;>
  · refine ⟨fun ⟨u₁, _, u₂, _, ⟨hu1, hu2⟩, hcmp⟩ ↦ ?_, fun hcmp ↦ ⟨_, hv0, _, hv1,
      ⟨(htr t₀ hs0 (Fin.last _).castSucc _ _).2.mpr (by rw [Fin.snoc_castSucc, Fin.snoc_last]),
       (htr t₁ hs1 (Fin.last _) _ _).2.mpr (by rw [Fin.snoc_last])⟩, ?_⟩⟩
    · have e1 := (htr t₀ hs0 (Fin.last _).castSucc u₁ u₂).2.mp hu1
      have e2 := (htr t₁ hs1 (Fin.last _) u₁ u₂).2.mp hu2
      rw [Fin.snoc_castSucc, Fin.snoc_last] at e1; rw [Fin.snoc_last] at e2; rw [e1, e2]; omega
    · first | exact Nat.lt_or_eq_of_le hcmp | exact hcmp

/-- Semantic soundness and completeness in `ℕ` for `compileOrderDelta0Body` on any
`IsOrderDelta0` formula `Δ` whenever the prepended witness tower satisfies `IsWitnessTower` and
all free variables of `Δ` lie below `B_s`. -/
theorem realize_compileOrderDelta0Body_iff {D : ℕ} :
    ∀ {k : ℕ} {Δ : Language.arithmetic.BoundedFormula Empty k}, Δ.IsOrderDelta0 →
      ∀ (s : ℕ) (env : Fin (D + 1 + k) → ℕ),
        IsWitnessTower D (fun j ↦ env (Fin.castAdd k j)) →
        (hs : s + delta0TowerDepth Δ ≤ D) →
        (∀ i : Fin k, env (Fin.natAdd (D + 1) i) <
          env (Fin.castAdd k ⟨s, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right s _) hs)⟩)) →
        ((compileOrderDelta0Body D s Δ).Realize Empty.elim env ↔
          Δ.Realize Empty.elim (fun i ↦ env (Fin.natAdd (D + 1) i))) := by
  intro k Δ hΔ; induction hΔ with
  | falsum => intro _ _ _ _ _; rw [compileOrderDelta0Body.eq_def]; rfl
  | of_isAtomic ha =>
    intro s env hB hs hxs; have hsD : s ≤ D := Nat.le_trans (Nat.le_add_right s _) hs
    cases ha with
    | equal t₁ t₂ =>
      rw [delta0TowerDepth.eq_def] at hs
      change (compileOrderDelta0Body D s (.equal t₁ t₂)).Realize Empty.elim env ↔
        (t₁ =' t₂).Realize Empty.elim _
      rw [compileOrderDelta0Body.eq_def, BoundedFormula.realize_bdEqual]
      exact (realize_compileBinAtom true t₁ t₂ env hB hsD hs hxs).trans Iff.rfl
    | rel R ts =>
      rcases R with r | r; · exact r.elim
      cases r; rw [delta0TowerDepth.eq_def] at hs
      change (compileOrderDelta0Body D s (.rel (.inr .le) ts)).Realize Empty.elim env ↔
        BoundedFormula.Realize (M := ℕ) ((ts 0).le (ts 1)) Empty.elim _
      rw [compileOrderDelta0Body.eq_def]
      exact (realize_compileBinAtom false (ts 0) (ts 1) env hB hsD hs hxs).trans
        (Term.realize_le (M := ℕ)).symm
  | @imp k φ₁ φ₂ h₁ _ ih₁ ih₂ =>
    intro s env hB hs hxs
    have hdp : delta0TowerDepth (φ₁.imp φ₂) = max (delta0TowerDepth φ₁) (delta0TowerDepth φ₂) := by
      rw [delta0TowerDepth.eq_def]; dsimp only; rw [matchBdQuant?_imp_of_isOrderDelta0 h₁]
    rw [hdp] at hs; rw [compileOrderDelta0Body.eq_def]; dsimp only
    rw [matchBdQuant?_imp_of_isOrderDelta0 h₁, BoundedFormula.realize_imp,
      ih₁ s env hB (by omega) hxs, ih₂ s env hB (by omega) hxs]; rfl
  | @bdAllLe k t ψ _ ih =>
    intro s env hB hs hxs; rw [(delta0TowerDepth_bdQuant t ψ).1] at hs
    have hcomp : compileOrderDelta0Body D s (bdAllLe t ψ) =
        compileOrderBdQuant true D s k t (compileOrderDelta0Body D (s + arithTermHeight t) ψ) := by
      have hm := matchBdQuant?_bdAllLe t ψ; rw [bdAllLe_def] at hm ⊢
      rw [compileOrderDelta0Body.eq_def]; dsimp only; rw [hm]
    rw [hcomp, realize_bdAllLe]
    exact realize_compileOrderBdQuant true t ψ _ env hB (by omega) (by omega) hxs
      (fun env' hB' hxs' ↦ ih (s + arithTermHeight t) env' hB' (by omega) hxs')
  | @bdExLe k t ψ _ ih =>
    intro s env hB hs hxs; rw [(delta0TowerDepth_bdQuant t ψ).2] at hs
    have hcomp : compileOrderDelta0Body D s (bdExLe t ψ) =
        compileOrderBdQuant false D s k t (compileOrderDelta0Body D (s + arithTermHeight t) ψ) := by
      have hm := matchBdQuant?_bdExLe t ψ; rw [bdExLe_eq_raw] at hm ⊢
      rw [compileOrderDelta0Body.eq_def]; dsimp only; rw [hm]
    rw [hcomp, realize_bdExLe]
    exact realize_compileOrderBdQuant false t ψ _ env hB (by omega) (by omega) hxs
      (fun env' hB' hxs' ↦ ih (s + arithTermHeight t) env' hB' (by omega) hxs')

/-- Pure $\Delta_0$-formula expressing `IsWitnessTower D` on the first `D + 1` bound variables
`(B₀, ..., B_D)`. -/
def towerFormula (D k : ℕ) : Language.tn.BoundedFormula Empty (D + 1 + k) :=
  tnBdExLt (&(Fin.castAdd k (0 : Fin (D + 1)))) (tnBdExLt (&(Fin.last (D + 1 + k))) ⊤) ⊓
    BoundedFormula.listInf (List.ofFn fun j : Fin D ↦
      tnBdExLt (&(Fin.castAdd k j.succ))
        (tnMul (&(Fin.castAdd k j.castSucc).castSucc)
          (&(Fin.castAdd k j.castSucc).castSucc) =' &(Fin.last (D + 1 + k))))

theorem isPureDelta0_towerFormula (D k : ℕ) : (towerFormula D k).IsPureDelta0 := by
  rw [towerFormula]
  refine (IsPureDelta0.bdExLt _ (.bdExLt _ isPureDelta0_top)).inf
    (listInf_isPureDelta0 fun φ hφ ↦ ?_)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hφ; exact .bdExLt _ (.mulEq _ _ _)

@[simp, grind =] theorem realize_towerFormula_iff (D k : ℕ) (env : Fin (D + 1 + k) → ℕ) :
    (towerFormula D k).Realize Empty.elim env ↔
      IsWitnessTower D (fun j ↦ env (Fin.castAdd k j)) := by
  simp only [towerFormula, BoundedFormula.realize_inf, realize_tnBdExLt, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, relMap_tn_nat_lt, Matrix.cons_val_zero, Matrix.cons_val_one,
    BoundedFormula.realize_top, BoundedFormula.realize_listInf, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_bdEqual, realize_tnMul,
    funMap_tn_nat_mul, Fin.snoc_castSucc, Fin.snoc_last, isWitnessTower_def, and_true]
  exact and_congr ⟨fun ⟨_, _, _, _⟩ ↦ by omega, fun _ ↦ ⟨1, by omega, 0, by omega⟩⟩
    (forall_congr' fun _ ↦ ⟨fun ⟨_, hp, hmul⟩ ↦ hmul ▸ hp, fun hlt ↦ ⟨_, hlt, rfl⟩⟩)

private def towerChainVal (b0 : ℕ) : ℕ → ℕ
  | 0 => b0 | j + 1 => towerChainVal b0 j * towerChainVal b0 j + 1

private lemma exists_tower_env_of_realize {k : ℕ}
    {Δ : Language.arithmetic.BoundedFormula Empty k} (hΔ : Δ.IsOrderDelta0)
    {xs : Fin k → ℕ} (hxs : Δ.Realize Empty.elim xs) (M : ℕ) (hM : ∀ i, xs i < M) :
    ∃ env : Fin (delta0TowerDepth Δ + 1 + k) → ℕ,
      (∀ i, env (Fin.natAdd _ i) = xs i) ∧
      (∀ i, env (Fin.natAdd _ i) < env (Fin.castAdd k 0)) ∧
      IsWitnessTower (delta0TowerDepth Δ) (fun j ↦ env (Fin.castAdd k j)) ∧
      (compileOrderDelta0Body (delta0TowerDepth Δ) 0 Δ).Realize Empty.elim env := by
  let B : Fin (delta0TowerDepth Δ + 1) → ℕ := fun j ↦ towerChainVal (max 2 M) j.val
  have hB : IsWitnessTower (delta0TowerDepth Δ) B := ⟨le_max_left 2 M, fun _ ↦ Nat.lt_succ_self _⟩
  let env := Fin.append B xs
  have hB_env : (fun j ↦ env (Fin.castAdd k j)) = B := funext (Fin.append_left B xs)
  have happ (i : Fin k) : env (Fin.natAdd _ i) = xs i := Fin.append_right B xs i
  have hlt (i : Fin k) : env (Fin.natAdd _ i) < env (Fin.castAdd k 0) := by
    rw [happ i, congrFun hB_env 0]
    exact lt_of_lt_of_le (hM i) (le_max_right 2 M)
  exact ⟨env, happ, hlt, hB_env ▸ hB,
    (realize_compileOrderDelta0Body_iff hΔ 0 env (hB_env ▸ hB) (Nat.zero_add _).le hlt).mpr
      (by simpa [happ] using hxs)⟩

/-- Compiles any `Language.arithmetic.Sentence` `σ` into a `PureSigma1Sentence` over
`Language.tn` by normalizing `σ` to `Δ := orderSigma1ToDelta0 σ`, adding a witness tower
`B₀, ..., B_D`, and asserting `w < B₀ ∧ tower ∧ compileOrderDelta0Body`. -/
def compileOrderSigma1 (σ : Language.arithmetic.Sentence) : PureSigma1Sentence :=
  let Δ := orderSigma1ToDelta0 σ; let D := delta0TowerDepth Δ
  { arity := D + 1 + 1
    body := tnLt (&(Fin.natAdd (D + 1) (0 : Fin 1))) (&(Fin.castAdd 1 (0 : Fin (D + 1)))) ⊓
      towerFormula D 1 ⊓ compileOrderDelta0Body D 0 Δ
    isPure := ((IsPureDelta0.varLt _ _).inf (isPureDelta0_towerFormula D 1)).inf
      (isPureDelta0_compileOrderDelta0Body D 0 Δ) }

theorem compileOrderSigma1_def (σ : Language.arithmetic.Sentence) :
    compileOrderSigma1 σ =
      (let Δ := orderSigma1ToDelta0 σ; let D := delta0TowerDepth Δ
       { arity := D + 1 + 1
         body := tnLt (&(Fin.natAdd (D + 1) (0 : Fin 1))) (&(Fin.castAdd 1 (0 : Fin (D + 1)))) ⊓
           towerFormula D 1 ⊓ compileOrderDelta0Body D 0 Δ
         isPure := ((IsPureDelta0.varLt _ _).inf (isPureDelta0_towerFormula D 1)).inf
           (isPureDelta0_compileOrderDelta0Body D 0 Δ) }) := by rw [compileOrderSigma1]

/-- Correctness of `compileOrderSigma1`: for every `IsOrderSigma1` sentence `σ`, its compiled
`PureSigma1Sentence` holds in `ℕ` iff `σ` holds in `ℕ`. -/
theorem compileOrderSigma1_nat_models_iff {σ : Language.arithmetic.Sentence}
    (hσ : σ.IsOrderSigma1) :
    (ℕ ⊨ (compileOrderSigma1 σ).toSentence) ↔ (ℕ ⊨ σ) := by
  let Δ := orderSigma1ToDelta0 σ; have hΔ : Δ.IsOrderDelta0 := isOrderDelta0_orderSigma1ToDelta0 hσ
  rw [compileOrderSigma1_def, PureSigma1Sentence.realize_toSentence_iff]; dsimp only
  simp only [BoundedFormula.realize_inf, realize_tnLt, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, relMap_tn_nat_lt, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_towerFormula_iff, Sentence.Realize, Formula.Realize]
  constructor
  · rintro ⟨env, ⟨hw, hB⟩, hbody⟩
    have hcomp := (realize_compileOrderDelta0Body_iff hΔ 0 env hB (Nat.zero_add _).le
      (fun i ↦ by fin_cases i; exact hw)).mp hbody
    have h1 : (fun i : Fin 1 ↦ env (Fin.natAdd _ i)) =
        Fin.snoc (default : Fin 0 → ℕ) (env (Fin.natAdd _ 0)) := by ext i; fin_cases i; rfl
    rw [h1] at hcomp; convert (realize_orderSigma1ToDelta0_iff hσ default).mpr ⟨_, hcomp⟩
  · intro hsat; obtain ⟨w, hw⟩ := (realize_orderSigma1ToDelta0_iff hσ default).mp (by convert hsat)
    have hw' : Δ.Realize Empty.elim ![w] := by
      rwa [show ![w] = Fin.snoc (default : Fin 0 → ℕ) w from by ext i; fin_cases i; rfl]
    obtain ⟨env, _, hlt, hB, hbody⟩ := exists_tower_env_of_realize hΔ hw' (w + 1)
      (fun i ↦ by fin_cases i; exact Nat.lt_succ_self w)
    exact ⟨env, ⟨hlt 0, hB⟩, hbody⟩

end Delta0TowerCompiler

/-! ### 3. Computable Pure $\Sigma_1$ Families for `IsOrderSigma1` and `REPred` -/
section ComputableFamilies

/-- Pure $\Delta_0$-formula over `Language.tn` asserting `xs x = n` for a bound variable `x`. -/
def tnNumeralFormulaAt : ∀ {k : ℕ}, Fin k → ℕ → Language.tn.BoundedFormula Empty k
  | _, x, 0 => tnBdAllLt (&x) ⊥
  | k, x, n + 1 => tnBdExLt (&x)
      (tnNumeralFormulaAt (Fin.last k) n ⊓ (tnSucc (&(Fin.last k)) =' &(Fin.castSucc x)))

theorem tnNumeralFormulaAt_zero {k : ℕ} (x : Fin k) :
    tnNumeralFormulaAt x 0 = tnBdAllLt (&x) ⊥ := by rw [tnNumeralFormulaAt]

theorem tnNumeralFormulaAt_succ {k : ℕ} (x : Fin k) (n : ℕ) :
    tnNumeralFormulaAt x (n + 1) = tnBdExLt (&x) (tnNumeralFormulaAt (Fin.last k) n ⊓
      (tnSucc (&(Fin.last k)) =' &(Fin.castSucc x))) := by rw [tnNumeralFormulaAt]

theorem isPureDelta0_tnNumeralFormulaAt :
    ∀ {k : ℕ} (x : Fin k) (n : ℕ), (tnNumeralFormulaAt x n).IsPureDelta0
  | _, x, 0 => by rw [tnNumeralFormulaAt_zero]; exact .bdAllLt (.inr x) .falsum
  | k, x, n + 1 => by
    rw [tnNumeralFormulaAt_succ]
    exact .bdExLt (.inr x) ((isPureDelta0_tnNumeralFormulaAt (Fin.last k) n).inf (.succEq _ _))

@[simp, grind =] theorem realize_tnNumeralFormulaAt_iff :
    ∀ {k : ℕ} (x : Fin k) (n : ℕ) (xs : Fin k → ℕ),
      (tnNumeralFormulaAt x n).Realize Empty.elim xs ↔ xs x = n
  | _, x, 0, xs => by
    simp only [tnNumeralFormulaAt_zero, realize_tnBdAllLt, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, relMap_tn_nat_lt, Matrix.cons_val_zero, Matrix.cons_val_one,
      BoundedFormula.realize_bot]
    exact ⟨fun h ↦ Nat.eq_zero_of_not_pos fun hp ↦ h 0 hp, fun h _ hy ↦ by omega⟩
  | k, x, n + 1, xs => by
    simp only [tnNumeralFormulaAt_succ, realize_tnBdExLt, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, relMap_tn_nat_lt, Matrix.cons_val_zero, Matrix.cons_val_one,
      BoundedFormula.realize_inf, realize_tnNumeralFormulaAt_iff (Fin.last k) n,
      BoundedFormula.realize_bdEqual, realize_tnSucc, funMap_tn_nat_succ, Fin.snoc_last,
      Fin.snoc_castSucc]
    exact ⟨fun ⟨_, _, hy, hsucc⟩ ↦ by omega, fun h ↦ ⟨n, by omega, rfl, by omega⟩⟩

private lemma liftAt_one_zero_tnLt_last_castSucc {k : ℕ} (x : Fin k) :
    ((tnLt (&(Fin.last k) : Language.tn.Term (Empty ⊕ Fin (k + 1)))
        ((&x : Language.tn.Term (Empty ⊕ Fin k)).relabel (Sum.map id Fin.castSucc))).liftAt
      1 0).castLE le_rfl = tnLt (&(Fin.last (k + 1)))
        ((&x.succ : Language.tn.Term (Empty ⊕ Fin (k + 1))).relabel (Sum.map id Fin.castSucc)) := by
  change (BoundedFormula.rel (L := Language.tn) TNRel.lt _).castLE _ =
    BoundedFormula.rel (L := Language.tn) TNRel.lt _
  simp only [BoundedFormula.castLE]
  congr 1; ext i; fin_cases i <;> exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp))

theorem liftAt_one_zero_tnNumeralFormulaAt :
    ∀ {k : ℕ} (x : Fin k) (n : ℕ), (tnNumeralFormulaAt x n).liftAt 1 0 = tnNumeralFormulaAt x.succ n
  | k, x, 0 => by
    rw [tnNumeralFormulaAt_zero, tnNumeralFormulaAt_zero, tnBdAllLt_def, tnBdAllLt_def]
    change (((tnLt (&(Fin.last k)) ((&x).relabel (Sum.map id Fin.castSucc))).liftAt 1 0).castLE
      le_rfl ⟹ (⊥ : Language.tn.BoundedFormula Empty _)).all = _
    rw [liftAt_one_zero_tnLt_last_castSucc]; rfl
  | k, x, n + 1 => by
    rw [tnNumeralFormulaAt_succ, tnNumeralFormulaAt_succ, tnBdExLt_def, tnBdExLt_def]
    have h1 : (tnNumeralFormulaAt (Fin.last k) n).liftAt 1 0 =
        tnNumeralFormulaAt (Fin.last (k + 1)) n := by
      rw [liftAt_one_zero_tnNumeralFormulaAt (Fin.last k) n]; rfl
    have h2 : (tnSucc (&(Fin.last k)) =' &(Fin.castSucc x) :
        Language.tn.BoundedFormula Empty (k + 1)).liftAt 1 0 =
        (tnSucc (&(Fin.last (k + 1))) =' &(Fin.castSucc x.succ)) := by
      change BoundedFormula.equal ((tnSucc _).liftAt 1 0) _ = BoundedFormula.equal _ _
      simp only [tnSucc_def, Term.liftAt, Term.relabel, Sum.map_inr, Nat.not_lt_zero, ↓reduceIte,
        Function.comp_apply]
      congr 1; congr 1; ext i; fin_cases i; exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp))
    have hinner : ((tnNumeralFormulaAt (Fin.last k) n ⊓
        (tnSucc (&(Fin.last k)) =' &(Fin.castSucc x))).liftAt 1 0).castLE le_rfl =
        tnNumeralFormulaAt (Fin.last (k + 1)) n ⊓
          (tnSucc (&(Fin.last (k + 1))) =' &(Fin.castSucc x.succ)) := by
      change ((tnNumeralFormulaAt (Fin.last k) n).liftAt 1 0 ⊓
        (tnSucc (&(Fin.last k)) =' &(Fin.castSucc x) :
          Language.tn.BoundedFormula Empty (k + 1)).liftAt 1 0).castLE le_rfl = _
      rw [h1, h2, BoundedFormula.castLE_rfl]
    change ((((tnLt (&(Fin.last k)) ((&x).relabel (Sum.map id Fin.castSucc))).liftAt 1 0).castLE
        le_rfl ⊓ ((tnNumeralFormulaAt (Fin.last k) n ⊓
          (tnSucc (&(Fin.last k)) =' &(Fin.castSucc x))).liftAt 1 0).castLE le_rfl) ⟹
      ⊥).all.imp ⊥ = _
    rw [liftAt_one_zero_tnLt_last_castSucc, hinner]; rfl

private lemma primrec_varOdd : Primrec fun k ↦ varCode (2 * k + 1) :=
  primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

private def tnLtLastCastCode (m u : ℕ) : ℕ :=
  relCode 2 0 (Encodable.encode [varCode (2 * m + 1), varCode (2 * u + 1)])

private lemma primrec₂_tnLtLastCastCode : Primrec₂ tnLtLastCastCode :=
  (primrec_relCode.comp ((Primrec.const (2, 0)).pair (Primrec.encode.comp
    (Primrec.list_cons.comp (primrec_varOdd.comp Primrec.fst)
      (Primrec.list_cons.comp (primrec_varOdd.comp Primrec.snd) (Primrec.const [])))))).to₂

private def tnNumWrapCode (m u inner : ℕ) : ℕ :=
  exCode (andCode (tnLtLastCastCode m u) (andCode inner
    (equalCode (funcCode 1 1 (Encodable.encode [varCode (2 * m + 1)])) (varCode (2 * u + 1)))))

private lemma primrec_tnNumWrapCode :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ tnNumWrapCode p.1.1 p.1.2 p.2 :=
  primrec_exCode.comp (primrec₂_andCode.comp
    (primrec₂_tnLtLastCastCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (primrec₂_andCode.comp Primrec.snd (primrec₂_equalCode.comp
      (primrec_funcCode.comp ((Primrec.const (1, 1)).pair (Primrec.encode.comp
        (Primrec.list_cons.comp (primrec_varOdd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.const [])))))
      (primrec_varOdd.comp (Primrec.snd.comp Primrec.fst)))))

private def tnNumCodeAux (k x n : ℕ) : ℕ → ℕ
  | 0 => allCode (impCode (tnLtLastCastCode (k + n) (if n = 0 then x else k + n - 1)) falsumCode)
  | j + 1 =>
    let m := k + n - (j + 1)
    tnNumWrapCode m (if n = j + 1 then x else m - 1) (tnNumCodeAux k x n j)

private lemma tnNumCodeAux_shift (k x n j : ℕ) (hj : j ≤ n) :
    tnNumCodeAux k x (n + 1) j = tnNumCodeAux (k + 1) k n j := by
  induction j with
  | zero =>
    simp only [tnNumCodeAux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs with hn <;> [subst hn; skip] <;> [rfl; congr 3 <;> omega]
  | succ j ih =>
    rw [tnNumCodeAux, tnNumCodeAux, ih (Nat.le_of_succ_le hj)]
    have hneq : n + 1 ≠ j + 1 := by omega
    simp only [hneq, ↓reduceIte]; split_ifs with hnj <;> [congr 1 <;> omega; congr 1 <;> omega]

private lemma encodeBoundedFormula_tnNumeralFormulaAt :
    ∀ (n k : ℕ) (x : Fin k),
      Language.encodeBoundedFormula (tnNumeralFormulaAt x n) = tnNumCodeAux k x.val n n
  | 0, k, x => by
    rw [tnNumeralFormulaAt_zero, tnBdAllLt_def, tnNumCodeAux,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [Nat.add_zero, tnLt_def, Relations.boundedFormula₂, Relations.boundedFormula]; rfl
  | n + 1, k, x => by
    rw [tnNumeralFormulaAt_succ, tnBdExLt_def, tnNumCodeAux,
      tnNumCodeAux_shift k x.val n n le_rfl]
    simp only [↓reduceIte, Nat.add_sub_cancel, encodeBoundedFormula_ex, encodeBoundedFormula_inf,
      encodeBoundedFormula_tnNumeralFormulaAt n (k + 1) (Fin.last k), Fin.val_last]; rfl

/-- For every fixed scope `m` and variable `x : Fin m`, the Gödel code map
`n ↦ Language.encodeBoundedFormula (tnNumeralFormulaAt x n)` is primitive recursive. -/
theorem primrec_encodeBoundedFormula_tnNumeralFormulaAt {m : ℕ} (x : Fin m) :
    Primrec fun n ↦ Language.encodeBoundedFormula (tnNumeralFormulaAt x n) := by
  let g : ℕ → ℕ × ℕ := fun n ↦ (0,
    allCode (impCode (tnLtLastCastCode (m + n) (if n = 0 then x.val else m + n - 1)) falsumCode))
  let h : ℕ → ℕ × ℕ → ℕ × ℕ := fun n p ↦
    let m' := m + n - (p.1 + 1)
    (p.1 + 1, tnNumWrapCode m' (if n = p.1 + 1 then x.val else m' - 1) p.2)
  have hg : Primrec g := (Primrec.const 0).pair (primrec_allCode.comp (primrec₂_impCode.comp
    (primrec₂_tnLtLastCastCode.comp (Primrec.nat_add.comp (Primrec.const m) Primrec.id)
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const x.val)
        (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.const m) Primrec.id)
          (Primrec.const 1)))) (Primrec.const falsumCode)))
  have hh : Primrec₂ h := by
    refine (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair ?_
    have hn : Primrec fun q : ℕ × ℕ × ℕ ↦ q.1 := Primrec.fst
    have hm' := Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.const m) hn)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
    have hu := Primrec.ite (Primrec.eq.comp hn (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const x.val) (Primrec.nat_sub.comp hm' (Primrec.const 1))
    exact (primrec_tnNumWrapCode.comp ((hm'.pair hu).pair (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.snd.comp (Primrec.nat_iterate Primrec.id hg hh)).of_eq fun n ↦ ?_
  rw [encodeBoundedFormula_tnNumeralFormulaAt]
  have haux : ∀ j, (h n)^[j] (g n) = (j, tnNumCodeAux m x.val n j) := fun j ↦ by
    induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
  change ((h n)^[n] (g n)).2 = _; rw [haux n]

private def familyIdxToFront (D : ℕ) (i : Fin (D + 3)) : Fin (D + 3) :=
  if _ : i.val < D + 1 then ⟨i.val + 2, by omega⟩ else ⟨i.val - (D + 1), by omega⟩

private def frontToFamilyIdx (D : ℕ) (j : Fin (D + 3)) : Fin (D + 3) :=
  if _ : j.val < 2 then ⟨j.val + D + 1, by omega⟩ else ⟨j.val - 2, by omega⟩

private lemma frontToFamilyIdx_left_inv (D : ℕ) (i : Fin (D + 3)) :
    frontToFamilyIdx D (familyIdxToFront D i) = i := by
  have hi := i.isLt; apply Fin.ext; dsimp only [familyIdxToFront, frontToFamilyIdx]
  by_cases h1 : i.val < D + 1
  · simp [h1]
  · have h2 : i.val - (D + 1) < 2 := by omega
    simp [h1, h2]; omega

/-- Fixed pure $\Delta_0$ matrix body compiled once from a unary arithmetic formula `φ`, with
variables `(x, w, B₀, ..., B_D)`. -/
def pureSigma1FamilyBody (φ : Language.arithmetic.BoundedFormula Empty 1) :
    Language.tn.BoundedFormula Empty (delta0TowerDepth (orderSigma1ToDelta0 φ) + 3) :=
  let Δ := orderSigma1ToDelta0 φ; let D := delta0TowerDepth Δ
  (tnLt (&(Fin.natAdd (D + 1) (0 : Fin 2))) (&(Fin.castAdd 2 (0 : Fin (D + 1)))) ⊓
    tnLt (&(Fin.natAdd (D + 1) (1 : Fin 2))) (&(Fin.castAdd 2 (0 : Fin (D + 1)))) ⊓
    towerFormula D 2 ⊓ compileOrderDelta0Body D 0 Δ).substBound
    (fun i ↦ Term.var (.inr (familyIdxToFront D i)))

theorem isPureDelta0_pureSigma1FamilyBody (φ : Language.arithmetic.BoundedFormula Empty 1) :
    (pureSigma1FamilyBody φ).IsPureDelta0 := by
  rw [pureSigma1FamilyBody]
  exact (((IsPureDelta0.varLt _ _).inf (.varLt _ _)).inf (isPureDelta0_towerFormula _ 2)).inf
    (isPureDelta0_compileOrderDelta0Body _ 0 _) |>.substBound_var _

/-- Compiles any unary formula `φ` of `Language.arithmetic` into a computable family
`ℕ → PureSigma1Sentence` by conjoining `tnNumeralFormulaAt 0 n` with `pureSigma1FamilyBody φ`. -/
def pureSigma1Family (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    PureSigma1Sentence :=
  { arity := delta0TowerDepth (orderSigma1ToDelta0 φ) + 3
    body := tnNumeralFormulaAt (0 : Fin (delta0TowerDepth (orderSigma1ToDelta0 φ) + 3)) n ⊓
      pureSigma1FamilyBody φ
    isPure := (isPureDelta0_tnNumeralFormulaAt 0 n).inf (isPureDelta0_pureSigma1FamilyBody φ) }

theorem pureSigma1Family_def (φ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    pureSigma1Family φ n =
      { arity := delta0TowerDepth (orderSigma1ToDelta0 φ) + 3
        body := tnNumeralFormulaAt (0 : Fin (delta0TowerDepth (orderSigma1ToDelta0 φ) + 3)) n ⊓
          pureSigma1FamilyBody φ
        isPure := (isPureDelta0_tnNumeralFormulaAt 0 n).inf
          (isPureDelta0_pureSigma1FamilyBody φ) } := by rw [pureSigma1Family]

/-- Correctness in `ℕ` for `pureSigma1Family`: whenever `φ` is `IsOrderSigma1`,
`(pureSigma1Family φ n).toSentence` holds in `ℕ` iff `φ` holds at `n`. -/
theorem pureSigma1Family_nat_models_iff
    {φ : Language.arithmetic.BoundedFormula Empty 1} (hφ : φ.IsOrderSigma1) (n : ℕ) :
    (ℕ ⊨ (pureSigma1Family φ n).toSentence) ↔ φ.Realize Empty.elim ![n] := by
  let Δ := orderSigma1ToDelta0 φ; let D := delta0TowerDepth Δ
  have hΔ : Δ.IsOrderDelta0 := isOrderDelta0_orderSigma1ToDelta0 hφ
  rw [pureSigma1Family_def, PureSigma1Sentence.realize_toSentence_iff]; dsimp only
  rw [pureSigma1FamilyBody]
  simp only [BoundedFormula.realize_inf, realize_tnNumeralFormulaAt_iff, realize_substBound,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, realize_tnLt, relMap_tn_nat_lt,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_towerFormula_iff]
  constructor
  · rintro ⟨ys, hyn, ⟨⟨⟨hxB, hwB⟩, hB⟩, hbody⟩⟩
    let env : Fin (D + 1 + 2) → ℕ := fun i ↦ ys (familyIdxToFront D i)
    have hcomp := (realize_compileOrderDelta0Body_iff hΔ 0 env hB (Nat.zero_add _).le
      (fun i ↦ by fin_cases i <;> [exact hxB; exact hwB])).mp hbody
    have heq2 : (fun i : Fin 2 ↦ env (Fin.natAdd (D + 1) i)) =
        Fin.snoc ![n] (env (Fin.natAdd (D + 1) (1 : Fin 2))) := by
      ext i; fin_cases i; exacts [by simpa [env, familyIdxToFront] using hyn, rfl]
    exact (realize_orderSigma1ToDelta0_iff hφ ![n]).mpr ⟨_, heq2 ▸ hcomp⟩
  · intro hφn; obtain ⟨w, hw⟩ := (realize_orderSigma1ToDelta0_iff hφ ![n]).mp hφn
    obtain ⟨env, happ, hlt, hB, hbody⟩ := exists_tower_env_of_realize hΔ hw (max n w + 1)
      (fun i ↦ by fin_cases i <;> [exact Nat.lt_of_le_of_lt (le_max_left n w) (Nat.lt_succ_self _);
        exact Nat.lt_of_le_of_lt (le_max_right n w) (Nat.lt_succ_self _)])
    let ys : Fin (D + 3) → ℕ := fun j ↦ env (frontToFamilyIdx D j)
    have hcomp_env : (fun i : Fin (D + 1 + 2) ↦ ys (familyIdxToFront D i)) = env := by
      ext i; simp [ys, frontToFamilyIdx_left_inv]
    refine ⟨ys, ?_, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · simp only [ys, frontToFamilyIdx, Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte, zero_add]
      exact happ 0
    · change (fun i ↦ ys (familyIdxToFront D i)) _ < (fun i ↦ ys (familyIdxToFront D i)) _
      rw [hcomp_env]; exact hlt 0
    · change (fun i ↦ ys (familyIdxToFront D i)) _ < (fun i ↦ ys (familyIdxToFront D i)) _
      rw [hcomp_env]; exact hlt 1
    · change IsWitnessTower D (fun j ↦ (fun i ↦ ys (familyIdxToFront D i)) (Fin.castAdd 2 j))
      rw [hcomp_env]; exact hB
    · change (compileOrderDelta0Body D 0 Δ).Realize Empty.elim (fun i ↦ ys (familyIdxToFront D i))
      rw [hcomp_env]; exact hbody

private def tnBdExLtZeroPrefixCode : ℕ → ℕ → ℕ
  | 0, c => c
  | k + 1, c => tnBdExLtZeroPrefixCode k (exCode (andCode
      (relCode 2 0 (Encodable.encode [varCode (2 * (k + 1) + 1), varCode 1])) c))

private lemma primrec_tnBdExLtZeroPrefixCode (k : ℕ) : Primrec (tnBdExLtZeroPrefixCode k) := by
  induction k with
  | zero => exact Primrec.id
  | succ _ ih =>
    exact ih.comp (primrec_exCode.comp (primrec₂_andCode.comp (Primrec.const _) Primrec.id))

private lemma encodeBoundedFormula_tnBdExLtZeroPrefix :
    ∀ {k : ℕ} (φ : Language.tn.BoundedFormula Empty (k + 1)),
      Language.encodeBoundedFormula (tnBdExLtZeroPrefix φ) =
        tnBdExLtZeroPrefixCode k (Language.encodeBoundedFormula φ)
  | 0, _ => rfl
  | k + 1, φ => by
    rw [tnBdExLtZeroPrefix, encodeBoundedFormula_tnBdExLtZeroPrefix, tnBdExLtZeroPrefixCode,
      tnBdExLt_def, encodeBoundedFormula_ex, encodeBoundedFormula_inf]; congr 2

/-- For every unary formula `φ` of `Language.arithmetic`, the Gödel codes of the bracket axioms
`(pureSigma1Family φ n).bracketAxiom` form a computable function of `n`. -/
theorem computable_encodeSentence_pureSigma1Family_bracketAxiom
    (φ : Language.arithmetic.BoundedFormula Empty 1) :
    Computable fun n ↦ Language.encodeSentence (pureSigma1Family φ n).bracketAxiom := by
  let D := delta0TowerDepth (orderSigma1ToDelta0 φ)
  let cPure := Language.encodeBoundedFormula ((pureSigma1FamilyBody φ).liftAt 1 0)
  have hprim : Primrec fun n ↦ exCode (tnBdExLtZeroPrefixCode (D + 3) (andCode
      (Language.encodeBoundedFormula (tnNumeralFormulaAt (1 : Fin (D + 4)) n)) cPure)) :=
    primrec_exCode.comp ((primrec_tnBdExLtZeroPrefixCode (D + 3)).comp
      (primrec₂_andCode.comp (primrec_encodeBoundedFormula_tnNumeralFormulaAt 1)
        (Primrec.const cPure)))
  refine hprim.to_comp.of_eq fun n ↦ ?_
  rw [pureSigma1Family_def, PureSigma1Sentence.bracketAxiom_def, Language.encodeSentence_def,
    Language.encodeFormula_def, encodeBoundedFormula_ex, encodeBoundedFormula_tnBdExLtZeroPrefix]
  have hlift : (tnNumeralFormulaAt (0 : Fin (D + 3)) n ⊓ pureSigma1FamilyBody φ).liftAt 1 0 =
      tnNumeralFormulaAt (1 : Fin (D + 4)) n ⊓ (pureSigma1FamilyBody φ).liftAt 1 0 := by
    change (tnNumeralFormulaAt (0 : Fin _) n).liftAt 1 0 ⊓ (pureSigma1FamilyBody φ).liftAt 1 0 = _
    rw [liftAt_one_zero_tnNumeralFormulaAt (0 : Fin _) n]; rfl
  rw [hlift, encodeBoundedFormula_inf]

/-- **Universal Pure-$\Sigma_1$ Bracket Compilation of Computably Enumerable Predicates**: every
`REPred P` on `ℕ` is represented in `ℕ` by a sequence of `PureSigma1Sentence`s whose bracket
axioms have computable Gödel codes. -/
theorem exists_computable_bracketFamily_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    ∃ f : ℕ → PureSigma1Sentence,
      (Computable fun n ↦ Language.encodeSentence (f n).bracketAxiom) ∧
      ∀ n : ℕ, (ℕ ⊨ (f n).toSentence) ↔ P n := by
  obtain ⟨φ, hφ_s1, hφ⟩ := exists_isOrderSigma1_of_rePred hP
  exact ⟨pureSigma1Family φ, computable_encodeSentence_pureSigma1Family_bracketAxiom φ,
    fun n ↦ (pureSigma1Family_nat_models_iff hφ_s1 n).trans (hφ n)⟩

/-- Concrete non-empty, non-trivial pure-$\Sigma_1$ bracket-axiom family witnessing
`Nat.Partrec.diagonalHaltingSet`: true instances yield finite models of `(f n).bracketTheory`,
while false instances yield `(f n).bracketTheory`-interpretations of `theoryR`. -/
theorem exists_computable_bracketFamily_diagonalHaltingSet :
    ∃ f : ℕ → PureSigma1Sentence,
      (Computable fun n ↦ Language.encodeSentence (f n).bracketAxiom) ∧
      (∀ n : ℕ, (ℕ ⊨ (f n).toSentence) ↔ n ∈ Nat.Partrec.diagonalHaltingSet) ∧
      (∃ n : ℕ, ∃ m : ℕ, Fin (m + 1) ⊨ (f n).bracketTheory) ∧
      (∃ n : ℕ, (f n).bracketTheory.InterpretsVia theoryR tnToArithInterp) := by
  have hc := Nat.Partrec.isOneOneComplete_diagonalHaltingSet
  obtain ⟨f, hcomp, hf⟩ := exists_computable_bracketFamily_of_rePred hc.rePred
  refine ⟨f, hcomp, hf, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hc.isManyOneComplete.exists_pos
    exact ⟨n, exists_finSucc_models_bracketTheory_of_nat_models (f n) ((hf n).mpr hn)⟩
  · obtain ⟨n, hn⟩ := hc.isManyOneComplete.exists_neg
    exact ⟨n, PureSigma1Sentence.bracketTheory_interpretsVia_theoryR_of_not_nat_models
      (f n) (mt (hf n).mp hn)⟩

end ComputableFamilies

end Arithmetic
end FirstOrder
