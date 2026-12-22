module

public import PaperLib.Analysis.AnalyticOMinimality.ModelField
public import PaperLib.Analysis.AnalyticOMinimality.ModelValuation

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# First-Order Derivatives and Log-Derivative Bounds in $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Develops first-order quantifier/limit/derivative combinators for `Real.anPowerBotLang`,
Skolemization at `+∞` (`Real.exists_term_skolem_atTop`), and the three real-analytic obstructions
that drive the valuation property for $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$:

1. `Real.exists_uniform_logDeriv_bound`: uniform bound on positive logarithmic derivatives
   $y f'(y) / f(y)$ across `anPowerBotLang`-term families on intervals $(x, 2x)$.
2. `Real.mem_rat_of_forall_logDeriv_near`: if $y f'(y) / f(y)$ can be kept arbitrarily close to
   $r \in \mathbb{R}$ on arbitrarily wide intervals $(x, M x)$, then $r \in \mathbb{Q}$.
3. `Real.not_forall_deriv_inv_near`: $y f'(y)$ cannot be kept arbitrarily close to a positive
   constant $c$ on arbitrarily wide multiplicative intervals $(x, M x)$ (since that would define
   $\exp$, contradicting polynomial boundedness of $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$).
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter Set

/-! ### 1. First-Order Quantifier, Limit, and Derivative Combinators -/

/-- Single universal quantifier over `Unit` on an `anPowerBotLang`-formula. -/
noncomputable def anBotForall {α : Type*} (φ : anPowerBotLang.Formula (α ⊕ Unit)) :
    anPowerBotLang.Formula α :=
  φ.iAlls Unit

/-- Single existential quantifier over `Unit` on an `anPowerBotLang`-formula. -/
noncomputable def anBotExists {α : Type*} (φ : anPowerBotLang.Formula (α ⊕ Unit)) :
    anPowerBotLang.Formula α :=
  φ.iExs Unit

/-- Formula `|t| ≤ r` encoded as `t ≤ r ∧ -t ≤ r`. -/
noncomputable def anBotAbsLeForm {α : Type*} (t r : anPowerBotLang.Term α) :
    anPowerBotLang.Formula α :=
  anBotLeForm t r ⊓ anBotLeForm (anBotNegTerm t) r

/-- Formula `|t| < r` encoded as `t < r ∧ -t < r`. -/
noncomputable def anBotAbsLtForm {α : Type*} (t r : anPowerBotLang.Term α) :
    anPowerBotLang.Formula α :=
  anBotLtForm t r ⊓ anBotLtForm (anBotNegTerm t) r

/-- Evaluate a parameter-plus-one-variable term `t : Term (Fin n ⊕ Fin 1)` at `(u, x)`. -/
noncomputable def evalTerm {N : Type*} [anPowerBotLang.Structure N] {n : ℕ}
    (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → N) (x : N) : N :=
  t.realize (Sum.elim u ![x])

@[simp] lemma evalTerm_neg {N : Type*} [anPowerBotLang.Structure N] {n : ℕ}
    (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → N) (x : N) :
    evalTerm (anBotNegTerm t) u x = mNeg (evalTerm t u x) := by
  simp [evalTerm]

@[simp] lemma evalTerm_inv {N : Type*} [anPowerBotLang.Structure N] {n : ℕ}
    (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → N) (x : N) :
    evalTerm (anBotInvTerm t) u x = mInv (evalTerm t u x) := by
  simp [evalTerm]

@[simp] lemma evalTerm_mul {N : Type*} [anPowerBotLang.Structure N] {n : ℕ}
    (t₁ t₂ : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → N) (x : N) :
    evalTerm (anBotMulTerm t₁ t₂) u x = mMul (evalTerm t₁ u x) (evalTerm t₂ u x) := by
  simp [evalTerm]

@[simp] lemma evalTerm_pow {N : Type*} [anPowerBotLang.Structure N] {n : ℕ}
    (q : ℚ) (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → N) (x : N) :
    evalTerm (anBotPowTerm q t) u x = mPow q (evalTerm t u x) := by
  simp [evalTerm]

@[simp] lemma evalTerm_var_inr {N : Type*} [anPowerBotLang.Structure N] {n : ℕ}
    (u : Fin n → N) (x : N) :
    evalTerm (Term.var (Sum.inr 0)) u x = x := rfl

@[simp] lemma evalTerm_const {N : Type*} [anPowerBotLang.Structure N] {n : ℕ}
    (r : ℝ) (u : Fin n → N) (x : N) :
    evalTerm (anBotConstTerm r) u x = mConst r := by
  simp [evalTerm]

@[simp] lemma realize_anBotForall {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (φ : anPowerBotLang.Formula (α ⊕ Unit)) (v : α → N) :
    (anBotForall φ).Realize v ↔ ∀ x : N, φ.Realize (Sum.elim v fun _ ↦ x) := by
  rw [anBotForall, Formula.realize_iAlls]
  refine ⟨fun h x ↦ h (fun _ ↦ x), fun h f ↦ ?_⟩
  have hf : f = fun _ ↦ f () := funext fun u ↦ by cases u; rfl
  rw [hf]
  exact h (f ())

@[simp] lemma realize_anBotExists {N : Type*} [anPowerBotLang.Structure N] {α : Type*}
    (φ : anPowerBotLang.Formula (α ⊕ Unit)) (v : α → N) :
    (anBotExists φ).Realize v ↔ ∃ x : N, φ.Realize (Sum.elim v fun _ ↦ x) := by
  rw [anBotExists, Formula.realize_iExs]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f (), ?_⟩, fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩⟩
  have hfeq : f = fun _ ↦ f () := funext fun u ↦ by cases u; rfl
  rwa [← hfeq]

@[simp] lemma realize_anBotAbsLeForm {N : Type*} [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] {α : Type*} (t r : anPowerBotLang.Term α) (v : α → N) :
    (anBotAbsLeForm t r).Realize v ↔ mLe (mAbs (t.realize v)) (r.realize v) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  simp only [anBotAbsLeForm, Formula.realize_inf, realize_anBotLeForm, realize_anBotNegTerm]
  change (t.realize v ≤ r.realize v ∧ -t.realize v ≤ r.realize v) ↔
    mAbs (t.realize v) ≤ r.realize v
  rw [mAbs_eq_abs, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩

@[simp] lemma realize_anBotAbsLtForm {N : Type*} [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] {α : Type*} (t r : anPowerBotLang.Term α) (v : α → N) :
    (anBotAbsLtForm t r).Realize v ↔ mLt (mAbs (t.realize v)) (r.realize v) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  simp only [anBotAbsLtForm, Formula.realize_inf, realize_anBotLtForm, realize_anBotNegTerm]
  change (t.realize v < r.realize v ∧ -t.realize v < r.realize v) ↔
    mAbs (t.realize v) < r.realize v
  rw [mAbs_eq_abs, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩

lemma realize_anBotAbsLeForm_real {α : Type*} (t r : anPowerBotLang.Term α) (v : α → ℝ) :
    (anBotAbsLeForm t r).Realize v ↔ |t.realize v| ≤ r.realize v := by
  simp only [anBotAbsLeForm, Formula.realize_inf, realize_anBotLeForm, realize_anBotNegTerm,
    mLe_real, mNeg_real, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩

lemma realize_anBotAbsLtForm_real {α : Type*} (t r : anPowerBotLang.Term α) (v : α → ℝ) :
    (anBotAbsLtForm t r).Realize v ↔ |t.realize v| < r.realize v := by
  simp only [anBotAbsLtForm, Formula.realize_inf, realize_anBotLtForm, realize_anBotNegTerm,
    mLt_real, mNeg_real, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩

/-- Complete-theory transfer of sentences between `ℝ` and any model `N ⊨ anPowerBotTheory`. -/
theorem anBot_transfer_iff {N : Type*} [anPowerBotLang.Structure N] [hN : N ⊨ anPowerBotTheory]
    (σ : anPowerBotLang.Sentence) : N ⊨ σ ↔ ℝ ⊨ σ := by
  constructor
  · intro hNs
    by_contra hRs
    have hnotR : ℝ ⊨ σ.not := by simpa using hRs
    have hnotN : N ⊨ σ.not := hN.realize_of_mem σ.not hnotR
    exact (by simpa using hnotN : ¬ N ⊨ σ) hNs
  · intro hRs
    exact hN.realize_of_mem σ hRs

/-- First-order formula asserting `Tendsto (fun M ↦ F(v, M)) atTop (𝓝 (L v))` via `ε`–`M₀`. -/
noncomputable def anBotTendstoAtTopForm {α : Type*} (F : anPowerBotLang.Term (α ⊕ Unit))
    (L : anPowerBotLang.Term α) : anPowerBotLang.Formula α :=
  let β₁ := α ⊕ Unit
  let β₂ := β₁ ⊕ Unit
  let β₃ := β₂ ⊕ Unit
  let epsT : anPowerBotLang.Term β₃ := Term.var (Sum.inl (Sum.inl (Sum.inr ())))
  let m0T : anPowerBotLang.Term β₃ := Term.var (Sum.inl (Sum.inr ()))
  let mT : anPowerBotLang.Term β₃ := Term.var (Sum.inr ())
  let fT : anPowerBotLang.Term β₃ :=
    F.relabel (Sum.elim (fun a ↦ Sum.inl (Sum.inl (Sum.inl a))) (fun _ ↦ Sum.inr ()))
  let lT : anPowerBotLang.Term β₃ :=
    L.relabel (fun a ↦ Sum.inl (Sum.inl (Sum.inl a)))
  anBotForall <|
    (anBotLtForm (anBotConstTerm 0) (Term.var (Sum.inr ()))).imp <|
      anBotExists <|
        anBotForall <|
          (anBotLtForm m0T mT).imp (anBotAbsLtForm (anBotSubTerm fT lT) epsT)

@[simp] lemma realize_anBotTendstoAtTopForm_real {α : Type*} (F : anPowerBotLang.Term (α ⊕ Unit))
    (L : anPowerBotLang.Term α) (v : α → ℝ) :
    (anBotTendstoAtTopForm F L).Realize v ↔
      Tendsto (fun M : ℝ ↦ F.realize (Sum.elim v fun _ ↦ M)) atTop (𝓝 (L.realize v)) := by
  simp only [anBotTendstoAtTopForm, realize_anBotForall, Formula.realize_imp, realize_anBotLtForm,
    realize_anBotConstTerm, Term.realize_var, Sum.elim_inr, mConst_real, mLt_real,
    realize_anBotExists, realize_anBotAbsLtForm_real, realize_anBotSubTerm, mSub_real,
    Term.realize_relabel, Sum.elim_inl]
  have hF : ∀ (ε M₀ M : ℝ),
      F.realize ((Sum.elim (Sum.elim (Sum.elim v fun _ : Unit ↦ ε) fun _ : Unit ↦ M₀)
          fun _ : Unit ↦ M) ∘
        Sum.elim (fun a ↦ Sum.inl (Sum.inl (Sum.inl a))) (fun _ : Unit ↦ Sum.inr ())) =
      F.realize (Sum.elim v fun _ : Unit ↦ M) := fun ε M₀ M ↦
    congrArg F.realize (funext fun x ↦ by rcases x with a | ⟨⟩ <;> rfl)
  have hL : ∀ (ε M₀ M : ℝ),
      L.realize ((Sum.elim (Sum.elim (Sum.elim v fun _ : Unit ↦ ε) fun _ : Unit ↦ M₀)
          fun _ : Unit ↦ M) ∘
        fun a ↦ Sum.inl (Sum.inl (Sum.inl a))) = L.realize v := fun ε M₀ M ↦
    congrArg L.realize (funext fun _ ↦ rfl)
  simp_rw [hF, hL, Metric.tendsto_atTop, Real.dist_eq]
  constructor
  · intro h ε hε
    obtain ⟨M₀, hM₀⟩ := h ε hε
    exact ⟨M₀ + 1, fun M hM ↦ hM₀ M (by linarith)⟩
  · intro h ε hε
    obtain ⟨M₀, hM₀⟩ := h ε hε
    exact ⟨M₀, fun M hM ↦ hM₀ M hM.le⟩

/-- First-order formula asserting that `d` is the derivative of `x ↦ evalTerm t u x` at `x`.
Free variables: `Sum.inl (Sum.inl i)` = `u i`, `Sum.inl (Sum.inr 0)` = `x`, `Sum.inr 0` = `d`. -/
noncomputable def hasModelDerivAtForm {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) :
    anPowerBotLang.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1) :=
  let α := (Fin n ⊕ Fin 1) ⊕ Fin 1
  let β₁ := α ⊕ Unit
  let β₂ := β₁ ⊕ Unit
  let β₃ := β₂ ⊕ Unit
  let tAt : anPowerBotLang.Term β₃ → anPowerBotLang.Term β₃ := fun s ↦
    t.subst (Sum.elim (fun i ↦ Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))
      (fun _ ↦ s))
  let xT : anPowerBotLang.Term β₃ := Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))))
  let dT : anPowerBotLang.Term β₃ := Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))))
  let epsT : anPowerBotLang.Term β₃ := Term.var (Sum.inl (Sum.inl (Sum.inr ())))
  let deltaT : anPowerBotLang.Term β₃ := Term.var (Sum.inl (Sum.inr ()))
  let hT : anPowerBotLang.Term β₃ := Term.var (Sum.inr ())
  let rightDiff : anPowerBotLang.Term β₃ :=
    anBotSubTerm (anBotSubTerm (tAt (anBotAddTerm xT hT)) (tAt xT)) (anBotMulTerm dT hT)
  let leftDiff : anPowerBotLang.Term β₃ :=
    anBotAddTerm (anBotSubTerm (tAt (anBotSubTerm xT hT)) (tAt xT)) (anBotMulTerm dT hT)
  anBotForall <|
    (anBotLtForm (anBotConstTerm 0) (Term.var (Sum.inr ()))).imp <|
      anBotExists <|
        anBotLtForm (anBotConstTerm 0) (Term.var (Sum.inr ())) ⊓
          (anBotForall <|
            (anBotLtForm (anBotConstTerm 0) hT ⊓ anBotLtForm hT deltaT).imp
              (anBotAbsLeForm rightDiff (anBotMulTerm epsT hT) ⊓
                anBotAbsLeForm leftDiff (anBotMulTerm epsT hT)))

/-- Semantic predicate that `evalTerm t u` has first-order derivative `d` at `x` in `N`. -/
def HasModelDerivAt {N : Type*} [anPowerBotLang.Structure N] {n : ℕ}
    (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → N) (d x : N) : Prop :=
  (hasModelDerivAtForm t).Realize (Sum.elim (Sum.elim u ![x]) ![d])

lemma hasModelDerivAt_iff {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]
    {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → N) (d x : N) :
    HasModelDerivAt t u d x ↔
      ∀ ε : N, mLt (mConst 0) ε →
        ∃ δ : N, mLt (mConst 0) δ ∧
          ∀ h : N, mLt (mConst 0) h → mLt h δ →
            mLe (mAbs (mSub (mSub (evalTerm t u (mAdd x h)) (evalTerm t u x)) (mMul d h)))
              (mMul ε h) ∧
            mLe (mAbs (mAdd (mSub (evalTerm t u (mSub x h)) (evalTerm t u x)) (mMul d h)))
              (mMul ε h) := by
  simp only [HasModelDerivAt, hasModelDerivAtForm, realize_anBotForall, Formula.realize_imp,
    realize_anBotLtForm, realize_anBotConstTerm, Term.realize_var, Sum.elim_inr,
    realize_anBotExists, Formula.realize_inf, realize_anBotAbsLeForm, realize_anBotAddTerm,
    realize_anBotSubTerm, realize_anBotMulTerm, Term.realize_subst, Sum.elim_inl]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦
    exists_congr fun δ ↦ and_congr_right fun _ ↦
      forall_congr' fun h ↦ ?_
  have ht1 : t.realize (fun a ↦
      (Sum.elim (fun i ↦ Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))
        (fun _ ↦ anBotAddTerm
          (Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))))))
          (Term.var (Sum.inr ()))) a).realize
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim u ![x]) ![d]) fun _ : Unit ↦ ε)
          fun _ : Unit ↦ δ) fun _ : Unit ↦ h)) = evalTerm t u (mAdd x h) := by
    rw [evalTerm]; congr 1; ext (i | j)
    · rfl
    · fin_cases j; simp
  have ht0 : t.realize (fun a ↦
      (Sum.elim (fun i ↦ (Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) :
          anPowerBotLang.Term _))
        (fun _ ↦ Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))))) a).realize
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim u ![x]) ![d]) fun _ : Unit ↦ ε)
          fun _ : Unit ↦ δ) fun _ : Unit ↦ h)) = evalTerm t u x := by
    rw [evalTerm]; congr 1; ext (i | j)
    · rfl
    · fin_cases j; rfl
  have ht2 : t.realize (fun a ↦
      (Sum.elim (fun i ↦ Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))
        (fun _ ↦ anBotSubTerm
          (Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))))))
          (Term.var (Sum.inr ()))) a).realize
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim u ![x]) ![d]) fun _ : Unit ↦ ε)
          fun _ : Unit ↦ δ) fun _ : Unit ↦ h)) = evalTerm t u (mSub x h) := by
    rw [evalTerm]; congr 1; ext (i | j)
    · rfl
    · fin_cases j; simp
  rw [ht1, ht0, ht2]
  exact and_imp

/-- The standard real line `ℝ` models `Real.anPowerBotTheory`. -/
lemma real_models_anPowerBotTheory : ℝ ⊨ anPowerBotTheory := by
  rw [Theory.model_iff]
  exact fun _ hσ ↦ mem_realExpansionTheory_iff.mp hσ

lemma realize_subst_evalTerm {N : Type*} [anPowerBotLang.Structure N]
    {n : ℕ} {β : Type*} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (uT : Fin n → anPowerBotLang.Term β) (xT : anPowerBotLang.Term β) (v : β → N) :
    (t.subst (Sum.elim uT (fun _ ↦ xT))).realize v =
      evalTerm t (fun i ↦ (uT i).realize v) (xT.realize v) := by
  rw [Term.realize_subst, evalTerm]
  congr 1; ext (i | j)
  · rfl
  · fin_cases j; rfl

@[simp] lemma realize_subst_hasModelDerivAtForm {N : Type*} [anPowerBotLang.Structure N]
    {n : ℕ} {β : Type*} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (uT : Fin n → anPowerBotLang.Term β) (xT dT : anPowerBotLang.Term β) (v : β → N) :
    Formula.Realize ((hasModelDerivAtForm t).subst
      (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ dT))) v ↔
      HasModelDerivAt t (fun i ↦ (uT i).realize v) (dT.realize v) (xT.realize v) := by
  change ((hasModelDerivAtForm t).subst _).Realize v Fin.elim0 ↔ _
  rw [BoundedFormula.realize_subst, HasModelDerivAt]
  refine iff_of_eq (congrArg (hasModelDerivAtForm t).Realize ?_)
  ext ((i | j) | k)
  · rfl
  · fin_cases j; rfl
  · fin_cases k; rfl

@[simp] lemma mAbs_real (x : ℝ) : mAbs x = |x| := by
  have _ : ℝ ⊨ anPowerBotTheory := real_models_anPowerBotTheory
  exact (mConst_abs (N := ℝ) x).symm

/-- On `ℝ`, `HasModelDerivAt t u d x` is equivalent to `HasDerivAt (evalTerm t u) d x`. -/
@[simp] theorem hasModelDerivAt_real_iff {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → ℝ) (d x : ℝ) :
    HasModelDerivAt t u d x ↔ HasDerivAt (evalTerm t u) d x := by
  have _ : ℝ ⊨ anPowerBotTheory := real_models_anPowerBotTheory
  rw [hasModelDerivAt_iff, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  simp only [mConst_real, mLt_real, mLe_real, mAdd_real, mSub_real, mMul_real, mAbs_real,
    Real.dist_eq, sub_zero, smul_eq_mul, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun k hk0 hkδ ↦ ?_⟩
    rcases lt_or_gt_of_ne hk0 with hkn | hkp
    · have hpos : 0 < -k := neg_pos.mpr hkn
      have hlt : -k < δ := by simpa [abs_of_neg hkn] using hkδ
      have hb := (hbound (-k) hpos hlt).2
      have hsub : x - -k = x + k := by ring
      rw [hsub] at hb
      have hdiv : |k⁻¹ * (evalTerm t u (x + k) - evalTerm t u x) - d| ≤ ε / 2 := by
        have h1 : k⁻¹ * (evalTerm t u (x + k) - evalTerm t u x) - d =
            -((evalTerm t u (x + k) - evalTerm t u x + d * -k) / (-k)) := by
          field_simp [hkn.ne]
          ring
        rw [h1, abs_neg, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        exact hb
      linarith
    · have hlt : k < δ := by simpa [abs_of_pos hkp] using hkδ
      have hb := (hbound k hkp hlt).1
      have hdiv : |k⁻¹ * (evalTerm t u (x + k) - evalTerm t u x) - d| ≤ ε / 2 := by
        have h1 : k⁻¹ * (evalTerm t u (x + k) - evalTerm t u x) - d =
            (evalTerm t u (x + k) - evalTerm t u x - d * k) / k := by
          field_simp [hkp.ne']
        rw [h1, abs_div, abs_of_pos hkp, div_le_iff₀ hkp]
        exact hb
      linarith
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    refine ⟨δ, hδ, fun k hk0 hkδ ↦ ?_⟩
    have h1 := hbound hk0.ne' (by simpa [abs_of_pos hk0] using hkδ)
    have h2 := hbound (neg_ne_zero.mpr hk0.ne') (by simpa [abs_neg, abs_of_pos hk0] using hkδ)
    constructor
    · have heq : evalTerm t u (x + k) - evalTerm t u x - d * k =
          k * (k⁻¹ * (evalTerm t u (x + k) - evalTerm t u x) - d) := by
        field_simp [hk0.ne']
      rw [heq, abs_mul, abs_of_pos hk0, mul_comm ε k]
      exact mul_le_mul_of_nonneg_left h1.le hk0.le
    · have heq : evalTerm t u (x - k) - evalTerm t u x + d * k =
          -(k * ((-k)⁻¹ * (evalTerm t u (x + -k) - evalTerm t u x) - d)) := by
        have hxk : x + -k = x - k := by ring
        rw [hxk]
        field_simp [hk0.ne']
        ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hk0, mul_comm ε k]
      exact mul_le_mul_of_nonneg_left h2.le hk0.le

/-! ### 2. Definability and Skolemization at `+∞` in `anPowerBotLang` -/

/-- Every `anPowerBotLang`-formula over `Fin n` defines a definable subset of `ℝ^n`. -/
lemma anBot_definable_of_formula {n : ℕ} (φ : anPowerBotLang.Formula (Fin n)) :
    (Set.univ : Set ℝ).Definable anPowerBotLang {z : Fin n → ℝ | φ.Realize z} := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨φ.relabel Sum.inr, Set.ext fun z ↦ ?_⟩
  simp [Formula.realize_relabel]

/-- Every unary `anPowerBotLang`-term defines an eventually definable function on `ℝ`. -/
lemma isEventuallyDefinableFun_anBotTerm (t : anPowerBotLang.Term (Fin 1)) :
    (toOMinimalStructureOfRealExpansion isOMinimal_anPower_bot).IsEventuallyDefinableFun
      (fun x : ℝ ↦ t.realize ![x]) := by
  refine ⟨0, ?_⟩
  rw [OMinimalStructure.isDefinableFun_iff, toOMinimalStructureOfRealExpansion_isDefinable_iff]
  let φ : anPowerBotLang.Formula (Fin 2) :=
    anBotLtForm (anBotConstTerm 0) (Term.var 0) ⊓
      (Term.var 1).equal (t.relabel (fun _ ↦ (0 : Fin 2)))
  have hdef := anBot_definable_of_formula φ
  convert hdef using 1
  ext z
  simp only [φ, mem_ofPred_eq, Formula.realize_inf, realize_anBotLtForm, realize_anBotConstTerm,
    Term.realize_var, mConst_real, mLt_real, Formula.realize_equal, Term.realize_relabel]
  have h0 : Fin.init z 0 = z 0 := rfl
  have h1 : z (Fin.last 1) = z 1 := rfl
  have ht : (z ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = ![z 0] := by
    ext i; fin_cases i; rfl
  rw [h0, h1, ht]

/-- By o-minimality of `ℝ` in `anPowerBotLang`, any definable unary predicate eventually holds
or eventually fails as `x → +∞`. -/
lemma anBot_eventually_mem_or_notMem (φ : anPowerBotLang.Formula (Fin 1)) :
    (∀ᶠ x : ℝ in atTop, φ.Realize ![x]) ∨ (∀ᶠ x : ℝ in atTop, ¬ φ.Realize ![x]) := by
  let S : Set ℝ := {x : ℝ | φ.Realize ![x]}
  have hS_def : (Set.univ : Set ℝ).Definable₁ anPowerBotLang S := by
    rw [Set.Definable₁]
    convert anBot_definable_of_formula φ using 1
    ext v
    have hv : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
    simp [S, hv]
  have hfupi := isOMinimal_anPower_bot.isFiniteUnionOfPointsAndIntervals_of_definable₁ hS_def
  obtain ⟨P, ℐ, hPfin, hℐfin, hℐopen, hS_eq⟩ :=
    Set.isFiniteUnionOfPointsAndIntervals_iff.mp hfupi
  by_cases hUnb : ∃ I ∈ ℐ, I = Set.univ ∨ ∃ c : ℝ, I = Set.Ioi c
  · left
    obtain ⟨I, hI, rfl | ⟨c, rfl⟩⟩ := hUnb
    · exact Filter.Eventually.of_forall fun x ↦ by
        have hx : x ∈ S := hS_eq ▸ Or.inr (Set.mem_sUnion.mpr ⟨Set.univ, hI, trivial⟩)
        exact hx
    · exact (eventually_gt_atTop c).mono fun x hx ↦ by
        have hxS : x ∈ S := hS_eq ▸ Or.inr (Set.mem_sUnion.mpr ⟨Set.Ioi c, hI, hx⟩)
        exact hxS
  · right
    push Not at hUnb
    have hℐbdd : ∀ I ∈ ℐ, ∃ b : ℝ, ∀ x ∈ I, x ≤ b := fun I hI ↦ by
      have ⟨hnu, hni⟩ := hUnb I hI
      rcases hℐopen I hI with rfl | rfl | ⟨d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, d, rfl⟩
      · exact ⟨0, fun _ h ↦ h.elim⟩
      · exact (hnu rfl).elim
      · exact ⟨d, fun _ hx ↦ hx.le⟩
      · exact (hni c rfl).elim
      · exact ⟨d, fun _ hx ↦ hx.2.le⟩
    choose b hb using hℐbdd
    have hU_bdd : ∃ B : ℝ, ∀ x ∈ P ∪ ⋃₀ ℐ, x ≤ B := by
      let S_bd : Set ℝ := P ∪ (fun I : ℐ ↦ b I.val I.property) '' Set.univ
      have hfin : S_bd.Finite := by
        let _ : Fintype ℐ := hℐfin.fintype
        exact hPfin.union (Set.finite_univ.image _)
      obtain ⟨B, hB⟩ := hfin.bddAbove
      refine ⟨B, fun x hx ↦ ?_⟩
      rcases hx with hxP | hxI
      · exact hB (Or.inl hxP)
      · obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp hxI
        exact (hb I hI x hxI).trans (hB (Or.inr ⟨⟨I, hI⟩, trivial, rfl⟩))
    obtain ⟨B, hB⟩ := hU_bdd
    exact (eventually_gt_atTop B).mono fun x hx hxS ↦ by
      have hxS' : x ∈ S := hxS
      rw [hS_eq] at hxS'
      linarith [hB x hxS']

/-- **Skolemization at `+∞` in $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$**:
if an `anPowerBotLang`-formula `φ(M, y)` admits a witness `y : Fin k → ℝ` for all sufficiently
large `M`, then a single `k`-tuple of unary `anPowerBotLang`-terms witnesses `φ(M, t(M))` for all
sufficiently large `M`. -/
theorem exists_term_skolem_atTop {k : ℕ} (φ : anPowerBotLang.Formula (Fin 1 ⊕ Fin k))
    (hex : ∀ᶠ M : ℝ in atTop, ∃ y : Fin k → ℝ, φ.Realize (Sum.elim ![M] y)) :
    ∃ t : Fin k → anPowerBotLang.Term (Fin 1),
      ∀ᶠ M : ℝ in atTop, φ.Realize (Sum.elim ![M] (fun j ↦ (t j).realize ![M])) := by
  let φ' : anPowerBotLang.Formula (Fin (1 + k)) := φ.relabel finSumFinEquiv
  let S : Set (Fin (1 + k) → ℝ) := {z | φ'.Realize z}
  have hS_qf : IsQFDefinableIn (anPowerFamily ⊥) S :=
    isQFDefinableIn_of_definable_anPower_bot (anBot_definable_of_formula φ')
  obtain ⟨M_cnt, w, hw_term, hw_spec⟩ := exists_termFun_skolem_anPower_bot (n := 1) (k := k) hS_qf
  choose t ht using fun m j ↦ isTermFun_iff_exists_term.mp (hw_term m j)
  let ψ : Fin M_cnt → anPowerBotLang.Formula (Fin 1) := fun m ↦
    φ.subst (Sum.elim (fun _ ↦ Term.var 0) (fun j ↦ t m j))
  have hψ_real : ∀ (m : Fin M_cnt) (x : ℝ),
      (ψ m).Realize ![x] ↔ φ.Realize (Sum.elim ![x] (fun j ↦ (t m j).realize ![x])) := fun m x ↦ by
    change (φ.subst _).Realize ![x] Fin.elim0 ↔ _
    rw [BoundedFormula.realize_subst]
    refine iff_of_eq (congrArg (fun v ↦ φ.Realize v) ?_)
    ext (i | j)
    · fin_cases i; rfl
    · rfl
  have hcov : ∀ᶠ x : ℝ in atTop, ∃ m : Fin M_cnt, (ψ m).Realize ![x] := by
    refine hex.mono fun x ⟨y, hy⟩ ↦ ?_
    have hmem : Fin.append ![x] y ∈ S := by
      simp only [S, φ', mem_ofPred_eq, Formula.realize_relabel]
      have heq : (Fin.append ![x] y ∘ finSumFinEquiv) = Sum.elim ![x] y := by
        ext (i | j)
        · fin_cases i; exact Fin.append_left ![x] y 0
        · exact Fin.append_right ![x] y j
      rwa [heq]
    obtain ⟨m, hm⟩ := hw_spec ![x] y hmem
    refine ⟨m, (hψ_real m x).mpr ?_⟩
    simp only [S, φ', mem_ofPred_eq, Formula.realize_relabel] at hm
    have heq : (Fin.append ![x] (fun j ↦ w m j ![x]) ∘ finSumFinEquiv) =
        Sum.elim ![x] (fun j ↦ (t m j).realize ![x]) := by
      ext (i | j)
      · fin_cases i; exact Fin.append_left ![x] _ 0
      · exact (Fin.append_right ![x] _ j).trans (ht m j ![x]).symm
    rwa [heq] at hm
  by_contra hnone
  have hall_not : ∀ m : Fin M_cnt, ∀ᶠ x : ℝ in atTop, ¬ (ψ m).Realize ![x] := fun m ↦ by
    rcases anBot_eventually_mem_or_notMem (ψ m) with hpos | hneg
    · exact (hnone ⟨t m, hpos.mono fun x hx ↦ (hψ_real m x).mp hx⟩).elim
    · exact hneg
  have hfin_not : ∀ᶠ x : ℝ in atTop, ∀ m : Fin M_cnt, ¬ (ψ m).Realize ![x] :=
    Filter.eventually_all.mpr hall_not
  obtain ⟨x, ⟨m, hm⟩, hno⟩ := (hcov.and hfin_not).exists
  exact hno m hm

/-! ### 3. The Three Real-Analytic Logarithmic-Derivative Obstructions -/

/-- **Obstruction 1 (Uniform Logarithmic-Derivative Bound)**:
for every `anPowerBotLang`-term family `t(u, y)`, there exists `M₀ > 0` such that no choice of
parameters `u : Fin n → ℝ` and `x > 0` makes `evalTerm t u y > 0` and
`M₀ * evalTerm t u y ≤ y * (evalTerm t u)' y` across the entire open interval `(x, 2 * x)`. -/
theorem exists_uniform_logDeriv_bound {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ¬ ∃ (u : Fin n → ℝ) (x : ℝ), 0 < x ∧
        ∀ y : ℝ, x < y → y < 2 * x →
          0 < evalTerm t u y ∧
            ∃ d : ℝ, HasDerivAt (evalTerm t u) d y ∧ M₀ * evalTerm t u y ≤ y * d := by
  by_contra hno
  push Not at hno
  -- Encode the counterexample witness `(u, x)` for parameter `M` as an `anPowerBotLang`-formula.
  let α := Fin 1 ⊕ Fin (n + 1)
  let β₁ := α ⊕ Unit
  let β₂ := β₁ ⊕ Unit
  let mT : anPowerBotLang.Term β₂ := Term.var (Sum.inl (Sum.inl (Sum.inl 0)))
  let uT : Fin n → anPowerBotLang.Term β₂ := fun i ↦
    Term.var (Sum.inl (Sum.inl (Sum.inr (Fin.castSucc i))))
  let yT : anPowerBotLang.Term β₂ := Term.var (Sum.inl (Sum.inr ()))
  let dT : anPowerBotLang.Term β₂ := Term.var (Sum.inr ())
  let tyT : anPowerBotLang.Term β₂ := t.subst (Sum.elim uT (fun _ ↦ yT))
  let derivF : anPowerBotLang.Formula β₂ :=
    (hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ yT)) (fun _ ↦ dT))
  let bodyY : anPowerBotLang.Formula β₁ :=
    (anBotLtForm (Term.var (Sum.inl (Sum.inr (Fin.last n)))) (Term.var (Sum.inr ())) ⊓
      anBotLtForm (Term.var (Sum.inr ()))
        (anBotMulTerm (anBotConstTerm 2) (Term.var (Sum.inl (Sum.inr (Fin.last n)))))).imp <|
      anBotLtForm (anBotConstTerm 0)
        (t.subst (Sum.elim (fun i ↦ Term.var (Sum.inl (Sum.inr (Fin.castSucc i))))
          (fun _ ↦ Term.var (Sum.inr ())))) ⊓
        anBotExists (derivF ⊓ anBotLeForm (anBotMulTerm mT tyT) (anBotMulTerm yT dT))
  let φ : anPowerBotLang.Formula α :=
    anBotLtForm (anBotConstTerm 0) (Term.var (Sum.inr (Fin.last n))) ⊓ anBotForall bodyY
  have hφ_real : ∀ (M : ℝ) (z : Fin (n + 1) → ℝ),
      φ.Realize (Sum.elim ![M] z) ↔
        0 < z (Fin.last n) ∧
        ∀ y : ℝ, z (Fin.last n) < y → y < 2 * z (Fin.last n) →
          0 < evalTerm t (Fin.init z) y ∧
            ∃ d : ℝ, HasDerivAt (evalTerm t (Fin.init z)) d y ∧
              M * evalTerm t (Fin.init z) y ≤ y * d := fun M z ↦ by
    simp only [φ, bodyY, derivF, mT, uT, yT, dT, tyT, Formula.realize_inf,
      realize_anBotLtForm, realize_anBotConstTerm, Term.realize_var, Sum.elim_inr,
      mConst_real, mLt_real, realize_anBotForall, Formula.realize_imp, realize_anBotMulTerm,
      mMul_real, realize_anBotExists, realize_anBotLeForm, mLe_real, Sum.elim_inl,
      Term.realize_subst]
    refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
    rw [and_imp]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    have hty₁ : t.realize (fun a ↦
        (Sum.elim (fun i ↦ (Term.var (Sum.inl (Sum.inr (Fin.castSucc i))) : anPowerBotLang.Term β₁))
          (fun _ ↦ Term.var (Sum.inr ())) a).realize
          (Sum.elim (Sum.elim ![M] z) fun _ : Unit ↦ y)) =
        evalTerm t (Fin.init z) y := by
      rw [evalTerm]; congr 1; ext (i | j)
      · rfl
      · fin_cases j; rfl
    rw [hty₁]
    refine and_congr_right fun _ ↦ exists_congr fun d ↦ ?_
    have hty₂ : t.realize (fun a ↦
        (Sum.elim (fun i ↦ (Term.var (Sum.inl (Sum.inl (Sum.inr (Fin.castSucc i)))) :
            anPowerBotLang.Term β₂))
          (fun _ ↦ Term.var (Sum.inl (Sum.inr ()))) a).realize
          (Sum.elim (Sum.elim (Sum.elim ![M] z) fun _ : Unit ↦ y) fun _ : Unit ↦ d)) =
        evalTerm t (Fin.init z) y := by
      rw [evalTerm]; congr 1; ext (i | j)
      · rfl
      · fin_cases j; rfl
    rw [hty₂]
    refine and_congr_left fun _ ↦ ?_
    simp only [realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr]
    rfl
  have hex : ∀ᶠ M : ℝ in atTop, ∃ z : Fin (n + 1) → ℝ, φ.Realize (Sum.elim ![M] z) := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ ?_
    obtain ⟨u, x, hx, hy⟩ := hno M hM
    refine ⟨Fin.snoc u x, (hφ_real M (Fin.snoc u x)).mpr ?_⟩
    simpa [Fin.snoc_last, Fin.init_snoc] using And.intro hx hy
  obtain ⟨tz, htz⟩ := exists_term_skolem_atTop φ hex
  let tu : Fin n → anPowerBotLang.Term (Fin 1) := fun i ↦ tz (Fin.castSucc i)
  let tx : anPowerBotLang.Term (Fin 1) := tz (Fin.last n)
  let uM : ℝ → Fin n → ℝ := fun M i ↦ (tu i).realize ![M]
  let xM : ℝ → ℝ := fun M ↦ tx.realize ![M]
  have hsk : ∀ᶠ M : ℝ in atTop,
      0 < xM M ∧
      ∀ y : ℝ, xM M < y → y < 2 * xM M →
        0 < evalTerm t (uM M) y ∧
          ∃ d : ℝ, HasDerivAt (evalTerm t (uM M)) d y ∧ M * evalTerm t (uM M) y ≤ y * d := by
    refine htz.mono fun M hM ↦ ?_
    have h := (hφ_real M (fun j ↦ (tz j).realize ![M])).mp hM
    have hinit : Fin.init (fun j ↦ (tz j).realize ![M]) = uM M := rfl
    rw [hinit] at h
    exact h
  -- For each `s ∈ (1, 2)`, `M ↦ evalTerm t (uM M) (s * xM M)` has a rational power exponent `q(s)`.
  let tH : ℝ → anPowerBotLang.Term (Fin 1) := fun s ↦
    t.subst (Sum.elim tu (fun _ ↦ anBotMulTerm (anBotConstTerm s) tx))
  have htH_real : ∀ (s M : ℝ), (tH s).realize ![M] = evalTerm t (uM M) (s * xM M) := fun s M ↦ by
    simp only [tH, evalTerm, Term.realize_subst]
    congr 1; ext (i | j)
    · rfl
    · fin_cases j; simp [xM]
  have hasymp : ∀ s : Set.Ioo (1 : ℝ) 2,
      ∃ q : ℚ, ∃ c : ℝ, 0 < c ∧
        Tendsto (fun M : ℝ ↦ evalTerm t (uM M) (s.val * xM M) * M ^ (-(q : ℝ))) atTop (𝓝 c) := by
    intro ⟨s, hs1, hs2⟩
    have hdef : (toOMinimalStructureOfRealExpansion isOMinimal_anPower_bot).IsEventuallyDefinableFun
        (fun M : ℝ ↦ evalTerm t (uM M) (s * xM M)) := by
      simpa only [htH_real s] using isEventuallyDefinableFun_anBotTerm (tH s)
    have hpos : ∀ᶠ M : ℝ in atTop, 0 < evalTerm t (uM M) (s * xM M) := by
      refine hsk.mono fun M ⟨hx, hy⟩ ↦ ?_
      exact (hy (s * xM M) (by nlinarith) (by nlinarith)).1
    obtain ⟨_, _, _, _, _, e, ⟨c, ⟨he, hc, hlim, _, _⟩, _⟩, _⟩ :=
      OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
        isPolynomiallyBounded_anPower_bot hdef (hpos.mono fun _ h ↦ h.ne')
    rw [definableExponents_anPower_bot] at he
    obtain ⟨q, rfl⟩ := he
    have hc_nonneg : 0 ≤ c := ge_of_tendsto hlim <|
      (hpos.and (eventually_gt_atTop (0 : ℝ))).mono fun M ⟨h1, h2⟩ ↦
        mul_nonneg h1.le (Real.rpow_pos_of_pos h2 _).le
    exact ⟨q, c, lt_of_le_of_ne hc_nonneg hc.symm, hlim⟩
  choose qExp cLead hcPos hLim using hasymp
  -- By uncountability of `(1, 2)` vs countability of `ℚ`, `qExp` is not injective.
  have hnot_inj : ¬ Function.Injective qExp := fun hinj ↦ by
    have hcnt : Countable (Set.Ioo (1 : ℝ) 2) := hinj.countable
    have hsc : (Set.Ioo (1 : ℝ) 2).Countable := Set.countable_coe_iff.mp hcnt
    rw [Cardinal.Real.Ioo_countable_iff] at hsc
    linarith
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨s₁, s₂, hq_eq, hs_ne⟩ := hnot_inj
  have hex_ab : ∃ (a b : ℝ) (ha : a ∈ Set.Ioo (1 : ℝ) 2) (hb : b ∈ Set.Ioo (1 : ℝ) 2),
      a < b ∧ qExp ⟨a, ha⟩ = qExp ⟨b, hb⟩ := by
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hs_ne) with hlt | hgt
    · exact ⟨s₁.val, s₂.val, s₁.property, s₂.property, hlt, hq_eq⟩
    · exact ⟨s₂.val, s₁.val, s₂.property, s₁.property, hgt, hq_eq.symm⟩
  obtain ⟨a, b, ha, hb, hab, hqab⟩ := hex_ab
  let q : ℚ := qExp ⟨a, ha⟩
  let ca : ℝ := cLead ⟨a, ha⟩
  let cb : ℝ := cLead ⟨b, hb⟩
  have hca : 0 < ca := hcPos ⟨a, ha⟩
  have hlim_a : Tendsto (fun M : ℝ ↦ evalTerm t (uM M) (a * xM M) * M ^ (-(q : ℝ)))
      atTop (𝓝 ca) := hLim ⟨a, ha⟩
  have hlim_b : Tendsto (fun M : ℝ ↦ evalTerm t (uM M) (b * xM M) * M ^ (-(q : ℝ)))
      atTop (𝓝 cb) := by
    simpa only [q, hqab] using hLim ⟨b, hb⟩
  have hlim_ratio :
      Tendsto (fun M : ℝ ↦ evalTerm t (uM M) (b * xM M) / evalTerm t (uM M) (a * xM M))
        atTop (𝓝 (cb / ca)) := by
    have hdiv := hlim_b.div hlim_a hca.ne'
    refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ ?_)
    have hpow : M ^ (-(q : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    exact mul_div_mul_right _ _ hpow
  -- Integrating `log(f_M(s * xM)) - M * log s` on `[a, b]` forces exponential growth.
  have hexp_ge : ∀ᶠ M : ℝ in atTop,
      Real.exp (M * Real.log (b / a)) ≤
        evalTerm t (uM M) (b * xM M) / evalTerm t (uM M) (a * xM M) := by
    refine hsk.mono fun M ⟨hx, hy⟩ ↦ ?_
    let g : ℝ → ℝ := fun s ↦ Real.log (evalTerm t (uM M) (s * xM M)) - M * Real.log s
    have hderiv_g : ∀ s ∈ Set.Icc a b,
        ∃ g' : ℝ, HasDerivAt g g' s ∧ 0 ≤ g' := fun s ⟨hsa, hsb⟩ ↦ by
      have hs1 : 1 < s := lt_of_lt_of_le ha.1 hsa
      have hs2 : s < 2 := lt_of_le_of_lt hsb hb.2
      have hs_pos : 0 < s := by linarith
      obtain ⟨hfy, d, hdy, hbound⟩ := hy (s * xM M) (by nlinarith) (by nlinarith)
      have hcomp : HasDerivAt (fun τ ↦ evalTerm t (uM M) (τ * xM M)) (d * xM M) s := by
        have h1 := hdy.comp s ((hasDerivAt_id s).mul_const (xM M))
        rw [one_mul] at h1
        exact h1
      have hlog1 : HasDerivAt (fun τ ↦ Real.log (evalTerm t (uM M) (τ * xM M)))
          ((d * xM M) / evalTerm t (uM M) (s * xM M)) s := hcomp.log hfy.ne'
      have hlog2 : HasDerivAt (fun τ ↦ M * Real.log τ) (M * s⁻¹) s :=
        (Real.hasDerivAt_log hs_pos.ne').const_mul M
      refine ⟨(d * xM M) / evalTerm t (uM M) (s * xM M) - M * s⁻¹, hlog1.sub hlog2, ?_⟩
      have heq : (d * xM M) / evalTerm t (uM M) (s * xM M) - M * s⁻¹ =
          ((s * xM M) * d - M * evalTerm t (uM M) (s * xM M)) /
            (s * evalTerm t (uM M) (s * xM M)) := by
        generalize evalTerm t (uM M) (s * xM M) = v at hfy ⊢
        field_simp [hs_pos.ne', hfy.ne']
      rw [heq]
      exact div_nonneg (sub_nonneg.mpr hbound) (mul_pos hs_pos hfy).le
    have hcont : ContinuousOn g (Set.Icc a b) := fun s hs ↦
      let ⟨_, hd, _⟩ := hderiv_g s hs
      hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc a b)) := fun s hs ↦
      let ⟨_, hd, _⟩ := hderiv_g s (interior_subset hs)
      hd.differentiableAt.differentiableWithinAt
    have hnonneg : ∀ s ∈ interior (Set.Icc a b), 0 ≤ deriv g s := fun s hs ↦ by
      obtain ⟨g', hd, hg'⟩ := hderiv_g s (interior_subset hs)
      rwa [hd.deriv]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hnonneg
    have hle : g a ≤ g b := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    have ha_pos : 0 < a := by linarith [ha.1]
    have hb_pos : 0 < b := by linarith [ha.1, hab]
    have hfa : 0 < evalTerm t (uM M) (a * xM M) :=
      (hy (a * xM M) (by nlinarith [ha.1]) (by nlinarith [ha.2])).1
    have hfb : 0 < evalTerm t (uM M) (b * xM M) :=
      (hy (b * xM M) (by nlinarith [hb.1]) (by nlinarith [hb.2])).1
    have hlog_le : M * Real.log (b / a) ≤
        Real.log (evalTerm t (uM M) (b * xM M) / evalTerm t (uM M) (a * xM M)) := by
      rw [Real.log_div hb_pos.ne' ha_pos.ne', Real.log_div hfb.ne' hfa.ne']
      dsimp only [g] at hle
      linarith
    have hdiv_pos : 0 < evalTerm t (uM M) (b * xM M) / evalTerm t (uM M) (a * xM M) :=
      div_pos hfb hfa
    calc Real.exp (M * Real.log (b / a))
        ≤ Real.exp (Real.log (evalTerm t (uM M) (b * xM M) / evalTerm t (uM M) (a * xM M))) :=
          Real.exp_le_exp.mpr hlog_le
      _ = evalTerm t (uM M) (b * xM M) / evalTerm t (uM M) (a * xM M) :=
          Real.exp_log hdiv_pos
  have ha_pos : 0 < a := by linarith [ha.1]
  have hlog_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha_pos).mpr hab)
  have htend_top : Tendsto (fun M : ℝ ↦ Real.exp (M * Real.log (b / a))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hlog_pos)
  have h1 : ∀ᶠ M : ℝ in atTop, cb / ca + 1 < Real.exp (M * Real.log (b / a)) :=
    htend_top.eventually (eventually_gt_atTop _)
  have h2 : ∀ᶠ M : ℝ in atTop,
      evalTerm t (uM M) (b * xM M) / evalTerm t (uM M) (a * xM M) < cb / ca + 1 :=
    hlim_ratio.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨M, ⟨hge, hgt⟩, hlt⟩ := ((hexp_ge.and h1).and h2).exists
  linarith

/-- **Obstruction 2 (Rationality of Asymptotic Logarithmic-Derivative Limit)**:
if for every `M > 1` there exist `u : Fin n → ℝ` and `x > 0` such that `evalTerm t u y > 0` and
`(r - M⁻¹) * evalTerm t u y ≤ y * (evalTerm t u)' y ≤ (r + M⁻¹) * evalTerm t u y` for all
`y ∈ (x, M * x)`, then `r ∈ ℚ`. -/
theorem mem_rat_of_forall_logDeriv_near {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (r : ℝ)
    (hnear : ∀ M : ℝ, 1 < M → ∃ (u : Fin n → ℝ) (x : ℝ), 0 < x ∧
      ∀ y : ℝ, x < y → y < M * x →
        0 < evalTerm t u y ∧
          ∃ d : ℝ, HasDerivAt (evalTerm t u) d y ∧
            (r - M⁻¹) * evalTerm t u y ≤ y * d ∧ y * d ≤ (r + M⁻¹) * evalTerm t u y) :
    ∃ q : ℚ, (q : ℝ) = r := by
  let α := Fin 1 ⊕ Fin (n + 1)
  let β₁ := α ⊕ Unit
  let β₂ := β₁ ⊕ Unit
  let mT : anPowerBotLang.Term β₂ := Term.var (Sum.inl (Sum.inl (Sum.inl 0)))
  let uT : Fin n → anPowerBotLang.Term β₂ := fun i ↦
    Term.var (Sum.inl (Sum.inl (Sum.inr (Fin.castSucc i))))
  let yT : anPowerBotLang.Term β₂ := Term.var (Sum.inl (Sum.inr ()))
  let dT : anPowerBotLang.Term β₂ := Term.var (Sum.inr ())
  let tyT : anPowerBotLang.Term β₂ := t.subst (Sum.elim uT (fun _ ↦ yT))
  let derivF : anPowerBotLang.Formula β₂ :=
    (hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ yT)) (fun _ ↦ dT))
  let loT : anPowerBotLang.Term β₂ := anBotSubTerm (anBotConstTerm r) (anBotInvTerm mT)
  let hiT : anPowerBotLang.Term β₂ := anBotAddTerm (anBotConstTerm r) (anBotInvTerm mT)
  let bodyY : anPowerBotLang.Formula β₁ :=
    (anBotLtForm (Term.var (Sum.inl (Sum.inr (Fin.last n)))) (Term.var (Sum.inr ())) ⊓
      anBotLtForm (Term.var (Sum.inr ()))
        (anBotMulTerm (Term.var (Sum.inl (Sum.inl 0)))
          (Term.var (Sum.inl (Sum.inr (Fin.last n)))))).imp <|
      anBotLtForm (anBotConstTerm 0)
        (t.subst (Sum.elim (fun i ↦ Term.var (Sum.inl (Sum.inr (Fin.castSucc i))))
          (fun _ ↦ Term.var (Sum.inr ())))) ⊓
        anBotExists (derivF ⊓
          anBotLeForm (anBotMulTerm loT tyT) (anBotMulTerm yT dT) ⊓
          anBotLeForm (anBotMulTerm yT dT) (anBotMulTerm hiT tyT))
  let φ : anPowerBotLang.Formula α :=
    anBotLtForm (anBotConstTerm 0) (Term.var (Sum.inr (Fin.last n))) ⊓ anBotForall bodyY
  have hφ_real : ∀ (M : ℝ) (z : Fin (n + 1) → ℝ),
      φ.Realize (Sum.elim ![M] z) ↔
        0 < z (Fin.last n) ∧
        ∀ y : ℝ, z (Fin.last n) < y → y < M * z (Fin.last n) →
          0 < evalTerm t (Fin.init z) y ∧
            ∃ d : ℝ, HasDerivAt (evalTerm t (Fin.init z)) d y ∧
              (r - M⁻¹) * evalTerm t (Fin.init z) y ≤ y * d ∧
              y * d ≤ (r + M⁻¹) * evalTerm t (Fin.init z) y := fun M z ↦ by
    simp only [φ, bodyY, derivF, loT, hiT, mT, uT, yT, dT, tyT, Formula.realize_inf,
      realize_anBotLtForm, realize_anBotConstTerm, Term.realize_var, Sum.elim_inr,
      mConst_real, mLt_real, realize_anBotForall, Formula.realize_imp, realize_anBotMulTerm,
      mMul_real, realize_anBotExists, realize_anBotLeForm, mLe_real, realize_anBotSubTerm,
      realize_anBotAddTerm, realize_anBotInvTerm, mSub_real, mAdd_real, mInv_real,
      Sum.elim_inl, Term.realize_subst]
    refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
    rw [and_imp]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    have hty₁ : t.realize (fun a ↦
        (Sum.elim (fun i ↦ (Term.var (Sum.inl (Sum.inr (Fin.castSucc i))) : anPowerBotLang.Term β₁))
          (fun _ ↦ Term.var (Sum.inr ())) a).realize
          (Sum.elim (Sum.elim ![M] z) fun _ : Unit ↦ y)) =
        evalTerm t (Fin.init z) y := by
      rw [evalTerm]; congr 1; ext (i | j)
      · rfl
      · fin_cases j; rfl
    rw [hty₁]
    refine and_congr_right fun _ ↦ exists_congr fun d ↦ ?_
    have hty₂ : t.realize (fun a ↦
        (Sum.elim (fun i ↦ (Term.var (Sum.inl (Sum.inl (Sum.inr (Fin.castSucc i)))) :
            anPowerBotLang.Term β₂))
          (fun _ ↦ Term.var (Sum.inl (Sum.inr ()))) a).realize
          (Sum.elim (Sum.elim (Sum.elim ![M] z) fun _ : Unit ↦ y) fun _ : Unit ↦ d)) =
        evalTerm t (Fin.init z) y := by
      rw [evalTerm]; congr 1; ext (i | j)
      · rfl
      · fin_cases j; rfl
    rw [hty₂, and_assoc]
    refine and_congr_left fun _ ↦ ?_
    simp only [realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr]
    rfl
  have hex : ∀ᶠ M : ℝ in atTop, ∃ z : Fin (n + 1) → ℝ, φ.Realize (Sum.elim ![M] z) := by
    refine (eventually_gt_atTop (1 : ℝ)).mono fun M hM ↦ ?_
    obtain ⟨u, x, hx, hy⟩ := hnear M hM
    refine ⟨Fin.snoc u x, (hφ_real M (Fin.snoc u x)).mpr ?_⟩
    simpa [Fin.snoc_last, Fin.init_snoc] using And.intro hx hy
  obtain ⟨tz, htz⟩ := exists_term_skolem_atTop φ hex
  let tu : Fin n → anPowerBotLang.Term (Fin 1) := fun i ↦ tz (Fin.castSucc i)
  let tx : anPowerBotLang.Term (Fin 1) := tz (Fin.last n)
  let uM : ℝ → Fin n → ℝ := fun M i ↦ (tu i).realize ![M]
  let xM : ℝ → ℝ := fun M ↦ tx.realize ![M]
  have hsk : ∀ᶠ M : ℝ in atTop,
      0 < xM M ∧
      ∀ y : ℝ, xM M < y → y < M * xM M →
        0 < evalTerm t (uM M) y ∧
          ∃ d : ℝ, HasDerivAt (evalTerm t (uM M)) d y ∧
            (r - M⁻¹) * evalTerm t (uM M) y ≤ y * d ∧
            y * d ≤ (r + M⁻¹) * evalTerm t (uM M) y := by
    refine htz.mono fun M hM ↦ ?_
    have h := (hφ_real M (fun j ↦ (tz j).realize ![M])).mp hM
    have hinit : Fin.init (fun j ↦ (tz j).realize ![M]) = uM M := rfl
    rw [hinit] at h
    exact h
  -- For every `s > 1`, `evalTerm t (uM M) (2 * s * xM M) / evalTerm t (uM M) (2 * xM M) → s ^ r`.
  have hlim_pow : ∀ s : ℝ, 1 < s →
      Tendsto (fun M : ℝ ↦ evalTerm t (uM M) (2 * s * xM M) / evalTerm t (uM M) (2 * xM M))
        atTop (𝓝 (s ^ r)) := fun s hs ↦ by
    have hbounds : ∀ᶠ M : ℝ in atTop,
        s ^ (r - M⁻¹) ≤ evalTerm t (uM M) (2 * s * xM M) / evalTerm t (uM M) (2 * xM M) ∧
        evalTerm t (uM M) (2 * s * xM M) / evalTerm t (uM M) (2 * xM M) ≤ s ^ (r + M⁻¹) := by
      refine (hsk.and (eventually_gt_atTop (2 * s))).mono fun M ⟨⟨hx, hy⟩, hM⟩ ↦ ?_
      have hs_pos : 0 < s := by linarith
      have h2s : (2 : ℝ) ≤ 2 * s := by linarith
      let g₁ : ℝ → ℝ := fun τ ↦ Real.log (evalTerm t (uM M) (τ * xM M)) - (r - M⁻¹) * Real.log τ
      let g₂ : ℝ → ℝ := fun τ ↦ (r + M⁻¹) * Real.log τ - Real.log (evalTerm t (uM M) (τ * xM M))
      have hd₁ : ∀ τ ∈ Set.Icc (2 : ℝ) (2 * s), ∃ g', HasDerivAt g₁ g' τ ∧ 0 ≤ g' :=
        fun τ ⟨h2τ, hτs⟩ ↦ by
          have hτ0 : 0 < τ := by linarith
          obtain ⟨hfy, d, hdy, hlo, _⟩ := hy (τ * xM M) (by nlinarith) (by nlinarith)
          have hcomp : HasDerivAt (fun ξ ↦ evalTerm t (uM M) (ξ * xM M)) (d * xM M) τ := by
            have h1 := hdy.comp τ ((hasDerivAt_id τ).mul_const (xM M))
            rw [one_mul] at h1
            exact h1
          have hlog1 := hcomp.log hfy.ne'
          have hlog2 := (Real.hasDerivAt_log hτ0.ne').const_mul (r - M⁻¹)
          refine ⟨(d * xM M) / evalTerm t (uM M) (τ * xM M) - (r - M⁻¹) * τ⁻¹, hlog1.sub hlog2, ?_⟩
          have heq : (d * xM M) / evalTerm t (uM M) (τ * xM M) - (r - M⁻¹) * τ⁻¹ =
              ((τ * xM M) * d - (r - M⁻¹) * evalTerm t (uM M) (τ * xM M)) /
                (τ * evalTerm t (uM M) (τ * xM M)) := by
            generalize evalTerm t (uM M) (τ * xM M) = v at hfy ⊢
            field_simp [hτ0.ne', hfy.ne']
          rw [heq]
          exact div_nonneg (sub_nonneg.mpr hlo) (mul_pos hτ0 hfy).le
      have hd₂ : ∀ τ ∈ Set.Icc (2 : ℝ) (2 * s), ∃ g', HasDerivAt g₂ g' τ ∧ 0 ≤ g' :=
        fun τ ⟨h2τ, hτs⟩ ↦ by
          have hτ0 : 0 < τ := by linarith
          obtain ⟨hfy, d, hdy, _, hhi⟩ := hy (τ * xM M) (by nlinarith) (by nlinarith)
          have hcomp : HasDerivAt (fun ξ ↦ evalTerm t (uM M) (ξ * xM M)) (d * xM M) τ := by
            have h1 := hdy.comp τ ((hasDerivAt_id τ).mul_const (xM M))
            rw [one_mul] at h1
            exact h1
          have hlog1 := hcomp.log hfy.ne'
          have hlog2 := (Real.hasDerivAt_log hτ0.ne').const_mul (r + M⁻¹)
          refine ⟨(r + M⁻¹) * τ⁻¹ - (d * xM M) / evalTerm t (uM M) (τ * xM M), hlog2.sub hlog1, ?_⟩
          have heq : (r + M⁻¹) * τ⁻¹ - (d * xM M) / evalTerm t (uM M) (τ * xM M) =
              ((r + M⁻¹) * evalTerm t (uM M) (τ * xM M) - (τ * xM M) * d) /
                (τ * evalTerm t (uM M) (τ * xM M)) := by
            generalize evalTerm t (uM M) (τ * xM M) = v at hfy ⊢
            field_simp [hτ0.ne', hfy.ne']
          rw [heq]
          exact div_nonneg (sub_nonneg.mpr hhi) (mul_pos hτ0 hfy).le
      have hmono₁ := monotoneOn_of_deriv_nonneg (convex_Icc 2 (2 * s))
        (fun τ hτ ↦ let ⟨_, hd, _⟩ := hd₁ τ hτ; hd.continuousAt.continuousWithinAt)
        (fun τ hτ ↦ let ⟨_, hd, _⟩ := hd₁ τ (interior_subset hτ)
          hd.differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ let ⟨_, hd, h0⟩ := hd₁ τ (interior_subset hτ); hd.deriv.symm ▸ h0)
      have hmono₂ := monotoneOn_of_deriv_nonneg (convex_Icc 2 (2 * s))
        (fun τ hτ ↦ let ⟨_, hd, _⟩ := hd₂ τ hτ; hd.continuousAt.continuousWithinAt)
        (fun τ hτ ↦ let ⟨_, hd, _⟩ := hd₂ τ (interior_subset hτ)
          hd.differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ let ⟨_, hd, h0⟩ := hd₂ τ (interior_subset hτ); hd.deriv.symm ▸ h0)
      have hle₁ : g₁ 2 ≤ g₁ (2 * s) := hmono₁ ⟨le_rfl, h2s⟩ ⟨h2s, le_rfl⟩ h2s
      have hle₂ : g₂ 2 ≤ g₂ (2 * s) := hmono₂ ⟨le_rfl, h2s⟩ ⟨h2s, le_rfl⟩ h2s
      have hf2 : 0 < evalTerm t (uM M) (2 * xM M) :=
        (hy (2 * xM M) (by nlinarith) (by nlinarith)).1
      have hf2s : 0 < evalTerm t (uM M) (2 * s * xM M) :=
        (hy (2 * s * xM M) (by nlinarith) (by nlinarith)).1
      have hlog_s : Real.log (2 * s) - Real.log 2 = Real.log s := by
        rw [← Real.log_div (by positivity) (by norm_num)]
        congr 1; ring
      have hlog_div : Real.log (evalTerm t (uM M) (2 * s * xM M) / evalTerm t (uM M) (2 * xM M)) =
          Real.log (evalTerm t (uM M) (2 * s * xM M)) - Real.log (evalTerm t (uM M) (2 * xM M)) :=
        Real.log_div hf2s.ne' hf2.ne'
      have hdiv_pos : 0 < evalTerm t (uM M) (2 * s * xM M) / evalTerm t (uM M) (2 * xM M) :=
        div_pos hf2s hf2
      constructor
      · rw [Real.rpow_def_of_pos hs_pos, ← Real.exp_log hdiv_pos]
        apply Real.exp_le_exp.mpr
        rw [hlog_div]
        dsimp only [g₁] at hle₁
        have : (r - M⁻¹) * (Real.log (2 * s) - Real.log 2) ≤
            Real.log (evalTerm t (uM M) (2 * s * xM M)) - Real.log (evalTerm t (uM M) (2 * xM M)) :=
          by linarith
        rw [hlog_s] at this
        linarith
      · rw [Real.rpow_def_of_pos hs_pos, ← Real.exp_log hdiv_pos]
        apply Real.exp_le_exp.mpr
        rw [hlog_div]
        dsimp only [g₂] at hle₂
        have : Real.log (evalTerm t (uM M) (2 * s * xM M)) -
            Real.log (evalTerm t (uM M) (2 * xM M)) ≤
            (r + M⁻¹) * (Real.log (2 * s) - Real.log 2) := by linarith
        rw [hlog_s] at this
        linarith
    have hs_pos : 0 < s := by linarith
    have hinv : Tendsto (fun M : ℝ ↦ M⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hcont_rpow : ContinuousAt (fun e : ℝ ↦ s ^ e) r := by
      have h1 : Continuous (fun e : ℝ ↦ Real.exp (Real.log s * e)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      simpa only [Real.rpow_def_of_pos hs_pos] using h1.continuousAt
    have hlo_lim : Tendsto (fun M : ℝ ↦ s ^ (r - M⁻¹)) atTop (𝓝 (s ^ r)) := by
      have hsub : Tendsto (fun M : ℝ ↦ r - M⁻¹) atTop (𝓝 r) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := r)).sub hinv
      exact hcont_rpow.tendsto.comp hsub
    have hhi_lim : Tendsto (fun M : ℝ ↦ s ^ (r + M⁻¹)) atTop (𝓝 (s ^ r)) := by
      have hadd : Tendsto (fun M : ℝ ↦ r + M⁻¹) atTop (𝓝 r) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := r)).add hinv
      exact hcont_rpow.tendsto.comp hadd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  -- Therefore `s ↦ s ^ r` is eventually definable in `anPowerBotLang`, forcing `r ∈ ℚ`.
  have hr_def : (toOMinimalStructureOfRealExpansion isOMinimal_anPower_bot).IsEventuallyDefinableFun
      (fun s : ℝ ↦ s ^ r) := by
    refine ⟨1, ?_⟩
    rw [OMinimalStructure.isDefinableFun_iff, toOMinimalStructureOfRealExpansion_isDefinable_iff]
    let liftM : anPowerBotLang.Term (Fin 1) → anPowerBotLang.Term (Fin 2 ⊕ Unit) := fun term ↦
      term.relabel (fun _ ↦ Sum.inr ())
    let sVar : anPowerBotLang.Term (Fin 2 ⊕ Unit) := Term.var (Sum.inl 0)
    let numT : anPowerBotLang.Term (Fin 2 ⊕ Unit) :=
      t.subst (Sum.elim (fun i ↦ liftM (tu i))
        (fun _ ↦ anBotMulTerm (anBotMulTerm (anBotConstTerm 2) sVar) (liftM tx)))
    let denT : anPowerBotLang.Term (Fin 2 ⊕ Unit) :=
      t.subst (Sum.elim (fun i ↦ liftM (tu i))
        (fun _ ↦ anBotMulTerm (anBotConstTerm 2) (liftM tx)))
    let ratioT : anPowerBotLang.Term (Fin 2 ⊕ Unit) := anBotMulTerm numT (anBotInvTerm denT)
    let ψ : anPowerBotLang.Formula (Fin 2) :=
      anBotLtForm (anBotConstTerm 1) (Term.var 0) ⊓ anBotTendstoAtTopForm ratioT (Term.var 1)
    have hdef := anBot_definable_of_formula ψ
    convert hdef using 1
    ext z
    simp only [ψ, mem_ofPred_eq, Formula.realize_inf, realize_anBotLtForm, realize_anBotConstTerm,
      Term.realize_var, mConst_real, mLt_real, realize_anBotTendstoAtTopForm_real]
    have h0 : Fin.init z 0 = z 0 := rfl
    have h1 : z (Fin.last 1) = z 1 := rfl
    rw [h0, h1]
    refine and_congr_right fun hs ↦ ?_
    have hratio : (fun M : ℝ ↦ ratioT.realize (Sum.elim z fun _ ↦ M)) =
        fun M : ℝ ↦ evalTerm t (uM M) (2 * z 0 * xM M) / evalTerm t (uM M) (2 * xM M) := by
      ext M
      simp only [ratioT, numT, denT, liftM, sVar, realize_anBotMulTerm, realize_anBotInvTerm,
        mMul_real, mInv_real, Term.realize_subst, ← div_eq_mul_inv]
      congr 1
      · rw [evalTerm]; congr 1; ext (i | j)
        · simp only [Sum.elim_inl, Term.realize_relabel, uM]
          congr 1; ext a; fin_cases a; rfl
        · fin_cases j
          simp only [Sum.elim_inr, realize_anBotMulTerm, realize_anBotConstTerm, Term.realize_var,
            Term.realize_relabel, mMul_real, mConst_real, xM]
          congr 2; ext a; fin_cases a; rfl
      · rw [evalTerm]; congr 1; ext (i | j)
        · simp only [Sum.elim_inl, Term.realize_relabel, uM]
          congr 1; ext a; fin_cases a; rfl
        · fin_cases j
          simp only [Sum.elim_inr, realize_anBotMulTerm, realize_anBotConstTerm,
            Term.realize_relabel, mMul_real, mConst_real, xM]
          congr 2; ext a; fin_cases a; rfl
    rw [hratio]
    exact ⟨fun heq ↦ heq ▸ hlim_pow (z 0) hs,
      fun hlim ↦ tendsto_nhds_unique hlim (hlim_pow (z 0) hs)⟩
  have hr_mem :
      r ∈ (toOMinimalStructureOfRealExpansion isOMinimal_anPower_bot).definableExponents :=
    OMinimalStructure.mem_definableExponents_iff.mpr hr_def
  rw [definableExponents_anPower_bot] at hr_mem
  exact hr_mem

/-- **Obstruction 3 (No Logarithmic Integral in $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$)**:
for every `anPowerBotLang`-term family `t(u, y)`, it is impossible that for every `M > 1` there
exist `u : Fin n → ℝ`, `c > 0`, and `x > 0` such that `(1 - M⁻¹) * c ≤ y * (evalTerm t u)' y ≤
(1 + M⁻¹) * c` for all `y ∈ (x, M * x)`. -/
theorem not_forall_deriv_inv_near {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) :
    ¬ ∀ M : ℝ, 1 < M → ∃ (u : Fin n → ℝ) (c x : ℝ), 0 < c ∧ 0 < x ∧
      ∀ y : ℝ, x < y → y < M * x →
        ∃ d : ℝ, HasDerivAt (evalTerm t u) d y ∧
          (1 - M⁻¹) * c ≤ y * d ∧ y * d ≤ (1 + M⁻¹) * c := by
  intro hnear
  -- Encode witness `(u, c, x)` as `Fin (n + 2)` where `castSucc (castSucc i) = u i`,
  -- `castSucc (last n) = c`, `last (n + 1) = x`.
  let α := Fin 1 ⊕ Fin (n + 2)
  let β₁ := α ⊕ Unit
  let β₂ := β₁ ⊕ Unit
  let mT : anPowerBotLang.Term β₂ := Term.var (Sum.inl (Sum.inl (Sum.inl 0)))
  let uT : Fin n → anPowerBotLang.Term β₂ := fun i ↦
    Term.var (Sum.inl (Sum.inl (Sum.inr (Fin.castSucc (Fin.castSucc i)))))
  let cT : anPowerBotLang.Term β₂ :=
    Term.var (Sum.inl (Sum.inl (Sum.inr (Fin.castSucc (Fin.last n)))))
  let yT : anPowerBotLang.Term β₂ := Term.var (Sum.inl (Sum.inr ()))
  let dT : anPowerBotLang.Term β₂ := Term.var (Sum.inr ())
  let derivF : anPowerBotLang.Formula β₂ :=
    (hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ yT)) (fun _ ↦ dT))
  let loT : anPowerBotLang.Term β₂ := anBotSubTerm (anBotConstTerm 1) (anBotInvTerm mT)
  let hiT : anPowerBotLang.Term β₂ := anBotAddTerm (anBotConstTerm 1) (anBotInvTerm mT)
  let bodyY : anPowerBotLang.Formula β₁ :=
    (anBotLtForm (Term.var (Sum.inl (Sum.inr (Fin.last (n + 1))))) (Term.var (Sum.inr ())) ⊓
      anBotLtForm (Term.var (Sum.inr ()))
        (anBotMulTerm (Term.var (Sum.inl (Sum.inl 0)))
          (Term.var (Sum.inl (Sum.inr (Fin.last (n + 1))))))).imp <|
      anBotExists (derivF ⊓
        anBotLeForm (anBotMulTerm loT cT) (anBotMulTerm yT dT) ⊓
        anBotLeForm (anBotMulTerm yT dT) (anBotMulTerm hiT cT))
  let φ : anPowerBotLang.Formula α :=
    anBotLtForm (anBotConstTerm 0) (Term.var (Sum.inr (Fin.castSucc (Fin.last n)))) ⊓
    anBotLtForm (anBotConstTerm 0) (Term.var (Sum.inr (Fin.last (n + 1)))) ⊓
    anBotForall bodyY
  have hφ_real : ∀ (M : ℝ) (z : Fin (n + 2) → ℝ),
      φ.Realize (Sum.elim ![M] z) ↔
        0 < z (Fin.castSucc (Fin.last n)) ∧
        0 < z (Fin.last (n + 1)) ∧
        ∀ y : ℝ, z (Fin.last (n + 1)) < y → y < M * z (Fin.last (n + 1)) →
          ∃ d : ℝ, HasDerivAt (evalTerm t (Fin.init (Fin.init z))) d y ∧
            (1 - M⁻¹) * z (Fin.castSucc (Fin.last n)) ≤ y * d ∧
            y * d ≤ (1 + M⁻¹) * z (Fin.castSucc (Fin.last n)) := fun M z ↦ by
    simp only [φ, bodyY, derivF, loT, hiT, mT, uT, cT, yT, dT, Formula.realize_inf,
      realize_anBotLtForm, realize_anBotConstTerm, Term.realize_var, Sum.elim_inr,
      mConst_real, mLt_real, realize_anBotForall, Formula.realize_imp, realize_anBotMulTerm,
      mMul_real, realize_anBotExists, realize_anBotLeForm, mLe_real, realize_anBotSubTerm,
      realize_anBotAddTerm, realize_anBotInvTerm, mSub_real, mAdd_real, mInv_real,
      Sum.elim_inl]
    rw [and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
    rw [and_imp]
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun d ↦ ?_
    rw [and_assoc]
    refine and_congr_left fun _ ↦ ?_
    simp only [realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr]
    rfl
  have hex : ∀ᶠ M : ℝ in atTop, ∃ z : Fin (n + 2) → ℝ, φ.Realize (Sum.elim ![M] z) := by
    refine (eventually_gt_atTop (1 : ℝ)).mono fun M hM ↦ ?_
    obtain ⟨u, c, x, hc, hx, hy⟩ := hnear M hM
    let z : Fin (n + 2) → ℝ := Fin.snoc (Fin.snoc u c) x
    refine ⟨z, (hφ_real M z).mpr ?_⟩
    simpa [z, Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc] using And.intro hc (And.intro hx hy)
  obtain ⟨tz, htz⟩ := exists_term_skolem_atTop φ hex
  let tu : Fin n → anPowerBotLang.Term (Fin 1) := fun i ↦ tz (Fin.castSucc (Fin.castSucc i))
  let tc : anPowerBotLang.Term (Fin 1) := tz (Fin.castSucc (Fin.last n))
  let tx : anPowerBotLang.Term (Fin 1) := tz (Fin.last (n + 1))
  let uM : ℝ → Fin n → ℝ := fun M i ↦ (tu i).realize ![M]
  let cM : ℝ → ℝ := fun M ↦ tc.realize ![M]
  let xM : ℝ → ℝ := fun M ↦ tx.realize ![M]
  have hsk : ∀ᶠ M : ℝ in atTop,
      0 < cM M ∧ 0 < xM M ∧
      ∀ y : ℝ, xM M < y → y < M * xM M →
        ∃ d : ℝ, HasDerivAt (evalTerm t (uM M)) d y ∧
          (1 - M⁻¹) * cM M ≤ y * d ∧ y * d ≤ (1 + M⁻¹) * cM M := by
    refine htz.mono fun M hM ↦ ?_
    have h := (hφ_real M (fun j ↦ (tz j).realize ![M])).mp hM
    have hinit : Fin.init (Fin.init (fun j ↦ (tz j).realize ![M])) = uM M := rfl
    rw [hinit] at h
    exact h
  -- For every `s > 1`, `(f_M(2 * s * xM) - f_M(2 * xM)) / cM → log s`.
  have hlim_log : ∀ s : ℝ, 1 < s →
      Tendsto (fun M : ℝ ↦ (evalTerm t (uM M) (2 * s * xM M) -
          evalTerm t (uM M) (2 * xM M)) / cM M) atTop (𝓝 (Real.log s)) := fun s hs ↦ by
    have hbounds : ∀ᶠ M : ℝ in atTop,
        (1 - M⁻¹) * Real.log s ≤
          (evalTerm t (uM M) (2 * s * xM M) - evalTerm t (uM M) (2 * xM M)) / cM M ∧
        (evalTerm t (uM M) (2 * s * xM M) - evalTerm t (uM M) (2 * xM M)) / cM M ≤
          (1 + M⁻¹) * Real.log s := by
      refine (hsk.and (eventually_gt_atTop (2 * s))).mono fun M ⟨⟨hc, hx, hy⟩, hM⟩ ↦ ?_
      have h2s : (2 : ℝ) ≤ 2 * s := by linarith
      let g₁ : ℝ → ℝ := fun τ ↦ evalTerm t (uM M) (τ * xM M) / cM M - (1 - M⁻¹) * Real.log τ
      let g₂ : ℝ → ℝ := fun τ ↦ (1 + M⁻¹) * Real.log τ - evalTerm t (uM M) (τ * xM M) / cM M
      have hd₁ : ∀ τ ∈ Set.Icc (2 : ℝ) (2 * s), ∃ g', HasDerivAt g₁ g' τ ∧ 0 ≤ g' :=
        fun τ ⟨h2τ, hτs⟩ ↦ by
          have hτ0 : 0 < τ := by linarith
          obtain ⟨d, hdy, hlo, _⟩ := hy (τ * xM M) (by nlinarith) (by nlinarith)
          have hcomp0 : HasDerivAt (fun ξ ↦ evalTerm t (uM M) (ξ * xM M)) (d * xM M) τ := by
            have h1 := hdy.comp τ ((hasDerivAt_id τ).mul_const (xM M))
            rw [one_mul] at h1
            exact h1
          have hcomp := hcomp0.div_const (cM M)
          have hlog2 := (Real.hasDerivAt_log hτ0.ne').const_mul (1 - M⁻¹)
          refine ⟨(d * xM M) / cM M - (1 - M⁻¹) * τ⁻¹, hcomp.sub hlog2, ?_⟩
          have heq : (d * xM M) / cM M - (1 - M⁻¹) * τ⁻¹ =
              ((τ * xM M) * d - (1 - M⁻¹) * cM M) / (τ * cM M) := by
            field_simp [hτ0.ne', hc.ne']
          rw [heq]
          exact div_nonneg (sub_nonneg.mpr hlo) (mul_pos hτ0 hc).le
      have hd₂ : ∀ τ ∈ Set.Icc (2 : ℝ) (2 * s), ∃ g', HasDerivAt g₂ g' τ ∧ 0 ≤ g' :=
        fun τ ⟨h2τ, hτs⟩ ↦ by
          have hτ0 : 0 < τ := by linarith
          obtain ⟨d, hdy, _, hhi⟩ := hy (τ * xM M) (by nlinarith) (by nlinarith)
          have hcomp0 : HasDerivAt (fun ξ ↦ evalTerm t (uM M) (ξ * xM M)) (d * xM M) τ := by
            have h1 := hdy.comp τ ((hasDerivAt_id τ).mul_const (xM M))
            rw [one_mul] at h1
            exact h1
          have hcomp := hcomp0.div_const (cM M)
          have hlog2 := (Real.hasDerivAt_log hτ0.ne').const_mul (1 + M⁻¹)
          refine ⟨(1 + M⁻¹) * τ⁻¹ - (d * xM M) / cM M, hlog2.sub hcomp, ?_⟩
          have heq : (1 + M⁻¹) * τ⁻¹ - (d * xM M) / cM M =
              ((1 + M⁻¹) * cM M - (τ * xM M) * d) / (τ * cM M) := by
            field_simp [hτ0.ne', hc.ne']
          rw [heq]
          exact div_nonneg (sub_nonneg.mpr hhi) (mul_pos hτ0 hc).le
      have hmono₁ := monotoneOn_of_deriv_nonneg (convex_Icc 2 (2 * s))
        (fun τ hτ ↦ let ⟨_, hd, _⟩ := hd₁ τ hτ; hd.continuousAt.continuousWithinAt)
        (fun τ hτ ↦ let ⟨_, hd, _⟩ := hd₁ τ (interior_subset hτ)
          hd.differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ let ⟨_, hd, h0⟩ := hd₁ τ (interior_subset hτ); hd.deriv.symm ▸ h0)
      have hmono₂ := monotoneOn_of_deriv_nonneg (convex_Icc 2 (2 * s))
        (fun τ hτ ↦ let ⟨_, hd, _⟩ := hd₂ τ hτ; hd.continuousAt.continuousWithinAt)
        (fun τ hτ ↦ let ⟨_, hd, _⟩ := hd₂ τ (interior_subset hτ)
          hd.differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ let ⟨_, hd, h0⟩ := hd₂ τ (interior_subset hτ); hd.deriv.symm ▸ h0)
      have hle₁ : g₁ 2 ≤ g₁ (2 * s) := hmono₁ ⟨le_rfl, h2s⟩ ⟨h2s, le_rfl⟩ h2s
      have hle₂ : g₂ 2 ≤ g₂ (2 * s) := hmono₂ ⟨le_rfl, h2s⟩ ⟨h2s, le_rfl⟩ h2s
      have hlog_s : Real.log (2 * s) - Real.log 2 = Real.log s := by
        rw [← Real.log_div (by positivity) (by norm_num)]
        congr 1; ring
      have hsub_div : (evalTerm t (uM M) (2 * s * xM M) - evalTerm t (uM M) (2 * xM M)) / cM M =
          evalTerm t (uM M) (2 * s * xM M) / cM M - evalTerm t (uM M) (2 * xM M) / cM M :=
        sub_div _ _ _
      rw [hsub_div]
      constructor
      · dsimp only [g₁] at hle₁
        have : (1 - M⁻¹) * (Real.log (2 * s) - Real.log 2) ≤
            evalTerm t (uM M) (2 * s * xM M) / cM M - evalTerm t (uM M) (2 * xM M) / cM M := by
          linarith
        rwa [hlog_s] at this
      · dsimp only [g₂] at hle₂
        have : evalTerm t (uM M) (2 * s * xM M) / cM M - evalTerm t (uM M) (2 * xM M) / cM M ≤
            (1 + M⁻¹) * (Real.log (2 * s) - Real.log 2) := by linarith
        rwa [hlog_s] at this
    have hinv : Tendsto (fun M : ℝ ↦ M⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hlo_lim : Tendsto (fun M : ℝ ↦ (1 - M⁻¹) * Real.log s) atTop (𝓝 (Real.log s)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (Real.log s)
    have hhi_lim : Tendsto (fun M : ℝ ↦ (1 + M⁻¹) * Real.log s) atTop (𝓝 (Real.log s)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul_const (Real.log s)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  -- Hence `Real.exp` is eventually definable in `anPowerBotLang`, contradicting polynomial bounds.
  have hexp_def :
      (toOMinimalStructureOfRealExpansion isOMinimal_anPower_bot).IsEventuallyDefinableFun
        Real.exp := by
    refine ⟨0, ?_⟩
    rw [OMinimalStructure.isDefinableFun_iff, toOMinimalStructureOfRealExpansion_isDefinable_iff]
    let liftM : anPowerBotLang.Term (Fin 1) → anPowerBotLang.Term (Fin 2 ⊕ Unit) := fun term ↦
      term.relabel (fun _ ↦ Sum.inr ())
    let yVar : anPowerBotLang.Term (Fin 2 ⊕ Unit) := Term.var (Sum.inl 1)
    let f2y : anPowerBotLang.Term (Fin 2 ⊕ Unit) :=
      t.subst (Sum.elim (fun i ↦ liftM (tu i))
        (fun _ ↦ anBotMulTerm (anBotMulTerm (anBotConstTerm 2) yVar) (liftM tx)))
    let f2 : anPowerBotLang.Term (Fin 2 ⊕ Unit) :=
      t.subst (Sum.elim (fun i ↦ liftM (tu i))
        (fun _ ↦ anBotMulTerm (anBotConstTerm 2) (liftM tx)))
    let quotT : anPowerBotLang.Term (Fin 2 ⊕ Unit) :=
      anBotMulTerm (anBotSubTerm f2y f2) (anBotInvTerm (liftM tc))
    let ψ : anPowerBotLang.Formula (Fin 2) :=
      anBotLtForm (anBotConstTerm 0) (Term.var 0) ⊓
      anBotLtForm (anBotConstTerm 1) (Term.var 1) ⊓
      anBotTendstoAtTopForm quotT (Term.var 0)
    have hdef := anBot_definable_of_formula ψ
    convert hdef using 1
    ext z
    simp only [ψ, mem_ofPred_eq, Formula.realize_inf, realize_anBotLtForm, realize_anBotConstTerm,
      Term.realize_var, mConst_real, mLt_real, realize_anBotTendstoAtTopForm_real]
    have h0 : Fin.init z 0 = z 0 := rfl
    have h1 : z (Fin.last 1) = z 1 := rfl
    rw [h0, h1, and_assoc]
    refine and_congr_right fun hx0 ↦ ?_
    have hquot : (fun M : ℝ ↦ quotT.realize (Sum.elim z fun _ ↦ M)) =
        fun M : ℝ ↦ (evalTerm t (uM M) (2 * z 1 * xM M) -
          evalTerm t (uM M) (2 * xM M)) / cM M := by
      ext M
      simp only [quotT, f2y, f2, liftM, yVar, realize_anBotMulTerm, realize_anBotSubTerm,
        realize_anBotInvTerm, mMul_real, mSub_real, mInv_real, Term.realize_subst,
        ← div_eq_mul_inv]
      congr 1
      · congr 1
        · rw [evalTerm]; congr 1; ext (i | j)
          · simp only [Sum.elim_inl, Term.realize_relabel, uM]
            congr 1; ext a; fin_cases a; rfl
          · fin_cases j
            simp only [Sum.elim_inr, realize_anBotMulTerm, realize_anBotConstTerm, Term.realize_var,
              Term.realize_relabel, mMul_real, mConst_real, xM]
            congr 2; ext a; fin_cases a; rfl
        · rw [evalTerm]; congr 1; ext (i | j)
          · simp only [Sum.elim_inl, Term.realize_relabel, uM]
            congr 1; ext a; fin_cases a; rfl
          · fin_cases j
            simp only [Sum.elim_inr, realize_anBotMulTerm, realize_anBotConstTerm,
              Term.realize_relabel, mMul_real, mConst_real, xM]
            congr 2; ext a; fin_cases a; rfl
      · simp only [Term.realize_relabel, cM]
        congr 1; ext a; fin_cases a; rfl
    rw [hquot]
    constructor
    · intro heq
      rw [heq]
      have hexp1 : 1 < Real.exp (z 0) := Real.one_lt_exp_iff.mpr hx0
      refine ⟨hexp1, ?_⟩
      simpa only [Real.log_exp] using hlim_log (Real.exp (z 0)) hexp1
    · rintro ⟨hy1, hlim⟩
      have hlog : Real.log (z 1) = z 0 := tendsto_nhds_unique (hlim_log (z 1) hy1) hlim
      rw [← hlog, Real.exp_log (by linarith)]
  exact OMinimalStructure.not_isPolynomiallyBounded_of_eventuallyDefinable_exp hexp_def
    isPolynomiallyBounded_anPower_bot

end Real

end
