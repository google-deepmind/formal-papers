module

public import PaperLib.Analysis.AnalyticOMinimality.ValuationProperty
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic-Power Bridge, Value Groups, and Substructure Lifting for $\mathbb{R}_{\mathrm{an}}^K$

Establishes the language inclusion `anPowerBotToK`, `K`-power laws, the restricted-analytic bridge
`(1 + u / 2)^r = mPowerBridge r u`, value-group calculations for closures over `ℚ`-subspaces of `K`,
and lifting of `anPowerBotLang`-substructures and embeddings to `anPowerLang K`.

## Main declarations

- `Real.anPowerLang`, `Real.anPowerTheory`, `Real.anPowerBotToK`, `Real.mPowK`:
  language, complete theory, inclusion from `anPowerBotLang`, and `K`-power operations.
- `Real.powerBridgeFun`, `Real.analyticOnNhd_powerBridgeFun`, `Real.mPowK_one_add_half_eq`:
  analytic-power bridge expressing `(1 + u / 2)^r` on `[-1, 1]` via a restricted analytic symbol.
- `Real.valGroup_closure_submodule`: Archimedean value group of
  `Substructure.closure anPowerBotLang (A ∪ {b₁^r | r ∈ V})` for any `ℚ`-subspace `V ≤ K`.
- `Real.liftSubstructure_of_valGroup`: lifts `anPowerBotLang`-substructures and embeddings whose
  value group is closed under `K`-powers to `anPowerLang K`.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter Set

/-! ### 1. Language Inclusion, Reducts, and `K`-Power Laws -/

/-- The language of $\mathbb{R}_{\mathrm{an}}^K$. -/
noncomputable abbrev anPowerLang (K : Subfield ℝ) : Language :=
  realExpansion (anPowerFamily K)

/-- The complete first-order theory of $\mathbb{R}_{\mathrm{an}}^K$. -/
noncomputable abbrev anPowerTheory (K : Subfield ℝ) : (anPowerLang K).Theory :=
  realExpansionTheory (anPowerFamily K)

/-- `anPowerFamily ⊥` is contained arity-wise in `anPowerFamily K` for every `K : Subfield ℝ`. -/
lemma anPowerFamily_bot_subset (K : Subfield ℝ) (n : ℕ) :
    anPowerFamily ⊥ n ⊆ anPowerFamily K n := fun _ hf ↦
  mem_anPowerFamily_iff.mpr ((mem_anPowerFamily_iff.mp hf).imp_right fun hp ↦
    powerFunctionFamily_mono bot_le n hp)

/-- Canonical language inclusion `anPowerBotLang →ᴸ anPowerLang K`. -/
noncomputable def anPowerBotToK (K : Subfield ℝ) : anPowerBotLang →ᴸ anPowerLang K where
  onFunction
    | _, .constSym r => .constSym r
    | _, .addSym => .addSym
    | _, .mulSym => .mulSym
    | _, .familySym f hf => .familySym f (anPowerFamily_bot_subset K _ hf)
  onRelation
    | _, .leSym => .leSym

@[simp] lemma anPowerBotToK_onFunction_constSym (K : Subfield ℝ) (r : ℝ) :
    (anPowerBotToK K).onFunction (RealExpansionFunc.constSym r) =
      RealExpansionFunc.constSym r := rfl

@[simp] lemma anPowerBotToK_onFunction_addSym (K : Subfield ℝ) :
    (anPowerBotToK K).onFunction RealExpansionFunc.addSym = RealExpansionFunc.addSym := rfl

@[simp] lemma anPowerBotToK_onFunction_mulSym (K : Subfield ℝ) :
    (anPowerBotToK K).onFunction RealExpansionFunc.mulSym = RealExpansionFunc.mulSym := rfl

@[simp] lemma anPowerBotToK_onFunction_familySym (K : Subfield ℝ) {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : f ∈ anPowerFamily ⊥ n) :
    (anPowerBotToK K).onFunction (RealExpansionFunc.familySym f hf) =
      RealExpansionFunc.familySym f (anPowerFamily_bot_subset K n hf) := rfl

@[simp] lemma anPowerBotToK_onRelation_leSym (K : Subfield ℝ) :
    (anPowerBotToK K).onRelation RealExpansionRel.leSym = RealExpansionRel.leSym := rfl

/-- On `ℝ`, `anPowerBotToK K` is an expansion homomorphism. -/
instance instIsExpansionOnAnPowerBotToKReal (K : Subfield ℝ) :
    (anPowerBotToK K).IsExpansionOn ℝ where
  map_onFunction f _ := by cases f <;> rfl
  map_onRelation r _ := by cases r; rfl

/-- Any model of `anPowerTheory K` expands a model of `anPowerBotTheory`. -/
lemma anPowerBot_models_of_anPowerK {K : Subfield ℝ} {M : Type*}
    [(anPowerLang K).Structure M] [anPowerBotLang.Structure M]
    [(anPowerBotToK K).IsExpansionOn M] [M ⊨ anPowerTheory K] :
    M ⊨ anPowerBotTheory := by
  rw [Theory.model_iff]
  intro σ hσ
  have hR : ℝ ⊨ (anPowerBotToK K).onSentence σ :=
    ((anPowerBotToK K).realize_onSentence ℝ σ).mpr (mem_realExpansionTheory_iff.mp hσ)
  have hM : M ⊨ (anPowerBotToK K).onSentence σ :=
    Theory.realize_sentence_of_mem (anPowerTheory K) (mem_realExpansionTheory_iff.mpr hR)
  exact ((anPowerBotToK K).realize_onSentence M σ).mp hM

/-- Semantic totalized `K`-power operation `x ↦ x ^ r` (`0` for `x ≤ 0`) in any
`anPowerLang K`-structure. -/
noncomputable def mPowK (K : Subfield ℝ) {M : Type*} [(anPowerLang K).Structure M]
    (r : K) (x : M) : M :=
  Structure.funMap (L := anPowerLang K)
    (RealExpansionFunc.familySym (powerUnaryFun r.val)
      (Or.inr (powerUnaryFun_mem_powerFunctionFamily r.property))) ![x]

lemma mPowK_real (K : Subfield ℝ) (r : K) (x : ℝ) :
    mPowK K r x = if 0 < x then x ^ r.val else 0 := by
  change powerUnaryFun r.val ![x] = _
  simp [powerUnaryFun_apply]

lemma map_mPowK {K : Subfield ℝ} {M N : Type*} [(anPowerLang K).Structure M]
    [(anPowerLang K).Structure N] (f : M ↪[anPowerLang K] N) (r : K) (x : M) :
    f (mPowK K r x) = mPowK K r (f x) := by
  have h := f.map_fun (RealExpansionFunc.familySym (powerUnaryFun r.val)
    (Or.inr (powerUnaryFun_mem_powerFunctionFamily r.property))) ![x]
  have hcomp : (f ∘ ![x]) = ![f x] := by ext i; fin_cases i; rfl
  simpa only [mPowK, hcomp] using h

lemma substructure_mem_mPowK {K : Subfield ℝ} {M : Type*} [(anPowerLang K).Structure M]
    (A : (anPowerLang K).Substructure M) (r : K) {x : M} (hx : x ∈ A) :
    mPowK K r x ∈ A :=
  A.fun_mem (RealExpansionFunc.familySym (powerUnaryFun r.val)
    (Or.inr (powerUnaryFun_mem_powerFunctionFamily r.property))) ![x]
        (fun i ↦ by fin_cases i; exact hx)

/-- Term representing `mPowK K r` in `anPowerLang K`. -/
noncomputable def anPowKTerm (K : Subfield ℝ) {α : Type*} (r : K)
    (t : (anPowerLang K).Term α) : (anPowerLang K).Term α :=
  Term.func (RealExpansionFunc.familySym (powerUnaryFun r.val)
    (Or.inr (powerUnaryFun_mem_powerFunctionFamily r.property))) ![t]

/-- Term representing a real constant `c : ℝ` in `anPowerLang K`. -/
noncomputable def anKConstTerm (K : Subfield ℝ) {α : Type*} (c : ℝ) :
    (anPowerLang K).Term α :=
  Term.func (RealExpansionFunc.constSym c) Fin.elim0

/-- Term representing addition in `anPowerLang K`. -/
noncomputable def anKAddTerm (K : Subfield ℝ) {α : Type*}
    (t₁ t₂ : (anPowerLang K).Term α) : (anPowerLang K).Term α :=
  Term.func RealExpansionFunc.addSym ![t₁, t₂]

/-- Term representing multiplication in `anPowerLang K`. -/
noncomputable def anKMulTerm (K : Subfield ℝ) {α : Type*}
    (t₁ t₂ : (anPowerLang K).Term α) : (anPowerLang K).Term α :=
  Term.func RealExpansionFunc.mulSym ![t₁, t₂]

/-- Formula representing `t₁ ≤ t₂` in `anPowerLang K`. -/
noncomputable def anKLeForm (K : Subfield ℝ) {α : Type*}
    (t₁ t₂ : (anPowerLang K).Term α) : (anPowerLang K).Formula α :=
  Relations.formula RealExpansionRel.leSym ![t₁, t₂]

/-- Formula representing `t₁ < t₂` in `anPowerLang K`. -/
noncomputable def anKLtForm (K : Subfield ℝ) {α : Type*}
    (t₁ t₂ : (anPowerLang K).Term α) : (anPowerLang K).Formula α :=
  anKLeForm K t₁ t₂ ⊓ (t₁.equal t₂).not

section RealizeK

variable {K : Subfield ℝ} {M : Type*} [(anPowerLang K).Structure M]
  [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M]

omit [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M] in
@[simp] lemma realize_anPowKTerm {α : Type*} (r : K) (t : (anPowerLang K).Term α) (v : α → M) :
    (anPowKTerm K r t).realize v = mPowK K r (t.realize v) := by
  have hvec : (fun i : Fin 1 ↦ (![t] i).realize v) = ![t.realize v] := by
    ext i; fin_cases i; rfl
  change Structure.funMap (L := anPowerLang K) _ (fun i ↦ (![t] i).realize v) = _
  rw [hvec]; rfl

@[simp] lemma realize_anKConstTerm {α : Type*} (c : ℝ) (v : α → M) :
    (anKConstTerm K c).realize v = mConst c := by
  have h := (anPowerBotToK K).map_onFunction (M := M) (RealExpansionFunc.constSym c) Fin.elim0
  simp only [anPowerBotToK_onFunction_constSym] at h
  change Structure.funMap (L := anPowerLang K) (RealExpansionFunc.constSym c)
    (fun i : Fin 0 ↦ Term.realize v (Fin.elim0 i)) = _
  rw [Subsingleton.elim (fun i : Fin 0 ↦ Term.realize v (Fin.elim0 i)) Fin.elim0, h]
  rfl

@[simp] lemma realize_anKAddTerm {α : Type*} (t₁ t₂ : (anPowerLang K).Term α) (v : α → M) :
    (anKAddTerm K t₁ t₂).realize v = mAdd (t₁.realize v) (t₂.realize v) := by
  have h := (anPowerBotToK K).map_onFunction (M := M) RealExpansionFunc.addSym
    ![t₁.realize v, t₂.realize v]
  simp only [anPowerBotToK_onFunction_addSym] at h
  change Structure.funMap (L := anPowerLang K) RealExpansionFunc.addSym
    (fun i ↦ (![t₁, t₂] i).realize v) = _
  have hvec : (fun i : Fin 2 ↦ (![t₁, t₂] i).realize v) = ![t₁.realize v, t₂.realize v] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, h]; rfl

@[simp] lemma realize_anKMulTerm {α : Type*} (t₁ t₂ : (anPowerLang K).Term α) (v : α → M) :
    (anKMulTerm K t₁ t₂).realize v = mMul (t₁.realize v) (t₂.realize v) := by
  have h := (anPowerBotToK K).map_onFunction (M := M) RealExpansionFunc.mulSym
    ![t₁.realize v, t₂.realize v]
  simp only [anPowerBotToK_onFunction_mulSym] at h
  change Structure.funMap (L := anPowerLang K) RealExpansionFunc.mulSym
    (fun i ↦ (![t₁, t₂] i).realize v) = _
  have hvec : (fun i : Fin 2 ↦ (![t₁, t₂] i).realize v) = ![t₁.realize v, t₂.realize v] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, h]; rfl

@[simp] lemma realize_anKLeForm {α : Type*} (t₁ t₂ : (anPowerLang K).Term α) (v : α → M) :
    (anKLeForm K t₁ t₂).Realize v ↔ mLe (t₁.realize v) (t₂.realize v) := by
  have h := (anPowerBotToK K).map_onRelation (M := M) RealExpansionRel.leSym
    ![t₁.realize v, t₂.realize v]
  simp only [anPowerBotToK_onRelation_leSym] at h
  have hmLe : mLe (t₁.realize v) (t₂.realize v) =
      Structure.RelMap (L := anPowerLang K) RealExpansionRel.leSym
        ![t₁.realize v, t₂.realize v] := h.symm
  simp only [anKLeForm, Relations.formula, Formula.Realize]
  rw [hmLe]
  refine iff_of_eq (congrArg (Structure.RelMap (L := anPowerLang K) RealExpansionRel.leSym) ?_)
  ext i; fin_cases i <;> simp

@[simp] lemma realize_anKLtForm {α : Type*} (t₁ t₂ : (anPowerLang K).Term α) (v : α → M) :
    (anKLtForm K t₁ t₂).Realize v ↔ mLt (t₁.realize v) (t₂.realize v) := by
  simp only [anKLtForm, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    realize_anKLeForm]
  rfl

end RealizeK

/-- Universal formula transfer from `ℝ` to any model of `anPowerTheory K`. -/
theorem anPowerK_transfer_forall {K : Subfield ℝ} {M : Type*} [(anPowerLang K).Structure M]
    [M ⊨ anPowerTheory K] {n : ℕ} (φ : (anPowerLang K).Formula (Fin n))
    (hR : ∀ v : Fin n → ℝ, φ.Realize v) :
    ∀ v : Fin n → M, φ.Realize v := by
  let σ : (anPowerLang K).Sentence := (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).iAlls (Fin n)
  have hσR : ℝ ⊨ σ := by
    rw [Sentence.Realize]
    simp only [σ, Formula.realize_iAlls, Formula.realize_relabel]
    intro v
    refine Eq.mp (congrArg (φ.Realize (M := ℝ)) ?_) (hR v)
    ext i; rfl
  have hσM : M ⊨ σ := Theory.realize_sentence_of_mem (anPowerTheory K)
    (mem_realExpansionTheory_iff.mpr hσR)
  rw [Sentence.Realize] at hσM
  simp only [σ, Formula.realize_iAlls, Formula.realize_relabel] at hσM
  intro v
  refine Eq.mp (congrArg (φ.Realize (M := M)) ?_) (hσM v)
  ext i; rfl

section PowerKLaws

variable {K : Subfield ℝ} {M : Type*} [(anPowerLang K).Structure M]
  [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M] [M ⊨ anPowerTheory K]

omit [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M] in
private lemma transfer_unary (φ : (anPowerLang K).Formula (Fin 1))
    (hR : ∀ x : ℝ, φ.Realize ![x]) (x : M) : φ.Realize ![x] :=
  anPowerK_transfer_forall φ (fun v ↦ by
    have hv : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
    rw [← hv]; exact hR (v 0)) ![x]

omit [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M] in
private lemma transfer_binary (φ : (anPowerLang K).Formula (Fin 2))
    (hR : ∀ x y : ℝ, φ.Realize ![x, y]) (x y : M) : φ.Realize ![x, y] :=
  anPowerK_transfer_forall φ (fun v ↦ by
    have hv : ![v 0, v 1] = v := funext fun i ↦ by fin_cases i <;> rfl
    rw [← hv]; exact hR (v 0) (v 1)) ![x, y]

lemma mPowK_of_nonpos (r : K) {x : M} (hx : mLe x (mConst 0)) : mPowK K r x = mConst 0 := by
  let xT : (anPowerLang K).Term (Fin 1) := Term.var 0
  have h := transfer_unary (M := M)
    ((anKLeForm K xT (anKConstTerm K 0)).imp ((anPowKTerm K r xT).equal (anKConstTerm K 0)))
    (fun a ↦ by
      simp only [Formula.realize_imp, realize_anKLeForm, Formula.realize_equal,
        realize_anPowKTerm, realize_anKConstTerm, xT, Term.realize_var, Matrix.cons_val_zero,
        mLe_real, mConst_real, mPowK_real]
      intro ha; simp [not_lt.mpr ha]) x
  simp only [Formula.realize_imp, realize_anKLeForm, Formula.realize_equal,
    realize_anPowKTerm, realize_anKConstTerm, xT, Term.realize_var, Matrix.cons_val_zero] at h
  exact h hx

lemma mPowK_pos (r : K) {x : M} (hx : mLt (mConst 0) x) : mLt (mConst 0) (mPowK K r x) := by
  let xT : (anPowerLang K).Term (Fin 1) := Term.var 0
  have h := transfer_unary (M := M)
    ((anKLtForm K (anKConstTerm K 0) xT).imp (anKLtForm K (anKConstTerm K 0) (anPowKTerm K r xT)))
    (fun a ↦ by
      simp only [Formula.realize_imp, realize_anKLtForm, realize_anPowKTerm, realize_anKConstTerm,
        xT, Term.realize_var, Matrix.cons_val_zero, mLt_real, mConst_real, mPowK_real]
      intro ha; simp [ha, Real.rpow_pos_of_pos ha]) x
  simp only [Formula.realize_imp, realize_anKLtForm, realize_anPowKTerm, realize_anKConstTerm,
    xT, Term.realize_var, Matrix.cons_val_zero] at h
  exact h hx

lemma mPowK_zero {x : M} (hx : mLt (mConst 0) x) : mPowK K 0 x = mConst 1 := by
  let xT : (anPowerLang K).Term (Fin 1) := Term.var 0
  have h := transfer_unary (M := M)
    ((anKLtForm K (anKConstTerm K 0) xT).imp ((anPowKTerm K 0 xT).equal (anKConstTerm K 1)))
    (fun a ↦ by
      simp only [Formula.realize_imp, realize_anKLtForm, Formula.realize_equal,
        realize_anPowKTerm, realize_anKConstTerm, xT, Term.realize_var, Matrix.cons_val_zero,
        mLt_real, mConst_real, mPowK_real, ZeroMemClass.coe_zero, Real.rpow_zero]
      intro ha; simp [ha]) x
  simp only [Formula.realize_imp, realize_anKLtForm, Formula.realize_equal,
    realize_anPowKTerm, realize_anKConstTerm, xT, Term.realize_var, Matrix.cons_val_zero] at h
  exact h hx

lemma mPowK_one {x : M} (hx : mLt (mConst 0) x) : mPowK K 1 x = x := by
  let xT : (anPowerLang K).Term (Fin 1) := Term.var 0
  have h := transfer_unary (M := M)
    ((anKLtForm K (anKConstTerm K 0) xT).imp ((anPowKTerm K 1 xT).equal xT))
    (fun a ↦ by
      simp only [Formula.realize_imp, realize_anKLtForm, Formula.realize_equal,
        realize_anPowKTerm, realize_anKConstTerm, xT, Term.realize_var, Matrix.cons_val_zero,
        mLt_real, mConst_real, mPowK_real, OneMemClass.coe_one, Real.rpow_one]
      intro ha; simp [ha]) x
  simp only [Formula.realize_imp, realize_anKLtForm, Formula.realize_equal,
    realize_anPowKTerm, realize_anKConstTerm, xT, Term.realize_var, Matrix.cons_val_zero] at h
  exact h hx

lemma mPowK_mul (r : K) {x y : M} (hx : mLt (mConst 0) x) (hy : mLt (mConst 0) y) :
    mPowK K r (mMul x y) = mMul (mPowK K r x) (mPowK K r y) := by
  let xT : (anPowerLang K).Term (Fin 2) := Term.var 0
  let yT : (anPowerLang K).Term (Fin 2) := Term.var 1
  have h := transfer_binary (M := M)
    ((anKLtForm K (anKConstTerm K 0) xT ⊓ anKLtForm K (anKConstTerm K 0) yT).imp
      ((anPowKTerm K r (anKMulTerm K xT yT)).equal
        (anKMulTerm K (anPowKTerm K r xT) (anPowKTerm K r yT))))
    (fun a b ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
        realize_anKLtForm, realize_anPowKTerm, realize_anKMulTerm, realize_anKConstTerm,
        xT, yT, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, mLt_real,
        mConst_real, mMul_real, mPowK_real]
      rintro ⟨ha, hb⟩
      have hab : 0 < a * b := mul_pos ha hb
      simp [ha, hb, hab, Real.mul_rpow ha.le hb.le]) x y
  simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
    realize_anKLtForm, realize_anPowKTerm, realize_anKMulTerm, realize_anKConstTerm,
    xT, yT, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h ⟨hx, hy⟩

lemma mPowK_add_exp (r s : K) {x : M} (hx : mLt (mConst 0) x) :
    mPowK K (r + s) x = mMul (mPowK K r x) (mPowK K s x) := by
  let xT : (anPowerLang K).Term (Fin 1) := Term.var 0
  have h := transfer_unary (M := M)
    ((anKLtForm K (anKConstTerm K 0) xT).imp
      ((anPowKTerm K (r + s) xT).equal
        (anKMulTerm K (anPowKTerm K r xT) (anPowKTerm K s xT))))
    (fun a ↦ by
      simp only [Formula.realize_imp, Formula.realize_equal, realize_anKLtForm,
        realize_anPowKTerm, realize_anKMulTerm, realize_anKConstTerm, xT, Term.realize_var,
        Matrix.cons_val_zero, mLt_real, mConst_real, mMul_real, mPowK_real]
      intro ha
      change (if 0 < a then a ^ (r.val + s.val) else 0) = _
      simp [ha, Real.rpow_add ha]) x
  simp only [Formula.realize_imp, Formula.realize_equal, realize_anKLtForm,
    realize_anPowKTerm, realize_anKMulTerm, realize_anKConstTerm, xT, Term.realize_var,
    Matrix.cons_val_zero] at h
  exact h hx

lemma mPowK_mul_exp (r s : K) {x : M} (hx : mLt (mConst 0) x) :
    mPowK K (r * s) x = mPowK K r (mPowK K s x) := by
  let xT : (anPowerLang K).Term (Fin 1) := Term.var 0
  have h := transfer_unary (M := M)
    ((anKLtForm K (anKConstTerm K 0) xT).imp
      ((anPowKTerm K (r * s) xT).equal (anPowKTerm K r (anPowKTerm K s xT))))
    (fun a ↦ by
      simp only [Formula.realize_imp, Formula.realize_equal, realize_anKLtForm,
        realize_anPowKTerm, realize_anKConstTerm, xT, Term.realize_var, Matrix.cons_val_zero,
        mLt_real, mConst_real, mPowK_real]
      intro ha
      have hpos : 0 < a ^ s.val := Real.rpow_pos_of_pos ha s.val
      change (if 0 < a then a ^ (r.val * s.val) else 0) = _
      simp [ha, hpos, ← Real.rpow_mul ha.le, mul_comm]) x
  simp only [Formula.realize_imp, Formula.realize_equal, realize_anKLtForm,
    realize_anPowKTerm, realize_anKConstTerm, xT, Term.realize_var, Matrix.cons_val_zero] at h
  exact h hx

omit [M ⊨ anPowerTheory K] in
lemma mPowK_ratCast (q : ℚ) (x : M) : mPowK K (q : K) x = mPow q x := by
  have h := (anPowerBotToK K).map_onFunction (M := M)
    (RealExpansionFunc.familySym (powerUnaryFun (q : ℝ)) (powerUnaryFun_rat_mem_anPowerBot q)) ![x]
  simp only [anPowerBotToK_onFunction_familySym] at h
  have hcoe : ((q : K) : ℝ) = (q : ℝ) := by simp
  change Structure.funMap (L := anPowerLang K)
    (RealExpansionFunc.familySym (powerUnaryFun ((q : K) : ℝ)) _) ![x] = _
  simp_rw [hcoe]
  exact h

lemma mPowK_smul_exp (q : ℚ) (r : K) {x : M} (hx : mLt (mConst 0) x) :
    mPowK K (q • r) x = mPow q (mPowK K r x) := by
  rw [Rat.smul_def, mPowK_mul_exp _ _ hx, mPowK_ratCast]

lemma mPowK_mConst (r : K) {c : ℝ} (hc : 0 < c) :
    mPowK K r (mConst (N := M) c) = mConst (c ^ r.val) := by
  have h := anPowerK_transfer_forall (K := K) (M := M) (n := 0)
    ((anPowKTerm K r (anKConstTerm K c)).equal (anKConstTerm K (c ^ r.val)))
    (fun _ ↦ by
      simp only [Formula.realize_equal, realize_anPowKTerm, realize_anKConstTerm,
        mConst_real, mPowK_real, hc, ↓reduceIte]) Fin.elim0
  simp only [Formula.realize_equal, realize_anPowKTerm, realize_anKConstTerm] at h
  exact h

lemma mPowK_le_mPowK_of_pos {r : K} (hr : 0 < r.val) {x y : M}
    (hx : mLt (mConst 0) x) (hxy : mLe x y) :
    mLe (mPowK K r x) (mPowK K r y) := by
  let xT : (anPowerLang K).Term (Fin 2) := Term.var 0
  let yT : (anPowerLang K).Term (Fin 2) := Term.var 1
  have h := transfer_binary (M := M)
    ((anKLtForm K (anKConstTerm K 0) xT ⊓ anKLeForm K xT yT).imp
      (anKLeForm K (anPowKTerm K r xT) (anPowKTerm K r yT)))
    (fun a b ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, realize_anKLtForm, realize_anKLeForm,
        realize_anPowKTerm, realize_anKConstTerm, xT, yT, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, mLt_real, mLe_real, mConst_real, mPowK_real]
      rintro ⟨ha, hab⟩
      have hb : 0 < b := ha.trans_le hab
      simp [ha, hb, Real.rpow_le_rpow ha.le hab hr.le]) x y
  simp only [Formula.realize_imp, Formula.realize_inf, realize_anKLtForm, realize_anKLeForm,
    realize_anPowKTerm, realize_anKConstTerm, xT, yT, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h ⟨hx, hxy⟩

lemma mPowK_lt_mPowK_of_pos {r : K} (hr : 0 < r.val) {x y : M}
    (hx : mLt (mConst 0) x) (hxy : mLt x y) :
    mLt (mPowK K r x) (mPowK K r y) := by
  let xT : (anPowerLang K).Term (Fin 2) := Term.var 0
  let yT : (anPowerLang K).Term (Fin 2) := Term.var 1
  have h := transfer_binary (M := M)
    ((anKLtForm K (anKConstTerm K 0) xT ⊓ anKLtForm K xT yT).imp
      (anKLtForm K (anPowKTerm K r xT) (anPowKTerm K r yT)))
    (fun a b ↦ by
      simp only [Formula.realize_imp, Formula.realize_inf, realize_anKLtForm, realize_anPowKTerm,
        realize_anKConstTerm, xT, yT, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, mLt_real, mConst_real, mPowK_real]
      rintro ⟨ha, hab⟩
      have hb : 0 < b := ha.trans hab
      simp [ha, hb, Real.rpow_lt_rpow ha.le hab hr]) x y
  simp only [Formula.realize_imp, Formula.realize_inf, realize_anKLtForm, realize_anPowKTerm,
    realize_anKConstTerm, xT, yT, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  exact h ⟨hx, hxy⟩

lemma mPowK_inv (r : K) {x : M} (hx : mLt (mConst 0) x) :
    mPowK K r (mInv x) = mInv (mPowK K r x) := by
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder M := anPowerBotLinearOrder M
  let _ : Field M := anPowerBotField M
  have _ : IsStrictOrderedRing M := anPowerBotIsStrictOrderedRing M
  have hx0 : (0 : M) < x := hx
  have hinv_pos : mLt (mConst 0) (mInv x) := inv_pos.mpr hx0
  have hmul : mMul (mPowK K r x) (mPowK K r (mInv x)) = mConst 1 := by
    rw [← mPowK_mul r hx hinv_pos, mMul_inv_cancel hx0.ne', mPowK_mConst r zero_lt_one,
      Real.one_rpow]
  exact eq_inv_of_mul_eq_one_right hmul

lemma mPowK_neg_exp (r : K) {x : M} (hx : mLt (mConst 0) x) :
    mPowK K (-r) x = mInv (mPowK K r x) := by
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : Field M := anPowerBotField M
  have hmul : mMul (mPowK K r x) (mPowK K (-r) x) = mConst 1 := by
    rw [← mPowK_add_exp r (-r) hx, add_neg_cancel, mPowK_zero hx]
  exact eq_inv_of_mul_eq_one_right hmul

lemma anBotArchEq_mPowK (r : K) {x y : M} (hx : mLt (mConst 0) x) (hy : mLt (mConst 0) y)
    (hxy : AnBotArchEq x y) : AnBotArchEq (mPowK K r x) (mPowK K r y) := by
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder M := anPowerBotLinearOrder M
  let _ : Field M := anPowerBotField M
  have _ : IsOrderedAddMonoid M := anPowerBotIsOrderedAddMonoid M
  have _ : IsStrictOrderedRing M := anPowerBotIsStrictOrderedRing M
  have hpos_case : ∀ (t : K), 0 < t.val → ∀ {u v : M}, mLt (mConst 0) u → mLt (mConst 0) v →
      AnBotArchLe u v → AnBotArchLe (mPowK K t u) (mPowK K t v) := by
    intro t ht u v hu hv ⟨C, hC, huv⟩
    have hu0 : (0 : M) < u := hu
    have hv0 : (0 : M) < v := hv
    have hpu : (0 : M) < mPowK K t u := mPowK_pos t hu
    have hpv : (0 : M) < mPowK K t v := mPowK_pos t hv
    have hCposM : mLt (mConst 0) (mConst (N := M) C) := (mConst_lt_iff 0 C).mpr hC
    have huv' : mLe u (mMul (mConst C) v) := by
      change mAbs u ≤ mConst C * mAbs v at huv
      rwa [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hu0, abs_of_pos hv0] at huv
    have hle := mPowK_le_mPowK_of_pos ht hu huv'
    rw [mPowK_mul t hCposM hv, mPowK_mConst t hC] at hle
    refine ⟨C ^ t.val, Real.rpow_pos_of_pos hC t.val, ?_⟩
    change mAbs (mPowK K t u) ≤ mConst (C ^ t.val) * mAbs (mPowK K t v)
    rw [mAbs_eq_abs, mAbs_eq_abs, abs_of_pos hpu, abs_of_pos hpv]
    exact hle
  rcases lt_trichotomy r.val 0 with hneg | hzero | hpos
  · have hpos' : 0 < (-r).val := neg_pos.mpr hneg
    have h1 := hpos_case (-r) hpos' hx hy hxy.1
    have h2 := hpos_case (-r) hpos' hy hx hxy.2
    have hinv_eq : AnBotArchEq (mInv (mPowK K r x)) (mInv (mPowK K r y)) := by
      rw [← mPowK_neg_exp r hx, ← mPowK_neg_exp r hy]
      exact ⟨h1, h2⟩
    have hinv_inv := anBotArchEq_inv (inv_ne_zero (mPowK_pos r hx).2.symm)
      (inv_ne_zero (mPowK_pos r hy).2.symm) hinv_eq
    have hi1 : mInv (mPowK K r x)⁻¹ = mPowK K r x := inv_inv (mPowK K r x)
    have hi2 : mInv (mPowK K r y)⁻¹ = mPowK K r y := inv_inv (mPowK K r y)
    rwa [hi1, hi2] at hinv_inv
  · have hr0 : r = 0 := Subtype.ext hzero
    subst hr0
    rw [mPowK_zero hx, mPowK_zero hy]
    exact anBotArchEq_refl _
  · exact ⟨hpos_case r hpos hx hy hxy.1, hpos_case r hpos hy hx hxy.2⟩

end PowerKLaws

/-! ### 2. Analytic-Power Bridge on `[-1, 1]` -/

/-- Auxiliary function `x ↦ (1 + x 0 / 2) ^ r` on `Fin 1 → ℝ`, analytic on a neighborhood of
`unitCube 1 = [-1, 1]`. -/
noncomputable def powerBridgeFun (r : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  (1 + x 0 / 2) ^ r

lemma powerBridgeFun_apply (r : ℝ) (x : Fin 1 → ℝ) :
    powerBridgeFun r x = (1 + x 0 / 2) ^ r := rfl

/-- `powerBridgeFun r` is real-analytic on a neighborhood of `unitCube 1`. -/
theorem analyticOnNhd_powerBridgeFun (r : ℝ) :
    AnalyticOnNhd ℝ (powerBridgeFun r) (unitCube 1) := by
  intro x hx
  have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := (mem_unitCube_iff.mp hx) 0
  have hpos : 0 < 1 + x 0 / 2 := by linarith
  have hlin : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ 1 + y 0 / 2) x := by
    have hproj : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).analyticAt x
    exact analyticAt_const.add (hproj.mul analyticAt_const)
  have hexp : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ Real.exp (Real.log (1 + y 0 / 2) * r)) x :=
    ((AnalyticAt.comp (g := Real.log) (f := fun y : Fin 1 → ℝ ↦ 1 + y 0 / 2)
      (analyticAt_log hpos) hlin).mul analyticAt_const).rexp'
  refine hexp.congr ?_
  have hcont : ContinuousAt (fun y : Fin 1 → ℝ ↦ 1 + y 0 / 2) x := hlin.continuousAt
  filter_upwards [hcont.eventually (Ioi_mem_nhds hpos)] with y hy
  dsimp only [powerBridgeFun]
  rw [Real.rpow_def_of_pos hy]

/-- Restricted analytic function symbol for `(1 + u / 2) ^ r` on `[-1, 1]` in `anPowerBotLang`. -/
lemma powerBridge_mem_anPowerBot (r : ℝ) :
    (unitCube 1).indicator (powerBridgeFun r) ∈ anPowerFamily ⊥ 1 :=
  Or.inl (indicator_unitCube_mem_restrictedAnalyticFamily (analyticOnNhd_powerBridgeFun r))

/-- Semantic evaluation of the restricted analytic bridge function for exponent `r : ℝ`. -/
noncomputable def mPowerBridge {M : Type*} [anPowerBotLang.Structure M] (r : ℝ) (u : M) : M :=
  Structure.funMap (L := anPowerBotLang)
    (RealExpansionFunc.familySym ((unitCube 1).indicator (powerBridgeFun r))
      (powerBridge_mem_anPowerBot r)) ![u]

lemma map_mPowerBridge {M N : Type*} [anPowerBotLang.Structure M] [anPowerBotLang.Structure N]
    (g : M ↪[anPowerBotLang] N) (r : ℝ) (u : M) :
    g (mPowerBridge r u) = mPowerBridge r (g u) := by
  have h := g.map_fun (RealExpansionFunc.familySym ((unitCube 1).indicator (powerBridgeFun r))
    (powerBridge_mem_anPowerBot r)) ![u]
  have hcomp : (g ∘ ![u]) = ![g u] := by ext i; fin_cases i; rfl
  simpa only [mPowerBridge, hcomp] using h

lemma substructure_mem_mPowerBridge {M : Type*} [anPowerBotLang.Structure M]
    (B : anPowerBotLang.Substructure M) (r : ℝ) {u : M} (hu : u ∈ B) :
    mPowerBridge r u ∈ B :=
  B.fun_mem (RealExpansionFunc.familySym ((unitCube 1).indicator (powerBridgeFun r))
    (powerBridge_mem_anPowerBot r)) ![u] (fun i ↦ by fin_cases i; exact hu)

/-- **Analytic-Power Bridge**: in every model of `anPowerTheory K`, for every `r : K` and
`u ∈ [-1, 1]`, `(1 + u * (1/2))^r = mPowerBridge r.1 u`. -/
theorem mPowK_one_add_half_eq {K : Subfield ℝ} {M : Type*} [(anPowerLang K).Structure M]
    [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M] [M ⊨ anPowerTheory K]
    (r : K) {u : M} (hlo : mLe (mConst (-1)) u) (hhi : mLe u (mConst 1)) :
    mPowK K r (mAdd (mConst 1) (mMul u (mConst (1 / 2)))) = mPowerBridge r.val u := by
  let uT : (anPowerLang K).Term (Fin 1) := Term.var 0
  let bridgeT : (anPowerLang K).Term (Fin 1) :=
    (anPowerBotToK K).onTerm (Term.func
      (RealExpansionFunc.familySym ((unitCube 1).indicator (powerBridgeFun r.val))
        (powerBridge_mem_anPowerBot r.val)) ![Term.var 0])
  let φ : (anPowerLang K).Formula (Fin 1) :=
    (anKLeForm K (anKConstTerm K (-1)) uT ⊓ anKLeForm K uT (anKConstTerm K 1)).imp
      ((anPowKTerm K r (anKAddTerm K (anKConstTerm K 1)
        (anKMulTerm K uT (anKConstTerm K (1 / 2))))).equal bridgeT)
  have hbridge_R : ∀ x : ℝ, bridgeT.realize ![x] = mPowerBridge r.val x := fun x ↦ by
    dsimp only [bridgeT]
    rw [LHom.realize_onTerm]
    have hvec : (fun i : Fin 1 ↦ (![Term.var (L := anPowerBotLang) (0 : Fin 1)] i).realize ![x]) =
        ![x] := by ext i; fin_cases i; rfl
    change Structure.funMap (L := anPowerBotLang) _ _ = _
    rw [hvec]; rfl
  have hbridge_M : ∀ x : M, bridgeT.realize ![x] = mPowerBridge r.val x := fun x ↦ by
    dsimp only [bridgeT]
    rw [LHom.realize_onTerm]
    have hvec : (fun i : Fin 1 ↦ (![Term.var (L := anPowerBotLang) (0 : Fin 1)] i).realize ![x]) =
        ![x] := by ext i; fin_cases i; rfl
    change Structure.funMap (L := anPowerBotLang) _ _ = _
    rw [hvec]; rfl
  have hR : ∀ a : ℝ, φ.Realize ![a] := fun a ↦ by
    simp only [φ, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
      realize_anKLeForm, realize_anKConstTerm, realize_anPowKTerm, realize_anKAddTerm,
      realize_anKMulTerm, hbridge_R, uT, Term.realize_var, Matrix.cons_val_zero,
      mLe_real, mConst_real, mAdd_real, mMul_real, mPowK_real]
    rintro ⟨ha1, ha2⟩
    have hpos : 0 < 1 + a * (1 / 2) := by linarith
    have hcube : ![a] ∈ unitCube 1 := mem_unitCube_iff.mpr fun i ↦ by fin_cases i; exact ⟨ha1, ha2⟩
    change (if 0 < 1 + a * (1 / 2) then (1 + a * (1 / 2)) ^ r.val else 0) =
      (unitCube 1).indicator (powerBridgeFun r.val) ![a]
    simp only [hpos, ↓reduceIte]
    rw [Set.indicator_of_mem hcube, powerBridgeFun_apply]
    congr 1; simp only [Matrix.cons_val_zero]; ring
  have hM := transfer_unary (M := M) φ hR u
  simp only [φ, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
    realize_anKLeForm, realize_anKConstTerm, realize_anPowKTerm, realize_anKAddTerm,
    realize_anKMulTerm, hbridge_M, uT, Term.realize_var, Matrix.cons_val_zero] at hM
  exact hM ⟨hlo, hhi⟩

/-! ### 3. Substructure Reducts, Value Groups, and Lifting to `anPowerLang K` -/

section SubstructureLifting

variable {K : Subfield ℝ} {M N : Type*} [(anPowerLang K).Structure M]
  [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M]
  [(anPowerLang K).Structure N] [anPowerBotLang.Structure N] [(anPowerBotToK K).IsExpansionOn N]

/-- View an `anPowerLang K`-substructure as an `anPowerBotLang`-substructure with the exact same
carrier set. -/
noncomputable def substructureToBot (A : (anPowerLang K).Substructure M) :
    anPowerBotLang.Substructure M where
  carrier := (A : Set M)
  fun_mem {n} f xs hxs := by
    have h := (anPowerBotToK K).map_onFunction (M := M) f xs
    rw [← h]
    exact A.fun_mem ((anPowerBotToK K).onFunction f) xs hxs

@[simp] lemma mem_substructureToBot_iff (A : (anPowerLang K).Substructure M) (x : M) :
    x ∈ substructureToBot (K := K) A ↔ x ∈ A := Iff.rfl

/-- View an `anPowerLang K`-embedding from `A` into `N` as an `anPowerBotLang`-embedding from
`substructureToBot A` into `N`. -/
noncomputable def embeddingToBot {A : (anPowerLang K).Substructure M} (f : A ↪[anPowerLang K] N) :
    substructureToBot (K := K) A ↪[anPowerBotLang] N where
  toFun x := f ⟨x.val, x.property⟩
  inj' _ _ h := Subtype.ext (congrArg Subtype.val (f.injective h))
  map_fun' {n} fn xs := by
    have hM := (anPowerBotToK K).map_onFunction (M := M) fn (fun i ↦ (xs i).val)
    have hN := (anPowerBotToK K).map_onFunction (M :=
        N) fn (fun i ↦ f ⟨(xs i).val, (xs i).property⟩)
    change f ⟨Structure.funMap (L := anPowerBotLang) fn (fun i ↦ (xs i).val), _⟩ =
      Structure.funMap (L := anPowerBotLang) fn (fun i ↦ f ⟨(xs i).val, (xs i).property⟩)
    have hmap := f.map_fun ((anPowerBotToK K).onFunction fn) (fun i ↦ ⟨(xs i).val, (xs i).property⟩)
    rw [← hN]
    refine Eq.trans ?_ hmap
    congr 1; exact Subtype.ext hM.symm
  map_rel' {n} r xs := by
    have hM := (anPowerBotToK K).map_onRelation (M := M) r (fun i ↦ (xs i).val)
    have hN := (anPowerBotToK K).map_onRelation (M := N) r (fun i ↦ f ⟨(xs i).val, (xs i).property⟩)
    change Structure.RelMap (L := anPowerBotLang) r (fun i ↦ f ⟨(xs i).val, (xs i).property⟩) ↔
      Structure.RelMap (L := anPowerBotLang) r (fun i ↦ (xs i).val)
    rw [← hM, ← hN]
    exact f.map_rel ((anPowerBotToK K).onRelation r) (fun i ↦ ⟨(xs i).val, (xs i).property⟩)

@[simp] lemma embeddingToBot_apply {A : (anPowerLang K).Substructure M} (f : A ↪[anPowerLang K] N)
    (x : substructureToBot (K := K) A) :
    embeddingToBot f x = f ⟨x.val, x.property⟩ := rfl

/-- Lift an `anPowerBotLang`-substructure `B` closed under `mPowK K r` (`r : K`) to an
`anPowerLang K`-substructure with the exact same carrier. -/
noncomputable def liftSubstructureFromBot (B : anPowerBotLang.Substructure M)
    (hpow : ∀ (r : K) (x : M), x ∈ B → mPowK K r x ∈ B) : (anPowerLang K).Substructure M where
  carrier := (B : Set M)
  fun_mem {n} f xs hxs := by
    have hbot : ∀ (g : anPowerBotLang.Functions n),
        Structure.funMap (L := anPowerLang K) ((anPowerBotToK K).onFunction g) xs ∈ B := fun g ↦ by
      rw [(anPowerBotToK K).map_onFunction (M := M) g xs]
      exact B.fun_mem g xs hxs
    cases f with
    | constSym r => exact hbot (RealExpansionFunc.constSym r)
    | addSym => exact hbot RealExpansionFunc.addSym
    | mulSym => exact hbot RealExpansionFunc.mulSym
    | familySym fn hfn =>
      rcases mem_anPowerFamily_iff.mp hfn with han | hpw
      · exact hbot (RealExpansionFunc.familySym fn (Or.inl han))
      · rcases n with _ | _ | n
        · exact hpw.elim
        · rcases mem_powerFunctionFamily_one_iff.mp hpw with ⟨r, hr, rfl⟩
          have hxs1 : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
          rw [hxs1]
          exact hpow ⟨r, hr⟩ (xs 0) (hxs 0)
        · exact hpw.elim

@[simp] lemma mem_liftSubstructureFromBot_iff (B : anPowerBotLang.Substructure M)
    (hpow : ∀ (r : K) (x : M), x ∈ B → mPowK K r x ∈ B) (x : M) :
    x ∈ liftSubstructureFromBot B hpow ↔ x ∈ B := Iff.rfl

/-- Lift an `anPowerBotLang`-embedding `g : B ↪ N` that preserves `mPowK K r` to an
`anPowerLang K`-embedding of `liftSubstructureFromBot B hpow` into `N`. -/
noncomputable def liftEmbeddingFromBot {B : anPowerBotLang.Substructure M}
    (hpow : ∀ (r : K) (x : M), x ∈ B → mPowK K r x ∈ B)
    (g : B ↪[anPowerBotLang] N)
    (hmap_pow : ∀ (r : K) (x : B), g ⟨mPowK K r x.val, hpow r x.val x.property⟩ = mPowK K r (g x)) :
    liftSubstructureFromBot B hpow ↪[anPowerLang K] N where
  toFun x := g ⟨x.val, x.property⟩
  inj' _ _ h := Subtype.ext (congrArg Subtype.val (g.injective h))
  map_fun' {n} f xs := by
    have hbot : ∀ (fn : anPowerBotLang.Functions n),
        g ⟨Structure.funMap (L := anPowerLang K) ((anPowerBotToK K).onFunction fn)
            (fun i ↦ (xs i).val),
          ((liftSubstructureFromBot B hpow).fun_mem ((anPowerBotToK K).onFunction fn)
            (fun i ↦ (xs i).val) (fun i ↦ (xs i).property))⟩ =
          Structure.funMap (L := anPowerLang K) ((anPowerBotToK K).onFunction fn)
            (fun i ↦ g ⟨(xs i).val, (xs i).property⟩) := fun fn ↦ by
      have hM := (anPowerBotToK K).map_onFunction (M := M) fn (fun i ↦ (xs i).val)
      have hN := (anPowerBotToK K).map_onFunction (M :=
          N) fn (fun i ↦ g ⟨(xs i).val, (xs i).property⟩)
      rw [hN]
      have hmemB : Structure.funMap (L := anPowerLang K) ((anPowerBotToK K).onFunction fn)
          (fun i ↦ (xs i).val) ∈ B :=
        (liftSubstructureFromBot B hpow).fun_mem ((anPowerBotToK K).onFunction fn)
          (fun i ↦ (xs i).val) (fun i ↦ (xs i).property)
      have hsub : (⟨Structure.funMap (L := anPowerLang K) ((anPowerBotToK K).onFunction fn)
            (fun i ↦ (xs i).val), hmemB⟩ : B) =
          Structure.funMap (L := anPowerBotLang) fn (fun i ↦ (⟨(xs i).val, (xs i).property⟩ : B)) :=
        Subtype.ext hM
      rw [hsub]
      exact g.map_fun fn (fun i ↦ ⟨(xs i).val, (xs i).property⟩)
    cases f with
    | constSym r => exact hbot (RealExpansionFunc.constSym r)
    | addSym => exact hbot RealExpansionFunc.addSym
    | mulSym => exact hbot RealExpansionFunc.mulSym
    | familySym fn hfn =>
      rcases mem_anPowerFamily_iff.mp hfn with han | hpw
      · exact hbot (RealExpansionFunc.familySym fn (Or.inl han))
      · rcases n with _ | _ | n
        · exact hpw.elim
        · rcases mem_powerFunctionFamily_one_iff.mp hpw with ⟨r, hr, rfl⟩
          have hxs1 : (fun i : Fin 1 ↦ (xs i).val) = ![(xs 0).val] :=
            funext fun i ↦ by fin_cases i; rfl
          have hgx1 : (fun i : Fin 1 ↦ g ⟨(xs i).val, (xs i).property⟩) =
              ![g ⟨(xs 0).val, (xs 0).property⟩] :=
            funext fun i ↦ by fin_cases i; rfl
          change g ⟨Structure.funMap (L := anPowerLang K)
            (RealExpansionFunc.familySym (powerUnaryFun r) hfn) (fun i ↦ (xs i).val),
            (liftSubstructureFromBot B hpow).fun_mem
              (RealExpansionFunc.familySym (powerUnaryFun r) hfn)
              (fun i ↦ (xs i).val) (fun i ↦ (xs i).property)⟩ =
            Structure.funMap (L := anPowerLang K)
              (RealExpansionFunc.familySym (powerUnaryFun r) hfn)
              (fun i ↦ g ⟨(xs i).val, (xs i).property⟩)
          rw [hgx1]
          have hlhs : (⟨Structure.funMap (L := anPowerLang K)
              (RealExpansionFunc.familySym (powerUnaryFun r) hfn) (fun i ↦ (xs i).val),
              (liftSubstructureFromBot B hpow).fun_mem
                (RealExpansionFunc.familySym (powerUnaryFun r) hfn)
                (fun i ↦ (xs i).val) (fun i ↦ (xs i).property)⟩ : B) =
              ⟨mPowK K ⟨r, hr⟩ (xs 0).val, hpow ⟨r, hr⟩ (xs 0).val (xs 0).property⟩ :=
            Subtype.ext (congrArg
              (Structure.funMap (L := anPowerLang K)
                (RealExpansionFunc.familySym (powerUnaryFun r) hfn)) hxs1)
          rw [hlhs]
          exact hmap_pow ⟨r, hr⟩ ⟨(xs 0).val, (xs 0).property⟩
        · exact hpw.elim
  map_rel' {n} r xs := by
    cases r
    have hM := (anPowerBotToK K).map_onRelation (M := M) RealExpansionRel.leSym
      (fun i ↦ (xs i).val)
    have hN := (anPowerBotToK K).map_onRelation (M := N) RealExpansionRel.leSym
      (fun i ↦ g ⟨(xs i).val, (xs i).property⟩)
    rw [anPowerBotToK_onRelation_leSym] at hM hN
    change Structure.RelMap (L := anPowerLang K) RealExpansionRel.leSym
      (fun i ↦ g ⟨(xs i).val, (xs i).property⟩) ↔
      Structure.RelMap (L := anPowerLang K) RealExpansionRel.leSym (fun i ↦ (xs i).val)
    rw [hM, hN]
    exact g.map_rel RealExpansionRel.leSym (fun i ↦ ⟨(xs i).val, (xs i).property⟩)

@[simp] lemma liftEmbeddingFromBot_apply {B : anPowerBotLang.Substructure M}
    (hpow : ∀ (r : K) (x : M), x ∈ B → mPowK K r x ∈ B)
    (g : B ↪[anPowerBotLang] N)
    (hmap_pow : ∀ (r : K) (x : B), g ⟨mPowK K r x.val, hpow r x.val x.property⟩ = mPowK K r (g x))
    (x : liftSubstructureFromBot B hpow) :
    liftEmbeddingFromBot hpow g hmap_pow x = g ⟨x.val, x.property⟩ := rfl

end SubstructureLifting

section SubstructureEmbeddingOps

variable {M N : Type*} [anPowerBotLang.Structure M] [anPowerBotLang.Structure N]

lemma subEmb_mConst {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N) (r : ℝ) :
    g ⟨mConst r, substructure_mConst_mem B r⟩ = mConst r := by
  have h : (⟨mConst r, substructure_mConst_mem B r⟩ : B) = mConst r :=
    Subtype.ext (map_mConst B.subtype r).symm
  rw [h, map_mConst g]

lemma subEmb_mAdd {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N) (x y : B) :
    g ⟨mAdd x.val y.val, substructure_mAdd_mem B x.property y.property⟩ = mAdd (g x) (g y) := by
  have h : (⟨mAdd x.val y.val, substructure_mAdd_mem B x.property y.property⟩ : B) = mAdd x y :=
    Subtype.ext (map_mAdd B.subtype x y).symm
  rw [h, map_mAdd g]

lemma subEmb_mMul {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N) (x y : B) :
    g ⟨mMul x.val y.val, substructure_mMul_mem B x.property y.property⟩ = mMul (g x) (g y) := by
  have h : (⟨mMul x.val y.val, substructure_mMul_mem B x.property y.property⟩ : B) = mMul x y :=
    Subtype.ext (map_mMul B.subtype x y).symm
  rw [h, map_mMul g]

lemma subEmb_mInv {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N) (x : B) :
    g ⟨mInv x.val, substructure_mInv_mem B x.property⟩ = mInv (g x) := by
  have h : (⟨mInv x.val, substructure_mInv_mem B x.property⟩ : B) = mInv x :=
    Subtype.ext (map_mInv B.subtype x).symm
  rw [h, map_mInv g]

lemma subEmb_mPow {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N)
    (q : ℚ) (x : B) :
    g ⟨mPow q x.val, substructure_mPow_mem B q x.property⟩ = mPow q (g x) := by
  have h : (⟨mPow q x.val, substructure_mPow_mem B q x.property⟩ : B) = mPow q x :=
    Subtype.ext (map_mPow B.subtype q x).symm
  rw [h, map_mPow g]

lemma subEmb_mPowerBridge {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N)
    (r : ℝ) (u : B) :
    g ⟨mPowerBridge r u.val, substructure_mem_mPowerBridge B r u.property⟩ =
        mPowerBridge r (g u) := by
  have h : (⟨mPowerBridge r u.val, substructure_mem_mPowerBridge B r u.property⟩ : B) =
      mPowerBridge r u :=
    Subtype.ext (map_mPowerBridge B.subtype r u).symm
  rw [h, map_mPowerBridge g]

lemma subEmb_mLe_iff {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N) (x y : B) :
    mLe (g x) (g y) ↔ mLe x.val y.val :=
  (map_mLe_iff g x y).trans (map_mLe_iff B.subtype x y).symm

lemma subEmb_mLt_iff {B : anPowerBotLang.Substructure M} (g : B ↪[anPowerBotLang] N) (x y : B) :
    mLt (g x) (g y) ↔ mLt x.val y.val :=
  (map_mLt_iff g x y).trans (map_mLt_iff B.subtype x y).symm

lemma subEmb_mPowK {K : Subfield ℝ} {P Q : Type*} [(anPowerLang K).Structure P]
    [(anPowerLang K).Structure Q] {A : (anPowerLang K).Substructure P}
    (f : A ↪[anPowerLang K] Q) (t : K) (a : A) :
    f ⟨mPowK K t a.val, substructure_mem_mPowK A t a.property⟩ = mPowK K t (f a) := by
  have h : (⟨mPowK K t a.val, substructure_mem_mPowK A t a.property⟩ : A) = mPowK K t a :=
    Subtype.ext (map_mPowK A.subtype t a).symm
  rw [h, map_mPowK f]

end SubstructureEmbeddingOps

/-! ### 4. Value Group of `A_V` and Power-Closure Lifting -/

section ValueGroupAndLift

variable {K : Subfield ℝ} {M N : Type*} [(anPowerLang K).Structure M]
  [anPowerBotLang.Structure M] [(anPowerBotToK K).IsExpansionOn M] [M ⊨ anPowerTheory K]

/-- Every element of `Substructure.closure anPowerBotLang (X ∪ f '' Y)` already belongs to the
closure of `X ∪ f '' S` for some finite `S : Finset ι` with `↑S ⊆ Y`. -/
lemma mem_closure_union_image_iff {ι : Type*} (X : Set M) (Y : Set ι) (φ : ι → M) (x : M) :
    x ∈ Substructure.closure anPowerBotLang (X ∪ φ '' Y) ↔
      ∃ S : Finset ι, (S : Set ι) ⊆ Y ∧
        x ∈ Substructure.closure anPowerBotLang (X ∪ φ '' (S : Set ι)) := by
  classical
  constructor
  · intro hx
    refine Substructure.closure_induction
      (p := fun z ↦ ∃ S : Finset ι, (S : Set ι) ⊆ Y ∧
        z ∈ Substructure.closure anPowerBotLang (X ∪ φ '' (S : Set ι))) hx ?_ ?_
    · rintro z (hzX | ⟨i, hiY, rfl⟩)
      · exact ⟨∅, by simp, Substructure.subset_closure (Or.inl hzX)⟩
      · exact ⟨{i}, by simpa using hiY,
          Substructure.subset_closure (Or.inr ⟨i, Finset.mem_coe.mpr (Finset.mem_singleton_self i),
            rfl⟩)⟩
    · intro n fn xs ih
      choose Ss hSs hxs using ih
      let Stot : Finset ι := Finset.univ.biUnion Ss
      refine ⟨Stot, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hi) with ⟨j, _, hj⟩
        exact hSs j hj
      · refine (Substructure.closure anPowerBotLang (X ∪ φ '' (Stot : Set ι))).fun_mem fn xs
          fun j ↦ Substructure.closure_mono ?_ (hxs j)
        exact Set.union_subset_union_right X
          (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Ss
            (Finset.mem_univ j))))
  · rintro ⟨S, hSY, hxS⟩
    exact Substructure.closure_mono
      (Set.union_subset_union_right X (Set.image_mono hSY)) hxS

/-- **Finite-Generator Value Group**: if `A` is an `L_K`-substructure and `b₁ > 0` has
`v(b₁) ∉ v(A)`, then every nonzero element of `cl_{L₀}(A ∪ {b₁^r | r ∈ S})` (`S : Finset K`)
is Archimedean-equivalent to `a₁ * b₁^s` for some `a₁ ∈ A_{>0}` and `s ∈ span_ℚ(S)`. -/
theorem valGroup_closure_finset (A : (anPowerLang K).Substructure M) {b₁ : M}
    (hb₁_pos : mLt (mConst 0) b₁) (hb₁_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq b₁ a)
    (S : Finset K) :
    ∀ x : M,
      x ∈ Substructure.closure anPowerBotLang
        ((A : Set M) ∪ (fun r : K ↦ mPowK K r b₁) '' (S : Set K)) →
      x ≠ mConst 0 →
      ∃ (a₁ : A) (s : K), s ∈ Submodule.span ℚ (S : Set K) ∧
        mLt (mConst 0) a₁.val ∧ AnBotArchEq x (mMul a₁.val (mPowK K s b₁)) := by
  classical
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder M := anPowerBotLinearOrder M
  let _ : Field M := anPowerBotField M
  have _ : IsOrderedAddMonoid M := anPowerBotIsOrderedAddMonoid M
  have _ : IsStrictOrderedRing M := anPowerBotIsStrictOrderedRing M
  induction S using Finset.induction_on with
  | empty =>
    intro x hx hxne
    have hcl : Substructure.closure anPowerBotLang
        ((A : Set M) ∪ (fun r : K ↦ mPowK K r b₁) '' (∅ : Finset K)) =
        substructureToBot (K := K) A := by
      simp only [Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact Substructure.closure_eq_of_le (le_rfl : (A : Set M) ⊆ _)
        (Substructure.subset_closure)
    rw [hcl, mem_substructureToBot_iff] at hx
    have habs_mem : mAbs x ∈ A := substructure_mAbs_mem (substructureToBot (K := K) A) hx
    have habs_pos : mLt (mConst 0) (mAbs x) := by
      change (0 : M) < mAbs x; rw [mAbs_eq_abs]; exact abs_pos.mpr hxne
    refine ⟨⟨mAbs x, habs_mem⟩, 0, Submodule.zero_mem _, habs_pos, ?_⟩
    rw [mPowK_zero hb₁_pos, mMul_comm, mOne_mul]
    exact anBotArchEq_abs x
  | @insert r S _ ih =>
    intro x hx hxne
    let BS : anPowerBotLang.Substructure M :=
      Substructure.closure anPowerBotLang ((A : Set M) ∪ (fun t : K ↦ mPowK K t b₁) '' (S : Set K))
    have hcl_eq : Substructure.closure anPowerBotLang
        ((A : Set M) ∪ (fun t : K ↦ mPowK K t b₁) '' (insert r S : Finset K)) =
        Substructure.closure anPowerBotLang ((BS : Set M) ∪ {mPowK K r b₁}) := by
      refine le_antisymm ?_ ?_
      · rw [Substructure.closure_le]
        rintro z (hzA | ⟨t, ht, rfl⟩)
        · exact Substructure.subset_closure (Or.inl (Substructure.subset_closure (Or.inl hzA)))
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | htS
          · exact Substructure.subset_closure (Or.inr rfl)
          · exact Substructure.subset_closure
              (Or.inl (Substructure.subset_closure (Or.inr ⟨t, Finset.mem_coe.mpr htS, rfl⟩)))
      · rw [Substructure.closure_le]
        rintro z (hzBS | rfl)
        · exact Substructure.closure_mono
            (Set.union_subset_union_right _
              (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert r S)))) hzBS
        · exact Substructure.subset_closure
            (Or.inr ⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self r S), rfl⟩)
    rw [hcl_eq] at hx
    by_cases hrS : r ∈ Submodule.span ℚ (S : Set K)
    · -- `r` is already in `span_ℚ(S)`, so `b₁^r ∈ BS`.
      let W : Submodule ℚ K :=
        { carrier := {t : K | mPowK K t b₁ ∈ BS}
          zero_mem' := by
            change mPowK K 0 b₁ ∈ BS
            rw [mPowK_zero hb₁_pos]
            exact substructure_mConst_mem BS 1
          add_mem' := fun {t₁ t₂} h₁ h₂ ↦ by
            change mPowK K (t₁ + t₂) b₁ ∈ BS
            rw [mPowK_add_exp t₁ t₂ hb₁_pos]
            exact substructure_mMul_mem BS h₁ h₂
          smul_mem' := fun q {t} ht ↦ by
            change mPowK K (q • t) b₁ ∈ BS
            rw [mPowK_smul_exp q t hb₁_pos]
            exact substructure_mPow_mem BS q ht }
      have hSW : (S : Set K) ⊆ (W : Set K) := fun t ht ↦
        Substructure.subset_closure (Or.inr ⟨t, ht, rfl⟩)
      have hrBS : mPowK K r b₁ ∈ BS := (Submodule.span_le.mpr hSW) hrS
      have hBS_eq : Substructure.closure anPowerBotLang ((BS : Set M) ∪ {mPowK K r b₁}) = BS :=
        Substructure.closure_eq_of_le (Set.union_subset le_rfl (Set.singleton_subset_iff.mpr hrBS))
          (Substructure.subset_closure.trans (Substructure.closure_mono Set.subset_union_left))
      rw [hBS_eq] at hx
      obtain ⟨a₁, s, hsS, ha₁, heq⟩ := ih x hx hxne
      exact ⟨a₁, s, Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert r S)) hsS,
        ha₁, heq⟩
    · -- `r ∉ span_ℚ(S)`, so `v(b₁^r) ∉ v(BS)`; apply `valuation_property_of_not_archEq`.
      have hr_val : ∀ z ∈ BS, z ≠ mConst 0 → ¬ AnBotArchEq (mPowK K r b₁) z := by
        intro z hzBS hzne harch
        obtain ⟨a₁, s, hsS, ha₁_pos, hza⟩ := ih z hzBS hzne
        have hrs_ne : r - s ≠ 0 := sub_ne_zero.mpr fun h ↦ hrS (h ▸ hsS)
        have h1 : AnBotArchEq (mPowK K r b₁) (mMul a₁.val (mPowK K s b₁)) :=
          anBotArchEq_trans harch hza
        have h2 := anBotArchEq_mul h1 (anBotArchEq_refl (mPowK K (-s) b₁))
        have hL : mMul (mPowK K r b₁) (mPowK K (-s) b₁) = mPowK K (r - s) b₁ := by
          rw [← mPowK_add_exp r (-s) hb₁_pos, sub_eq_add_neg]
        have hR : mMul (mMul a₁.val (mPowK K s b₁)) (mPowK K (-s) b₁) = a₁.val := by
          rw [mMul_assoc, ← mPowK_add_exp s (-s) hb₁_pos, add_neg_cancel, mPowK_zero hb₁_pos,
            mMul_comm, mOne_mul]
        rw [hL, hR] at h2
        have h3 := anBotArchEq_mPowK (r - s)⁻¹ (mPowK_pos (r - s) hb₁_pos) ha₁_pos h2
        rw [← mPowK_mul_exp (r - s)⁻¹ (r - s) hb₁_pos, inv_mul_cancel₀ hrs_ne,
          mPowK_one hb₁_pos] at h3
        exact hb₁_val (mPowK K (r - s)⁻¹ a₁.val) (substructure_mem_mPowK A _ a₁.property)
          (mPowK_pos (r - s)⁻¹ ha₁_pos).2.symm h3
      obtain ⟨z₁, q, hz₁_pos, hxz⟩ :=
        valuation_property_of_not_archEq BS (mPowK_pos r hb₁_pos) hr_val hx hxne
      obtain ⟨a₁, s, hsS, ha₁_pos, hza⟩ := ih z₁.val z₁.property hz₁_pos.2.symm
      refine ⟨a₁, s + q • r, ?_, ha₁_pos, ?_⟩
      · refine Submodule.add_mem _
          (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert r S)) hsS)
          (Submodule.smul_mem _ q
            (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self r S))))
      · have hmul := anBotArchEq_mul hza (anBotArchEq_refl (mPow q (mPowK K r b₁)))
        have hrew : mMul (mMul a₁.val (mPowK K s b₁)) (mPow q (mPowK K r b₁)) =
            mMul a₁.val (mPowK K (s + q • r) b₁) := by
          rw [mMul_assoc, ← mPowK_smul_exp q r hb₁_pos, ← mPowK_add_exp s (q • r) hb₁_pos]
        rw [hrew] at hmul
        exact anBotArchEq_trans hxz hmul

/-- **Submodule Value Group**: for any `ℚ`-subspace `V : Submodule ℚ K`, `L_K`-substructure `A`,
and `b₁ > 0` with `v(b₁) ∉ v(A)`, every nonzero element of `cl_{L₀}(A ∪ {b₁^r | r ∈ V})`
is Archimedean-equivalent to `a₁ * b₁^s` for some `a₁ ∈ A_{>0}` and `s ∈ V`. -/
theorem valGroup_closure_submodule (A : (anPowerLang K).Substructure M) {b₁ : M}
    (hb₁_pos : mLt (mConst 0) b₁) (hb₁_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq b₁ a)
    (V : Submodule ℚ K) {x : M}
    (hx : x ∈ Substructure.closure anPowerBotLang
      ((A : Set M) ∪ (fun r : K ↦ mPowK K r b₁) '' (V : Set K)))
    (hxne : x ≠ mConst 0) :
    ∃ (a₁ : A) (s : K), s ∈ V ∧ mLt (mConst 0) a₁.val ∧
      AnBotArchEq x (mMul a₁.val (mPowK K s b₁)) := by
  obtain ⟨S, hSV, hxS⟩ :=
    (mem_closure_union_image_iff (A : Set M) (V : Set K) (fun r : K ↦ mPowK K r b₁) x).mp hx
  obtain ⟨a₁, s, hsS, ha₁, heq⟩ := valGroup_closure_finset A hb₁_pos hb₁_val S x hxS hxne
  exact ⟨a₁, s, (Submodule.span_le.mpr hSV) hsS, ha₁, heq⟩

/-- **Shared Substructure-and-Embedding Lift Criterion**: if `B` is an `L₀`-substructure containing
`A` and every `x > 0` in `B` satisfies `x ≍ a * y` with `a ∈ A_{>0}`, `y > 0`, and all `y^t` in `B`
preserved by `g`, then `B` is closed under `mPowK K t` and `g` lifts to an `L_K`-embedding. -/
theorem liftSubstructure_of_valGroup
    [(anPowerLang K).Structure N] [anPowerBotLang.Structure N]
    [(anPowerBotToK K).IsExpansionOn N] [N ⊨ anPowerTheory K]
    (A : (anPowerLang K).Substructure M) (f : A ↪[anPowerLang K] N)
    (B : anPowerBotLang.Substructure M) (hAB : (A : Set M) ⊆ (B : Set M))
    (g : B ↪[anPowerBotLang] N)
    (hgA : ∀ a : A, g ⟨a.val, hAB a.property⟩ = f a)
    (hvg : ∀ x : B, mLt (mConst 0) x.val →
      ∃ (a : A) (y : M), mLt (mConst 0) a.val ∧ mLt (mConst 0) y ∧
        AnBotArchEq x.val (mMul a.val y) ∧
        (∃ hy : y ∈ B, ∀ t : K, ∃ hyt : mPowK K t y ∈ B,
          g ⟨mPowK K t y, hyt⟩ = mPowK K t (g ⟨y, hy⟩))) :
    ∃ (hpow : ∀ (t : K) (x : M), x ∈ B → mPowK K t x ∈ B),
      ∀ (t : K) (x : B), g ⟨mPowK K t x.val, hpow t x.val x.property⟩ = mPowK K t (g x) := by
  have _ : M ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  have _ : N ⊨ anPowerBotTheory := anPowerBot_models_of_anPowerK (K := K)
  let _ : LinearOrder M := anPowerBotLinearOrder M
  let _ : Field M := anPowerBotField M
  have _ : IsOrderedAddMonoid M := anPowerBotIsOrderedAddMonoid M
  have _ : IsStrictOrderedRing M := anPowerBotIsStrictOrderedRing M
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hmain : ∀ (t : K) (x : B), ∃ hmem : mPowK K t x.val ∈ B,
      g ⟨mPowK K t x.val, hmem⟩ = mPowK K t (g x) := by
    intro t x
    rcases le_or_gt x.val (0 : M) with hnonpos | hpos
    · have h0 : mPowK K t x.val = mConst 0 := mPowK_of_nonpos t hnonpos
      have hmem : mPowK K t x.val ∈ B := h0 ▸ substructure_mConst_mem B 0
      refine ⟨hmem, ?_⟩
      have hgx : mLe (g x) (mConst 0) := by
        have h1 := (subEmb_mLe_iff g x ⟨mConst 0, substructure_mConst_mem B 0⟩).mpr hnonpos
        rwa [subEmb_mConst g 0] at h1
      rw [mPowK_of_nonpos t hgx]
      have heq : (⟨mPowK K t x.val, hmem⟩ : B) = ⟨mConst 0, substructure_mConst_mem B 0⟩ :=
        Subtype.ext h0
      rw [heq]; exact subEmb_mConst g 0
    · obtain ⟨a, y, ha_pos, hy_pos, harch, hyB, hyt_all⟩ := hvg x hpos
      have hay_pos : mLt (mConst 0) (mMul a.val y) := by
        have ha0 : (0 : M) < a.val := ha_pos
        have hy0 : (0 : M) < y := hy_pos
        exact mul_pos ha0 hy0
      obtain ⟨d, hd_pos, hε_inf⟩ := exists_pos_st_infinitesimal_of_archEq hpos hay_pos harch
      let ε : M := mSub (mDiv x.val (mMul (mConst d) (mMul a.val y))) (mConst 1)
      have hd_posM : mLt (mConst 0) (mConst (N := M) d) := (mConst_lt_iff 0 d).mpr hd_pos
      have hayd_ne : mMul (mConst d) (mMul a.val y) ≠ (0 : M) :=
        mul_ne_zero hd_posM.2.symm hay_pos.2.symm
      have hx_eq : x.val = mMul (mMul a.val y) (mMul (mConst d) (mAdd (mConst 1) ε)) := by
        change x.val = (a.val * y) * (mConst d * (1 + (x.val / (mConst d * (a.val * y)) - 1)))
        have hd_ne : mConst (N := M) d ≠ 0 := hd_posM.2.symm
        have ha_ne : a.val ≠ (0 : M) := ha_pos.2.symm
        have hy_ne : y ≠ (0 : M) := hy_pos.2.symm
        field_simp [hd_ne, ha_ne, hy_ne]
        ring
      let u : M := mMul (mConst 2) ε
      have h21 : mConst (N := M) 2 * mConst (1 / 2) = mConst 1 :=
        (mConst_mul (N := M) 2 (1 / 2)).symm.trans (by norm_num)
      have hu_bounds : mLe (mConst (-1)) u ∧ mLe u (mConst 1) := by
        have h12 := hε_inf (1 / 2) (by norm_num)
        change mAbs ε < mConst (1 / 2) at h12
        rw [mAbs_eq_abs, abs_lt] at h12
        have h2pos : (0 : M) < mConst 2 := (mConst_lt_iff 0 2).mpr (by norm_num)
        have hneg1 : -mConst (N := M) 1 = mConst (-1) := (mConst_neg 1).symm
        change mConst (-1) ≤ mConst 2 * ε ∧ mConst 2 * ε ≤ mConst 1
        constructor
        · have : -(mConst 2 * mConst (1 / 2)) < mConst 2 * ε := by
            have := mul_lt_mul_of_pos_left h12.1 h2pos; linarith
          linarith
        · have : mConst 2 * ε < mConst 2 * mConst (1 / 2) :=
            mul_lt_mul_of_pos_left h12.2 h2pos
          linarith
      have h1ε_eq : mAdd (mConst 1) ε = mAdd (mConst 1) (mMul u (mConst (1 / 2))) := by
        change mConst 1 + ε = mConst 1 + mConst 2 * ε * mConst (1 / 2)
        calc mConst 1 + ε = mConst 1 + mConst 1 * ε := by
              rw [show mConst (N := M) 1 = 1 from rfl, one_mul]
          _ = mConst 1 + (mConst 2 * mConst (1 / 2)) * ε := by rw [h21]
          _ = mConst 1 + mConst 2 * ε * mConst (1 / 2) := by ring
      have h1ε_pos : mLt (mConst 0) (mAdd (mConst 1) ε) := by
        have h12 := hε_inf (1 / 2) (by norm_num)
        change mAbs ε < mConst (1 / 2) at h12
        rw [mAbs_eq_abs, abs_lt] at h12
        have hlt1 : mConst (N := M) (1 / 2) < mConst 1 := (mConst_lt_iff _ _).mpr (by norm_num)
        change (0 : M) < mConst 1 + ε; linarith
      have huB : u ∈ B := by
        have hεB : ε ∈ B :=
          substructure_mSub_mem B
            (substructure_mDiv_mem B x.property
              (substructure_mMul_mem B (substructure_mConst_mem B d)
                (substructure_mMul_mem B (hAB a.property) hyB)))
            (substructure_mConst_mem B 1)
        exact substructure_mMul_mem B (substructure_mConst_mem B 2) hεB
      have hpow_eq : mPowK K t x.val =
          mMul (mMul (mPowK K t a.val) (mPowK K t y))
            (mMul (mConst (d ^ t.val)) (mPowerBridge t.val u)) := by
        have hd1ε : mLt (mConst 0) (mMul (mConst d) (mAdd (mConst 1) ε)) := by
          have hd0 : (0 : M) < mConst d := hd_posM
          have h10 : (0 : M) < mAdd (mConst 1) ε := h1ε_pos
          exact mul_pos hd0 h10
        rw [hx_eq, mPowK_mul t hay_pos hd1ε, mPowK_mul t ha_pos hy_pos,
          mPowK_mul t hd_posM h1ε_pos, mPowK_mConst t hd_pos, h1ε_eq,
          mPowK_one_add_half_eq t hu_bounds.1 hu_bounds.2]
      obtain ⟨hytB, hg_yt⟩ := hyt_all t
      have hatB : mPowK K t a.val ∈ B := hAB (substructure_mem_mPowK A t a.property)
      have hmem : mPowK K t x.val ∈ B := by
        rw [hpow_eq]
        exact substructure_mMul_mem B (substructure_mMul_mem B hatB hytB)
          (substructure_mMul_mem B (substructure_mConst_mem B (d ^ t.val))
            (substructure_mem_mPowerBridge B t.val huB))
      refine ⟨hmem, ?_⟩
      -- Push `hpow_eq` and `hx_eq` through `g` into `N`.
      have hga_pos : mLt (mConst 0) (g ⟨a.val, hAB a.property⟩) := by
        have h := (subEmb_mLt_iff g ⟨mConst 0, substructure_mConst_mem B 0⟩
          ⟨a.val, hAB a.property⟩).mpr ha_pos
        rwa [subEmb_mConst g 0] at h
      have hgy_pos : mLt (mConst 0) (g ⟨y, hyB⟩) := by
        have h := (subEmb_mLt_iff g ⟨mConst 0, substructure_mConst_mem B 0⟩ ⟨y, hyB⟩).mpr hy_pos
        rwa [subEmb_mConst g 0] at h
      have hgu_bounds : mLe (mConst (-1)) (g ⟨u, huB⟩) ∧ mLe (g ⟨u, huB⟩) (mConst 1) := by
        have h1 := (subEmb_mLe_iff g ⟨mConst (-1), substructure_mConst_mem B (-1)⟩
          ⟨u, huB⟩).mpr hu_bounds.1
        have h2 := (subEmb_mLe_iff g ⟨u, huB⟩
          ⟨mConst 1, substructure_mConst_mem B 1⟩).mpr hu_bounds.2
        rw [subEmb_mConst g (-1)] at h1
        rw [subEmb_mConst g 1] at h2
        exact ⟨h1, h2⟩
      have h1gu_pos : mLt (mConst 0) (mAdd (mConst 1) (mMul (g ⟨u, huB⟩) (mConst (1 / 2)))) := by
        have h1 : mConst (N := N) (-1) ≤ g ⟨u, huB⟩ := hgu_bounds.1
        have h12 : (0 : N) < mConst (1 / 2) := (mConst_lt_iff 0 (1 / 2)).mpr (by norm_num)
        have hmul : mConst (N := N) (-1) * mConst (1 / 2) = mConst (-1 / 2) :=
          (mConst_mul (N := N) (-1) (1 / 2)).symm.trans (by norm_num)
        have hlt : mConst (N := N) (1 / 2) < mConst 1 := (mConst_lt_iff _ _).mpr (by norm_num)
        have hneg : -mConst (N := N) (1 / 2) = mConst (-1 / 2) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, mConst_neg]; rfl
        change (0 : N) < mConst 1 + g ⟨u, huB⟩ * mConst (1 / 2)
        have hmul_le : mConst (-1) * mConst (1 / 2) ≤ g ⟨u, huB⟩ * mConst (1 / 2) :=
          mul_le_mul_of_nonneg_right h1 h12.le
        linarith
      have hd_posN : mLt (mConst 0) (mConst (N := N) d) := (mConst_lt_iff 0 d).mpr hd_pos
      have hgx_eq : g x = mMul (mMul (g ⟨a.val, hAB a.property⟩) (g ⟨y, hyB⟩))
          (mMul (mConst d) (mAdd (mConst 1) (mMul (g ⟨u, huB⟩) (mConst (1 / 2))))) := by
        have hsub : x = ⟨mMul (mMul a.val y)
            (mMul (mConst d) (mAdd (mConst 1) (mMul u (mConst (1 / 2))))), by
              rw [← h1ε_eq, ← hx_eq]; exact x.property⟩ :=
          Subtype.ext (by dsimp only; rw [← h1ε_eq]; exact hx_eq)
        conv_lhs => rw [hsub]
        rw [subEmb_mMul g ⟨mMul a.val y, substructure_mMul_mem B (hAB a.property) hyB⟩
            ⟨mMul (mConst d) (mAdd (mConst 1) (mMul u (mConst (1 / 2)))),
              substructure_mMul_mem B (substructure_mConst_mem B d)
                (substructure_mAdd_mem B (substructure_mConst_mem B 1)
                  (substructure_mMul_mem B huB (substructure_mConst_mem B (1 / 2))))⟩,
          subEmb_mMul g ⟨a.val, hAB a.property⟩ ⟨y, hyB⟩,
          subEmb_mMul g ⟨mConst d, substructure_mConst_mem B d⟩
            ⟨mAdd (mConst 1) (mMul u (mConst (1 / 2))),
              substructure_mAdd_mem B (substructure_mConst_mem B 1)
                (substructure_mMul_mem B huB (substructure_mConst_mem B (1 / 2)))⟩,
          subEmb_mConst g d,
          subEmb_mAdd g ⟨mConst 1, substructure_mConst_mem B 1⟩
            ⟨mMul u (mConst (1 / 2)),
              substructure_mMul_mem B huB (substructure_mConst_mem B (1 / 2))⟩,
          subEmb_mConst g 1,
          subEmb_mMul g ⟨u, huB⟩ ⟨mConst (1 / 2), substructure_mConst_mem B (1 / 2)⟩,
          subEmb_mConst g (1 / 2)]
      have hgat : g ⟨mPowK K t a.val, hatB⟩ = mPowK K t (g ⟨a.val, hAB a.property⟩) := by
        rw [hgA ⟨mPowK K t a.val, substructure_mem_mPowK A t a.property⟩, hgA a]
        exact subEmb_mPowK f t a
      have hgp_eq : g ⟨mPowK K t x.val, hmem⟩ =
          mMul (mMul (g ⟨mPowK K t a.val, hatB⟩) (g ⟨mPowK K t y, hytB⟩))
            (mMul (mConst (d ^ t.val)) (mPowerBridge t.val (g ⟨u, huB⟩))) := by
        have hsub : (⟨mPowK K t x.val, hmem⟩ : B) =
            ⟨mMul (mMul (mPowK K t a.val) (mPowK K t y))
              (mMul (mConst (d ^ t.val)) (mPowerBridge t.val u)), by rw [← hpow_eq]; exact hmem⟩ :=
          Subtype.ext hpow_eq
        rw [hsub,
          subEmb_mMul g ⟨mMul (mPowK K t a.val) (mPowK K t y), substructure_mMul_mem B hatB hytB⟩
            ⟨mMul (mConst (d ^ t.val)) (mPowerBridge t.val u),
              substructure_mMul_mem B (substructure_mConst_mem B (d ^ t.val))
                (substructure_mem_mPowerBridge B t.val huB)⟩,
          subEmb_mMul g ⟨mPowK K t a.val, hatB⟩ ⟨mPowK K t y, hytB⟩,
          subEmb_mMul g ⟨mConst (d ^ t.val), substructure_mConst_mem B (d ^ t.val)⟩
            ⟨mPowerBridge t.val u, substructure_mem_mPowerBridge B t.val huB⟩,
          subEmb_mConst g (d ^ t.val), subEmb_mPowerBridge g t.val ⟨u, huB⟩]
      have hgay_pos : mLt (mConst 0) (mMul (g ⟨a.val, hAB a.property⟩) (g ⟨y, hyB⟩)) := by
        have h1 : (0 : N) < g ⟨a.val, hAB a.property⟩ := hga_pos
        have h2 : (0 : N) < g ⟨y, hyB⟩ := hgy_pos
        exact mul_pos h1 h2
      have hgd1_pos : mLt (mConst 0)
          (mMul (mConst d) (mAdd (mConst 1) (mMul (g ⟨u, huB⟩) (mConst (1 / 2))))) := by
        have h1 : (0 : N) < mConst d := hd_posN
        have h2 : (0 : N) < mAdd (mConst 1) (mMul (g ⟨u, huB⟩) (mConst (1 / 2))) := h1gu_pos
        exact mul_pos h1 h2
      rw [hgp_eq, hgat, hg_yt, hgx_eq,
        mPowK_mul t hgay_pos hgd1_pos,
        mPowK_mul t hga_pos hgy_pos, mPowK_mul t hd_posN h1gu_pos, mPowK_mConst t hd_pos,
        mPowK_one_add_half_eq t hgu_bounds.1 hgu_bounds.2]
  exact ⟨fun t x hx ↦ (hmain t ⟨x, hx⟩).1, fun t x ↦ (hmain t x).2⟩

end ValueGroupAndLift

end Real
