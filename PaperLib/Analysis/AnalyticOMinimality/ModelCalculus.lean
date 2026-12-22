module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticLogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First-Order Differential Calculus in Models of $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Transfers core one-variable calculus laws (uniqueness, negation, reciprocal, rational power
product rule, local inverse chain rule, dense differentiability on open intervals, and constancy /
strict monotonicity from derivative signs) from `ℝ` to arbitrary models of `Real.anPowerBotTheory`.

## Main declarations

- `Real.anBot_hasModelDerivAt_unique`, `Real.anBot_hasModelDerivAt_neg`,
  `Real.anBot_hasModelDerivAt_inv`, `Real.anBot_hasModelDerivAt_mul_mPow`,
  `Real.anBot_hasModelDerivAt_comp_eq_id`: algebraic and chain-rule derivative laws.
- `Real.anBot_exists_open_interval_of_notMem`, `Real.anBot_exists_hasModelDerivAt_of_notMem`:
  open-interval isolation and automatic differentiability outside any substructure.
- `Real.anBot_const_of_deriv_zero_on_Ioo`, `Real.anBot_strictMono_of_deriv_pos_on_Ioo`,
  `Real.anBot_strictAnti_of_deriv_neg_on_Ioo`: constancy and monotonicity from derivative signs.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter Set

/-! ### 1. Algebraic Derivative Laws and Chain Rule -/

section DerivRules

variable {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]

/-- Uniqueness of first-order derivatives in any model of `anPowerBotTheory`. -/
theorem anBot_hasModelDerivAt_unique {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → N) {d₁ d₂ x : N}
    (h₁ : HasModelDerivAt t u d₁ x) (h₂ : HasModelDerivAt t u d₂ x) : d₁ = d₂ := by
  let α := Fin n ⊕ Fin 3
  let uT : Fin n → anPowerBotLang.Term α := fun i ↦ Term.var (Sum.inl i)
  let xT : anPowerBotLang.Term α := Term.var (Sum.inr 0)
  let d1T : anPowerBotLang.Term α := Term.var (Sum.inr 1)
  let d2T : anPowerBotLang.Term α := Term.var (Sum.inr 2)
  let φ : anPowerBotLang.Formula α :=
    ((hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ d1T)) ⊓
     (hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ d2T))).imp
      (d1T.equal d2T)
  have hR : ∀ v : α → ℝ, φ.Realize v := fun v ↦ by
    simp only [φ, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
      realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff, uT, xT, d1T, d2T,
      Term.realize_var]
    rintro ⟨hd1, hd2⟩
    exact hd1.unique hd2
  have hN := anBot_transfer_forall (N := N) φ hR (Sum.elim u ![x, d₁, d₂])
  simp only [φ, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
    realize_subst_hasModelDerivAtForm, uT, xT, d1T, d2T, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hN
  exact hN ⟨h₁, h₂⟩

/-- Negation rule for `HasModelDerivAt`. -/
theorem anBot_hasModelDerivAt_neg {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → N) {d x : N} (hd : HasModelDerivAt t u d x) :
    HasModelDerivAt (anBotNegTerm t) u (mNeg d) x := by
  let α := Fin n ⊕ Fin 2
  let uT : Fin n → anPowerBotLang.Term α := fun i ↦ Term.var (Sum.inl i)
  let xT : anPowerBotLang.Term α := Term.var (Sum.inr 0)
  let dT : anPowerBotLang.Term α := Term.var (Sum.inr 1)
  let φ : anPowerBotLang.Formula α :=
    ((hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ dT))).imp
      ((hasModelDerivAtForm (anBotNegTerm t)).subst
        (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ anBotNegTerm dT)))
  have hR : ∀ v : α → ℝ, φ.Realize v := fun v ↦ by
    simp only [φ, Formula.realize_imp, realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff,
      realize_anBotNegTerm, uT, xT, dT, Term.realize_var, mNeg_real]
    intro h1
    have heq : evalTerm (anBotNegTerm t) (fun i ↦ v (Sum.inl i)) =
        fun y ↦ -(evalTerm t (fun i ↦ v (Sum.inl i)) y) := by
      ext y; simp only [evalTerm_neg, mNeg_real]
    rw [heq]; exact h1.neg
  have hN := anBot_transfer_forall (N := N) φ hR (Sum.elim u ![x, d])
  simp only [φ, Formula.realize_imp, realize_subst_hasModelDerivAtForm, realize_anBotNegTerm,
    uT, xT, dT, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hN
  exact hN hd

/-- Reciprocal rule for `HasModelDerivAt` at nonvanishing points. -/
theorem anBot_hasModelDerivAt_inv {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → N) {d x : N} (hfx : evalTerm t u x ≠ mConst 0)
    (hd : HasModelDerivAt t u d x) :
    HasModelDerivAt (anBotInvTerm t) u
      (mNeg (mDiv d (mMul (evalTerm t u x) (evalTerm t u x)))) x := by
  let α := Fin n ⊕ Fin 2
  let uT : Fin n → anPowerBotLang.Term α := fun i ↦ Term.var (Sum.inl i)
  let xT : anPowerBotLang.Term α := Term.var (Sum.inr 0)
  let dT : anPowerBotLang.Term α := Term.var (Sum.inr 1)
  let fxT : anPowerBotLang.Term α := t.subst (Sum.elim uT (fun _ ↦ xT))
  let invDerivT : anPowerBotLang.Term α :=
    anBotNegTerm (anBotMulTerm dT (anBotInvTerm (anBotMulTerm fxT fxT)))
  let φ : anPowerBotLang.Formula α :=
    ((fxT.equal (anBotConstTerm 0)).not ⊓
      (hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ dT))).imp
      ((hasModelDerivAtForm (anBotInvTerm t)).subst
        (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ invDerivT)))
  have hR : ∀ v : α → ℝ, φ.Realize v := fun v ↦ by
    simp only [φ, fxT, invDerivT, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
      Formula.realize_equal, realize_anBotConstTerm, realize_anBotNegTerm, realize_anBotMulTerm,
      realize_anBotInvTerm, realize_subst_evalTerm, realize_subst_hasModelDerivAtForm,
      hasModelDerivAt_real_iff, uT, xT, dT, Term.realize_var, mConst_real, mNeg_real, mMul_real,
      mInv_real]
    rintro ⟨hne, h1⟩
    have heq : evalTerm (anBotInvTerm t) (fun i ↦ v (Sum.inl i)) =
        fun y ↦ (evalTerm t (fun i ↦ v (Sum.inl i)) y)⁻¹ := by
      ext y; simp only [evalTerm_inv, mInv_real]
    rw [heq]
    have h2 : HasDerivAt (fun y ↦ (evalTerm t (fun i ↦ v (Sum.inl i)) y)⁻¹)
        (-(v (Sum.inr 1)) / (evalTerm t (fun i ↦ v (Sum.inl i)) (v (Sum.inr 0))) ^ 2)
        (v (Sum.inr 0)) := h1.inv hne
    convert h2 using 1
    field_simp [hne]
  have hN := anBot_transfer_forall (N := N) φ hR (Sum.elim u ![x, d])
  simp only [φ, fxT, invDerivT, Formula.realize_imp, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, realize_anBotConstTerm, realize_anBotNegTerm, realize_anBotMulTerm,
    realize_anBotInvTerm, realize_subst_evalTerm, realize_subst_hasModelDerivAtForm,
    uT, xT, dT, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hN
  exact hN ⟨hfx, hd⟩

/-- Product rule for multiplying a term by a rational power `y ↦ y ^ q` at `x > 0`. -/
theorem anBot_hasModelDerivAt_mul_mPow {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (q : ℚ) (u : Fin n → N) {d x : N} (hx : mLt (mConst 0) x)
    (hd : HasModelDerivAt t u d x) :
    HasModelDerivAt (anBotMulTerm t (anBotPowTerm q (Term.var (Sum.inr 0)))) u
      (mAdd (mMul d (mPow q x))
        (mMul (evalTerm t u x) (mMul (mConst (q : ℝ)) (mPow (q - 1) x)))) x := by
  let gT : anPowerBotLang.Term (Fin n ⊕ Fin 1) :=
    anBotMulTerm t (anBotPowTerm q (Term.var (Sum.inr 0)))
  let α := Fin n ⊕ Fin 2
  let uT : Fin n → anPowerBotLang.Term α := fun i ↦ Term.var (Sum.inl i)
  let xT : anPowerBotLang.Term α := Term.var (Sum.inr 0)
  let dT : anPowerBotLang.Term α := Term.var (Sum.inr 1)
  let fxT : anPowerBotLang.Term α := t.subst (Sum.elim uT (fun _ ↦ xT))
  let prodDerivT : anPowerBotLang.Term α :=
    anBotAddTerm (anBotMulTerm dT (anBotPowTerm q xT))
      (anBotMulTerm fxT (anBotMulTerm (anBotConstTerm (q : ℝ)) (anBotPowTerm (q - 1) xT)))
  let φ : anPowerBotLang.Formula α :=
    (anBotLtForm (anBotConstTerm 0) xT ⊓
      (hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ dT))).imp
      ((hasModelDerivAtForm gT).subst
        (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ prodDerivT)))
  have hR : ∀ v : α → ℝ, φ.Realize v := fun v ↦ by
    simp only [φ, fxT, prodDerivT, Formula.realize_imp, Formula.realize_inf, realize_anBotLtForm,
      realize_anBotConstTerm, realize_anBotAddTerm, realize_anBotMulTerm, realize_anBotPowTerm,
      realize_subst_evalTerm, realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff,
      uT, xT, dT, Term.realize_var, mConst_real, mLt_real, mAdd_real, mMul_real]
    rintro ⟨hx0, h1⟩
    have hpow : HasDerivAt (fun y : ℝ ↦ mPow q y)
        ((q : ℝ) * (v (Sum.inr 0)) ^ ((q : ℝ) - 1)) (v (Sum.inr 0)) := by
      refine (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      simp only [mPow_real, mem_Ioi.mp hy, ↓reduceIte]
    have heq : evalTerm gT (fun i ↦ v (Sum.inl i)) =
        fun y ↦ evalTerm t (fun i ↦ v (Sum.inl i)) y * mPow q y := by
      ext y; simp only [gT, evalTerm_mul, evalTerm_pow, evalTerm_var_inr, mMul_real]
    rw [heq, mPow_real (q - 1) (v (Sum.inr 0))]
    simp only [hx0, ↓reduceIte, Rat.cast_sub, Rat.cast_one]
    exact h1.mul hpow
  have hN := anBot_transfer_forall (N := N) φ hR (Sum.elim u ![x, d])
  simp only [φ, fxT, prodDerivT, Formula.realize_imp, Formula.realize_inf, realize_anBotLtForm,
    realize_anBotConstTerm, realize_anBotAddTerm, realize_anBotMulTerm, realize_anBotPowTerm,
    realize_subst_evalTerm, realize_subst_hasModelDerivAtForm, uT, xT, dT, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hN
  exact hN ⟨hx, hd⟩

/-- Local inverse chain rule: if `s(v, t(u, y)) = y` on an open interval `(a, c)` containing `x`
and both `t` at `x` and `s` at `t(u, x)` are differentiable, then `d₂ * d₁ = 1`. -/
theorem anBot_hasModelDerivAt_comp_eq_id {n m : ℕ}
    (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (s : anPowerBotLang.Term (Fin m ⊕ Fin 1))
    (u : Fin n → N) (v : Fin m → N) {a c x d₁ d₂ : N}
    (hax : mLt a x) (hxc : mLt x c)
    (hinv : ∀ y : N, mLt a y → mLt y c → evalTerm s v (evalTerm t u y) = y)
    (hd₁ : HasModelDerivAt t u d₁ x) (hd₂ : HasModelDerivAt s v d₂ (evalTerm t u x)) :
    mMul d₂ d₁ = mConst 1 := by
  let α := (Fin n ⊕ Fin m) ⊕ Fin 5
  let uT : Fin n → anPowerBotLang.Term α := fun i ↦ Term.var (Sum.inl (Sum.inl i))
  let vT : Fin m → anPowerBotLang.Term α := fun j ↦ Term.var (Sum.inl (Sum.inr j))
  let aT : anPowerBotLang.Term α := Term.var (Sum.inr 0)
  let cT : anPowerBotLang.Term α := Term.var (Sum.inr 1)
  let xT : anPowerBotLang.Term α := Term.var (Sum.inr 2)
  let d1T : anPowerBotLang.Term α := Term.var (Sum.inr 3)
  let d2T : anPowerBotLang.Term α := Term.var (Sum.inr 4)
  let fxT : anPowerBotLang.Term α := t.subst (Sum.elim uT (fun _ ↦ xT))
  let lift : anPowerBotLang.Term α → anPowerBotLang.Term (α ⊕ Unit) := Term.relabel Sum.inl
  let yT : anPowerBotLang.Term (α ⊕ Unit) := Term.var (Sum.inr ())
  let fyT : anPowerBotLang.Term (α ⊕ Unit) := t.subst (Sum.elim (fun i ↦ lift (uT i)) (fun _ ↦ yT))
  let sfyT : anPowerBotLang.Term (α ⊕ Unit) :=
    s.subst (Sum.elim (fun j ↦ lift (vT j)) (fun _ ↦ fyT))
  let invF : anPowerBotLang.Formula α :=
    anBotForall ((anBotLtForm (lift aT) yT ⊓ anBotLtForm yT (lift cT)).imp (sfyT.equal yT))
  let φ : anPowerBotLang.Formula α :=
    (anBotLtForm aT xT ⊓ anBotLtForm xT cT ⊓ invF ⊓
      (hasModelDerivAtForm t).subst (Sum.elim (Sum.elim uT (fun _ ↦ xT)) (fun _ ↦ d1T)) ⊓
      (hasModelDerivAtForm s).subst (Sum.elim (Sum.elim vT (fun _ ↦ fxT)) (fun _ ↦ d2T))).imp
      ((anBotMulTerm d2T d1T).equal (anBotConstTerm 1))
  have hR : ∀ w : α → ℝ, φ.Realize w := fun w ↦ by
    simp only [φ, invF, fxT, sfyT, fyT, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_equal, realize_anBotLtForm, realize_anBotForall, realize_anBotMulTerm,
      realize_anBotConstTerm, realize_subst_evalTerm, realize_subst_hasModelDerivAtForm,
      hasModelDerivAt_real_iff, Term.realize_relabel, uT, vT, aT, cT, xT, d1T, d2T, yT, lift,
      Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, mLt_real, mMul_real,
      mConst_real]
    rintro ⟨⟨⟨⟨h1, h2⟩, hinvR⟩, ht⟩, hs⟩
    have hcomp := hs.comp (w (Sum.inr 2)) ht
    have hid : HasDerivAt (evalTerm s (fun j ↦ w (Sum.inl (Sum.inr j))) ∘
        evalTerm t (fun i ↦ w (Sum.inl (Sum.inl i)))) 1 (w (Sum.inr 2)) := by
      refine (hasDerivAt_id (w (Sum.inr 2))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h1 h2] with y hy
      exact hinvR y hy
    exact hcomp.unique hid
  have hN := anBot_transfer_forall (N := N) φ hR (Sum.elim (Sum.elim u v) ![a, c, x, d₁, d₂])
  simp only [φ, invF, fxT, sfyT, fyT, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_equal, realize_anBotLtForm, realize_anBotForall, realize_anBotMulTerm,
    realize_anBotConstTerm, realize_subst_evalTerm, realize_subst_hasModelDerivAtForm,
    Term.realize_relabel, uT, vT, aT, cT, xT, d1T, d2T, yT, lift, Term.realize_var,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hN
  exact hN ⟨⟨⟨⟨hax, hxc⟩, fun y ⟨h1, h2⟩ ↦ hinv y h1 h2⟩, hd₁⟩, hd₂⟩

end DerivRules

/-! ### 2. Dense Differentiability and Automatic Differentiability Outside a Substructure -/

section DenseDeriv

/-- On `ℝ`, every `anPowerBotLang`-term function is differentiable at some point of every
nonempty open interval `(a, c)`. -/
lemma exists_hasDerivAt_on_Ioo_real {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → ℝ) {a c : ℝ} (hac : a < c) :
    ∃ y : ℝ, a < y ∧ y < c ∧ ∃ d : ℝ, HasDerivAt (evalTerm t u) d y := by
  let xVar : anPowerBotLang.Term (Fin 1) := Term.var 0
  let yOfX : anPowerBotLang.Term (Fin 1) :=
    anBotSubTerm (anBotConstTerm c)
      (anBotMulTerm (anBotConstTerm (c - a))
        (anBotInvTerm (anBotAddTerm xVar (anBotConstTerm 1))))
  let gTerm : anPowerBotLang.Term (Fin 1) :=
    t.subst (Sum.elim (fun i ↦ anBotConstTerm (u i)) (fun _ ↦ yOfX))
  let g : ℝ → ℝ := fun x ↦ gTerm.realize ![x]
  have hg_eq : ∀ x : ℝ, g x = evalTerm t u (c - (c - a) / (x + 1)) := fun x ↦ by
    simp only [g, gTerm, realize_subst_evalTerm, realize_anBotConstTerm, yOfX, xVar,
      realize_anBotSubTerm, realize_anBotMulTerm, realize_anBotInvTerm, realize_anBotAddTerm,
      Term.realize_var, Matrix.cons_val_zero, mConst_real, mSub_real, mMul_real, mInv_real,
      mAdd_real, div_eq_mul_inv]
  rcases anBot_eventually_mem_or_notMem (gTerm.equal (anBotConstTerm 0)) with hzero | hne
  · simp only [Formula.realize_equal, realize_anBotConstTerm, mConst_real] at hzero
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hzero
    let M : ℝ := max M₀ 0 + 1
    have hMpos : 0 < M := by positivity
    let y₀ : ℝ := c - (c - a) / (M + 2)
    have hca : 0 < c - a := sub_pos.mpr hac
    have hy₀_lt : y₀ < c := by
      dsimp only [y₀]
      have : 0 < (c - a) / (M + 2) := div_pos hca (by linarith)
      linarith
    have hy₀_gt : a < y₀ := by
      dsimp only [y₀]
      have : (c - a) / (M + 2) < c - a := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
      linarith
    refine ⟨y₀, hy₀_gt, hy₀_lt, 0, ?_⟩
    have hlo : c - (c - a) / (M + 1) < y₀ := by
      dsimp only [y₀]
      have h1 : (c - a) / (M + 2) < (c - a) / (M + 1) :=
        div_lt_div_of_pos_left hca (by linarith) (by linarith)
      linarith
    refine (hasDerivAt_const y₀ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hlo hy₀_lt] with y ⟨hy1, hy2⟩
    have hcy : 0 < c - y := sub_pos.mpr hy2
    let x : ℝ := (c - a) / (c - y) - 1
    have hx_ge : M₀ ≤ x := by
      have hcy_lt : c - y < (c - a) / (M + 1) := by linarith
      have hmul : (c - y) * (M + 1) < c - a := (lt_div_iff₀ (by linarith)).mp hcy_lt
      have hgt : M + 1 < (c - a) / (c - y) := (lt_div_iff₀ hcy).mpr (by linarith)
      have hM0M : M₀ ≤ M := le_trans (le_max_left _ _) (by linarith)
      dsimp only [x]; linarith
    have hxy : c - (c - a) / (x + 1) = y := by
      dsimp only [x]
      have hx1 : (c - a) / (c - y) - 1 + 1 = (c - a) / (c - y) := by ring
      rw [hx1]
      field_simp [hca.ne', hcy.ne']
      ring
    have hgx := hM₀ x hx_ge
    change g x = 0 at hgx
    rw [hg_eq, hxy] at hgx
    exact hgx
  · simp only [Formula.realize_equal, realize_anBotConstTerm, mConst_real] at hne
    have hne' : ∀ᶠ x : ℝ in atTop, g x ≠ 0 := hne
    obtain ⟨M, hMpos, g', _, hg'_deriv, _⟩ :=
      OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
        isPolynomiallyBounded_anPower_bot (isEventuallyDefinableFun_anBotTerm gTerm) hne'
    let x₀ : ℝ := M + 1
    have hx₀_gt : M < x₀ := by dsimp only [x₀]; linarith
    have hx₀_pos : 0 < x₀ := hMpos.trans hx₀_gt
    have hca : 0 < c - a := sub_pos.mpr hac
    let y₀ : ℝ := c - (c - a) / (x₀ + 1)
    have hy₀_lt : y₀ < c := by
      dsimp only [y₀]
      have : 0 < (c - a) / (x₀ + 1) := div_pos hca (by linarith)
      linarith
    have hy₀_gt : a < y₀ := by
      dsimp only [y₀]
      have : (c - a) / (x₀ + 1) < c - a := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
      linarith
    have hcy₀ : 0 < c - y₀ := sub_pos.mpr hy₀_lt
    let ψ : ℝ → ℝ := fun y ↦ (c - a) / (c - y) - 1
    have hψ_val : ψ y₀ = x₀ := by
      dsimp only [ψ, y₀]
      have h1 : c - (c - (c - a) / (x₀ + 1)) = (c - a) / (x₀ + 1) := by ring
      rw [h1]
      field_simp [hca.ne', (by linarith : x₀ + 1 ≠ 0)]
      ring
    have hψ_deriv : HasDerivAt ψ ((c - a) * (1 / (c - y₀) ^ 2)) y₀ := by
      have hsub : HasDerivAt (fun y : ℝ ↦ c - y) (-1) y₀ := by
        have h1 : HasDerivAt (fun y : ℝ ↦ c - y) (0 - 1) y₀ :=
          (hasDerivAt_const y₀ c).sub (hasDerivAt_id y₀)
        convert h1 using 1
        norm_num
      have hinv : HasDerivAt (fun y : ℝ ↦ (c - y)⁻¹) (-(-1) / (c - y₀) ^ 2) y₀ :=
        hsub.inv hcy₀.ne'
      have hfin := (hinv.const_mul (c - a)).sub_const (1 : ℝ)
      convert hfin using 1
      · ext y; dsimp only [ψ]; ring
      · ring
    have hg_at : HasDerivAt g (g' x₀) (ψ y₀) := by
      rw [hψ_val]; exact hg'_deriv x₀ hx₀_gt
    have hcomp := hg_at.comp y₀ hψ_deriv
    refine ⟨y₀, hy₀_gt, hy₀_lt, g' x₀ * ((c - a) * (1 / (c - y₀) ^ 2)), ?_⟩
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy₀_lt] with y hy
    have hcy : 0 < c - y := sub_pos.mpr hy
    change evalTerm t u y = g (ψ y)
    rw [hg_eq]
    congr 1
    dsimp only [ψ]
    have h1 : (c - a) / (c - y) - 1 + 1 = (c - a) / (c - y) := by ring
    rw [h1]
    field_simp [hca.ne', hcy.ne']
    ring

/-- Transferred dense differentiability on every nonempty open interval `(a, c)` in any model
`N ⊨ anPowerBotTheory`. -/
theorem anBot_exists_hasModelDerivAt_on_Ioo {N : Type*} [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → N) {a c : N} (hac : mLt a c) :
    ∃ y : N, mLt a y ∧ mLt y c ∧ ∃ d : N, HasModelDerivAt t u d y := by
  let α := Fin n ⊕ Fin 2
  let β₁ := α ⊕ Unit
  let β₂ := β₁ ⊕ Unit
  let aT : anPowerBotLang.Term α := Term.var (Sum.inr 0)
  let cT : anPowerBotLang.Term α := Term.var (Sum.inr 1)
  let uT : Fin n → anPowerBotLang.Term β₂ := fun i ↦
    Term.var (Sum.inl (Sum.inl (Sum.inl i)))
  let yT₂ : anPowerBotLang.Term β₂ := Term.var (Sum.inl (Sum.inr ()))
  let dT₂ : anPowerBotLang.Term β₂ := Term.var (Sum.inr ())
  let aT₁ : anPowerBotLang.Term β₁ := Term.var (Sum.inl (Sum.inr 0))
  let cT₁ : anPowerBotLang.Term β₁ := Term.var (Sum.inl (Sum.inr 1))
  let yT₁ : anPowerBotLang.Term β₁ := Term.var (Sum.inr ())
  let φ : anPowerBotLang.Formula α :=
    (anBotLtForm aT cT).imp <|
      anBotExists (anBotLtForm aT₁ yT₁ ⊓ anBotLtForm yT₁ cT₁ ⊓
        anBotExists ((hasModelDerivAtForm t).subst
          (Sum.elim (Sum.elim uT (fun _ ↦ yT₂)) (fun _ ↦ dT₂))))
  have hR : ∀ v : α → ℝ, φ.Realize v := fun v ↦ by
    simp only [φ, Formula.realize_imp, realize_anBotLtForm, realize_anBotExists,
      Formula.realize_inf, realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff,
      aT, cT, aT₁, cT₁, yT₁, uT, yT₂, dT₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      mLt_real]
    intro hlt
    obtain ⟨y, hay, hyc, d, hdy⟩ := exists_hasDerivAt_on_Ioo_real t (fun i ↦ v (Sum.inl i)) hlt
    exact ⟨y, ⟨hay, hyc⟩, d, hdy⟩
  have hN := anBot_transfer_forall (N := N) φ hR (Sum.elim u ![a, c])
  simp only [φ, Formula.realize_imp, realize_anBotLtForm, realize_anBotExists,
    Formula.realize_inf, realize_subst_hasModelDerivAtForm, aT, cT, aT₁, cT₁, yT₁, uT, yT₂, dT₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hN
  obtain ⟨y, ⟨hay, hyc⟩, d, hdy⟩ := hN hac
  exact ⟨y, hay, hyc, d, hdy⟩

/-- If `b ∉ A` for a substructure `A` of `N ⊨ anPowerBotTheory`, every `A`-definable formula
satisfied by `b` holds on an `A`-definable open interval/ray containing `b`. -/
theorem anBot_exists_open_interval_of_notMem {N : Type*} [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] (A : anPowerBotLang.Substructure N) {b : N} (hb : b ∉ A)
    {n : ℕ} (φ : anPowerBotLang.Formula (Fin n ⊕ Fin 1)) (a : Fin n → A)
    (hb_mem : φ.Realize (Sum.elim (Subtype.val ∘ a) ![b])) :
    ∃ (code : Fin 5) (c d : A),
      b ∈ anBotIntervalSet c.val d.val code ∧
      (∀ y ∈ anBotIntervalSet c.val d.val code, φ.Realize (Sum.elim (Subtype.val ∘ a) ![y])) := by
  obtain ⟨r, k, p, c, d, τ, hsub, _⟩ :=
    anBot_definable_decomp_over_substructure.{_, 0} A φ a
  have hnot_pt : ¬ ∃ i : Fin r, b = (p i).val := by
    rintro ⟨i, hi⟩
    exact hb (hi ▸ (p i).property)
  obtain ⟨j, hbj⟩ := ((hsub b).mp hb_mem).resolve_left hnot_pt
  exact ⟨τ j, c j, d j, hbj, fun y hy ↦ (hsub y).mpr (Or.inr ⟨j, hy⟩)⟩

/-- Every `anPowerBotLang`-term with parameters in `A` is differentiable at every point `b ∉ A`. -/
theorem anBot_exists_hasModelDerivAt_of_notMem {N : Type*} [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] (A : anPowerBotLang.Substructure N) {b : N} (hb : b ∉ A)
    {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → A) :
    ∃ d : N, HasModelDerivAt t (Subtype.val ∘ u) d b := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  by_contra hno
  let uT : Fin n → anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) :=
    fun i ↦ Term.var (Sum.inl (Sum.inl i))
  let yT : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) :=
    Term.var (Sum.inl (Sum.inr 0))
  let dT : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := Term.var (Sum.inr ())
  let φ : anPowerBotLang.Formula (Fin n ⊕ Fin 1) :=
    (anBotExists ((hasModelDerivAtForm t).subst
      (Sum.elim (Sum.elim uT (fun _ ↦ yT)) (fun _ ↦ dT)))).not
  have hφ_iff : ∀ y : N, φ.Realize (Sum.elim (Subtype.val ∘ u) ![y]) ↔
      ¬ ∃ d : N, HasModelDerivAt t (Subtype.val ∘ u) d y := fun y ↦ by
    simp only [φ, Formula.realize_not, realize_anBotExists, realize_subst_hasModelDerivAtForm,
      uT, yT, dT, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
  obtain ⟨code, c, d, hbc, hall⟩ :=
    anBot_exists_open_interval_of_notMem A hb φ u ((hφ_iff b).mpr hno)
  have hsubIoo : ∃ a' c' : N, mLt a' c' ∧
      ∀ y : N, mLt a' y → mLt y c' → y ∈ anBotIntervalSet c.val d.val code := by
    have h1pos : (0 : N) < mConst 1 := (mConst_lt_iff 0 1).mpr zero_lt_one
    fin_cases code
    · exact hbc.elim
    · exact ⟨b - mConst 1, b + mConst 1, by change b - mConst 1 < b + mConst 1; linarith,
        fun _ _ _ ↦ trivial⟩
    · have hbd : b < d.val := hbc
      exact ⟨b - mConst 1, d.val, by change b - mConst 1 < d.val; linarith, fun _ _ h2 ↦ h2⟩
    · have hcb : c.val < b := hbc
      exact ⟨c.val, b + mConst 1, by change c.val < b + mConst 1; linarith, fun _ h1 _ ↦ h1⟩
    · have h1 : c.val < b := hbc.1
      have h2 : b < d.val := hbc.2
      exact ⟨c.val, d.val, h1.trans h2, fun _ h1' h2' ↦ ⟨h1', h2'⟩⟩
  obtain ⟨a', c', hac', hsub⟩ := hsubIoo
  obtain ⟨y, hay, hyc, dy, hdy⟩ := anBot_exists_hasModelDerivAt_on_Ioo t (Subtype.val ∘ u) hac'
  exact (hφ_iff y).mp (hall y (hsub y hay hyc)) ⟨dy, hdy⟩

end DenseDeriv

/-! ### 3. Constancy and Monotonicity from Derivative Signs -/

section Monotonicity

variable {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]

/-- If `evalTerm t u` has derivative `0` everywhere on `(a, c)`, then it is constant on `(a, c)`. -/
theorem anBot_const_of_deriv_zero_on_Ioo {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → N) {a c : N}
    (hdz : ∀ y : N, mLt a y → mLt y c → HasModelDerivAt t u (mConst 0) y)
    {y₁ y₂ : N} (h1a : mLt a y₁) (h1c : mLt y₁ c) (h2a : mLt a y₂) (h2c : mLt y₂ c) :
    evalTerm t u y₁ = evalTerm t u y₂ := by
  let α := Fin n ⊕ Fin 4
  let β := α ⊕ Unit
  let uT : Fin n → anPowerBotLang.Term α := fun i ↦ Term.var (Sum.inl i)
  let aT : anPowerBotLang.Term α := Term.var (Sum.inr 0)
  let cT : anPowerBotLang.Term α := Term.var (Sum.inr 1)
  let y1T : anPowerBotLang.Term α := Term.var (Sum.inr 2)
  let y2T : anPowerBotLang.Term α := Term.var (Sum.inr 3)
  let lift : anPowerBotLang.Term α → anPowerBotLang.Term β := Term.relabel Sum.inl
  let yT : anPowerBotLang.Term β := Term.var (Sum.inr ())
  let hyF : anPowerBotLang.Formula α :=
    anBotForall <|
      (anBotLtForm (lift aT) yT ⊓ anBotLtForm yT (lift cT)).imp <|
        (hasModelDerivAtForm t).subst
          (Sum.elim (Sum.elim (fun i ↦ lift (uT i)) (fun _ ↦ yT)) (fun _ ↦ anBotConstTerm 0))
  let φ : anPowerBotLang.Formula α :=
    (hyF ⊓ anBotLtForm aT y1T ⊓ anBotLtForm y1T cT ⊓
      anBotLtForm aT y2T ⊓ anBotLtForm y2T cT).imp
      ((t.subst (Sum.elim uT (fun _ ↦ y1T))).equal (t.subst (Sum.elim uT (fun _ ↦ y2T))))
  have hR : ∀ v : α → ℝ, φ.Realize v := fun v ↦ by
    simp only [φ, hyF, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
      realize_anBotForall, realize_anBotLtForm, realize_anBotConstTerm, realize_subst_evalTerm,
      realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff, Term.realize_relabel,
      uT, aT, cT, y1T, y2T, yT, lift, Term.realize_var, Function.comp_apply, Sum.elim_inl,
      Sum.elim_inr, mLt_real, mConst_real]
    rintro ⟨⟨⟨⟨hd, h1aR⟩, h1cR⟩, h2aR⟩, h2cR⟩
    have hle_eq : ∀ p q : ℝ, v (Sum.inr 0) < p → p ≤ q → q < v (Sum.inr 1) →
        evalTerm t (fun i ↦ v (Sum.inl i)) p = evalTerm t (fun i ↦ v (Sum.inl i)) q :=
      fun p q hp hpq hq ↦ by
        have hsub : Set.Icc p q ⊆ Set.Ioo (v (Sum.inr 0)) (v (Sum.inr 1)) :=
          fun z hz ↦ ⟨hp.trans_le hz.1, hz.2.trans_lt hq⟩
        have hmono1 := monotoneOn_of_deriv_nonneg (convex_Icc p q)
          (fun z hz ↦ (hd z (hsub hz)).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hd z (hsub (interior_subset hz))).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by rw [(hd z (hsub (interior_subset hz))).deriv])
        have hneg : ∀ z ∈ Set.Icc p q,
            HasDerivAt (fun w ↦ -(evalTerm t (fun i ↦ v (Sum.inl i)) w)) (-0) z :=
          fun z hz ↦ (hd z (hsub hz)).neg
        have hmono2 := monotoneOn_of_deriv_nonneg
          (f := fun z ↦ -(evalTerm t (fun i ↦ v (Sum.inl i)) z)) (convex_Icc p q)
          (fun z hz ↦ (hneg z hz).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hneg z (interior_subset hz)).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by rw [(hneg z (interior_subset hz)).deriv]; norm_num)
        have h1 := hmono1 ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
        have h2 := hmono2 ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
        linarith
    rcases le_total (v (Sum.inr 2)) (v (Sum.inr 3)) with hle | hle
    · exact hle_eq _ _ h1aR hle h2cR
    · exact (hle_eq _ _ h2aR hle h1cR).symm
  have hN := anBot_transfer_forall (N := N) φ hR (Sum.elim u ![a, c, y₁, y₂])
  simp only [φ, hyF, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal,
    realize_anBotForall, realize_anBotLtForm, realize_anBotConstTerm, realize_subst_evalTerm,
    realize_subst_hasModelDerivAtForm, Term.realize_relabel, uT, aT, cT, y1T, y2T, yT, lift,
    Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at hN
  exact hN ⟨⟨⟨⟨fun y ⟨h1, h2⟩ ↦ hdz y h1 h2, h1a⟩, h1c⟩, h2a⟩, h2c⟩

/-- If `evalTerm t u` has strictly positive derivative everywhere on `(a, c)`, then it is strictly
increasing on `(a, c)`. -/
theorem anBot_strictMono_of_deriv_pos_on_Ioo {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → N) {a c : N}
    (hdp : ∀ y : N, mLt a y → mLt y c → ∃ d : N, HasModelDerivAt t u d y ∧ mLt (mConst 0) d)
    {y₁ y₂ : N} (h1a : mLt a y₁) (h12 : mLt y₁ y₂) (h2c : mLt y₂ c) :
    mLt (evalTerm t u y₁) (evalTerm t u y₂) := by
  let α := Fin n ⊕ Fin 4
  let β₁ := α ⊕ Unit
  let β₂ := β₁ ⊕ Unit
  let uT : Fin n → anPowerBotLang.Term α := fun i ↦ Term.var (Sum.inl i)
  let aT : anPowerBotLang.Term α := Term.var (Sum.inr 0)
  let cT : anPowerBotLang.Term α := Term.var (Sum.inr 1)
  let y1T : anPowerBotLang.Term α := Term.var (Sum.inr 2)
  let y2T : anPowerBotLang.Term α := Term.var (Sum.inr 3)
  let lift₁ : anPowerBotLang.Term α → anPowerBotLang.Term β₁ := Term.relabel Sum.inl
  let yT₁ : anPowerBotLang.Term β₁ := Term.var (Sum.inr ())
  let uT₂ : Fin n → anPowerBotLang.Term β₂ := fun i ↦ Term.var (Sum.inl (Sum.inl (Sum.inl i)))
  let yT₂ : anPowerBotLang.Term β₂ := Term.var (Sum.inl (Sum.inr ()))
  let dT₂ : anPowerBotLang.Term β₂ := Term.var (Sum.inr ())
  let hyF : anPowerBotLang.Formula α :=
    anBotForall <|
      (anBotLtForm (lift₁ aT) yT₁ ⊓ anBotLtForm yT₁ (lift₁ cT)).imp <|
        anBotExists ((hasModelDerivAtForm t).subst
          (Sum.elim (Sum.elim uT₂ (fun _ ↦ yT₂)) (fun _ ↦ dT₂)) ⊓
          anBotLtForm (anBotConstTerm 0) dT₂)
  let φ : anPowerBotLang.Formula α :=
    (hyF ⊓ anBotLtForm aT y1T ⊓ anBotLtForm y1T y2T ⊓ anBotLtForm y2T cT).imp
      (anBotLtForm (t.subst (Sum.elim uT (fun _ ↦ y1T))) (t.subst (Sum.elim uT (fun _ ↦ y2T))))
  have hR : ∀ v : α → ℝ, φ.Realize v := fun v ↦ by
    simp only [φ, hyF, Formula.realize_imp, Formula.realize_inf, realize_anBotForall,
      realize_anBotExists, realize_anBotLtForm, realize_anBotConstTerm, realize_subst_evalTerm,
      realize_subst_hasModelDerivAtForm, hasModelDerivAt_real_iff, Term.realize_relabel,
      uT, uT₂, aT, cT, y1T, y2T, yT₁, yT₂, dT₂, lift₁, Term.realize_var, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr, mLt_real, mConst_real]
    rintro ⟨⟨⟨hd, h1aR⟩, h12R⟩, h2cR⟩
    have hsm := strictMonoOn_of_deriv_pos (convex_Icc (v (Sum.inr 2)) (v (Sum.inr 3)))
      (fun y hy ↦ let ⟨_, hdy, _⟩ := hd y ⟨h1aR.trans_le hy.1, hy.2.trans_lt h2cR⟩
        hdy.continuousAt.continuousWithinAt)
      (fun y hy ↦ let ⟨_, hdy, hp⟩ := hd y ⟨h1aR.trans_le (interior_subset hy).1,
        (interior_subset hy).2.trans_lt h2cR⟩; hdy.deriv.symm ▸ hp)
    exact hsm ⟨le_rfl, h12R.le⟩ ⟨h12R.le, le_rfl⟩ h12R
  have hN := anBot_transfer_forall (N := N) φ hR (Sum.elim u ![a, c, y₁, y₂])
  simp only [φ, hyF, Formula.realize_imp, Formula.realize_inf, realize_anBotForall,
    realize_anBotExists, realize_anBotLtForm, realize_anBotConstTerm, realize_subst_evalTerm,
    realize_subst_hasModelDerivAtForm, Term.realize_relabel, uT, uT₂, aT, cT, y1T, y2T, yT₁,
    yT₂, dT₂, lift₁, Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hN
  exact hN ⟨⟨⟨fun y ⟨h1, h2⟩ ↦ hdp y h1 h2, h1a⟩, h12⟩, h2c⟩

/-- If `evalTerm t u` has strictly negative derivative everywhere on `(a, c)`, then it is strictly
decreasing on `(a, c)`. -/
theorem anBot_strictAnti_of_deriv_neg_on_Ioo {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1))
    (u : Fin n → N) {a c : N}
    (hdn : ∀ y : N, mLt a y → mLt y c → ∃ d : N, HasModelDerivAt t u d y ∧ mLt d (mConst 0))
    {y₁ y₂ : N} (h1a : mLt a y₁) (h12 : mLt y₁ y₂) (h2c : mLt y₂ c) :
    mLt (evalTerm t u y₂) (evalTerm t u y₁) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hdp : ∀ y : N, mLt a y → mLt y c →
      ∃ d : N, HasModelDerivAt (anBotNegTerm t) u d y ∧ mLt (mConst 0) d := fun y h1 h2 ↦ by
    obtain ⟨d, hdy, hdneg⟩ := hdn y h1 h2
    refine ⟨mNeg d, anBot_hasModelDerivAt_neg t u hdy, ?_⟩
    change (0 : N) < -d
    change d < (0 : N) at hdneg
    linarith
  have hlt := anBot_strictMono_of_deriv_pos_on_Ioo (anBotNegTerm t) u hdp h1a h12 h2c
  have heq : ∀ y : N, evalTerm (anBotNegTerm t) u y = -evalTerm t u y := fun y ↦ by
    rw [evalTerm_neg]; rfl
  change evalTerm (anBotNegTerm t) u y₁ < evalTerm (anBotNegTerm t) u y₂ at hlt
  rw [heq, heq] at hlt
  change evalTerm t u y₂ < evalTerm t u y₁
  linarith

end Monotonicity

end Real

end
