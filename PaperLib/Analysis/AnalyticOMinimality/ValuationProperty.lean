module

public import PaperLib.Analysis.AnalyticOMinimality.ModelCalculus

/-!
# Valuation Property for Models of $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Proves the Miller / van den Dries–Speissegger valuation property at non-valuative positive
elements for arbitrary models of `Real.anPowerBotTheory`: if `A` is an
`anPowerBotLang`-substructure of `N ⊨ anPowerBotTheory` and `b > 0` has Archimedean value outside
`v(A)`, then every nonzero element `x` of `Substructure.closure anPowerBotLang (A ∪ {b})`
satisfies `AnBotArchEq x (mMul a₁.1 (mPow q b))` for some `a₁ ∈ A` (`a₁ > 0`) and `q : ℚ`.

## Main declarations

- `Real.anBot_exists_term_skolem_param`: parametric term Skolemization for
  `anPowerBotLang`-formulas over any model of `anPowerBotTheory`.
- `Real.anBot_exists_local_term_inverse`: existence of a local `anPowerBotLang`-term inverse for
  any term mapping `b` outside a substructure `A`.
- `Real.valuation_property_piece1`: for `b > 0` with `v(b) ∉ v(A)` and any term `t(u, b) > 0`
  with parameters `u` in `A`, there exist `a₁ ∈ A_{>0}` and `q : ℚ` with
  `t(u, b) ≍ a₁ * b^q`.
- `Real.valuation_property_of_not_archEq`: full Archimedean value-group description of
  `Substructure.closure anPowerBotLang (A ∪ {b})` when `b > 0` and `v(b) ∉ v(A)`.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Topology Filter Set

/-! ### 1. Substructure Closure Helpers and Parametric Term Skolemization -/

section SubstructureOps

variable {N : Type*} [anPowerBotLang.Structure N]

lemma substructure_mConst_mem (A : anPowerBotLang.Substructure N) (r : ℝ) : mConst r ∈ A :=
  A.fun_mem (RealExpansionFunc.constSym r) Fin.elim0 fun i ↦ i.elim0

lemma substructure_mAdd_mem (A : anPowerBotLang.Substructure N) {x y : N}
    (hx : x ∈ A) (hy : y ∈ A) : mAdd x y ∈ A :=
  A.fun_mem RealExpansionFunc.addSym ![x, y] fun i ↦ by fin_cases i <;> assumption

lemma substructure_mMul_mem (A : anPowerBotLang.Substructure N) {x y : N}
    (hx : x ∈ A) (hy : y ∈ A) : mMul x y ∈ A :=
  A.fun_mem RealExpansionFunc.mulSym ![x, y] fun i ↦ by fin_cases i <;> assumption

lemma substructure_mNeg_mem (A : anPowerBotLang.Substructure N) {x : N} (hx : x ∈ A) :
    mNeg x ∈ A :=
  substructure_mMul_mem A (substructure_mConst_mem A (-1)) hx

lemma substructure_mSub_mem (A : anPowerBotLang.Substructure N) {x y : N}
    (hx : x ∈ A) (hy : y ∈ A) : mSub x y ∈ A :=
  substructure_mAdd_mem A hx (substructure_mNeg_mem A hy)

lemma substructure_mPow_mem (A : anPowerBotLang.Substructure N) (q : ℚ) {x : N} (hx : x ∈ A) :
    mPow q x ∈ A :=
  A.fun_mem (RealExpansionFunc.familySym (powerUnaryFun (q : ℝ))
    (powerUnaryFun_rat_mem_anPowerBot q)) ![x] fun i ↦ by fin_cases i; exact hx

lemma substructure_mInv_mem (A : anPowerBotLang.Substructure N) {x : N} (hx : x ∈ A) :
    mInv x ∈ A :=
  substructure_mAdd_mem A (substructure_mPow_mem A (-1) hx)
    (substructure_mNeg_mem A (substructure_mPow_mem A (-1) (substructure_mNeg_mem A hx)))

lemma substructure_mDiv_mem (A : anPowerBotLang.Substructure N) {x y : N}
    (hx : x ∈ A) (hy : y ∈ A) : mDiv x y ∈ A :=
  substructure_mMul_mem A hx (substructure_mInv_mem A hy)

lemma substructure_mAbs_mem [N ⊨ anPowerBotTheory] (A : anPowerBotLang.Substructure N)
    {x : N} (hx : x ∈ A) : mAbs x ∈ A := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  rw [mAbs_eq_abs]
  rcases le_or_gt (0 : N) x with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_neg h]; exact substructure_mNeg_mem A hx

lemma substructure_evalTerm_mem (A : anPowerBotLang.Substructure N) {n : ℕ}
    (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → A) {b : N} (hb : b ∈ A) :
    evalTerm t (Subtype.val ∘ u) b ∈ A := by
  have hmem : ∀ a : Fin n ⊕ Fin 1, Sum.elim (Subtype.val ∘ u) ![b] a ∈ A := by
    rintro (i | j)
    · exact (u i).property
    · fin_cases j; exact hb
  induction t with
  | var v => exact hmem v
  | func f ts ih => exact A.fun_mem f _ ih

end SubstructureOps

/-- Parametric term Skolemization for `anPowerBotLang`-formulas over any model of
`Real.anPowerBotTheory`. -/
theorem anBot_exists_term_skolem_param {n : ℕ}
    (φ : anPowerBotLang.Formula (Fin n ⊕ Fin 1)) :
    ∃ (M : ℕ) (ts : Fin M → anPowerBotLang.Term (Fin n)),
      ∀ {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]
        (x : Fin n → N) (a : N),
        φ.Realize (Sum.elim x ![a]) →
          ∃ m : Fin M, φ.Realize (Sum.elim x ![(ts m).realize x]) := by
  let g : Fin n ⊕ Fin 1 → Empty ⊕ Fin (n + 1) :=
    Sum.elim (fun i ↦ Sum.inr (Fin.castSucc i)) (fun _ ↦ Sum.inr (Fin.last n))
  let φ₀ : anPowerBotLang.BoundedFormula Empty (n + 1) := BoundedFormula.relabel g φ
  obtain ⟨M, ts, hts⟩ := exists_term_skolem_anPower_bot φ₀
  refine ⟨M, ts, fun {N} _ _ x a hxa ↦ ?_⟩
  have hφ₀_real : ∀ (y : Fin n → N) (b : N),
      φ₀.Realize default (Fin.snoc y b) ↔ φ.Realize (Sum.elim y ![b]) := fun y b ↦ by
    dsimp only [φ₀]
    rw [BoundedFormula.realize_relabel, Formula.Realize]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize (M := N) φ) ?_ (Subsingleton.elim _ _))
    ext (i | j)
    · simp only [g, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Fin.castAdd_zero, Fin.cast_refl, id_eq, Fin.snoc_castSucc]
    · fin_cases j
      simp only [g, Function.comp_apply, Sum.elim_inr, Fin.castAdd_zero, Fin.cast_refl,
        id_eq, Fin.snoc_last]
      rfl
  obtain ⟨m, hm⟩ := hts x a ((hφ₀_real x a).mpr hxa)
  exact ⟨m, (hφ₀_real x ((ts m).realize x)).mp hm⟩

/-! ### 2. Local Term Inversion over a Substructure -/

section LocalInverse

variable {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]

private lemma exists_subIoo_pair_of_mem_intervalSet {code : Fin 5} {c d y₁ y₂ : N}
    (hy₁ : y₁ ∈ anBotIntervalSet c d code) (hy₂ : y₂ ∈ anBotIntervalSet c d code) :
    ∃ a' c' : N, mLt a' y₁ ∧ mLt y₁ c' ∧ mLt a' y₂ ∧ mLt y₂ c' ∧
      ∀ y : N, mLt a' y → mLt y c' → y ∈ anBotIntervalSet c d code := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have h1 : (0 : N) < mConst 1 := (mConst_lt_iff 0 1).mpr zero_lt_one
  fin_cases code
  · exact hy₁.elim
  · refine ⟨min y₁ y₂ - mConst 1, max y₁ y₂ + mConst 1, ?_, ?_, ?_, ?_, fun _ _ _ ↦ trivial⟩
    · change min y₁ y₂ - mConst 1 < y₁; linarith [min_le_left y₁ y₂]
    · change y₁ < max y₁ y₂ + mConst 1; linarith [le_max_left y₁ y₂]
    · change min y₁ y₂ - mConst 1 < y₂; linarith [min_le_right y₁ y₂]
    · change y₂ < max y₁ y₂ + mConst 1; linarith [le_max_right y₁ y₂]
  · have h1d : y₁ < d := hy₁
    have h2d : y₂ < d := hy₂
    refine ⟨min y₁ y₂ - mConst 1, d, ?_, h1d, ?_, h2d, fun _ _ h ↦ h⟩
    · change min y₁ y₂ - mConst 1 < y₁; linarith [min_le_left y₁ y₂]
    · change min y₁ y₂ - mConst 1 < y₂; linarith [min_le_right y₁ y₂]
  · have hc1 : c < y₁ := hy₁
    have hc2 : c < y₂ := hy₂
    refine ⟨c, max y₁ y₂ + mConst 1, hc1, ?_, hc2, ?_, fun _ h _ ↦ h⟩
    · change y₁ < max y₁ y₂ + mConst 1; linarith [le_max_left y₁ y₂]
    · change y₂ < max y₁ y₂ + mConst 1; linarith [le_max_right y₁ y₂]
  · exact ⟨c, d, hy₁.1, hy₁.2, hy₂.1, hy₂.2, fun _ h1' h2' ↦ ⟨h1', h2'⟩⟩

private lemma exists_mem_substructure_of_mem_intervalSet (A : anPowerBotLang.Substructure N)
    {code : Fin 5} {c d : A} {b : N} (hb : b ∈ anBotIntervalSet c.val d.val code) :
    ∃ a : A, a.val ∈ anBotIntervalSet c.val d.val code := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have h1 : (0 : N) < mConst 1 := (mConst_lt_iff 0 1).mpr zero_lt_one
  have h2 : (0 : N) < mConst 2 := (mConst_lt_iff 0 2).mpr (by norm_num)
  fin_cases code
  · exact hb.elim
  · exact ⟨⟨mConst 0, substructure_mConst_mem A 0⟩, trivial⟩
  · refine ⟨⟨mSub d.val (mConst 1), substructure_mSub_mem A d.property
      (substructure_mConst_mem A 1)⟩, ?_⟩
    change d.val - mConst 1 < d.val; linarith
  · refine ⟨⟨mAdd c.val (mConst 1), substructure_mAdd_mem A c.property
      (substructure_mConst_mem A 1)⟩, ?_⟩
    change c.val < c.val + mConst 1; linarith
  · refine ⟨⟨mDiv (mAdd c.val d.val) (mConst 2), substructure_mDiv_mem A
      (substructure_mAdd_mem A c.property d.property) (substructure_mConst_mem A 2)⟩, ?_⟩
    have hcd : c.val < d.val := lt_trans hb.1 hb.2
    have h2eq : mConst (N := N) 2 = (1 : N) + 1 := by
      change mConst 2 = mAdd (mConst 1) (mConst 1); rw [← mConst_add]; norm_num
    change c.val < (c.val + d.val) / mConst 2 ∧ (c.val + d.val) / mConst 2 < d.val
    rw [lt_div_iff₀ h2, div_lt_iff₀ h2, h2eq]
    exact ⟨by linarith, by linarith⟩

/-- If an `anPowerBotLang`-term with parameters in `A` maps `b` outside `A`, then it admits a
local `anPowerBotLang`-term inverse `s(v, ·)` with parameters in `A` on an open interval
containing `b`. -/
theorem anBot_exists_local_term_inverse (A : anPowerBotLang.Substructure N)
    {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → A)
    {b : N} (hy : evalTerm t (Subtype.val ∘ u) b ∉ A) :
    ∃ (s : anPowerBotLang.Term (Fin (n + 2) ⊕ Fin 1)) (v : Fin (n + 2) → A) (a₁ a₂ : N),
      mLt a₁ b ∧ mLt b a₂ ∧
      evalTerm s (Subtype.val ∘ v) (evalTerm t (Subtype.val ∘ u) b) = b ∧
      (∀ y : N, mLt a₁ y → mLt y a₂ →
        evalTerm s (Subtype.val ∘ v) (evalTerm t (Subtype.val ∘ u) y) = y) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hb : b ∉ A := fun hbA ↦ hy (substructure_evalTerm_mem A t u hbA)
  obtain ⟨d₀, hd₀⟩ := anBot_exists_hasModelDerivAt_of_notMem A hb t u
  -- First, `d₀ ≠ 0`; otherwise `t` is locally constant near `b`, forcing `t(u, b) ∈ A`.
  have hd₀_ne : d₀ ≠ mConst 0 := by
    intro hzero
    rw [hzero] at hd₀
    let uT : Fin n → anPowerBotLang.Term (Fin n ⊕ Fin 1) := fun i ↦ Term.var (Sum.inl i)
    let yT : anPowerBotLang.Term (Fin n ⊕ Fin 1) := Term.var (Sum.inr 0)
    let φ₀ : anPowerBotLang.Formula (Fin n ⊕ Fin 1) :=
      (hasModelDerivAtForm t).subst
        (Sum.elim (Sum.elim uT (fun _ ↦ yT)) (fun _ ↦ anBotConstTerm 0))
    have hφ₀_iff : ∀ y : N, φ₀.Realize (Sum.elim (Subtype.val ∘ u) ![y]) ↔
        HasModelDerivAt t (Subtype.val ∘ u) (mConst 0) y := fun y ↦ by
      simp only [φ₀, realize_subst_hasModelDerivAtForm, realize_anBotConstTerm, uT, yT,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
    obtain ⟨code, c, d, hbc, hall⟩ :=
      anBot_exists_open_interval_of_notMem A hb φ₀ u ((hφ₀_iff b).mpr hd₀)
    obtain ⟨a, haI⟩ := exists_mem_substructure_of_mem_intervalSet A hbc
    obtain ⟨a', c', ha'b, hbc', ha'a, hac', hsub⟩ :=
      exists_subIoo_pair_of_mem_intervalSet hbc haI
    have heq := anBot_const_of_deriv_zero_on_Ioo t (Subtype.val ∘ u)
      (fun y h1 h2 ↦ (hφ₀_iff y).mp (hall y (hsub y h1 h2))) ha'b hbc' ha'a hac'
    exact hy (heq ▸ substructure_evalTerm_mem A t u a.property)
  -- Isolate an `A`-definable open interval `I ∋ b` on which `t(u, ·)` is injective.
  have hI_inj : ∃ (code : Fin 5) (c d : A), b ∈ anBotIntervalSet c.val d.val code ∧
      ∀ y₁ y₂ : N, y₁ ∈ anBotIntervalSet c.val d.val code → y₂ ∈ anBotIntervalSet c.val d.val code →
        evalTerm t (Subtype.val ∘ u) y₁ = evalTerm t (Subtype.val ∘ u) y₂ → y₁ = y₂ := by
    let uT : Fin n → anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) :=
      fun i ↦ Term.var (Sum.inl (Sum.inl i))
    let yT : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := Term.var (Sum.inl (Sum.inr 0))
    let dT : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := Term.var (Sum.inr ())
    rcases lt_or_gt_of_ne hd₀_ne with hdneg | hdpos
    · let φneg : anPowerBotLang.Formula (Fin n ⊕ Fin 1) :=
        anBotExists ((hasModelDerivAtForm t).subst
          (Sum.elim (Sum.elim uT (fun _ ↦ yT)) (fun _ ↦ dT)) ⊓
          anBotLtForm dT (anBotConstTerm 0))
      have hφ_iff : ∀ y : N, φneg.Realize (Sum.elim (Subtype.val ∘ u) ![y]) ↔
          ∃ dy : N, HasModelDerivAt t (Subtype.val ∘ u) dy y ∧ mLt dy (mConst 0) := fun y ↦ by
        simp only [φneg, realize_anBotExists, Formula.realize_inf,
          realize_subst_hasModelDerivAtForm, realize_anBotLtForm, realize_anBotConstTerm,
          uT, yT, dT, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      obtain ⟨code, c, d, hbc, hall⟩ :=
        anBot_exists_open_interval_of_notMem A hb φneg u ((hφ_iff b).mpr ⟨d₀, hd₀, hdneg⟩)
      refine ⟨code, c, d, hbc, fun y₁ y₂ h1 h2 heq ↦ ?_⟩
      rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · obtain ⟨a', c', ha'1, _, _, h2c', hsub⟩ := exists_subIoo_pair_of_mem_intervalSet h1 h2
        have hanti := anBot_strictAnti_of_deriv_neg_on_Ioo t (Subtype.val ∘ u)
          (fun y h1' h2' ↦ (hφ_iff y).mp (hall y (hsub y h1' h2'))) ha'1 hlt h2c'
        exact (hanti.2 heq.symm).elim
      · rfl
      · obtain ⟨a', c', _, h1c', ha'2, _, hsub⟩ := exists_subIoo_pair_of_mem_intervalSet h1 h2
        have hanti := anBot_strictAnti_of_deriv_neg_on_Ioo t (Subtype.val ∘ u)
          (fun y h1' h2' ↦ (hφ_iff y).mp (hall y (hsub y h1' h2'))) ha'2 hgt h1c'
        exact (hanti.2 heq).elim
    · let φpos : anPowerBotLang.Formula (Fin n ⊕ Fin 1) :=
        anBotExists ((hasModelDerivAtForm t).subst
          (Sum.elim (Sum.elim uT (fun _ ↦ yT)) (fun _ ↦ dT)) ⊓
          anBotLtForm (anBotConstTerm 0) dT)
      have hφ_iff : ∀ y : N, φpos.Realize (Sum.elim (Subtype.val ∘ u) ![y]) ↔
          ∃ dy : N, HasModelDerivAt t (Subtype.val ∘ u) dy y ∧ mLt (mConst 0) dy := fun y ↦ by
        simp only [φpos, realize_anBotExists, Formula.realize_inf,
          realize_subst_hasModelDerivAtForm, realize_anBotLtForm, realize_anBotConstTerm,
          uT, yT, dT, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      obtain ⟨code, c, d, hbc, hall⟩ :=
        anBot_exists_open_interval_of_notMem A hb φpos u ((hφ_iff b).mpr ⟨d₀, hd₀, hdpos⟩)
      refine ⟨code, c, d, hbc, fun y₁ y₂ h1 h2 heq ↦ ?_⟩
      rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · obtain ⟨a', c', ha'1, _, _, h2c', hsub⟩ := exists_subIoo_pair_of_mem_intervalSet h1 h2
        have hmono := anBot_strictMono_of_deriv_pos_on_Ioo t (Subtype.val ∘ u)
          (fun y h1' h2' ↦ (hφ_iff y).mp (hall y (hsub y h1' h2'))) ha'1 hlt h2c'
        exact (hmono.2 heq).elim
      · rfl
      · obtain ⟨a', c', _, h1c', ha'2, _, hsub⟩ := exists_subIoo_pair_of_mem_intervalSet h1 h2
        have hmono := anBot_strictMono_of_deriv_pos_on_Ioo t (Subtype.val ∘ u)
          (fun y h1' h2' ↦ (hφ_iff y).mp (hall y (hsub y h1' h2'))) ha'2 hgt h1c'
        exact (hmono.2 heq.symm).elim
  obtain ⟨code, c, d, hbI, hinj⟩ := hI_inj
  -- Skolemize `y ∈ I ∧ t(u, y) = z` to produce a term `s(u, c, d, z)` inverting `t` at `y₀`.
  let ψ : anPowerBotLang.Formula (Fin (n + 3) ⊕ Fin 1) :=
    anBotIntervalForm (Term.var (Sum.inr 0))
      (Term.var (Sum.inl (Fin.castSucc (Fin.castSucc (Fin.last n)))))
      (Term.var (Sum.inl (Fin.castSucc (Fin.last (n + 1))))) code ⊓
    (t.subst (Sum.elim (fun i ↦ Term.var (Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))))
      (fun _ ↦ Term.var (Sum.inr 0)))).equal (Term.var (Sum.inl (Fin.last (n + 2))))
  let v : Fin (n + 2) → A := Fin.snoc (Fin.snoc u c) d
  let y₀ : N := evalTerm t (Subtype.val ∘ u) b
  have hψ_iff : ∀ (z y : N), ψ.Realize (Sum.elim (Fin.snoc (Subtype.val ∘ v) z) ![y]) ↔
      y ∈ anBotIntervalSet c.val d.val code ∧ evalTerm t (Subtype.val ∘ u) y = z := fun z y ↦ by
    simp only [ψ, Formula.realize_inf, realize_anBotIntervalForm, Formula.realize_equal,
      realize_subst_evalTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Fin.snoc_castSucc, Fin.snoc_last]
    have hv_c : (Subtype.val ∘ v) (Fin.castSucc (Fin.last n)) = c.val := by
      simp [v, Fin.snoc_castSucc, Fin.snoc_last]
    have hv_d : (Subtype.val ∘ v) (Fin.last (n + 1)) = d.val := by
      simp [v, Fin.snoc_last]
    have hv_u : (fun i : Fin n ↦ (Subtype.val ∘ v) (Fin.castSucc (Fin.castSucc i))) =
        Subtype.val ∘ u := by
      ext i; simp [v, Fin.snoc_castSucc]
    rw [hv_c, hv_d, hv_u]
  obtain ⟨M, ts, hts⟩ := anBot_exists_term_skolem_param ψ
  obtain ⟨m, hm⟩ := hts (Fin.snoc (Subtype.val ∘ v) y₀) b ((hψ_iff y₀ b).mpr ⟨hbI, rfl⟩)
  let s : anPowerBotLang.Term (Fin (n + 2) ⊕ Fin 1) :=
    (ts m).relabel (Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i ↦ Sum.inl i))
  have hs_eval : ∀ z : N,
      evalTerm s (Subtype.val ∘ v) z = (ts m).realize (Fin.snoc (Subtype.val ∘ v) z) := fun z ↦ by
    change ((ts m).relabel _).realize _ = _
    rw [Term.realize_relabel]
    congr 1; ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  have hsy₀ : evalTerm s (Subtype.val ∘ v) y₀ ∈ anBotIntervalSet c.val d.val code ∧
      evalTerm t (Subtype.val ∘ u) (evalTerm s (Subtype.val ∘ v) y₀) = y₀ := by
    rw [hs_eval]; exact (hψ_iff y₀ _).mp hm
  have hsb : evalTerm s (Subtype.val ∘ v) y₀ = b := hinj _ b hsy₀.1 hbI hsy₀.2
  -- Isolate an `A`-definable open interval `J ∋ y₀` where `s(v, z) ∈ I ∧ t(u, s(v, z)) = z`.
  let vT : Fin (n + 2) → anPowerBotLang.Term (Fin (n + 2) ⊕ Fin 1) := fun i ↦ Term.var (Sum.inl i)
  let zT : anPowerBotLang.Term (Fin (n + 2) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let szT : anPowerBotLang.Term (Fin (n + 2) ⊕ Fin 1) := s.subst (Sum.elim vT (fun _ ↦ zT))
  let χ : anPowerBotLang.Formula (Fin (n + 2) ⊕ Fin 1) :=
    anBotIntervalForm szT (Term.var (Sum.inl (Fin.castSucc (Fin.last n))))
      (Term.var (Sum.inl (Fin.last (n + 1)))) code ⊓
    (t.subst (Sum.elim (fun i ↦ Term.var (Sum.inl (Fin.castSucc (Fin.castSucc i))))
      (fun _ ↦ szT))).equal zT
  have hχ_iff : ∀ z : N, χ.Realize (Sum.elim (Subtype.val ∘ v) ![z]) ↔
      evalTerm s (Subtype.val ∘ v) z ∈ anBotIntervalSet c.val d.val code ∧
      evalTerm t (Subtype.val ∘ u) (evalTerm s (Subtype.val ∘ v) z) = z := fun z ↦ by
    simp only [χ, szT, Formula.realize_inf, realize_anBotIntervalForm, Formula.realize_equal,
      realize_subst_evalTerm, vT, zT, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero]
    have hv_c : (Subtype.val ∘ v) (Fin.castSucc (Fin.last n)) = c.val := by
      simp [v, Fin.snoc_castSucc, Fin.snoc_last]
    have hv_d : (Subtype.val ∘ v) (Fin.last (n + 1)) = d.val := by
      simp [v, Fin.snoc_last]
    have hv_u : (fun i : Fin n ↦ (Subtype.val ∘ v) (Fin.castSucc (Fin.castSucc i))) =
        Subtype.val ∘ u := by
      ext i; simp [v, Fin.snoc_castSucc]
    rw [hv_c, hv_d, hv_u]
  obtain ⟨codeJ, cJ, dJ, hy₀J, hallJ⟩ :=
    anBot_exists_open_interval_of_notMem A hy χ v ((hχ_iff y₀).mpr hsy₀)
  -- Isolate an `A`-definable open interval `I' ∋ b` where `y ∈ I` and `t(u, y) ∈ J`.
  let w : Fin (n + 4) → A := Fin.snoc (Fin.snoc v cJ) dJ
  let yT' : anPowerBotLang.Term (Fin (n + 4) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let tyT' : anPowerBotLang.Term (Fin (n + 4) ⊕ Fin 1) :=
    t.subst (Sum.elim (fun i ↦ Term.var (Sum.inl (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.castSucc i)))))) (fun _ ↦ yT'))
  let η : anPowerBotLang.Formula (Fin (n + 4) ⊕ Fin 1) :=
    anBotIntervalForm yT'
      (Term.var (Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last n))))))
      (Term.var (Sum.inl (Fin.castSucc (Fin.castSucc (Fin.last (n + 1)))))) code ⊓
    anBotIntervalForm tyT'
      (Term.var (Sum.inl (Fin.castSucc (Fin.last (n + 2)))))
      (Term.var (Sum.inl (Fin.last (n + 3)))) codeJ
  have hη_iff : ∀ y : N, η.Realize (Sum.elim (Subtype.val ∘ w) ![y]) ↔
      y ∈ anBotIntervalSet c.val d.val code ∧
      evalTerm t (Subtype.val ∘ u) y ∈ anBotIntervalSet cJ.val dJ.val codeJ := fun y ↦ by
    simp only [η, tyT', yT', Formula.realize_inf, realize_anBotIntervalForm,
      realize_subst_evalTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero]
    have hw_c : (Subtype.val ∘ w) (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last n)))) =
        c.val :=
      by simp [w, v, Fin.snoc_castSucc, Fin.snoc_last]
    have hw_d : (Subtype.val ∘ w) (Fin.castSucc (Fin.castSucc (Fin.last (n + 1)))) = d.val := by
      simp [w, v, Fin.snoc_castSucc, Fin.snoc_last]
    have hw_cJ : (Subtype.val ∘ w) (Fin.castSucc (Fin.last (n + 2))) = cJ.val := by
      simp [w, Fin.snoc_castSucc, Fin.snoc_last]
    have hw_dJ : (Subtype.val ∘ w) (Fin.last (n + 3)) = dJ.val := by
      simp [w, Fin.snoc_last]
    have hw_u : (fun i : Fin n ↦
        (Subtype.val ∘ w) (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i))))) =
        Subtype.val ∘ u := by
      ext i; simp [w, v, Fin.snoc_castSucc]
    rw [hw_c, hw_d, hw_cJ, hw_dJ, hw_u]
  obtain ⟨code', c', d', hbI', hallI'⟩ :=
    anBot_exists_open_interval_of_notMem A hb η w ((hη_iff b).mpr ⟨hbI, hy₀J⟩)
  obtain ⟨a₁, a₂, ha₁b, hba₂, _, _, hsub'⟩ := exists_subIoo_pair_of_mem_intervalSet hbI' hbI'
  refine ⟨s, v, a₁, a₂, ha₁b, hba₂, hsb, fun y h1 h2 ↦ ?_⟩
  obtain ⟨hyI, htyJ⟩ := (hη_iff y).mp (hallI' y (hsub' y h1 h2))
  obtain ⟨hstyI, htsty⟩ := (hχ_iff (evalTerm t (Subtype.val ∘ u) y)).mp (hallJ _ htyJ)
  exact hinj _ y hstyI hyI htsty

end LocalInverse

/-! ### 3. The Valuation Property at Non-Valuative Positive Elements -/

section ValuationProperty

private lemma transfer_exists_interval_Ioo {N : Type*} [anPowerBotLang.Structure N]
    [N ⊨ anPowerBotTheory] {n : ℕ} (ψ : anPowerBotLang.Formula (Fin n ⊕ Fin 1))
    (M : ℝ) (w : Fin n → N) (x : N) (hx : mLt (mConst 0) x)
    (hy : ∀ y : N, mLt x y → mLt y (mMul (mConst M) x) → ψ.Realize (Sum.elim w ![y])) :
    ∃ (wR : Fin n → ℝ) (xR : ℝ), 0 < xR ∧
      ∀ y : ℝ, xR < y → y < M * xR → ψ.Realize (Sum.elim wR ![y]) := by
  let γ := Fin (n + 1)
  let uG : Fin n → anPowerBotLang.Term (γ ⊕ Unit) := fun i ↦ Term.var (Sum.inl (Fin.castSucc i))
  let xG : anPowerBotLang.Term (γ ⊕ Unit) := Term.var (Sum.inl (Fin.last n))
  let yG : anPowerBotLang.Term (γ ⊕ Unit) := Term.var (Sum.inr ())
  let body : anPowerBotLang.Formula γ :=
    anBotLtForm (anBotConstTerm 0) (Term.var (Fin.last n)) ⊓
    anBotForall ((anBotLtForm xG yG ⊓ anBotLtForm yG (anBotMulTerm (anBotConstTerm M) xG)).imp
      (ψ.subst (Sum.elim uG (fun _ ↦ yG))))
  let σ : anPowerBotLang.Sentence := (body.relabel (Sum.inr : γ → Empty ⊕ γ)).iExs γ
  have hσN : N ⊨ σ := by
    rw [Sentence.Realize]
    simp only [σ, body, Formula.realize_iExs, Formula.realize_relabel, Formula.realize_inf,
      realize_anBotLtForm, realize_anBotConstTerm, realize_anBotForall, Formula.realize_imp,
      realize_anBotMulTerm, xG, yG, Term.realize_var, Function.comp_apply, Sum.elim_inl,
      Sum.elim_inr]
    refine ⟨Fin.snoc w x, by simpa using hx, fun y ⟨h1, h2⟩ ↦ ?_⟩
    simp only [Fin.snoc_last] at h1 h2
    change (ψ.subst _).Realize _ Fin.elim0
    rw [BoundedFormula.realize_subst]
    refine Eq.mp (congrArg (ψ.Realize (M := N)) ?_) (hy y h1 h2)
    ext (i | j)
    · simp [uG, Fin.snoc_castSucc]
    · fin_cases j; rfl
  have hσR : ℝ ⊨ σ := (anBot_transfer_iff σ).mp hσN
  rw [Sentence.Realize] at hσR
  simp only [σ, body, Formula.realize_iExs, Formula.realize_relabel, Formula.realize_inf,
    realize_anBotLtForm, realize_anBotConstTerm, realize_anBotForall, Formula.realize_imp,
    realize_anBotMulTerm, xG, yG, Term.realize_var, Function.comp_apply, Sum.elim_inl,
    Sum.elim_inr, mLt_real, mConst_real, mMul_real] at hσR
  obtain ⟨z, hpos, hz⟩ := hσR
  refine ⟨Fin.init z, z (Fin.last n), hpos, fun y h1 h2 ↦ ?_⟩
  have h := hz y ⟨h1, h2⟩
  change (ψ.subst _).Realize _ Fin.elim0 at h
  rw [BoundedFormula.realize_subst] at h
  refine Eq.mp (congrArg (ψ.Realize (M := ℝ)) ?_) h
  ext (i | j)
  · rfl
  · fin_cases j; rfl

variable {N : Type*} [anPowerBotLang.Structure N] [N ⊨ anPowerBotTheory]

private lemma anBot_logDeriv_lt_const (A : anPowerBotLang.Substructure N) {b : N}
    (hb_pos : mLt (mConst 0) b) (hb_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq b a)
    {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → A)
    {d : N} (hf_pos : mLt (mConst 0) (evalTerm t (Subtype.val ∘ u) b))
    (hd : HasModelDerivAt t (Subtype.val ∘ u) d b) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ mLt (mMul b d) (mMul (mConst M₀) (evalTerm t (Subtype.val ∘ u) b)) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  obtain ⟨M₀, hM₀, hno⟩ := exists_uniform_logDeriv_bound t
  refine ⟨M₀, hM₀, ?_⟩
  by_contra hnot
  have hge : mLe (mMul (mConst M₀) (evalTerm t (Subtype.val ∘ u) b)) (mMul b d) := by
    change ¬ mMul b d < mMul (mConst M₀) (evalTerm t (Subtype.val ∘ u) b) at hnot
    exact not_lt.mp hnot
  let uT₁ : Fin n → anPowerBotLang.Term (Fin n ⊕ Fin 1) := fun i ↦ Term.var (Sum.inl i)
  let yT₁ : anPowerBotLang.Term (Fin n ⊕ Fin 1) := Term.var (Sum.inr 0)
  let uT₂ : Fin n → anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) :=
    fun i ↦ Term.var (Sum.inl (Sum.inl i))
  let yT₂ : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := Term.var (Sum.inl (Sum.inr 0))
  let dT₂ : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := Term.var (Sum.inr ())
  let tyT₂ : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := t.subst (Sum.elim uT₂ (fun _ ↦ yT₂))
  let ψ : anPowerBotLang.Formula (Fin n ⊕ Fin 1) :=
    anBotLtForm (anBotConstTerm 0) (t.subst (Sum.elim uT₁ (fun _ ↦ yT₁))) ⊓
    anBotExists ((hasModelDerivAtForm t).subst
      (Sum.elim (Sum.elim uT₂ (fun _ ↦ yT₂)) (fun _ ↦ dT₂)) ⊓
      anBotLeForm (anBotMulTerm (anBotConstTerm M₀) tyT₂) (anBotMulTerm yT₂ dT₂))
  have hψ_N : ψ.Realize (Sum.elim (Subtype.val ∘ u) ![b]) := by
    simp only [ψ, tyT₂, Formula.realize_inf, realize_anBotLtForm, realize_anBotConstTerm,
      realize_subst_evalTerm, realize_anBotExists, realize_subst_hasModelDerivAtForm,
      realize_anBotLeForm, realize_anBotMulTerm, uT₁, yT₁, uT₂, yT₂, dT₂, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
    exact ⟨hf_pos, d, hd, hge⟩
  obtain ⟨_, _, _, _, hall, hext⟩ :=
    anBot_exists_open_interval_of_not_archEq A hb_pos hb_val ψ u hψ_N
  obtain ⟨w, x, hx, hy⟩ := transfer_exists_interval_Ioo ψ 2 (Subtype.val ∘ u) b hb_pos fun y h1 h2 ↦
    by
      have h2pos : (0 : N) < mConst 2 := (mConst_lt_iff 0 2).mpr (by norm_num)
      have h12 : (1 : N) < mConst 2 := (mConst_lt_iff 1 2).mpr (by norm_num)
      have hb0 : (0 : N) < b := hb_pos
      have hbd : b / mConst 2 < b := (div_lt_iff₀ h2pos).mpr (by nlinarith)
      exact hall y (hext 2 (by norm_num) y (lt_trans hbd h1).le h2.1)
  refine hno ⟨w, x, hx, fun y h1 h2 ↦ ?_⟩
  have h := hy y h1 h2
  simp only [ψ, tyT₂, Formula.realize_inf, realize_anBotLtForm, realize_anBotConstTerm,
    realize_subst_evalTerm, realize_anBotExists, realize_subst_hasModelDerivAtForm,
    realize_anBotLeForm, realize_anBotMulTerm, hasModelDerivAt_real_iff, uT₁, yT₁, uT₂, yT₂, dT₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, mLt_real, mLe_real,
    mConst_real, mMul_real] at h
  exact h

/-- **Valuation Property (Piece 1)**: for `b > 0` with `v(b) ∉ v(A)` and any `anPowerBotLang`-term
`t(u, ·)` with parameters in `A` satisfying `t(u, b) > 0`, there exist `a₁ ∈ A` (`a₁ > 0`) and
`q : ℚ` with `AnBotArchEq (evalTerm t (Subtype.val ∘ u) b) (mMul a₁.1 (mPow q b))`. -/
theorem valuation_property_piece1 (A : anPowerBotLang.Substructure N) {b : N}
    (hb_pos : mLt (mConst 0) b) (hb_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq b a)
    {n : ℕ} (t : anPowerBotLang.Term (Fin n ⊕ Fin 1)) (u : Fin n → A)
    (hf_pos : mLt (mConst 0) (evalTerm t (Subtype.val ∘ u) b)) :
    ∃ (a₁ : A) (q : ℚ), mLt (mConst 0) a₁.val ∧
      AnBotArchEq (evalTerm t (Subtype.val ∘ u) b) (mMul a₁.val (mPow q b)) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  have hb_notMem : b ∉ A := fun hbA ↦ hb_val b hbA hb_pos.2.symm (anBotArchEq_refl b)
  obtain ⟨d, hd⟩ := anBot_exists_hasModelDerivAt_of_notMem A hb_notMem t u
  let fb : N := evalTerm t (Subtype.val ∘ u) b
  change (0 : N) < b at hb_pos
  change (0 : N) < fb at hf_pos
  -- Step 1: `L := b * d / fb` is bounded over `ℝ` via `anBot_logDeriv_lt_const` on `t` and `t⁻¹`.
  let L : N := mDiv (mMul b d) fb
  have hLbdd : AnBotBounded L := by
    obtain ⟨M₀, hM₀, hup⟩ := anBot_logDeriv_lt_const A hb_pos hb_val t u hf_pos hd
    have hinv_pos : mLt (mConst 0) (evalTerm (anBotInvTerm t) (Subtype.val ∘ u) b) := by
      rw [evalTerm_inv]; exact inv_pos.mpr hf_pos
    have hinv_d := anBot_hasModelDerivAt_inv t (Subtype.val ∘ u) hf_pos.ne' hd
    obtain ⟨M₁, hM₁, hlo⟩ :=
      anBot_logDeriv_lt_const A hb_pos hb_val (anBotInvTerm t) u hinv_pos hinv_d
    rw [evalTerm_inv] at hlo
    have hL_lt : L < mConst M₀ := by
      change b * d / fb < mConst M₀
      exact (div_lt_iff₀ hf_pos).mpr (by change b * d < mConst M₀ * fb at hup; linarith)
    have hL_gt : -mConst M₁ < L := by
      change b * -(d / (fb * fb)) < mConst M₁ * fb⁻¹ at hlo
      have hmul : -(b * d / fb) = b * -(d / (fb * fb)) * fb := by field_simp [hf_pos.ne']
      have h1 : b * -(d / (fb * fb)) * fb < mConst M₁ * fb⁻¹ * fb :=
        mul_lt_mul_of_pos_right hlo hf_pos
      rw [mul_assoc (mConst M₁), inv_mul_cancel₀ hf_pos.ne', mul_one, ← hmul] at h1
      change -mConst M₁ < b * d / fb
      linarith
    refine ⟨max M₀ M₁, ?_⟩
    change mAbs L ≤ mConst (max M₀ M₁)
    rw [mAbs_eq_abs, abs_le]
    have hle0 : mConst (N := N) M₀ ≤ mConst (max M₀ M₁) :=
      (mConst_le_iff _ _).mpr (le_max_left _ _)
    have hle1 : mConst (N := N) M₁ ≤ mConst (max M₀ M₁) :=
      (mConst_le_iff _ _).mpr (le_max_right _ _)
    exact ⟨by linarith, by linarith⟩
  -- Step 2: `r := anBotSt L` is rational, by `mem_rat_of_forall_logDeriv_near` + transfer.
  let r : ℝ := anBotSt L
  have hr_inf : AnBotInfinitesimal (mSub L (mConst r)) := anBotInfinitesimal_sub_st hLbdd
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = r := by
    refine mem_rat_of_forall_logDeriv_near t r fun M hM ↦ ?_
    have hMpos : 0 < M := zero_lt_one.trans hM
    have hM_inv : 0 < M⁻¹ := inv_pos.mpr hMpos
    have hinfM := hr_inf M⁻¹ hM_inv
    change mAbs (L - mConst r) < mConst M⁻¹ at hinfM
    rw [mAbs_eq_abs, abs_lt] at hinfM
    have hlo_b : mLe (mMul (mConst (r - M⁻¹)) fb) (mMul b d) := by
      change mConst (r - M⁻¹) * fb ≤ b * d
      rw [mConst_sub]
      change (mConst r - mConst M⁻¹) * fb ≤ b * d
      have h1 : mConst r - mConst M⁻¹ < b * d / fb := by
        have h1' : -mConst M⁻¹ < b * d / fb - mConst r := hinfM.1
        linarith
      exact ((lt_div_iff₀ hf_pos).mp h1).le
    have hhi_b : mLe (mMul b d) (mMul (mConst (r + M⁻¹)) fb) := by
      change b * d ≤ mConst (r + M⁻¹) * fb
      rw [mConst_add]
      change b * d ≤ (mConst r + mConst M⁻¹) * fb
      have h1 : b * d / fb < mConst r + mConst M⁻¹ := by
        have h1' : b * d / fb - mConst r < mConst M⁻¹ := hinfM.2
        linarith
      exact ((div_lt_iff₀ hf_pos).mp h1).le
    let uT₁ : Fin n → anPowerBotLang.Term (Fin n ⊕ Fin 1) := fun i ↦ Term.var (Sum.inl i)
    let yT₁ : anPowerBotLang.Term (Fin n ⊕ Fin 1) := Term.var (Sum.inr 0)
    let uT₂ : Fin n → anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) :=
      fun i ↦ Term.var (Sum.inl (Sum.inl i))
    let yT₂ : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := Term.var (Sum.inl (Sum.inr 0))
    let dT₂ : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := Term.var (Sum.inr ())
    let tyT₂ : anPowerBotLang.Term ((Fin n ⊕ Fin 1) ⊕ Unit) := t.subst (Sum.elim uT₂ (fun _ ↦ yT₂))
    let ψ : anPowerBotLang.Formula (Fin n ⊕ Fin 1) :=
      anBotLtForm (anBotConstTerm 0) (t.subst (Sum.elim uT₁ (fun _ ↦ yT₁))) ⊓
      anBotExists ((hasModelDerivAtForm t).subst
        (Sum.elim (Sum.elim uT₂ (fun _ ↦ yT₂)) (fun _ ↦ dT₂)) ⊓
        anBotLeForm (anBotMulTerm (anBotConstTerm (r - M⁻¹)) tyT₂) (anBotMulTerm yT₂ dT₂) ⊓
        anBotLeForm (anBotMulTerm yT₂ dT₂) (anBotMulTerm (anBotConstTerm (r + M⁻¹)) tyT₂))
    have hψ_N : ψ.Realize (Sum.elim (Subtype.val ∘ u) ![b]) := by
      simp only [ψ, tyT₂, Formula.realize_inf, realize_anBotLtForm, realize_anBotConstTerm,
        realize_subst_evalTerm, realize_anBotExists, realize_subst_hasModelDerivAtForm,
        realize_anBotLeForm, realize_anBotMulTerm, uT₁, yT₁, uT₂, yT₂, dT₂, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, and_assoc]
      exact ⟨hf_pos, d, hd, hlo_b, hhi_b⟩
    obtain ⟨_, _, _, _, hall, hext⟩ :=
      anBot_exists_open_interval_of_not_archEq A hb_pos hb_val ψ u hψ_N
    obtain ⟨w, x, hx, hy⟩ := transfer_exists_interval_Ioo ψ M (Subtype.val ∘ u) b hb_pos
      fun y h1 h2 ↦ by
        have hMN : (1 : N) < mConst M := (mConst_lt_iff 1 M).mpr hM
        have hMposN : (0 : N) < mConst M := (mConst_lt_iff 0 M).mpr hMpos
        have hbd : b / mConst M < b := (div_lt_iff₀ hMposN).mpr (by nlinarith)
        exact hall y (hext M hMpos y (lt_trans hbd h1).le h2.1)
    refine ⟨w, x, hx, fun y h1 h2 ↦ ?_⟩
    have h := hy y h1 h2
    simp only [ψ, tyT₂, Formula.realize_inf, realize_anBotLtForm, realize_anBotConstTerm,
      realize_subst_evalTerm, realize_anBotExists, realize_subst_hasModelDerivAtForm,
      realize_anBotLeForm, realize_anBotMulTerm, hasModelDerivAt_real_iff, uT₁, yT₁, uT₂, yT₂,
      dT₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, mLt_real, mLe_real,
      mConst_real, mMul_real, and_assoc] at h
    exact h
  -- Step 3: Multiply `t` by `y ^ (-q)` so the new term `g` has infinitesimal log-derivative at `b`.
  let tg : anPowerBotLang.Term (Fin n ⊕ Fin 1) :=
    anBotMulTerm t (anBotPowTerm (-q) (Term.var (Sum.inr 0)))
  let c : N := evalTerm tg (Subtype.val ∘ u) b
  have hc_eq : c = fb * mPow (-q) b := by
    change evalTerm tg (Subtype.val ∘ u) b = _
    simp only [tg, evalTerm_mul, evalTerm_pow, evalTerm_var_inr]; rfl
  have hc_pos : (0 : N) < c := by
    rw [hc_eq]; exact mul_pos hf_pos (mPow_pos (-q) hb_pos)
  let dg : N :=
    mAdd (mMul d (mPow (-q) b))
      (mMul fb (mMul (mConst ((-q : ℚ) : ℝ)) (mPow (-q - 1) b)))
  have hdg : HasModelDerivAt tg (Subtype.val ∘ u) dg b :=
    anBot_hasModelDerivAt_mul_mPow t (-q) (Subtype.val ∘ u) hb_pos hd
  have hlog_g : mDiv (mMul b dg) c = mSub L (mConst r) := by
    have hpow_step : b * mPow (-q - 1) b = mPow (-q) b := by
      have h1 : mMul (mPow 1 b) (mPow (-q - 1) b) = mPow (1 + (-q - 1)) b :=
        (mPow_add_exp 1 (-q - 1) hb_pos).symm
      rw [mPow_one hb_pos] at h1
      have hexp : (1 : ℚ) + (-q - 1) = -q := by ring
      rw [hexp] at h1
      exact h1
    have hpow_pos : (0 : N) < mPow (-q) b := mPow_pos (-q) hb_pos
    change b * (d * mPow (-q) b + fb * (mConst ((-q : ℚ) : ℝ) * mPow (-q - 1) b)) / c =
      b * d / fb - mConst r
    rw [hc_eq]
    have hqcast : mConst (N := N) ((-q : ℚ) : ℝ) = -mConst r := by
      rw [Rat.cast_neg, hq, mConst_neg]; rfl
    rw [hqcast]
    have hnum : b * (d * mPow (-q) b + fb * (-mConst r * mPow (-q - 1) b)) =
        (b * d - fb * mConst r) * mPow (-q) b := by
      have h1 : b * (fb * (-mConst r * mPow (-q - 1) b)) =
          -(fb * mConst r) * (b * mPow (-q - 1) b) := by ring
      rw [mul_add, h1, hpow_step]; ring
    rw [hnum]
    field_simp [hf_pos.ne', hpow_pos.ne']
  -- Step 4: `v(c) ∈ v(A)` (else invert `tg` near `b` and contradict `anBot_logDeriv_lt_const`).
  have hc_val : ∃ a₁ : A, mLt (mConst 0) a₁.val ∧ AnBotArchEq c a₁.val := by
    by_contra hno_val
    have hc_not_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq c a := fun a ha hne heq ↦ by
      apply hno_val
      have habs_pos : (0 : N) < mAbs a := by rw [mAbs_eq_abs]; exact abs_pos.mpr hne
      exact ⟨⟨mAbs a, substructure_mAbs_mem A ha⟩, habs_pos,
        anBotArchEq_trans heq (anBotArchEq_abs a)⟩
    have hc_notMem : c ∉ A := fun hcA ↦ hc_not_val c hcA hc_pos.ne' (anBotArchEq_refl c)
    obtain ⟨s, v, a₁, a₂, ha₁b, hba₂, hsb, hsinv⟩ :=
      anBot_exists_local_term_inverse A tg u hc_notMem
    obtain ⟨ds, hds⟩ := anBot_exists_hasModelDerivAt_of_notMem A hc_notMem s v
    have hchain : mMul ds dg = mConst 1 :=
      anBot_hasModelDerivAt_comp_eq_id tg s (Subtype.val ∘ u) (Subtype.val ∘ v)
        ha₁b hba₂ hsinv hdg hds
    have hs_pos : mLt (mConst 0) (evalTerm s (Subtype.val ∘ v) c) := by
      rw [hsb]; exact hb_pos
    obtain ⟨M₀, hM₀, hup⟩ := anBot_logDeriv_lt_const A hc_pos hc_not_val s v hs_pos hds
    have hinv_s_pos : mLt (mConst 0) (evalTerm (anBotInvTerm s) (Subtype.val ∘ v) c) := by
      rw [evalTerm_inv, hsb]; exact inv_pos.mpr hb_pos
    have hinv_ds := anBot_hasModelDerivAt_inv s (Subtype.val ∘ v)
      (by rw [hsb]; exact hb_pos.ne') hds
    obtain ⟨M₁, hM₁, hlo⟩ :=
      anBot_logDeriv_lt_const A hc_pos hc_not_val (anBotInvTerm s) v hinv_s_pos hinv_ds
    rw [hsb] at hup hlo
    rw [evalTerm_inv, hsb] at hlo
    have hdg_ne : dg ≠ 0 := by
      intro hz; change ds * dg = 1 at hchain; rw [hz, mul_zero] at hchain; exact zero_ne_one hchain
    have hcds_eq : c * ds / b = (b * dg / c)⁻¹ := by
      change ds * dg = 1 at hchain
      have hds_eq : ds = dg⁻¹ := eq_inv_of_mul_eq_one_left hchain
      rw [hds_eq]; field_simp [hb_pos.ne', hc_pos.ne', hdg_ne]
    have hinv_lt : c * ds / b < mConst M₀ := (div_lt_iff₀ hb_pos).mpr hup
    have hinv_gt : -mConst M₁ < c * ds / b := by
      change c * -(ds / (b * b)) < mConst M₁ * b⁻¹ at hlo
      have hmul : -(c * ds / b) = c * -(ds / (b * b)) * b := by field_simp [hb_pos.ne']
      have h1 : c * -(ds / (b * b)) * b < mConst M₁ * b⁻¹ * b :=
        mul_lt_mul_of_pos_right hlo hb_pos
      rw [mul_assoc (mConst M₁), inv_mul_cancel₀ hb_pos.ne', mul_one, ← hmul] at h1
      linarith
    let M : ℝ := max M₀ M₁
    have hMpos : 0 < M := lt_of_lt_of_le hM₀ (le_max_left _ _)
    have hleM : |(b * dg / c)⁻¹| ≤ mConst M := by
      rw [← hcds_eq, abs_le]
      have h1 : mConst (N := N) M₀ ≤ mConst M := (mConst_le_iff _ _).mpr (le_max_left _ _)
      have h2 : mConst (N := N) M₁ ≤ mConst M := (mConst_le_iff _ _).mpr (le_max_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hbdg_ne : b * dg / c ≠ 0 := div_ne_zero (mul_ne_zero hb_pos.ne' hdg_ne) hc_pos.ne'
    have hge_inv : mConst M⁻¹ ≤ |b * dg / c| := by
      rw [mConst_inv]
      have hMposN : (0 : N) < mConst M := (mConst_lt_iff 0 M).mpr hMpos
      have habs_pos : (0 : N) < |b * dg / c| := abs_pos.mpr hbdg_ne
      rw [abs_inv] at hleM
      exact (inv_le_iff_one_le_mul₀' hMposN).mpr
        (by have := (inv_le_iff_one_le_mul₀' habs_pos).mp hleM; linarith)
    have hinf_g := hr_inf M⁻¹ (inv_pos.mpr hMpos)
    rw [← hlog_g] at hinf_g
    change mAbs (b * dg / c) < mConst M⁻¹ at hinf_g
    rw [mAbs_eq_abs] at hinf_g
    linarith
  obtain ⟨a₁, ha₁_pos, hca₁⟩ := hc_val
  refine ⟨a₁, q, ha₁_pos, ?_⟩
  have hmul := anBotArchEq_mul hca₁ (anBotArchEq_refl (mPow q b))
  have hrew : mMul c (mPow q b) = fb := by
    change c * mPow q b = fb
    rw [hc_eq, mul_assoc]
    have hcancel : mMul (mPow (-q) b) (mPow q b) = mConst 1 := by
      rw [← mPow_add_exp (-q) q hb_pos, neg_add_cancel, mPow_zero hb_pos]
    change fb * mMul (mPow (-q) b) (mPow q b) = fb
    rw [hcancel]; exact mul_one fb
  rwa [hrew] at hmul

/-- **Archimedean Value Group of a Non-Valuative 1-Element Extension**: if `b > 0` has Archimedean
value outside `v(A)`, then every nonzero element of `Substructure.closure anPowerBotLang (A ∪ {b})`
is Archimedean-equivalent to `a₁ * b^q` for some `a₁ ∈ A` (`a₁ > 0`) and `q : ℚ`. -/
theorem valuation_property_of_not_archEq (A : anPowerBotLang.Substructure N) {b : N}
    (hb_pos : mLt (mConst 0) b) (hb_val : ∀ a ∈ A, a ≠ mConst 0 → ¬ AnBotArchEq b a)
    {x : N} (hx_mem : x ∈ Substructure.closure anPowerBotLang ((A : Set N) ∪ {b}))
    (hx_ne : x ≠ mConst 0) :
    ∃ (a₁ : A) (q : ℚ), mLt (mConst 0) a₁.val ∧ AnBotArchEq x (mMul a₁.val (mPow q b)) := by
  let _ : LinearOrder N := anPowerBotLinearOrder N
  let _ : Field N := anPowerBotField N
  have _ : IsOrderedAddMonoid N := anPowerBotIsOrderedAddMonoid N
  have _ : IsStrictOrderedRing N := anPowerBotIsStrictOrderedRing N
  obtain ⟨n, t, u, rfl⟩ := (mem_closure_insert_iff_exists_term A b x).mp hx_mem
  change evalTerm t (Subtype.val ∘ u) b ≠ 0 at hx_ne
  rcases lt_or_gt_of_ne hx_ne with hneg | hpos
  · have hpos' : mLt (mConst 0) (evalTerm (anBotNegTerm t) (Subtype.val ∘ u) b) := by
      rw [evalTerm_neg]; change (0 : N) < -evalTerm t (Subtype.val ∘ u) b; linarith
    obtain ⟨a₁, q, ha₁, heq⟩ := valuation_property_piece1 A hb_pos hb_val (anBotNegTerm t) u hpos'
    rw [evalTerm_neg] at heq
    exact ⟨a₁, q, ha₁, anBotArchEq_trans (anBotArchEq_symm (anBotArchEq_neg _)) heq⟩
  · exact valuation_property_piece1 A hb_pos hb_val t u hpos

end ValuationProperty

end Real

end
