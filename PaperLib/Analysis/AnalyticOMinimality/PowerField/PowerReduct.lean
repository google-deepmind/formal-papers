module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.ValuationProp
public import PaperLib.ModelTheory.Algebra.ModelCompleteness

/-!
# Models of `powerFunctionFamily K` and Induced `restrictedPowerFamily K` Reducts

Develops power-function symbols `powFun K r` and their algebraic, order, and valuation identities
in models of `realExpansionTheory (powerFunctionFamily K)`, together with the induced
`restrictedPowerFamily K`-structure `resStructureOfPow K M`, syntactic translation proving
o-minimality of the reduct, Pillar 1 lifting of `L_pow`-embeddings to `L_res`-elementary
embeddings, and upgrading `powFun`-preserving `L_res`-embeddings back to `L_pow`-embeddings.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter
open scoped Topology

/-! ### 1. Power Function Symbols and Transferred Identities -/

/-- The unary function symbol for `x ↦ x ^ (r : ℝ)` in
`realExpansion (powerFunctionFamily K)`. -/
noncomputable def powFunSym (K : Subfield ℝ) (r : K) :
    (realExpansion (powerFunctionFamily K)).Functions 1 :=
  RealExpansionFunc.familySym (powerUnaryFun r.val)
      (powerUnaryFun_mem_powerFunctionFamily r.property)

/-- The unary function symbol for the restricted power `x ^ (r : ℝ)` on `[1/2, 2]` in
`realExpansion (restrictedPowerFamily K)`. -/
noncomputable def resPowFunSym (K : Subfield ℝ) (r : K) :
    (realExpansion (restrictedPowerFamily K)).Functions 1 :=
  RealExpansionFunc.familySym (restrictedPowerUnaryFun r.val) ⟨r.val, r.property, rfl⟩

/-- Interpretation of the power symbol `r : K` in a
`(realExpansion (powerFunctionFamily K))`-structure. -/
noncomputable def powFun (K : Subfield ℝ) {M : Type*}
    [(realExpansion (powerFunctionFamily K)).Structure M] (r : K) (x : M) : M :=
  Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M) (powFunSym K r) ![x]

/-- Interpretation of the restricted power symbol `r : K` in a
`(realExpansion (restrictedPowerFamily K))`-structure. -/
noncomputable def resPowFun (K : Subfield ℝ) {M : Type*}
    [(realExpansion (restrictedPowerFamily K)).Structure M] (r : K) (x : M) : M :=
  Structure.funMap (L := realExpansion (restrictedPowerFamily K)) (M := M) (resPowFunSym K r) ![x]

/-- Term applying `powFunSym K r` to a term `t`. -/
noncomputable def powTerm (K : Subfield ℝ) {k : ℕ} (r : K)
    (t : (realExpansion (powerFunctionFamily K)).Term (Fin k)) :
    (realExpansion (powerFunctionFamily K)).Term (Fin k) :=
  Term.func (powFunSym K r) ![t]

@[simp] lemma powFun_real (K : Subfield ℝ) (r : K) (x : ℝ) :
    powFun K r x = if 0 < x then x ^ (r : ℝ) else 0 := rfl

@[simp] lemma resPowFun_real (K : Subfield ℝ) (r : K) (x : ℝ) :
    resPowFun K r x = if (1 / 2 : ℝ) ≤ x ∧ x ≤ 2 then x ^ (r : ℝ) else 0 := rfl

@[simp] lemma realize_powTerm {K : Subfield ℝ} {M : Type*}
    [(realExpansion (powerFunctionFamily K)).Structure M] {k : ℕ}
    (v : Fin k → M) (r : K) (t : (realExpansion (powerFunctionFamily K)).Term (Fin k)) :
    (powTerm K r t).realize v = powFun K r (t.realize v) := by
  change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M)
    (powFunSym K r) (fun i : Fin 1 ↦ (![t] i).realize v) = _
  have harg : (fun i : Fin 1 ↦ (![t] i).realize v) = ![t.realize v] := by
    funext i; fin_cases i; rfl
  rw [harg]
  rfl

section PowIdentities

variable {K : Subfield ℝ} {M : Type*}
  [Field M] [LinearOrder M] [IsStrictOrderedRing M]
  [(realExpansion (powerFunctionFamily K)).Structure M]
  [CompatibleRealExpansion (powerFunctionFamily K) M]
  [hM : M ⊨ realExpansionTheory (powerFunctionFamily K)]

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M]
  [CompatibleRealExpansion (powerFunctionFamily K) M] in
/-- Helper: transfer a universally quantified 1-variable `Fin 1`-formula from `ℝ` to `M`. -/
private lemma realize_forall₁_of_real
    (φ : (realExpansion (powerFunctionFamily K)).Formula (Fin 1))
    (hR : ∀ x : ℝ, φ.Realize ![x]) (x : M) : φ.Realize ![x] := by
  let σ : (realExpansion (powerFunctionFamily K)).Sentence := (reAllLast φ).relabel Fin.elim0
  have hσR : ℝ ⊨ σ := by
    have _ : CompatibleRealExpansion (powerFunctionFamily K) ℝ := compatibleRealExpansion_real _
    have _ : ℝ ⊨ realExpansionTheory (powerFunctionFamily K) :=
      models_realExpansionTheory_real _
    rw [Sentence.Realize, Formula.realize_relabel, realize_reAllLast]
    intro a
    convert hR a using 1
    funext i; fin_cases i; rfl
  have hσM : M ⊨ σ := realize_sentence_of_real σ hσR
  rw [Sentence.Realize, Formula.realize_relabel, realize_reAllLast] at hσM
  convert hσM x using 1
  funext i; fin_cases i; rfl

omit [Field M] [LinearOrder M] [IsStrictOrderedRing M]
  [CompatibleRealExpansion (powerFunctionFamily K) M] in
/-- Helper: transfer a universally quantified 2-variable `Fin 2`-formula from `ℝ` to `M`. -/
private lemma realize_forall₂_of_real
    (φ : (realExpansion (powerFunctionFamily K)).Formula (Fin 2))
    (hR : ∀ x y : ℝ, φ.Realize ![x, y]) (x y : M) : φ.Realize ![x, y] := by
  let σ : (realExpansion (powerFunctionFamily K)).Sentence :=
    (reAllLast (reAllLast φ)).relabel Fin.elim0
  have hσR : ℝ ⊨ σ := by
    have _ : CompatibleRealExpansion (powerFunctionFamily K) ℝ := compatibleRealExpansion_real _
    have _ : ℝ ⊨ realExpansionTheory (powerFunctionFamily K) :=
      models_realExpansionTheory_real _
    rw [Sentence.Realize, Formula.realize_relabel, realize_reAllLast]
    intro a
    rw [realize_reAllLast]
    intro b
    convert hR a b using 1
    funext i; fin_cases i <;> rfl
  have hσM : M ⊨ σ := realize_sentence_of_real σ hσR
  rw [Sentence.Realize, Formula.realize_relabel, realize_reAllLast] at hσM
  have h1 := hσM x
  rw [realize_reAllLast] at h1
  convert h1 y using 1
  funext i; fin_cases i <;> rfl

lemma powFun_eq_zero_of_le_zero (r : K) {x : M} (hx : x ≤ 0) : powFun K r x = 0 := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 1) :=
    reLe F (Term.var 0) (reConst F 0) ⟹ Term.equal (powTerm K r (Term.var 0)) (reConst F 0)
  have h1 := realize_forall₁_of_real (K := K) (M := M) φ (fun a ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLe, realize_powTerm,
      realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero, powFun_real]
    intro ha; simp [not_lt_of_ge ha]) x
  simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLe, realize_powTerm,
    realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero] at h1
  exact h1 hx

lemma powFun_pos_of_pos (r : K) {x : M} (hx : 0 < x) : 0 < powFun K r x := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 1) :=
    reLt F (reConst F 0) (Term.var 0) ⟹ reLt F (reConst F 0) (powTerm K r (Term.var 0))
  have h1 := realize_forall₁_of_real (K := K) (M := M) φ (fun a ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, realize_reLt, realize_powTerm, realize_reConst,
      Term.realize_var, Matrix.cons_val_zero, map_zero, powFun_real]
    intro ha; simp only [ha, ↓reduceIte]; exact Real.rpow_pos_of_pos ha r.val) x
  simp only [φ, F, Formula.realize_imp, realize_reLt, realize_powTerm, realize_reConst,
    Term.realize_var, Matrix.cons_val_zero, map_zero] at h1
  exact h1 hx

lemma powFun_one_arg (r : K) : powFun K r (1 : M) = 1 := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 1) :=
    Term.equal (Term.var 0) (reConst F 1) ⟹ Term.equal (powTerm K r (Term.var 0)) (reConst F 1)
  have h1 := realize_forall₁_of_real (K := K) (M := M) φ (fun a ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_powTerm, realize_reConst,
      Term.realize_var, Matrix.cons_val_zero, map_one, powFun_real]
    rintro rfl; simp) (1 : M)
  simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_powTerm, realize_reConst,
    Term.realize_var, Matrix.cons_val_zero, map_one] at h1
  exact h1 trivial

lemma powFun_mul_arg (r : K) {x y : M} (hx : 0 < x) (hy : 0 < y) :
    powFun K r (x * y) = powFun K r x * powFun K r y := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 2) :=
    (reLt F (reConst F 0) (Term.var 0) ⊓ reLt F (reConst F 0) (Term.var 1)) ⟹
      Term.equal (powTerm K r (reMul F (Term.var 0) (Term.var 1)))
        (reMul F (powTerm K r (Term.var 0)) (powTerm K r (Term.var 1)))
  have h1 := realize_forall₂_of_real (K := K) (M := M) φ (fun a b ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_reLt,
      realize_powTerm, realize_reMul, realize_reConst, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_zero, powFun_real]
    rintro ⟨ha, hb⟩
    simp only [ha, hb, mul_pos ha hb, ↓reduceIte]
    exact Real.mul_rpow ha.le hb.le) x y
  simp only [φ, F, Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_reLt,
    realize_powTerm, realize_reMul, realize_reConst, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_zero] at h1
  exact h1 ⟨hx, hy⟩

lemma powFun_inv_arg (r : K) {x : M} (hx : 0 < x) :
    powFun K r x⁻¹ = (powFun K r x)⁻¹ := by
  have hmul := powFun_mul_arg (K := K) r hx (inv_pos.mpr hx)
  rw [mul_inv_cancel₀ hx.ne', powFun_one_arg] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

lemma powFun_div_arg (r : K) {x y : M} (hx : 0 < x) (hy : 0 < y) :
    powFun K r (x / y) = powFun K r x / powFun K r y := by
  rw [div_eq_mul_inv, powFun_mul_arg r hx (inv_pos.mpr hy), powFun_inv_arg r hy, ← div_eq_mul_inv]

lemma powFun_pow_arg (r : K) {x : M} (hx : 0 < x) (n : ℕ) :
    powFun K r (x ^ n) = (powFun K r x) ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using powFun_one_arg (K := K) (M := M) r
  | succ k ih =>
    rw [pow_succ, pow_succ, powFun_mul_arg r (pow_pos hx k) hx, ih]

lemma powFun_zpow_arg (r : K) {x : M} (hx : 0 < x) (m : ℤ) :
    powFun K r (x ^ m) = (powFun K r x) ^ m := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using powFun_pow_arg r hx n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [powFun_inv_arg r (pow_pos hx (n + 1)), powFun_pow_arg r hx (n + 1)]

lemma powFun_zero_exp {x : M} (hx : 0 < x) : powFun K 0 x = 1 := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 1) :=
    reLt F (reConst F 0) (Term.var 0) ⟹ Term.equal (powTerm K 0 (Term.var 0)) (reConst F 1)
  have h1 := realize_forall₁_of_real (K := K) (M := M) φ (fun a ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLt, realize_powTerm,
      realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero, map_one, powFun_real]
    intro ha; simp only [ha, ↓reduceIte]; exact Real.rpow_zero a) x
  simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLt, realize_powTerm,
    realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero, map_one] at h1
  exact h1 hx

lemma powFun_one_exp {x : M} (hx : 0 < x) : powFun K 1 x = x := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 1) :=
    reLt F (reConst F 0) (Term.var 0) ⟹ Term.equal (powTerm K 1 (Term.var 0)) (Term.var 0)
  have h1 := realize_forall₁_of_real (K := K) (M := M) φ (fun a ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLt, realize_powTerm,
      realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero, powFun_real]
    intro ha; simp only [ha, ↓reduceIte]; exact Real.rpow_one a) x
  simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLt, realize_powTerm,
    realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero] at h1
  exact h1 hx

lemma powFun_add_exp (r s : K) {x : M} (hx : 0 < x) :
    powFun K (r + s) x = powFun K r x * powFun K s x := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 1) :=
    reLt F (reConst F 0) (Term.var 0) ⟹
      Term.equal (powTerm K (r + s) (Term.var 0))
        (reMul F (powTerm K r (Term.var 0)) (powTerm K s (Term.var 0)))
  have h1 := realize_forall₁_of_real (K := K) (M := M) φ (fun a ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLt, realize_powTerm,
      realize_reMul, realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero,
      powFun_real]
    intro ha; simp only [ha, ↓reduceIte]; exact Real.rpow_add ha r.val s.val) x
  simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLt, realize_powTerm,
    realize_reMul, realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero] at h1
  exact h1 hx

lemma powFun_neg_exp (r : K) {x : M} (hx : 0 < x) :
    powFun K (-r) x = (powFun K r x)⁻¹ := by
  have hadd := powFun_add_exp (K := K) r (-r) hx
  rw [add_neg_cancel, powFun_zero_exp hx] at hadd
  exact eq_inv_of_mul_eq_one_right hadd.symm

lemma powFun_sub_exp (r s : K) {x : M} (hx : 0 < x) :
    powFun K (r - s) x = powFun K r x / powFun K s x := by
  rw [sub_eq_add_neg, powFun_add_exp r (-s) hx, powFun_neg_exp s hx, ← div_eq_mul_inv]

lemma powFun_mul_exp (r s : K) {x : M} (hx : 0 < x) :
    powFun K (r * s) x = powFun K s (powFun K r x) := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 1) :=
    reLt F (reConst F 0) (Term.var 0) ⟹
      Term.equal (powTerm K (r * s) (Term.var 0)) (powTerm K s (powTerm K r (Term.var 0)))
  have h1 := realize_forall₁_of_real (K := K) (M := M) φ (fun a ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLt, realize_powTerm,
      realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero, powFun_real]
    intro ha
    simp only [ha, Real.rpow_pos_of_pos ha r.val, ↓reduceIte]
    exact Real.rpow_mul ha.le r.val s.val) x
  simp only [φ, F, Formula.realize_imp, Formula.realize_equal, realize_reLt, realize_powTerm,
    realize_reConst, Term.realize_var, Matrix.cons_val_zero, map_zero] at h1
  exact h1 hx

lemma powFun_natCast_exp (n : ℕ) {x : M} (hx : 0 < x) : powFun K (n : K) x = x ^ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero, pow_zero] using powFun_zero_exp (K := K) hx
  | succ k ih =>
    rw [Nat.cast_succ, powFun_add_exp (k : K) 1 hx, ih, powFun_one_exp hx, pow_succ]

lemma powFun_intCast_exp (m : ℤ) {x : M} (hx : 0 < x) : powFun K (m : K) x = x ^ m := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using
      powFun_natCast_exp (K := K) n hx
  | negSucc n =>
    simp only [Int.cast_negSucc, zpow_negSucc]
    rw [powFun_neg_exp ((n + 1 : ℕ) : K) hx, powFun_natCast_exp (n + 1) hx]

lemma powFun_realEmbed (r : K) {t : ℝ} (ht : 0 < t) :
    powFun K r (realEmbed (powerFunctionFamily K) M t) =
      realEmbed (powerFunctionFamily K) M (t ^ (r : ℝ)) := by
  let F := powerFunctionFamily K
  let σ : (realExpansion F).Sentence :=
    Term.equal (powTerm K r (reConst F t)) (reConst F (t ^ (r : ℝ))) |>.relabel Fin.elim0
  have hσR : ℝ ⊨ σ := by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [σ, F, Sentence.Realize, Formula.realize_relabel, Formula.realize_equal,
      realize_powTerm, realize_reConst, realEmbed_real, powFun_real, ht, ↓reduceIte]
  have hσM : M ⊨ σ := realize_sentence_of_real σ hσR
  simpa only [σ, F, Sentence.Realize, Formula.realize_relabel, Formula.realize_equal,
    realize_powTerm, realize_reConst] using hσM

lemma powFun_strictMono_of_pos {r : K} (hr : (0 : ℝ) < r) {x y : M}
    (hx : 0 < x) (hxy : x < y) : powFun K r x < powFun K r y := by
  let F := powerFunctionFamily K
  let φ : (realExpansion F).Formula (Fin 2) :=
    (reLt F (reConst F 0) (Term.var 0) ⊓ reLt F (Term.var 0) (Term.var 1)) ⟹
      reLt F (powTerm K r (Term.var 0)) (powTerm K r (Term.var 1))
  have h1 := realize_forall₂_of_real (K := K) (M := M) φ (fun a b ↦ by
    have _ : CompatibleRealExpansion F ℝ := compatibleRealExpansion_real F
    have _ : ℝ ⊨ realExpansionTheory F := models_realExpansionTheory_real F
    simp only [φ, F, Formula.realize_imp, Formula.realize_inf, realize_reLt, realize_powTerm,
      realize_reConst, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      powFun_real]
    rintro ⟨ha, hab⟩
    simp only [ha, ha.trans hab, ↓reduceIte]
    exact Real.rpow_lt_rpow ha.le hab hr) x y
  simp only [φ, F, Formula.realize_imp, Formula.realize_inf, realize_reLt, realize_powTerm,
    realize_reConst, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero] at h1
  exact h1 ⟨hx, hxy⟩

lemma powFun_strictAnti_of_neg {r : K} (hr : (r : ℝ) < 0) {x y : M}
    (hx : 0 < x) (hxy : x < y) : powFun K r y < powFun K r x := by
  have hneg : (0 : ℝ) < (-r : K) := neg_pos.mpr hr
  have hlt := powFun_strictMono_of_pos (K := K) hneg hx hxy
  rw [powFun_neg_exp r hx, powFun_neg_exp r (hx.trans hxy)] at hlt
  exact (inv_lt_inv₀ (powFun_pos_of_pos r hx) (powFun_pos_of_pos r (hx.trans hxy))).mp hlt

lemma powFun_lt_iff_of_pos {r : K} (hr : (0 : ℝ) < r) {x y : M} (hx : 0 < x) (hy : 0 < y) :
    powFun K r x < powFun K r y ↔ x < y := by
  refine ⟨fun hlt ↦ ?_, powFun_strictMono_of_pos hr hx⟩
  rcases lt_trichotomy x y with h1 | rfl | h2
  · exact h1
  · exact (lt_irrefl _ hlt).elim
  · exact ((powFun_strictMono_of_pos hr hy h2).asymm hlt).elim

lemma powFun_lt_iff_of_neg {r : K} (hr : (r : ℝ) < 0) {x y : M} (hx : 0 < x) (hy : 0 < y) :
    powFun K r x < powFun K r y ↔ y < x := by
  refine ⟨fun hlt ↦ ?_, powFun_strictAnti_of_neg hr hy⟩
  rcases lt_trichotomy y x with h1 | rfl | h2
  · exact h1
  · exact (lt_irrefl _ hlt).elim
  · exact ((powFun_strictAnti_of_neg hr hx h2).asymm hlt).elim

lemma powFun_isPosUnitVal (r : K) {x : M} (hx : isPosUnitVal x) :
    isPosUnitVal (powFun K r x) := by
  rcases hx with ⟨n, hn, hlo, hhi⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnM : (0 : M) < (n : M) := Nat.cast_pos.mpr hn
  have hinvM : (0 : M) < (n : M)⁻¹ := inv_pos.mpr hnM
  have heq_n :
      powFun K r (n : M) = realEmbed (powerFunctionFamily K) M ((n : ℝ) ^ (r : ℝ)) := by
    rw [← map_natCast (realEmbed (powerFunctionFamily K) M) n, powFun_realEmbed r hnR]
  have heq_inv :
      powFun K r (n : M)⁻¹ =
        realEmbed (powerFunctionFamily K) M (((n : ℝ)⁻¹) ^ (r : ℝ)) := by
    rw [← map_natCast (realEmbed (powerFunctionFamily K) M) n, ← map_inv₀,
      powFun_realEmbed r (inv_pos.mpr hnR)]
  rcases lt_trichotomy (r : ℝ) 0 with hneg | hzero | hpos
  · have hle1 : powFun K r (n : M) ≤ powFun K r x := by
      rcases hhi.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (powFun_strictAnti_of_neg hneg (hinvM.trans_le hlo) hlt).le
    have hle2 : powFun K r x ≤ powFun K r (n : M)⁻¹ := by
      rcases hlo.eq_or_lt with h1 | hlt
      · rw [h1]
      · exact (powFun_strictAnti_of_neg hneg hinvM hlt).le
    rw [heq_n] at hle1; rw [heq_inv] at hle2
    exact isPosUnitVal_of_le_of_le
      (isPosUnitVal_realEmbed (Real.rpow_pos_of_pos hnR r.val))
      (isPosUnitVal_realEmbed (Real.rpow_pos_of_pos (inv_pos.mpr hnR) r.val)) hle1 hle2
  · have hr0 : r = 0 := Subtype.ext hzero
    rw [hr0, powFun_zero_exp (hinvM.trans_le hlo)]
    exact isPosUnitVal_one
  · have hle1 : powFun K r (n : M)⁻¹ ≤ powFun K r x := by
      rcases hlo.eq_or_lt with h1 | hlt
      · rw [h1]
      · exact (powFun_strictMono_of_pos hpos hinvM hlt).le
    have hle2 : powFun K r x ≤ powFun K r (n : M) := by
      rcases hhi.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (powFun_strictMono_of_pos hpos (hinvM.trans_le hlo) hlt).le
    rw [heq_inv] at hle1; rw [heq_n] at hle2
    exact isPosUnitVal_of_le_of_le
      (isPosUnitVal_realEmbed (Real.rpow_pos_of_pos (inv_pos.mpr hnR) r.val))
      (isPosUnitVal_realEmbed (Real.rpow_pos_of_pos hnR r.val)) hle1 hle2

end PowIdentities

/-! ### 2. Induced `restrictedPowerFamily K` Reduct and Pillar 1 Lift -/

lemma restrictedPowerUnaryFun_injective : Function.Injective restrictedPowerUnaryFun := by
  intro r₁ r₂ heq
  have h2 := congrFun heq ![2]
  simp only [restrictedPowerUnaryFun_apply, Matrix.cons_val_zero,
    show (1 / 2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 by norm_num, and_self, ↓reduceIte] at h2
  exact Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) |>.mp h2

/-- Induced `(realExpansion (restrictedPowerFamily K)).Structure M` on a model of
`powerFunctionFamily K` by truncating `powFun K r` to `[1/2, 2]`. Defined as a `def` (not a
global `instance`) to avoid diamonds with `instStructureRealExpansion` on `ℝ`. -/
@[instance_reducible]
noncomputable def resStructureOfPow (K : Subfield ℝ) (M : Type*)
    [Field M] [LinearOrder M]
    [(realExpansion (powerFunctionFamily K)).Structure M] :
    (realExpansion (restrictedPowerFamily K)).Structure M where
  funMap {n} f x := match n, f with
    | _, .constSym r =>
        Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M)
          (.constSym r) finZeroElim
    | _, .addSym =>
        Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M) .addSym x
    | _, .mulSym =>
        Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M) .mulSym x
    | 1, .familySym _ hg =>
        if (1 / 2 : M) ≤ x 0 ∧ x 0 ≤ 2 then
          powFun K ⟨Classical.choose hg, (Classical.choose_spec hg).1⟩ (x 0)
        else 0
  RelMap {n} r x := match n, r with
    | _, .leSym =>
        Structure.RelMap (L := realExpansion (powerFunctionFamily K)) (M := M) .leSym x

lemma resPowFun_resStructureOfPow {K : Subfield ℝ} {M : Type*}
    [Field M] [LinearOrder M]
    [(realExpansion (powerFunctionFamily K)).Structure M] (r : K) (x : M) :
    @resPowFun K M (resStructureOfPow K M) r x =
      if (1 / 2 : M) ≤ x ∧ x ≤ 2 then powFun K r x else 0 := by
  have hmem : restrictedPowerUnaryFun r.val ∈ restrictedPowerFamily K 1 := ⟨r.val, r.property, rfl⟩
  change (if (1 / 2 : M) ≤ x ∧ x ≤ 2 then
      powFun K ⟨Classical.choose hmem, (Classical.choose_spec hmem).1⟩ x
    else 0) = _
  have hr : Classical.choose hmem = r.val :=
    restrictedPowerUnaryFun_injective (Classical.choose_spec hmem).2.symm
  have hsub : (⟨Classical.choose hmem, (Classical.choose_spec hmem).1⟩ : K) = r :=
    Subtype.ext hr
  rw [hsub]

lemma resStructureOfPow_real (K : Subfield ℝ) :
    resStructureOfPow K ℝ = instStructureRealExpansion (restrictedPowerFamily K) := by
  ext n f x
  · cases f with
    | constSym r => rfl
    | addSym => rfl
    | mulSym => rfl
    | familySym g hg =>
      rcases n with _ | _ | n
      · exact hg.elim
      · change (if (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 then
            powFun K ⟨Classical.choose hg, (Classical.choose_spec hg).1⟩ (x 0) else 0) = g x
        have hg_eq : g = restrictedPowerUnaryFun (Classical.choose hg) :=
          (Classical.choose_spec hg).2
        conv_rhs => rw [hg_eq]
        rw [restrictedPowerUnaryFun_apply, powFun_real]
        split_ifs with h1 h2
        · rfl
        · exfalso; linarith
        · rfl
      · exact hg.elim
  · cases f; rfl

lemma compatibleRealExpansion_resStructureOfPow {K : Subfield ℝ} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [hC : CompatibleRealExpansion (powerFunctionFamily K) M] :
    @CompatibleRealExpansion (restrictedPowerFamily K) M _ _ _ (resStructureOfPow K M) := by
  let _ := resStructureOfPow K M
  exact ⟨hC.funMap_const_zero, hC.funMap_const_one, hC.funMap_add, hC.funMap_mul, hC.relMap_le⟩

private lemma realize_liftAt_skip_penultimate {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) (v : α → M)
    (xs : Fin n → M) (y u : M) :
    (φ.liftAt 1 n).Realize v (Fin.snoc (Fin.snoc xs y) u) ↔ φ.Realize v (Fin.snoc xs u) := by
  rw [BoundedFormula.realize_liftAt_one (Nat.le_succ n)]
  refine iff_of_eq (congrArg (φ.Realize v) (funext fun i ↦ ?_))
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, j.is_lt]

private lemma realize_liftAt_two_skip {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) (v : α → M)
    (xs : Fin n → M) (y u₀ u₁ : M) :
    (φ.liftAt 2 n).Realize v (Fin.snoc (Fin.snoc (Fin.snoc xs y) u₀) u₁) ↔
      φ.Realize v (Fin.snoc xs u₁) := by
  rw [BoundedFormula.realize_liftAt (Nat.le_succ n)]
  refine iff_of_eq (congrArg (φ.Realize v) (funext fun i ↦ ?_))
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Function.comp_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte, Fin.snoc_last]
    have hlast : Fin.addNat (Fin.last n) 2 = Fin.last (n + 2) := Fin.ext rfl
    rw [hlast, Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.val_castSucc, j.is_lt, ↓reduceIte, Fin.snoc_castSucc]
    have hcast : Fin.castAdd 2 j.castSucc = ((j.castSucc).castSucc).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Graph formula in `realExpansion (powerFunctionFamily K)` for a term in
`realExpansion (restrictedPowerFamily K)`, with last bound variable representing the output. -/
noncomputable def resTermGraph (K : Subfield ℝ) {α : Type*} {n : ℕ} :
    (realExpansion (restrictedPowerFamily K)).Term (α ⊕ Fin n) →
      (realExpansion (powerFunctionFamily K)).BoundedFormula α (n + 1)
  | .var a =>
      BoundedFormula.equal (Term.var (Sum.inr (Fin.last n))) (Term.var (Sum.map id Fin.castSucc a))
  | .func (.constSym r) _ =>
      BoundedFormula.equal (Term.var (Sum.inr (Fin.last n)))
        (Term.func (RealExpansionFunc.constSym r) finZeroElim)
  | .func .addSym ts =>
      let φ₀ := (resTermGraph K (ts 0)).liftAt 1 n |>.liftAt 1 (n + 2)
      let φ₁ := (resTermGraph K (ts 1)).liftAt 2 n
      let yT : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 3)) :=
        Term.var (Sum.inr ((Fin.last n).castSucc).castSucc)
      let u0T : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 3)) :=
        Term.var (Sum.inr (Fin.last (n + 1)).castSucc)
      let u1T : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 3)) :=
        Term.var (Sum.inr (Fin.last (n + 2)))
      let heq := BoundedFormula.equal yT (Term.func RealExpansionFunc.addSym ![u0T, u1T])
      ((φ₀ ⊓ φ₁) ⊓ heq).ex.ex
  | .func .mulSym ts =>
      let φ₀ := (resTermGraph K (ts 0)).liftAt 1 n |>.liftAt 1 (n + 2)
      let φ₁ := (resTermGraph K (ts 1)).liftAt 2 n
      let yT : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 3)) :=
        Term.var (Sum.inr ((Fin.last n).castSucc).castSucc)
      let u0T : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 3)) :=
        Term.var (Sum.inr (Fin.last (n + 1)).castSucc)
      let u1T : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 3)) :=
        Term.var (Sum.inr (Fin.last (n + 2)))
      let heq := BoundedFormula.equal yT (Term.func RealExpansionFunc.mulSym ![u0T, u1T])
      ((φ₀ ⊓ φ₁) ⊓ heq).ex.ex
  | .func (@RealExpansionFunc.familySym _ k f hg) ts =>
      match k, f, hg, ts with
      | 0, _, hg, _ => hg.elim
      | 1, _, hg, ts =>
          let r : K := ⟨Classical.choose hg, (Classical.choose_spec hg).1⟩
          let φ₀ := (resTermGraph K (ts 0)).liftAt 1 n
          let yT : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
            Term.var (Sum.inr (Fin.last n).castSucc)
          let uT : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
            Term.var (Sum.inr (Fin.last (n + 1)))
          let cHalf : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
            Term.func (RealExpansionFunc.constSym (1 / 2 : ℝ)) finZeroElim
          let cTwo : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
            Term.func (RealExpansionFunc.constSym (2 : ℝ)) finZeroElim
          let cZero : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
            Term.func (RealExpansionFunc.constSym (0 : ℝ)) finZeroElim
          let inI := BoundedFormula.rel RealExpansionRel.leSym ![cHalf, uT] ⊓
            BoundedFormula.rel RealExpansionRel.leSym ![uT, cTwo]
          let eqPow := BoundedFormula.equal yT (Term.func (powFunSym K r) ![uT])
          let eqZero := BoundedFormula.equal yT cZero
          (φ₀ ⊓ ((inI ⊓ eqPow) ⊔ (∼inI ⊓ eqZero))).ex
      | _ + 2, _, hg, _ => hg.elim

private lemma realize_bfEqual {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (BoundedFormula.equal t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  Iff.rfl

private lemma realize_resTermGraph {K : Subfield ℝ} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [CompatibleRealExpansion (powerFunctionFamily K) M]
    [M ⊨ realExpansionTheory (powerFunctionFamily K)]
    {α : Type*} {n : ℕ} (t : (realExpansion (restrictedPowerFamily K)).Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (y : M) :
    (resTermGraph K t).Realize v (Fin.snoc xs y) ↔
      y = @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) t := by
  induction t generalizing y with
  | var a =>
    cases a with
    | inl a => simp [resTermGraph, realize_bfEqual]
    | inr i => simp [resTermGraph, realize_bfEqual]
  | @func k f ts ih =>
    cases f with
    | constSym r =>
      simp only [resTermGraph, realize_bfEqual, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
      change (y = Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M)
          (.constSym r) _) ↔
        (y = Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M)
          (.constSym r) _)
      refine iff_of_eq (congrArg (y = ·) (congrArg _ (Subsingleton.elim _ _)))
    | addSym =>
      simp only [resTermGraph, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc,
        realize_liftAt_skip_penultimate, realize_liftAt_two_skip, realize_bfEqual,
        Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, ih]
      have hadd : ∀ u₀ u₁ : M,
          (Term.func (L := realExpansion (powerFunctionFamily K))
            (RealExpansionFunc.addSym (F := powerFunctionFamily K))
            ![Term.var (Sum.inr (Fin.last (n + 1)).castSucc),
              Term.var (Sum.inr (Fin.last (n + 2)))]).realize
            (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs y) u₀) u₁)) = u₀ + u₁ := by
        intro u₀ u₁
        change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M)
          .addSym _ = _
        have harg : (fun i : Fin 2 ↦
            (![Term.var (L := realExpansion (powerFunctionFamily K))
                (Sum.inr (Fin.last (n + 1)).castSucc),
               Term.var (L := realExpansion (powerFunctionFamily K))
                (Sum.inr (Fin.last (n + 2)))] i).realize
              (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs y) u₀) u₁))) = ![u₀, u₁] := by
          funext i; fin_cases i <;> simp
        rw [harg, CompatibleRealExpansion.funMap_add]; rfl
      have hrhs : @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs)
          (Term.func RealExpansionFunc.addSym ts) =
          @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 0) +
          @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 1) := by
        change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M) .addSym
          (fun i : Fin 2 ↦ @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts i)) = _
        rw [CompatibleRealExpansion.funMap_add]
      simp only [hadd, hrhs]
      exact ⟨fun ⟨u₀, u₁, ⟨h0, h1⟩, hy⟩ ↦ by rw [h0, h1] at hy; exact hy,
        fun hy ↦ ⟨_, _, ⟨rfl, rfl⟩, hy⟩⟩
    | mulSym =>
      simp only [resTermGraph, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc,
        realize_liftAt_skip_penultimate, realize_liftAt_two_skip, realize_bfEqual,
        Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, ih]
      have hmul : ∀ u₀ u₁ : M,
          (Term.func (L := realExpansion (powerFunctionFamily K))
            (RealExpansionFunc.mulSym (F := powerFunctionFamily K))
            ![Term.var (Sum.inr (Fin.last (n + 1)).castSucc),
              Term.var (Sum.inr (Fin.last (n + 2)))]).realize
            (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs y) u₀) u₁)) = u₀ * u₁ := by
        intro u₀ u₁
        change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M)
          .mulSym _ = _
        have harg : (fun i : Fin 2 ↦
            (![Term.var (L := realExpansion (powerFunctionFamily K))
                (Sum.inr (Fin.last (n + 1)).castSucc),
               Term.var (L := realExpansion (powerFunctionFamily K))
                (Sum.inr (Fin.last (n + 2)))] i).realize
              (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs y) u₀) u₁))) = ![u₀, u₁] := by
          funext i; fin_cases i <;> simp
        rw [harg, CompatibleRealExpansion.funMap_mul]; rfl
      have hrhs : @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs)
          (Term.func RealExpansionFunc.mulSym ts) =
          @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 0) *
          @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 1) := by
        change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M) .mulSym
          (fun i : Fin 2 ↦ @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts i)) = _
        rw [CompatibleRealExpansion.funMap_mul]
      simp only [hmul, hrhs]
      exact ⟨fun ⟨u₀, u₁, ⟨h0, h1⟩, hy⟩ ↦ by rw [h0, h1] at hy; exact hy,
        fun hy ↦ ⟨_, _, ⟨rfl, rfl⟩, hy⟩⟩
    | familySym g hg =>
      rcases k with _ | _ | k
      · exact hg.elim
      · simp only [resTermGraph, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
          BoundedFormula.realize_sup, BoundedFormula.realize_not,
          realize_liftAt_skip_penultimate, realize_bfEqual,
          Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, ih]
        have hconst : ∀ (c : ℝ) (u : M),
            (Term.func (L := realExpansion (powerFunctionFamily K))
              (RealExpansionFunc.constSym (F := powerFunctionFamily K) c)
              finZeroElim).realize (Sum.elim v (Fin.snoc (Fin.snoc xs y) u)) =
              realEmbed (powerFunctionFamily K) M c := fun c u ↦ by
          change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M)
            (.constSym c) _ = _
          exact congrArg _ (Subsingleton.elim _ _)
        have hle_half : ∀ u : M,
            (BoundedFormula.rel (L := realExpansion (powerFunctionFamily K))
              RealExpansionRel.leSym
              ![Term.func (L := realExpansion (powerFunctionFamily K))
                  (RealExpansionFunc.constSym (1 / 2 : ℝ)) finZeroElim,
                Term.var (Sum.inr (Fin.last (n + 1)))]).Realize v
              (Fin.snoc (Fin.snoc xs y) u) ↔ (1 / 2 : M) ≤ u := fun u ↦ by
          change Structure.RelMap (L := realExpansion (powerFunctionFamily K)) (M := M)
            RealExpansionRel.leSym _ ↔ _
          have harg : (fun i : Fin 2 ↦
              (![Term.func (L := realExpansion (powerFunctionFamily K))
                  (RealExpansionFunc.constSym (F := powerFunctionFamily K) (1 / 2 : ℝ))
                  finZeroElim,
                 Term.var (Sum.inr (Fin.last (n + 1)))] i).realize
                (Sum.elim v (Fin.snoc (Fin.snoc xs y) u))) = ![1 / 2, u] := by
            funext i; fin_cases i
            · change (Term.func (L := realExpansion (powerFunctionFamily K))
                (RealExpansionFunc.constSym (F := powerFunctionFamily K) (1 / 2 : ℝ))
                finZeroElim).realize _ = _
              rw [hconst]; simp only [map_div₀, map_one, map_ofNat]; rfl
            · simp
          rw [harg, CompatibleRealExpansion.relMap_le]; rfl
        have hle_two : ∀ u : M,
            (BoundedFormula.rel (L := realExpansion (powerFunctionFamily K))
              RealExpansionRel.leSym
              ![Term.var (L := realExpansion (powerFunctionFamily K))
                  (Sum.inr (Fin.last (n + 1))),
                Term.func (L := realExpansion (powerFunctionFamily K))
                  (RealExpansionFunc.constSym (2 : ℝ)) finZeroElim]).Realize v
              (Fin.snoc (Fin.snoc xs y) u) ↔ u ≤ 2 := fun u ↦ by
          change Structure.RelMap (L := realExpansion (powerFunctionFamily K)) (M := M)
            RealExpansionRel.leSym _ ↔ _
          have harg : (fun i : Fin 2 ↦
              (![Term.var (L := realExpansion (powerFunctionFamily K))
                  (Sum.inr (Fin.last (n + 1))),
                 Term.func (L := realExpansion (powerFunctionFamily K))
                  (RealExpansionFunc.constSym (F := powerFunctionFamily K) (2 : ℝ))
                   finZeroElim] i).realize
                (Sum.elim v (Fin.snoc (Fin.snoc xs y) u))) = ![u, 2] := by
            funext i; fin_cases i
            · simp
            · change (Term.func (L := realExpansion (powerFunctionFamily K))
                (RealExpansionFunc.constSym (F := powerFunctionFamily K) (2 : ℝ))
                finZeroElim).realize _ = _
              rw [hconst]; simp only [map_ofNat]; rfl
          rw [harg, CompatibleRealExpansion.relMap_le]; rfl
        have hpow_eval : ∀ u : M,
            (Term.func (L := realExpansion (powerFunctionFamily K))
              (powFunSym K ⟨Classical.choose hg, (Classical.choose_spec hg).1⟩)
              ![Term.var (Sum.inr (Fin.last (n + 1)))]).realize
              (Sum.elim v (Fin.snoc (Fin.snoc xs y) u)) =
              powFun K ⟨Classical.choose hg, (Classical.choose_spec hg).1⟩ u := fun u ↦ by
          change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M)
            (powFunSym K _) _ = _
          have harg : (fun i : Fin 1 ↦
              (![Term.var (L := realExpansion (powerFunctionFamily K))
                  (Sum.inr (Fin.last (n + 1)))] i).realize
                (Sum.elim v (Fin.snoc (Fin.snoc xs y) u))) = ![u] := by
            funext i; fin_cases i
            simp only [Fin.zero_eta, Matrix.cons_val_zero, Term.realize_var, Sum.elim_inr,
              Fin.snoc_last]
          rw [harg]; rfl
        simp only [hle_half, hle_two, hpow_eval, hconst, map_zero]
        have hrhs : @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs)
            (Term.func (RealExpansionFunc.familySym g hg) ts) =
            if (1 / 2 : M) ≤
                @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 0) ∧
                @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 0) ≤ 2 then
              powFun K ⟨Classical.choose hg, (Classical.choose_spec hg).1⟩
                (@Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 0))
            else 0 := rfl
        rw [hrhs]
        constructor
        · rintro ⟨u, hu, ⟨hin, hy⟩ | ⟨hout, hy⟩⟩
          · rw [hu] at hin hy
            simp only [eq_true hin, ↓reduceIte]; exact hy
          · rw [hu] at hout
            simp only [eq_false hout, ↓reduceIte]; exact hy
        · intro hy
          refine ⟨_, rfl, ?_⟩
          by_cases hin : (1 / 2 : M) ≤
              @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 0) ∧
              @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 0) ≤ 2
          · exact Or.inl ⟨hin, by simpa only [eq_true hin, ↓reduceIte] using hy⟩
          · exact Or.inr ⟨hin, by simpa only [eq_false hin, ↓reduceIte] using hy⟩
      · exact hg.elim

/-- Translation of a `(realExpansion (restrictedPowerFamily K))` bounded formula to a
`(realExpansion (powerFunctionFamily K))` bounded formula. -/
noncomputable def resToPowFormula (K : Subfield ℝ) {α : Type*} :
    ∀ {n : ℕ}, (realExpansion (restrictedPowerFamily K)).BoundedFormula α n →
      (realExpansion (powerFunctionFamily K)).BoundedFormula α n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
      let φ₀ := (resTermGraph K t₁).liftAt 1 (n + 1)
      let φ₁ := (resTermGraph K t₂).liftAt 1 n
      let u0T : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
        Term.var (Sum.inr (Fin.last n).castSucc)
      let u1T : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
        Term.var (Sum.inr (Fin.last (n + 1)))
      ((φ₀ ⊓ φ₁) ⊓ BoundedFormula.equal u0T u1T).ex.ex
  | n, .rel .leSym ts =>
      let φ₀ := (resTermGraph K (ts 0)).liftAt 1 (n + 1)
      let φ₁ := (resTermGraph K (ts 1)).liftAt 1 n
      let u0T : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
        Term.var (Sum.inr (Fin.last n).castSucc)
      let u1T : (realExpansion (powerFunctionFamily K)).Term (α ⊕ Fin (n + 2)) :=
        Term.var (Sum.inr (Fin.last (n + 1)))
      ((φ₀ ⊓ φ₁) ⊓ BoundedFormula.rel RealExpansionRel.leSym ![u0T, u1T]).ex.ex
  | _, .imp φ₁ φ₂ => .imp (resToPowFormula K φ₁) (resToPowFormula K φ₂)
  | _, .all φ => .all (resToPowFormula K φ)

private lemma realize_resToPowFormula {K : Subfield ℝ} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [CompatibleRealExpansion (powerFunctionFamily K) M]
    [M ⊨ realExpansionTheory (powerFunctionFamily K)]
    {α : Type*} {n : ℕ} (φ : (realExpansion (restrictedPowerFamily K)).BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (resToPowFormula K φ).Realize v xs ↔
      @BoundedFormula.Realize _ M (resStructureOfPow K M) _ _ φ v xs := by
  induction φ with
  | falsum => rfl
  | @equal k t₁ t₂ =>
    simp only [resToPowFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc,
      realize_liftAt_skip_penultimate, realize_bfEqual, Term.realize_var,
      Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, realize_resTermGraph]
    exact ⟨fun ⟨_, _, ⟨h0, h1⟩, hEq⟩ ↦ by rw [h0, h1] at hEq; exact hEq,
      fun hEq ↦ ⟨_, _, ⟨rfl, rfl⟩, hEq⟩⟩
  | @rel k m r ts =>
    cases r
    simp only [resToPowFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_liftAt_one_self, Fin.snoc_comp_castSucc,
      realize_liftAt_skip_penultimate, realize_resTermGraph]
    have hle : ∀ u₀ u₁ : M,
        (BoundedFormula.rel (L := realExpansion (powerFunctionFamily K))
          RealExpansionRel.leSym
          ![Term.var (L := realExpansion (powerFunctionFamily K))
              (Sum.inr (Fin.last k).castSucc),
            Term.var (L := realExpansion (powerFunctionFamily K))
              (Sum.inr (Fin.last (k + 1)))]).Realize v
          (Fin.snoc (Fin.snoc xs u₀) u₁) ↔ u₀ ≤ u₁ := fun u₀ u₁ ↦ by
      change Structure.RelMap (L := realExpansion (powerFunctionFamily K)) (M := M)
        RealExpansionRel.leSym _ ↔ _
      have harg : (fun i : Fin 2 ↦
          (![Term.var (L := realExpansion (powerFunctionFamily K))
              (Sum.inr (Fin.last k).castSucc),
             Term.var (L := realExpansion (powerFunctionFamily K))
              (Sum.inr (Fin.last (k + 1)))] i).realize
            (Sum.elim v (Fin.snoc (Fin.snoc xs u₀) u₁))) = ![u₀, u₁] := by
        funext i; fin_cases i <;> simp
      rw [harg, CompatibleRealExpansion.relMap_le]; rfl
    have hrhs : @BoundedFormula.Realize _ M (resStructureOfPow K M) _ _
        (BoundedFormula.rel RealExpansionRel.leSym ts) v xs ↔
        @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 0) ≤
        @Term.realize _ M (resStructureOfPow K M) _ (Sum.elim v xs) (ts 1) := by
      change Structure.RelMap (L := realExpansion (powerFunctionFamily K)) (M := M)
        RealExpansionRel.leSym _ ↔ _
      rw [CompatibleRealExpansion.relMap_le]
    simp only [hle, hrhs]
    exact ⟨fun ⟨_, _, ⟨h0, h1⟩, hLe⟩ ↦ by rw [h0, h1] at hLe; exact hLe,
      fun hLe ↦ ⟨_, _, ⟨rfl, rfl⟩, hLe⟩⟩
  | imp _ _ ih₁ ih₂ =>
    simp only [resToPowFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [resToPowFormula, BoundedFormula.realize_all, ih]

/-- Every model `M ⊨ realExpansionTheory (powerFunctionFamily K)` with its induced
`resStructureOfPow K M` models `realExpansionTheory (restrictedPowerFamily K)`. -/
theorem models_restrictedPowerFamily_of_models_powerFunctionFamily {K : Subfield ℝ} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [CompatibleRealExpansion (powerFunctionFamily K) M]
    [M ⊨ realExpansionTheory (powerFunctionFamily K)] :
    @Theory.Model (realExpansion (restrictedPowerFamily K)) M (resStructureOfPow K M)
      (realExpansionTheory (restrictedPowerFamily K)) := by
  let _ := resStructureOfPow K M
  refine ⟨fun σ hσ ↦ ?_⟩
  have hR_std : ℝ ⊨ σ := mem_realExpansionTheory_iff.mp hσ
  rw [Sentence.Realize, Formula.Realize] at hR_std
  have hR_res : @BoundedFormula.Realize (realExpansion (restrictedPowerFamily K)) ℝ
      (resStructureOfPow K ℝ) Empty 0 σ Empty.elim default := by
    rw [resStructureOfPow_real]; convert hR_std using 1
  have hR_pow :
      ℝ ⊨ (resToPowFormula K σ : (realExpansion (powerFunctionFamily K)).Sentence) := by
    have _ : CompatibleRealExpansion (powerFunctionFamily K) ℝ := compatibleRealExpansion_real _
    have _ : ℝ ⊨ realExpansionTheory (powerFunctionFamily K) :=
      models_realExpansionTheory_real _
    rw [Sentence.Realize, Formula.Realize]
    convert (realize_resToPowFormula (K := K) (M := ℝ) σ Empty.elim default).mpr hR_res using 1
  have hM_pow : M ⊨ (resToPowFormula K σ : (realExpansion (powerFunctionFamily K)).Sentence) :=
    realize_sentence_of_real _ hR_pow
  rw [Sentence.Realize, Formula.Realize] at hM_pow ⊢
  convert (realize_resToPowFormula (K := K) (M := M) σ Empty.elim default).mp
    (by convert hM_pow using 1) using 1

/-- Every model `M ⊨ realExpansionTheory (powerFunctionFamily K)` is o-minimal in its induced
`restrictedPowerFamily K` reduct `resStructureOfPow K M`. -/
theorem isOMinimal_resStructureOfPow (K : Subfield ℝ) (M : Type*)
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [CompatibleRealExpansion (powerFunctionFamily K) M]
    [M ⊨ realExpansionTheory (powerFunctionFamily K)] :
    @Language.IsOMinimal (realExpansion (restrictedPowerFamily K)) M _
      (resStructureOfPow K M) := by
  let _ := resStructureOfPow K M
  have _ : CompatibleRealExpansion (restrictedPowerFamily K) M :=
    compatibleRealExpansion_resStructureOfPow
  have _ : M ⊨ realExpansionTheory (restrictedPowerFamily K) :=
    models_restrictedPowerFamily_of_models_powerFunctionFamily
  exact isOMinimal_of_models_restrictedPowerFamily K M

lemma realEmbed_resStructureOfPow {K : Subfield ℝ} {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [CompatibleRealExpansion (powerFunctionFamily K) M]
    [M ⊨ realExpansionTheory (powerFunctionFamily K)] (r : ℝ) :
    @realEmbed (restrictedPowerFamily K) M _ _ _ (resStructureOfPow K M)
      compatibleRealExpansion_resStructureOfPow
      models_restrictedPowerFamily_of_models_powerFunctionFamily r =
      realEmbed (powerFunctionFamily K) M r := rfl

/-- Any `L_pow`-embedding `f : M ↪[L_pow] N` between models of `powerFunctionFamily K` induces an
`L_res`-embedding between their `resStructureOfPow` reducts. -/
noncomputable def resEmbOfPowEmb {K : Subfield ℝ} {M N : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [CompatibleRealExpansion (powerFunctionFamily K) M]
    [M ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : M ↪[realExpansion (powerFunctionFamily K)] N) :
    @Language.Embedding (realExpansion (restrictedPowerFamily K)) M N
      (resStructureOfPow K M) (resStructureOfPow K N) := by
  let _ := resStructureOfPow K M
  let _ := resStructureOfPow K N
  refine
    { toFun := f
      inj' := f.injective
      map_fun' := ?_
      map_rel' := ?_ }
  · intro n sym x
    cases sym with
    | constSym r =>
      have h0 := f.map_fun (RealExpansionFunc.constSym (F := powerFunctionFamily K) r) finZeroElim
      have heq : (f ∘ finZeroElim : Fin 0 → N) = finZeroElim := Subsingleton.elim _ _
      rw [heq] at h0
      exact h0
    | addSym => exact f.map_fun RealExpansionFunc.addSym x
    | mulSym => exact f.map_fun RealExpansionFunc.mulSym x
    | familySym g hg =>
      rcases n with _ | _ | n
      · exact hg.elim
      · let r : K := ⟨Classical.choose hg, (Classical.choose_spec hg).1⟩
        have hhalf : f (1 / 2 : M) = (1 / 2 : N) := by
          have hc := f.map_fun
            (RealExpansionFunc.constSym (F := powerFunctionFamily K) (1 / 2 : ℝ)) finZeroElim
          have heq : (f ∘ finZeroElim : Fin 0 → N) = finZeroElim := Subsingleton.elim _ _
          rw [heq] at hc
          simpa only [← realEmbed_apply, map_div₀, map_one, map_ofNat] using hc
        have htwo : f (2 : M) = (2 : N) := by
          have hc := f.map_fun (RealExpansionFunc.constSym (F := powerFunctionFamily K) (2 : ℝ))
            finZeroElim
          have heq : (f ∘ finZeroElim : Fin 0 → N) = finZeroElim := Subsingleton.elim _ _
          rw [heq] at hc
          simpa only [← realEmbed_apply, map_ofNat] using hc
        have hzero : f (0 : M) = (0 : N) := by
          have hc := f.map_fun (RealExpansionFunc.constSym (F := powerFunctionFamily K) (0 : ℝ))
            finZeroElim
          have heq : (f ∘ finZeroElim : Fin 0 → N) = finZeroElim := Subsingleton.elim _ _
          rw [heq] at hc
          simpa only [← realEmbed_apply, map_zero] using hc
        have hle : ∀ a b : M, f a ≤ f b ↔ a ≤ b := fun a b ↦ by
          have hr := f.map_rel RealExpansionRel.leSym ![a, b]
          have harg : (f ∘ ![a, b] : Fin 2 → N) = ![f a, f b] := by
            funext i; fin_cases i <;> rfl
          rw [harg, CompatibleRealExpansion.relMap_le, CompatibleRealExpansion.relMap_le] at hr
          exact hr
        have hpow : f (powFun K r (x 0)) = powFun K r (f (x 0)) := by
          have hp := f.map_fun (powFunSym K r) ![x 0]
          have harg : (f ∘ ![x 0] : Fin 1 → N) = ![f (x 0)] := by
            funext i; fin_cases i; rfl
          rw [harg] at hp
          exact hp
        change f (if (1 / 2 : M) ≤ x 0 ∧ x 0 ≤ 2 then powFun K r (x 0) else 0) =
          if (1 / 2 : N) ≤ f (x 0) ∧ f (x 0) ≤ 2 then powFun K r (f (x 0)) else 0
        have hiff : ((1 / 2 : M) ≤ x 0 ∧ x 0 ≤ 2) ↔
            ((1 / 2 : N) ≤ f (x 0) ∧ f (x 0) ≤ 2) := by
          rw [← hle (1 / 2) (x 0), ← hle (x 0) 2, hhalf, htwo]
        by_cases h1 : (1 / 2 : M) ≤ x 0 ∧ x 0 ≤ 2
        · simp only [eq_true h1, eq_true (hiff.mp h1), ↓reduceIte]
          exact hpow
        · simp only [eq_false h1, eq_false (mt hiff.mpr h1), ↓reduceIte]
          exact hzero
      · exact hg.elim
  · intro n r x
    cases r
    exact f.map_rel RealExpansionRel.leSym x

/-- By Pillar 1 (`isModelComplete_realExpansionTheory_restrictedPowerFamily K`), every
`L_pow`-embedding between models of `powerFunctionFamily K` upgrades to an `L_res`-elementary
embedding. -/
noncomputable def resElemEmbOfPowEmb {K : Subfield ℝ} {M N : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [CompatibleRealExpansion (powerFunctionFamily K) M]
    [M ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : M ↪[realExpansion (powerFunctionFamily K)] N) :
    @Language.ElementaryEmbedding (realExpansion (restrictedPowerFamily K)) M N
      (resStructureOfPow K M) (resStructureOfPow K N) := by
  let _ := resStructureOfPow K M
  let _ := resStructureOfPow K N
  have _ : CompatibleRealExpansion (restrictedPowerFamily K) M :=
    compatibleRealExpansion_resStructureOfPow
  have _ : CompatibleRealExpansion (restrictedPowerFamily K) N :=
    compatibleRealExpansion_resStructureOfPow
  have _ : M ⊨ realExpansionTheory (restrictedPowerFamily K) :=
    models_restrictedPowerFamily_of_models_powerFunctionFamily
  have _ : N ⊨ realExpansionTheory (restrictedPowerFamily K) :=
    models_restrictedPowerFamily_of_models_powerFunctionFamily
  exact (isModelComplete_realExpansionTheory_restrictedPowerFamily K).elementaryEmbeddingOfEmbedding
    (resEmbOfPowEmb f)

@[simp] lemma coe_resElemEmbOfPowEmb {K : Subfield ℝ} {M N : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion (powerFunctionFamily K)).Structure M]
    [CompatibleRealExpansion (powerFunctionFamily K) M]
    [M ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    (f : M ↪[realExpansion (powerFunctionFamily K)] N) (x : M) :
    resElemEmbOfPowEmb f x = f x := rfl

/-- Given an `L_res`-elementary substructure `B ≼_{L_res} N` closed under `powFun K` and an
`L_res`-elementary embedding `g : B ↪ₑ[L_res] M'` preserving `powFun K`, upgrade `g` to an
`L_pow`-embedding (where `B` carries the induced `L_pow`-substructure of `N`). -/
noncomputable def powSubstructureOfRes {K : Subfield ℝ} {N : Type*}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    (B : @Language.ElementarySubstructure (realExpansion (restrictedPowerFamily K)) N
      (resStructureOfPow K N))
    (hclosed : ∀ r : K, ∀ x ∈ (B : Set N), powFun K r x ∈ (B : Set N)) :
    (realExpansion (powerFunctionFamily K)).Substructure N where
  carrier := (B : Set N)
  fun_mem {n} sym x hx := by
    let _ := resStructureOfPow K N
    cases sym with
    | constSym r =>
      have hmem := @realEmbed_mem_elementarySubstructure (restrictedPowerFamily K) N _ _ _
        (resStructureOfPow K N) compatibleRealExpansion_resStructureOfPow
        models_restrictedPowerFamily_of_models_powerFunctionFamily B r
      rw [Subsingleton.elim x finZeroElim]
      exact hmem
    | addSym => exact B.toSubstructure.fun_mem RealExpansionFunc.addSym x hx
    | mulSym => exact B.toSubstructure.fun_mem RealExpansionFunc.mulSym x hx
    | familySym f hf =>
      rcases n with _ | _ | n
      · exact hf.elim
      · obtain ⟨r, hrK, rfl⟩ := hf
        have harg : x = ![x 0] := by funext i; fin_cases i; rfl
        rw [harg]
        exact hclosed ⟨r, hrK⟩ (x 0) (hx 0)
      · exact hf.elim

/-- Upgrade a `powFun K`-preserving `L_res`-elementary embedding `g : B ↪ₑ[L_res] M'` to an
`L_pow`-embedding `powSubstructureOfRes B hclosed ↪[L_pow] M'`. -/
noncomputable def powEmbOfResEmb {K : Subfield ℝ} {N M' : Type*}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion (powerFunctionFamily K)).Structure N]
    [CompatibleRealExpansion (powerFunctionFamily K) N]
    [N ⊨ realExpansionTheory (powerFunctionFamily K)]
    [Field M'] [LinearOrder M']
    [(realExpansion (powerFunctionFamily K)).Structure M']
    (B : @Language.ElementarySubstructure (realExpansion (restrictedPowerFamily K)) N
      (resStructureOfPow K N))
    (hclosed : ∀ r : K, ∀ x ∈ (B : Set N), powFun K r x ∈ (B : Set N))
    (g : @Language.ElementaryEmbedding (realExpansion (restrictedPowerFamily K)) B M'
      (@ElementarySubstructure.inducedStructure _ _ (resStructureOfPow K N) B)
      (resStructureOfPow K M'))
    (hpres : ∀ (r : K) (x : B),
      g ⟨powFun K r x.val, hclosed r x.val x.property⟩ = powFun K r (g x)) :
    (powSubstructureOfRes B hclosed) ↪[realExpansion (powerFunctionFamily K)] M' := by
  let _ := resStructureOfPow K N
  let _ := resStructureOfPow K M'
  refine
    { toFun := fun x ↦ g ⟨x.val, x.property⟩
      inj' := fun x y hxy ↦ Subtype.ext (congrArg Subtype.val (g.injective hxy))
      map_fun' := ?_
      map_rel' := ?_ }
  · intro n sym x
    cases sym with
    | constSym r =>
      have hmem := @realEmbed_mem_elementarySubstructure (restrictedPowerFamily K) N _ _ _
        (resStructureOfPow K N) compatibleRealExpansion_resStructureOfPow
        models_restrictedPowerFamily_of_models_powerFunctionFamily B r
      have hmem' : Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := N)
          (.constSym r) (fun i ↦ (x i).val) ∈ (B : Set N) := by
        rw [Subsingleton.elim (fun i ↦ (x i).val) finZeroElim]; exact hmem
      have hc := g.map_fun (RealExpansionFunc.constSym (F := restrictedPowerFamily K) r) finZeroElim
      have h0 : (⟨Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := N)
          (.constSym r) (fun i ↦ (x i).val), hmem'⟩ : B) =
          @Structure.funMap (realExpansion (restrictedPowerFamily K)) B
            (@ElementarySubstructure.inducedStructure _ _ (resStructureOfPow K N) B)
            0 (.constSym r) finZeroElim := by
        apply Subtype.ext
        change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := N)
            (.constSym r) _ =
          Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := N)
            (.constSym r) _
        exact congrArg _ (Subsingleton.elim _ _)
      change g ⟨_, hmem'⟩ =
        Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M')
          (.constSym r) _
      rw [h0, hc]
      change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M')
          (.constSym r) _ =
        Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M')
          (.constSym r) _
      exact congrArg _ (Subsingleton.elim (α := Fin 0 → M') _ _)
    | addSym =>
      exact g.map_fun (RealExpansionFunc.addSym (F := restrictedPowerFamily K))
        (fun i ↦ ⟨(x i).val, (x i).property⟩)
    | mulSym =>
      exact g.map_fun (RealExpansionFunc.mulSym (F := restrictedPowerFamily K))
        (fun i ↦ ⟨(x i).val, (x i).property⟩)
    | familySym f hf =>
      rcases n with _ | _ | n
      · exact hf.elim
      · obtain ⟨r, hrK, rfl⟩ := hf
        have hx0 : (fun i : Fin 1 ↦ (x i).val) = ![(x 0).val] := by funext i; fin_cases i; rfl
        have hgx0 : (fun i : Fin 1 ↦ g ⟨(x i).val, (x i).property⟩) =
            ![g ⟨(x 0).val, (x 0).property⟩] := by
          funext i; fin_cases i; rfl
        have hsub : (⟨Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := N)
            (powFunSym K ⟨r, hrK⟩) (fun i : Fin 1 ↦ (x i).val),
            by rw [hx0]; exact hclosed ⟨r, hrK⟩ (x 0).val (x 0).property⟩ : B) =
            ⟨powFun K ⟨r, hrK⟩ (x 0).val, hclosed ⟨r, hrK⟩ (x 0).val (x 0).property⟩ := by
          apply Subtype.ext
          change Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := N)
            (powFunSym K ⟨r, hrK⟩) (fun i : Fin 1 ↦ (x i).val) = _
          rw [hx0]; rfl
        change g ⟨Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := N)
            (powFunSym K ⟨r, hrK⟩) (fun i : Fin 1 ↦ (x i).val), _⟩ =
          Structure.funMap (L := realExpansion (powerFunctionFamily K)) (M := M')
            (powFunSym K ⟨r, hrK⟩) (fun i : Fin 1 ↦ g ⟨(x i).val, (x i).property⟩)
        rw [hsub, hgx0]
        exact hpres ⟨r, hrK⟩ ⟨(x 0).val, (x 0).property⟩
      · exact hf.elim
  · intro n r x
    cases r
    exact g.map_rel RealExpansionRel.leSym (fun i ↦ ⟨(x i).val, (x i).property⟩)


end Real
