module

public import PaperLib.ModelTheory.Arithmetic.GodelCoding
public import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation

import PaperLib.ModelTheory.Interpretation.InterpretationBridges
import TauCeti.ModelTheory.Semantics

/-!
# Robinson's $\mathsf{Q}$, Tarski–Mostowski–Robinson's $\mathsf{R}$, and Theory Interpretations

Formalizes `FirstOrder.Arithmetic.robinsonQ` ($\mathsf{Q}$) and `FirstOrder.Arithmetic.theoryR`
($\mathsf{R}$), proves $\Delta_0$-absoluteness, $\Sigma_1$-completeness, Rosser strong
representability, and functional representability over `theoryR`, and develops `ValidIn`,
`validityTheory`, `Theory.InterpretsVia`, `Theory.Interprets`, `onLHom`, `IsExtensional`,
`numeralFormula`, `atNumeral`, and `[Nontrivial]` witnesses.

## Main declarations

- `FirstOrder.Arithmetic.evalNumeral`, `FirstOrder.Arithmetic.robinsonQ`, `robinsonQ_finite`,
  `Nat.models_robinsonQ`, `models_robinsonQ_of_models_paMinusTheory`: numerals and $\mathsf{Q}$.
- `FirstOrder.Arithmetic.theoryR`, `Nat.models_theoryR`, `models_theoryR_of_models_robinsonQ`,
  `evalNumeral_one`, `evalNumeral_add`, `evalNumeral_mul`, `evalNumeral_injective`,
  `relMap_le_evalNumeral_iff`, `relMap_lt_evalNumeral_iff`, `relMap_le_evalNumeral_or`,
  `evalNumeral_le_evalNumeral_iff`: theory $\mathsf{R}$ and numeral laws.
- `realize_isOrderDelta0_evalNumeral_iff`, `realize_isOrderSigma1_evalNumeral`,
  `exists_strong_rep_entails_of_computablePred`, `exists_strong_rep_of_computablePred`,
  `exists_strong_rep₂_of_computablePred`, `exists_strong_rep₃_of_computablePred`,
  `exists_functional_rep_of_computable`, `exists_functional_rep₂_of_computable₂`: representability.
- `FirstOrder.Language.SyntacticInterpretation.ValidIn`, `ValidIn.quotientStructure`,
  `ValidIn.interprets_quotient`, `validityTheory`, `models_validityTheory_iff`,
  `FirstOrder.Language.Theory.InterpretsVia`, `FirstOrder.Language.Theory.Interprets`, `onLHom`,
  `extensionalitySentence`, `IsExtensional`, `numeralFormula`, `atNumeral`, and witnesses.
-/

@[expose] public section

namespace FirstOrder.Arithmetic
open Language Structure BoundedFormula

private lemma fin_snoc_default1 {α} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl
private lemma fin_snoc_single {α} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc_pair {α} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc_triple {α} (a b c d : α) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl
private lemma realize_bvar_M {M} [Language.arithmetic.Structure M] {n}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) = xs i :=
  rfl

/-! ### 1. Numerals, Robinson's $\mathsf{Q}$, and Tarski–Mostowski–Robinson's $\mathsf{R}$ -/

/-- Evaluates the closed numeral `(n : Language.arithmetic.Term Empty)` in `M`. -/
def evalNumeral (M : Type*) [Language.arithmetic.Structure M] (n : ℕ) : M :=
  (n : Language.arithmetic.Term Empty).realize Empty.elim
theorem evalNumeral_def (M : Type*) [Language.arithmetic.Structure M] (n : ℕ) :
    evalNumeral M n = (n : Language.arithmetic.Term Empty).realize Empty.elim := rfl
@[grind =] theorem evalNumeral_nat (n : ℕ) : evalNumeral ℕ n = n := by
  rw [evalNumeral_def, realize_natCast, Nat.cast_id]
@[simp, grind =] theorem evalNumeral_eq_natCast {M : Type*} [AddMonoidWithOne M] [Mul M] [LE M]
    [CompatibleArithmetic M] (n : ℕ) : evalNumeral M n = (n : M) := by
  rw [evalNumeral_def, realize_natCast]

/-- Evaluation of `evalNumeral M 0` equals `Structure.funMap zeroFunc ![]`. -/
theorem evalNumeral_zero (M : Type*) [Language.arithmetic.Structure M] :
    evalNumeral M 0 = Structure.funMap zeroFunc ![] := by
  rw [evalNumeral_def, natCast_zero, zero_def, Constants.term, Term.realize_func]
  exact congrArg (Structure.funMap zeroFunc) (Subsingleton.elim _ _)

/-- Evaluation of `evalNumeral M (n + 1)` equals adding `Structure.funMap oneFunc ![]`. -/
theorem evalNumeral_succ (M : Type*) [Language.arithmetic.Structure M] (n : ℕ) :
    evalNumeral M (n + 1) =
      Structure.funMap addFunc ![evalNumeral M n, (Structure.funMap oneFunc ![])] := by
  rw [evalNumeral_def, natCast_succ, add_def, Functions.apply₂, Term.realize_func]
  refine congrArg (Structure.funMap addFunc) (funext (Fin.forall_fin_two.mpr ⟨rfl, ?_⟩))
  dsimp; rw [one_def, Constants.term, Term.realize_func]
  exact congrArg (Structure.funMap oneFunc) (Subsingleton.elim _ _)

@[simp, grind =] theorem realize_natCast_eq_evalNumeral
    (M : Type*) [Language.arithmetic.Structure M] {α : Type*} (n : ℕ) (v : α → M) :
    (n : Language.arithmetic.Term α).realize v = evalNumeral M n := by
  induction n with
  | zero =>
    rw [natCast_zero, zero_def, Constants.term, Term.realize_func, evalNumeral_zero]
    exact congrArg (Structure.funMap zeroFunc) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [natCast_succ, add_def, Functions.apply₂, Term.realize_func, evalNumeral_succ]
    refine congrArg (Structure.funMap addFunc) (funext (Fin.forall_fin_two.mpr ⟨ih, ?_⟩))
    dsimp; rw [one_def, Constants.term, Term.realize_func]
    exact congrArg (Structure.funMap oneFunc) (Subsingleton.elim _ _)

/-- Robinson's arithmetic $\mathsf{Q}$ (`robinsonQ`), with `x ≤ y ↔ ∃ z, z + x = y`. -/
def robinsonQ : Language.arithmetic.Theory :=
  { ∀' ∼((&0 + 1) =' 0), ∀' ∀' (((&0 + 1) =' (&1 + 1)) ⟹ (&0 =' &1)),
    ∀' ((&0 =' 0) ⊔ ∃' (&0 =' (&1 + 1))), ∀' ((&0 + 0) =' &0),
    ∀' ∀' ((&0 + (&1 + 1)) =' ((&0 + &1) + 1)), ∀' ((&0 * 0) =' 0),
    ∀' ∀' ((&0 * (&1 + 1)) =' ((&0 * &1) + &0)),
    ∀' ∀' (Term.le (L := Language.arithmetic) (&0) (&1) ⇔ ∃' ((&2 + &0) =' &1)) }
theorem robinsonQ_def : robinsonQ =
    { ∀' ∼((&0 + 1) =' 0), ∀' ∀' (((&0 + 1) =' (&1 + 1)) ⟹ (&0 =' &1)),
      ∀' ((&0 =' 0) ⊔ ∃' (&0 =' (&1 + 1))), ∀' ((&0 + 0) =' &0),
      ∀' ∀' ((&0 + (&1 + 1)) =' ((&0 + &1) + 1)), ∀' ((&0 * 0) =' 0),
      ∀' ∀' ((&0 * (&1 + 1)) =' ((&0 * &1) + &0)),
      ∀' ∀' (Term.le (L := Language.arithmetic) (&0) (&1) ⇔ ∃' ((&2 + &0) =' &1)) } := rfl

/-- `robinsonQ` is a finite theory. -/
theorem robinsonQ_finite : robinsonQ.Finite := by
  rw [robinsonQ_def]; simp only [Set.finite_insert, Set.finite_singleton]

/-- Every model of `paMinusTheory` models Robinson's arithmetic `robinsonQ`. -/
theorem models_robinsonQ_of_models_paMinusTheory (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] : M ⊨ robinsonQ := by
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M; have _ := isStrictOrderedRingOfPaMinus M
  have _ := canonicallyOrderedAddOfPaMinus M; have _ := succAddOrderOfPaMinus M
  rw [robinsonQ_def, Theory.model_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Term.realize_le, realize_add, realize_mul, realize_zero,
    realize_one, fin_snoc_default1, fin_snoc_single, fin_snoc_pair, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨fun x ↦ (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne',
    fun _ _ ↦ add_right_cancel, fun x ↦ ?_, add_zero, fun _ _ ↦ (add_assoc _ _ _).symm,
    mul_zero, fun x y ↦ by rw [mul_add, mul_one],
    fun x y ↦ le_iff_exists_add.trans (exists_congr fun z ↦ by rw [add_comm, eq_comm])⟩
  by_cases hx : x = 0; · exact Or.inl hx
  obtain ⟨y, hy⟩ := exists_add_of_le (by
    simpa only [zero_add] using Order.add_one_le_iff.mpr
      (lt_of_le_of_ne (zero_le : (0 : M) ≤ x) (Ne.symm hx)))
  exact Or.inr ⟨y, hy.trans (add_comm 1 y)⟩
end FirstOrder.Arithmetic

/-- Standard natural numbers `ℕ` model `FirstOrder.Arithmetic.robinsonQ`. -/
instance Nat.models_robinsonQ : ℕ ⊨ FirstOrder.Arithmetic.robinsonQ :=
  FirstOrder.Arithmetic.models_robinsonQ_of_models_paMinusTheory ℕ

namespace FirstOrder.Arithmetic
open Language Structure BoundedFormula

/-- Theory `theoryR` ($\mathsf{R}$): $\Omega_1$–$\Omega_5$ and `1 =' ((1 : ℕ) : Term _)`. -/
def theoryR : Language.arithmetic.Theory :=
  let t0 (n : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0) := n
  let t1 (n : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 1) := n
  insert ((1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' t0 1)
    ({σ | ∃ m n : ℕ, σ = ((t0 m + t0 n) =' t0 (m + n))} ∪
      {σ | ∃ m n : ℕ, σ = ((t0 m * t0 n) =' t0 (m * n))} ∪
      {σ | ∃ m n : ℕ, m ≠ n ∧ σ = ∼(t0 m =' t0 n)} ∪
      {σ | ∃ n : ℕ, σ = ∀' (Term.le (L := Language.arithmetic) (&0) (t1 n) ⇔
          listSup (List.ofFn fun i : Fin (n + 1) ↦ &0 =' t1 i))} ∪
      {σ | ∃ n : ℕ, σ = ∀' (Term.le (L := Language.arithmetic) (&0) (t1 n) ⊔
          Term.le (L := Language.arithmetic) (t1 n) &0)})
theorem theoryR_def : theoryR =
    insert ((1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) ='
        ((1 : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0)))
      ({σ | ∃ m n : ℕ, σ = (((m : Language.arithmetic.Term (Empty ⊕ Fin 0)) +
            (n : Language.arithmetic.Term _)) =' ((m + n : ℕ) : Language.arithmetic.Term _))} ∪
        {σ | ∃ m n : ℕ, σ = (((m : Language.arithmetic.Term (Empty ⊕ Fin 0)) *
            (n : Language.arithmetic.Term _)) =' ((m * n : ℕ) : Language.arithmetic.Term _))} ∪
        {σ | ∃ m n : ℕ, m ≠ n ∧ σ = ∼((m : Language.arithmetic.Term (Empty ⊕ Fin 0)) ='
            (n : Language.arithmetic.Term _))} ∪
        {σ | ∃ n : ℕ, σ = ∀' (Term.le (L := Language.arithmetic) (&0)
            (n : Language.arithmetic.Term (Empty ⊕ Fin 1)) ⇔
            listSup (List.ofFn fun i : Fin (n + 1) ↦
              &0 =' ((i : ℕ) : Language.arithmetic.Term _)))} ∪
        {σ | ∃ n : ℕ, σ = ∀' (Term.le (L := Language.arithmetic) (&0)
            (n : Language.arithmetic.Term (Empty ⊕ Fin 1)) ⊔
            Term.le (L := Language.arithmetic)
              (n : Language.arithmetic.Term (Empty ⊕ Fin 1)) &0)}) := rfl

private lemma listSup_evalNumeral_iff {M : Type*} [Language.arithmetic.Structure M]
    (x : M) (n : ℕ) :
    (listSup (List.ofFn fun i : Fin (n + 1) ↦ (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) ='
      ((i : ℕ) : Language.arithmetic.Term _))).Realize Empty.elim ![x] ↔
        ∃ k ≤ n, x = evalNumeral M k := by
  simp only [BoundedFormula.realize_listSup, List.mem_ofFn]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    simp only [BoundedFormula.realize_bdEqual, realize_bvar_M, realize_natCast_eq_evalNumeral] at hi
    exact ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hi⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨_, ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩, by simp⟩

/-- Every model of `robinsonQ` models Tarski–Mostowski–Robinson's `theoryR`. -/
theorem models_theoryR_of_models_robinsonQ (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ robinsonQ] : M ⊨ theoryR := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have hm : M ⊨ robinsonQ := inferInstance; rw [robinsonQ_def, Theory.model_iff] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    Term.realize_le, realize_add, realize_mul, realize_zero, realize_one, fin_snoc_default1,
    fin_snoc_single, fin_snoc_pair, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hadd : ∀ m n : ℕ, evalNumeral M m + evalNumeral M n = evalNumeral M (m + n) := fun m n ↦ by
    induction n with
    | zero => rw [evalNumeral_zero]; exact h4 _
    | succ n ih =>
      rw [evalNumeral_succ]; change evalNumeral M m + (evalNumeral M n + 1) = _
      rw [h5, ih, ← Nat.add_assoc, evalNumeral_succ]; rfl
  have hle_iff : ∀ (x : M) (n : ℕ), x ≤ evalNumeral M n ↔ ∃ k ≤ n, x = evalNumeral M k := by
    intro x n; refine ⟨?_, fun ⟨k, hk, heq⟩ ↦ heq ▸ (h8 _ _).mpr
      ⟨evalNumeral M (n - k), by simpa [Nat.sub_add_cancel hk] using hadd (n - k) k⟩⟩
    induction n generalizing x with
    | zero =>
      intro hx; obtain ⟨z, hz⟩ := (h8 x _).mp hx; rcases h3 x with rfl | ⟨y, rfl⟩
      · exact ⟨0, le_rfl, (evalNumeral_zero M).symm⟩
      · rw [evalNumeral_zero, h5] at hz; exact absurd hz (h1 _)
    | succ n ih =>
      intro hx; obtain ⟨z, hz⟩ := (h8 x _).mp hx; rcases h3 x with rfl | ⟨y, rfl⟩
      · exact ⟨0, Nat.zero_le _, (evalNumeral_zero M).symm⟩
      · rw [evalNumeral_succ] at hz; change z + (y + 1) = evalNumeral M n + 1 at hz; rw [h5] at hz
        obtain ⟨k, hk, rfl⟩ := ih y ((h8 y _).mpr ⟨z, h2 _ _ hz⟩)
        exact ⟨k + 1, Nat.succ_le_succ hk, (evalNumeral_succ M k).symm⟩
  rw [theoryR_def, Theory.model_iff]
  rintro σ (rfl | ((((⟨m, n, rfl⟩ | ⟨m, n, rfl⟩) | ⟨m, n, hmn, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩))
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, realize_one,
      realize_natCast_eq_evalNumeral]
    change (1 : M) = evalNumeral M (0 + 1); rw [evalNumeral_succ, evalNumeral_zero]
    change (1 : M) = 0 + 1
    obtain ⟨y, hy⟩ := (h3 1).resolve_left fun h10 ↦ h1 0 ((congrArg (0 + ·) h10).trans (h4 0))
    rcases h3 y with rfl | ⟨z, rfl⟩; · exact hy
    exact absurd ((h2 0 _ ((congrArg (0 + ·) hy).trans (h5 0 _))).trans (h5 0 z)).symm (h1 (0 + z))
  · simpa [Sentence.Realize, Formula.Realize] using hadd m n
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, realize_mul,
      realize_natCast_eq_evalNumeral]
    induction n with
    | zero => rw [evalNumeral_zero]; exact (h6 _).trans (evalNumeral_zero M).symm
    | succ n ih =>
      rw [evalNumeral_succ]; change evalNumeral M m * (evalNumeral M n + 1) = _
      rw [h7, ih, Nat.mul_succ]; exact hadd (m * n) m
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_natCast_eq_evalNumeral]
    induction m generalizing n with
    | zero => cases n with
      | zero => exact (hmn rfl).elim
      | succ n => rw [evalNumeral_zero, evalNumeral_succ]; exact Ne.symm (h1 _)
    | succ m ih => cases n with
      | zero => rw [evalNumeral_zero, evalNumeral_succ]; exact h1 _
      | succ n =>
        rw [evalNumeral_succ, evalNumeral_succ]
        exact fun heq ↦ ih n (fun e ↦ hmn (congrArg Nat.succ e)) (h2 _ _ heq)
  · simp only [Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, Term.realize_le, realize_natCast_eq_evalNumeral,
      fin_snoc_default1, realize_bvar_M, Matrix.cons_val_zero]
    intro x; rw [hle_iff, listSup_evalNumeral_iff]
  · simp only [Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, Term.realize_le, realize_natCast_eq_evalNumeral,
      fin_snoc_default1, realize_bvar_M, Matrix.cons_val_zero]
    have hs : ∀ (w : M) (k : ℕ), (w + 1) + evalNumeral M k = (w + evalNumeral M k) + 1 := by
      intro w k; induction k with
      | zero => rw [evalNumeral_zero]; exact (h4 (w + 1)).trans (congrArg (· + 1) (h4 w).symm)
      | succ k ih =>
        rw [evalNumeral_succ]
        change (w + 1) + (evalNumeral M k + 1) = (w + (evalNumeral M k + 1)) + 1; rw [h5, h5, ih]
    intro x; induction n with
    | zero => exact Or.inr ((h8 _ x).mpr ⟨x, by rw [evalNumeral_zero]; exact h4 x⟩)
    | succ n ih =>
      rcases ih with hle | hge
      · obtain ⟨k, hk, rfl⟩ := (hle_iff x n).mp hle
        exact Or.inl ((hle_iff _ (n + 1)).mpr ⟨k, Nat.le_succ_of_le hk, rfl⟩)
      · obtain ⟨z, hz⟩ := (h8 _ x).mp hge; rcases h3 z with rfl | ⟨w, rfl⟩
        · have h0n : (0 : M) + evalNumeral M n = evalNumeral M n := by
            simpa [evalNumeral_zero, Nat.zero_add] using hadd 0 n
          rw [← hz, h0n]; exact Or.inl ((hle_iff _ (n + 1)).mpr ⟨n, Nat.le_succ n, rfl⟩)
        · exact Or.inr ((h8 _ x).mpr ⟨w, by
            rw [evalNumeral_succ]; change w + (evalNumeral M n + 1) = x; rw [h5, ← hs, hz]⟩)
end FirstOrder.Arithmetic

/-- Standard natural numbers `ℕ` model `FirstOrder.Arithmetic.theoryR`. -/
instance Nat.models_theoryR : ℕ ⊨ FirstOrder.Arithmetic.theoryR :=
  FirstOrder.Arithmetic.models_theoryR_of_models_robinsonQ ℕ

namespace FirstOrder.Arithmetic
open Language Structure BoundedFormula

section TheoryRProperties
variable {M : Type*} [Language.arithmetic.Structure M] [M ⊨ theoryR]

/-- In any model of `theoryR`, the primitive unit symbol `oneFunc` equals `evalNumeral M 1`. -/
theorem evalNumeral_one : Structure.funMap oneFunc ![] = evalNumeral M 1 := by
  have h := Theory.realize_sentence_of_mem (M := M) theoryR (Set.mem_insert _ _ : _ ∈ theoryR)
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, one_def,
    Constants.term, Term.realize_func, realize_natCast_eq_evalNumeral] at h
  rwa [Subsingleton.elim ![] _]

/-- In any model of `theoryR`, numeral addition agrees with natural-number addition. -/
theorem evalNumeral_add (m n : ℕ) :
    Structure.funMap addFunc ![evalNumeral M m, evalNumeral M n] = evalNumeral M (m + n) := by
  let _ := addOfStructure M; let _ := zeroOfStructure M; let _ := oneOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  have h := Theory.realize_sentence_of_mem (M := M) theoryR
    (Set.mem_insert_of_mem _ (by left; left; left; left; exact ⟨m, n, rfl⟩) : _ ∈ theoryR)
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, realize_add,
    realize_natCast_eq_evalNumeral] at h; exact h

/-- In any model of `theoryR`, numeral multiplication agrees with natural-number multiplication. -/
theorem evalNumeral_mul (m n : ℕ) :
    Structure.funMap mulFunc ![evalNumeral M m, evalNumeral M n] = evalNumeral M (m * n) := by
  let _ := addOfStructure M; let _ := zeroOfStructure M; let _ := oneOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  have h := Theory.realize_sentence_of_mem (M := M) theoryR
    (Set.mem_insert_of_mem _ (by left; left; left; right; exact ⟨m, n, rfl⟩) : _ ∈ theoryR)
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, realize_mul,
    realize_natCast_eq_evalNumeral] at h; exact h

/-- In any model of `theoryR`, the numeral map `evalNumeral M : ℕ → M` is injective. -/
theorem evalNumeral_injective : Function.Injective (evalNumeral M) := by
  intro m n hmn; by_contra hne
  have h := Theory.realize_sentence_of_mem (M := M) theoryR
    (Set.mem_insert_of_mem _ (by left; left; right; exact ⟨m, n, hne, rfl⟩) : _ ∈ theoryR)
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_natCast_eq_evalNumeral] at h; exact h hmn

theorem relMap_le_evalNumeral_iff (x : M) (n : ℕ) :
    Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![x, evalNumeral M n] ↔
      ∃ k ≤ n, x = evalNumeral M k := by
  have h := Theory.realize_sentence_of_mem (M := M) theoryR
    (Set.mem_insert_of_mem _ (by left; right; exact ⟨n, rfl⟩) : _ ∈ theoryR)
  let _ := leOfStructure M
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, Term.realize_le,
    realize_natCast_eq_evalNumeral, fin_snoc_default1, realize_bvar_M, Matrix.cons_val_zero] at h
  rw [← leOfStructure_le_iff, h x, listSup_evalNumeral_iff]

theorem relMap_lt_evalNumeral_iff (x : M) (n : ℕ) :
    (Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![x, evalNumeral M n] ∧
        x ≠ evalNumeral M n) ↔ ∃ k < n, x = evalNumeral M k := by
  rw [relMap_le_evalNumeral_iff]
  exact ⟨fun ⟨⟨k, hk, h⟩, hne⟩ ↦ ⟨k, lt_of_le_of_ne hk fun e ↦ hne (h.trans (congrArg _ e)), h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk.le, h⟩, fun e ↦ hk.ne (evalNumeral_injective (h.symm.trans e))⟩⟩

/-- In any model of `theoryR`, every element is comparable with every numeral `evalNumeral M n`. -/
theorem relMap_le_evalNumeral_or (x : M) (n : ℕ) :
    Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![x, evalNumeral M n] ∨
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![evalNumeral M n, x] := by
  have h := Theory.realize_sentence_of_mem (M := M) theoryR
    (Set.mem_insert_of_mem _ (by right; exact ⟨n, rfl⟩) : _ ∈ theoryR)
  let _ := leOfStructure M
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_sup, Term.realize_le,
    realize_natCast_eq_evalNumeral, fin_snoc_default1, realize_bvar_M, Matrix.cons_val_zero] at h
  exact h x

theorem evalNumeral_le_evalNumeral_iff (m n : ℕ) :
    Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
      ![evalNumeral M m, evalNumeral M n] ↔ m ≤ n := by
  rw [relMap_le_evalNumeral_iff]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ (evalNumeral_injective heq) ▸ hk, fun hmn ↦ ⟨m, hmn, rfl⟩⟩
end TheoryRProperties

/-! ### 2. $\Delta_0$/$\Sigma_1$-Completeness and Strong Representability in `theoryR` -/

private lemma realize_term_evalNumeral {M : Type*} [Language.arithmetic.Structure M]
    [M ⊨ theoryR] {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → ℕ) :
    t.realize (Sum.elim Empty.elim (fun i ↦ evalNumeral M (xs i))) =
      evalNumeral M (t.realize (Sum.elim Empty.elim xs)) := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr i => rfl
  | func f ts ih =>
    rw [Term.realize_func, Term.realize_func]; rcases f with f | f
    · have hp : ∀ (a : Fin 2 → M) (b : Fin 2 → ℕ), (∀ i, a i = evalNumeral M (b i)) →
          a = ![evalNumeral M (b 0), evalNumeral M (b 1)] :=
        fun a b h ↦ funext fun i ↦ by fin_cases i <;> exact h _
      cases f with
      | zero =>
        rw [Subsingleton.elim (fun i : Fin 0 ↦ _) (![] : Fin 0 → M),
          Subsingleton.elim (fun i : Fin 0 ↦ _) (![] : Fin 0 → ℕ), ← evalNumeral_zero M]; rfl
      | one =>
        rw [Subsingleton.elim (fun i : Fin 0 ↦ _) (![] : Fin 0 → M),
          Subsingleton.elim (fun i : Fin 0 ↦ _) (![] : Fin 0 → ℕ)]; exact evalNumeral_one
      | add => rw [hp _ _ (fun i ↦ ih i)]; exact evalNumeral_add _ _
      | mul => rw [hp _ _ (fun i ↦ ih i)]; exact evalNumeral_mul _ _
    · cases f

private lemma fin_snoc_evalNumeral {M : Type*} [Language.arithmetic.Structure M] {k : ℕ}
    (xs : Fin k → ℕ) (a : ℕ) :
    Fin.snoc (fun i ↦ evalNumeral M (xs i)) (evalNumeral M a) =
      fun i ↦ evalNumeral M ((Fin.snoc xs a : Fin (k + 1) → ℕ) i) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- **$\Delta_0$-Absoluteness over `theoryR`**. -/
theorem realize_isOrderDelta0_evalNumeral_iff {M : Type*} [Language.arithmetic.Structure M]
    [M ⊨ theoryR] {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}
    (hφ : φ.IsOrderDelta0) (xs : Fin k → ℕ) :
    φ.Realize Empty.elim (fun i ↦ evalNumeral M (xs i)) ↔ φ.Realize Empty.elim xs := by
  let _ := leOfStructure M
  induction hφ with
  | falsum => rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      simp only [BoundedFormula.realize_bdEqual, realize_term_evalNumeral]
      exact evalNumeral_injective.eq_iff
    | rel R ts =>
      rcases R with r | r; · exact r.elim
      · cases r
        change Structure.RelMap (leSymb : Language.arithmetic.Relations 2) _ ↔
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) _
        have hM : (fun i ↦ (ts i).realize (Sum.elim Empty.elim (fun j ↦ evalNumeral M (xs j)))) =
            ![evalNumeral M ((ts 0).realize (Sum.elim Empty.elim xs)),
              evalNumeral M ((ts 1).realize (Sum.elim Empty.elim xs))] := by
          ext i; fin_cases i <;> simp [realize_term_evalNumeral]
        have hN : (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) =
            ![(ts 0).realize (Sum.elim Empty.elim xs),
              (ts 1).realize (Sum.elim Empty.elim xs)] := by ext i; fin_cases i <;> rfl
        rw [hM, hN, evalNumeral_le_evalNumeral_iff]; rfl
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_imp, ih₁, ih₂]
  | bdAllLe t _ ih =>
    simp only [realize_bdAllLe, realize_term_evalNumeral]
    refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ ?_⟩
    · simpa [fin_snoc_evalNumeral, ih] using h (evalNumeral M a) (by
        rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]; exact ha)
    · rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hx
      obtain ⟨a, ha, rfl⟩ := hx; rw [fin_snoc_evalNumeral]; exact (ih _).mpr (h a ha)
  | bdExLe t _ ih =>
    simp only [realize_bdExLe, realize_term_evalNumeral]
    refine ⟨fun ⟨x, hx, hφx⟩ ↦ ?_, fun ⟨a, ha, hφa⟩ ↦ ?_⟩
    · rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hx
      obtain ⟨a, ha, rfl⟩ := hx; rw [fin_snoc_evalNumeral] at hφx; exact ⟨a, ha, (ih _).mp hφx⟩
    · exact ⟨evalNumeral M a,
        by rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]; exact ha,
        by rw [fin_snoc_evalNumeral]; exact (ih _).mpr hφa⟩

/-- **$\Sigma_1$-Completeness over `theoryR`**. -/
theorem realize_isOrderSigma1_evalNumeral {M : Type*} [Language.arithmetic.Structure M]
    [M ⊨ theoryR] {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}
    (hφ : φ.IsOrderSigma1) {xs : Fin k → ℕ} (h : φ.Realize Empty.elim xs) :
    φ.Realize Empty.elim (fun i ↦ evalNumeral M (xs i)) := by
  let _ := leOfStructure M
  induction hφ with
  | of_isOrderDelta0 h0 => exact (realize_isOrderDelta0_evalNumeral_iff h0 xs).mpr h
  | inf _ _ ih₁ ih₂ => rw [BoundedFormula.realize_inf] at h ⊢; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [BoundedFormula.realize_sup] at h ⊢; exact h.elim (Or.inl ∘ ih₁) (Or.inr ∘ ih₂)
  | bdAllLe t _ ih =>
    rw [realize_bdAllLe] at h ⊢; rw [realize_term_evalNumeral]; intro x hx
    rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hx
    obtain ⟨a, ha, rfl⟩ := hx; rw [fin_snoc_evalNumeral]; exact ih (h a ha)
  | bdExLe t _ ih =>
    rw [realize_bdExLe] at h ⊢; obtain ⟨a, ha, hφa⟩ := h
    exact ⟨evalNumeral M a, by rw [realize_term_evalNumeral, leOfStructure_le_iff,
      evalNumeral_le_evalNumeral_iff]; exact ha, by rw [fin_snoc_evalNumeral]; exact ih hφa⟩
  | ex _ ih =>
    rw [BoundedFormula.realize_ex] at h ⊢; obtain ⟨a, ha⟩ := h
    exact ⟨evalNumeral M a, by rw [fin_snoc_evalNumeral]; exact ih ha⟩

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

private def sigma1Shift2 {α} (k : ℕ) : Fin (k + 2) → Language.arithmetic.Term (α ⊕ Fin (k + 3)) :=
  Fin.snoc (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
    (&(Fin.castSucc (Fin.last (k + 1))))) (&(Fin.last (k + 2)))
private lemma realize_sigma1Shift2 {α k} (v : α → ℕ) (xs : Fin k → ℕ) (w a b : ℕ) :
    (fun i ↦ (sigma1Shift2 k i).realize (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs w) a) b))) =
      Fin.snoc (Fin.snoc xs a) b :=
  funext fun i ↦ Fin.lastCases (by simp [sigma1Shift2])
    (fun j ↦ Fin.lastCases (by simp [sigma1Shift2]) (fun _ ↦ by simp [sigma1Shift2]) j) i

private lemma isOrderSigma1_exists_isOrderDelta0_ex {α} :
    ∀ {k} {φ : Language.arithmetic.BoundedFormula α k}, φ.IsOrderSigma1 →
      ∃ Δ : Language.arithmetic.BoundedFormula α (k + 1), Δ.IsOrderDelta0 ∧
        ∀ (v : α → ℕ) (xs : Fin k → ℕ), φ.Realize v xs ↔ ∃ w : ℕ, Δ.Realize v (Fin.snoc xs w) := by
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
    simp only [realize_bdAllLe, realize_bdExLe, realize_substBound, hrel t v xs,
      realize_sigma1Shift2, h, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last]; exact nat_forall_le_exists_iff _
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
    simp only [realize_bdExLe, realize_substBound, hrel t v xs, hσ, h]
    exact ⟨fun ⟨x, hx, w, hw⟩ ↦ ⟨w, x, hx, hw⟩, fun ⟨w, x, hx, hw⟩ ↦ ⟨x, hx, w, hw⟩⟩
  | @ex k φ _ ih =>
    obtain ⟨Δ, hΔ, h⟩ := ih
    refine ⟨bdExLe (&(Fin.last k))
      (bdExLe (&(Fin.castSucc (Fin.last k))) (Δ.substBound (sigma1Shift2 k))),
      .bdExLe _ (.bdExLe _ (hΔ.substBound _)), fun v xs ↦ ?_⟩
    simp only [BoundedFormula.realize_ex, realize_bdExLe, realize_substBound, realize_sigma1Shift2,
      h, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨fun ⟨x, y, hxy⟩ ↦ ⟨max x y, x, le_max_left _ _, y, le_max_right _ _, hxy⟩,
      fun ⟨_, x, _, y, _, hxy⟩ ↦ ⟨x, y, hxy⟩⟩

private lemma realize_subst1 {L : Language} {M} [L.Structure M] {k} (φ : L.BoundedFormula Empty 1)
    (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl))
private lemma realize_subst2 {M} [Language.arithmetic.Structure M] {k}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl))
private lemma realize_subst3 {M} [Language.arithmetic.Structure M] {k}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl))
private lemma realize_isOrderDelta0_pair {M} [Language.arithmetic.Structure M] [M ⊨ theoryR]
    {Δ : Language.arithmetic.BoundedFormula Empty 2} (hΔ : Δ.IsOrderDelta0) (a b : ℕ) :
    Δ.Realize Empty.elim ![evalNumeral M a, evalNumeral M b] ↔ Δ.Realize Empty.elim ![a, b] := by
  have h := realize_isOrderDelta0_evalNumeral_iff (M := M) hΔ ![a, b]
  rwa [show (fun i ↦ evalNumeral M (![a, b] i)) = ![evalNumeral M a, evalNumeral M b] by
    ext i; fin_cases i <;> rfl] at h

private lemma realize_pairFormula_evalNumeral_iff {M} [Language.arithmetic.Structure M]
    [M ⊨ theoryR] (m n : ℕ) (p : M) :
    pairFormula.Realize Empty.elim ![evalNumeral M m, evalNumeral M n, p] ↔
      p = evalNumeral M (Nat.pair m n) := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  have hlt : (evalNumeral M m ≤ evalNumeral M n ∧ ¬ evalNumeral M n ≤ evalNumeral M m) ↔ m < n := by
    rw [leOfStructure_le_iff, leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff,
      evalNumeral_le_evalNumeral_iff]; omega
  have hle : evalNumeral M n ≤ evalNumeral M m ↔ n ≤ m := by
    rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
  rw [pairFormula_def]
  simp only [Term.lt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, Term.realize_le, BoundedFormula.realize_bdEqual, realize_add,
    realize_mul, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hm : ∀ a b : ℕ, evalNumeral M a * evalNumeral M b = evalNumeral M (a * b) := evalNumeral_mul
  have ha : ∀ a b : ℕ, evalNumeral M a + evalNumeral M b = evalNumeral M (a + b) := evalNumeral_add
  rw [hlt, hle, hm, ha, hm, ha, ha, Nat.pair]; split_ifs with h
  · exact ⟨fun h1 ↦ h1.elim And.right fun ⟨hl, _⟩ ↦ absurd hl (Nat.not_le_of_lt h),
      fun hp ↦ Or.inl ⟨h, hp⟩⟩
  · exact ⟨fun h1 ↦ h1.elim (fun ⟨hl, _⟩ ↦ (h hl).elim) And.right,
      fun hp ↦ Or.inr ⟨Nat.le_of_not_lt h, hp⟩⟩

/-- **Rosser Strong Representability in `theoryR` (entailment form)**. -/
theorem exists_strong_rep_entails_of_computablePred {P : ℕ → Prop} (hP : ComputablePred P) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 1,
      (∀ n : ℕ, P n → theoryR ⊨ᵇ φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))]) ∧
      (∀ n : ℕ, ¬ P n →
        theoryR ⊨ᵇ ∼(φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))])) := by
  obtain ⟨σ₁, hσ₁, hnat₁⟩ := exists_isOrderSigma1_of_rePred hP.to_re
  obtain ⟨σ₂, hσ₂, hnat₂⟩ := exists_isOrderSigma1_of_rePred hP.not.to_re
  obtain ⟨Δ₁, hΔ₁, hΔ₁_nat⟩ := isOrderSigma1_exists_isOrderDelta0_ex hσ₁
  obtain ⟨Δ₂, hΔ₂, hΔ₂_nat⟩ := isOrderSigma1_exists_isOrderDelta0_ex hσ₂
  have hP₁ : ∀ n : ℕ, P n ↔ ∃ p : ℕ, Δ₁.Realize Empty.elim ![n, p] := fun n ↦ by
    rw [← hnat₁ n, hΔ₁_nat Empty.elim (![n])]; simp only [fin_snoc_single]
  have hP₂ : ∀ n : ℕ, ¬ P n ↔ ∃ q : ℕ, Δ₂.Realize Empty.elim ![n, q] := fun n ↦ by
    rw [← hnat₂ n, hΔ₂_nat Empty.elim (![n])]; simp only [fin_snoc_single]
  let θ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (Δ₁ ⊓ bdAllLe (&1) (Δ₂.substBound ![&0, &2]).not)
  have hMθ : ∀ (M : Type) [Language.arithmetic.Structure M] [M ⊨ theoryR] (n : ℕ),
      (P n → (M ⊨ θ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))])) ∧
      (¬ P n → (M ⊨ ∼(θ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))]))) := by
    intro M _ _ n; let _ := leOfStructure M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not, hemp, realize_subst1,
      realize_natCast_eq_evalNumeral, θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_bdAllLe, realize_subst2, fin_snoc_single, fin_snoc_pair, realize_bvar_M,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨fun hn ↦ ?_, fun hn ⟨p, hp₁, hp₂⟩ ↦ ?_⟩
    · obtain ⟨p₀, hp₀⟩ := (hP₁ n).mp hn
      refine ⟨evalNumeral M p₀, (realize_isOrderDelta0_pair hΔ₁ n p₀).mpr hp₀, fun q hq hq₂ ↦ ?_⟩
      rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hq; obtain ⟨k, _, rfl⟩ := hq
      exact ((hP₂ n).mpr ⟨k, (realize_isOrderDelta0_pair hΔ₂ n k).mp hq₂⟩) hn
    · obtain ⟨q₀, hq₀⟩ := (hP₂ n).mp hn
      rcases relMap_le_evalNumeral_or (M := M) p q₀ with hle | hge
      · obtain ⟨k, _, rfl⟩ := (relMap_le_evalNumeral_iff p q₀).mp hle
        exact hn ((hP₁ n).mpr ⟨k, (realize_isOrderDelta0_pair hΔ₁ n k).mp hp₁⟩)
      · exact hp₂ (evalNumeral M q₀) (by rw [leOfStructure_le_iff]; exact hge)
          ((realize_isOrderDelta0_pair hΔ₂ n q₀).mpr hq₀)
  exact ⟨θ, fun n hn ↦ Theory.models_sentence_iff.mpr fun M ↦
      have _ : M ⊨ theoryR := M.is_model; (hMθ M n).1 hn,
    fun n hn ↦ Theory.models_sentence_iff.mpr fun M ↦
      have _ : M ⊨ theoryR := M.is_model; (hMθ M n).2 hn⟩

private lemma realize_of_strong_rep_entails {P : ℕ → Prop}
    {φ : Language.arithmetic.BoundedFormula Empty 1}
    (h1 : ∀ n, P n → theoryR ⊨ᵇ φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))])
    (h2 : ∀ n, ¬ P n → theoryR ⊨ᵇ ∼(φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))]))
    (M : Type*) [Language.arithmetic.Structure M] [M ⊨ theoryR] (n : ℕ) :
    φ.Realize Empty.elim ![evalNumeral M n] ↔ P n := by
  let _ : Nonempty M := ⟨evalNumeral M 0⟩
  refine ⟨fun hφ ↦ by_contra fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have hM := (h2 n hn).realize_sentence M
    rw [Sentence.realize_not, Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim, realize_subst1,
      realize_natCast_eq_evalNumeral] at hM; exact hM hφ
  · have hM := (h1 n hn).realize_sentence M
    rwa [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      realize_subst1, realize_natCast_eq_evalNumeral] at hM

universe w

/-- **Unary Strong Representability in `theoryR`**. -/
theorem exists_strong_rep_of_computablePred {P : ℕ → Prop} (hP : ComputablePred P) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 1,
      ∀ (M : Type w) [Language.arithmetic.Structure M] [M ⊨ theoryR] (n : ℕ),
        φ.Realize Empty.elim ![evalNumeral M n] ↔ P n :=
  let ⟨φ, h1, h2⟩ := exists_strong_rep_entails_of_computablePred hP
  ⟨φ, fun M _ _ n ↦ realize_of_strong_rep_entails h1 h2 M n⟩

/-- **Binary Strong Representability in `theoryR`**. -/
theorem exists_strong_rep₂_of_computablePred {P : ℕ × ℕ → Prop} (hP : ComputablePred P) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2,
      ∀ (M : Type w) [Language.arithmetic.Structure M] [M ⊨ theoryR] (m n : ℕ),
        φ.Realize Empty.elim ![evalNumeral M m, evalNumeral M n] ↔ P (m, n) := by
  let _ : DecidablePred P := hP.choose
  obtain ⟨ψ, h1, h2⟩ := exists_strong_rep_entails_of_computablePred
    (Computable.computablePred (hP.decide.comp Primrec.unpair.to_comp))
  refine ⟨∃' (pairFormula ⊓ ψ.substBound ![&2]), fun M _ _ m n ↦ ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1, fin_snoc_pair,
    realize_bvar_M, Matrix.cons_val_two, Matrix.tail_cons, realize_pairFormula_evalNumeral_iff]
  exact ⟨by rintro ⟨_, rfl, hψ⟩; simpa [Nat.unpair_pair] using
      (realize_of_strong_rep_entails h1 h2 M (Nat.pair m n)).mp hψ,
    fun hmn ↦ ⟨_, rfl, (realize_of_strong_rep_entails h1 h2 M (Nat.pair m n)).mpr
      (by simpa [Nat.unpair_pair])⟩⟩

/-- **Ternary Strong Representability in `theoryR`**. -/
theorem exists_strong_rep₃_of_computablePred {P : (ℕ × ℕ) × ℕ → Prop} (hP : ComputablePred P) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 3,
      ∀ (M : Type w) [Language.arithmetic.Structure M] [M ⊨ theoryR] (a b c : ℕ),
        φ.Realize Empty.elim ![evalNumeral M a, evalNumeral M b, evalNumeral M c] ↔
          P ((a, b), c) := by
  let _ : DecidablePred P := hP.choose
  obtain ⟨ψ, hψ⟩ := exists_strong_rep₂_of_computablePred.{w} (Computable.computablePred
    (hP.decide.comp ((Primrec.unpair.to_comp.comp Computable.fst).pair Computable.snd)))
  refine ⟨∃' (pairFormula.substBound ![&0, &1, &3] ⊓ ψ.substBound ![&3, &2]),
    fun M _ _ a b c ↦ ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst3, realize_subst2,
    fin_snoc_triple, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    realize_pairFormula_evalNumeral_iff]
  exact ⟨by rintro ⟨_, rfl, hψp⟩; simpa [Nat.unpair_pair] using (hψ M (Nat.pair a b) c).mp hψp,
    fun habc ↦ ⟨_, rfl, (hψ M (Nat.pair a b) c).mpr (by simpa [Nat.unpair_pair])⟩⟩

private lemma functional_rep_min_iff {M} [Language.arithmetic.Structure M] [M ⊨ theoryR]
    {P : ℕ → Prop} (v : ℕ) (y : M) (hP : ∀ k : ℕ, P k ↔ k = v) (P_eval : M → Prop)
    (hPeval : ∀ k : ℕ, P_eval (evalNumeral M k) ↔ P k) :
    (P_eval y ∧ ∀ z : M, Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![z, y] →
      z = y ∨ ¬ P_eval z) ↔ y = evalNumeral M v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hPy, hmin⟩; rcases relMap_le_evalNumeral_or y v with hle | hge
    · obtain ⟨k, _, rfl⟩ := (relMap_le_evalNumeral_iff y v).mp hle
      rw [(hP k).mp ((hPeval k).mp hPy)]
    · exact (hmin (evalNumeral M v) hge).elim Eq.symm fun hn ↦
        (hn ((hPeval v).mpr ((hP v).mpr rfl))).elim
  · rintro rfl; refine ⟨(hPeval v).mpr ((hP v).mpr rfl), fun z hz ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := (relMap_le_evalNumeral_iff z v).mp hz
    exact if hkv : k = v then Or.inl (congrArg _ hkv)
      else Or.inr fun hPk ↦ hkv ((hP k).mp ((hPeval k).mp hPk))

/-- **Unary Functional Representability in `theoryR`**. -/
theorem exists_functional_rep_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2,
      ∀ (M : Type w) [Language.arithmetic.Structure M] [M ⊨ theoryR] (n : ℕ) (y : M),
        φ.Realize Empty.elim ![evalNumeral M n, y] ↔ y = evalNumeral M (f n) := by
  obtain ⟨ψ, hψ⟩ := exists_strong_rep₂_of_computablePred.{w} (Computable.computablePred
    (Primrec.eq.decide.to_comp.comp (hf.comp Computable.fst) Computable.snd))
  refine ⟨ψ ⊓ bdAllLe (&1) ((&2 =' &1) ⊔ (ψ.substBound ![&0, &2]).not), fun M _ _ n y ↦ ?_⟩
  let _ := leOfStructure M
  simp only [BoundedFormula.realize_inf, realize_bdAllLe, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_not, realize_subst2, fin_snoc_pair,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact functional_rep_min_iff (f n) y (fun _ ↦ eq_comm)
    (fun z ↦ ψ.Realize Empty.elim ![evalNumeral M n, z]) (fun k ↦ hψ M n k)

/-- **Binary Functional Representability in `theoryR`**. -/
theorem exists_functional_rep₂_of_computable₂ {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 3,
      ∀ (M : Type w) [Language.arithmetic.Structure M] [M ⊨ theoryR] (a b : ℕ) (y : M),
        φ.Realize Empty.elim ![evalNumeral M a, evalNumeral M b, y] ↔
          y = evalNumeral M (f a b) := by
  obtain ⟨ψ, hψ⟩ := exists_strong_rep₃_of_computablePred.{w} (Computable.computablePred
    (Primrec.eq.decide.to_comp.comp
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      Computable.snd))
  refine ⟨ψ ⊓ bdAllLe (&2) ((&3 =' &2) ⊔ (ψ.substBound ![&0, &1, &3]).not),
    fun M _ _ a b y ↦ ?_⟩
  let _ := leOfStructure M
  simp only [BoundedFormula.realize_inf, realize_bdAllLe, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_not, realize_subst3, fin_snoc_triple,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact functional_rep_min_iff (f a b) y (fun _ ↦ eq_comm)
    (fun z ↦ ψ.Realize Empty.elim ![evalNumeral M a, evalNumeral M b, z]) (fun k ↦ hψ M a b k)
end FirstOrder.Arithmetic

/-! ### 3. Syntactic Validity, Quotient Models, and Theory Interpretability -/

namespace FirstOrder.Language
open BoundedFormula

section SyntacticValidityAndQuotients
universe u v u' v' u₁ v₁ w w'
variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L₁ : Language.{u₁, v₁}}

namespace SyntacticInterpretation

/-- Semantic validity predicate `I.ValidIn M` for domain, equivalence, functions, and relations. -/
def ValidIn (I : L.SyntacticInterpretation L') (M : Type w) [L.Structure M] : Prop :=
  (I.domSet M).Nonempty ∧ Equivalence (I.EquivRel M) ∧
  (∀ {m} (f : L'.Functions m) (zs : Fin m → M), (∀ i, zs i ∈ I.domSet M) →
    ∃ y ∈ I.domSet M, (I.funFormula f).Realize (Sum.elim zs fun _ ↦ y) default) ∧
  (∀ {m} (f : L'.Functions m) (zs : Fin m → M), (∀ i, zs i ∈ I.domSet M) →
    ∀ {y₁ y₂}, y₁ ∈ I.domSet M → y₂ ∈ I.domSet M →
      (I.funFormula f).Realize (Sum.elim zs fun _ ↦ y₁) default →
      (I.funFormula f).Realize (Sum.elim zs fun _ ↦ y₂) default →
      I.eqFormula.Realize (Fin.cases y₁ fun _ ↦ y₂) default) ∧
  (∀ {m} (f : L'.Functions m) (zs₁ zs₂ : Fin m → M) (y₁ y₂ : M),
    (∀ i, zs₁ i ∈ I.domSet M) → (∀ i, zs₂ i ∈ I.domSet M) →
    y₁ ∈ I.domSet M → y₂ ∈ I.domSet M →
    (∀ i, I.eqFormula.Realize (Fin.cases (zs₁ i) fun _ ↦ zs₂ i) default) →
    I.eqFormula.Realize (Fin.cases y₁ fun _ ↦ y₂) default →
    (I.funFormula f).Realize (Sum.elim zs₁ fun _ ↦ y₁) default →
    (I.funFormula f).Realize (Sum.elim zs₂ fun _ ↦ y₂) default) ∧
  (∀ {m} (R : L'.Relations m) (zs₁ zs₂ : Fin m → M),
    (∀ i, zs₁ i ∈ I.domSet M) → (∀ i, zs₂ i ∈ I.domSet M) →
    (∀ i, I.eqFormula.Realize (Fin.cases (zs₁ i) fun _ ↦ zs₂ i) default) →
    (I.relFormula R).Realize zs₁ default → (I.relFormula R).Realize zs₂ default)
theorem validIn_def (I : L.SyntacticInterpretation L') (M : Type w) [L.Structure M] :
    I.ValidIn M = ((I.domSet M).Nonempty ∧ Equivalence (I.EquivRel M) ∧
      (∀ {m} (f : L'.Functions m) (zs : Fin m → M), (∀ i, zs i ∈ I.domSet M) →
        ∃ y ∈ I.domSet M, (I.funFormula f).Realize (Sum.elim zs fun _ ↦ y) default) ∧
      (∀ {m} (f : L'.Functions m) (zs : Fin m → M), (∀ i, zs i ∈ I.domSet M) →
        ∀ {y₁ y₂}, y₁ ∈ I.domSet M → y₂ ∈ I.domSet M →
          (I.funFormula f).Realize (Sum.elim zs fun _ ↦ y₁) default →
          (I.funFormula f).Realize (Sum.elim zs fun _ ↦ y₂) default →
          I.eqFormula.Realize (Fin.cases y₁ fun _ ↦ y₂) default) ∧
      (∀ {m} (f : L'.Functions m) (zs₁ zs₂ : Fin m → M) (y₁ y₂ : M),
        (∀ i, zs₁ i ∈ I.domSet M) → (∀ i, zs₂ i ∈ I.domSet M) →
        y₁ ∈ I.domSet M → y₂ ∈ I.domSet M →
        (∀ i, I.eqFormula.Realize (Fin.cases (zs₁ i) fun _ ↦ zs₂ i) default) →
        I.eqFormula.Realize (Fin.cases y₁ fun _ ↦ y₂) default →
        (I.funFormula f).Realize (Sum.elim zs₁ fun _ ↦ y₁) default →
        (I.funFormula f).Realize (Sum.elim zs₂ fun _ ↦ y₂) default) ∧
      (∀ {m} (R : L'.Relations m) (zs₁ zs₂ : Fin m → M),
        (∀ i, zs₁ i ∈ I.domSet M) → (∀ i, zs₂ i ∈ I.domSet M) →
        (∀ i, I.eqFormula.Realize (Fin.cases (zs₁ i) fun _ ↦ zs₂ i) default) →
        (I.relFormula R).Realize zs₁ default → (I.relFormula R).Realize zs₂ default)) := rfl

section ValidModel
variable {I : L.SyntacticInterpretation L'} {M : Type w} [L.Structure M]

/-- Domain nonemptiness extracted from `I.ValidIn M`. -/
theorem ValidIn.nonempty (hV : I.ValidIn M) : (I.domSet M).Nonempty := hV.1
/-- Equivalence of `I.EquivRel M` on `I.InterpretedDomain M` extracted from `I.ValidIn M`. -/
theorem ValidIn.equivalence (hV : I.ValidIn M) : Equivalence (I.EquivRel M) := hV.2.1

/-- Canonical total projection `M → I.InterpretedQuotient M hV.equivalence`. -/
noncomputable def ValidIn.proj (hV : I.ValidIn M) (a : M) :
    I.InterpretedQuotient M hV.equivalence := by
  classical exact if ha : a ∈ I.domSet M then I.quotientMk hV.equivalence ⟨a, ha⟩
    else I.quotientMk hV.equivalence ⟨hV.nonempty.some, hV.nonempty.some_mem⟩
@[simp, grind =] theorem ValidIn.proj_of_mem (hV : I.ValidIn M) {a : M} (ha : a ∈ I.domSet M) :
    hV.proj a = I.quotientMk hV.equivalence ⟨a, ha⟩ := by simp [ValidIn.proj, ha]
@[grind =] theorem ValidIn.proj_coe (hV : I.ValidIn M) (x : I.InterpretedDomain M) :
    hV.proj x.val = I.quotientMk hV.equivalence x := by simp [ValidIn.proj, x.property]

/-- Induced `L'`-structure on `I.InterpretedQuotient M hV.equivalence` from `hV : I.ValidIn M`. -/
@[instance_reducible] noncomputable def ValidIn.quotientStructure (hV : I.ValidIn M) :
    L'.Structure (I.InterpretedQuotient M hV.equivalence) where
  funMap {m} f qs := by
    classical
    have hex := hV.2.2.1 f (fun i ↦ (Quotient.out (qs i)).val) (fun i ↦ (Quotient.out
        (qs i)).property)
    exact I.quotientMk hV.equivalence ⟨hex.choose, hex.choose_spec.1⟩
  RelMap {m} R qs := (I.relFormula R).Realize (fun i ↦ (Quotient.out (qs i)).val) default

/-- Under `hV : I.ValidIn M`, `I` interprets `hV.quotientStructure` inside `M` along `hV.proj`. -/
theorem ValidIn.interprets_quotient (hV : I.ValidIn M) :
    @Interprets L L' I M _
      (I.InterpretedQuotient M hV.equivalence) hV.quotientStructure hV.proj := by
  let _ : L'.Structure (I.InterpretedQuotient M hV.equivalence) := hV.quotientStructure
  refine ⟨fun b ↦ let ⟨x, hx⟩ := Quotient.exists_rep b; ⟨x.val, x.property, hx ▸ hV.proj_coe x⟩,
    fun {a₁ a₂} ha₁ ha₂ ↦ by rw [hV.proj_of_mem ha₁, hV.proj_of_mem ha₂, quotientMk_eq_iff]; rfl,
    fun {m} f zs y hzs hy ↦ ?_, fun {m} R zs hzs ↦ ?_⟩
  · let zs' : Fin m → M := fun i ↦ (Quotient.out (hV.proj (zs i))).val
    have hzs' : ∀ i, zs' i ∈ I.domSet M := fun i ↦ (Quotient.out (hV.proj (zs i))).property
    have heq_zs : ∀ i, I.EquivRel M ⟨zs' i, hzs' i⟩ ⟨zs i, hzs i⟩ := fun i ↦
      (quotientMk_eq_iff I hV.equivalence).mp <| by
        change Quotient.mk _ _ = _; rw [Quotient.out_eq, hV.proj_of_mem (hzs i)]
    have hex := hV.2.2.1 f zs' hzs'
    change _ ↔ I.quotientMk hV.equivalence ⟨hex.choose, hex.choose_spec.1⟩ = hV.proj y
    rw [hV.proj_of_mem hy, quotientMk_eq_iff]
    exact ⟨fun hfun ↦ hV.2.2.2.1 f zs' hzs' hex.choose_spec.1 hy hex.choose_spec.2
        (hV.2.2.2.2.1 f zs zs' y y hzs hzs' hy hy (fun i ↦ hV.equivalence.symm (heq_zs i))
          (hV.equivalence.refl ⟨y, hy⟩) hfun),
      fun heq ↦ hV.2.2.2.2.1 f zs' zs hex.choose y hzs' hzs hex.choose_spec.1 hy heq_zs heq
        hex.choose_spec.2⟩
  · let zs' : Fin m → M := fun i ↦ (Quotient.out (hV.proj (zs i))).val
    have hzs' : ∀ i, zs' i ∈ I.domSet M := fun i ↦ (Quotient.out (hV.proj (zs i))).property
    have heq_zs : ∀ i, I.EquivRel M ⟨zs i, hzs i⟩ ⟨zs' i, hzs' i⟩ := fun i ↦
      (quotientMk_eq_iff I hV.equivalence).mp <| by
        change _ = Quotient.mk _ _; rw [Quotient.out_eq, hV.proj_of_mem (hzs i)]
    exact ⟨hV.2.2.2.2.2 R zs zs' hzs hzs' heq_zs,
      hV.2.2.2.2.2 R zs' zs hzs' hzs fun i ↦ hV.equivalence.symm (heq_zs i)⟩

/-- Every semantic interpretation `I.Interprets M N π` into nonempty `N` witnesses `I.ValidIn M`. -/
theorem Interprets.validIn {N : Type w'} [Nonempty N] [L'.Structure N] {π : M → N}
    (hI : I.Interprets M N π) : I.ValidIn M := by
  refine ⟨let ⟨b⟩ := ‹Nonempty N›; let ⟨a, ha, _⟩ := hI.surjOn_dom b; ⟨a, ha⟩,
    hI.equivalence_equivRel, ?_, ?_, ?_, ?_⟩
  · intro m f zs hzs; obtain ⟨y, hy, hyπ⟩ := hI.surjOn_dom (Structure.funMap f (π ∘ zs))
    exact ⟨y, hy, (hI.funFormula_iff f zs y hzs hy).mpr hyπ.symm⟩
  · intro m f zs hzs y₁ y₂ hy₁ hy₂ h₁ h₂
    exact (hI.eqFormula_iff hy₁ hy₂).mpr
      (((hI.funFormula_iff f zs y₁ hzs hy₁).mp h₁).symm.trans
        ((hI.funFormula_iff f zs y₂ hzs hy₂).mp h₂))
  · intro m f zs₁ zs₂ y₁ y₂ hzs₁ hzs₂ hy₁ hy₂ heq_zs heq_y h₁
    rw [hI.funFormula_iff f zs₁ y₁ hzs₁ hy₁] at h₁; rw [hI.funFormula_iff f zs₂ y₂ hzs₂ hy₂]
    rwa [← (funext fun i ↦ (hI.eqFormula_iff (hzs₁ i) (hzs₂ i)).mp (heq_zs i) : π ∘ zs₁ = π ∘ zs₂),
      ← (hI.eqFormula_iff hy₁ hy₂).mp heq_y]
  · intro m R zs₁ zs₂ hzs₁ hzs₂ heq_zs h₁
    rw [hI.relFormula_iff R zs₁ hzs₁] at h₁; rw [hI.relFormula_iff R zs₂ hzs₂]
    rwa [← (funext fun i ↦ (hI.eqFormula_iff (hzs₁ i) (hzs₂ i)).mp (heq_zs i) : π ∘ zs₁ = π ∘ zs₂)]
end ValidModel

private lemma realize_domAt {M : Type w} [L.Structure M] {k} (I : L.SyntacticInterpretation L')
    (i : Fin k) (xs : Fin k → M) :
    (relabelVars (fun _ ↦ Sum.inr i) I.domFormula).Realize Empty.elim xs ↔ xs i ∈ I.domSet M := by
  rw [realize_relabelVars, mem_domSet_iff]; rfl
private lemma realize_eqAt {M : Type w} [L.Structure M] {k} (I : L.SyntacticInterpretation L')
    (i j : Fin k) (xs : Fin k → M) :
    (relabelVars (Fin.cases (Sum.inr i) fun _ ↦ Sum.inr j) I.eqFormula).Realize Empty.elim xs ↔
      I.eqFormula.Realize (Fin.cases (xs i) fun _ ↦ xs j) default := by
  rw [realize_relabelVars]
  exact iff_of_eq (congrArg (I.eqFormula.Realize · default)
    (funext fun u ↦ Fin.cases rfl (fun _ ↦ rfl) u))
private lemma realize_funAt {M : Type w} [L.Structure M] {k m} (I : L.SyntacticInterpretation L')
    (f : L'.Functions m) (zs : Fin m → Fin k) (y : Fin k) (xs : Fin k → M) :
    (relabelVars (Sum.elim (fun i ↦ Sum.inr (zs i)) fun _ ↦ Sum.inr y)
        (I.funFormula f)).Realize Empty.elim xs ↔
      (I.funFormula f).Realize (Sum.elim (xs ∘ zs) fun _ ↦ xs y) default := by
  rw [realize_relabelVars]
  exact iff_of_eq (congrArg ((I.funFormula f).Realize · default)
    (funext fun | .inl _ => rfl | .inr _ => rfl))
private lemma realize_relAt {M : Type w} [L.Structure M] {k m} (I : L.SyntacticInterpretation L')
    (R : L'.Relations m) (zs : Fin m → Fin k) (xs : Fin k → M) :
    (relabelVars (fun i ↦ Sum.inr (zs i)) (I.relFormula R)).Realize Empty.elim xs ↔
      (I.relFormula R).Realize (xs ∘ zs) default := by rw [realize_relabelVars]; rfl

/-- First-order theory `I.validityTheory : L.Theory` expressing `I.ValidIn M`. -/
def validityTheory (I : L.SyntacticInterpretation L') : L.Theory :=
  let dAt : ∀ {k}, Fin k → L.BoundedFormula Empty k :=
    fun i ↦ relabelVars (fun _ ↦ Sum.inr i) I.domFormula
  let eAt : ∀ {k}, Fin k → Fin k → L.BoundedFormula Empty k :=
    fun i j ↦ relabelVars (Fin.cases (Sum.inr i) fun _ ↦ Sum.inr j) I.eqFormula
  let fAt : ∀ {k m}, L'.Functions m → (Fin m → Fin k) → Fin k → L.BoundedFormula Empty k :=
    fun f zs y ↦ relabelVars (Sum.elim (fun i ↦ Sum.inr (zs i)) fun _ ↦ Sum.inr y) (I.funFormula f)
  let rAt : ∀ {k m}, L'.Relations m → (Fin m → Fin k) → L.BoundedFormula Empty k :=
    fun R zs ↦ relabelVars (fun i ↦ Sum.inr (zs i)) (I.relFormula R)
  ({ ∃' (dAt (0 : Fin 1)), ∀' (dAt (0 : Fin 1) ⟹ eAt 0 0),
     ∀' ∀' ((dAt (0 : Fin 2) ⊓ dAt 1 ⊓ eAt 0 1) ⟹ eAt 1 0),
     ∀' ∀' ∀' ((dAt (0 : Fin 3) ⊓ dAt 1 ⊓ dAt 2 ⊓ eAt 0 1 ⊓ eAt 1 2) ⟹ eAt 0 2) } :
      Set L.Sentence) ∪
  { σ | ∃ (m : ℕ) (f : L'.Functions m), σ = (listInf (List.ofFn fun i : Fin m ↦ dAt i) ⟹
      ∃' (dAt (Fin.last m) ⊓ fAt f Fin.castSucc (Fin.last m))).alls } ∪
  { σ | ∃ (m : ℕ) (f : L'.Functions m),
    σ = ((listInf (List.ofFn fun i : Fin m ↦ dAt (Fin.castAdd 2 i)) ⊓
        dAt (Fin.last m).castSucc ⊓ dAt (Fin.last (m + 1)) ⊓
        fAt f (Fin.castAdd 2) (Fin.last m).castSucc ⊓ fAt f (Fin.castAdd 2) (Fin.last (m + 1))) ⟹
      eAt (Fin.last m).castSucc (Fin.last (m + 1))).alls } ∪
  { σ | ∃ (m : ℕ) (f : L'.Functions m),
    σ = ((listInf (List.ofFn fun i : Fin m ↦ dAt (Fin.castAdd (m + 2) i)) ⊓
        listInf (List.ofFn fun i : Fin m ↦ dAt (Fin.castAdd 2 (Fin.natAdd m i))) ⊓
        dAt (Fin.last (m + m)).castSucc ⊓ dAt (Fin.last (m + m + 1)) ⊓
        listInf (List.ofFn fun i : Fin m ↦
          eAt (Fin.castAdd (m + 2) i) (Fin.castAdd 2 (Fin.natAdd m i))) ⊓
        eAt (Fin.last (m + m)).castSucc (Fin.last (m + m + 1)) ⊓
        fAt f (Fin.castAdd (m + 2)) (Fin.last (m + m)).castSucc) ⟹
      fAt f (fun i ↦ Fin.castAdd 2 (Fin.natAdd m i)) (Fin.last (m + m + 1))).alls } ∪
  { σ | ∃ (m : ℕ) (R : L'.Relations m),
    σ = ((listInf (List.ofFn fun i : Fin m ↦ dAt (Fin.castAdd m i)) ⊓
        listInf (List.ofFn fun i : Fin m ↦ dAt (Fin.natAdd m i)) ⊓
        listInf (List.ofFn fun i : Fin m ↦ eAt (Fin.castAdd m i) (Fin.natAdd m i)) ⊓
        rAt R (Fin.castAdd m)) ⟹ rAt R (Fin.natAdd m)).alls }

private lemma fun_split_pair {M : Type w} {m} (zs : Fin m → M) (y₁ y₂ : M) :
    ∃ xs : Fin (m + 2) → M, (xs ∘ Fin.castAdd 2 = zs) ∧
      xs (Fin.last m).castSucc = y₁ ∧ xs (Fin.last (m + 1)) = y₂ :=
  ⟨fun i ↦ if h : i.val < m then zs ⟨i.val, h⟩ else if i.val = m then y₁ else y₂,
    funext fun i ↦ by simp [i.isLt], by simp, by simp⟩
private lemma fun_split_quad {M : Type w} {m} (zs₁ zs₂ : Fin m → M) (y₁ y₂ : M) :
    ∃ xs : Fin (m + m + 2) → M, (xs ∘ Fin.castAdd (m + 2) = zs₁) ∧
      (xs ∘ (fun i ↦ Fin.castAdd 2 (Fin.natAdd m i)) = zs₂) ∧
      xs (Fin.last (m + m)).castSucc = y₁ ∧ xs (Fin.last (m + m + 1)) = y₂ :=
  ⟨fun i ↦ if h₁ : i.val < m then zs₁ ⟨i.val, h₁⟩ else if h₂ : i.val < m + m then
      zs₂ ⟨i.val - m, by omega⟩ else if i.val = m + m then y₁ else y₂,
    funext fun i ↦ by simp [i.isLt], funext fun _ ↦ by simp, by simp [show ¬ m + m < m by omega],
    by simp [show ¬ m + m + 1 < m by omega, show ¬ m + m + 1 < m + m by omega]⟩
private lemma rel_split_pair {M : Type w} {m} (zs₁ zs₂ : Fin m → M) :
    ∃ xs : Fin (m + m) → M, (xs ∘ Fin.castAdd m = zs₁) ∧ (xs ∘ Fin.natAdd m = zs₂) :=
  ⟨fun i ↦ if h : i.val < m then zs₁ ⟨i.val, h⟩ else zs₂ ⟨i.val - m, by omega⟩,
    funext fun i ↦ by simp [i.isLt], funext fun _ ↦ by simp⟩

theorem models_validityTheory_iff (I : L.SyntacticInterpretation L') (M : Type w)
    [L.Structure M] : (M ⊨ I.validityTheory) ↔ I.ValidIn M := by
  rw [validityTheory, Theory.model_iff]
  change (∀ σ ∈ (_ : Set L.Sentence) ∪ _ ∪ _ ∪ _ ∪ _, M ⊨ σ) ↔ I.ValidIn M
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  refine ⟨fun hm ↦ ?_, ?_⟩
  · have h0 : ∀ σ ∈ ({_, _, _, _} : Set L.Sentence), M ⊨ σ := fun σ hσ ↦
      hm σ (Or.inl (Or.inl (Or.inl (Or.inl hσ))))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_domAt, realize_eqAt] at h0
    refine ⟨h0.1, ⟨fun x ↦ h0.2.1 x.val x.property, fun {x y} h ↦ h0.2.2.1 x.val y.val
        ⟨⟨x.property, y.property⟩, h⟩,
        fun {x y z} h1 h2 ↦ h0.2.2.2 x.val y.val z.val ⟨⟨⟨⟨x.property, y.property⟩, z.property⟩,
            h1⟩, h2⟩⟩, ?_, ?_, ?_, ?_⟩
    · intro m f zs hzs; have h := hm _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨m, f, rfl⟩))))
      rw [Sentence.realize_alls] at h; have hz := h zs
      simp only [BoundedFormula.realize_imp, realize_listInf, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_domAt, realize_funAt, Fin.snoc_last] at hz
      obtain ⟨y, hy, hfun⟩ := hz hzs
      exact ⟨y, hy, by simpa [show Fin.snoc zs y ∘ Fin.castSucc = zs by ext i; simp] using hfun⟩
    · intro m f zs hzs y₁ y₂ hy₁ hy₂ h₁ h₂; obtain ⟨xs, hxs, hy1, hy2⟩ := fun_split_pair zs y₁ y₂
      have h := hm _ (Or.inl (Or.inl (Or.inr ⟨m, f, rfl⟩))); rw [Sentence.realize_alls] at h
      have hxs' := h xs; have hxs₀ : ∀ i : Fin m, xs (Fin.castAdd 2 i) = zs i := congrFun hxs
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_listInf,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_funAt,
        realize_eqAt, hxs, hxs₀, hy1, hy2] at hxs'
      exact hxs' ⟨⟨⟨⟨hzs, hy₁⟩, hy₂⟩, h₁⟩, h₂⟩
    · intro m f zs₁ zs₂ y₁ y₂ hzs₁ hzs₂ hy₁ hy₂ heq_zs heq_y h₁
      obtain ⟨xs, hxs₁, hxs₂, hy1, hy2⟩ := fun_split_quad zs₁ zs₂ y₁ y₂
      have h := hm _ (Or.inl (Or.inr ⟨m, f, rfl⟩)); rw [Sentence.realize_alls] at h
      have hxs' := h xs; have h1 : ∀ i : Fin m, xs (Fin.castAdd (m + 2) i) = zs₁ i := congrFun hxs₁
      have h2 : ∀ i : Fin m, xs (Fin.castAdd 2 (Fin.natAdd m i)) = zs₂ i := congrFun hxs₂
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_listInf,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_eqAt,
        realize_funAt, hxs₁, hxs₂, h1, h2, hy1, hy2] at hxs'
      exact hxs' ⟨⟨⟨⟨⟨⟨hzs₁, hzs₂⟩, hy₁⟩, hy₂⟩, heq_zs⟩, heq_y⟩, h₁⟩
    · intro m R zs₁ zs₂ hzs₁ hzs₂ heq_zs h₁; obtain ⟨xs, hxs₁, hxs₂⟩ := rel_split_pair zs₁ zs₂
      have h := hm _ (Or.inr ⟨m, R, rfl⟩); rw [Sentence.realize_alls] at h; have hxs' := h xs
      have h1 : ∀ i : Fin m, xs (Fin.castAdd m i) = zs₁ i := congrFun hxs₁
      have h2 : ∀ i : Fin m, xs (Fin.natAdd m i) = zs₂ i := congrFun hxs₂
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_listInf,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_eqAt,
        realize_relAt, hxs₁, hxs₂, h1, h2] at hxs'
      exact hxs' ⟨⟨⟨hzs₁, hzs₂⟩, heq_zs⟩, h₁⟩
  · rintro hV σ ((((h | ⟨m, f, rfl⟩) | ⟨m, f, rfl⟩) | ⟨m, f, rfl⟩) | ⟨m, R, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        simp only [Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_ex,
          BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          realize_domAt, realize_eqAt]
      · exact hV.1
      · exact fun x hx ↦ hV.2.1.refl ⟨x, hx⟩
      · exact fun x y ⟨⟨hx, hy⟩, hxy⟩ ↦ hV.2.1.symm (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy
      · exact fun x y z ⟨⟨⟨⟨hx, hy⟩, hz⟩, h1⟩, h2⟩ ↦
          hV.2.1.trans (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨z, hz⟩) h1 h2
    · rw [Sentence.realize_alls]; intro zs
      simp only [BoundedFormula.realize_imp, realize_listInf, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_domAt, realize_funAt, Fin.snoc_last]
      intro hzs; obtain ⟨y, hy, hfun⟩ := hV.2.2.1 f zs hzs
      exact ⟨y, hy, by simpa [show Fin.snoc zs y ∘ Fin.castSucc = zs by ext i; simp] using hfun⟩
    · rw [Sentence.realize_alls]; intro xs
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_listInf,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_funAt,
        realize_eqAt]
      exact fun ⟨⟨⟨⟨hzs, hy₁⟩, hy₂⟩, h₁⟩, h₂⟩ ↦ hV.2.2.2.1 f _ hzs hy₁ hy₂ h₁ h₂
    · rw [Sentence.realize_alls]; intro xs
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_listInf,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_eqAt,
        realize_funAt]
      exact fun ⟨⟨⟨⟨⟨⟨hzs₁, hzs₂⟩, hy₁⟩, hy₂⟩, heq_zs⟩, heq_y⟩, h₁⟩ ↦
        hV.2.2.2.2.1 f _ _ _ _ hzs₁ hzs₂ hy₁ hy₂ heq_zs heq_y h₁
    · rw [Sentence.realize_alls]; intro xs
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_listInf,
        List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_domAt, realize_eqAt,
        realize_relAt]
      exact fun ⟨⟨⟨hzs₁, hzs₂⟩, heq_zs⟩, h₁⟩ ↦ hV.2.2.2.2.2 R _ _ hzs₁ hzs₂ heq_zs h₁

/-- Lifts a syntactic interpretation `I : L.SyntacticInterpretation L'` along `g : L →ᴸ L₁`. -/
def onLHom (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁) : L₁.SyntacticInterpretation L' :=
  ⟨g.onBoundedFormula I.domFormula, g.onBoundedFormula I.eqFormula,
    fun f ↦ g.onBoundedFormula (I.funFormula f), fun R ↦ g.onBoundedFormula (I.relFormula R)⟩
theorem onLHom_def (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁) :
    I.onLHom g = ⟨g.onBoundedFormula I.domFormula, g.onBoundedFormula I.eqFormula,
      fun f ↦ g.onBoundedFormula (I.funFormula f),
      fun R ↦ g.onBoundedFormula (I.relFormula R)⟩ := rfl
@[simp, grind =] theorem onLHom_domFormula (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁) :
    (I.onLHom g).domFormula = g.onBoundedFormula I.domFormula := rfl
@[simp, grind =] theorem onLHom_eqFormula (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁) :
    (I.onLHom g).eqFormula = g.onBoundedFormula I.eqFormula := rfl
@[simp, grind =] theorem onLHom_funFormula (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁)
    {m} (f : L'.Functions m) : (I.onLHom g).funFormula f = g.onBoundedFormula (I.funFormula f) :=
  rfl
@[simp, grind =] theorem onLHom_relFormula (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁)
    {m} (R : L'.Relations m) : (I.onLHom g).relFormula R = g.onBoundedFormula (I.relFormula R) :=
  rfl

private lemma onBoundedFormula_exs {α} (g : L →ᴸ L₁) :
    ∀ {n} (φ : L.BoundedFormula α n), g.onBoundedFormula φ.exs = (g.onBoundedFormula φ).exs
  | 0, _ => rfl | _ + 1, φ => onBoundedFormula_exs g φ.ex
private lemma onBoundedFormula_alls {α} (g : L →ᴸ L₁) :
    ∀ {n} (φ : L.BoundedFormula α n), g.onBoundedFormula φ.alls = (g.onBoundedFormula φ).alls
  | 0, _ => rfl | _ + 1, φ => onBoundedFormula_alls g φ.all
private lemma onBoundedFormula_listInf_ofFn {α k n} (g : L →ᴸ L₁)
    (fs : Fin n → L.BoundedFormula α k) :
    g.onBoundedFormula (listInf (List.ofFn fs)) =
      listInf (List.ofFn fun i ↦ g.onBoundedFormula (fs i)) := by
  have h : ∀ l : List (L.BoundedFormula α k),
      g.onBoundedFormula (listInf l) = listInf (l.map g.onBoundedFormula) := fun l ↦ by
    induction l with | nil => rfl | cons a as ih => exact congrArg (g.onBoundedFormula a ⊓ ·) ih
  rw [h, List.map_ofFn]; rfl
private lemma onLHom_listInf_guard {γ β n} (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁)
    (d : Fin n → Fin 1 → γ ⊕ Fin n) (p : Fin n → β → γ ⊕ Fin n) (ψ : Fin n → L.BoundedFormula β 0)
    (ψ₁ : Fin n → L₁.BoundedFormula β 0) (hψ : ∀ i, ψ₁ i = g.onBoundedFormula (ψ i)) :
    listInf (List.ofFn fun i : Fin n ↦
        relabelVars (d i) (I.onLHom g).domFormula ⊓ relabelVars (p i) (ψ₁ i)) =
      g.onBoundedFormula (listInf (List.ofFn fun i : Fin n ↦
        relabelVars (d i) I.domFormula ⊓ relabelVars (p i) (ψ i))) := by
  rw [onBoundedFormula_listInf_ofFn]; refine congrArg (listInf ∘ List.ofFn) (funext fun i ↦ ?_)
  change relabelVars _ _ ⊓ relabelVars _ _ =
    g.onBoundedFormula (relabelVars _ _) ⊓ g.onBoundedFormula (relabelVars _ _)
  rw [LHom.onBoundedFormula_relabelVars, LHom.onBoundedFormula_relabelVars, onLHom_domFormula, hψ i]
private lemma onLHom_termFormulaEx {γ} (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁)
    (t : L'.Term γ) : (I.onLHom g).termFormulaEx t = g.onBoundedFormula (I.termFormulaEx t) := by
  induction t with
  | var x =>
    rw [termFormulaEx_var, termFormulaEx_var, onLHom_eqFormula, LHom.onBoundedFormula_relabelVars]
  | @func m f ts ih =>
    rw [termFormulaEx_func, termFormulaEx_func, onBoundedFormula_exs]
    exact congrArg BoundedFormula.exs (congrArg₂ (· ⊓ ·)
      (onLHom_listInf_guard I g (fun i _ ↦ Sum.inr i)
        (fun i ↦ Sum.elim (fun x ↦ Sum.inl (Sum.inl x)) fun _ ↦ Sum.inr i)
        (fun i ↦ I.termFormulaEx (ts i)) (fun i ↦ (I.onLHom g).termFormulaEx (ts i)) ih)
      (by rw [LHom.onBoundedFormula_relabelVars, onLHom_funFormula]))

/-- Translating a bounded formula along `I.onLHom g` commutes with `g.onBoundedFormula`. -/
theorem onLHom_translateFormula {α} (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁) (b : Bool) {k}
    (φ : L'.BoundedFormula α k) :
    (I.onLHom g).translateFormula b φ = g.onBoundedFormula (I.translateFormula b φ) := by
  have htEx : ∀ {γ r} (ts : Fin r → L'.Term γ) (θ : L.BoundedFormula (Fin r) 0),
      (I.onLHom g).tupleFormulaEx ts (g.onBoundedFormula θ) =
        g.onBoundedFormula (I.tupleFormulaEx ts θ) := fun ts θ ↦ by
    rw [tupleFormulaEx_def, tupleFormulaEx_def, onBoundedFormula_exs]
    exact congrArg BoundedFormula.exs (congrArg₂ (· ⊓ ·)
      (onLHom_listInf_guard I g (fun i _ ↦ Sum.inr i) (fun i ↦ Sum.elim Sum.inl fun _ ↦ Sum.inr i)
        (fun i ↦ I.termFormulaEx (ts i)) (fun i ↦ (I.onLHom g).termFormulaEx (ts i))
        (fun i ↦ onLHom_termFormulaEx I g (ts i))) (by rw [LHom.onBoundedFormula_relabelVars]))
  have htAll : ∀ {γ r} (ts : Fin r → L'.Term γ) (θ : L.BoundedFormula (Fin r) 0),
      (I.onLHom g).tupleFormulaAll ts (g.onBoundedFormula θ) =
        g.onBoundedFormula (I.tupleFormulaAll ts θ) := fun ts θ ↦ by
    rw [tupleFormulaAll_def, tupleFormulaAll_def, onBoundedFormula_alls]
    exact congrArg BoundedFormula.alls (congrArg₂ (· ⟹ ·)
      (onLHom_listInf_guard I g (fun i _ ↦ Sum.inr i) (fun i ↦ Sum.elim Sum.inl fun _ ↦ Sum.inr i)
        (fun i ↦ I.termFormulaEx (ts i)) (fun i ↦ (I.onLHom g).termFormulaEx (ts i))
        (fun i ↦ onLHom_termFormulaEx I g (ts i))) (by rw [LHom.onBoundedFormula_relabelVars]))
  induction φ generalizing b with
  | falsum => cases b <;> rfl
  | equal t₁ t₂ => cases b with
    | false => rw [translateFormula_equal_false, translateFormula_equal_false, onLHom_eqFormula,
        htEx, LHom.onBoundedFormula_relabelVars]
    | true => rw [translateFormula_equal_true, translateFormula_equal_true, onLHom_eqFormula,
        htAll, LHom.onBoundedFormula_relabelVars]
  | rel R ts => cases b with
    | false => rw [translateFormula_rel_false, translateFormula_rel_false, onLHom_relFormula,
        htEx, LHom.onBoundedFormula_relabelVars]
    | true => rw [translateFormula_rel_true, translateFormula_rel_true, onLHom_relFormula,
        htAll, LHom.onBoundedFormula_relabelVars]
  | imp f₁ f₂ ih₁ ih₂ => exact congrArg₂ (· ⟹ ·) (ih₁ (!b)) (ih₂ b)
  | @all k f ih =>
    rw [translateFormula_all, translateFormula_all]
    change ∀' (relabelVars (fun _ ↦ Sum.inr (Fin.last k)) (I.onLHom g).domFormula ⟹
        (I.onLHom g).translateFormula b f) =
      ∀' (g.onBoundedFormula (relabelVars (fun _ ↦ Sum.inr (Fin.last k)) I.domFormula) ⟹
        g.onBoundedFormula (I.translateFormula b f))
    rw [LHom.onBoundedFormula_relabelVars, onLHom_domFormula, ih b]

/-- Translating a sentence along `I.onLHom g` equals `g.onSentence (I.translateSentence σ)`. -/
theorem onLHom_translateSentence (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁)
    (σ : L'.Sentence) : (I.onLHom g).translateSentence σ = g.onSentence (I.translateSentence σ) :=
  onLHom_translateFormula I g false σ

theorem validIn_onLHom_iff (I : L.SyntacticInterpretation L') (g : L →ᴸ L₁)
    (M : Type w) [L₁.Structure M] :
    (I.onLHom g).ValidIn M ↔ @ValidIn L L' I M (g.reduct M) := by
  let _ : L.Structure M := g.reduct M
  have hdom : (I.onLHom g).domSet M = I.domSet M := Set.ext fun a ↦ by
    simp only [mem_domSet_iff, onLHom_domFormula, LHom.realize_onBoundedFormula]
  have heq : ∀ a b : M, (I.onLHom g).eqFormula.Realize (Fin.cases a fun _ ↦ b) default ↔
      I.eqFormula.Realize (Fin.cases a fun _ ↦ b) default := fun a b ↦ by
    simp only [onLHom_eqFormula, LHom.realize_onBoundedFormula]
  have hfun : ∀ {m} (f : L'.Functions m) (zs : Fin m → M) (y : M),
      ((I.onLHom g).funFormula f).Realize (Sum.elim zs fun _ ↦ y) default ↔
        (I.funFormula f).Realize (Sum.elim zs fun _ ↦ y) default := fun f zs y ↦ by
    simp only [onLHom_funFormula, LHom.realize_onBoundedFormula]
  have hrel : ∀ {m} (R : L'.Relations m) (zs : Fin m → M),
      ((I.onLHom g).relFormula R).Realize zs default ↔
        (I.relFormula R).Realize zs default := fun R zs ↦ by
    simp only [onLHom_relFormula, LHom.realize_onBoundedFormula]
  have heqv : Equivalence ((I.onLHom g).EquivRel M) ↔ Equivalence (I.EquivRel M) :=
    ⟨fun h ↦ ⟨fun x ↦ (heq x.val x.val).mp (h.refl ⟨x.val, hdom.symm ▸ x.property⟩),
        fun {x y} hxy ↦ (heq y.val x.val).mp (h.symm (x := ⟨x.val, hdom.symm ▸ x.property⟩)
          (y := ⟨y.val, hdom.symm ▸ y.property⟩) ((heq x.val y.val).mpr hxy)),
        fun {x y z} hxy hyz ↦ (heq x.val z.val).mp (h.trans (x := ⟨x.val, hdom.symm ▸ x.property⟩)
          (y := ⟨y.val, hdom.symm ▸ y.property⟩) (z := ⟨z.val, hdom.symm ▸ z.property⟩)
          ((heq x.val y.val).mpr hxy) ((heq y.val z.val).mpr hyz))⟩,
      fun h ↦ ⟨fun x ↦ (heq x.val x.val).mpr (h.refl ⟨x.val, hdom ▸ x.property⟩),
        fun {x y} hxy ↦ (heq y.val x.val).mpr (h.symm (x := ⟨x.val, hdom ▸ x.property⟩)
          (y := ⟨y.val, hdom ▸ y.property⟩) ((heq x.val y.val).mp hxy)),
        fun {x y z} hxy hyz ↦ (heq x.val z.val).mpr (h.trans (x := ⟨x.val, hdom ▸ x.property⟩)
          (y := ⟨y.val, hdom ▸ y.property⟩) (z := ⟨z.val, hdom ▸ z.property⟩)
          ((heq x.val y.val).mp hxy) ((heq y.val z.val).mp hyz))⟩⟩
  rw [validIn_def, validIn_def]; simp only [heqv, hdom, heq, hfun, hrel]

/-- First-order sentence asserting that `φ` is `I.eqFormula`-extensional on `I.domSet`. -/
def extensionalitySentence (I : L.SyntacticInterpretation L')
    (φ : L.BoundedFormula Empty 1) : L.Sentence :=
  ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 2)) I.domFormula ⊓
      relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓
      relabelVars (Fin.cases (Sum.inr (0 : Fin 2)) fun _ ↦ Sum.inr 1) I.eqFormula) ⟹
    (φ.substBound ![&0] ⇔ φ.substBound ![&1]))
theorem extensionalitySentence_def (I : L.SyntacticInterpretation L')
    (φ : L.BoundedFormula Empty 1) :
    I.extensionalitySentence φ = (∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 2)) I.domFormula ⊓
      relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓
      relabelVars (Fin.cases (Sum.inr (0 : Fin 2)) fun _ ↦ Sum.inr 1) I.eqFormula) ⟹
        (φ.substBound ![&0] ⇔ φ.substBound ![&1]))) := rfl
@[simp, grind =] theorem realize_extensionalitySentence_iff (I : L.SyntacticInterpretation L')
    (M : Type w) [L.Structure M] (φ : L.BoundedFormula Empty 1) :
    (M ⊨ I.extensionalitySentence φ) ↔ ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M →
      I.eqFormula.Realize (Fin.cases x fun _ ↦ y) default →
      (φ.Realize Empty.elim ![x] ↔ φ.Realize Empty.elim ![y]) := by
  have hsnoc2 : ∀ a b : M, Fin.snoc (Fin.snoc (default : Fin 0 → M) a) b = ![a, b] :=
    fun a b ↦ by ext i; fin_cases i <;> rfl
  rw [extensionalitySentence_def]
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_iff, realize_domAt, realize_eqAt,
    FirstOrder.Arithmetic.realize_subst1, hsnoc2, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h x y hx hy heq ↦ h x y ⟨⟨hx, hy⟩, heq⟩, fun h x y ⟨⟨hx, hy⟩, heq⟩ ↦ h x y hx hy heq⟩

/-- A unary `L`-formula `φ` is *`I`-extensional* over `T` if `T ⊨ᵇ I.extensionalitySentence φ`. -/
def IsExtensional (I : L.SyntacticInterpretation L') (T : L.Theory)
    (φ : L.BoundedFormula Empty 1) : Prop := T ⊨ᵇ I.extensionalitySentence φ
theorem isExtensional_def (I : L.SyntacticInterpretation L') (T : L.Theory)
    (φ : L.BoundedFormula Empty 1) :
    I.IsExtensional T φ = (T ⊨ᵇ I.extensionalitySentence φ) := rfl
@[simp, grind =] theorem isExtensional_iff (I : L.SyntacticInterpretation L') (T : L.Theory)
    (φ : L.BoundedFormula Empty 1) :
    I.IsExtensional T φ ↔ T ⊨ᵇ I.extensionalitySentence φ := Iff.rfl

/-- Every `I`-translated unary `L'`-formula is `I`-extensional over `T` proving `validityTheory`. -/
theorem isExtensional_translateFormula (I : L.SyntacticInterpretation L') {T : L.Theory}
    (hV : ∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) (φ : L'.BoundedFormula Empty 1) :
    I.IsExtensional T (I.translateFormula false φ) := by
  rw [isExtensional_iff, Theory.models_sentence_iff]; intro M
  have hVM : I.ValidIn M := (models_validityTheory_iff I M).mp <|
    (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
  let _ : L'.Structure (I.InterpretedQuotient M hVM.equivalence) := hVM.quotientStructure
  have hI := hVM.interprets_quotient; rw [realize_extensionalitySentence_iff]; intro x y hx hy heq
  have hπ : hVM.proj x = hVM.proj y := (hI.eqFormula_iff hx hy).mp heq
  have hx' := I.realize_translateFormula_iff hI φ false (v := Empty.elim) (fun a ↦ a.elim)
    (xs := ![x]) (fun i ↦ by fin_cases i; exact hx)
  have hy' := I.realize_translateFormula_iff hI φ false (v := Empty.elim) (fun a ↦ a.elim)
    (xs := ![y]) (fun i ↦ by fin_cases i; exact hy)
  rw [hx', hy', show hVM.proj ∘ ![x] = hVM.proj ∘ ![y] by ext i; fin_cases i; exact hπ]

/-- `L`-formula defining elements in `I.domSet` representing the `n`-th arithmetic numeral. -/
def numeralFormula (I : L.SyntacticInterpretation Language.arithmetic) (n : ℕ) :
    L.BoundedFormula Empty 1 :=
  relabelVars (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula ⊓ I.translateFormula false
    ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) =' (n : Language.arithmetic.Term _))
theorem numeralFormula_def (I : L.SyntacticInterpretation Language.arithmetic) (n : ℕ) :
    I.numeralFormula n = (relabelVars (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula ⊓
      I.translateFormula false ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) ='
        (n : Language.arithmetic.Term (Empty ⊕ Fin 1)))) := rfl
theorem realize_numeralFormula_iff (I : L.SyntacticInterpretation Language.arithmetic)
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (n : ℕ) (x : M) :
    (I.numeralFormula n).Realize Empty.elim ![x] ↔
      x ∈ I.domSet M ∧ π x = FirstOrder.Arithmetic.evalNumeral N n := by
  rw [numeralFormula_def, BoundedFormula.realize_inf, realize_domAt]
  refine and_congr_right fun hx ↦ ?_
  rw [I.realize_translateFormula_iff hI _ false (v := Empty.elim) (fun a ↦ a.elim)
    (xs := ![x]) (fun i ↦ by fin_cases i; exact hx)]
  simp [BoundedFormula.realize_bdEqual, FirstOrder.Arithmetic.realize_natCast_eq_evalNumeral]

/-- Sentence evaluating a unary `L`-formula `φ` at the `n`-th interpreted numeral. -/
def atNumeral (I : L.SyntacticInterpretation Language.arithmetic)
    (φ : L.BoundedFormula Empty 1) (n : ℕ) : L.Sentence := ∃' (I.numeralFormula n ⊓ φ)
theorem atNumeral_def (I : L.SyntacticInterpretation Language.arithmetic)
    (φ : L.BoundedFormula Empty 1) (n : ℕ) : I.atNumeral φ n = ∃' (I.numeralFormula n ⊓ φ) := rfl
theorem realize_atNumeral_iff (I : L.SyntacticInterpretation Language.arithmetic)
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (φ : L.BoundedFormula Empty 1) (n : ℕ) :
    (M ⊨ I.atNumeral φ n) ↔ ∃ x : M, x ∈ I.domSet M ∧
      π x = FirstOrder.Arithmetic.evalNumeral N n ∧ φ.Realize Empty.elim ![x] := by
  simp only [atNumeral_def, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, FirstOrder.Arithmetic.fin_snoc_default1,
    I.realize_numeralFormula_iff hI n, and_assoc]

theorem realize_atNumeral_translateFormula_iff (I : L.SyntacticInterpretation Language.arithmetic)
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) (ψ : Language.arithmetic.BoundedFormula Empty 1) (n : ℕ) :
    (M ⊨ I.atNumeral (I.translateFormula false ψ) n) ↔
      ψ.Realize Empty.elim ![FirstOrder.Arithmetic.evalNumeral N n] := by
  rw [I.realize_atNumeral_iff hI]; have h1 : π ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
  have htr : ∀ (x : M) (hx : x ∈ I.domSet M) (hπx : π x = FirstOrder.Arithmetic.evalNumeral N n),
      (I.translateFormula false ψ).Realize Empty.elim ![x] ↔
        ψ.Realize Empty.elim ![FirstOrder.Arithmetic.evalNumeral N n] := fun x hx hπx ↦ by
    rw [I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun a ↦ a.elim) (xs := ![x])
      (fun i ↦ by fin_cases i; exact hx), h1,
      show π ∘ ![x] = ![FirstOrder.Arithmetic.evalNumeral N n] by
        ext i; fin_cases i; exact hπx]
  exact ⟨fun ⟨x, hx, hπx, hψ⟩ ↦ (htr x hx hπx).mp hψ,
    fun hψ ↦ let ⟨x, hx, hπx⟩ := hI.surjOn_dom (FirstOrder.Arithmetic.evalNumeral N n)
      ⟨x, hx, hπx, (htr x hx hπx).mpr hψ⟩⟩

theorem realize_atNumeral_not_iff_of_extensional (I : L.SyntacticInterpretation Language.arithmetic)
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {φ : L.BoundedFormula Empty 1}
    (hext : M ⊨ I.extensionalitySentence φ) (n : ℕ) :
    (M ⊨ I.atNumeral (∼φ) n) ↔ ¬ (M ⊨ I.atNumeral φ n) := by
  rw [I.realize_atNumeral_iff hI, I.realize_atNumeral_iff hI, realize_extensionalitySentence_iff]
    at *
  exact ⟨fun ⟨x, hx, hπx, hnot⟩ ⟨y, hy, hπy, hφy⟩ ↦
      hnot ((hext x y hx hy ((hI.eqFormula_iff hx hy).mpr (hπx.trans hπy.symm))).mpr hφy),
    fun hno ↦ let ⟨x, hx, hπx⟩ := hI.surjOn_dom (FirstOrder.Arithmetic.evalNumeral N n)
      ⟨x, hx, hπx, fun hφx ↦ hno ⟨x, hx, hπx, hφx⟩⟩⟩
end SyntacticInterpretation

namespace Theory

/-- Theory interpretability `T.InterpretsVia S I` via `validityTheory` and `translateSentence`. -/
def InterpretsVia (T : L.Theory) (S : L'.Theory) (I : L.SyntacticInterpretation L') : Prop :=
  (∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) ∧ (∀ σ ∈ S, T ⊨ᵇ I.translateSentence σ)
theorem interpretsVia_def (T : L.Theory) (S : L'.Theory) (I : L.SyntacticInterpretation L') :
    T.InterpretsVia S I =
      ((∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) ∧ (∀ σ ∈ S, T ⊨ᵇ I.translateSentence σ)) := rfl
@[grind =] theorem interpretsVia_iff (T : L.Theory) (S : L'.Theory)
    (I : L.SyntacticInterpretation L') : T.InterpretsVia S I ↔
      (∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) ∧ (∀ σ ∈ S, T ⊨ᵇ I.translateSentence σ) := Iff.rfl

/-- Relative interpretability `T.Interprets S` asserting that `T` interprets `S` via some `I`. -/
def Interprets (T : L.Theory) (S : L'.Theory) : Prop :=
  ∃ I : L.SyntacticInterpretation L', T.InterpretsVia S I
theorem interprets_def (T : L.Theory) (S : L'.Theory) :
    T.Interprets S = ∃ I : L.SyntacticInterpretation L', T.InterpretsVia S I := rfl
@[grind =] theorem interprets_iff (T : L.Theory) (S : L'.Theory) :
    T.Interprets S ↔ ∃ I : L.SyntacticInterpretation L', T.InterpretsVia S I := Iff.rfl

/-- If `T.InterpretsVia S I`, then `I` is valid in every nonempty model `M ⊨ T`. -/
theorem InterpretsVia.validIn_of_models {T : L.Theory} {S : L'.Theory}
    {I : L.SyntacticInterpretation L'} (h : T.InterpretsVia S I) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] : I.ValidIn M :=
  (SyntacticInterpretation.models_validityTheory_iff I M).mp <|
    (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (h.1 σ hσ).realize_sentence M

/-- If `T.InterpretsVia S I`, the interpreted quotient in any nonempty `M ⊨ T` models `S`. -/
theorem InterpretsVia.models_quotient {T : L.Theory} {S : L'.Theory}
    {I : L.SyntacticInterpretation L'} (h : T.InterpretsVia S I) (M : Type w) [Nonempty M]
    [L.Structure M] [M ⊨ T] :
    @Theory.Model L' (I.InterpretedQuotient M (h.validIn_of_models M).equivalence)
      (h.validIn_of_models M).quotientStructure S := by
  let hV := h.validIn_of_models M
  let _ : L'.Structure (I.InterpretedQuotient M hV.equivalence) := hV.quotientStructure
  exact (Theory.model_iff S).mpr fun σ hσ ↦
    (I.realize_translateSentence_iff hV.interprets_quotient σ).mp ((h.2 σ hσ).realize_sentence M)

/-- Left transfer of `Theory.InterpretsVia` along semantic entailment. -/
theorem InterpretsVia.of_entails {T₁ T₂ : L.Theory} {S : L'.Theory}
    {I : L.SyntacticInterpretation L'} (h : T₁.InterpretsVia S I) (hent : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) :
    T₂.InterpretsVia S I :=
  ⟨fun σ hσ ↦ models_of_models_theory hent (h.1 σ hσ),
   fun σ hσ ↦ models_of_models_theory hent (h.2 σ hσ)⟩
/-- Left monotonicity of `Theory.InterpretsVia` under theory inclusion. -/
theorem InterpretsVia.mono_left {T₁ T₂ : L.Theory} {S : L'.Theory}
    {I : L.SyntacticInterpretation L'} (h : T₁.InterpretsVia S I) (hsub : T₁ ⊆ T₂) :
    T₂.InterpretsVia S I := h.of_entails fun _ hτ ↦ models_sentence_of_mem (hsub hτ)
/-- Right monotonicity of `Theory.InterpretsVia` under theory inclusion. -/
theorem InterpretsVia.mono_right {T : L.Theory} {S₁ S₂ : L'.Theory}
    {I : L.SyntacticInterpretation L'} (h : T.InterpretsVia S₂ I) (hsub : S₁ ⊆ S₂) :
    T.InterpretsVia S₁ I := ⟨h.1, fun σ hσ ↦ h.2 σ (hsub hσ)⟩
/-- Every theory interprets itself via the identity interpretation. -/
theorem InterpretsVia.id (T : L.Theory) : T.InterpretsVia T (SyntacticInterpretation.id L) :=
  ⟨fun σ hσ ↦ models_sentence_iff.2 fun M ↦
      ((SyntacticInterpretation.models_validityTheory_iff _ M).mpr
        (SyntacticInterpretation.interprets_id M).validIn).realize_of_mem σ hσ,
   fun σ hσ ↦ models_sentence_iff.2 fun M ↦
      ((SyntacticInterpretation.id L).realize_translateSentence_iff
        (SyntacticInterpretation.interprets_id M) σ).mpr (realize_sentence_of_mem T hσ)⟩

/-- Lifting `T.InterpretsVia S I` along `g : L →ᴸ L₁`. -/
theorem InterpretsVia.onLHom {T : L.Theory} {S : L'.Theory}
    {I : L.SyntacticInterpretation L'} (h : T.InterpretsVia S I) (g : L →ᴸ L₁) :
    (g.onTheory T).InterpretsVia S (I.onLHom g) := by
  refine ⟨fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_, fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_⟩
  · let _ : L.Structure M := g.reduct M; have _ : M ⊨ T := (LHom.onTheory_model g T).mp M.is_model
    exact ((SyntacticInterpretation.models_validityTheory_iff _ M).mpr
      ((SyntacticInterpretation.validIn_onLHom_iff I g M).mpr
        (h.validIn_of_models M))).realize_of_mem σ hσ
  · let _ : L.Structure M := g.reduct M; have _ : M ⊨ T := (LHom.onTheory_model g T).mp M.is_model
    rw [SyntacticInterpretation.onLHom_translateSentence, LHom.realize_onSentence]
    exact (h.2 σ hσ).realize_sentence M

/-- Left monotonicity of `Theory.Interprets` under theory inclusion. -/
theorem Interprets.mono_left {T₁ T₂ : L.Theory} {S : L'.Theory} (h : T₁.Interprets S)
    (hsub : T₁ ⊆ T₂) : T₂.Interprets S := let ⟨I, hI⟩ := h; ⟨I, hI.mono_left hsub⟩
/-- Right monotonicity of `Theory.Interprets` under theory inclusion. -/
theorem Interprets.mono_right {T : L.Theory} {S₁ S₂ : L'.Theory} (h : T.Interprets S₂)
    (hsub : S₁ ⊆ S₂) : T.Interprets S₁ := let ⟨I, hI⟩ := h; ⟨I, hI.mono_right hsub⟩
/-- Left transfer of `Theory.Interprets` along semantic entailment. -/
theorem Interprets.of_entails {T₁ T₂ : L.Theory} {S : L'.Theory} (h : T₁.Interprets S)
    (hent : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) : T₂.Interprets S := let ⟨I, hI⟩ := h; ⟨I, hI.of_entails hent⟩
/-- Reflexivity of `Theory.Interprets`. -/
theorem Interprets.refl (T : L.Theory) : T.Interprets T := ⟨_, InterpretsVia.id T⟩
end Theory
end SyntacticValidityAndQuotients
end FirstOrder.Language

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

namespace FirstOrder.Arithmetic
open FirstOrder.Language

/-- `paMinusTheory` interprets `robinsonQ` via the identity interpretation. -/
theorem paMinusTheory_interpretsVia_robinsonQ :
    paMinusTheory.InterpretsVia robinsonQ (SyntacticInterpretation.id Language.arithmetic) :=
  (Theory.InterpretsVia.id robinsonQ).of_entails fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦
    @Theory.realize_sentence_of_mem _ M _ robinsonQ
      (models_robinsonQ_of_models_paMinusTheory M) σ hσ

/-- `robinsonQ` interprets `theoryR` via the identity interpretation. -/
theorem robinsonQ_interpretsVia_theoryR :
    robinsonQ.InterpretsVia theoryR (SyntacticInterpretation.id Language.arithmetic) :=
  (Theory.InterpretsVia.id theoryR).of_entails fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦
    @Theory.realize_sentence_of_mem _ M _ theoryR (models_theoryR_of_models_robinsonQ M) σ hσ

/-- `paMinusTheory` interprets `theoryR` via the identity interpretation. -/
theorem paMinusTheory_interprets_theoryR : paMinusTheory.Interprets theoryR :=
  ⟨_, robinsonQ_interpretsVia_theoryR.of_entails fun σ hσ ↦
    Theory.models_sentence_iff.2 fun M ↦
      @Theory.realize_sentence_of_mem _ M _ robinsonQ
        (models_robinsonQ_of_models_paMinusTheory M) σ hσ⟩

/-- Nonnegative rationals `ℚ≥0` form a nontrivial structure that fails `theoryR`. -/
theorem not_models_theoryR_nnrat :
    let _ : CompatibleArithmetic ℚ≥0 := compatibleArithmeticOf ℚ≥0
    Nontrivial ℚ≥0 ∧ ¬ (ℚ≥0 ⊨ theoryR) := by
  dsimp only; let _ : CompatibleArithmetic ℚ≥0 := compatibleArithmeticOf ℚ≥0
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨k, hk, hkeq⟩ := (relMap_le_evalNumeral_iff (M := ℚ≥0) (1 / 2) 1).mp (by
    rw [relMap_le, evalNumeral_eq_natCast, Nat.cast_one]; norm_num)
  rw [evalNumeral_eq_natCast] at hkeq
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> norm_num at hkeq

/-- The complete theory of `PUnit` in `Language.empty` does not interpret `theoryR`. -/
theorem not_interprets_completeTheory_punit_theoryR :
    ¬ (@Language.completeTheory Language.empty PUnit.{1} Language.emptyStructure).Interprets
      theoryR := by
  let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  rintro ⟨I, hI⟩; have hV := hI.validIn_of_models PUnit.{1}
  let Q := I.InterpretedQuotient PUnit.{1} hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have _ : Q ⊨ theoryR := hI.models_quotient PUnit.{1}
  have _ : Subsingleton Q :=
    ⟨Quotient.ind₂ fun x y ↦ congrArg (I.quotientMk hV.equivalence) (Subsingleton.elim x y)⟩
  exact Nat.zero_ne_one (evalNumeral_injective (Subsingleton.elim (evalNumeral Q 0) _))
end FirstOrder.Arithmetic

namespace FirstOrder.Language.SyntacticInterpretation

/-- Positive non-vacuity witness for `SyntacticInterpretation.ValidIn` on `ℕ`. -/
theorem exists_nontrivial_validIn :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.arithmetic.Structure M)
      (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic), I.ValidIn M :=
  ⟨ℕ, inferInstance, inferInstance, SyntacticInterpretation.id _, (interprets_id ℕ).validIn⟩

/-- Negative non-tautology witness for `SyntacticInterpretation.ValidIn` on `ℕ`. -/
theorem exists_nontrivial_not_validIn :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.arithmetic.Structure M)
      (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic), ¬ I.ValidIn M :=
  ⟨ℕ, inferInstance, inferInstance, ⟨⊥, ⊥, fun _ ↦ ⊥, fun _ ↦ ⊥⟩, fun h ↦ h.nonempty.some_mem⟩

/-- Positive non-vacuity witness for `SyntacticInterpretation.IsExtensional` on `theoryR`. -/
theorem exists_nontrivial_isExtensional :
    ∃ (T : Language.arithmetic.Theory) (_ : ℕ ⊨ T)
      (I : Language.arithmetic.SyntacticInterpretation Language.arithmetic)
      (φ : Language.arithmetic.BoundedFormula Empty 1), I.IsExtensional T φ :=
  ⟨FirstOrder.Arithmetic.theoryR, inferInstance, SyntacticInterpretation.id _,
    (SyntacticInterpretation.id Language.arithmetic).translateFormula false (&0 =' 0),
    isExtensional_translateFormula (SyntacticInterpretation.id _)
      (Theory.InterpretsVia.id FirstOrder.Arithmetic.theoryR).1 (&0 =' 0)⟩

attribute [local instance] _root_.FirstOrder.Ring.compatibleRingOfRing in
/-- Negative non-tautology witness for `SyntacticInterpretation.IsExtensional` on `ZMod 9`. -/
theorem exists_nontrivial_not_isExtensional :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.ring.Structure M)
      (I : Language.ring.SyntacticInterpretation Language.ring)
      (φ : Language.ring.BoundedFormula Empty 1),
      ¬ I.IsExtensional (Language.ring.completeTheory M) φ := by
  have : Fact (1 < 9) := ⟨by decide⟩
  refine ⟨ZMod 9, inferInstance, inferInstance, mulNatRingInterp 3, (&0 =' 0), fun hext ↦ ?_⟩
  have hM := hext.realize_sentence (ZMod 9); rw [realize_extensionalitySentence_iff] at hM
  have hiff := hM 0 3 (by simp) (by simp) (by
    simp only [mulNatRingInterp_eqFormula, BoundedFormula.realize_bdEqual,
      _root_.FirstOrder.Ring.realize_mul, realize_natCastRingTerm, Term.realize_var,
      Sum.elim_inl, Fin.cases_zero]
    change (3 : ZMod 9) * 0 = 3 * 3; decide)
  simp only [BoundedFormula.realize_bdEqual, _root_.FirstOrder.Ring.realize_zero] at hiff
  have h03 : (3 : ZMod 9) = 0 := hiff.mp rfl; revert h03; decide
end FirstOrder.Language.SyntacticInterpretation
