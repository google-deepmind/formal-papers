module

public import PaperLib.ModelTheory.SequentialTheory.IDelta0Exp

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding

/-!
# Weak Arithmetics: $\mathrm{IOpen}$, $\mathsf{Q} + \mathrm{I}\Delta_0$, and Binary $\mathsf{Exp}$

This module formalizes weak subsystems of first-order arithmetic over
`FirstOrder.Language.arithmetic` (`(0, 1, +, *, ≤)`) on top of Robinson's $\mathsf{Q}$
(`FirstOrder.Arithmetic.robinsonQ`) and bounded arithmetic (`FirstOrder.Arithmetic.iDelta0Theory`,
`FirstOrder.Arithmetic.iDelta0ExpTheory`):
- the quantifier-free open induction schema `FirstOrder.Arithmetic.iOpenSchema` ($\mathrm{IOpen}$)
  and `FirstOrder.Arithmetic.qIOpenTheory` ($\mathsf{Q} + \mathrm{IOpen}$);
- bounded arithmetic over $\mathsf{Q}$, `FirstOrder.Arithmetic.qIDelta0Theory`
  ($\mathsf{Q} + \mathrm{I}\Delta_0$), and its semantic equivalence with `iDelta0Theory`
  ($\mathsf{PA}^- + \mathrm{I}\Delta_0$);
- binary exponentiation `FirstOrder.Arithmetic.binaryExpWitnessFormula`,
  `FirstOrder.Arithmetic.binaryExpSentence` ($\mathsf{Exp}$), and
  `FirstOrder.Arithmetic.qIDelta0ExpTheory` ($\mathsf{Q} + \mathrm{I}\Delta_0 + \mathsf{Exp}$),
  together with the total binary exponential `FirstOrder.Arithmetic.binaryExpOp` ($b^x$) and its
  bridge to `FirstOrder.Arithmetic.iDelta0ExpTheory` and `FirstOrder.Arithmetic.pow2`.

We prove that every model of `qIOpenTheory` models `paMinusTheory` ($\mathsf{PA}^-$), admits unique
Euclidean division and unique integer $k$-th root floors ($r^k \le c < (r + 1)^k$), that every
model of `peanoTheory` (and hence `ℕ`) models `qIDelta0ExpTheory`, and that Kaye's polynomial
semiring `NonnegIntPoly` separates `robinsonQ` from `qIOpenTheory`.

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.Arithmetic.iOpenSchema`, `FirstOrder.Arithmetic.qIOpenTheory`,
  `FirstOrder.Arithmetic.qIDelta0Theory`: open induction schema and $\mathsf{Q}$-based weak
  arithmetic theories.
- `FirstOrder.Arithmetic.binaryExpWitnessFormula`,
  `FirstOrder.Arithmetic.isOrderDelta0_binaryExpWitnessFormula`,
  `FirstOrder.Arithmetic.binaryExpSentence`, `FirstOrder.Arithmetic.qIDelta0ExpTheory`:
  $\Delta_0$ Gödel $\beta$-witness formula and totality axiom for binary exponentiation $b^x$.
- `FirstOrder.Arithmetic.models_paMinusTheory_of_models_qIOpenTheory`,
  `FirstOrder.Arithmetic.instModelsPaMinusOfQIOpen`,
  `FirstOrder.Arithmetic.exists_transition_of_isQF`,
  `FirstOrder.Arithmetic.exists_divMod_of_models_qIOpenTheory`,
  `FirstOrder.Arithmetic.existsUnique_divMod_of_models_qIOpenTheory`,
  `FirstOrder.Arithmetic.exists_root_floor_of_models_qIOpenTheory`,
  `FirstOrder.Arithmetic.existsUnique_root_floor_of_models_qIOpenTheory`: derivation of
  $\mathsf{PA}^-$, Euclidean division, and $k$-th root floors from $\mathsf{Q} + \mathrm{IOpen}$.
- `FirstOrder.Arithmetic.models_iDelta0Theory_iff_models_qIDelta0Theory`,
  `FirstOrder.Arithmetic.models_iDelta0ExpTheory_of_models_qIDelta0ExpTheory`,
  `FirstOrder.Arithmetic.binaryExpOp`, `FirstOrder.Arithmetic.binaryExpOp_zero`,
  `FirstOrder.Arithmetic.binaryExpOp_succ`, `FirstOrder.Arithmetic.binaryExpOp_add`,
  `FirstOrder.Arithmetic.binaryExpOp_two_eq_pow2`: hierarchy equivalences and binary exponentiation.
- `FirstOrder.Arithmetic.models_qIDelta0ExpTheory_of_models_peanoTheory`,
  `Nat.models_qIOpenTheory`, `Nat.models_binaryExpSentence`, `Nat.models_qIDelta0ExpTheory`,
  `FirstOrder.Arithmetic.NonnegIntPoly.models_robinsonQ`,
  `FirstOrder.Arithmetic.NonnegIntPoly.not_models_qIOpenTheory`: soundness and separation witnesses.

## References

* Elliot Glazer, *A Topological Tennenbaum Theorem*, arXiv:2311.13699 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

private lemma realize_bvar_wt {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma fin_snoc_0_wt {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_1_wt {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_2_wt {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_3_wt {α : Type*} (a b c d : α) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_4_wt {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_5_wt {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_6_wt {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by ext i; fin_cases i <;> rfl

private lemma realize_subst3_wt {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma realize_subst4_wt {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; exact iff_of_eq (congrArg _ (by ext k; fin_cases k <;> rfl))

private lemma isOrderDelta0_term_le_wt {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.le t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.rel leSymb ![t₁, t₂]).isOrderDelta0

private lemma isOrderDelta0_term_lt_wt {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.lt t₂).IsOrderDelta0 :=
  (isOrderDelta0_term_le_wt t₁ t₂).inf (isOrderDelta0_term_le_wt t₂ t₁).not

/-! ### 1. Open Induction, $\mathsf{Q} + \mathrm{I}\Delta_0$, and Binary Exponentiation -/

/-- The open induction schema `iOpenSchema` ($\mathrm{IOpen}$): parametric induction sentences for
all quantifier-free (`IsQF`) formulas in `Language.arithmetic`. -/
def iOpenSchema : Language.arithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
    φ.IsQF ∧ σ = inductionSentence φ}

theorem iOpenSchema_def :
    iOpenSchema = {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsQF ∧ σ = inductionSentence φ} := by rfl

@[simp, grind =] theorem mem_iOpenSchema_iff {σ : Language.arithmetic.Sentence} :
    σ ∈ iOpenSchema ↔ ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
      φ.IsQF ∧ σ = inductionSentence φ := by rfl

/-- Every quantifier-free formula has its induction sentence in `iOpenSchema`. -/
theorem inductionSentence_mem_iOpenSchema {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hφ : φ.IsQF) :
    inductionSentence φ ∈ iOpenSchema := by exact ⟨k, φ, hφ, rfl⟩

/-- Inclusion `iOpenSchema ⊆ delta0InductionSchema`. -/
theorem iOpenSchema_subset_delta0InductionSchema : iOpenSchema ⊆ delta0InductionSchema := by
  exact fun _ ⟨k, φ, hqf, hσ⟩ ↦ ⟨k, φ, hqf.isOrderDelta0, hσ⟩

/-- Inclusion `iOpenSchema ⊆ peanoInductionSchema`. -/
theorem iOpenSchema_subset_peanoInductionSchema : iOpenSchema ⊆ peanoInductionSchema :=
  iOpenSchema_subset_delta0InductionSchema.trans delta0InductionSchema_subset_peanoInductionSchema

/-- Open arithmetic `qIOpenTheory` ($\mathsf{Q} + \mathrm{IOpen}$). -/
def qIOpenTheory : Language.arithmetic.Theory := robinsonQ ∪ iOpenSchema

theorem qIOpenTheory_def : qIOpenTheory = robinsonQ ∪ iOpenSchema := by rfl

/-- Inclusion `robinsonQ ⊆ qIOpenTheory`. -/
theorem robinsonQ_subset_qIOpenTheory : robinsonQ ⊆ qIOpenTheory := by exact Set.subset_union_left

/-- Inclusion `iOpenSchema ⊆ qIOpenTheory`. -/
theorem iOpenSchema_subset_qIOpenTheory : iOpenSchema ⊆ qIOpenTheory := by
  exact Set.subset_union_right

/-- Every quantifier-free formula has its induction sentence in `qIOpenTheory`. -/
theorem inductionSentence_mem_qIOpenTheory {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty (k + 1)} (hφ : φ.IsQF) :
    inductionSentence φ ∈ qIOpenTheory :=
  iOpenSchema_subset_qIOpenTheory (inductionSentence_mem_iOpenSchema hφ)

/-- Bounded arithmetic over Robinson's $\mathsf{Q}$: `qIDelta0Theory`
($\mathsf{Q} + \mathrm{I}\Delta_0$). -/
def qIDelta0Theory : Language.arithmetic.Theory := robinsonQ ∪ delta0InductionSchema

theorem qIDelta0Theory_def : qIDelta0Theory = robinsonQ ∪ delta0InductionSchema := by rfl

/-- Inclusion `robinsonQ ⊆ qIDelta0Theory`. -/
theorem robinsonQ_subset_qIDelta0Theory : robinsonQ ⊆ qIDelta0Theory := by
  exact Set.subset_union_left

/-- Inclusion `delta0InductionSchema ⊆ qIDelta0Theory`. -/
theorem delta0InductionSchema_subset_qIDelta0Theory : delta0InductionSchema ⊆ qIDelta0Theory := by
  exact Set.subset_union_right

/-- Inclusion `qIOpenTheory ⊆ qIDelta0Theory`. -/
theorem qIOpenTheory_subset_qIDelta0Theory : qIOpenTheory ⊆ qIDelta0Theory := by
  exact Set.union_subset_union_right _ iOpenSchema_subset_delta0InductionSchema

/-- Ordered $\Delta_0$-formula `binaryExpWitnessFormula` in 5 bound variables
`(&0 = b, &1 = x, &2 = y, &3 = c, &4 = d)` asserting that `(c, d)` codes via `betaRemFormula` the
sequence $1, b, \dots, b^x = y$ of length $x$. -/
def binaryExpWitnessFormula : Language.arithmetic.BoundedFormula Empty 5 :=
  betaRemFormula.substBound ![&3, &4, 0, 1] ⊓
    bdAllLe (&1) (Term.lt (L := Language.arithmetic) (&5) (&1) ⟹
      bdExLe (&3) (betaRemFormula.substBound ![&3, &4, &5, &6] ⊓
        betaRemFormula.substBound ![&3, &4, &5 + 1, &0 * &6])) ⊓
    betaRemFormula.substBound ![&3, &4, &1, &2]

theorem binaryExpWitnessFormula_def :
    binaryExpWitnessFormula = (betaRemFormula.substBound ![&3, &4, 0, 1] ⊓
      bdAllLe (&1) (Term.lt (L := Language.arithmetic) (&5) (&1) ⟹
        bdExLe (&3) (betaRemFormula.substBound ![&3, &4, &5, &6] ⊓
          betaRemFormula.substBound ![&3, &4, &5 + 1, &0 * &6])) ⊓
      betaRemFormula.substBound ![&3, &4, &1, &2]) := by rfl

/-- `binaryExpWitnessFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_binaryExpWitnessFormula : binaryExpWitnessFormula.IsOrderDelta0 := by
  exact ((isOrderDelta0_betaRemFormula.substBound _).inf
    (.bdAllLe _ ((isOrderDelta0_term_lt_wt _ _).imp
      (.bdExLe _ ((isOrderDelta0_betaRemFormula.substBound _).inf
        (isOrderDelta0_betaRemFormula.substBound _)))))).inf
    (isOrderDelta0_betaRemFormula.substBound _)

@[simp, grind =] theorem realize_binaryExpWitnessFormula_iff {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] (b x y c d : M) :
    binaryExpWitnessFormula.Realize Empty.elim ![b, x, y, c, d] ↔
      betaRemFormula.Realize Empty.elim ![c, d, 0, 1] ∧
        (∀ i < x, ∃ u ≤ c, betaRemFormula.Realize Empty.elim ![c, d, i, u] ∧
          betaRemFormula.Realize Empty.elim ![c, d, i + 1, b * u]) ∧
        betaRemFormula.Realize Empty.elim ![c, d, x, y] := by
  rw [binaryExpWitnessFormula_def]
  simp only [BoundedFormula.realize_inf, realize_bdAllLe, BoundedFormula.realize_imp,
    Term.realize_lt, realize_bdExLe, realize_subst4_wt, realize_zero, realize_one, realize_add,
    realize_mul, realize_bvar_wt, fin_snoc_5_wt, fin_snoc_6_wt]
  exact ⟨fun ⟨⟨h0, hstep⟩, hx⟩ ↦ ⟨h0, fun i hi ↦ hstep i hi.le hi, hx⟩,
    fun ⟨h0, hstep, hx⟩ ↦ ⟨⟨h0, fun i _ hi ↦ hstep i hi⟩, hx⟩⟩

/-- The totality sentence `binaryExpSentence` ($\mathsf{Exp}$): for all `b` and `x`, there exist
`y, c, d` realizing `binaryExpWitnessFormula(b, x, y, c, d)`. -/
def binaryExpSentence : Language.arithmetic.Sentence := ∀' ∀' ∃' ∃' ∃' binaryExpWitnessFormula

theorem binaryExpSentence_def :
    binaryExpSentence = (∀' ∀' ∃' ∃' ∃' binaryExpWitnessFormula) := by rfl

@[simp, grind =] theorem realize_binaryExpSentence_iff {M : Type*}
    [Language.arithmetic.Structure M] :
    M ⊨ binaryExpSentence ↔ ∀ b x : M, ∃ y c d : M,
      binaryExpWitnessFormula.Realize Empty.elim ![b, x, y, c, d] := by
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [binaryExpSentence_def]
  simp only [Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, fin_snoc_0_wt, fin_snoc_1_wt, fin_snoc_2_wt, fin_snoc_3_wt,
    fin_snoc_4_wt]

/-- Bounded arithmetic over $\mathsf{Q}$ with binary exponentiation:
`qIDelta0ExpTheory` ($\mathsf{Q} + \mathrm{I}\Delta_0 + \mathsf{Exp}$). -/
def qIDelta0ExpTheory : Language.arithmetic.Theory := insert binaryExpSentence qIDelta0Theory

theorem qIDelta0ExpTheory_def :
    qIDelta0ExpTheory = insert binaryExpSentence qIDelta0Theory := by rfl

/-- Inclusion `qIDelta0Theory ⊆ qIDelta0ExpTheory`. -/
theorem qIDelta0Theory_subset_qIDelta0ExpTheory : qIDelta0Theory ⊆ qIDelta0ExpTheory := by
  exact Set.subset_insert _ _

/-- Membership `binaryExpSentence ∈ qIDelta0ExpTheory`. -/
theorem binaryExpSentence_mem_qIDelta0ExpTheory : binaryExpSentence ∈ qIDelta0ExpTheory := by
  exact Set.mem_insert _ _

/-- Inclusion `qIOpenTheory ⊆ qIDelta0ExpTheory`. -/
theorem qIOpenTheory_subset_qIDelta0ExpTheory : qIOpenTheory ⊆ qIDelta0ExpTheory :=
  qIOpenTheory_subset_qIDelta0Theory.trans qIDelta0Theory_subset_qIDelta0ExpTheory

/-! ### 2. Deriving $\mathsf{PA}^-$, Euclidean Division, and $k$-th Root Floors -/

section QIOpenArithmetic

private lemma realize_qIOpen_induction {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (hqf : φ.IsQF) (xs : Fin k → M)
    (h0 : φ.Realize Empty.elim (Fin.snoc xs 0))
    (hstep : ∀ x : M, φ.Realize Empty.elim (Fin.snoc xs x) →
      φ.Realize Empty.elim (Fin.snoc xs (x + 1))) (x : M) :
    φ.Realize Empty.elim (Fin.snoc xs x) := by
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem qIOpenTheory (inductionSentence_mem_qIOpenTheory hqf)
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [realize_inductionSentence, hemp] at hind; exact hind xs ⟨h0, hstep⟩ x

private lemma iopen_ind₁ (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LE M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    (φ : Language.arithmetic.BoundedFormula Empty 1) (hqf : φ.IsQF)
    (h0 : φ.Realize Empty.elim ![(0 : M)])
    (hstep : ∀ x : M, φ.Realize Empty.elim ![x] → φ.Realize Empty.elim ![x + 1]) (x : M) :
    φ.Realize Empty.elim ![x] := by
  rw [← fin_snoc_0_wt x]
  exact realize_qIOpen_induction φ hqf default (by rwa [fin_snoc_0_wt])
    (fun y hy ↦ by rw [fin_snoc_0_wt] at hy ⊢; exact hstep y hy) x

private lemma iopen_ind₂ (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LE M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    (φ : Language.arithmetic.BoundedFormula Empty 2) (hqf : φ.IsQF) (a : M)
    (h0 : φ.Realize Empty.elim ![a, 0])
    (hstep : ∀ x : M, φ.Realize Empty.elim ![a, x] → φ.Realize Empty.elim ![a, x + 1]) (x : M) :
    φ.Realize Empty.elim ![a, x] := by
  rw [← fin_snoc_1_wt a x]
  exact realize_qIOpen_induction φ hqf ![a] (by rwa [fin_snoc_1_wt])
    (fun y hy ↦ by rw [fin_snoc_1_wt] at hy ⊢; exact hstep y hy) x

private lemma iopen_ind₃ (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LE M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    (φ : Language.arithmetic.BoundedFormula Empty 3) (hqf : φ.IsQF) (a b : M)
    (h0 : φ.Realize Empty.elim ![a, b, 0])
    (hstep : ∀ x : M, φ.Realize Empty.elim ![a, b, x] → φ.Realize Empty.elim ![a, b, x + 1])
    (x : M) : φ.Realize Empty.elim ![a, b, x] := by
  rw [← fin_snoc_2_wt a b x]
  exact realize_qIOpen_induction φ hqf ![a, b] (by rwa [fin_snoc_2_wt])
    (fun y hy ↦ by rw [fin_snoc_2_wt] at hy ⊢; exact hstep y hy) x

/-- Every model `M ⊨ qIOpenTheory` models Robinson's arithmetic `robinsonQ`. -/
instance instModelsRobinsonQOfQIOpen (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ qIOpenTheory] : M ⊨ robinsonQ :=
  h.mono robinsonQ_subset_qIOpenTheory

/-- Every model `M ⊨ qIOpenTheory` ($\mathsf{Q} + \mathrm{IOpen}$) models `paMinusTheory`
($\mathsf{PA}^-$). -/
theorem models_paMinusTheory_of_models_qIOpenTheory (M : Type*)
    [Language.arithmetic.Structure M] [h : M ⊨ qIOpenTheory] : M ⊨ paMinusTheory := by
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have hm : M ⊨ robinsonQ := inferInstance
  rw [robinsonQ_def, Theory.model_iff] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    Term.realize_le, realize_add, realize_mul, realize_zero, realize_one, fin_snoc_0_wt,
    fin_snoc_1_wt, fin_snoc_2_wt, realize_bvar_wt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  rcases hm with ⟨hsucc0, hsuccInj, hzeroSucc, hadd0, haddS, hmul0, hmulS, hle_raw⟩
  have hadd_assoc : ∀ x y z : M, (x + y) + z = x + (y + z) := fun x y z ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 3 := ((&0 + &1) + &2) =' (&0 + (&1 + &2))
    have h := iopen_ind₃ M φ (BoundedFormula.IsAtomic.equal _ _).isQF x y (by simp [φ, hadd0])
      (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_add, realize_bvar_wt] at ih ⊢
        change (x + y) + (w + 1) = x + (y + (w + 1)); change (x + y) + w = x + (y + w) at ih
        rw [haddS, ih, ← haddS, ← haddS]) z
    simpa [φ] using h
  have hzero_add : ∀ x : M, 0 + x = x := fun x ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 1 := (0 + &0) =' &0
    have h := iopen_ind₁ M φ (BoundedFormula.IsAtomic.equal _ _).isQF (by simp [φ, hadd0])
      (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_add, realize_zero,
          realize_bvar_wt] at ih ⊢
        change 0 + (w + 1) = w + 1; change 0 + w = w at ih; rw [haddS, ih]) x
    simpa [φ] using h
  have hsucc_add : ∀ x y : M, (x + 1) + y = (x + y) + 1 := fun x y ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 2 := ((&0 + 1) + &1) =' ((&0 + &1) + 1)
    have h := iopen_ind₂ M φ (BoundedFormula.IsAtomic.equal _ _).isQF x (by simp [φ, hadd0])
      (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_add, realize_one,
          realize_bvar_wt] at ih ⊢
        change (x + 1) + (w + 1) = (x + (w + 1)) + 1; change (x + 1) + w = (x + w) + 1 at ih
        rw [haddS, ih, haddS]) y
    simpa [φ] using h
  have hadd_comm : ∀ x y : M, x + y = y + x := fun x y ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 2 := (&0 + &1) =' (&1 + &0)
    have h := iopen_ind₂ M φ (BoundedFormula.IsAtomic.equal _ _).isQF x
      (by simp [φ, hadd0, hzero_add]) (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_add, realize_bvar_wt] at ih ⊢
        change x + (w + 1) = (w + 1) + x; change x + w = w + x at ih
        rw [haddS, ih, hsucc_add]) y
    simpa [φ] using h
  have hle_iff : ∀ x y : M, x ≤ y ↔ ∃ z : M, x + z = y := fun x y ↦
    (hle_raw x y).trans (exists_congr fun z ↦ by rw [hadd_comm z x])
  have hadd_cancel : ∀ x y z : M, x + z = y + z → x = y := fun x y z ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 3 := ((&0 + &2) =' (&1 + &2)) ⟹ (&0 =' &1)
    have h := iopen_ind₃ M φ
      ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF) x y
      (by simp [φ, hadd0]) (fun w ih heq ↦ by
        simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_add,
          realize_bvar_wt] at ih heq ⊢
        change x + w = y + w → x = y at ih; change x + (w + 1) = y + (w + 1) at heq
        rw [haddS, haddS] at heq; exact ih (hsuccInj _ _ heq)) z
    simpa [φ] using h
  have hzero_mul : ∀ x : M, 0 * x = 0 := fun x ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 1 := (0 * &0) =' 0
    have h := iopen_ind₁ M φ (BoundedFormula.IsAtomic.equal _ _).isQF (by simp [φ, hmul0])
      (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_mul, realize_zero,
          realize_bvar_wt] at ih ⊢
        change 0 * (w + 1) = 0; change 0 * w = 0 at ih; rw [hmulS, ih, hadd0]) x
    simpa [φ] using h
  have hmul1 : ∀ x : M, x * 1 = x := fun x ↦ by rw [← hzero_add 1, hmulS, hmul0, hzero_add]
  have hone_mul : ∀ x : M, 1 * x = x := fun x ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 1 := (1 * &0) =' &0
    have h := iopen_ind₁ M φ (BoundedFormula.IsAtomic.equal _ _).isQF (by simp [φ, hmul0])
      (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_mul, realize_one,
          realize_bvar_wt] at ih ⊢
        change 1 * (w + 1) = w + 1; change 1 * w = w at ih; rw [hmulS, ih]) x
    simpa [φ] using h
  have hleft_distrib : ∀ x y z : M, x * (y + z) = x * y + x * z := fun x y z ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 3 :=
      (&0 * (&1 + &2)) =' (&0 * &1 + &0 * &2)
    have h := iopen_ind₃ M φ (BoundedFormula.IsAtomic.equal _ _).isQF x y
      (by simp [φ, hadd0, hmul0]) (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
          realize_bvar_wt] at ih ⊢
        change x * (y + (w + 1)) = x * y + x * (w + 1)
        change x * (y + w) = x * y + x * w at ih
        rw [haddS, hmulS, ih, hmulS, hadd_assoc]) z
    simpa [φ] using h
  have hright_distrib : ∀ x y z : M, (x + y) * z = x * z + y * z := fun x y z ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 3 :=
      ((&0 + &1) * &2) =' (&0 * &2 + &1 * &2)
    have h := iopen_ind₃ M φ (BoundedFormula.IsAtomic.equal _ _).isQF x y
      (by simp [φ, hmul0, hadd0]) (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_add, realize_mul,
          realize_bvar_wt] at ih ⊢
        change (x + y) * (w + 1) = x * (w + 1) + y * (w + 1)
        change (x + y) * w = x * w + y * w at ih
        rw [hmulS, ih, hmulS, hmulS, hadd_assoc, hadd_assoc, ← hadd_assoc (y * w) x y,
          hadd_comm (y * w) x, hadd_assoc x (y * w) y]) z
    simpa [φ] using h
  have hmul_assoc : ∀ x y z : M, (x * y) * z = x * (y * z) := fun x y z ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 3 := ((&0 * &1) * &2) =' (&0 * (&1 * &2))
    have h := iopen_ind₃ M φ (BoundedFormula.IsAtomic.equal _ _).isQF x y (by simp [φ, hmul0])
      (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_mul, realize_bvar_wt] at ih ⊢
        change (x * y) * (w + 1) = x * (y * (w + 1))
        change (x * y) * w = x * (y * w) at ih
        rw [hmulS, ih, hmulS, hleft_distrib]) z
    simpa [φ] using h
  have hsucc_mul : ∀ x y : M, (x + 1) * y = x * y + y := fun x y ↦ by rw [hright_distrib, hone_mul]
  have hmul_comm : ∀ x y : M, x * y = y * x := fun x y ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 2 := (&0 * &1) =' (&1 * &0)
    have h := iopen_ind₂ M φ (BoundedFormula.IsAtomic.equal _ _).isQF x
      (by simp [φ, hmul0, hzero_mul]) (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_mul, realize_bvar_wt] at ih ⊢
        change x * (w + 1) = (w + 1) * x; change x * w = w * x at ih
        rw [hmulS, ih, hsucc_mul]) y
    simpa [φ] using h
  have hadd_eq_zero : ∀ a b : M, a + b = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    rcases hzeroSucc a with rfl | ⟨a', rfl⟩
    · rw [hzero_add] at hab; exact ⟨rfl, hab⟩
    · exfalso; rw [hsucc_add] at hab; exact hsucc0 (a' + b) hab
  have hle_refl : ∀ x : M, x ≤ x := fun x ↦ (hle_iff x x).mpr ⟨0, hadd0 x⟩
  have hle_trans : ∀ x y z : M, x ≤ y → y ≤ z → x ≤ z := fun x y z hxy hyz ↦ by
    obtain ⟨a, ha⟩ := (hle_iff x y).mp hxy; obtain ⟨b, hb⟩ := (hle_iff y z).mp hyz
    exact (hle_iff x z).mpr ⟨a + b, by rw [← hadd_assoc, ha, hb]⟩
  have hle_antisymm : ∀ x y : M, x ≤ y → y ≤ x → x = y := fun x y hxy hyx ↦ by
    obtain ⟨a, ha⟩ := (hle_iff x y).mp hxy; obtain ⟨b, hb⟩ := (hle_iff y x).mp hyx
    have hsum : x + (a + b) = x + 0 := by rw [← hadd_assoc, ha, hb, hadd0]
    have h0' : a + b = 0 :=
      hadd_cancel (a + b) 0 x (by rw [hadd_comm (a + b) x, hsum, hadd_comm 0 x])
    obtain ⟨rfl, _⟩ := hadd_eq_zero a b h0'; rw [← ha, hadd0]
  have hle_total : ∀ x y : M, x ≤ y ∨ y ≤ x := fun x y ↦ by
    let φ : Language.arithmetic.BoundedFormula Empty 2 := Term.le (&0) (&1) ⊔ Term.le (&1) (&0)
    have hqf : φ.IsQF :=
      (BoundedFormula.IsAtomic.rel leSymb _).isQF.sup (BoundedFormula.IsAtomic.rel leSymb _).isQF
    have h := iopen_ind₂ M φ hqf x
      (by simp only [φ, BoundedFormula.realize_sup, Term.realize_le]
          exact Or.inr ((hle_iff 0 x).mpr ⟨x, hzero_add x⟩))
      (fun w ih ↦ by
        simp only [φ, BoundedFormula.realize_sup, Term.realize_le] at ih ⊢
        rcases ih with hxw | hwx
        · obtain ⟨z, hz⟩ := (hle_iff x w).mp hxw
          exact Or.inl ((hle_iff x (w + 1)).mpr ⟨z + 1, by rw [← hadd_assoc, hz]⟩)
        · obtain ⟨z, hz⟩ := (hle_iff w x).mp hwx
          rcases hzeroSucc z with rfl | ⟨z', rfl⟩
          · rw [hadd0] at hz; subst hz; exact Or.inl ((hle_iff w (w + 1)).mpr ⟨1, rfl⟩)
          · exact Or.inr ((hle_iff (w + 1) x).mpr ⟨z', by rw [hsucc_add, ← haddS, hz]⟩)) y
    simpa [φ] using h
  have hzero_ne_one : (0 : M) ≠ 1 := fun h01 ↦ hsucc0 0 ((hzero_add 1).trans h01.symm)
  let _ : LinearOrder M :=
    { toLE := leOfStructure M, le_refl := hle_refl, le_trans := hle_trans,
      le_antisymm := hle_antisymm, le_total := hle_total, toDecidableLE := Classical.decRel _ }
  have hlt_iff : ∀ x y : M, x < y ↔ ∃ z : M, z ≠ 0 ∧ x + z = y := fun x y ↦ by
    rw [lt_iff_le_and_ne]; constructor
    · rintro ⟨hxy, hne⟩; obtain ⟨z, hz⟩ := (hle_iff x y).mp hxy
      exact ⟨z, fun hz0 ↦ hne (by subst hz0; rwa [hadd0] at hz), hz⟩
    · rintro ⟨z, hz0, hz⟩; refine ⟨(hle_iff x y).mpr ⟨z, hz⟩, fun hxy ↦ ?_⟩
      subst hxy; exact hz0 (hadd_cancel z 0 x (by rw [hadd_comm z x, hz, hadd_comm 0 x, hadd0]))
  have hadd_lt_add_right : ∀ x y z : M, x < y → x + z < y + z := fun x y z hxy ↦ by
    obtain ⟨a, ha0, ha⟩ := (hlt_iff x y).mp hxy
    exact (hlt_iff (x + z) (y + z)).mpr
      ⟨a, ha0, by rw [hadd_assoc, hadd_comm z a, ← hadd_assoc, ha]⟩
  have hmul_lt_mul_right_pos : ∀ x y z : M, x < y ∧ 0 < z → x * z < y * z := by
    rintro x y z ⟨hxy, hz⟩; obtain ⟨a, ha0, ha⟩ := (hlt_iff x y).mp hxy
    refine (hlt_iff (x * z) (y * z)).mpr ⟨a * z, fun haz0 ↦ ?_, by rw [← ha, hright_distrib]⟩
    rcases hzeroSucc a with rfl | ⟨a', rfl⟩; · exact ha0 rfl
    rcases hzeroSucc z with rfl | ⟨z', rfl⟩; · exact hz.ne' rfl
    rw [hmulS, haddS] at haz0; exact hsucc0 _ haz0
  have hdiscrete : ∀ x y : M, x < y ↔ x + 1 ≤ y := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · obtain ⟨a, ha0, ha⟩ := (hlt_iff x y).mp hxy
      rcases hzeroSucc a with rfl | ⟨a', rfl⟩; · exact (ha0 rfl).elim
      exact (hle_iff (x + 1) y).mpr ⟨a', by rw [hsucc_add, ← haddS, ha]⟩
    · obtain ⟨a, ha⟩ := (hle_iff (x + 1) y).mp hxy
      exact (hlt_iff x y).mpr ⟨a + 1, hsucc0 a, by rw [haddS, ← hsucc_add, ha]⟩
  rw [paMinusTheory_def, Theory.model_union_iff]
  have hlin : Language.arithmetic.OrderedStructure M := ⟨fun v ↦ relMap_le v⟩
  refine ⟨Language.model_linearOrder (L := Language.arithmetic) (M := M), ?_⟩
  simp only [Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨realize_addAssocSentence.mpr hadd_assoc, realize_addCommSentence.mpr hadd_comm,
    realize_addZeroSentence.mpr hadd0, realize_mulAssocSentence.mpr hmul_assoc,
    realize_mulCommSentence.mpr hmul_comm, realize_mulOneSentence.mpr hmul1,
    realize_mulZeroSentence.mpr hmul0, realize_leftDistribSentence.mpr hleft_distrib,
    realize_zeroNeOneSentence.mpr hzero_ne_one,
    realize_addLtAddRightSentence.mpr hadd_lt_add_right,
    realize_mulLtMulRightPosSentence.mpr hmul_lt_mul_right_pos,
    realize_leIffExistsAddSentence.mpr hle_iff, realize_discreteArithSentence.mpr hdiscrete⟩

/-- Every model `M ⊨ qIOpenTheory` canonically models `paMinusTheory`. -/
instance instModelsPaMinusOfQIOpen (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ qIOpenTheory] : M ⊨ paMinusTheory :=
  models_paMinusTheory_of_models_qIOpenTheory M

/-- Bounded induction transition principle for quantifier-free formulas (`IsQF`) over
`qIOpenTheory`: if `φ(u, 0)` holds and `¬ φ(u, b)`, there exists `r < b` with
`φ(u, r) ∧ ¬ φ(u, r + 1)`. -/
theorem exists_transition_of_isQF {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (hqf : φ.IsQF)
    (u : Fin k → M) (b : M)
    (h0 : φ.Realize Empty.elim (Fin.snoc u 0))
    (hb : ¬ φ.Realize Empty.elim (Fin.snoc u b)) :
    ∃ r < b, φ.Realize Empty.elim (Fin.snoc u r) ∧ ¬ φ.Realize Empty.elim (Fin.snoc u (r + 1)) := by
  by_contra hno; push Not at hno
  let φ' : Language.arithmetic.BoundedFormula Empty (k + 2) := (φ.liftAt 1 k).castLE (by omega)
  let ψ : Language.arithmetic.BoundedFormula Empty (k + 2) :=
    (Term.le (&(Fin.last (k + 1))) (&(Fin.castSucc (Fin.last k)))) ⟹ φ'
  have hψ_qf : ψ.IsQF := (BoundedFormula.IsAtomic.rel leSymb _).isQF.imp hqf.liftAt.castLE
  have hreal : ∀ x : M, ψ.Realize Empty.elim (Fin.snoc (Fin.snoc u b) x) ↔
      (x ≤ b → φ.Realize Empty.elim (Fin.snoc u x)) := fun x ↦ by
    simp only [ψ, BoundedFormula.realize_imp, Term.realize_le, Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, φ',
      BoundedFormula.realize_castLE_of_eq (rfl : k + 1 + 1 = k + 2)]
    refine imp_congr_right fun _ ↦ ?_
    have h := BoundedFormula.realize_liftAt_one (φ := φ) (m := k)
      (v := (Empty.elim : Empty → M)) (xs := Fin.snoc (Fin.snoc u b) x) (hmn := Nat.le_succ k)
    refine h.trans (iff_of_eq (congrArg (φ.Realize Empty.elim) ?_))
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [j.isLt]
  refine hb ((hreal b).mp (realize_qIOpen_induction ψ hψ_qf (Fin.snoc u b)
    ((hreal 0).mpr fun _ ↦ h0) (fun x hx ↦ (hreal (x + 1)).mpr fun hx1b ↦ ?_) b) le_rfl)
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hxb : x < b := lt_of_lt_of_le (lt_add_of_pos_right x zero_lt_one) hx1b
  exact hno x hxb ((hreal x).mp hx hxb.le)

/-- Euclidean division in any model `M ⊨ qIOpenTheory`: for `0 < y`, every `x` decomposes as
`x = q * y + r` with `r < y`. -/
theorem exists_divMod_of_models_qIOpenTheory {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x y : M) (hy : 0 < y) :
    ∃ q r : M, r < y ∧ x = q * y + r := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 3 := Term.le (&2 * &1) (&0)
  have hqf : φ.IsQF := (BoundedFormula.IsAtomic.rel leSymb _).isQF
  have hreal : ∀ q : M, φ.Realize Empty.elim (Fin.snoc ![x, y] q) ↔ q * y ≤ x := fun q ↦ by
    simp [φ]
  have h0 : φ.Realize Empty.elim (Fin.snoc ![x, y] 0) := by rw [hreal, zero_mul]; exact zero_le
  have hb : ¬ φ.Realize Empty.elim (Fin.snoc ![x, y] (x + 1)) := by
    rw [hreal]
    have h1y : 1 ≤ y := by simpa only [zero_add] using Order.add_one_le_iff.mpr hy
    have hmul1 : x + 1 ≤ (x + 1) * y := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1y (zero_le : (0 : M) ≤ x + 1)
    exact not_le_of_gt (lt_of_lt_of_le (lt_add_of_pos_right x zero_lt_one) hmul1)
  obtain ⟨q, _, hq, hq1⟩ := exists_transition_of_isQF φ hqf ![x, y] (x + 1) h0 hb
  rw [hreal] at hq hq1; obtain ⟨r, hr⟩ := exists_add_of_le hq
  refine ⟨q, r, ?_, hr⟩
  by_contra hr_ge
  exact hq1 (calc
    (q + 1) * y = q * y + y := by rw [add_mul, one_mul]
    _ ≤ q * y + r := add_le_add_right (le_of_not_gt hr_ge) (q * y)
    _ = x := hr.symm)

private lemma divMod_unique_wt {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]
    {a m q₁ r₁ q₂ r₂ : M} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (h₁ : a = q₁ * m + r₁) (h₂ : a = q₂ * m + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hm : 0 < m := lt_of_le_of_lt zero_le hr₁
  have hle_eq : ∀ {q₁ q₂ r₁ r₂ : M}, q₁ * m + r₁ = q₂ * m + r₂ → r₁ < m → q₁ < q₂ → False :=
    fun {q₁ q₂ r₁ r₂} heq hr₁ hlt ↦ not_le_of_gt hr₁ <| le_of_add_le_add_left <| calc
      q₁ * m + m = (q₁ + 1) * m := by ring
      _ ≤ q₂ * m := mul_le_mul_of_nonneg_right (Order.add_one_le_iff.mpr hlt) hm.le
      _ ≤ q₁ * m + r₁ := heq ▸ le_self_add
  have hq_eq : q₁ = q₂ := (lt_trichotomy q₁ q₂).elim
    (fun h ↦ (hle_eq (h₁.symm.trans h₂) hr₁ h).elim)
    (fun h ↦ h.elim id fun h' ↦ (hle_eq (h₂.symm.trans h₁) hr₂ h').elim)
  subst hq_eq; exact ⟨rfl, add_left_cancel (h₁.symm.trans h₂)⟩

/-- Uniqueness of Euclidean division in any model `M ⊨ qIOpenTheory`: for `0 < y`, there exists a
unique pair `(q, r)` with `r < y` and `x = q * y + r`. -/
theorem existsUnique_divMod_of_models_qIOpenTheory {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (x y : M) (hy : 0 < y) :
    ∃! qr : M × M, qr.2 < y ∧ x = qr.1 * y + qr.2 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨q, r, hr, hqr⟩ := exists_divMod_of_models_qIOpenTheory x y hy
  exact ⟨(q, r), ⟨hr, hqr⟩, fun ⟨q', r'⟩ ⟨hr', hqr'⟩ ↦
    Prod.ext (divMod_unique_wt hr' hr hqr' hqr).1 (divMod_unique_wt hr' hr hqr' hqr).2⟩

private def arithPowTerm2 : ℕ → Language.arithmetic.Term (Empty ⊕ Fin 2)
  | 0 => 1
  | m + 1 => arithPowTerm2 m * &1

private lemma realize_arithPowTerm2 {M : Type*} [CommSemiring M] [LE M] [CompatibleArithmetic M]
    (m : ℕ) (c r : M) :
    (arithPowTerm2 m).realize (Sum.elim Empty.elim (Fin.snoc ![c] r)) = r ^ m := by
  induction m with
  | zero => simp [arithPowTerm2]
  | succ m ih => simp only [arithPowTerm2, realize_mul, _root_.pow_succ, ih]; rfl

/-- Existence of integer $k$-th root floors in any model `M ⊨ qIOpenTheory`: for every `c : M`
and standard `0 < k`, there exists `r : M` with `r ^ k ≤ c < (r + 1) ^ k`. -/
theorem exists_root_floor_of_models_qIOpenTheory {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) {k : ℕ} (hk : 0 < k) :
    ∃ r : M, r ^ k ≤ c ∧ c < (r + 1) ^ k := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 2 := Term.le (arithPowTerm2 k) (&0)
  have hqf : φ.IsQF := (BoundedFormula.IsAtomic.rel leSymb _).isQF
  have hreal : ∀ r : M, φ.Realize Empty.elim (Fin.snoc ![c] r) ↔ r ^ k ≤ c := fun r ↦ by
    simp only [φ, Term.realize_le, realize_arithPowTerm2]; rfl
  have h0 : φ.Realize Empty.elim (Fin.snoc ![c] 0) := by
    rw [hreal, zero_pow hk.ne']; exact zero_le
  have hb : ¬ φ.Realize Empty.elim (Fin.snoc ![c] (c + 1)) := by
    rw [hreal]
    have hpow_le : ∀ m : ℕ, c + 1 ≤ (c + 1) ^ (m + 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [_root_.pow_succ (c + 1) (m + 1)]
        have hm := mul_le_mul_of_nonneg_left (le_add_self : (1 : M) ≤ c + 1)
          (zero_le : (0 : M) ≤ (c + 1) ^ (m + 1))
        exact ih.trans (by simpa only [mul_one] using hm)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
    exact not_le_of_gt ((lt_add_of_pos_right c zero_lt_one).trans_le (hpow_le k'))
  obtain ⟨r, _, hr, hr1⟩ := exists_transition_of_isQF φ hqf ![c] (c + 1) h0 hb
  rw [hreal] at hr hr1; exact ⟨r, hr, lt_of_not_ge hr1⟩

private lemma pow_mono_paMinus {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] {a b : M} (hab : a ≤ b) :
    ∀ m : ℕ, a ^ m ≤ b ^ m
  | 0 => by simp
  | m + 1 => by
    rw [_root_.pow_succ, _root_.pow_succ]
    exact mul_le_mul (pow_mono_paMinus hab m) hab zero_le zero_le

/-- Existence and uniqueness of integer $k$-th root floors in any model `M ⊨ qIOpenTheory`: for
every `c : M` and standard `0 < k`, there exists a unique `r : M` with `r ^ k ≤ c < (r + 1) ^ k`. -/
theorem existsUnique_root_floor_of_models_qIOpenTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (c : M) {k : ℕ} (hk : 0 < k) :
    ∃! r : M, r ^ k ≤ c ∧ c < (r + 1) ^ k := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨r, hr_le, hr_lt⟩ := exists_root_floor_of_models_qIOpenTheory c hk
  refine ⟨r, ⟨hr_le, hr_lt⟩, fun r' ⟨hr'_le, hr'_lt⟩ ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · exact absurd ((pow_mono_paMinus (Order.add_one_le_iff.mpr hlt) k).trans hr_le)
      (not_le_of_gt hr'_lt)
  · rfl
  · exact absurd ((pow_mono_paMinus (Order.add_one_le_iff.mpr hgt) k).trans hr'_le)
      (not_le_of_gt hr_lt)

end QIOpenArithmetic

/-! ### 3. Hierarchy Bridges and Binary Exponentiation $\mathsf{Exp}$ -/

/-- Semantic equivalence of `iDelta0Theory` ($\mathsf{PA}^- + \mathrm{I}\Delta_0$) and
`qIDelta0Theory` ($\mathsf{Q} + \mathrm{I}\Delta_0$). -/
theorem models_iDelta0Theory_iff_models_qIDelta0Theory (M : Type*)
    [Language.arithmetic.Structure M] :
    (M ⊨ iDelta0Theory) ↔ (M ⊨ qIDelta0Theory) := by
  rw [iDelta0Theory_def, qIDelta0Theory_def, Theory.model_union_iff, Theory.model_union_iff]
  refine ⟨fun ⟨hpa, hd0⟩ ↦ ⟨@models_robinsonQ_of_models_paMinusTheory M _ hpa, hd0⟩,
    fun ⟨hq, hd0⟩ ↦ ?_⟩
  have hqiopen : M ⊨ qIOpenTheory := by
    rw [qIOpenTheory_def, Theory.model_union_iff]
    exact ⟨hq, hd0.mono iOpenSchema_subset_delta0InductionSchema⟩
  exact ⟨@models_paMinusTheory_of_models_qIOpenTheory M _ hqiopen, hd0⟩

/-- Every model of `qIDelta0Theory` models `iDelta0Theory`. -/
instance instModelsIDelta0OfQIDelta0 (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ qIDelta0Theory] : M ⊨ iDelta0Theory :=
  (models_iDelta0Theory_iff_models_qIDelta0Theory M).mpr h

/-- Every model of `iDelta0Theory` models `qIDelta0Theory`. -/
instance instModelsQIDelta0OfIDelta0 (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ iDelta0Theory] : M ⊨ qIDelta0Theory :=
  (models_iDelta0Theory_iff_models_qIDelta0Theory M).mp h

/-- Every model of `iDelta0Theory` models `qIOpenTheory`. -/
instance instModelsQIOpenOfIDelta0 (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ iDelta0Theory] : M ⊨ qIOpenTheory :=
  (instModelsQIDelta0OfIDelta0 M).mono qIOpenTheory_subset_qIDelta0Theory

/-- Every model of `peanoTheory` models `qIOpenTheory`. -/
instance instModelsQIOpenOfPeano (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] : M ⊨ qIOpenTheory :=
  @instModelsQIOpenOfIDelta0 M _ (models_iDelta0Theory_of_models_peanoTheory M)

/-- Every model of `qIDelta0ExpTheory` models `qIDelta0Theory`. -/
instance instModelsQIDelta0OfQIDelta0Exp (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ qIDelta0ExpTheory] : M ⊨ qIDelta0Theory :=
  h.mono qIDelta0Theory_subset_qIDelta0ExpTheory

/-- Every model of `qIDelta0ExpTheory` ($\mathsf{Q} + \mathrm{I}\Delta_0 + \mathsf{Exp}$) models
`iDelta0ExpTheory` ($\mathrm{I}\Delta_0 + \mathsf{Exp}$) by specializing binary exponentiation at
base $1 + 1$. -/
theorem models_iDelta0ExpTheory_of_models_qIDelta0ExpTheory (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ qIDelta0ExpTheory] : M ⊨ iDelta0ExpTheory := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  rw [iDelta0ExpTheory_def, Theory.model_insert_iff]
  refine ⟨realize_expSentence_iff.mpr fun x ↦ ?_, inferInstance⟩
  have hbin : M ⊨ binaryExpSentence :=
    Theory.realize_sentence_of_mem qIDelta0ExpTheory binaryExpSentence_mem_qIDelta0ExpTheory
  obtain ⟨y, c, d, hw⟩ := (realize_binaryExpSentence_iff.mp hbin) (1 + 1) x
  obtain ⟨h0, hstep, hx⟩ := (realize_binaryExpWitnessFormula_iff (1 + 1) x y c d).mp hw
  refine ⟨y, (realize_expGraphFormula_iff x y).mpr ⟨c, d,
    (realize_expWitnessFormula_iff x y c d).mpr ⟨h0, fun i hi ↦ ?_, hx⟩⟩⟩
  obtain ⟨u, huc, hui, hus⟩ := hstep i hi
  rw [add_mul, one_mul] at hus
  exact ⟨u, huc, hui, hus⟩

/-- Every model of `qIDelta0ExpTheory` canonically models `iDelta0ExpTheory`. -/
instance instModelsIDelta0ExpOfQIDelta0Exp (M : Type*) [Language.arithmetic.Structure M]
    [M ⊨ qIDelta0ExpTheory] : M ⊨ iDelta0ExpTheory :=
  models_iDelta0ExpTheory_of_models_qIDelta0ExpTheory M

section BinaryExpArithmetic

/-- Uniqueness of the value `y` witnessed by `binaryExpWitnessFormula` for given `(b, x)` in any
model of `iDelta0Theory`. -/
theorem binaryExpWitnessFormula_unique {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0Theory] {b x y₁ y₂ c₁ d₁ c₂ d₂ : M}
    (h₁ : binaryExpWitnessFormula.Realize Empty.elim ![b, x, y₁, c₁, d₁])
    (h₂ : binaryExpWitnessFormula.Realize Empty.elim ![b, x, y₂, c₂, d₂]) : y₁ = y₂ := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨h0₁, hstep₁, hx₁⟩ := (realize_binaryExpWitnessFormula_iff b x y₁ c₁ d₁).mp h₁
  obtain ⟨h0₂, hstep₂, hx₂⟩ := (realize_binaryExpWitnessFormula_iff b x y₂ c₂ d₂).mp h₂
  let φ : Language.arithmetic.BoundedFormula Empty 7 :=
    Term.le (L := Language.arithmetic) (&6) (&1) ⟹ bdExLe (&2)
      (betaRemFormula.substBound ![&2, &3, &6, &7] ⊓ betaRemFormula.substBound ![&4, &5, &6, &7])
  have hφ_d0 : φ.IsOrderDelta0 := (isOrderDelta0_term_le_wt _ _).imp (.bdExLe _
    ((isOrderDelta0_betaRemFormula.substBound _).inf (isOrderDelta0_betaRemFormula.substBound _)))
  have hφ : ∀ i : M, φ.Realize Empty.elim (Fin.snoc ![b, x, c₁, d₁, c₂, d₂] i) ↔
      i ≤ x → ∃ u ≤ c₁, betaRemFormula.Realize Empty.elim ![c₁, d₁, i, u] ∧
        betaRemFormula.Realize Empty.elim ![c₂, d₂, i, u] := fun i ↦ by
    simp only [φ, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, realize_subst4_wt, realize_bvar_wt, fin_snoc_6_wt]
    exact imp_congr_right fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  obtain ⟨u, _, hu₁, hu₂⟩ := (hφ x).mp (realize_delta0_induction hφ_d0 ![b, x, c₁, d₁, c₂, d₂]
    ((hφ 0).mpr fun _ ↦ by
      obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c₁ d₁ 0 1).mp h0₁
      exact ⟨1, hdiv.symm ▸ le_add_self, h0₁, h0₂⟩)
    (fun i hi ↦ (hφ (i + 1)).mpr fun hi1 ↦ by
      have hix : i < x := Order.add_one_le_iff.mp hi1
      obtain ⟨u, _, hu₁, hu₂⟩ := (hφ i).mp hi hix.le
      obtain ⟨u₁, _, hb₁, hb₁'⟩ := hstep₁ i hix; obtain ⟨u₂, _, hb₂, hb₂'⟩ := hstep₂ i hix
      rw [betaRemFormula_unique hb₁ hu₁] at hb₁'; rw [betaRemFormula_unique hb₂ hu₂] at hb₂'
      obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c₁ d₁ (i + 1) (b * u)).mp hb₁'
      exact ⟨b * u, hdiv.symm ▸ le_add_self, hb₁', hb₂'⟩) x) le_rfl
  exact (betaRemFormula_unique hx₁ hu₁).trans (betaRemFormula_unique hu₂ hx₂)

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ qIDelta0ExpTheory]

/-- Existence and uniqueness of the value $b^x$ witnessed by `binaryExpWitnessFormula` in any
model `M ⊨ qIDelta0ExpTheory`. -/
theorem existsUnique_binaryExpWitness (b x : M) :
    ∃! y : M, ∃ c d : M, binaryExpWitnessFormula.Realize Empty.elim ![b, x, y, c, d] := by
  have hbin : M ⊨ binaryExpSentence :=
    Theory.realize_sentence_of_mem qIDelta0ExpTheory binaryExpSentence_mem_qIDelta0ExpTheory
  obtain ⟨y, c, d, hw⟩ := (realize_binaryExpSentence_iff.mp hbin) b x
  exact ⟨y, ⟨c, d, hw⟩, fun _ ⟨_, _, hw'⟩ ↦ binaryExpWitnessFormula_unique hw' hw⟩

/-- Total binary exponentiation `binaryExpOp b x` ($b^x$) in any model `M ⊨ qIDelta0ExpTheory`. -/
noncomputable def binaryExpOp (b x : M) : M := (existsUnique_binaryExpWitness b x).choose

theorem binaryExpOp_def (b x : M) :
    binaryExpOp b x = (existsUnique_binaryExpWitness b x).choose := by rfl

/-- Witnessing property of `binaryExpOp b x`. -/
theorem binaryExpOp_spec (b x : M) :
    ∃ c d : M, binaryExpWitnessFormula.Realize Empty.elim ![b, x, binaryExpOp b x, c, d] := by
  exact (existsUnique_binaryExpWitness b x).choose_spec.1

/-- Graph characterization of `binaryExpOp`. -/
theorem binaryExpOp_eq_iff (b x y : M) :
    binaryExpOp b x = y ↔
      ∃ c d : M, binaryExpWitnessFormula.Realize Empty.elim ![b, x, y, c, d] := by
  exact ⟨fun h ↦ h ▸ binaryExpOp_spec b x,
    fun hy ↦ (existsUnique_binaryExpWitness b x).unique (binaryExpOp_spec b x) hy⟩

private lemma betaRem_of_binaryExpWitness_le {b x c d j : M}
    (hw : binaryExpWitnessFormula.Realize Empty.elim ![b, x, binaryExpOp b x, c, d]) (hj : j ≤ x) :
    binaryExpOp b j ≤ c ∧ betaRemFormula.Realize Empty.elim ![c, d, j, binaryExpOp b j] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨h0, hstep, _⟩ := (realize_binaryExpWitnessFormula_iff b x (binaryExpOp b x) c d).mp hw
  obtain ⟨v, hv⟩ := betaRemFormula_exists c d j
  have hbj : binaryExpOp b j = v := (binaryExpOp_eq_iff b j v).mpr
    ⟨c, d, (realize_binaryExpWitnessFormula_iff b j v c d).mpr
      ⟨h0, fun i hi ↦ hstep i (hi.trans_le hj), hv⟩⟩
  rw [hbj]
  obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c d j v).mp hv
  exact ⟨hdiv.symm ▸ le_add_self, hv⟩

/-- Base value `binaryExpOp b 0 = 1`. -/
@[simp, grind =] theorem binaryExpOp_zero (b : M) : binaryExpOp b 0 = 1 := by
  obtain ⟨c, d, hw⟩ := binaryExpOp_spec b 0
  obtain ⟨h0, _, hx⟩ := (realize_binaryExpWitnessFormula_iff b 0 (binaryExpOp b 0) c d).mp hw
  exact betaRemFormula_unique hx h0

/-- Successor recursion `binaryExpOp b (x + 1) = b * binaryExpOp b x`. -/
@[simp, grind =] theorem binaryExpOp_succ (b x : M) :
    binaryExpOp b (x + 1) = b * binaryExpOp b x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, d, hw⟩ := binaryExpOp_spec b (x + 1)
  have hlt : x < x + 1 := lt_add_of_pos_right x zero_lt_one
  have ⟨_, hbx⟩ := betaRem_of_binaryExpWitness_le hw hlt.le
  obtain ⟨_, hstep, hx1⟩ :=
    (realize_binaryExpWitnessFormula_iff b (x + 1) (binaryExpOp b (x + 1)) c d).mp hw
  obtain ⟨u, _, hux, hus⟩ := hstep x hlt
  rw [betaRemFormula_unique hux hbx] at hus
  exact betaRemFormula_unique hx1 hus

/-- `binaryExpOp b` agrees with ring powers `b ^ k` on standard natural exponents `k : ℕ`. -/
theorem binaryExpOp_natCast (b : M) (k : ℕ) : binaryExpOp b (k : M) = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, binaryExpOp_succ, ih, _root_.pow_succ']

/-- Exponential law `binaryExpOp b (x + y) = binaryExpOp b x * binaryExpOp b y`. -/
theorem binaryExpOp_add (b x y : M) :
    binaryExpOp b (x + y) = binaryExpOp b x * binaryExpOp b y := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c₁, d₁, hw₁⟩ := binaryExpOp_spec b (x + y)
  obtain ⟨c₂, d₂, hw₂⟩ := binaryExpOp_spec b y
  let φ : Language.arithmetic.BoundedFormula Empty 8 :=
    Term.le (L := Language.arithmetic) (&7) (&2) ⟹ bdExLe (&5)
      (betaRemFormula.substBound ![&5, &6, &7, &8] ⊓
        betaRemFormula.substBound ![&3, &4, &0 + &7, &1 * &8])
  have hφ_d0 : φ.IsOrderDelta0 := (isOrderDelta0_term_le_wt _ _).imp (.bdExLe _
    ((isOrderDelta0_betaRemFormula.substBound _).inf (isOrderDelta0_betaRemFormula.substBound _)))
  let u : Fin 7 → M := ![x, binaryExpOp b x, y, c₁, d₁, c₂, d₂]
  have hφ : ∀ j : M, φ.Realize Empty.elim (Fin.snoc u j) ↔
      j ≤ y → ∃ v ≤ c₂, betaRemFormula.Realize Empty.elim ![c₂, d₂, j, v] ∧
        betaRemFormula.Realize Empty.elim ![c₁, d₁, x + j, binaryExpOp b x * v] := fun j ↦ by
    simp only [φ, u, BoundedFormula.realize_imp, Term.realize_le, realize_bdExLe,
      BoundedFormula.realize_inf, realize_subst4_wt, realize_add, realize_mul, realize_bvar_wt]
    exact imp_congr_right fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  obtain ⟨v, _, hv₂, hv₁⟩ := (hφ y).mp (realize_delta0_induction hφ_d0 u
    ((hφ 0).mpr fun _ ↦ by
      obtain ⟨hc, h0₂⟩ := betaRem_of_binaryExpWitness_le hw₂ zero_le
      rw [binaryExpOp_zero] at hc h0₂
      exact ⟨1, hc, h0₂, by simpa only [add_zero, mul_one] using
        (betaRem_of_binaryExpWitness_le hw₁ (le_self_add : x ≤ x + y)).2⟩)
    (fun j hj ↦ (hφ (j + 1)).mpr fun hj1 ↦ by
      have hjy : j < y := Order.add_one_le_iff.mp hj1
      obtain ⟨v, _, hv₂, hv₁⟩ := (hφ j).mp hj hjy.le
      have hv_eq := betaRemFormula_unique hv₂ (betaRem_of_binaryExpWitness_le hw₂ hjy.le).2
      obtain ⟨hc₂, hbr₂⟩ := betaRem_of_binaryExpWitness_le hw₂ hj1
      have hbr₁ := (betaRem_of_binaryExpWitness_le hw₁ (add_le_add le_rfl hj1)).2
      have heq₁ := betaRemFormula_unique
        (betaRem_of_binaryExpWitness_le hw₁ (add_le_add le_rfl hjy.le)).2 hv₁
      rw [binaryExpOp_succ, ← hv_eq] at hc₂ hbr₂
      rw [← add_assoc, binaryExpOp_succ, heq₁, mul_left_comm, add_assoc] at hbr₁
      exact ⟨b * v, hc₂, hbr₂, hbr₁⟩) y) le_rfl
  rw [betaRemFormula_unique hv₂ (betaRem_of_binaryExpWitness_le hw₂ le_rfl).2] at hv₁
  exact betaRemFormula_unique (betaRem_of_binaryExpWitness_le hw₁ le_rfl).2 hv₁

/-- Compatibility of `binaryExpOp` at base `2` with `pow2` from `IDelta0Exp`. -/
theorem binaryExpOp_two_eq_pow2 (x : M) : binaryExpOp (2 : M) x = pow2 x := by
  obtain ⟨c, d, hw⟩ := binaryExpOp_spec (2 : M) x
  obtain ⟨h0, hstep, hx⟩ :=
    (realize_binaryExpWitnessFormula_iff (2 : M) x (binaryExpOp 2 x) c d).mp hw
  refine (expGraphFormula_iff_eq_pow2 x (binaryExpOp 2 x)).mp
    ((realize_expGraphFormula_iff x (binaryExpOp 2 x)).mpr
      ⟨c, d, (realize_expWitnessFormula_iff x (binaryExpOp 2 x) c d).mpr
        ⟨h0, fun i hi ↦ ?_, hx⟩⟩)
  obtain ⟨u, huc, hui, hus⟩ := hstep i hi
  rw [two_mul] at hus
  exact ⟨u, huc, hui, hus⟩

end BinaryExpArithmetic

/-! ### 4. Soundness on $\mathsf{PA}$ and `ℕ`, and Separation on `NonnegIntPoly` -/

private lemma betaRem_of_betaFormula_wt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {code c d i v : M}
    (hpair : pairFormula.Realize Empty.elim ![c, d, code]) :
    betaFormula.Realize Empty.elim ![code, i, v] ↔
      betaRemFormula.Realize Empty.elim ![c, d, i, v] := by
  have hle := pairFormula_le_of_models_peanoTheory hpair
  have hunp := existsUnique_unpair_of_models_peanoTheory code
  rw [betaFormula_def, realize_betaRemFormula_iff]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_wt, Term.realize_lt,
    BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_one, realize_bvar_wt]
  change (∃ a ≤ code, ∃ b ≤ code, (pairFormula.Realize Empty.elim ![a, b, code] ∧
    v < (i + 1) * b + 1) ∧ ∃ q ≤ a, a = q * ((i + 1) * b + 1) + v) ↔ _
  refine ⟨fun ⟨a, ha, b, hb, ⟨hp, hlt⟩, q, hqa, hdiv⟩ ↦ ?_, fun ⟨q, hqc, hdiv, hlt⟩ ↦
    ⟨c, hle.1, d, hle.2, ⟨hpair, add_comm 1 ((i + 1) * d) ▸ hlt⟩,
      q, hqc, add_comm 1 ((i + 1) * d) ▸ hdiv⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hunp.unique ⟨hp, ha, hb⟩ ⟨hpair, hle.1, hle.2⟩)
  rw [add_comm ((i + 1) * _) 1] at hdiv hlt; exact ⟨q, hqa, hdiv, hlt⟩

/-- Every model of full Peano arithmetic `peanoTheory` models `qIDelta0ExpTheory`. -/
theorem models_qIDelta0ExpTheory_of_models_peanoTheory (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ peanoTheory] : M ⊨ qIDelta0ExpTheory := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hd0 : M ⊨ iDelta0Theory := models_iDelta0Theory_of_models_peanoTheory M
  rw [qIDelta0ExpTheory_def, Theory.model_insert_iff]
  refine ⟨realize_binaryExpSentence_iff.mpr fun b x ↦ ?_,
    @instModelsQIDelta0OfIDelta0 M _ hd0⟩
  let φ : Language.arithmetic.BoundedFormula Empty 2 := ∃' ∃' ∃' binaryExpWitnessFormula
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory φ)
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [realize_inductionSentence, hemp] at hind
  have hφ : ∀ z : M, φ.Realize Empty.elim (Fin.snoc ![b] z) ↔
      ∃ y c d : M, binaryExpWitnessFormula.Realize Empty.elim ![b, z, y, c, d] := fun z ↦ by
    simp only [φ, BoundedFormula.realize_ex, fin_snoc_1_wt, fin_snoc_2_wt, fin_snoc_3_wt,
      fin_snoc_4_wt]
  refine (hφ x).mp (hind ![b] ⟨(hφ 0).mpr ?_, fun n hn ↦ (hφ (n + 1)).mpr ?_⟩ x)
  · have hbr : betaRemFormula.Realize Empty.elim ![(1 : M), 1, 0, 1] :=
      (realize_betaRemFormula_iff_of_paMinus (1 : M) 1 0 1).mpr ⟨by simp, 0, by simp⟩
    exact ⟨1, 1, 1, (realize_binaryExpWitnessFormula_iff b 0 1 1 1).mpr
      ⟨hbr, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le), hbr⟩⟩
  · obtain ⟨y, c, d, hw⟩ := (hφ n).mp hn
    obtain ⟨h0, hstep, hny⟩ := (realize_binaryExpWitnessFormula_iff b n y c d).mp hw
    obtain ⟨code, hpair, _⟩ := existsUnique_pairFormula_of_models_peanoTheory c d
    obtain ⟨code', hpres, hnew⟩ :=
      exists_betaFormula_extend_of_models_peanoTheory code (n + 1) (b * y)
    obtain ⟨⟨c', d'⟩, ⟨hpair', _, _⟩, _⟩ := existsUnique_unpair_of_models_peanoTheory code'
    have heq : ∀ i ≤ n, ∀ v : M, betaRemFormula.Realize Empty.elim ![c', d', i, v] ↔
        betaRemFormula.Realize Empty.elim ![c, d, i, v] := fun i hi v ↦ by
      rw [← betaRem_of_betaFormula_wt hpair', ← betaRem_of_betaFormula_wt hpair]
      exact hpres i (Order.lt_add_one_iff.mpr hi) v
    have hnew' := (betaRem_of_betaFormula_wt hpair').mp hnew
    refine ⟨b * y, c', d', (realize_binaryExpWitnessFormula_iff b (n + 1) (b * y) c' d').mpr
      ⟨(heq 0 zero_le 1).mpr h0, fun i hi ↦ ?_, hnew'⟩⟩
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hlt | rfl
    · obtain ⟨u, _, hu, hbu⟩ := hstep i hlt; have hu' := (heq i hlt.le u).mpr hu
      obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c' d' i u).mp hu'
      exact ⟨u, hdiv.symm ▸ le_add_self, hu',
        (heq (i + 1) (Order.add_one_le_iff.mpr hlt) (b * u)).mpr hbu⟩
    · have hy' := (heq i le_rfl y).mpr hny
      obtain ⟨_, _, hdiv, _⟩ := (realize_betaRemFormula_iff c' d' i y).mp hy'
      exact ⟨y, hdiv.symm ▸ le_add_self, hy', hnew'⟩

end FirstOrder.Arithmetic

namespace Nat

/-- Standard natural numbers `ℕ` model `FirstOrder.Arithmetic.qIOpenTheory`. -/
instance models_qIOpenTheory : ℕ ⊨ FirstOrder.Arithmetic.qIOpenTheory := inferInstance

/-- Standard natural numbers `ℕ` model `FirstOrder.Arithmetic.qIDelta0Theory`. -/
instance models_qIDelta0Theory : ℕ ⊨ FirstOrder.Arithmetic.qIDelta0Theory := inferInstance

/-- Standard natural numbers `ℕ` model `FirstOrder.Arithmetic.qIDelta0ExpTheory`. -/
instance models_qIDelta0ExpTheory : ℕ ⊨ FirstOrder.Arithmetic.qIDelta0ExpTheory :=
  FirstOrder.Arithmetic.models_qIDelta0ExpTheory_of_models_peanoTheory ℕ

/-- Standard natural numbers `ℕ` model `FirstOrder.Arithmetic.binaryExpSentence`. -/
theorem models_binaryExpSentence : ℕ ⊨ FirstOrder.Arithmetic.binaryExpSentence :=
  FirstOrder.Language.Theory.realize_sentence_of_mem FirstOrder.Arithmetic.qIDelta0ExpTheory
    FirstOrder.Arithmetic.binaryExpSentence_mem_qIDelta0ExpTheory

end Nat

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

namespace NonnegIntPoly

/-- Kaye's polynomial semiring `NonnegIntPoly` models Robinson's arithmetic `robinsonQ`. -/
instance models_robinsonQ : NonnegIntPoly ⊨ robinsonQ :=
  models_robinsonQ_of_models_paMinusTheory NonnegIntPoly

/-- Kaye's polynomial semiring `NonnegIntPoly` does not model `qIOpenTheory`, refuting open
induction on `(1 + 1) * q ≤ X`. -/
theorem not_models_qIOpenTheory : ¬ (NonnegIntPoly ⊨ qIOpenTheory) := by
  intro hq
  obtain ⟨q, r, hr, hqr⟩ := exists_divMod_of_models_qIOpenTheory X (2 : NonnegIntPoly) zero_lt_two
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp models_paMinusTheory
  have hr_cases : r = 0 ∨ r = 1 := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl rfl
    · have h1r : (1 : NonnegIntPoly) ≤ r := by
        simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hr0.symm)
      have hr2 : r + 1 ≤ (1 : NonnegIntPoly) + 1 :=
        (one_add_one_eq_two (R := NonnegIntPoly)).symm ▸ Order.add_one_le_iff.mpr hr
      exact Or.inr (le_antisymm (le_of_add_le_add_right hr2) h1r)
  apply NonnegIntPoly.not_exists_even_or_odd_X
  rcases hr_cases with rfl | rfl
  · exact ⟨q, Or.inl (by rw [hqr, add_zero, mul_comm])⟩
  · exact ⟨q, Or.inr (by rw [hqr, mul_comm])⟩

end NonnegIntPoly

/-- `qIOpenTheory` is strictly distinct from `robinsonQ`. -/
theorem qIOpenTheory_ne_robinsonQ : qIOpenTheory ≠ robinsonQ := fun h ↦
  NonnegIntPoly.not_models_qIOpenTheory (h ▸ NonnegIntPoly.models_robinsonQ)

/-- Non-trivial witnesses separating `robinsonQ` from `qIOpenTheory` while confirming soundness of
`qIDelta0ExpTheory` on `ℕ`. -/
theorem not_entails_qIOpenTheory_robinsonQ :
    ℕ ⊨ qIDelta0ExpTheory ∧
      (Nontrivial NonnegIntPoly ∧ NonnegIntPoly ⊨ robinsonQ ∧
        ¬ (NonnegIntPoly ⊨ qIOpenTheory)) :=
  ⟨inferInstance, inferInstance, inferInstance, NonnegIntPoly.not_models_qIOpenTheory⟩

end FirstOrder.Arithmetic
