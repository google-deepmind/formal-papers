module

public import PaperLib.Analysis.AnalyticOMinimality.UniformDerivativeBounds
public import PaperLib.ModelTheory.Semantics.Diagram.Basic
public import PaperLib.ModelTheory.Semantics.Diagram.Examples
public import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
public import PaperLib.ModelTheory.Saturation.GeneratedSubstructure

/-!
# Ordered Expansion Fields and Definable Rational Powers

This module equips models of `(realExpansionTheory F).universalConsequences` (when
`invFunctionFamily ⊆ F`) with compatible ordered-field operations and establishes substructure
closure, embedding preservation, and definable positive rational powers `rootM` / `rpowM`.

## Main declarations

- `FirstOrder.Language.dmmEmbed`, `FirstOrder.Language.RealExpansionField`,
  `FirstOrder.Language.with_orderedField_of_universal`,
  `FirstOrder.Language.realize_of_qf_real`, `FirstOrder.Language.realize_of_sentence_real`.
- `FirstOrder.Language.rootM`, `FirstOrder.Language.rpowM`: definable positive rational powers in
  models of universal consequences of `realExpansionTheory F` with `rootFunctionFamily ⊆ F`.
-/

public section

open FirstOrder FirstOrder.Language Structure

universe w w'

/-! ### 1. Ordered-Field Structure on Universal Models of `realExpansionTheory F` -/

namespace FirstOrder.Language

section RealExpansionCore

variable {F : Real.FunctionFamily}

/-- Interpretation of the built-in real constant symbol `r : ℝ` in a `realExpansion F`-structure. -/
@[expose] def dmmEmbed (F : Real.FunctionFamily) (M : Type w) [(realExpansion F).Structure M]
    (r : ℝ) : M :=
  funMap (L := realExpansion F) (RealExpansionFunc.constSym r) Fin.elim0

lemma realEmbed_def (F : Real.FunctionFamily) (M : Type w) [(realExpansion F).Structure M]
    (r : ℝ) :
    dmmEmbed F M r = funMap (L := realExpansion F) (RealExpansionFunc.constSym r) Fin.elim0 := rfl

@[simp] lemma dmmEmbed_real (F : Real.FunctionFamily) (r : ℝ) : dmmEmbed F ℝ r = r := rfl

/-- Every `realExpansion F`-structure is nonempty (inhabited by `dmmEmbed F M 0`). -/
lemma nonempty_of_realExpansion (F : Real.FunctionFamily) (M : Type w)
    [(realExpansion F).Structure M] : Nonempty M :=
  ⟨dmmEmbed F M 0⟩

private lemma isUniversal_alls_aux {L : Language} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → φ.alls.IsUniversal
  | 0, _, h => h
  | n + 1, φ, h => isUniversal_alls_aux (n := n) (φ := φ.all) h.all

/-- Transfer of any quantifier-free formula valid on `ℝ` to every model of
`(realExpansionTheory F).universalConsequences`. -/
theorem realize_of_qf_real {M : Type w} [(realExpansion F).Structure M]
    [hM : M ⊨ (realExpansionTheory F).universalConsequences]
    {n : ℕ} {φ : (realExpansion F).BoundedFormula Empty n} (hφ : φ.IsQF)
    (hℝ : ∀ x : Fin n → ℝ, φ.Realize Empty.elim x) (x : Fin n → M) :
    φ.Realize Empty.elim x := by
  have hallℝ : Sentence.Realize (M := ℝ) φ.alls := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro y
    convert hℝ y
  have hmem : φ.alls ∈ (realExpansionTheory F).universalConsequences := by
    rw [Theory.mem_universalConsequences]
    refine ⟨isUniversal_alls_aux hφ.isUniversal, fun N v xs ↦ ?_⟩
    rw [Subsingleton.elim v default, Subsingleton.elim xs Fin.elim0]
    exact N.is_model.realize_of_mem φ.alls hallℝ
  have hMalls : Sentence.Realize (M := M) φ.alls := hM.realize_of_mem φ.alls hmem
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hMalls
  convert hMalls x

/-- Transfer of any sentence true in `ℝ` to every model of `realExpansionTheory F`. -/
theorem realize_of_sentence_real {M : Type w} [(realExpansion F).Structure M]
    [hM : M ⊨ realExpansionTheory F] {σ : (realExpansion F).Sentence}
    (hℝ : Sentence.Realize (M := ℝ) σ) : Sentence.Realize (M := M) σ :=
  hM.realize_of_mem σ hℝ

/-- Compatibility of ordered-field instances on `M` with the `realExpansion F`-structure. -/
class RealExpansionField (F : Real.FunctionFamily) (M : Type w)
    [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M] : Prop where
  add_eq : ∀ x y : M, funMap (L := realExpansion F) RealExpansionFunc.addSym ![x, y] = x + y
  mul_eq : ∀ x y : M, funMap (L := realExpansion F) RealExpansionFunc.mulSym ![x, y] = x * y
  zero_eq : dmmEmbed F M 0 = 0
  one_eq : dmmEmbed F M 1 = 1
  neg_one_eq : dmmEmbed F M (-1) = -1

instance instRealExpansionFieldReal (F : Real.FunctionFamily) : RealExpansionField F ℝ where
  add_eq _ _ := rfl
  mul_eq _ _ := rfl
  zero_eq := rfl
  one_eq := rfl
  neg_one_eq := rfl

instance instRealModelsUniversalConsequences (F : Real.FunctionFamily) :
    ℝ ⊨ (realExpansionTheory F).universalConsequences :=
  ⟨fun σ hσ ↦ by
    rw [Theory.mem_universalConsequences] at hσ
    have hR := hσ.2 (@Theory.ModelType.of _ (realExpansionTheory F) ℝ _ ⟨fun _ h ↦ h⟩ _)
      default Fin.elim0
    exact hR⟩

@[simp] lemma realEmbed_zero {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
    [hF : RealExpansionField F M] : dmmEmbed F M 0 = 0 := hF.zero_eq

@[simp] lemma realEmbed_one {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
    [hF : RealExpansionField F M] : dmmEmbed F M 1 = 1 := hF.one_eq

@[simp] lemma funMap_addSym {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
    [hF : RealExpansionField F M] (x y : M) :
    funMap (L := realExpansion F) RealExpansionFunc.addSym ![x, y] = x + y := hF.add_eq x y

@[simp] lemma funMap_mulSym {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
    [hF : RealExpansionField F M] (x y : M) :
    funMap (L := realExpansion F) RealExpansionFunc.mulSym ![x, y] = x * y := hF.mul_eq x y

@[simp] lemma relMap_leSym_iff {M : Type w} [LinearOrder M]
    [(realExpansion F).Structure M] [hO : (realExpansion F).OrderedStructure M] (x y : M) :
    RelMap (L := realExpansion F) RealExpansionRel.leSym ![x, y] ↔ x ≤ y :=
  hO.relMap_leSymb ![x, y]

private def tVar {n : ℕ} (i : Fin n) : (realExpansion F).Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

private def tConst {n : ℕ} (r : ℝ) : (realExpansion F).Term (Empty ⊕ Fin n) :=
  Term.func (RealExpansionFunc.constSym r) Fin.elim0

private def tAdd {n : ℕ} (s t : (realExpansion F).Term (Empty ⊕ Fin n)) :
    (realExpansion F).Term (Empty ⊕ Fin n) :=
  Term.func RealExpansionFunc.addSym ![s, t]

private def tMul {n : ℕ} (s t : (realExpansion F).Term (Empty ⊕ Fin n)) :
    (realExpansion F).Term (Empty ⊕ Fin n) :=
  Term.func RealExpansionFunc.mulSym ![s, t]

private def tUnary {n : ℕ} (sym : (realExpansion F).Functions 1)
    (s : (realExpansion F).Term (Empty ⊕ Fin n)) : (realExpansion F).Term (Empty ⊕ Fin n) :=
  Term.func sym ![s]

private def tLe {n : ℕ} (s t : (realExpansion F).Term (Empty ⊕ Fin n)) :
    (realExpansion F).BoundedFormula Empty n :=
  Relations.boundedFormula (L := realExpansion F) RealExpansionRel.leSym ![s, t]

private lemma isQF_tEq {n : ℕ} (s t : (realExpansion F).Term (Empty ⊕ Fin n)) :
    (s =' t : (realExpansion F).BoundedFormula Empty n).IsQF :=
  (BoundedFormula.IsAtomic.equal s t).isQF

private lemma isQF_tLe {n : ℕ} (s t : (realExpansion F).Term (Empty ⊕ Fin n)) :
    (tLe (F := F) s t).IsQF :=
  (BoundedFormula.IsAtomic.rel (L := realExpansion F) RealExpansionRel.leSym ![s, t]).isQF

private lemma realize_tVar {M : Type w} [(realExpansion F).Structure M] {n : ℕ} (i : Fin n)
    (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (tVar (F := F) i) = x i := rfl

private lemma realize_tConst {M : Type w} [(realExpansion F).Structure M] {n : ℕ} (r : ℝ)
    (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (tConst (F := F) r) = dmmEmbed F M r := by
  change funMap (L := realExpansion F) (RealExpansionFunc.constSym r) _ =
    funMap (L := realExpansion F) (RealExpansionFunc.constSym r) Fin.elim0
  congr 1; exact Subsingleton.elim _ _

private lemma realize_tAdd {M : Type w} [(realExpansion F).Structure M] {n : ℕ}
    (s t : (realExpansion F).Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (tAdd s t) =
      funMap (L := realExpansion F) RealExpansionFunc.addSym
        ![Term.realize (Sum.elim Empty.elim x) s, Term.realize (Sum.elim Empty.elim x) t] := by
  change funMap (L := realExpansion F) RealExpansionFunc.addSym _ = _
  congr 1; ext i; fin_cases i <;> rfl

private lemma realize_tMul {M : Type w} [(realExpansion F).Structure M] {n : ℕ}
    (s t : (realExpansion F).Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (tMul s t) =
      funMap (L := realExpansion F) RealExpansionFunc.mulSym
        ![Term.realize (Sum.elim Empty.elim x) s, Term.realize (Sum.elim Empty.elim x) t] := by
  change funMap (L := realExpansion F) RealExpansionFunc.mulSym _ = _
  congr 1; ext i; fin_cases i <;> rfl

private lemma realize_tUnary {M : Type w} [(realExpansion F).Structure M] {n : ℕ}
    (sym : (realExpansion F).Functions 1) (s : (realExpansion F).Term (Empty ⊕ Fin n))
    (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (tUnary sym s) =
      funMap (L := realExpansion F) sym ![Term.realize (Sum.elim Empty.elim x) s] := by
  change funMap (L := realExpansion F) sym _ = _
  congr 1; ext i; fin_cases i; rfl

private lemma realize_tLe {M : Type w} [(realExpansion F).Structure M] {n : ℕ}
    (s t : (realExpansion F).Term (Empty ⊕ Fin n)) (x : Fin n → M) :
    (tLe (F := F) s t).Realize Empty.elim x ↔
      RelMap (L := realExpansion F) RealExpansionRel.leSym
        ![Term.realize (Sum.elim Empty.elim x) s, Term.realize (Sum.elim Empty.elim x) t] := by
  change RelMap (L := realExpansion F) RealExpansionRel.leSym _ ↔ _
  refine iff_of_eq (congrArg (RelMap (L := realExpansion F) RealExpansionRel.leSym) ?_)
  ext i; fin_cases i <;> rfl

/-- Constructive continuation-passing bridge equipping any model of
`(realExpansionTheory F).universalConsequences` (with `invFunctionFamily ⊆ F`) with local
ordered-field and `RealExpansionField F M` instances, avoiding typeclass diamonds with `ℝ`. -/
theorem with_orderedField_of_universal (hinv : ∀ n, Real.invFunctionFamily n ⊆ F n)
    {M : Type w} [(realExpansion F).Structure M]
    [M ⊨ (realExpansionTheory F).universalConsequences]
    {P : Prop}
    (h : ∀ [LinearOrder M] [Field M] [IsStrictOrderedRing M]
           [(realExpansion F).OrderedStructure M] [RealExpansionField F M], P) : P := by
  let addM : M → M → M := fun a b ↦ funMap (L := realExpansion F) RealExpansionFunc.addSym ![a, b]
  let mulM : M → M → M := fun a b ↦ funMap (L := realExpansion F) RealExpansionFunc.mulSym ![a, b]
  let zeroM : M := dmmEmbed F M 0
  let oneM : M := dmmEmbed F M 1
  let negM : M → M := fun a ↦ mulM (dmmEmbed F M (-1)) a
  have hinvMem : Real.dmmInvFun ∈ F 1 := hinv 1 (by simp [Real.invFunctionFamily_def])
  let invSym : (realExpansion F).Functions 1 := RealExpansionFunc.familySym Real.dmmInvFun hinvMem
  let invM : M → M := fun a ↦ funMap (L := realExpansion F) invSym ![a]
  let leM : M → M → Prop := fun a b ↦ RelMap (L := realExpansion F) RealExpansionRel.leSym ![a, b]
  let ltM : M → M → Prop := fun a b ↦ leM a b ∧ a ≠ b
  have hle_refl : ∀ a : M, leM a a := fun a ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
      (isQF_tLe (tVar 0) (tVar 0)) (fun x ↦ by
        rw [realize_tLe]; exact le_refl (x 0)) ![a]
    simpa only [realize_tLe, realize_tVar, Matrix.cons_val_zero] using hq
  have hle_trans : ∀ a b c : M, leM a b → leM b c → leM a c := fun a b c hab hbc ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 3)
      ((isQF_tLe (tVar 0) (tVar 1)).imp ((isQF_tLe (tVar 1) (tVar 2)).imp
        (isQF_tLe (tVar 0) (tVar 2))))
      (fun x ↦ by
        simp only [BoundedFormula.realize_imp, realize_tLe, realize_tVar]
        exact le_trans) ![a, b, c]
    simp only [BoundedFormula.realize_imp, realize_tLe, realize_tVar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
    exact hq hab hbc
  have hle_antisymm : ∀ a b : M, leM a b → leM b a → a = b := fun a b hab hba ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 2)
      ((isQF_tLe (tVar 0) (tVar 1)).imp ((isQF_tLe (tVar 1) (tVar 0)).imp
        (isQF_tEq (tVar 0) (tVar 1))))
      (fun x ↦ by
        simp only [BoundedFormula.realize_imp, realize_tLe, BoundedFormula.realize_bdEqual,
          realize_tVar]
        exact le_antisymm) ![a, b]
    simp only [BoundedFormula.realize_imp, realize_tLe, BoundedFormula.realize_bdEqual,
      realize_tVar, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
    exact hq hab hba
  have hle_total : ∀ a b : M, leM a b ∨ leM b a := fun a b ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 2)
      ((isQF_tLe (tVar 0) (tVar 1)).sup (isQF_tLe (tVar 1) (tVar 0)))
      (fun x ↦ by
        simp only [BoundedFormula.realize_sup, realize_tLe, realize_tVar]
        exact le_total _ _) ![a, b]
    simpa only [BoundedFormula.realize_sup, realize_tLe, realize_tVar,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hq
  let instLO : LinearOrder M :=
    { le := leM
      lt := ltM
      le_refl := hle_refl
      le_trans := hle_trans
      le_antisymm := hle_antisymm
      le_total := hle_total
      lt_iff_le_not_ge := fun a b ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (hle_antisymm a b h1 h3)⟩,
         fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (h3 ▸ hle_refl a)⟩⟩
      toDecidableLE := Classical.decRel leM }
  have hadd_assoc : ∀ a b c : M, addM (addM a b) c = addM a (addM b c) := fun a b c ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 3)
      (isQF_tEq (tAdd (tAdd (tVar 0) (tVar 1)) (tVar 2))
        (tAdd (tVar 0) (tAdd (tVar 1) (tVar 2))))
      (fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tVar]
        exact add_assoc _ _ _) ![a, b, c]
    simpa only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tVar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hq
  have hzero_add : ∀ a : M, addM zeroM a = a := fun a ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
      (isQF_tEq (tAdd (tConst 0) (tVar 0)) (tVar 0))
      (fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tConst, dmmEmbed_real,
          realize_tVar]
        exact zero_add _) ![a]
    simpa only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tConst, realize_tVar,
      Matrix.cons_val_zero] using hq
  have hadd_comm : ∀ a b : M, addM a b = addM b a := fun a b ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 2)
      (isQF_tEq (tAdd (tVar 0) (tVar 1)) (tAdd (tVar 1) (tVar 0)))
      (fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tVar]
        exact add_comm _ _) ![a, b]
    simpa only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tVar,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hq
  have hneg_add : ∀ a : M, addM (negM a) a = zeroM := fun a ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
      (isQF_tEq (tAdd (tMul (tConst (-1)) (tVar 0)) (tVar 0)) (tConst 0))
      (fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tConst,
          dmmEmbed_real, realize_tVar]
        change (-1 : ℝ) * x 0 + x 0 = 0; ring) ![a]
    simpa only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tConst,
      realize_tVar, Matrix.cons_val_zero] using hq
  have hmul_assoc : ∀ a b c : M, mulM (mulM a b) c = mulM a (mulM b c) := fun a b c ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 3)
      (isQF_tEq (tMul (tMul (tVar 0) (tVar 1)) (tVar 2))
        (tMul (tVar 0) (tMul (tVar 1) (tVar 2))))
      (fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tVar]
        exact mul_assoc _ _ _) ![a, b, c]
    simpa only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tVar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hq
  have hone_mul : ∀ a : M, mulM oneM a = a := fun a ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
      (isQF_tEq (tMul (tConst 1) (tVar 0)) (tVar 0))
      (fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tConst, dmmEmbed_real,
          realize_tVar]
        exact one_mul _) ![a]
    simpa only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tConst, realize_tVar,
      Matrix.cons_val_zero] using hq
  have hmul_comm : ∀ a b : M, mulM a b = mulM b a := fun a b ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 2)
      (isQF_tEq (tMul (tVar 0) (tVar 1)) (tMul (tVar 1) (tVar 0)))
      (fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tVar]
        exact mul_comm _ _) ![a, b]
    simpa only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tVar,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hq
  have hleft_distrib : ∀ a b c : M, mulM a (addM b c) = addM (mulM a b) (mulM a c) :=
    fun a b c ↦ by
      have hq := realize_of_qf_real (F := F) (M := M) (n := 3)
        (isQF_tEq (tMul (tVar 0) (tAdd (tVar 1) (tVar 2)))
          (tAdd (tMul (tVar 0) (tVar 1)) (tMul (tVar 0) (tVar 2))))
        (fun x ↦ by
          simp only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tVar]
          exact left_distrib _ _ _) ![a, b, c]
      simpa only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tMul, realize_tVar,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hq
  have hzero_mul : ∀ a : M, mulM zeroM a = zeroM := fun a ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
      (isQF_tEq (tMul (tConst 0) (tVar 0)) (tConst 0))
      (fun x ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tConst, dmmEmbed_real,
          realize_tVar]
        exact zero_mul _) ![a]
    simpa only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tConst, realize_tVar,
      Matrix.cons_val_zero] using hq
  have hzero_ne_one : zeroM ≠ oneM := by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 0)
      (isQF_tEq (tConst (F := F) 0) (tConst 1)).not
      (fun _ ↦ by
        simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_tConst,
          dmmEmbed_real]
        exact zero_ne_one) Fin.elim0
    simpa only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_tConst] using hq
  have hinv_zero : invM zeroM = zeroM := by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 0)
      (isQF_tEq (tUnary invSym (tConst (F := F) 0)) (tConst 0))
      (fun _ ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tUnary, realize_tConst, dmmEmbed_real]
        change Real.dmmInvFun ![0] = 0
        simp [Real.dmmInvFun_def]) Fin.elim0
    simpa only [BoundedFormula.realize_bdEqual, realize_tUnary, realize_tConst] using hq
  have hmul_inv_cancel : ∀ a : M, a ≠ zeroM → mulM a (invM a) = oneM := fun a ha ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
      ((isQF_tEq (tVar 0) (tConst 0)).sup
        (isQF_tEq (tMul (tVar 0) (tUnary invSym (tVar 0))) (tConst 1)))
      (fun x ↦ by
        simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_tMul,
          realize_tUnary, realize_tConst, dmmEmbed_real, realize_tVar]
        by_cases hx : x 0 = 0
        · exact Or.inl hx
        · right
          change x 0 * Real.dmmInvFun ![x 0] = 1
          simp [Real.dmmInvFun_def, mul_inv_cancel₀ hx]) ![a]
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_tMul,
      realize_tUnary, realize_tConst, realize_tVar, Matrix.cons_val_zero] at hq
    exact hq.resolve_left ha
  let instCR : CommRing M :=
    { add := addM
      add_assoc := hadd_assoc
      zero := zeroM
      zero_add := hzero_add
      add_zero := fun a ↦ (hadd_comm a zeroM).trans (hzero_add a)
      nsmul := @nsmulRec M ⟨zeroM⟩ ⟨addM⟩
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl
      add_comm := hadd_comm
      mul := mulM
      left_distrib := hleft_distrib
      right_distrib := fun a b c ↦ by
        calc mulM (addM a b) c = mulM c (addM a b) := hmul_comm _ _
          _ = addM (mulM c a) (mulM c b) := hleft_distrib _ _ _
          _ = addM (mulM a c) (mulM b c) := by rw [hmul_comm c a, hmul_comm c b]
      zero_mul := hzero_mul
      mul_zero := fun a ↦ (hmul_comm a zeroM).trans (hzero_mul a)
      mul_assoc := hmul_assoc
      one := oneM
      one_mul := hone_mul
      mul_one := fun a ↦ (hmul_comm a oneM).trans (hone_mul a)
      npow := @npowRec M ⟨oneM⟩ ⟨mulM⟩
      npow_zero := fun _ ↦ rfl
      npow_succ := fun _ _ ↦ rfl
      mul_comm := hmul_comm
      neg := negM
      zsmul := @zsmulRec M ⟨zeroM⟩ ⟨addM⟩ ⟨negM⟩ (@nsmulRec M ⟨zeroM⟩ ⟨addM⟩)
      zsmul_zero' := fun _ ↦ rfl
      zsmul_succ' := fun _ _ ↦ rfl
      zsmul_neg' := fun _ _ ↦ rfl
      neg_add_cancel := hneg_add }
  let instF : Field M :=
    { instCR with
      inv := invM
      exists_pair_ne := ⟨zeroM, oneM, hzero_ne_one⟩
      mul_inv_cancel := hmul_inv_cancel
      inv_zero := hinv_zero
      zpow := @zpowRec M ⟨oneM⟩ ⟨mulM⟩ ⟨invM⟩ (@npowRec M ⟨oneM⟩ ⟨mulM⟩)
      zpow_zero' := fun _ ↦ rfl
      zpow_succ' := fun _ _ ↦ rfl
      zpow_neg' := fun _ _ ↦ rfl
      nnqsmul := _
      qsmul := _ }
  have hadd_le : ∀ a b : M, leM a b → ∀ c : M, leM (addM c a) (addM c b) := fun a b hab c ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 3)
      ((isQF_tLe (tVar 0) (tVar 1)).imp
        (isQF_tLe (tAdd (tVar 2) (tVar 0)) (tAdd (tVar 2) (tVar 1))))
      (fun x ↦ by
        simp only [BoundedFormula.realize_imp, realize_tLe, realize_tAdd, realize_tVar]
        intro hle
        change x 0 ≤ x 1 at hle
        change x 2 + x 0 ≤ x 2 + x 1
        linarith) ![a, b, c]
    simp only [BoundedFormula.realize_imp, realize_tLe, realize_tAdd, realize_tVar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
    exact hq hab
  have hzero_le_one : leM zeroM oneM := by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 0)
      (isQF_tLe (tConst (F := F) 0) (tConst 1))
      (fun _ ↦ by
        simp only [realize_tLe, realize_tConst, dmmEmbed_real]
        exact zero_le_one) Fin.elim0
    simpa only [realize_tLe, realize_tConst] using hq
  have hmul_pos : ∀ a b : M, ltM zeroM a → ltM zeroM b → ltM zeroM (mulM a b) := fun a b ha hb ↦ by
    have hq := realize_of_qf_real (F := F) (M := M) (n := 2)
      (((isQF_tLe (tConst 0) (tVar 0)).inf (isQF_tEq (tConst 0) (tVar 0)).not).imp
        (((isQF_tLe (tConst 0) (tVar 1)).inf (isQF_tEq (tConst 0) (tVar 1)).not).imp
          ((isQF_tLe (tConst 0) (tMul (tVar 0) (tVar 1))).inf
            (isQF_tEq (tConst 0) (tMul (tVar 0) (tVar 1))).not)))
      (fun x ↦ by
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_not, realize_tLe, BoundedFormula.realize_bdEqual, realize_tMul,
          realize_tConst, dmmEmbed_real, realize_tVar]
        intro ⟨h0, h0ne⟩ ⟨h1, h1ne⟩
        have hp := mul_pos (lt_of_le_of_ne h0 h0ne) (lt_of_le_of_ne h1 h1ne)
        exact ⟨hp.le, hp.ne⟩) ![a, b]
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      realize_tLe, BoundedFormula.realize_bdEqual, realize_tMul, realize_tConst, realize_tVar,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hq
    exact hq ha hb
  have instOAM : @IsOrderedAddMonoid M instCR.toAddCommMonoid instLO.toPartialOrder.toPreorder :=
    { add_le_add_left := fun a b hab c ↦ by
        change leM (addM a c) (addM b c)
        rw [hadd_comm a c, hadd_comm b c]
        exact hadd_le a b hab c }
  have instZLO : @ZeroLEOneClass M instCR.toZero instCR.toOne instLO.toLE :=
    { zero_le_one := hzero_le_one }
  have instNT : Nontrivial M := ⟨⟨zeroM, oneM, hzero_ne_one⟩⟩
  have instSOR : @IsStrictOrderedRing M instF.toSemiring instLO.toPartialOrder :=
    @IsStrictOrderedRing.of_mul_pos M instF.toRing instLO.toPartialOrder instOAM instZLO instNT
      hmul_pos
  have instOS : @OrderedStructure (realExpansion F) M _ instLO.toLE _ :=
    ⟨fun x ↦ by
      have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
      change RelMap (L := realExpansion F) RealExpansionRel.leSym x ↔ leM (x 0) (x 1)
      simp only [leM, hx]⟩
  have hneg_one : dmmEmbed F M (-1) = negM oneM :=
    ((hmul_comm (dmmEmbed F M (-1)) oneM).trans (hone_mul (dmmEmbed F M (-1)))).symm
  have instREF : @RealExpansionField F M instLO instF instSOR _ instOS :=
    { add_eq := fun _ _ ↦ rfl
      mul_eq := fun _ _ ↦ rfl
      zero_eq := rfl
      one_eq := rfl
      neg_one_eq := hneg_one }
  exact @h instLO instF instSOR instOS instREF

@[simp] lemma realEmbed_add {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
    [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences] (r s : ℝ) :
    dmmEmbed F M (r + s) = dmmEmbed F M r + dmmEmbed F M s := by
  have hq := realize_of_qf_real (F := F) (M := M) (n := 0)
    (isQF_tEq (tConst (F := F) (r + s)) (tAdd (tConst r) (tConst s)))
    (fun _ ↦ by
      simp only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tConst, dmmEmbed_real]
      rfl) Fin.elim0
  simpa only [BoundedFormula.realize_bdEqual, realize_tAdd, realize_tConst, funMap_addSym] using hq

@[simp] lemma realEmbed_mul {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
    [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences] (r s : ℝ) :
    dmmEmbed F M (r * s) = dmmEmbed F M r * dmmEmbed F M s := by
  have hq := realize_of_qf_real (F := F) (M := M) (n := 0)
    (isQF_tEq (tConst (F := F) (r * s)) (tMul (tConst r) (tConst s)))
    (fun _ ↦ by
      simp only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tConst, dmmEmbed_real]
      rfl) Fin.elim0
  simpa only [BoundedFormula.realize_bdEqual, realize_tMul, realize_tConst, funMap_mulSym] using hq

/-- Ring homomorphism `ℝ →+* M` induced by the built-in real constants `constSym r`. -/
@[expose] def dmmEmbedRingHom (F : Real.FunctionFamily) (M : Type w)
    [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
    [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences] : ℝ →+* M where
  toFun := dmmEmbed F M
  map_one' := realEmbed_one
  map_mul' := realEmbed_mul
  map_zero' := realEmbed_zero
  map_add' := realEmbed_add

section OrderedFieldTransfer

variable {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
  [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences]

@[simp] lemma realEmbedRingHom_apply (r : ℝ) : dmmEmbedRingHom F M r = dmmEmbed F M r := rfl

@[simp] lemma realEmbed_neg (r : ℝ) : dmmEmbed F M (-r) = -dmmEmbed F M r :=
  map_neg (dmmEmbedRingHom F M) r

@[simp] lemma realEmbed_sub (r s : ℝ) :
    dmmEmbed F M (r - s) = dmmEmbed F M r - dmmEmbed F M s :=
  map_sub (dmmEmbedRingHom F M) r s

@[simp] lemma realEmbed_inv (r : ℝ) : dmmEmbed F M r⁻¹ = (dmmEmbed F M r)⁻¹ :=
  map_inv₀ (dmmEmbedRingHom F M) r

@[simp] lemma realEmbed_div (r s : ℝ) :
    dmmEmbed F M (r / s) = dmmEmbed F M r / dmmEmbed F M s :=
  map_div₀ (dmmEmbedRingHom F M) r s

@[simp] lemma realEmbed_natCast (n : ℕ) : dmmEmbed F M (n : ℝ) = (n : M) :=
  map_natCast (dmmEmbedRingHom F M) n

@[simp] lemma realEmbed_intCast (z : ℤ) : dmmEmbed F M (z : ℝ) = (z : M) :=
  map_intCast (dmmEmbedRingHom F M) z

@[simp] lemma realEmbed_ratCast (q : ℚ) : dmmEmbed F M (q : ℝ) = (q : M) :=
  map_ratCast (dmmEmbedRingHom F M) q

@[simp] lemma realEmbed_le_iff {r s : ℝ} : dmmEmbed F M r ≤ dmmEmbed F M s ↔ r ≤ s := by
  constructor
  · intro hle
    by_contra hnot
    have hsr : s ≤ r := le_of_not_ge hnot
    have hq := realize_of_qf_real (F := F) (M := M) (n := 0)
      (isQF_tLe (tConst (F := F) s) (tConst r))
      (fun _ ↦ by
        simp only [realize_tLe, realize_tConst, dmmEmbed_real]
        exact hsr) Fin.elim0
    simp only [realize_tLe, realize_tConst, relMap_leSym_iff] at hq
    have heq := le_antisymm hle hq
    exact hnot (le_of_eq ((dmmEmbedRingHom F M).injective heq))
  · intro hrs
    have hq := realize_of_qf_real (F := F) (M := M) (n := 0)
      (isQF_tLe (tConst (F := F) r) (tConst s))
      (fun _ ↦ by
        simp only [realize_tLe, realize_tConst, dmmEmbed_real]
        exact hrs) Fin.elim0
    simpa only [realize_tLe, realize_tConst, relMap_leSym_iff] using hq

@[simp] lemma realEmbed_lt_iff {r s : ℝ} : dmmEmbed F M r < dmmEmbed F M s ↔ r < s := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, realEmbed_le_iff, realEmbed_le_iff]

lemma realEmbed_injective : Function.Injective (dmmEmbed F M) :=
  (dmmEmbedRingHom F M).injective

lemma funMap_invUnaryFun_eq (hinv : Real.dmmInvFun ∈ F 1) (x : M) :
    funMap (L := realExpansion F)
      (RealExpansionFunc.familySym Real.dmmInvFun hinv) ![x] = x⁻¹ := by
  let invSym : (realExpansion F).Functions 1 := RealExpansionFunc.familySym Real.dmmInvFun hinv
  by_cases hx : x = 0
  · subst hx
    have hq := realize_of_qf_real (F := F) (M := M) (n := 0)
      (isQF_tEq (tUnary invSym (tConst (F := F) 0)) (tConst 0))
      (fun _ ↦ by
        simp only [BoundedFormula.realize_bdEqual, realize_tUnary, realize_tConst, dmmEmbed_real]
        change Real.dmmInvFun ![0] = 0
        simp [Real.dmmInvFun_def]) Fin.elim0
    have h0 : funMap (L := realExpansion F) invSym ![(0 : M)] = 0 := by
      simpa only [BoundedFormula.realize_bdEqual, realize_tUnary, realize_tConst,
        realEmbed_zero] using hq
    simpa only [inv_zero] using h0
  · have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
      ((isQF_tEq (tVar 0) (tConst 0)).sup
        (isQF_tEq (tMul (tVar 0) (tUnary invSym (tVar 0))) (tConst 1)))
      (fun y ↦ by
        simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_tMul,
          realize_tUnary, realize_tConst, dmmEmbed_real, realize_tVar]
        by_cases hy : y 0 = 0
        · exact Or.inl hy
        · right
          change y 0 * Real.dmmInvFun ![y 0] = 1
          simp [Real.dmmInvFun_def, mul_inv_cancel₀ hy]) ![x]
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_tMul,
      realize_tUnary, realize_tConst, realEmbed_zero, realEmbed_one, funMap_mulSym,
      realize_tVar, Matrix.cons_val_zero] at hq
    have h1 := hq.resolve_left hx
    exact mul_left_cancel₀ hx (h1.trans (mul_inv_cancel₀ hx).symm)

/-! #### Substructure Closure and Embedding Preservation -/

section SubstructureAndEmbedding

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M] [(realExpansion F).OrderedStructure M]
  [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences] in
lemma substructure_realEmbed_mem (A : (realExpansion F).Substructure M) (r : ℝ) :
    dmmEmbed F M r ∈ A := by
  have h := A.fun_mem (RealExpansionFunc.constSym r) Fin.elim0 (fun i ↦ i.elim0)
  rw [← realEmbed_def] at h
  exact h

omit [M ⊨ (realExpansionTheory F).universalConsequences] in
lemma substructure_zero_mem (A : (realExpansion F).Substructure M) : (0 : M) ∈ A := by
  rw [← realEmbed_zero (F := F) (M := M)]; exact substructure_realEmbed_mem A 0

omit [M ⊨ (realExpansionTheory F).universalConsequences] in
lemma substructure_one_mem (A : (realExpansion F).Substructure M) : (1 : M) ∈ A := by
  rw [← realEmbed_one (F := F) (M := M)]; exact substructure_realEmbed_mem A 1

omit [M ⊨ (realExpansionTheory F).universalConsequences] in
lemma substructure_add_mem (A : (realExpansion F).Substructure M) {a b : M}
    (ha : a ∈ A) (hb : b ∈ A) : a + b ∈ A := by
  have h := A.fun_mem RealExpansionFunc.addSym ![a, b] (fun i ↦ by fin_cases i <;> assumption)
  rw [funMap_addSym] at h
  exact h

omit [M ⊨ (realExpansionTheory F).universalConsequences] in
lemma substructure_mul_mem (A : (realExpansion F).Substructure M) {a b : M}
    (ha : a ∈ A) (hb : b ∈ A) : a * b ∈ A := by
  have h := A.fun_mem RealExpansionFunc.mulSym ![a, b] (fun i ↦ by fin_cases i <;> assumption)
  rw [funMap_mulSym] at h
  exact h

lemma substructure_neg_mem (A : (realExpansion F).Substructure M) {a : M} (ha : a ∈ A) :
    -a ∈ A := by
  have h := substructure_mul_mem A (substructure_realEmbed_mem A (-1)) ha
  simpa only [realEmbed_neg, realEmbed_one, neg_one_mul] using h

lemma substructure_sub_mem (A : (realExpansion F).Substructure M) {a b : M}
    (ha : a ∈ A) (hb : b ∈ A) : a - b ∈ A := by
  rw [sub_eq_add_neg]; exact substructure_add_mem A ha (substructure_neg_mem A hb)

lemma substructure_inv_mem (hinv : Real.dmmInvFun ∈ F 1)
    (A : (realExpansion F).Substructure M) {a : M} (ha : a ∈ A) : a⁻¹ ∈ A := by
  have h := A.fun_mem (RealExpansionFunc.familySym Real.dmmInvFun hinv) ![a]
    (fun i ↦ by fin_cases i; exact ha)
  rw [funMap_invUnaryFun_eq hinv] at h
  exact h

lemma substructure_div_mem (hinv : Real.dmmInvFun ∈ F 1)
    (A : (realExpansion F).Substructure M) {a b : M} (ha : a ∈ A) (hb : b ∈ A) : a / b ∈ A := by
  rw [div_eq_mul_inv]; exact substructure_mul_mem A ha (substructure_inv_mem hinv A hb)

lemma substructure_abs_mem (A : (realExpansion F).Substructure M) {a : M} (ha : a ∈ A) :
    |a| ∈ A := by
  rcases le_total 0 a with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact substructure_neg_mem A ha

lemma substructure_ratCast_mem (A : (realExpansion F).Substructure M) (q : ℚ) : (q : M) ∈ A := by
  rw [← realEmbed_ratCast (F := F) (M := M)]; exact substructure_realEmbed_mem A q

omit [M ⊨ (realExpansionTheory F).universalConsequences] in
lemma substructure_nonempty (A : (realExpansion F).Substructure M) : Nonempty A :=
  ⟨⟨0, substructure_zero_mem A⟩⟩

variable {N : Type w'} [LinearOrder N] [Field N] [IsStrictOrderedRing N]
  [(realExpansion F).Structure N] [(realExpansion F).OrderedStructure N]
  [RealExpansionField F N] [N ⊨ (realExpansionTheory F).universalConsequences]

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M] [(realExpansion F).OrderedStructure M]
  [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences]
  [LinearOrder N] [Field N] [IsStrictOrderedRing N] [(realExpansion F).OrderedStructure N]
  [RealExpansionField F N] [N ⊨ (realExpansionTheory F).universalConsequences] in
lemma embedding_map_realEmbed {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) (r : ℝ) :
    f ⟨dmmEmbed F M r, substructure_realEmbed_mem A r⟩ = dmmEmbed F N r := by
  have h := f.map_fun (RealExpansionFunc.constSym r) Fin.elim0
  have hlhs : funMap (L := realExpansion F) (RealExpansionFunc.constSym r) (Fin.elim0 : Fin 0 → A) =
      ⟨dmmEmbed F M r, substructure_realEmbed_mem A r⟩ := by
    apply Subtype.ext
    change funMap (L := realExpansion F) (RealExpansionFunc.constSym r)
        (Subtype.val ∘ (Fin.elim0 : Fin 0 → A)) = dmmEmbed F M r
    rw [Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → A)) Fin.elim0, realEmbed_def]
  rw [hlhs, Subsingleton.elim (⇑f ∘ Fin.elim0) Fin.elim0] at h
  exact h

omit [M ⊨ (realExpansionTheory F).universalConsequences]
  [N ⊨ (realExpansionTheory F).universalConsequences] in
lemma embedding_map_zero {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) : f ⟨0, substructure_zero_mem A⟩ = 0 := by
  have h := embedding_map_realEmbed f 0
  simpa only [realEmbed_zero] using h

omit [M ⊨ (realExpansionTheory F).universalConsequences]
  [N ⊨ (realExpansionTheory F).universalConsequences] in
lemma embedding_map_one {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) : f ⟨1, substructure_one_mem A⟩ = 1 := by
  have h := embedding_map_realEmbed f 1
  simpa only [realEmbed_one] using h

omit [M ⊨ (realExpansionTheory F).universalConsequences]
  [N ⊨ (realExpansionTheory F).universalConsequences] in
lemma embedding_map_add {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) (a b : A) :
    f ⟨(a : M) + (b : M), substructure_add_mem A a.property b.property⟩ = f a + f b := by
  have h := f.map_fun RealExpansionFunc.addSym ![a, b]
  have harg : (⇑f ∘ ![a, b]) = ![f a, f b] := by ext i; fin_cases i <;> rfl
  have hlhs : funMap (L := realExpansion F) RealExpansionFunc.addSym ![a, b] =
      ⟨(a : M) + (b : M), substructure_add_mem A a.property b.property⟩ := by
    apply Subtype.ext
    change funMap (L := realExpansion F) RealExpansionFunc.addSym (fun i ↦ (![a, b] i : M)) = _
    have hcoe : (fun i : Fin 2 ↦ (![a, b] i : M)) = ![(a : M), (b : M)] := by
      ext i; fin_cases i <;> rfl
    rw [hcoe, funMap_addSym]
  rw [hlhs, harg, funMap_addSym] at h
  exact h

omit [M ⊨ (realExpansionTheory F).universalConsequences]
  [N ⊨ (realExpansionTheory F).universalConsequences] in
lemma embedding_map_mul {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) (a b : A) :
    f ⟨(a : M) * (b : M), substructure_mul_mem A a.property b.property⟩ = f a * f b := by
  have h := f.map_fun RealExpansionFunc.mulSym ![a, b]
  have harg : (⇑f ∘ ![a, b]) = ![f a, f b] := by ext i; fin_cases i <;> rfl
  have hlhs : funMap (L := realExpansion F) RealExpansionFunc.mulSym ![a, b] =
      ⟨(a : M) * (b : M), substructure_mul_mem A a.property b.property⟩ := by
    apply Subtype.ext
    change funMap (L := realExpansion F) RealExpansionFunc.mulSym (fun i ↦ (![a, b] i : M)) = _
    have hcoe : (fun i : Fin 2 ↦ (![a, b] i : M)) = ![(a : M), (b : M)] := by
      ext i; fin_cases i <;> rfl
    rw [hcoe, funMap_mulSym]
  rw [hlhs, harg, funMap_mulSym] at h
  exact h

lemma embedding_map_neg {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) (a : A) :
    f ⟨-(a : M), substructure_neg_mem A a.property⟩ = -f a := by
  have h := embedding_map_mul f ⟨dmmEmbed F M (-1), substructure_realEmbed_mem A (-1)⟩ a
  rw [embedding_map_realEmbed] at h
  have hrhs : dmmEmbed F N (-1) * f a = -f a := by
    rw [realEmbed_neg, realEmbed_one, neg_one_mul]
  have hlhs : (⟨dmmEmbed F M (-1) * (a : M),
      substructure_mul_mem A (substructure_realEmbed_mem A (-1)) a.property⟩ : A) =
      ⟨-(a : M), substructure_neg_mem A a.property⟩ := by
    apply Subtype.ext
    dsimp only
    rw [realEmbed_neg, realEmbed_one, neg_one_mul]
  exact (congrArg f hlhs.symm).trans (h.trans hrhs)

lemma embedding_map_sub {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) (a b : A) :
    f ⟨(a : M) - (b : M), substructure_sub_mem A a.property b.property⟩ = f a - f b := by
  have h := embedding_map_add f a ⟨-(b : M), substructure_neg_mem A b.property⟩
  rw [embedding_map_neg] at h
  have hlhs : (⟨(a : M) + -(b : M),
      substructure_add_mem A a.property (substructure_neg_mem A b.property)⟩ : A) =
      ⟨(a : M) - (b : M), substructure_sub_mem A a.property b.property⟩ :=
    Subtype.ext (sub_eq_add_neg _ _).symm
  exact (congrArg f hlhs.symm).trans (h.trans (sub_eq_add_neg _ _).symm)

lemma embedding_map_inv (hinv : Real.dmmInvFun ∈ F 1)
    {A : (realExpansion F).Substructure M} (f : A ↪[realExpansion F] N) (a : A) :
    f ⟨(a : M)⁻¹, substructure_inv_mem hinv A a.property⟩ = (f a)⁻¹ := by
  have h := f.map_fun (RealExpansionFunc.familySym Real.dmmInvFun hinv) ![a]
  have harg : (⇑f ∘ ![a]) = ![f a] := by ext i; fin_cases i; rfl
  have hlhs : funMap (L := realExpansion F)
      (RealExpansionFunc.familySym Real.dmmInvFun hinv) ![a] =
      ⟨(a : M)⁻¹, substructure_inv_mem hinv A a.property⟩ := by
    apply Subtype.ext
    change funMap (L := realExpansion F) _ (fun i ↦ (![a] i : M)) = _
    have hcoe : (fun i : Fin 1 ↦ (![a] i : M)) = ![(a : M)] := by ext i; fin_cases i; rfl
    rw [hcoe, funMap_invUnaryFun_eq hinv]
  rw [hlhs, harg, funMap_invUnaryFun_eq hinv] at h
  exact h

lemma embedding_map_div (hinv : Real.dmmInvFun ∈ F 1)
    {A : (realExpansion F).Substructure M} (f : A ↪[realExpansion F] N) (a b : A) :
    f ⟨(a : M) / (b : M), substructure_div_mem hinv A a.property b.property⟩ = f a / f b := by
  have h := embedding_map_mul f a ⟨(b : M)⁻¹, substructure_inv_mem hinv A b.property⟩
  rw [embedding_map_inv hinv] at h
  have hlhs : (⟨(a : M) * (b : M)⁻¹,
      substructure_mul_mem A a.property (substructure_inv_mem hinv A b.property)⟩ : A) =
      ⟨(a : M) / (b : M), substructure_div_mem hinv A a.property b.property⟩ :=
    Subtype.ext (div_eq_mul_inv _ _).symm
  exact (congrArg f hlhs.symm).trans (h.trans (div_eq_mul_inv _ _).symm)

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField F M]
  [M ⊨ (realExpansionTheory F).universalConsequences]
  [Field N] [IsStrictOrderedRing N] [RealExpansionField F N]
  [N ⊨ (realExpansionTheory F).universalConsequences] in
lemma embedding_le_iff {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) (a b : A) : f a ≤ f b ↔ (a : M) ≤ (b : M) := by
  have h := f.map_rel RealExpansionRel.leSym ![a, b]
  have harg : (⇑f ∘ ![a, b]) = ![f a, f b] := by ext i; fin_cases i <;> rfl
  have hcoe : (fun i : Fin 2 ↦ (![a, b] i : M)) = ![(a : M), (b : M)] := by
    ext i; fin_cases i <;> rfl
  rw [harg, relMap_leSym_iff] at h
  change f a ≤ f b ↔
    RelMap (L := realExpansion F) RealExpansionRel.leSym (fun i ↦ (![a, b] i : M)) at h
  rwa [hcoe, relMap_leSym_iff] at h

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField F M]
  [M ⊨ (realExpansionTheory F).universalConsequences]
  [Field N] [IsStrictOrderedRing N] [RealExpansionField F N]
  [N ⊨ (realExpansionTheory F).universalConsequences] in
lemma embedding_lt_iff {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) (a b : A) : f a < f b ↔ (a : M) < (b : M) := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, embedding_le_iff, embedding_le_iff]

lemma embedding_map_abs {A : (realExpansion F).Substructure M}
    (f : A ↪[realExpansion F] N) (a : A) :
    f ⟨|(a : M)|, substructure_abs_mem A a.property⟩ = |f a| := by
  rcases le_total 0 (a : M) with ha | ha
  · have hfa : 0 ≤ f a := by
      rw [← embedding_map_zero f, embedding_le_iff]; exact ha
    rw [abs_of_nonneg hfa]
    congr 1; exact Subtype.ext (abs_of_nonneg ha)
  · have hfa : f a ≤ 0 := by
      rw [← embedding_map_zero f, embedding_le_iff]; exact ha
    rw [abs_of_nonpos hfa, ← embedding_map_neg f a]
    congr 1; exact Subtype.ext (abs_of_nonpos ha)

end SubstructureAndEmbedding

end OrderedFieldTransfer

/-! #### Definable Positive Rational Powers `rootM` and `rpowM` -/

/-- The definable positive `(d + 1)`-th root function in `M`. -/
@[expose]
noncomputable def rootM (F : Real.FunctionFamily) (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1)
    {M : Type w} [(realExpansion F).Structure M] (d : ℕ) (x : M) : M :=
  funMap (L := realExpansion F) (RealExpansionFunc.familySym (Real.rootUnaryFun d) (hroot d)) ![x]

lemma rootM_def (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1) {M : Type w}
    [(realExpansion F).Structure M] (d : ℕ) (x : M) :
    rootM F hroot d x =
      funMap (L := realExpansion F)
        (RealExpansionFunc.familySym (Real.rootUnaryFun d) (hroot d)) ![x] :=
  rfl

/-- Definable rational power `x ^ q` on positive elements of `M` via `rootM` and `zpow`. -/
@[expose]
noncomputable def rpowM (F : Real.FunctionFamily) (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1)
    {M : Type w} [Field M] [(realExpansion F).Structure M] (x : M) (q : ℚ) : M :=
  (rootM F hroot (q.den - 1) x) ^ q.num

lemma rpowM_def (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1) {M : Type w} [Field M]
    [(realExpansion F).Structure M] (x : M) (q : ℚ) :
    rpowM F hroot x q = (rootM F hroot (q.den - 1) x) ^ q.num := rfl

section RationalPowers

variable {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion F).Structure M] [(realExpansion F).OrderedStructure M]
  [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences]
  (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1)

private def tPow {n : ℕ} (s : (realExpansion F).Term (Empty ⊕ Fin n)) :
    ℕ → (realExpansion F).Term (Empty ⊕ Fin n)
  | 0 => tConst 1
  | k + 1 => tMul (tPow s k) s

omit [M ⊨ (realExpansionTheory F).universalConsequences] in
private lemma realize_tPow {n : ℕ} (s : (realExpansion F).Term (Empty ⊕ Fin n)) (k : ℕ)
    (x : Fin n → M) :
    Term.realize (Sum.elim Empty.elim x) (tPow s k) =
      (Term.realize (Sum.elim Empty.elim x) s) ^ k := by
  induction k with
  | zero => simp only [tPow, realize_tConst, realEmbed_one, pow_zero]
  | succ k ih => simp only [tPow, realize_tMul, funMap_mulSym, ih, pow_succ]

lemma rootM_pos (d : ℕ) {x : M} (hx : 0 < x) : 0 < rootM F hroot d x := by
  let rSym : (realExpansion F).Functions 1 :=
    RealExpansionFunc.familySym (Real.rootUnaryFun d) (hroot d)
  have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
    (((isQF_tLe (tConst 0) (tVar 0)).inf (isQF_tEq (tConst 0) (tVar 0)).not).imp
      ((isQF_tLe (tConst 0) (tUnary rSym (tVar 0))).inf
        (isQF_tEq (tConst 0) (tUnary rSym (tVar 0))).not))
    (fun y ↦ by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        realize_tLe, BoundedFormula.realize_bdEqual, realize_tUnary, realize_tConst,
        dmmEmbed_real, realize_tVar]
      intro ⟨h0, h0ne⟩
      have hy : 0 < y 0 := lt_of_le_of_ne h0 h0ne
      have hpos : 0 < Real.rootUnaryFun d ![y 0] := by
        simp only [Real.rootUnaryFun_def, Matrix.cons_val_zero, hy, ↓reduceIte]
        positivity
      exact ⟨hpos.le, hpos.ne⟩) ![x]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_tLe, BoundedFormula.realize_bdEqual, realize_tUnary, realize_tConst, realEmbed_zero,
    relMap_leSym_iff, realize_tVar, Matrix.cons_val_zero] at hq
  obtain ⟨h1, h2⟩ := hq ⟨hx.le, hx.ne⟩
  exact lt_of_le_of_ne h1 h2

lemma rootM_pow (d : ℕ) {x : M} (hx : 0 < x) : (rootM F hroot d x) ^ (d + 1) = x := by
  let rSym : (realExpansion F).Functions 1 :=
    RealExpansionFunc.familySym (Real.rootUnaryFun d) (hroot d)
  have hq := realize_of_qf_real (F := F) (M := M) (n := 1)
    (((isQF_tLe (tConst 0) (tVar 0)).inf (isQF_tEq (tConst 0) (tVar 0)).not).imp
      (isQF_tEq (tPow (tUnary rSym (tVar 0)) (d + 1)) (tVar 0)))
    (fun y ↦ by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        realize_tLe, BoundedFormula.realize_bdEqual, realize_tPow, realize_tUnary,
        realize_tConst, dmmEmbed_real, realize_tVar]
      intro ⟨h0, h0ne⟩
      have hy : 0 < y 0 := lt_of_le_of_ne h0 h0ne
      change (Real.rootUnaryFun d ![y 0]) ^ (d + 1) = y 0
      simp only [Real.rootUnaryFun_def, Matrix.cons_val_zero, hy, ↓reduceIte]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, inv_mul_cancel₀ (by positivity),
        Real.rpow_one]) ![x]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_tLe, BoundedFormula.realize_bdEqual, realize_tPow, realize_tUnary, realize_tConst,
    realEmbed_zero, relMap_leSym_iff, realize_tVar, Matrix.cons_val_zero] at hq
  exact hq ⟨hx.le, hx.ne⟩

lemma rootM_eq_of_pow {d : ℕ} {x y : M} (hx : 0 < x) (hy : 0 < y) (hpow : y ^ (d + 1) = x) :
    rootM F hroot d x = y := by
  have h1 : (rootM F hroot d x) ^ (d + 1) = y ^ (d + 1) :=
    (rootM_pow hroot d hx).trans hpow.symm
  have hrpos : 0 < rootM F hroot d x := rootM_pos hroot d hx
  rcases lt_trichotomy (rootM F hroot d x) y with hlt | heq | hgt
  · exact False.elim ((pow_lt_pow_left₀ hlt hrpos.le (Nat.succ_ne_zero d)).ne h1)
  · exact heq
  · exact False.elim ((pow_lt_pow_left₀ hgt hy.le (Nat.succ_ne_zero d)).ne' h1)

lemma rootM_one (d : ℕ) : rootM F hroot d (1 : M) = 1 :=
  rootM_eq_of_pow hroot zero_lt_one zero_lt_one (one_pow _)

lemma rootM_mul (d : ℕ) {x y : M} (hx : 0 < x) (hy : 0 < y) :
    rootM F hroot d (x * y) = rootM F hroot d x * rootM F hroot d y :=
  rootM_eq_of_pow hroot (mul_pos hx hy)
    (mul_pos (rootM_pos hroot d hx) (rootM_pos hroot d hy))
    (by rw [mul_pow, rootM_pow hroot d hx, rootM_pow hroot d hy])

lemma rootM_inv (d : ℕ) {x : M} (hx : 0 < x) :
    rootM F hroot d x⁻¹ = (rootM F hroot d x)⁻¹ :=
  rootM_eq_of_pow hroot (inv_pos.mpr hx) (inv_pos.mpr (rootM_pos hroot d hx))
    (by rw [inv_pow, rootM_pow hroot d hx])

lemma rpowM_pos {x : M} (hx : 0 < x) (q : ℚ) : 0 < rpowM F hroot x q :=
  zpow_pos (rootM_pos hroot (q.den - 1) hx) q.num

lemma rpowM_pow_den {x : M} (hx : 0 < x) (q : ℚ) :
    (rpowM F hroot x q) ^ q.den = x ^ q.num := by
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.pos
  have hroot_den : (rootM F hroot (q.den - 1) x) ^ q.den = x := by
    conv_lhs => arg 2; rw [← hd]
    exact rootM_pow hroot (q.den - 1) hx
  rw [rpowM_def, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hroot_den]

lemma rpowM_eq_of_pow {x y : M} (hx : 0 < x) (hy : 0 < y) (q : ℚ)
    (hpow : y ^ q.den = x ^ q.num) : rpowM F hroot x q = y := by
  have h1 : (rpowM F hroot x q) ^ q.den = y ^ q.den := (rpowM_pow_den hroot hx q).trans hpow.symm
  have hrpos : 0 < rpowM F hroot x q := rpowM_pos hroot hx q
  rcases lt_trichotomy (rpowM F hroot x q) y with hlt | heq | hgt
  · exact False.elim ((pow_lt_pow_left₀ hlt hrpos.le q.pos.ne').ne h1)
  · exact heq
  · exact False.elim ((pow_lt_pow_left₀ hgt hy.le q.pos.ne').ne' h1)

lemma rpowM_zero {x : M} (hx : 0 < x) : rpowM F hroot x 0 = 1 :=
  rpowM_eq_of_pow hroot hx zero_lt_one 0 (by simp)

lemma rpowM_one {x : M} (hx : 0 < x) : rpowM F hroot x 1 = x :=
  rpowM_eq_of_pow hroot hx hx 1 (by simp)

lemma rpowM_intCast {x : M} (hx : 0 < x) (z : ℤ) : rpowM F hroot x (z : ℚ) = x ^ z :=
  rpowM_eq_of_pow hroot hx (zpow_pos hx z) (z : ℚ) (by simp)

lemma rpowM_natCast {x : M} (hx : 0 < x) (n : ℕ) : rpowM F hroot x (n : ℚ) = x ^ n := by
  simpa only [Int.cast_natCast, zpow_natCast] using rpowM_intCast hroot hx (n : ℤ)

lemma rpowM_one_left (q : ℚ) : rpowM F hroot (1 : M) q = 1 :=
  rpowM_eq_of_pow hroot zero_lt_one zero_lt_one q (by simp)

lemma rpowM_mul {x y : M} (hx : 0 < x) (hy : 0 < y) (q : ℚ) :
    rpowM F hroot (x * y) q = rpowM F hroot x q * rpowM F hroot y q :=
  rpowM_eq_of_pow hroot (mul_pos hx hy)
    (mul_pos (rpowM_pos hroot hx q) (rpowM_pos hroot hy q)) q
    (by rw [mul_pow, rpowM_pow_den hroot hx, rpowM_pow_den hroot hy, mul_zpow])

lemma rpowM_inv_base {x : M} (hx : 0 < x) (q : ℚ) :
    rpowM F hroot x⁻¹ q = (rpowM F hroot x q)⁻¹ :=
  rpowM_eq_of_pow hroot (inv_pos.mpr hx) (inv_pos.mpr (rpowM_pos hroot hx q)) q
    (by rw [inv_pow, rpowM_pow_den hroot hx, inv_zpow])

lemma rpowM_div_base {x y : M} (hx : 0 < x) (hy : 0 < y) (q : ℚ) :
    rpowM F hroot (x / y) q = rpowM F hroot x q / rpowM F hroot y q := by
  rw [div_eq_mul_inv, rpowM_mul hroot hx (inv_pos.mpr hy), rpowM_inv_base hroot hy,
    ← div_eq_mul_inv]

lemma rpowM_add {x : M} (hx : 0 < x) (q₁ q₂ : ℚ) :
    rpowM F hroot x (q₁ + q₂) = rpowM F hroot x q₁ * rpowM F hroot x q₂ := by
  have hy : 0 < rpowM F hroot x q₁ * rpowM F hroot x q₂ :=
    mul_pos (rpowM_pos hroot hx q₁) (rpowM_pos hroot hx q₂)
  refine rpowM_eq_of_pow hroot hx hy (q₁ + q₂) ?_
  have hd : 0 < (q₁.den * q₂.den : ℕ) := Nat.mul_pos q₁.pos q₂.pos
  have hqeq : ((q₁ + q₂).num : ℤ) * (q₁.den * q₂.den : ℕ) =
      ((q₁.num * q₂.den + q₂.num * q₁.den : ℤ)) * (q₁ + q₂).den := by
    have hrat : ((q₁ + q₂ : ℚ) : ℚ) = (q₁.num : ℚ) / q₁.den + (q₂.num : ℚ) / q₂.den := by
      rw [Rat.num_div_den, Rat.num_div_den]
    rw [← Rat.num_div_den (q₁ + q₂)] at hrat
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
    have hd3 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).pos.ne'
    have hmul : ((q₁ + q₂).num : ℚ) * (q₁.den * q₂.den) =
        (q₁.num * q₂.den + q₂.num * q₁.den) * (q₁ + q₂).den := by
      field_simp at hrat; linarith
    exact_mod_cast hmul
  have hpow_both : ((rpowM F hroot x q₁ * rpowM F hroot x q₂) ^ (q₁ + q₂).den) ^
      (q₁.den * q₂.den) = (x ^ (q₁ + q₂).num) ^ (q₁.den * q₂.den) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h1 : (rpowM F hroot x q₁) ^ ((q₁ + q₂).den * (q₁.den * q₂.den)) =
        x ^ (q₁.num * ((q₁ + q₂).den * q₂.den : ℕ)) := by
      rw [show (q₁ + q₂).den * (q₁.den * q₂.den) = q₁.den * ((q₁ + q₂).den * q₂.den) by ring,
        pow_mul, rpowM_pow_den hroot hx, ← zpow_natCast, ← zpow_mul]
    have h2 : (rpowM F hroot x q₂) ^ ((q₁ + q₂).den * (q₁.den * q₂.den)) =
        x ^ (q₂.num * ((q₁ + q₂).den * q₁.den : ℕ)) := by
      rw [show (q₁ + q₂).den * (q₁.den * q₂.den) = q₂.den * ((q₁ + q₂).den * q₁.den) by ring,
        pow_mul, rpowM_pow_den hroot hx, ← zpow_natCast, ← zpow_mul]
    rw [h1, h2, ← zpow_add₀ hx.ne', ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast at hqeq ⊢
    linarith
  have hlpos : 0 < (rpowM F hroot x q₁ * rpowM F hroot x q₂) ^ (q₁ + q₂).den := pow_pos hy _
  have hrpos : 0 < x ^ (q₁ + q₂).num := zpow_pos hx _
  rcases lt_trichotomy ((rpowM F hroot x q₁ * rpowM F hroot x q₂) ^ (q₁ + q₂).den)
      (x ^ (q₁ + q₂).num) with hlt | heq | hgt
  · exact False.elim ((pow_lt_pow_left₀ hlt hlpos.le hd.ne').ne hpow_both)
  · exact heq
  · exact False.elim ((pow_lt_pow_left₀ hgt hrpos.le hd.ne').ne' hpow_both)

lemma rpowM_neg {x : M} (hx : 0 < x) (q : ℚ) :
    rpowM F hroot x (-q) = (rpowM F hroot x q)⁻¹ := by
  have h := rpowM_add hroot hx q (-q)
  rw [add_neg_cancel, rpowM_zero hroot hx] at h
  exact mul_left_cancel₀ (rpowM_pos hroot hx q).ne' (h.symm.trans (mul_inv_cancel₀
    (rpowM_pos hroot hx q).ne').symm)

lemma rpowM_sub {x : M} (hx : 0 < x) (q₁ q₂ : ℚ) :
    rpowM F hroot x (q₁ - q₂) = rpowM F hroot x q₁ / rpowM F hroot x q₂ := by
  rw [sub_eq_add_neg, rpowM_add hroot hx, rpowM_neg hroot hx, ← div_eq_mul_inv]

lemma rpowM_rpowM {x : M} (hx : 0 < x) (q₁ q₂ : ℚ) :
    rpowM F hroot (rpowM F hroot x q₁) q₂ = rpowM F hroot x (q₁ * q₂) := by
  have hy : 0 < rpowM F hroot (rpowM F hroot x q₁) q₂ :=
    rpowM_pos hroot (rpowM_pos hroot hx q₁) q₂
  refine (rpowM_eq_of_pow hroot hx hy (q₁ * q₂) ?_).symm
  have hd : 0 < (q₁.den * q₂.den : ℕ) := Nat.mul_pos q₁.pos q₂.pos
  have hqeq : ((q₁ * q₂).num : ℤ) * (q₁.den * q₂.den : ℕ) =
      (q₁.num * q₂.num) * (q₁ * q₂).den := by
    have hrat : ((q₁ * q₂ : ℚ) : ℚ) = ((q₁.num : ℚ) / q₁.den) * ((q₂.num : ℚ) / q₂.den) := by
      rw [Rat.num_div_den, Rat.num_div_den]
    rw [← Rat.num_div_den (q₁ * q₂)] at hrat
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
    have hd3 : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).pos.ne'
    have hmul : ((q₁ * q₂).num : ℚ) * (q₁.den * q₂.den) =
        (q₁.num * q₂.num) * (q₁ * q₂).den := by
      field_simp at hrat; linarith
    exact_mod_cast hmul
  have hpow_both : (rpowM F hroot (rpowM F hroot x q₁) q₂ ^ (q₁ * q₂).den) ^ (q₁.den * q₂.den) =
      (x ^ (q₁ * q₂).num) ^ (q₁.den * q₂.den) := by
    rw [← pow_mul, show (q₁ * q₂).den * (q₁.den * q₂.den) = q₂.den * (q₁.den * (q₁ * q₂).den)
      by ring, pow_mul, rpowM_pow_den hroot (rpowM_pos hroot hx q₁),
      ← zpow_natCast, ← zpow_mul,
      show q₂.num * (q₁.den * (q₁ * q₂).den : ℕ) = (q₁.den : ℤ) * (q₂.num * (q₁ * q₂).den) by
        push_cast; ring,
      zpow_mul, zpow_natCast, rpowM_pow_den hroot hx, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast at hqeq ⊢; linarith
  have hlpos : 0 < (rpowM F hroot (rpowM F hroot x q₁) q₂) ^ (q₁ * q₂).den := pow_pos hy _
  have hrpos : 0 < x ^ (q₁ * q₂).num := zpow_pos hx _
  rcases lt_trichotomy ((rpowM F hroot (rpowM F hroot x q₁) q₂) ^ (q₁ * q₂).den)
      (x ^ (q₁ * q₂).num) with hlt | heq | hgt
  · exact False.elim ((pow_lt_pow_left₀ hlt hlpos.le hd.ne').ne hpow_both)
  · exact heq
  · exact False.elim ((pow_lt_pow_left₀ hgt hrpos.le hd.ne').ne' hpow_both)

lemma rpowM_lt_rpowM_of_pos {x y : M} (hx : 0 < x) (hxy : x < y) {q : ℚ} (hq : 0 < q) :
    rpowM F hroot x q < rpowM F hroot y q := by
  have hy : 0 < y := hx.trans hxy
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hpow : (rpowM F hroot x q) ^ q.den < (rpowM F hroot y q) ^ q.den := by
    rw [rpowM_pow_den hroot hx, rpowM_pow_den hroot hy]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnum.le
    have hkpos : 0 < k := by omega
    rw [hk, zpow_natCast, zpow_natCast]
    exact pow_lt_pow_left₀ hxy hx.le hkpos.ne'
  by_contra hnot
  have hge : rpowM F hroot y q ≤ rpowM F hroot x q := le_of_not_gt hnot
  exact not_le.mpr hpow (pow_le_pow_left₀ (rpowM_pos hroot hy q).le hge q.den)

lemma rpowM_le_rpowM_of_nonneg {x y : M} (hx : 0 < x) (hxy : x ≤ y) {q : ℚ} (hq : 0 ≤ q) :
    rpowM F hroot x q ≤ rpowM F hroot y q := by
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · rw [rpowM_zero hroot hx, rpowM_zero hroot (hx.trans_le hxy)]
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (rpowM_lt_rpowM_of_pos hroot hx hlt hqpos).le

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M] [(realExpansion F).OrderedStructure M]
  [RealExpansionField F M] [M ⊨ (realExpansionTheory F).universalConsequences] in
lemma substructure_rootM_mem (A : (realExpansion F).Substructure M) (d : ℕ) {a : M} (ha : a ∈ A) :
    rootM F hroot d a ∈ A := by
  have h := A.fun_mem (RealExpansionFunc.familySym (Real.rootUnaryFun d) (hroot d)) ![a]
    (fun i ↦ by fin_cases i; exact ha)
  rw [← rootM_def] at h
  exact h

lemma substructure_rpowM_mem (hinv : Real.dmmInvFun ∈ F 1)
    (A : (realExpansion F).Substructure M) {a : M} (ha : a ∈ A) (q : ℚ) :
    rpowM F hroot a q ∈ A := by
  have hr : rootM F hroot (q.den - 1) a ∈ A := substructure_rootM_mem hroot A (q.den - 1) ha
  rw [rpowM_def]
  have hpow : ∀ n : ℕ, ∀ b : M, b ∈ A → b ^ n ∈ A := fun n b hb ↦ by
    induction n with
    | zero => simpa only [pow_zero] using substructure_one_mem A
    | succ k ih => simpa only [pow_succ] using substructure_mul_mem A ih hb
  cases q.num with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow k _ hr
  | negSucc k =>
    simpa only [zpow_negSucc] using substructure_inv_mem hinv A (hpow (k + 1) _ hr)

end RationalPowers

lemma rpowM_real_eq (hroot : ∀ d : ℕ, Real.rootUnaryFun d ∈ F 1) {x : ℝ} (hx : 0 < x) (q : ℚ) :
    rpowM F hroot x q = Real.rpow x (q : ℝ) := by
  refine rpowM_eq_of_pow hroot hx (Real.rpow_pos_of_pos hx _) q ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_intCast]
  congr 1
  rw [Rat.cast_def]
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  field_simp

end RealExpansionCore

end FirstOrder.Language

