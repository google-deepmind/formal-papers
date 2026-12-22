/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RexpClosure

/-!
# Ordered-Field Carrier for Models of $T_{\mathrm{rexp}}$

Builds generic first-order transfer lemmas for `realExpansion F` and equips any model `K` of
`realExpansionTheory rexpFunctionFamily` with a diamond-free ordered-field wrapper
`Real.RexpCarrier K` carrying `Field`, `LinearOrder`, `IsStrictOrderedRing`, `rexpRealHom`,
`rexpOp`, and unique positive $n$-th roots `nthRootK`.

## Main declarations

* `Real.realize_realExpansionFormula_of_real`,
  `Real.realize_realExpansionFormula_iff_of_real`: transfer of `ℝ`-valid formulas to models.
* `Real.reConstTerm`, `Real.reAddTerm`, `Real.reMulTerm`, `Real.reSubTerm`, `Real.rePowTerm`,
  `Real.reLeForm`, `Real.reLtForm`, `Real.reExpAppTerm`, `Real.reRexpAppTerm`.
* `Real.RexpCarrier`, `Real.rexpRealHom`, `Real.rexpOp`, `Real.nthRootK`,
  `Real.rexpCarrierEmb`, `Real.rexpCarrierHom`.
-/

open FirstOrder FirstOrder.Language

namespace Real

/-! ### Section 1: First-Order Formula Helpers and Transfer from `ℝ` -/

private lemma realize_alls_formula_iff {L : Language} {k : ℕ} (φ : L.Formula (Fin k))
    {P : Type*} [L.Structure P] :
    Sentence.Realize P
        ((BoundedFormula.unshiftFormula
          (φ.relabel (fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k)))).alls) ↔
      ∀ z : Fin k → P, φ.Realize z := by
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  refine forall_congr' fun z ↦ ?_
  rw [BoundedFormula.realize_unshiftFormula, Formula.realize_relabel]
  rfl

@[expose] public section

/-- Transfers any `ℝ`-valid `realExpansion F`-formula to any model of `realExpansionTheory F`. -/
theorem realize_realExpansionFormula_of_real {F : Real.FunctionFamily} {k : ℕ}
    (φ : (realExpansion F).Formula (Fin k)) (hreal : ∀ x : Fin k → ℝ, φ.Realize x)
    {M : Type*} [(realExpansion F).Structure M] [M ⊨ realExpansionTheory F]
    (x : Fin k → M) : φ.Realize x := by
  let χ : (realExpansion F).Sentence :=
    (BoundedFormula.unshiftFormula
      (φ.relabel (fun i : Fin k ↦ (Sum.inr i : Empty ⊕ Fin k)))).alls
  have hmem : χ ∈ realExpansionTheory F := (realize_alls_formula_iff φ (P := ℝ)).mpr hreal
  exact (realize_alls_formula_iff φ (P := M)).mp
    (Theory.realize_sentence_of_mem (realExpansionTheory F) hmem) x

/-- Transfers any `ℝ`-valid equivalence of `realExpansion F`-formulas to any model of
`realExpansionTheory F`. -/
theorem realize_realExpansionFormula_iff_of_real {F : Real.FunctionFamily} {k : ℕ}
    (φ ψ : (realExpansion F).Formula (Fin k))
    (hreal : ∀ x : Fin k → ℝ, φ.Realize x ↔ ψ.Realize x)
    {M : Type*} [(realExpansion F).Structure M] [M ⊨ realExpansionTheory F]
    (x : Fin k → M) : φ.Realize x ↔ ψ.Realize x :=
  (Formula.realize_iff (φ := φ) (ψ := ψ) (v := x)).mp
    (realize_realExpansionFormula_of_real (φ.iff ψ)
      (fun z ↦ (Formula.realize_iff (φ := φ) (ψ := ψ) (v := z)).mpr (hreal z)) x)

/-- Constant term `r` in `realExpansion F`. -/
def reConstTerm (F : Real.FunctionFamily) {α : Type*} (r : ℝ) : (realExpansion F).Term α :=
  Term.func (RealExpansionFunc.constSym r) Fin.elim0

/-- Addition term `t₁ + t₂` in `realExpansion F`. -/
def reAddTerm (F : Real.FunctionFamily) {α : Type*}
    (t₁ t₂ : (realExpansion F).Term α) : (realExpansion F).Term α :=
  Term.func RealExpansionFunc.addSym ![t₁, t₂]

/-- Multiplication term `t₁ * t₂` in `realExpansion F`. -/
def reMulTerm (F : Real.FunctionFamily) {α : Type*}
    (t₁ t₂ : (realExpansion F).Term α) : (realExpansion F).Term α :=
  Term.func RealExpansionFunc.mulSym ![t₁, t₂]

/-- Subtraction term `t₁ + (-1) * t₂` in `realExpansion F`. -/
def reSubTerm (F : Real.FunctionFamily) {α : Type*}
    (t₁ t₂ : (realExpansion F).Term α) : (realExpansion F).Term α :=
  reAddTerm F t₁ (reMulTerm F (reConstTerm F (-1)) t₂)

/-- Power term `t ^ n` in `realExpansion F`. -/
def rePowTerm (F : Real.FunctionFamily) {α : Type*}
    (t : (realExpansion F).Term α) : ℕ → (realExpansion F).Term α
  | 0 => reConstTerm F 1
  | n + 1 => reMulTerm F (rePowTerm F t n) t

/-- Zero exponent equation for `rePowTerm`. -/
lemma rePowTerm_zero (F : Real.FunctionFamily) {α : Type*} (t : (realExpansion F).Term α) :
    rePowTerm F t 0 = reConstTerm F 1 := rfl

/-- Successor exponent equation for `rePowTerm`. -/
lemma rePowTerm_succ (F : Real.FunctionFamily) {α : Type*} (t : (realExpansion F).Term α) (n : ℕ) :
    rePowTerm F t (n + 1) = reMulTerm F (rePowTerm F t n) t := rfl

/-- Atomic order formula `t₁ ≤ t₂` in `realExpansion F`. -/
def reLeForm (F : Real.FunctionFamily) {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion F).Term (α ⊕ Fin n)) : (realExpansion F).BoundedFormula α n :=
  BoundedFormula.rel RealExpansionRel.leSym ![t₁, t₂]

/-- Strict order formula `¬(t₂ ≤ t₁)` in `realExpansion F`. -/
def reLtForm (F : Real.FunctionFamily) {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion F).Term (α ⊕ Fin n)) : (realExpansion F).BoundedFormula α n :=
  ∼(reLeForm F t₂ t₁)

/-- Unary `exp` term in `realExpansion expFunctionFamily`. -/
noncomputable def reExpAppTerm {α : Type*}
    (t : (realExpansion expFunctionFamily).Term α) : (realExpansion expFunctionFamily).Term α :=
  Term.func (RealExpansionFunc.familySym expUnaryFun expUnaryFun_mem_expFunctionFamily) ![t]

/-- Unary `rexp` term in `realExpansion rexpFunctionFamily`. -/
noncomputable def reRexpAppTerm {α : Type*}
    (t : (realExpansion rexpFunctionFamily).Term α) :
    (realExpansion rexpFunctionFamily).Term α :=
  Term.func (RealExpansionFunc.familySym rexpUnaryFun rexpUnaryFun_mem_rexpFunctionFamily) ![t]

/-- Interpretation of `constSym r` on `ℝ`. -/
@[simp] lemma real_funMap_const (F : Real.FunctionFamily) (r : ℝ) :
    Structure.funMap (L := realExpansion F) (M := ℝ)
      (RealExpansionFunc.constSym r : (realExpansion F).Functions 0) Fin.elim0 = r := rfl

/-- Interpretation of `addSym` on `ℝ`. -/
@[simp] lemma real_funMap_add (F : Real.FunctionFamily) (a b : ℝ) :
    Structure.funMap (L := realExpansion F) (M := ℝ)
      (RealExpansionFunc.addSym : (realExpansion F).Functions 2) ![a, b] = a + b := rfl

/-- Interpretation of `mulSym` on `ℝ`. -/
@[simp] lemma real_funMap_mul (F : Real.FunctionFamily) (a b : ℝ) :
    Structure.funMap (L := realExpansion F) (M := ℝ)
      (RealExpansionFunc.mulSym : (realExpansion F).Functions 2) ![a, b] = a * b := rfl

/-- Interpretation of `leSym` on `ℝ`. -/
@[simp, nolint simpNF] lemma real_relMap_le (F : Real.FunctionFamily) (a b : ℝ) :
    Structure.RelMap (L := realExpansion F) (M := ℝ)
      (RealExpansionRel.leSym : (realExpansion F).Relations 2) ![a, b] ↔ a ≤ b := Iff.rfl

/-- Interpretation of `expUnaryFun` symbol on `ℝ`. -/
@[simp] lemma real_funMap_exp (a : ℝ) :
    Structure.funMap (L := realExpansion expFunctionFamily) (M := ℝ)
      (RealExpansionFunc.familySym expUnaryFun expUnaryFun_mem_expFunctionFamily :
        (realExpansion expFunctionFamily).Functions 1) ![a] = Real.exp a := rfl

/-- Interpretation of `rexpUnaryFun` symbol on `ℝ`. -/
@[simp] lemma real_funMap_rexp (a : ℝ) :
    Structure.funMap (L := realExpansion rexpFunctionFamily) (M := ℝ)
      (RealExpansionFunc.familySym rexpUnaryFun rexpUnaryFun_mem_rexpFunctionFamily :
        (realExpansion rexpFunctionFamily).Functions 1) ![a] = rexpUnaryFun ![a] := rfl

/-- Realization of `reConstTerm` in any `realExpansion F`-structure. -/
@[simp] lemma realize_reConstTerm {F : Real.FunctionFamily} {M : Type*}
    [(realExpansion F).Structure M] {α : Type*} (v : α → M) (r : ℝ) :
    (reConstTerm F r).realize v =
      Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.constSym r : (realExpansion F).Functions 0) Fin.elim0 := by
  simp only [reConstTerm, Term.realize]; congr 1; ext i; exact i.elim0

/-- Realization of `reAddTerm` in any `realExpansion F`-structure. -/
@[simp] lemma realize_reAddTerm {F : Real.FunctionFamily} {M : Type*}
    [(realExpansion F).Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : (realExpansion F).Term α) :
    (reAddTerm F t₁ t₂).realize v =
      Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.addSym : (realExpansion F).Functions 2)
        ![t₁.realize v, t₂.realize v] := by
  simp only [reAddTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl

/-- Realization of `reMulTerm` in any `realExpansion F`-structure. -/
@[simp] lemma realize_reMulTerm {F : Real.FunctionFamily} {M : Type*}
    [(realExpansion F).Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : (realExpansion F).Term α) :
    (reMulTerm F t₁ t₂).realize v =
      Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.mulSym : (realExpansion F).Functions 2)
        ![t₁.realize v, t₂.realize v] := by
  simp only [reMulTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl

/-- Realization of `reLeForm` in any `realExpansion F`-structure. -/
@[simp] lemma realize_reLeForm {F : Real.FunctionFamily} {M : Type*}
    [(realExpansion F).Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion F).Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (reLeForm F t₁ t₂).Realize v xs ↔
      Structure.RelMap (L := realExpansion F)
        (RealExpansionRel.leSym : (realExpansion F).Relations 2)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  change Structure.RelMap (L := realExpansion F) RealExpansionRel.leSym _ ↔ _
  have h : (fun i : Fin 2 ↦ (![t₁, t₂] i).realize (Sum.elim v xs)) =
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
    ext i; fin_cases i <;> rfl
  rw [h]

/-- Realization of `reLtForm` in any `realExpansion F`-structure. -/
@[simp] lemma realize_reLtForm {F : Real.FunctionFamily} {M : Type*}
    [(realExpansion F).Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : (realExpansion F).Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (reLtForm F t₁ t₂).Realize v xs ↔
      ¬ Structure.RelMap (L := realExpansion F)
        (RealExpansionRel.leSym : (realExpansion F).Relations 2)
        ![t₂.realize (Sum.elim v xs), t₁.realize (Sum.elim v xs)] := by
  rw [reLtForm, BoundedFormula.realize_not, realize_reLeForm]

/-- Realization of `reExpAppTerm` in any `realExpansion expFunctionFamily`-structure. -/
@[simp] lemma realize_reExpAppTerm {M : Type*}
    [(realExpansion expFunctionFamily).Structure M] {α : Type*} (v : α → M)
    (t : (realExpansion expFunctionFamily).Term α) :
    (reExpAppTerm t).realize v =
      Structure.funMap (L := realExpansion expFunctionFamily)
        (RealExpansionFunc.familySym expUnaryFun expUnaryFun_mem_expFunctionFamily :
          (realExpansion expFunctionFamily).Functions 1) ![t.realize v] := by
  simp only [reExpAppTerm, Term.realize]; congr 1; ext i; fin_cases i; rfl

/-- Realization of `reRexpAppTerm` in any `realExpansion rexpFunctionFamily`-structure. -/
@[simp] lemma realize_reRexpAppTerm {M : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] {α : Type*} (v : α → M)
    (t : (realExpansion rexpFunctionFamily).Term α) :
    (reRexpAppTerm t).realize v =
      Structure.funMap (L := realExpansion rexpFunctionFamily)
        (RealExpansionFunc.familySym rexpUnaryFun rexpUnaryFun_mem_rexpFunctionFamily :
          (realExpansion rexpFunctionFamily).Functions 1) ![t.realize v] := by
  simp only [reRexpAppTerm, Term.realize]; congr 1; ext i; fin_cases i; rfl

/-- Realization of `rePowTerm` on `ℝ`. -/
@[simp] lemma realize_rePowTerm_real {F : Real.FunctionFamily} {α : Type*}
    (v : α → ℝ) (t : (realExpansion F).Term α) :
    ∀ n : ℕ, (rePowTerm F t n).realize v = (t.realize v) ^ n
  | 0 => by simp [rePowTerm]
  | n + 1 => by
    simp only [rePowTerm, realize_reMulTerm, real_funMap_mul, pow_succ,
      realize_rePowTerm_real v t n]

/-- An `L`-embedding preserves `constSym r`. -/
lemma emb_map_const {F : Real.FunctionFamily} {M K : Type*}
    [(realExpansion F).Structure M] [(realExpansion F).Structure K]
    (e : M ↪[realExpansion F] K) (r : ℝ) :
    e (Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.constSym r : (realExpansion F).Functions 0) Fin.elim0) =
      Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.constSym r : (realExpansion F).Functions 0) Fin.elim0 :=
  (e.map_fun (RealExpansionFunc.constSym r : (realExpansion F).Functions 0) Fin.elim0).trans
    (by congr 1; ext i; exact i.elim0)

/-- An `L`-embedding preserves `addSym`. -/
lemma emb_map_add {F : Real.FunctionFamily} {M K : Type*}
    [(realExpansion F).Structure M] [(realExpansion F).Structure K]
    (e : M ↪[realExpansion F] K) (x y : M) :
    e (Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.addSym : (realExpansion F).Functions 2) ![x, y]) =
      Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.addSym : (realExpansion F).Functions 2) ![e x, e y] :=
  (e.map_fun (RealExpansionFunc.addSym : (realExpansion F).Functions 2) ![x, y]).trans
    (by congr 1; ext i; fin_cases i <;> rfl)

/-- An `L`-embedding preserves `mulSym`. -/
lemma emb_map_mul {F : Real.FunctionFamily} {M K : Type*}
    [(realExpansion F).Structure M] [(realExpansion F).Structure K]
    (e : M ↪[realExpansion F] K) (x y : M) :
    e (Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.mulSym : (realExpansion F).Functions 2) ![x, y]) =
      Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.mulSym : (realExpansion F).Functions 2) ![e x, e y] :=
  (e.map_fun (RealExpansionFunc.mulSym : (realExpansion F).Functions 2) ![x, y]).trans
    (by congr 1; ext i; fin_cases i <;> rfl)

/-- An `L`-embedding preserves a unary family symbol. -/
lemma emb_map_family1 {F : Real.FunctionFamily} {M K : Type*}
    [(realExpansion F).Structure M] [(realExpansion F).Structure K]
    (e : M ↪[realExpansion F] K) (g : (Fin 1 → ℝ) → ℝ) (hg : g ∈ F 1) (x : M) :
    e (Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.familySym g hg : (realExpansion F).Functions 1) ![x]) =
      Structure.funMap (L := realExpansion F)
        (RealExpansionFunc.familySym g hg : (realExpansion F).Functions 1) ![e x] :=
  (e.map_fun (RealExpansionFunc.familySym g hg : (realExpansion F).Functions 1) ![x]).trans
    (by congr 1; ext i; fin_cases i; rfl)

/-- An `L`-embedding preserves and reflects `leSym`. -/
lemma emb_map_le {F : Real.FunctionFamily} {M K : Type*}
    [(realExpansion F).Structure M] [(realExpansion F).Structure K]
    (e : M ↪[realExpansion F] K) (x y : M) :
    Structure.RelMap (L := realExpansion F)
        (RealExpansionRel.leSym : (realExpansion F).Relations 2) ![e x, e y] ↔
      Structure.RelMap (L := realExpansion F)
        (RealExpansionRel.leSym : (realExpansion F).Relations 2) ![x, y] := by
  have h : ![e x, e y] = e ∘ ![x, y] := by ext i; fin_cases i <;> rfl
  rw [h]
  exact e.map_rel (RealExpansionRel.leSym : (realExpansion F).Relations 2) ![x, y]

/-! ### Section 2: `RexpCarrier K` — Ordered Field Structure on Any Model of `T_rexp` -/

/-- Ordered-field wrapper around any model `K` of `realExpansionTheory rexpFunctionFamily`. -/
structure RexpCarrier (K : Type*) where
  /-- Underlying element of the model `K`. -/
  val : K

/-- Extensionality for `RexpCarrier`. -/
@[ext] lemma RexpCarrier.ext {K : Type*} {x y : RexpCarrier K} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Induced `realExpansion rexpFunctionFamily`-structure on `RexpCarrier K`. -/
instance instStructureRexpCarrier (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K] :
    (realExpansion rexpFunctionFamily).Structure (RexpCarrier K) where
  funMap f x := ⟨Structure.funMap f (fun i ↦ (x i).val)⟩
  RelMap r x := Structure.RelMap r (fun i ↦ (x i).val)

/-- Canonical `L_rexp`-isomorphism `K ≃[L_rexp] RexpCarrier K`. -/
def RexpCarrier.equiv (K : Type*) [(realExpansion rexpFunctionFamily).Structure K] :
    K ≃[realExpansion rexpFunctionFamily] RexpCarrier K where
  toFun := RexpCarrier.mk
  invFun := RexpCarrier.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

/-- `RexpCarrier K` models `realExpansionTheory rexpFunctionFamily` whenever `K` does. -/
instance instModelRexpCarrier (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    RexpCarrier K ⊨ realExpansionTheory rexpFunctionFamily :=
  (RexpCarrier.equiv K).toElementaryEmbedding.elementarilyEquivalent.theory_model

/-- Interpretation of a real constant `r : ℝ` in `RexpCarrier K`. -/
def RexpCarrier.ofReal {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    (r : ℝ) : RexpCarrier K :=
  ⟨Structure.funMap (L := realExpansion rexpFunctionFamily)
    (RealExpansionFunc.constSym r : (realExpansion rexpFunctionFamily).Functions 0) Fin.elim0⟩

/-- Interpretation of `rexpUnaryFun` in `RexpCarrier K`. -/
noncomputable def rexpOp {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    (x : RexpCarrier K) : RexpCarrier K :=
  ⟨Structure.funMap (L := realExpansion rexpFunctionFamily)
    (RealExpansionFunc.familySym rexpUnaryFun rexpUnaryFun_mem_rexpFunctionFamily :
      (realExpansion rexpFunctionFamily).Functions 1) ![x.val]⟩

end

section RexpCarrierAxioms

variable {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]

private noncomputable abbrev Lr := realExpansion rexpFunctionFamily

private noncomputable abbrev rcT {α : Type*} (r : ℝ) : Lr.Term α :=
  reConstTerm rexpFunctionFamily r

private noncomputable abbrev raT {α : Type*} (t₁ t₂ : Lr.Term α) : Lr.Term α :=
  reAddTerm rexpFunctionFamily t₁ t₂

private noncomputable abbrev rmT {α : Type*} (t₁ t₂ : Lr.Term α) : Lr.Term α :=
  reMulTerm rexpFunctionFamily t₁ t₂

private noncomputable abbrev rlF {α : Type*} {n : ℕ}
    (t₁ t₂ : Lr.Term (α ⊕ Fin n)) : Lr.BoundedFormula α n :=
  reLeForm rexpFunctionFamily t₁ t₂

private def rcZero : RexpCarrier K := RexpCarrier.ofReal 0

private def rcOne : RexpCarrier K := RexpCarrier.ofReal 1

private def rcAdd (x y : RexpCarrier K) : RexpCarrier K :=
  ⟨Structure.funMap (L := Lr) (RealExpansionFunc.addSym : Lr.Functions 2) ![x.val, y.val]⟩

private def rcMul (x y : RexpCarrier K) : RexpCarrier K :=
  ⟨Structure.funMap (L := Lr) (RealExpansionFunc.mulSym : Lr.Functions 2) ![x.val, y.val]⟩

private def rcNeg (x : RexpCarrier K) : RexpCarrier K := rcMul (RexpCarrier.ofReal (-1)) x

private def rcLe (x y : RexpCarrier K) : Prop :=
  Structure.RelMap (L := Lr) (RealExpansionRel.leSym : Lr.Relations 2) ![x.val, y.val]

private def rcLt (x y : RexpCarrier K) : Prop := rcLe x y ∧ ¬ rcLe y x

private lemma rc_funMap_add_raw (x y : RexpCarrier K) :
    Structure.funMap (L := Lr) (RealExpansionFunc.addSym : Lr.Functions 2) ![x, y] =
      rcAdd x y := by
  ext; change Structure.funMap _ (fun i ↦ (![x, y] i).val) = _
  congr 1; ext i; fin_cases i <;> rfl

private lemma rc_funMap_mul_raw (x y : RexpCarrier K) :
    Structure.funMap (L := Lr) (RealExpansionFunc.mulSym : Lr.Functions 2) ![x, y] =
      rcMul x y := by
  ext; change Structure.funMap _ (fun i ↦ (![x, y] i).val) = _
  congr 1; ext i; fin_cases i <;> rfl

private lemma rc_funMap_const_raw (r : ℝ) :
    Structure.funMap (L := Lr) (M := RexpCarrier K)
      (RealExpansionFunc.constSym r : Lr.Functions 0) Fin.elim0 =
      RexpCarrier.ofReal r := by
  ext; change Structure.funMap _ (fun i : Fin 0 ↦ (Fin.elim0 i : RexpCarrier K).val) = _
  congr 1; ext i; exact i.elim0

private lemma rc_relMap_le_raw (x y : RexpCarrier K) :
    Structure.RelMap (L := Lr) (RealExpansionRel.leSym : Lr.Relations 2) ![x, y] ↔
      rcLe x y := by
  change Structure.RelMap (L := Lr) RealExpansionRel.leSym (fun i ↦ (![x, y] i).val) ↔ _
  have h : (fun i : Fin 2 ↦ (![x, y] i).val) = ![x.val, y.val] := by
    ext i; fin_cases i <;> rfl
  rw [h]; rfl

variable [K ⊨ realExpansionTheory rexpFunctionFamily]

private lemma rc_transfer_eq {k : ℕ} (t₁ t₂ : Lr.Term (Fin k ⊕ Fin 0))
    (hreal : ∀ x : Fin k → ℝ, t₁.realize (Sum.elim x Fin.elim0) =
      t₂.realize (Sum.elim x Fin.elim0))
    (x : Fin k → RexpCarrier K) :
    t₁.realize (Sum.elim x Fin.elim0) = t₂.realize (Sum.elim x Fin.elim0) := by
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    (t₁.bdEqual t₂) (fun z ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual]
      have h0 : ∀ f : Fin 0 → ℝ, Sum.elim z f = Sum.elim z Fin.elim0 := fun _ ↦ by
        congr 1; exact Subsingleton.elim _ _
      rw [h0]
      exact hreal z) x
  simp only [Formula.Realize, BoundedFormula.realize_bdEqual] at h
  have h0 : ∀ f : Fin 0 → RexpCarrier K, Sum.elim x f = Sum.elim x Fin.elim0 := fun _ ↦ by
    congr 1; exact Subsingleton.elim _ _
  rwa [h0] at h

private lemma rc_add_assoc (a b c : RexpCarrier K) :
    rcAdd (rcAdd a b) c = rcAdd a (rcAdd b c) := by
  let v0 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let v2 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  have h := rc_transfer_eq (raT (raT v0 v1) v2) (raT v0 (raT v1 v2))
    (fun z ↦ by simp [raT, v0, v1, v2, add_assoc]) ![a, b, c]
  simpa [raT, v0, v1, v2, rc_funMap_add_raw] using h

private lemma rc_add_comm (a b : RexpCarrier K) : rcAdd a b = rcAdd b a := by
  let v0 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  have h := rc_transfer_eq (raT v0 v1) (raT v1 v0)
    (fun z ↦ by simp [raT, v0, v1, add_comm]) ![a, b]
  simpa [raT, v0, v1, rc_funMap_add_raw] using h

private lemma rc_zero_add (a : RexpCarrier K) : rcAdd rcZero a = a := by
  let v0 : Lr.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  have h := rc_transfer_eq (raT (rcT 0) v0) v0
    (fun z ↦ by simp [raT, rcT, v0]) ![a]
  simpa [raT, rcT, v0, rc_funMap_add_raw, rc_funMap_const_raw, rcZero] using h

private lemma rc_neg_add_cancel (a : RexpCarrier K) : rcAdd (rcNeg a) a = rcZero := by
  let v0 : Lr.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  have h := rc_transfer_eq (raT (rmT (rcT (-1)) v0) v0) (rcT 0)
    (fun z ↦ by simp [raT, rmT, rcT, v0]) ![a]
  simpa [raT, rmT, rcT, v0, rc_funMap_add_raw, rc_funMap_mul_raw, rc_funMap_const_raw,
    rcZero, rcNeg] using h

private lemma rc_mul_assoc (a b c : RexpCarrier K) :
    rcMul (rcMul a b) c = rcMul a (rcMul b c) := by
  let v0 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let v2 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  have h := rc_transfer_eq (rmT (rmT v0 v1) v2) (rmT v0 (rmT v1 v2))
    (fun z ↦ by simp [rmT, v0, v1, v2, mul_assoc]) ![a, b, c]
  simpa [rmT, v0, v1, v2, rc_funMap_mul_raw] using h

private lemma rc_mul_comm (a b : RexpCarrier K) : rcMul a b = rcMul b a := by
  let v0 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  have h := rc_transfer_eq (rmT v0 v1) (rmT v1 v0)
    (fun z ↦ by simp [rmT, v0, v1, mul_comm]) ![a, b]
  simpa [rmT, v0, v1, rc_funMap_mul_raw] using h

private lemma rc_one_mul (a : RexpCarrier K) : rcMul rcOne a = a := by
  let v0 : Lr.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  have h := rc_transfer_eq (rmT (rcT 1) v0) v0
    (fun z ↦ by simp [rmT, rcT, v0]) ![a]
  simpa [rmT, rcT, v0, rc_funMap_mul_raw, rc_funMap_const_raw, rcOne] using h

private lemma rc_left_distrib (a b c : RexpCarrier K) :
    rcMul a (rcAdd b c) = rcAdd (rcMul a b) (rcMul a c) := by
  let v0 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let v2 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  have h := rc_transfer_eq (rmT v0 (raT v1 v2)) (raT (rmT v0 v1) (rmT v0 v2))
    (fun z ↦ by simp [raT, rmT, v0, v1, v2, mul_add]) ![a, b, c]
  simpa [raT, rmT, v0, v1, v2, rc_funMap_add_raw, rc_funMap_mul_raw] using h

private lemma rc_zero_mul (a : RexpCarrier K) : rcMul rcZero a = rcZero := by
  let v0 : Lr.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  have h := rc_transfer_eq (rmT (rcT 0) v0) (rcT 0)
    (fun z ↦ by simp [rmT, rcT, v0]) ![a]
  simpa [rmT, rcT, v0, rc_funMap_mul_raw, rc_funMap_const_raw, rcZero] using h

private lemma rc_zero_ne_one : (rcZero : RexpCarrier K) ≠ rcOne := by
  let φ : Lr.Formula (Fin 0) := ∼((rcT 0).bdEqual (rcT 1))
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K) φ
    (fun _ ↦ by
      simp only [φ, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        rcT, realize_reConstTerm, real_funMap_const]
      exact zero_ne_one) Fin.elim0
  simpa only [φ, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    rcT, realize_reConstTerm, rc_funMap_const_raw, rcZero, rcOne] using h

private lemma rc_exists_mul_inv {a : RexpCarrier K} (ha : a ≠ rcZero) :
    ∃ b : RexpCarrier K, rcMul a b = rcOne := by
  let v0 : Lr.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let y0 : Lr.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : Lr.Formula (Fin 1) :=
    (∼((Term.var (Sum.inl 0) : Lr.Term (Fin 1 ⊕ Fin 0)).bdEqual (rcT 0))) ⟹
      ((rmT v0 y0).bdEqual (rcT 1)).ex
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K) φ
    (fun z ↦ by
      simp only [φ, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, rmT, rcT, v0, y0,
        realize_reMulTerm, realize_reConstTerm, real_funMap_mul, real_funMap_const,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr]
      intro hz
      exact ⟨(z 0)⁻¹, mul_inv_cancel₀ hz⟩) ![a]
  simp only [φ, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, rmT, rcT, v0, y0,
    realize_reMulTerm, realize_reConstTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    rc_funMap_mul_raw, rc_funMap_const_raw, Matrix.cons_val_zero] at h
  exact h ha

private noncomputable def rcInv (a : RexpCarrier K) : RexpCarrier K :=
  @dite _ (a = rcZero) (Classical.propDecidable _) (fun _ ↦ rcZero)
    (fun ha ↦ Classical.choose (rc_exists_mul_inv ha))

private lemma rc_mul_inv_cancel (a : RexpCarrier K) (ha : a ≠ rcZero) :
    rcMul a (rcInv a) = rcOne := by
  unfold rcInv
  split_ifs with h
  · exact (ha h).elim
  · exact Classical.choose_spec (rc_exists_mul_inv ha)

private lemma rc_inv_zero : rcInv (rcZero : RexpCarrier K) = rcZero := by
  unfold rcInv
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private lemma rc_le_refl (a : RexpCarrier K) : rcLe a a := by
  let v0 : Lr.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    (rlF v0 v0)
    (fun z ↦ by
      simp only [Formula.Realize, rlF, realize_reLeForm, real_relMap_le,
        v0, Term.realize_var, Sum.elim_inl]
      exact le_refl _) ![a]
  simpa only [Formula.Realize, rlF, realize_reLeForm, v0, Term.realize_var, Sum.elim_inl,
    rc_relMap_le_raw, Matrix.cons_val_zero] using h

private lemma rc_le_trans (a b c : RexpCarrier K) (hab : rcLe a b) (hbc : rcLe b c) :
    rcLe a c := by
  let v0 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let v2 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    (rlF v0 v1 ⟹ (rlF v1 v2 ⟹ rlF v0 v2))
    (fun z ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_imp, rlF, realize_reLeForm,
        real_relMap_le, v0, v1, v2, Term.realize_var, Sum.elim_inl]
      exact le_trans) ![a, b, c]
  simp only [Formula.Realize, BoundedFormula.realize_imp, rlF, realize_reLeForm,
    v0, v1, v2, Term.realize_var, Sum.elim_inl, rc_relMap_le_raw,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h hab hbc

private lemma rc_le_antisymm (a b : RexpCarrier K) (hab : rcLe a b) (hba : rcLe b a) : a = b := by
  let v0 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    (rlF v0 v1 ⟹ (rlF v1 v0 ⟹ v0.bdEqual v1))
    (fun z ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        rlF, realize_reLeForm, real_relMap_le, v0, v1, Term.realize_var, Sum.elim_inl]
      exact le_antisymm) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    rlF, realize_reLeForm, v0, v1, Term.realize_var, Sum.elim_inl, rc_relMap_le_raw,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h hab hba

private lemma rc_le_total (a b : RexpCarrier K) : rcLe a b ∨ rcLe b a := by
  let v0 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    (rlF v0 v1 ⊔ rlF v1 v0)
    (fun z ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_sup, rlF, realize_reLeForm,
        real_relMap_le, v0, v1, Term.realize_var, Sum.elim_inl]
      exact le_total _ _) ![a, b]
  simpa only [Formula.Realize, BoundedFormula.realize_sup, rlF, realize_reLeForm,
    v0, v1, Term.realize_var, Sum.elim_inl, rc_relMap_le_raw,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

private lemma rc_add_le_add_right (a b : RexpCarrier K) (hab : rcLe a b) (c : RexpCarrier K) :
    rcLe (rcAdd a c) (rcAdd b c) := by
  let v0 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let v2 : Lr.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    (rlF v0 v1 ⟹ rlF (raT v0 v2) (raT v1 v2))
    (fun z ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_imp, rlF, raT, realize_reLeForm,
        realize_reAddTerm, real_funMap_add, real_relMap_le, v0, v1, v2,
        Term.realize_var, Sum.elim_inl]
      exact fun hle ↦ add_le_add_left hle _) ![a, b, c]
  simp only [Formula.Realize, BoundedFormula.realize_imp, rlF, raT, realize_reLeForm,
    realize_reAddTerm, v0, v1, v2, Term.realize_var, Sum.elim_inl, rc_funMap_add_raw,
    rc_relMap_le_raw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  exact h hab

private lemma rc_zero_le_one : rcLe (rcZero : RexpCarrier K) rcOne := by
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    (rlF (rcT 0) (rcT 1) : Lr.Formula (Fin 0))
    (fun _ ↦ by
      simp only [Formula.Realize, rlF, rcT, realize_reLeForm, realize_reConstTerm,
        real_funMap_const, real_relMap_le]
      exact zero_le_one) Fin.elim0
  simpa only [Formula.Realize, rlF, rcT, realize_reLeForm, realize_reConstTerm,
    rc_funMap_const_raw, rc_relMap_le_raw, rcZero, rcOne] using h

private lemma rc_mul_pos (a b : RexpCarrier K) (ha : rcLt rcZero a) (hb : rcLt rcZero b) :
    rcLt rcZero (rcMul a b) := by
  let v0 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Lr.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    (reLtForm rexpFunctionFamily (rcT 0) v0 ⟹
      (reLtForm rexpFunctionFamily (rcT 0) v1 ⟹
        reLtForm rexpFunctionFamily (rcT 0) (rmT v0 v1)))
    (fun z ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_imp, realize_reLtForm,
        rmT, rcT, v0, v1, realize_reMulTerm, realize_reConstTerm, real_funMap_mul,
        real_funMap_const, real_relMap_le, Term.realize_var, Sum.elim_inl]
      intro h0 h1
      exact not_le.mpr (mul_pos (not_le.mp h0) (not_le.mp h1))) ![a, b]
  simp only [Formula.Realize, BoundedFormula.realize_imp, realize_reLtForm,
    rmT, rcT, v0, v1, realize_reMulTerm, realize_reConstTerm, Term.realize_var, Sum.elim_inl,
    rc_funMap_mul_raw, rc_funMap_const_raw, rc_relMap_le_raw,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hnot : ¬ rcLe (rcMul a b) rcZero := h ha.2 hb.2
  exact ⟨(rc_le_total rcZero (rcMul a b)).resolve_right hnot, hnot⟩

end RexpCarrierAxioms

public section

/-- Underlying `Field` structure on `RexpCarrier K`. -/
@[instance_reducible] noncomputable def RexpCarrier.fieldInst (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    Field (RexpCarrier K) where
  add := rcAdd
  add_assoc := rc_add_assoc
  zero := rcZero
  zero_add := rc_zero_add
  add_zero a := (rc_add_comm a rcZero).trans (rc_zero_add a)
  nsmul := @nsmulRec _ ⟨rcZero⟩ ⟨rcAdd⟩
  neg := rcNeg
  zsmul := @zsmulRec _ ⟨rcZero⟩ ⟨rcAdd⟩ ⟨rcNeg⟩ (@nsmulRec _ ⟨rcZero⟩ ⟨rcAdd⟩)
  neg_add_cancel := rc_neg_add_cancel
  add_comm := rc_add_comm
  mul := rcMul
  mul_assoc := rc_mul_assoc
  one := rcOne
  one_mul := rc_one_mul
  mul_one a := (rc_mul_comm a rcOne).trans (rc_one_mul a)
  left_distrib := rc_left_distrib
  right_distrib a b c :=
    ((rc_mul_comm (rcAdd a b) c).trans (rc_left_distrib c a b)).trans
      (congrArg₂ rcAdd (rc_mul_comm c a) (rc_mul_comm c b))
  zero_mul := rc_zero_mul
  mul_zero a := (rc_mul_comm a rcZero).trans (rc_zero_mul a)
  mul_comm := rc_mul_comm
  inv := rcInv
  mul_inv_cancel := rc_mul_inv_cancel
  inv_zero := rc_inv_zero
  exists_pair_ne := ⟨rcZero, rcOne, rc_zero_ne_one⟩
  nnqsmul := _
  qsmul := _

/-- Field structure on `RexpCarrier K` for any model `K` of
`realExpansionTheory rexpFunctionFamily`. -/
noncomputable instance instFieldRexpCarrier (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    Field (RexpCarrier K) :=
  RexpCarrier.fieldInst K

/-- Underlying `LinearOrder` structure on `RexpCarrier K`. -/
@[instance_reducible] noncomputable def RexpCarrier.linearOrderInst (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    LinearOrder (RexpCarrier K) where
  le := rcLe
  lt := rcLt
  le_refl := rc_le_refl
  le_trans := rc_le_trans
  le_antisymm := rc_le_antisymm
  le_total := rc_le_total
  toDecidableLE := Classical.decRel _

/-- Linear order on `RexpCarrier K` for any model `K` of
`realExpansionTheory rexpFunctionFamily`. -/
noncomputable instance instLinearOrderRexpCarrier (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    LinearOrder (RexpCarrier K) :=
  RexpCarrier.linearOrderInst K

/-- `RexpCarrier K` is an ordered additive monoid. -/
instance instIsOrderedAddMonoidRexpCarrier (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    IsOrderedAddMonoid (RexpCarrier K) where
  add_le_add_left a b hab c := rc_add_le_add_right a b hab c

/-- `RexpCarrier K` satisfies `0 ≤ 1`. -/
instance instZeroLEOneClassRexpCarrier (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    ZeroLEOneClass (RexpCarrier K) where
  zero_le_one := rc_zero_le_one

/-- `RexpCarrier K` is a strictly ordered ring (hence a linearly ordered field). -/
instance instIsStrictOrderedRingRexpCarrier (K : Type*)
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    IsStrictOrderedRing (RexpCarrier K) :=
  IsStrictOrderedRing.of_mul_pos rc_mul_pos

/-- Canonical ordered-ring homomorphism `ℝ →+* RexpCarrier K` sending `r ↦ constSym r`. -/
noncomputable def rexpRealHom (K : Type*) [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] : ℝ →+* RexpCarrier K where
  toFun := RexpCarrier.ofReal
  map_one' := rfl
  map_mul' r s := by
    have h := rc_transfer_eq (K := K) (k := 0) (rcT (r * s)) (rmT (rcT r) (rcT s))
      (fun _ ↦ by simp [rcT, rmT]) Fin.elim0
    simp only [rcT, rmT, realize_reConstTerm, realize_reMulTerm, rc_funMap_mul_raw,
      rc_funMap_const_raw] at h
    exact h
  map_zero' := rfl
  map_add' r s := by
    have h := rc_transfer_eq (K := K) (k := 0) (rcT (r + s)) (raT (rcT r) (rcT s))
      (fun _ ↦ by simp [rcT, raT]) Fin.elim0
    simp only [rcT, raT, realize_reConstTerm, realize_reAddTerm, rc_funMap_add_raw,
      rc_funMap_const_raw] at h
    exact h

/-- Value of `rexpRealHom K r`. -/
lemma rexpRealHom_apply {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (r : ℝ) :
    rexpRealHom K r = RexpCarrier.ofReal r := by
  unfold rexpRealHom
  rfl

/-- Structure interpretation of `addSym` on `RexpCarrier K`. -/
@[simp] lemma rc_funMap_add {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (x y : RexpCarrier K) :
    Structure.funMap (L := realExpansion rexpFunctionFamily)
      (RealExpansionFunc.addSym : (realExpansion rexpFunctionFamily).Functions 2) ![x, y] =
      x + y :=
  rc_funMap_add_raw x y

/-- Structure interpretation of `mulSym` on `RexpCarrier K`. -/
@[simp] lemma rc_funMap_mul {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (x y : RexpCarrier K) :
    Structure.funMap (L := realExpansion rexpFunctionFamily)
      (RealExpansionFunc.mulSym : (realExpansion rexpFunctionFamily).Functions 2) ![x, y] =
      x * y :=
  rc_funMap_mul_raw x y

/-- Structure interpretation of `constSym r` on `RexpCarrier K`. -/
@[simp] lemma rc_funMap_const {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (r : ℝ) :
    Structure.funMap (L := realExpansion rexpFunctionFamily) (M := RexpCarrier K)
      (RealExpansionFunc.constSym r : (realExpansion rexpFunctionFamily).Functions 0) Fin.elim0 =
      rexpRealHom K r :=
  rc_funMap_const_raw r

/-- Structure interpretation of `leSym` on `RexpCarrier K`. -/
@[simp] lemma rc_relMap_le {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (x y : RexpCarrier K) :
    Structure.RelMap (L := realExpansion rexpFunctionFamily)
      (RealExpansionRel.leSym : (realExpansion rexpFunctionFamily).Relations 2) ![x, y] ↔
      x ≤ y :=
  rc_relMap_le_raw x y

/-- Structure interpretation of `rexpUnaryFun` on `RexpCarrier K`. -/
@[simp] lemma rc_funMap_rexp {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    (x : RexpCarrier K) :
    Structure.funMap (L := realExpansion rexpFunctionFamily)
      (RealExpansionFunc.familySym rexpUnaryFun rexpUnaryFun_mem_rexpFunctionFamily :
        (realExpansion rexpFunctionFamily).Functions 1) ![x] = rexpOp x := by
  ext; change Structure.funMap _ (fun i ↦ (![x] i).val) = _
  congr 1; ext i; fin_cases i; rfl

/-- Underlying value of `x + y` in `RexpCarrier K`. -/
lemma rc_add_val {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (x y : RexpCarrier K) :
    (x + y).val = Structure.funMap (L := realExpansion rexpFunctionFamily)
      (RealExpansionFunc.addSym : (realExpansion rexpFunctionFamily).Functions 2)
      ![x.val, y.val] := by
  change (rcAdd x y).val = _
  rfl

/-- Underlying value of `x * y` in `RexpCarrier K`. -/
lemma rc_mul_val {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (x y : RexpCarrier K) :
    (x * y).val = Structure.funMap (L := realExpansion rexpFunctionFamily)
      (RealExpansionFunc.mulSym : (realExpansion rexpFunctionFamily).Functions 2)
      ![x.val, y.val] := by
  change (rcMul x y).val = _
  rfl

/-- Underlying relation for `x ≤ y` in `RexpCarrier K`. -/
lemma rc_le_val {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (x y : RexpCarrier K) :
    x ≤ y ↔ Structure.RelMap (L := realExpansion rexpFunctionFamily)
      (RealExpansionRel.leSym : (realExpansion rexpFunctionFamily).Relations 2)
      ![x.val, y.val] := by
  change rcLe x y ↔ _
  rfl

/-- `rexpRealHom K` preserves and reflects `≤`. -/
@[simp] lemma rexpRealHom_le_iff {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (r s : ℝ) :
    rexpRealHom K r ≤ rexpRealHom K s ↔ r ≤ s := by
  constructor
  · intro hle
    by_contra hlt
    have hgt : s < r := not_le.mp hlt
    have hneg := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
      (M := RexpCarrier K) (k := 0) (reLtForm rexpFunctionFamily (rcT s) (rcT r))
      (fun _ ↦ by
        simp only [Formula.Realize, realize_reLtForm, rcT, realize_reConstTerm,
          real_funMap_const, real_relMap_le]
        exact not_le.mpr hgt) Fin.elim0
    simp only [Formula.Realize, realize_reLtForm, rcT, realize_reConstTerm,
      rc_funMap_const, rc_relMap_le] at hneg
    exact hneg hle
  · intro hrs
    have hpos := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
      (M := RexpCarrier K) (k := 0) (rlF (rcT r) (rcT s)) (fun _ ↦ by
        simp only [Formula.Realize, rlF, rcT, realize_reLeForm, realize_reConstTerm,
          real_funMap_const, real_relMap_le]
        exact hrs) Fin.elim0
    simpa only [Formula.Realize, rlF, rcT, realize_reLeForm, realize_reConstTerm,
      rc_funMap_const, rc_relMap_le] using hpos

/-- `rexpRealHom K` is strictly monotone. -/
lemma rexpRealHom_strictMono (K : Type*) [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] :
    StrictMono (rexpRealHom K) := by
  intro a b hab
  rw [lt_iff_le_not_ge, rexpRealHom_le_iff, rexpRealHom_le_iff]
  exact lt_iff_le_not_ge.mp hab

/-- Realization of `rePowTerm` in `RexpCarrier K`. -/
@[simp] lemma realize_rePowTerm_rc {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {α : Type*}
    (v : α → RexpCarrier K) (t : (realExpansion rexpFunctionFamily).Term α) :
    ∀ n : ℕ, (rePowTerm rexpFunctionFamily t n).realize v = (t.realize v) ^ n
  | 0 => by simp only [rePowTerm, realize_reConstTerm, rc_funMap_const, map_one, pow_zero]
  | n + 1 => by
    simp only [rePowTerm, realize_reMulTerm, rc_funMap_mul, pow_succ,
      realize_rePowTerm_rc v t n]

/-- Every positive element of `RexpCarrier K` has a unique positive `n`-th root for `0 < n`. -/
theorem exists_unique_pos_pow_rc {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {n : ℕ} (hn : 0 < n)
    {x : RexpCarrier K} (hx : 0 < x) :
    ∃! y : RexpCarrier K, 0 < y ∧ y ^ n = x := by
  let v0 : Lr.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let y0 : Lr.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : Lr.Formula (Fin 1) :=
    reLtForm rexpFunctionFamily (rcT 0) (Term.var (Sum.inl 0)) ⟹
      (reLtForm rexpFunctionFamily (rcT 0) y0 ⊓
        (rePowTerm rexpFunctionFamily y0 n).bdEqual v0).ex
  have hex := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := RexpCarrier K)
    φ (fun z ↦ by
      simp only [φ, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_reLtForm,
        realize_rePowTerm_real, rcT, v0, y0, realize_reConstTerm, real_funMap_const,
        real_relMap_le, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
      intro hz
      have hz' : 0 < z 0 := not_le.mp hz
      let r : ℝ := (z 0) ^ ((n : ℝ)⁻¹)
      have hs : ∀ f : Fin 0 → ℝ, Fin.snoc (α := fun _ ↦ ℝ) f r 0 = r := fun f ↦ by
        change Fin.snoc (α := fun _ ↦ ℝ) f r (Fin.last 0) = r
        exact Fin.snoc_last (α := fun _ ↦ ℝ) r f
      refine ⟨r, ?_, ?_⟩
      · rw [hs]
        exact not_le.mpr (Real.rpow_pos_of_pos hz' _)
      · rw [hs]
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz'.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]) ![x]
  simp only [φ, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_reLtForm,
    realize_rePowTerm_rc, rcT, v0, y0, realize_reConstTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, rc_funMap_const, rc_relMap_le, Matrix.cons_val_zero,
    map_zero] at hex
  obtain ⟨y, hy0, hyn⟩ := hex (not_le.mpr hx)
  have hs : ∀ f : Fin 0 → RexpCarrier K,
      Fin.snoc (α := fun _ ↦ RexpCarrier K) f y 0 = y := fun f ↦ by
    change Fin.snoc (α := fun _ ↦ RexpCarrier K) f y (Fin.last 0) = y
    exact Fin.snoc_last (α := fun _ ↦ RexpCarrier K) y f
  rw [hs] at hy0 hyn
  refine ⟨y, ⟨not_le.mp hy0, hyn⟩, fun z ⟨hz0, hzn⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_left₀ hlt hz0.le hn.ne').ne (hzn.trans hyn.symm)
  · exact (pow_lt_pow_left₀ hgt (not_le.mp hy0).le hn.ne').ne (hyn.trans hzn.symm)

/-- Unique positive `n`-th root in `RexpCarrier K` (`0` outside `0 < n ∧ 0 < x`). -/
noncomputable def nthRootK {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (n : ℕ) (x : RexpCarrier K) :
    RexpCarrier K :=
  @dite _ (0 < n ∧ 0 < x) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_unique_pos_pow_rc h.1 h.2).exists)
    (fun _ ↦ 0)

/-- Positivity of `nthRootK`. -/
lemma nthRootK_pos {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {n : ℕ} (hn : 0 < n)
    {x : RexpCarrier K} (hx : 0 < x) : 0 < nthRootK n x := by
  unfold nthRootK
  split_ifs with h
  · exact (Classical.choose_spec (exists_unique_pos_pow_rc h.1 h.2).exists).1
  · exact (h ⟨hn, hx⟩).elim

/-- Defining power equation `(nthRootK n x) ^ n = x`. -/
@[simp] lemma nthRootK_pow {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {n : ℕ} (hn : 0 < n)
    {x : RexpCarrier K} (hx : 0 < x) : (nthRootK n x) ^ n = x := by
  unfold nthRootK
  split_ifs with h
  · exact (Classical.choose_spec (exists_unique_pos_pow_rc h.1 h.2).exists).2
  · exact (h ⟨hn, hx⟩).elim

/-- Uniqueness of `nthRootK`. -/
lemma eq_nthRootK_of_pow_eq {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {n : ℕ} (hn : 0 < n)
    {x y : RexpCarrier K} (hx : 0 < x) (hy : 0 < y) (hyn : y ^ n = x) :
    y = nthRootK n x :=
  (exists_unique_pos_pow_rc hn hx).unique ⟨hy, hyn⟩ ⟨nthRootK_pos hn hx, nthRootK_pow hn hx⟩

/-- Induced elementary embedding on `RexpCarrier` from an `L_rexp`-elementary embedding. -/
@[expose] noncomputable def rexpCarrierEmb {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M]
    [(realExpansion rexpFunctionFamily).Structure K]
    (e : M ↪ₑ[realExpansion rexpFunctionFamily] K) :
    RexpCarrier M ↪ₑ[realExpansion rexpFunctionFamily] RexpCarrier K :=
  ((RexpCarrier.equiv K).toElementaryEmbedding.comp e).comp
    (RexpCarrier.equiv M).symm.toElementaryEmbedding

/-- Induced ordered-ring homomorphism `RexpCarrier M →+* RexpCarrier K` from an
`L_rexp`-embedding. -/
noncomputable def rexpCarrierHom {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) :
    RexpCarrier M →+* RexpCarrier K where
  toFun x := ⟨e x.val⟩
  map_one' := RexpCarrier.ext (emb_map_const e 1)
  map_mul' x y := RexpCarrier.ext (emb_map_mul e x.val y.val)
  map_zero' := RexpCarrier.ext (emb_map_const e 0)
  map_add' x y := RexpCarrier.ext (emb_map_add e x.val y.val)

/-- Underlying value of `rexpCarrierHom e x`. -/
@[simp] lemma rexpCarrierHom_apply_val {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (x : RexpCarrier M) :
    (rexpCarrierHom e x).val = e x.val := by
  unfold rexpCarrierHom
  rfl

/-- `rexpCarrierHom` preserves and reflects `≤`. -/
@[simp] lemma rexpCarrierHom_le_iff {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (x y : RexpCarrier M) :
    rexpCarrierHom e x ≤ rexpCarrierHom e y ↔ x ≤ y := by
  rw [rc_le_val, rc_le_val, rexpCarrierHom_apply_val, rexpCarrierHom_apply_val]
  exact emb_map_le e x.val y.val

/-- `rexpCarrierHom` commutes with `rexpRealHom`. -/
@[simp] lemma rexpCarrierHom_rexpRealHom {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (r : ℝ) :
    rexpCarrierHom e (rexpRealHom M r) = rexpRealHom K r := by
  apply RexpCarrier.ext
  rw [rexpCarrierHom_apply_val, rexpRealHom_apply, rexpRealHom_apply]
  exact emb_map_const e r

/-- `rexpCarrierHom` preserves `rexpOp`. -/
@[simp] lemma rexpCarrierHom_rexpOp {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (x : RexpCarrier M) :
    rexpCarrierHom e (rexpOp x) = rexpOp (rexpCarrierHom e x) := by
  apply RexpCarrier.ext
  rw [rexpCarrierHom_apply_val]
  exact emb_map_family1 e rexpUnaryFun rexpUnaryFun_mem_rexpFunctionFamily x.val

/-- `rexpCarrierHom` is strictly monotone. -/
lemma rexpCarrierHom_strictMono {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) : StrictMono (rexpCarrierHom e) := by
  intro a b hab
  rw [lt_iff_le_not_ge, rexpCarrierHom_le_iff, rexpCarrierHom_le_iff]
  exact lt_iff_le_not_ge.mp hab

end

end Real
