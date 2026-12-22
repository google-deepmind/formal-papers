module

public import PaperLib.RepresentationTheory.HeckeAlgebra.IwahoriHecke
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Deodhar Subexpressions, Defect Polynomials, and Bott--Samelson Word Expansions

For any Coxeter system `cs : CoxeterSystem M W` on `B`, word `ω : List B`, and subexpression
`σ : Fin ω.length → Bool`, we define right-to-left suffix products `cs.subexprSuffix ω σ k`,
targets `cs.subexprProd ω σ`, Deodhar step types (`U₁, U₀, D₁, D₀`), step and total defects
`cs.subexprStepDefect` and `cs.deodharDefect`, and `cs.defectLaurentPoly S ω x`. In
`CoxeterMatrix.HeckeAlgebra.SoergelHeckeAlgebra M S` ($c = v^{-1} - v$), we define `klSimpleElem`,
`bottSamelsonElem`, and `klHeckeBar`, proving Deodhar's Bott--Samelson expansion, bar symmetry,
functorial base change, and rank-two $A_2$ defect separation on `[0, 1, 0]`.

## Main declarations

* `CoxeterSystem.subexprWord`, `CoxeterSystem.subexprSuffix`, `CoxeterSystem.subexprProd`,
  `CoxeterSystem.demazureBruhatFinset`: subwords, suffix products, targets, and Demazure Bruhat set.
* `CoxeterSystem.DeodharStepType`, `CoxeterSystem.subexprStepType`,
  `CoxeterSystem.subexprStepFilter`, `CoxeterSystem.subexprStepDefect`,
  `CoxeterSystem.deodharDefect`, `CoxeterSystem.defectLaurentPoly`: Deodhar step classification,
  step defect, total Deodhar defect, and defect Laurent polynomial.
* `CoxeterMatrix.HeckeAlgebra.soergelParam`, `CoxeterMatrix.HeckeAlgebra.SoergelHeckeAlgebra`,
  `CoxeterMatrix.HeckeAlgebra.klSimpleElem`, `CoxeterMatrix.HeckeAlgebra.bottSamelsonElem`,
  `CoxeterMatrix.HeckeAlgebra.klHeckeBar`, `CoxeterMatrix.HeckeAlgebra.klHeckeBarRingEquiv`,
  `CoxeterMatrix.HeckeAlgebra.soergelRingMap`: Soergel-normalized Iwahori--Hecke algebra,
  Bott--Samelson elements, bar involution, and functorial base change.
-/

public section

open CoxeterSystem LaurentPolynomial

namespace CoxeterSystem

/-! ### 1. Binary Subexpressions, Selected Subwords, Suffix Products & Target Elements -/
section Subexpressions
variable {B : Type*}
/-- Sublist of letters of `ω : List B` selected by `σ : Fin ω.length → Bool`. -/
def subexprWord : (ω : List B) → (Fin ω.length → Bool) → List B
  | [], _ => []
  | i :: η, σ => if σ 0 then i :: subexprWord η (σ ∘ Fin.succ) else subexprWord η (σ ∘ Fin.succ)

/-- Evaluating `subexprWord` on the empty list returns `[]`. -/
@[simp, grind =] theorem subexprWord_nil (σ : Fin ([] : List B).length → Bool) :
    subexprWord [] σ = [] := (rfl)

/-- Left-prefix recursion for `subexprWord (i :: η) σ`. -/
@[simp, grind =] theorem subexprWord_cons (i : B) (η : List B) (σ : Fin (i :: η).length → Bool) :
    subexprWord (i :: η) σ =
      if σ 0 then i :: subexprWord η (σ ∘ Fin.succ) else subexprWord η (σ ∘ Fin.succ) := (rfl)

/-- Selecting the head letter of `i :: η` prepends `i` to `subexprWord η τ`. -/
@[grind =] theorem subexprWord_cons_true (i : B) (η : List B) (τ : Fin η.length → Bool) :
    subexprWord (i :: η) (Fin.cons true τ) = i :: subexprWord η τ := by simp [Function.comp_def]

/-- Skipping the head letter of `i :: η` leaves `subexprWord η τ`. -/
@[grind =] theorem subexprWord_cons_false (i : B) (η : List B) (τ : Fin η.length → Bool) :
    subexprWord (i :: η) (Fin.cons false τ) = subexprWord η τ := by simp [Function.comp_def]

/-- The all-`false` subexpression selects the empty word `[]`. -/
@[simp, grind =] theorem subexprWord_false (ω : List B) : subexprWord ω (fun _ ↦ false) = [] := by
  induction ω with | nil => rfl | cons _ _ ih => simp [Function.comp_def, ih]

/-- The all-`true` subexpression selects the full word `ω`. -/
@[simp, grind =] theorem subexprWord_true (ω : List B) : subexprWord ω (fun _ ↦ true) = ω := by
  induction ω with | nil => rfl | cons _ _ ih => simp [Function.comp_def, ih]

/-- Every `subexprWord ω σ` is a sublist of `ω`. -/
theorem subexprWord_sublist (ω : List B) (σ : Fin ω.length → Bool) :
    (subexprWord ω σ).Sublist ω := by
  induction ω with
  | nil => exact List.Sublist.slnil
  | cons i η ih =>
    rw [subexprWord_cons]; split_ifs
    · exact (ih (σ ∘ Fin.succ)).cons_cons i
    · exact (ih (σ ∘ Fin.succ)).cons i

/-- `(subexprWord ω σ).length = ω.length` holds if and only if `σ` is constantly `true`. -/
theorem length_subexprWord_eq_length_iff (ω : List B) (σ : Fin ω.length → Bool) :
    (subexprWord ω σ).length = ω.length ↔ σ = fun _ ↦ true := by
  induction ω with
  | nil => simp only [subexprWord_nil, List.length_nil, true_iff]; ext k; exact Fin.elim0 k
  | cons i η ih =>
    rw [subexprWord_cons]; have hle := (subexprWord_sublist η (σ ∘ Fin.succ)).length_le
    split_ifs with h0
    · simp only [List.length_cons, Nat.add_right_cancel_iff, ih]
      refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun j ↦ congrFun h j.succ⟩
      cases k using Fin.cases with | zero => exact h0 | succ j => exact congrFun h j
    · simp only [List.length_cons]; exact ⟨fun h ↦ by omega, fun h ↦ absurd (congrFun h 0) h0⟩

/-- A list `τ` is a sublist of `ω` iff `τ = subexprWord ω σ` for some `σ : Fin ω.length → Bool`. -/
theorem sublist_iff_exists_subexprWord {τ ω : List B} :
    τ.Sublist ω ↔ ∃ σ : Fin ω.length → Bool, subexprWord ω σ = τ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ subexprWord_sublist ω σ⟩
  induction h with
  | slnil => exact ⟨Fin.elim0, rfl⟩
  | @cons _ η i _ ih =>
    obtain ⟨σ, rfl⟩ := ih; exact ⟨Fin.cons false σ, subexprWord_cons_false i η σ⟩
  | @cons_cons _ η i _ ih =>
    obtain ⟨σ, rfl⟩ := ih; exact ⟨Fin.cons true σ, subexprWord_cons_true i η σ⟩

private def subexprDropWord : (ω : List B) → (Fin ω.length → Bool) → ℕ → List B
  | [], _, _ => []
  | i :: η, σ, 0 => if σ 0 then i :: subexprWord η (σ ∘ Fin.succ) else subexprWord η (σ ∘ Fin.succ)
  | _ :: η, σ, k + 1 => subexprDropWord η (σ ∘ Fin.succ) k

private theorem subexprDropWord_zero (ω : List B) (σ : Fin ω.length → Bool) :
    subexprDropWord ω σ 0 = subexprWord ω σ := by cases ω <;> rfl

private theorem subexprDropWord_of_length_le (ω : List B) (σ : Fin ω.length → Bool) {k : ℕ}
    (hk : ω.length ≤ k) : subexprDropWord ω σ k = [] := by
  induction ω generalizing k with
  | nil => rfl
  | cons _ _ ih =>
    cases k with | zero => simp at hk | succ _ => exact ih _ (Nat.le_of_succ_le_succ hk)

private theorem subexprDropWord_step (ω : List B) (σ : Fin ω.length → Bool) (k : Fin ω.length) :
    subexprDropWord ω σ k.val =
      if σ k then ω[k.val] :: subexprDropWord ω σ (k.val + 1)
      else subexprDropWord ω σ (k.val + 1) := by
  induction ω with
  | nil => exact Fin.elim0 k
  | cons _ _ ih =>
    cases k using Fin.cases with
    | zero => simp [subexprDropWord, subexprDropWord_zero]
    | succ j => simpa [subexprDropWord] using ih (σ ∘ Fin.succ) j

private theorem subexprDropWord_false (ω : List B) (k : ℕ) :
    subexprDropWord ω (fun _ ↦ false) k = [] := by
  induction ω generalizing k with
  | nil => rfl
  | cons _ _ ih =>
    cases k with
    | zero => simp [subexprDropWord, Function.comp_def]
    | succ _ => simpa [subexprDropWord, Function.comp_def] using ih _
end Subexpressions

section CoxeterSubexpressions
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Target group element $\pi(\omega, \sigma) \in W$ spelled by `σ` along `ω`. -/
def subexprProd (ω : List B) (σ : Fin ω.length → Bool) : W := cs.wordProd (subexprWord ω σ)

/-- Unfolding identity for `cs.subexprProd`. -/
lemma subexprProd_def (ω : List B) (σ : Fin ω.length → Bool) :
    cs.subexprProd ω σ = cs.wordProd (subexprWord ω σ) := (rfl)

/-- The target element of the empty word is `1`. -/
@[simp, grind =] theorem subexprProd_nil (σ : Fin ([] : List B).length → Bool) :
    cs.subexprProd [] σ = 1 := by simp [subexprProd_def]

/-- Left-prefix recursion for `cs.subexprProd (i :: η) σ`. -/
theorem subexprProd_cons (i : B) (η : List B) (σ : Fin (i :: η).length → Bool) :
    cs.subexprProd (i :: η) σ =
      if σ 0 then cs.simple i * cs.subexprProd η (σ ∘ Fin.succ)
      else cs.subexprProd η (σ ∘ Fin.succ) := by
  rw [subexprProd_def, subexprWord_cons]; split_ifs <;> simp [subexprProd_def, cs.wordProd_cons]

/-- Selecting the head letter `i` left-multiplies `cs.subexprProd η τ` by `cs.simple i`. -/
@[simp, grind =] theorem subexprProd_cons_true (i : B) (η : List B) (τ : Fin η.length → Bool) :
    cs.subexprProd (i :: η) (Fin.cons true τ) = cs.simple i * cs.subexprProd η τ := by
  simp [subexprProd_cons, Function.comp_def]

/-- Skipping the head letter `i` preserves `cs.subexprProd η τ`. -/
@[simp, grind =] theorem subexprProd_cons_false (i : B) (η : List B) (τ : Fin η.length → Bool) :
    cs.subexprProd (i :: η) (Fin.cons false τ) = cs.subexprProd η τ := by
  simp [subexprProd_cons, Function.comp_def]

/-- The all-`false` subexpression spells the identity element `1`. -/
@[simp, grind =] theorem subexprProd_false (ω : List B) :
    cs.subexprProd ω (fun _ ↦ false) = 1 := by simp [subexprProd_def]

/-- The all-`true` subexpression spells `cs.wordProd ω`. -/
@[simp, grind =] theorem subexprProd_true (ω : List B) :
    cs.subexprProd ω (fun _ ↦ true) = cs.wordProd ω := by simp [subexprProd_def]

/-- Right-to-left suffix partial product $w_k(\omega, \sigma) \in W$ (`k : Fin (ω.length + 1)`). -/
def subexprSuffix (ω : List B) (σ : Fin ω.length → Bool) (k : Fin (ω.length + 1)) : W :=
  cs.wordProd (subexprDropWord ω σ k.val)

private lemma subexprSuffix_eq_wordProd (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin (ω.length + 1)) :
    cs.subexprSuffix ω σ k = cs.wordProd (subexprDropWord ω σ k.val) := rfl

/-- The initial suffix product $w_0(\omega, \sigma)$ coincides with $\pi(\omega, \sigma)$. -/
@[simp, grind =] theorem subexprSuffix_zero (ω : List B) (σ : Fin ω.length → Bool) :
    cs.subexprSuffix ω σ 0 = cs.subexprProd ω σ := by
  simp [subexprSuffix_eq_wordProd, subexprDropWord_zero, subexprProd_def]

/-- The terminal suffix product $w_r(\omega, \sigma)$ is `1`. -/
@[simp, grind =] theorem subexprSuffix_last (ω : List B) (σ : Fin ω.length → Bool) :
    cs.subexprSuffix ω σ (Fin.last ω.length) = 1 := by
  rw [subexprSuffix_eq_wordProd, Fin.val_last, subexprDropWord_of_length_le ω σ le_rfl,
    cs.wordProd_nil]

/-- Shifting the index of `cs.subexprSuffix (i :: η) σ` by `Fin.succ` drops the head letter `i`. -/
@[simp, grind =] theorem subexprSuffix_cons_succ (i : B) (η : List B)
    (σ : Fin (i :: η).length → Bool) (j : Fin (η.length + 1)) :
    cs.subexprSuffix (i :: η) σ j.succ = cs.subexprSuffix η (σ ∘ Fin.succ) j := by
  simp [subexprSuffix_eq_wordProd, subexprDropWord]

/-- Step recursion $w_k(\omega, \sigma) = s_{\omega_k}^{\sigma_k} w_{k + 1}(\omega, \sigma)$. -/
theorem subexprSuffix_castSucc (ω : List B) (σ : Fin ω.length → Bool) (k : Fin ω.length) :
    cs.subexprSuffix ω σ k.castSucc =
      if σ k then cs.simple (ω[k.val]) * cs.subexprSuffix ω σ k.succ
      else cs.subexprSuffix ω σ k.succ := by
  rw [subexprSuffix_eq_wordProd, Fin.val_castSucc, subexprDropWord_step]
  split_ifs <;> simp [subexprSuffix_eq_wordProd, Fin.val_succ, cs.wordProd_cons]

/-- Every suffix product of the all-`false` subexpression equals `1`. -/
@[simp, grind =] theorem subexprSuffix_false (ω : List B) (k : Fin (ω.length + 1)) :
    cs.subexprSuffix ω (fun _ ↦ false) k = 1 := by
  simp [subexprSuffix_eq_wordProd, subexprDropWord_false]

/-! ### 2. Deodhar Step Types, Step Defect, Deodhar Defect & Defect Laurent Polynomials -/
/-- The four Deodhar step types: `U1` (selected ascent), `U0` (skipped ascent), `D1` (selected
descent), and `D0` (skipped descent). -/
inductive DeodharStepType : Type | U1 | U0 | D1 | D0 deriving DecidableEq, Repr

/-- `DeodharStepType` is finite with four constructors. -/
instance instFintypeDeodharStepType : Fintype DeodharStepType where
  elems := {.U1, .U0, .D1, .D0}
  complete x := by cases x <;> decide

/-- `DeodharStepType` is nontrivial (`U1 ≠ U0`). -/
instance instNontrivialDeodharStepType : Nontrivial DeodharStepType := ⟨⟨.U1, .U0, by decide⟩⟩

/-- Length increment contribution of a `DeodharStepType` (`+1` on `U1`, `-1` on `D1`, `0` else). -/
def DeodharStepType.lengthDelta : DeodharStepType → ℤ
  | .U1 => 1 | .U0 => 0 | .D1 => -1 | .D0 => 0

/-- Unfolding identity for `DeodharStepType.lengthDelta`. -/
lemma DeodharStepType.lengthDelta_def (t : DeodharStepType) :
    t.lengthDelta = match t with | .U1 => 1 | .U0 => 0 | .D1 => -1 | .D0 => 0 := (rfl)

/-- Selected ascent `U1` contributes `+1` to Coxeter length. -/
@[simp, grind =] theorem DeodharStepType.lengthDelta_U1 :
    DeodharStepType.U1.lengthDelta = 1 := (rfl)

/-- Skipped ascent `U0` contributes `0` to Coxeter length. -/
@[simp, grind =] theorem DeodharStepType.lengthDelta_U0 :
    DeodharStepType.U0.lengthDelta = 0 := (rfl)

/-- Selected descent `D1` contributes `-1` to Coxeter length. -/
@[simp, grind =] theorem DeodharStepType.lengthDelta_D1 :
    DeodharStepType.D1.lengthDelta = -1 := (rfl)

/-- Skipped descent `D0` contributes `0` to Coxeter length. -/
@[simp, grind =] theorem DeodharStepType.lengthDelta_D0 :
    DeodharStepType.D0.lengthDelta = 0 := (rfl)

/-- Defect contribution of a `DeodharStepType` (`+1` on `U0`, `-1` on `D0`, `0` on `U1`/`D1`). -/
def DeodharStepType.defect : DeodharStepType → ℤ
  | .U1 => 0 | .U0 => 1 | .D1 => 0 | .D0 => -1

/-- Unfolding identity for `DeodharStepType.defect`. -/
lemma DeodharStepType.defect_def (t : DeodharStepType) :
    t.defect = match t with | .U1 => 0 | .U0 => 1 | .D1 => 0 | .D0 => -1 := (rfl)

/-- Selected ascent `U1` has defect `0`. -/
@[simp, grind =] theorem DeodharStepType.defect_U1 : DeodharStepType.U1.defect = 0 := (rfl)

/-- Skipped ascent `U0` has defect `+1`. -/
@[simp, grind =] theorem DeodharStepType.defect_U0 : DeodharStepType.U0.defect = 1 := (rfl)

/-- Selected descent `D1` has defect `0`. -/
@[simp, grind =] theorem DeodharStepType.defect_D1 : DeodharStepType.D1.defect = 0 := (rfl)

/-- Skipped descent `D0` has defect `-1`. -/
@[simp, grind =] theorem DeodharStepType.defect_D0 : DeodharStepType.D0.defect = -1 := (rfl)

/-- Deodhar step type of `(ω, σ)` at position `k : Fin ω.length`. -/
noncomputable def subexprStepType (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin ω.length) : DeodharStepType :=
  if σ k then if cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) then .D1 else .U1
  else if cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) then .D0 else .U0

/-- Unfolding identity for `cs.subexprStepType`. -/
lemma subexprStepType_def (ω : List B) (σ : Fin ω.length → Bool) (k : Fin ω.length) :
    cs.subexprStepType ω σ k =
      if σ k then if cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) then .D1 else .U1
      else if cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) then .D0 else .U0 := (rfl)

/-- Characterization of when position `k` has Deodhar step type `U1`. -/
@[simp, grind =] theorem subexprStepType_eq_U1_iff (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin ω.length) : cs.subexprStepType ω σ k = .U1 ↔
      σ k = true ∧ ¬cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) := by
  rw [subexprStepType_def]
  cases σ k <;> by_cases h : cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) <;> simp [h]

/-- Characterization of when position `k` has Deodhar step type `U0`. -/
@[simp, grind =] theorem subexprStepType_eq_U0_iff (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin ω.length) : cs.subexprStepType ω σ k = .U0 ↔
      σ k = false ∧ ¬cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) := by
  rw [subexprStepType_def]
  cases σ k <;> by_cases h : cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) <;> simp [h]

/-- Characterization of when position `k` has Deodhar step type `D1`. -/
@[simp, grind =] theorem subexprStepType_eq_D1_iff (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin ω.length) : cs.subexprStepType ω σ k = .D1 ↔
      σ k = true ∧ cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) := by
  rw [subexprStepType_def]
  cases σ k <;> by_cases h : cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) <;> simp [h]

/-- Characterization of when position `k` has Deodhar step type `D0`. -/
@[simp, grind =] theorem subexprStepType_eq_D0_iff (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin ω.length) : cs.subexprStepType ω σ k = .D0 ↔
      σ k = false ∧ cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) := by
  rw [subexprStepType_def]
  cases σ k <;> by_cases h : cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) <;> simp [h]

/-- Shifting the index of `cs.subexprStepType (i :: η) σ` by `Fin.succ` drops the head letter. -/
@[simp, grind =] theorem subexprStepType_cons_succ (i : B) (η : List B)
    (σ : Fin (i :: η).length → Bool) (j : Fin η.length) :
    cs.subexprStepType (i :: η) σ j.succ = cs.subexprStepType η (σ ∘ Fin.succ) j := by
  simp [subexprStepType_def]

/-- Initial step type of `i :: η` in terms of `σ 0` and left descent of `cs.subexprProd η`. -/
theorem subexprStepType_cons_zero (i : B) (η : List B) (σ : Fin (i :: η).length → Bool) :
    cs.subexprStepType (i :: η) σ 0 =
      if σ 0 then if cs.IsLeftDescent (cs.subexprProd η (σ ∘ Fin.succ)) i then .D1 else .U1
      else if cs.IsLeftDescent (cs.subexprProd η (σ ∘ Fin.succ)) i then .D0 else .U0 := by
  have h1 : (0 : Fin (i :: η).length).succ = (0 : Fin (η.length + 1)).succ := (rfl)
  simp only [subexprStepType_def, Fin.val_zero, List.getElem_cons_zero, h1,
    subexprSuffix_cons_succ, subexprSuffix_zero]

/-- Every position of the all-`false` subexpression has Deodhar step type `U0`. -/
@[simp, grind =] theorem subexprStepType_false (ω : List B) (k : Fin ω.length) :
    cs.subexprStepType ω (fun _ ↦ false) k = .U0 := by
  simp [subexprStepType_def, cs.not_isLeftDescent_one]

/-- Finite set of positions `k : Fin ω.length` at which `(ω, σ)` has Deodhar step type `t`. -/
noncomputable def subexprStepFilter (ω : List B) (σ : Fin ω.length → Bool)
    (t : DeodharStepType) : Finset (Fin ω.length) :=
  Finset.univ.filter fun k ↦ cs.subexprStepType ω σ k = t

/-- Unfolding identity for `cs.subexprStepFilter`. -/
lemma subexprStepFilter_def (ω : List B) (σ : Fin ω.length → Bool) (t : DeodharStepType) :
    cs.subexprStepFilter ω σ t = Finset.univ.filter fun k ↦ cs.subexprStepType ω σ k = t := (rfl)

/-- Membership characterization for `cs.subexprStepFilter`. -/
@[simp, grind =] theorem mem_subexprStepFilter_iff (ω : List B) (σ : Fin ω.length → Bool)
    (t : DeodharStepType) (k : Fin ω.length) :
    k ∈ cs.subexprStepFilter ω σ t ↔ cs.subexprStepType ω σ k = t := by simp [subexprStepFilter_def]

/-- The four Deodhar step sets partition `Fin ω.length`, summing to `ω.length`. -/
theorem card_subexprStepFilter_sum (ω : List B) (σ : Fin ω.length → Bool) :
    (cs.subexprStepFilter ω σ .U1).card + (cs.subexprStepFilter ω σ .U0).card +
      (cs.subexprStepFilter ω σ .D1).card + (cs.subexprStepFilter ω σ .D0).card = ω.length := by
  have hsum : ∑ t : DeodharStepType, (cs.subexprStepFilter ω σ t).card =
      (Finset.univ : Finset (Fin ω.length)).card := by
    simp only [subexprStepFilter_def]
    exact (Finset.card_eq_sum_card_fiberwise (f := cs.subexprStepType ω σ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have huniv : ∑ t : DeodharStepType, (cs.subexprStepFilter ω σ t).card =
      (cs.subexprStepFilter ω σ .U1).card + (cs.subexprStepFilter ω σ .U0).card +
        (cs.subexprStepFilter ω σ .D1).card + (cs.subexprStepFilter ω σ .D0).card := by
    change Finset.sum ({.U1, .U0, .D1, .D0} : Finset DeodharStepType) _ = _; simp [add_assoc]
  rw [← huniv, hsum, Finset.card_univ, Fintype.card_fin]

/-- Step defect $\delta_k(\omega, \sigma) \in \{-1, 0, 1\}$ at position `k : Fin ω.length`. -/
noncomputable def subexprStepDefect (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin ω.length) : ℤ := (cs.subexprStepType ω σ k).defect

/-- Unfolding identity for `cs.subexprStepDefect`. -/
lemma subexprStepDefect_def (ω : List B) (σ : Fin ω.length → Bool) (k : Fin ω.length) :
    cs.subexprStepDefect ω σ k = (cs.subexprStepType ω σ k).defect := (rfl)

/-- Explicit conditional formula for `cs.subexprStepDefect ω σ k`. -/
theorem subexprStepDefect_eq_ite (ω : List B) (σ : Fin ω.length → Bool) (k : Fin ω.length) :
    cs.subexprStepDefect ω σ k = if σ k then 0
      else if cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) then -1 else 1 := by
  rw [subexprStepDefect_def, subexprStepType_def]
  cases σ k <;> by_cases h : cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) <;> simp [h]

/-- Any selected position (`σ k = true`) has zero step defect. -/
@[simp, grind =] theorem subexprStepDefect_of_true (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin ω.length) (hk : σ k = true) : cs.subexprStepDefect ω σ k = 0 := by
  simp [subexprStepDefect_eq_ite, hk]

/-- Shifting the index of `cs.subexprStepDefect (i :: η) σ` by `Fin.succ` drops the head letter. -/
@[simp, grind =] theorem subexprStepDefect_cons_succ (i : B) (η : List B)
    (σ : Fin (i :: η).length → Bool) (j : Fin η.length) :
    cs.subexprStepDefect (i :: η) σ j.succ = cs.subexprStepDefect η (σ ∘ Fin.succ) j := by
  simp [subexprStepDefect_def]

/-- Initial step defect on `i :: η`. -/
theorem subexprStepDefect_cons_zero (i : B) (η : List B) (σ : Fin (i :: η).length → Bool) :
    cs.subexprStepDefect (i :: η) σ 0 = if σ 0 then 0
      else if cs.IsLeftDescent (cs.subexprProd η (σ ∘ Fin.succ)) i then -1 else 1 := by
  rw [subexprStepDefect_def, subexprStepType_cons_zero]
  cases σ 0 <;> by_cases h : cs.IsLeftDescent (cs.subexprProd η (σ ∘ Fin.succ)) i <;> simp [h]

/-- The **Deodhar defect** $d(\omega, \sigma) := \sum_{k = 1}^r \delta_k(\omega, \sigma) \in
\mathbb{Z}$. -/
noncomputable def deodharDefect (ω : List B) (σ : Fin ω.length → Bool) : ℤ :=
  ∑ k : Fin ω.length, cs.subexprStepDefect ω σ k

/-- Unfolding identity for `cs.deodharDefect`. -/
lemma deodharDefect_def (ω : List B) (σ : Fin ω.length → Bool) :
    cs.deodharDefect ω σ = ∑ k : Fin ω.length, cs.subexprStepDefect ω σ k := (rfl)

/-- The empty word has Deodhar defect `0`. -/
@[simp, grind =] theorem deodharDefect_nil (σ : Fin ([] : List B).length → Bool) :
    cs.deodharDefect [] σ = 0 := by simp [deodharDefect_def]

/-- Left-prefix recursion for `cs.deodharDefect (i :: η) σ`. -/
theorem deodharDefect_cons (i : B) (η : List B) (σ : Fin (i :: η).length → Bool) :
    cs.deodharDefect (i :: η) σ =
      (if σ 0 then 0 else if cs.IsLeftDescent (cs.subexprProd η (σ ∘ Fin.succ)) i then -1 else 1) +
        cs.deodharDefect η (σ ∘ Fin.succ) := by
  rw [deodharDefect_def]; change ∑ k : Fin (η.length + 1), cs.subexprStepDefect (i :: η) σ k = _
  rw [Fin.sum_univ_succ, subexprStepDefect_cons_zero]; simp [deodharDefect_def]

/-- Selecting the head letter of `i :: η` preserves the Deodhar defect. -/
@[simp, grind =] theorem deodharDefect_cons_true (i : B) (η : List B) (τ : Fin η.length → Bool) :
    cs.deodharDefect (i :: η) (Fin.cons true τ) = cs.deodharDefect η τ := by
  simp [deodharDefect_cons, Function.comp_def]

/-- Skipping the head letter `i` adds `-1` (descent) or `+1` (ascent) to `cs.deodharDefect η τ`. -/
@[simp, grind =] theorem deodharDefect_cons_false (i : B) (η : List B) (τ : Fin η.length → Bool) :
    cs.deodharDefect (i :: η) (Fin.cons false τ) =
      (if cs.IsLeftDescent (cs.subexprProd η τ) i then -1 else 1) + cs.deodharDefect η τ := by
  simp [deodharDefect_cons, Function.comp_def]

/-- Combinatorial expression $d(\omega, \sigma) = \lvert U_0(\omega, \sigma) \rvert -
\lvert D_0(\omega, \sigma) \rvert$. -/
theorem deodharDefect_eq_card_U0_sub_card_D0 (ω : List B) (σ : Fin ω.length → Bool) :
    cs.deodharDefect ω σ =
      ((cs.subexprStepFilter ω σ .U0).card : ℤ) - (cs.subexprStepFilter ω σ .D0).card := by
  rw [deodharDefect_def]
  have hterm (k : Fin ω.length) : cs.subexprStepDefect ω σ k =
      (if cs.subexprStepType ω σ k = .U0 then (1 : ℤ) else 0) -
        (if cs.subexprStepType ω σ k = .D0 then (1 : ℤ) else 0) := by
    rw [subexprStepDefect_def]; cases cs.subexprStepType ω σ k <;> rfl
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole, subexprStepFilter_def]

/-- All-one defect vanishing: $d(\omega, \sigma_{\mathbf{1}}) = 0$. -/
@[simp, grind =] theorem deodharDefect_true (ω : List B) :
    cs.deodharDefect ω (fun _ ↦ true) = 0 := by simp [deodharDefect_def]

/-- All-zero defect evaluation: $d(\omega, \sigma_{\mathbf{0}}) = r$. -/
@[simp, grind =] theorem deodharDefect_false (ω : List B) :
    cs.deodharDefect ω (fun _ ↦ false) = ω.length := by
  rw [deodharDefect_def]
  have h1 : ∀ k : Fin ω.length, cs.subexprStepDefect ω (fun _ ↦ false) k = 1 := fun k ↦ by
    simp [subexprStepDefect_def]
  simp [h1]

/-- The **Deodhar defect Laurent polynomial**
$\Delta_{\omega, x}(v) := \sum_{\sigma : \pi(\omega, \sigma) = x} v^{d(\omega, \sigma)} \in
S[v, v^{-1}]$. -/
noncomputable def defectLaurentPoly (S : Type*) [CommRing S] (ω : List B) (x : W) :
    LaurentPolynomial S := by
  classical
  exact ∑ σ : Fin ω.length → Bool,
    if cs.subexprProd ω σ = x then LaurentPolynomial.T (cs.deodharDefect ω σ) else 0

/-- Unfolding identity for `cs.defectLaurentPoly`. -/
lemma defectLaurentPoly_def (S : Type*) [CommRing S] [DecidableEq W] (ω : List B) (x : W) :
    cs.defectLaurentPoly S ω x = ∑ σ : Fin ω.length → Bool,
      if cs.subexprProd ω σ = x then LaurentPolynomial.T (cs.deodharDefect ω σ) else 0 := by
  classical
  simp only [defectLaurentPoly]; congr! 2

/-- Filtered-sum expression for `cs.defectLaurentPoly S ω x`. -/
theorem defectLaurentPoly_eq_sum_filter (S : Type*) [CommRing S] [DecidableEq W] (ω : List B)
    (x : W) : cs.defectLaurentPoly S ω x =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin ω.length → Bool ↦ cs.subexprProd ω σ = x),
        LaurentPolynomial.T (cs.deodharDefect ω σ) := by
  rw [defectLaurentPoly_def, Finset.sum_filter]

/-! ### 3. Length-Defect Balance, Parity, Amplitude & Reduced-Word Support -/
/-- Stepwise length balance: `(ℓ(w_k) : ℤ) - ℓ(w_{k + 1}) = (subexprStepType ω σ k).lengthDelta`. -/
theorem natCast_length_subexprSuffix_sub (ω : List B) (σ : Fin ω.length → Bool)
    (k : Fin ω.length) :
    (cs.length (cs.subexprSuffix ω σ k.castSucc) : ℤ) -
      cs.length (cs.subexprSuffix ω σ k.succ) = (cs.subexprStepType ω σ k).lengthDelta := by
  rw [subexprSuffix_castSucc, subexprStepType_def]; cases σ k
  · by_cases h : cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val]) <;> simp [h]
  · by_cases h : cs.IsLeftDescent (cs.subexprSuffix ω σ k.succ) (ω[k.val])
    · have hlen := cs.isLeftDescent_iff.mp h
      simp only [↓reduceIte, h, DeodharStepType.lengthDelta_D1]; omega
    · have hlen := cs.not_isLeftDescent_iff.mp h
      simp only [↓reduceIte, h, DeodharStepType.lengthDelta_U1]; omega

private lemma sum_length_subexprSuffix_sub (ω : List B) (σ : Fin ω.length → Bool) :
    ∑ k : Fin ω.length, ((cs.length (cs.subexprSuffix ω σ k.castSucc) : ℤ) -
      cs.length (cs.subexprSuffix ω σ k.succ)) = cs.length (cs.subexprProd ω σ) := by
  induction ω with
  | nil => simp
  | cons i η ih =>
    change ∑ k : Fin (η.length + 1), ((cs.length (cs.subexprSuffix (i :: η) σ k.castSucc) : ℤ) -
      cs.length (cs.subexprSuffix (i :: η) σ k.succ)) = _
    rw [Fin.sum_univ_succ]; simp only [Fin.castSucc_zero, subexprSuffix_zero, Fin.castSucc_succ,
      subexprSuffix_cons_succ, ih (σ ∘ Fin.succ)]; abel

/-- Exact length-step balance: $\ell(\pi(\omega, \sigma)) = \lvert U_1(\omega, \sigma) \rvert -
\lvert D_1(\omega, \sigma) \rvert$. -/
theorem natCast_length_subexprProd (ω : List B) (σ : Fin ω.length → Bool) :
    (cs.length (cs.subexprProd ω σ) : ℤ) =
      (cs.subexprStepFilter ω σ .U1).card - (cs.subexprStepFilter ω σ .D1).card := by
  rw [← cs.sum_length_subexprSuffix_sub ω σ]
  have hterm (k : Fin ω.length) :
      (cs.length (cs.subexprSuffix ω σ k.castSucc) : ℤ) -
          cs.length (cs.subexprSuffix ω σ k.succ) =
        (if cs.subexprStepType ω σ k = .U1 then (1 : ℤ) else 0) -
          (if cs.subexprStepType ω σ k = .D1 then (1 : ℤ) else 0) := by
    rw [cs.natCast_length_subexprSuffix_sub ω σ k]; cases cs.subexprStepType ω σ k <;> rfl
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole, subexprStepFilter_def]

/-- Exact descent identity $r - \ell(\pi(\omega, \sigma)) - d(\omega, \sigma) =
2(\lvert D_1 \rvert + \lvert D_0 \rvert)$. -/
theorem length_sub_deodharDefect_eq_two_mul (ω : List B) (σ : Fin ω.length → Bool) :
    (ω.length : ℤ) - cs.length (cs.subexprProd ω σ) - cs.deodharDefect ω σ =
      2 * (((cs.subexprStepFilter ω σ .D1).card : ℤ) + (cs.subexprStepFilter ω σ .D0).card) := by
  have hpart : ((cs.subexprStepFilter ω σ .U1).card : ℤ) + (cs.subexprStepFilter ω σ .U0).card +
      (cs.subexprStepFilter ω σ .D1).card + (cs.subexprStepFilter ω σ .D0).card = ω.length := by
    exact_mod_cast cs.card_subexprStepFilter_sum ω σ
  rw [← hpart, cs.natCast_length_subexprProd ω σ, cs.deodharDefect_eq_card_U0_sub_card_D0 ω σ]; ring

/-- Complementary identity $r - \ell(\pi(\omega, \sigma)) + d(\omega, \sigma) =
2(\lvert D_1 \rvert + \lvert U_0 \rvert)$. -/
theorem length_add_deodharDefect_eq_two_mul (ω : List B) (σ : Fin ω.length → Bool) :
    (ω.length : ℤ) - cs.length (cs.subexprProd ω σ) + cs.deodharDefect ω σ =
      2 * (((cs.subexprStepFilter ω σ .D1).card : ℤ) + (cs.subexprStepFilter ω σ .U0).card) := by
  have h1 := cs.length_sub_deodharDefect_eq_two_mul ω σ
  have h2 := cs.deodharDefect_eq_card_U0_sub_card_D0 ω σ; linarith

/-- Parity congruence $d(\omega, \sigma) \equiv r - \ell(\pi(\omega, \sigma)) \pmod 2$. -/
theorem deodharDefect_modEq_two (ω : List B) (σ : Fin ω.length → Bool) :
    cs.deodharDefect ω σ ≡ (ω.length : ℤ) - cs.length (cs.subexprProd ω σ) [ZMOD 2] :=
  Int.modEq_iff_dvd.mpr ⟨_, cs.length_sub_deodharDefect_eq_two_mul ω σ⟩

/-- Amplitude bound $\lvert d(\omega, \sigma) \rvert \le r - \ell(\pi(\omega, \sigma))$. -/
theorem abs_deodharDefect_le (ω : List B) (σ : Fin ω.length → Bool) :
    |cs.deodharDefect ω σ| ≤ (ω.length : ℤ) - cs.length (cs.subexprProd ω σ) := by
  have h1 := cs.length_sub_deodharDefect_eq_two_mul ω σ
  have h2 := cs.length_add_deodharDefect_eq_two_mul ω σ
  have hc1 : (0 : ℤ) ≤ (cs.subexprStepFilter ω σ .D1).card + (cs.subexprStepFilter ω σ .D0).card :=
    by positivity
  have hc2 : (0 : ℤ) ≤ (cs.subexprStepFilter ω σ .D1).card + (cs.subexprStepFilter ω σ .U0).card :=
    by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every subexpression target lies below the Demazure product $\delta(\omega)$ in Bruhat order. -/
theorem bruhatLE_subexprProd_demazureProd (ω : List B) (σ : Fin ω.length → Bool) :
    cs.BruhatLE (cs.subexprProd ω σ) (cs.demazureProd ω) :=
  cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mpr
    ⟨subexprWord ω σ, subexprWord_sublist ω σ, rfl⟩

/-- Support vanishing outside the Demazure Bruhat ideal: $\Delta_{\omega, x}(v) = 0$ for
$x \not\le \delta(\omega)$. -/
theorem defectLaurentPoly_eq_zero_of_not_bruhatLE_demazureProd (S : Type*) [CommRing S]
    (ω : List B) {x : W} (hx : ¬cs.BruhatLE x (cs.demazureProd ω)) :
    cs.defectLaurentPoly S ω x = 0 := by
  classical
  rw [cs.defectLaurentPoly_def]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [ite_eq_right_iff]; rintro rfl; exact absurd (cs.bruhatLE_subexprProd_demazureProd ω σ) hx

/-- On a reduced word `ω`, every subexpression target lies below `cs.wordProd ω` in Bruhat order. -/
theorem bruhatLE_subexprProd_wordProd_of_isReduced {ω : List B} (hω : cs.IsReduced ω)
    (σ : Fin ω.length → Bool) : cs.BruhatLE (cs.subexprProd ω σ) (cs.wordProd ω) := by
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hω]; exact cs.bruhatLE_subexprProd_demazureProd ω σ

/-- On a reduced word `ω`, $\Delta_{\omega, x}(v) = 0$ whenever $x \not\le \pi(\omega)$. -/
theorem defectLaurentPoly_eq_zero_of_isReduced_of_not_bruhatLE (S : Type*) [CommRing S]
    {ω : List B} (hω : cs.IsReduced ω) {x : W} (hx : ¬cs.BruhatLE x (cs.wordProd ω)) :
    cs.defectLaurentPoly S ω x = 0 :=
  cs.defectLaurentPoly_eq_zero_of_not_bruhatLE_demazureProd S ω
    (by rwa [cs.demazureProd_eq_wordProd_of_isReduced hω])

/-- On a reduced word `ω`, `fun _ ↦ true` is the unique subexpression spelling `cs.wordProd ω`. -/
theorem subexprProd_eq_wordProd_iff_of_isReduced {ω : List B} (hω : cs.IsReduced ω)
    (σ : Fin ω.length → Bool) : cs.subexprProd ω σ = cs.wordProd ω ↔ σ = fun _ ↦ true := by
  refine ⟨fun h ↦ (length_subexprWord_eq_length_iff ω σ).mp ?_, fun h ↦ by rw [h, subexprProd_true]⟩
  refine le_antisymm (subexprWord_sublist ω σ).length_le ?_
  rw [← hω.eq, ← h]; exact cs.length_wordProd_le (subexprWord ω σ)

/-- On any reduced word `ω`, the top Deodhar defect Laurent polynomial equals `1`. -/
theorem defectLaurentPoly_self_of_isReduced (S : Type*) [CommRing S] {ω : List B}
    (hω : cs.IsReduced ω) : cs.defectLaurentPoly S ω (cs.wordProd ω) = 1 := by
  classical
  rw [cs.defectLaurentPoly_def]; simp_rw [cs.subexprProd_eq_wordProd_iff_of_isReduced hω]
  simp [cs.deodharDefect_true]

/-- `x ≤ δ(ω)` in Bruhat order iff `x = cs.subexprProd ω σ` for some `σ : Fin ω.length → Bool`. -/
theorem bruhatLE_demazureProd_iff_exists_subexprProd_eq {x : W} {ω : List B} :
    cs.BruhatLE x (cs.demazureProd ω) ↔ ∃ σ : Fin ω.length → Bool, cs.subexprProd ω σ = x := by
  rw [cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
  refine ⟨fun ⟨τ, hτ, hp⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ⟨subexprWord ω σ, subexprWord_sublist ω σ, hσ⟩⟩
  obtain ⟨σ, rfl⟩ := sublist_iff_exists_subexprWord.mp hτ; exact ⟨σ, hp⟩

/-- Finite set of elements in the Demazure Bruhat lower ideal `{x : W | x ≤ δ(ω)}`. -/
noncomputable def demazureBruhatFinset (ω : List B) : Finset W := by
  classical exact Finset.univ.image (cs.subexprProd ω)

/-- Unfolding identity for `cs.demazureBruhatFinset`. -/
lemma demazureBruhatFinset_def [DecidableEq W] (ω : List B) :
    cs.demazureBruhatFinset ω = Finset.univ.image (cs.subexprProd ω) := by
  classical
  simp only [demazureBruhatFinset]; ext x; simp

/-- Membership characterization for `cs.demazureBruhatFinset`. -/
@[simp, grind =] theorem mem_demazureBruhatFinset_iff (ω : List B) (x : W) :
    x ∈ cs.demazureBruhatFinset ω ↔ cs.BruhatLE x (cs.demazureProd ω) := by
  classical simp [cs.demazureBruhatFinset_def, cs.bruhatLE_demazureProd_iff_exists_subexprProd_eq]

/-! ### 4. Inductive Defect Recurrence & Functorial Coefficient Change -/
/-- Empty-word base case $\Delta_{[], x}(v) = \delta_{x, 1}$. -/
theorem defectLaurentPoly_nil (S : Type*) [CommRing S] [DecidableEq W] (x : W) :
    cs.defectLaurentPoly S [] x = if x = 1 then 1 else 0 := by
  rw [cs.defectLaurentPoly_def]
  have huniv : (Finset.univ : Finset (Fin ([] : List B).length → Bool)) = {Fin.elim0} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext k; exact Fin.elim0 k
  rw [huniv, Finset.sum_singleton, subexprProd_nil, deodharDefect_nil, LaurentPolynomial.T_zero]
  by_cases hx : x = 1 <;> simp [hx, eq_comm]

/-- Normalization $\Delta_{[], 1}(v) = 1$. -/
@[simp, grind =] theorem defectLaurentPoly_nil_one (S : Type*) [CommRing S] :
    cs.defectLaurentPoly S [] 1 = 1 := by classical simp [cs.defectLaurentPoly_nil]

/-- Vanishing of $\Delta_{[], x}(v)$ for $x \neq 1$. -/
theorem defectLaurentPoly_nil_of_ne_one (S : Type*) [CommRing S] {x : W} (hx : x ≠ 1) :
    cs.defectLaurentPoly S [] x = 0 := by classical simp [cs.defectLaurentPoly_nil, hx]

/-- Inductive defect recurrence on `i :: η`. -/
theorem defectLaurentPoly_cons (S : Type*) [CommRing S] (i : B) (η : List B) (x : W) :
    cs.defectLaurentPoly S (i :: η) x = cs.defectLaurentPoly S η (cs.simple i * x) +
      (if cs.IsLeftDescent x i then LaurentPolynomial.T (-1) else LaurentPolynomial.T 1) *
        cs.defectLaurentPoly S η x := by
  classical
  let e : Bool × (Fin η.length → Bool) ≃ (Fin (i :: η).length → Bool) :=
    Fin.consEquiv (fun _ : Fin (η.length + 1) ↦ Bool)
  have he (b : Bool) (τ : Fin η.length → Bool) :
      e (b, τ) = Fin.cons (α := fun _ : Fin (η.length + 1) ↦ Bool) b τ := (rfl)
  rw [cs.defectLaurentPoly_def, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  · rw [cs.defectLaurentPoly_def]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have heq : cs.simple i * cs.subexprProd η τ = x ↔ cs.subexprProd η τ = cs.simple i * x :=
      ⟨fun h ↦ by rw [← h, cs.simple_mul_simple_cancel_left],
       fun h ↦ by rw [h, cs.simple_mul_simple_cancel_left]⟩
    rw [he, subexprProd_cons_true, deodharDefect_cons_true]; simp only [heq]
  · rw [cs.defectLaurentPoly_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [he, subexprProd_cons_false, deodharDefect_cons_false]
    by_cases hτ : cs.subexprProd η τ = x
    · subst hτ; simp only [↓reduceIte, LaurentPolynomial.T_add]; split_ifs <;> rfl
    · simp [hτ]

/-- Ascent case of the inductive defect recurrence ($\ell(s_i x) > \ell(x)$). -/
theorem defectLaurentPoly_cons_of_not_isLeftDescent (S : Type*) [CommRing S] {i : B}
    (η : List B) {x : W} (hx : ¬cs.IsLeftDescent x i) :
    cs.defectLaurentPoly S (i :: η) x = cs.defectLaurentPoly S η (cs.simple i * x) +
      LaurentPolynomial.T 1 * cs.defectLaurentPoly S η x := by
  simp [cs.defectLaurentPoly_cons, hx]

/-- Descent case of the inductive defect recurrence ($\ell(s_i x) < \ell(x)$). -/
theorem defectLaurentPoly_cons_of_isLeftDescent (S : Type*) [CommRing S] {i : B}
    (η : List B) {x : W} (hx : cs.IsLeftDescent x i) :
    cs.defectLaurentPoly S (i :: η) x = cs.defectLaurentPoly S η (cs.simple i * x) +
      LaurentPolynomial.T (-1) * cs.defectLaurentPoly S η x := by
  simp [cs.defectLaurentPoly_cons, hx]

/-- Functoriality of $\Delta_{\omega, x}(v)$ along any ring homomorphism `φ : S →+* S'`. -/
@[simp, grind =] theorem mapRingHom_defectLaurentPoly {S S' : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') (ω : List B) (x : W) :
    AddMonoidAlgebra.mapRingHom ℤ φ (cs.defectLaurentPoly S ω x) =
      cs.defectLaurentPoly S' ω x := by
  classical
  rw [cs.defectLaurentPoly_def, cs.defectLaurentPoly_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; split_ifs
  · rw [LaurentPolynomial.T, LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]
  · simp
end CoxeterSubexpressions

/-! ### 5. Rank-Two $A_2$ Defect Separation & Non-Vacuity Witnesses -/
section RankTwoSeparation
private lemma braid_three_step_defects {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (S : Type*) [CommRing S] {i j : B} (hij : i ≠ j) (hM : M i j = 3) :
    ¬cs.IsLeftDescent 1 i ∧ cs.IsLeftDescent (cs.simple i) i ∧
      ¬cs.IsLeftDescent (cs.simple i) j ∧
      cs.defectLaurentPoly S [j, i] 1 = LaurentPolynomial.T 2 ∧
      cs.defectLaurentPoly S [j, i] (cs.simple i) = LaurentPolynomial.T 1 := by
  have hsij_ne : cs.simple i * cs.simple j ≠ 1 := fun h ↦ hij <| cs.simple_injective <| by
    calc cs.simple i = (cs.simple i * cs.simple j) * cs.simple j := by
          rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
      _ = cs.simple j := by rw [h, one_mul]
  have hd_one : ¬cs.IsLeftDescent 1 i := cs.not_isLeftDescent_one i
  have hd_si_i : cs.IsLeftDescent (cs.simple i) i := by
    rw [cs.isLeftDescent_iff, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]
  have hd_si_j : ¬cs.IsLeftDescent (cs.simple i) j := by
    rw [cs.not_isLeftDescent_iff, cs.length_simple]
    have hred_ji : cs.IsReduced (alternatingWord j i 2) :=
      cs.isReduced_alternatingWord (.inl (by rw [M.symmetric j i]; omega))
    have hp : cs.wordProd (alternatingWord j i 2) = cs.simple j * cs.simple i := by
      simp [wordProd, TauCeti.prod_map_alternatingWord_two]
    simpa [hp] using hred_ji.eq
  have d_i_1 : cs.defectLaurentPoly S [i] 1 = LaurentPolynomial.T 1 := by
    rw [cs.defectLaurentPoly_cons_of_not_isLeftDescent S [] hd_one, mul_one,
      cs.defectLaurentPoly_nil_of_ne_one S (cs.simple_ne_one i), cs.defectLaurentPoly_nil_one,
      zero_add, mul_one]
  have d_i_si : cs.defectLaurentPoly S [i] (cs.simple i) = 1 := by
    simpa using cs.defectLaurentPoly_self_of_isReduced S (ω := [i]) (by simp [IsReduced])
  have d_i_sj : cs.defectLaurentPoly S [i] (cs.simple j) = 0 := by
    rw [cs.defectLaurentPoly_cons S i [] (cs.simple j),
      cs.defectLaurentPoly_nil_of_ne_one S hsij_ne,
      cs.defectLaurentPoly_nil_of_ne_one S (cs.simple_ne_one j), mul_zero, add_zero]
  have d_i_ji : cs.defectLaurentPoly S [i] (cs.simple j * cs.simple i) = 0 := by
    have hne1 : cs.simple j * cs.simple i ≠ 1 :=
      fun h ↦ hsij_ne (by simpa using congrArg Inv.inv h)
    have hne2 : cs.simple i * (cs.simple j * cs.simple i) ≠ 1 := by
      have hred3 : cs.IsReduced (alternatingWord j i 3) :=
        cs.isReduced_alternatingWord (.inl (by rw [M.symmetric j i]; omega))
      have hp3 : cs.wordProd (alternatingWord j i 3) = cs.simple i * (cs.simple j * cs.simple i) :=
        by simp [wordProd, TauCeti.prod_map_alternatingWord_three, mul_assoc]
      intro h; have h0 := hred3.eq; rw [hp3, h, cs.length_one, length_alternatingWord] at h0; omega
    rw [cs.defectLaurentPoly_cons S i [] (cs.simple j * cs.simple i),
      cs.defectLaurentPoly_nil_of_ne_one S hne2, cs.defectLaurentPoly_nil_of_ne_one S hne1,
      mul_zero, add_zero]
  refine ⟨hd_one, hd_si_i, hd_si_j, ?_, ?_⟩
  · rw [cs.defectLaurentPoly_cons_of_not_isLeftDescent S [i] (cs.not_isLeftDescent_one j), mul_one,
      d_i_sj, d_i_1, zero_add, ← LaurentPolynomial.T_add]; norm_num
  · rw [cs.defectLaurentPoly_cons_of_not_isLeftDescent S [i] hd_si_j, d_i_ji, d_i_si, zero_add,
      mul_one]

/-- In any Coxeter system `cs : CoxeterSystem M W` with `i ≠ j` and `M i j = 3`,
$\Delta_{[i, j, i], 1}(v) = v^3 + v$. -/
theorem defectLaurentPoly_braid_three_one {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (S : Type*) [CommRing S] {i j : B} (hij : i ≠ j) (hM : M i j = 3) :
    cs.defectLaurentPoly S [i, j, i] 1 = LaurentPolynomial.T 3 + LaurentPolynomial.T 1 := by
  obtain ⟨hd_one, -, -, d_ji_1, d_ji_si⟩ := braid_three_step_defects cs S hij hM
  rw [cs.defectLaurentPoly_cons_of_not_isLeftDescent S [j, i] hd_one, mul_one, d_ji_si, d_ji_1,
    ← LaurentPolynomial.T_add]; norm_num; exact add_comm _ _

/-- In any Coxeter system `cs : CoxeterSystem M W` with `i ≠ j` and `M i j = 3`,
$\Delta_{[i, j, i], s_i}(v) = v^2 + 1$. -/
theorem defectLaurentPoly_braid_three_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (S : Type*) [CommRing S] {i j : B} (hij : i ≠ j) (hM : M i j = 3) :
    cs.defectLaurentPoly S [i, j, i] (cs.simple i) = LaurentPolynomial.T 2 + 1 := by
  obtain ⟨-, hd_si_i, -, d_ji_1, d_ji_si⟩ := braid_three_step_defects cs S hij hM
  rw [cs.defectLaurentPoly_cons_of_isLeftDescent S [j, i] hd_si_i, cs.simple_mul_simple_self,
    d_ji_1, d_ji_si, ← LaurentPolynomial.T_add]; norm_num

/-- **Rank-two $A_2$ defect polynomial at $1$**: $\Delta_{[0, 1, 0], 1}(v) = v^3 + v$. -/
theorem defectLaurentPoly_coxeterMatrixA_two_longest_one :
    (CoxeterMatrix.A 2).toCoxeterSystem.defectLaurentPoly ℤ [0, 1, 0] 1 = T 3 + T 1 :=
  defectLaurentPoly_braid_three_one (CoxeterMatrix.A 2).toCoxeterSystem ℤ (by decide)
    (TauCeti.coxeterMatrixA_eq_three (.inl rfl))

/-- **Rank-two $A_2$ defect polynomial at $s_0$**: $\Delta_{[0, 1, 0], s_0}(v) = v^2 + 1$. -/
theorem defectLaurentPoly_coxeterMatrixA_two_longest_simple_zero :
    (CoxeterMatrix.A 2).toCoxeterSystem.defectLaurentPoly ℤ [0, 1, 0]
        ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) = LaurentPolynomial.T 2 + 1 :=
  defectLaurentPoly_braid_three_simple (CoxeterMatrix.A 2).toCoxeterSystem ℤ (by decide)
    (TauCeti.coxeterMatrixA_eq_three (.inl rfl))

/-- **Symmetric group $\mathfrak{S}_3$ defect at $1$**: $\Delta_{[0, 1, 0], 1}(v) = v^3 + v$. -/
theorem defectLaurentPoly_permCoxeterSystem_three_longest_one :
    (TauCeti.permCoxeterSystem 3).defectLaurentPoly ℤ [0, 1, 0] 1 = T 3 + T 1 :=
  defectLaurentPoly_braid_three_one (TauCeti.permCoxeterSystem 3) ℤ (by decide)
    (TauCeti.coxeterMatrixA_eq_three (.inl rfl))

/-- **Symmetric group $\mathfrak{S}_3$ defect polynomial at $s_0$**:
$\Delta_{[0, 1, 0], s_0}(v) = v^2 + 1 \notin v \mathbb{Z}[v]$. -/
theorem defectLaurentPoly_permCoxeterSystem_three_longest_simple_zero :
    (TauCeti.permCoxeterSystem 3).defectLaurentPoly ℤ [0, 1, 0]
        ((TauCeti.permCoxeterSystem 3).simple 0) = LaurentPolynomial.T 2 + 1 :=
  defectLaurentPoly_braid_three_simple (TauCeti.permCoxeterSystem 3) ℤ (by decide)
    (TauCeti.coxeterMatrixA_eq_three (.inl rfl))

/-- Zero-defect subexpression witness on `[0, 1, 0]` in $A_2$: `σ = ![false, false, true]` spells
`s_0` with step types `(D_0, U_0, U_1)` and Deodhar defect `0`. -/
theorem deodharStepTypes_and_defect_coxeterMatrixA_two_zero_zero_one :
    let cs := (CoxeterMatrix.A 2).toCoxeterSystem
    let ω : List (Fin 2) := [0, 1, 0]
    let σ : Fin ω.length → Bool := ![false, false, true]
    cs.subexprProd ω σ = cs.simple 0 ∧ cs.subexprStepType ω σ 0 = .D0 ∧
      cs.subexprStepType ω σ 1 = .U0 ∧ cs.subexprStepType ω σ 2 = .U1 ∧
      cs.deodharDefect ω σ = 0 := by
  let cs := (CoxeterMatrix.A 2).toCoxeterSystem
  let σ : Fin ([0, 1, 0] : List (Fin 2)).length → Bool := ![false, false, true]
  obtain ⟨_, hd_s0_0, hd_s0_1, _, _⟩ := braid_three_step_defects cs ℤ (i := (0 : Fin 2)) (j := 1)
    (by decide) (TauCeti.coxeterMatrixA_eq_three (.inl rfl))
  have hp2 : cs.subexprProd [0] (fun _ ↦ true) = cs.simple 0 := by
    rw [cs.subexprProd_true, cs.wordProd_singleton]
  have hp1 : cs.subexprProd [1, 0] (σ ∘ Fin.succ) = cs.simple 0 := by
    have ht : σ ∘ Fin.succ = Fin.cons false (fun _ : Fin 1 ↦ true) := by ext k; fin_cases k <;> rfl
    rw [ht, cs.subexprProd_cons_false]; exact hp2
  have hp0 : cs.subexprProd [0, 1, 0] σ = cs.simple 0 := by
    have ht : σ = Fin.cons false (σ ∘ Fin.succ) := by ext k; fin_cases k <;> rfl
    rw [ht, cs.subexprProd_cons_false]; exact hp1
  have ht0 : cs.subexprStepType [0, 1, 0] σ 0 = .D0 := by
    rw [cs.subexprStepType_cons_zero]; simp [σ, hp1, hd_s0_0]
  have ht1 : cs.subexprStepType [0, 1, 0] σ 1 = .U0 := by
    change cs.subexprStepType [0, 1, 0] σ (0 : Fin 2).succ = .U0
    rw [cs.subexprStepType_cons_succ, cs.subexprStepType_cons_zero]
    have ht : ((σ ∘ Fin.succ) ∘ Fin.succ) = (fun _ : Fin ([0] : List (Fin 2)).length ↦ true) := by
      ext k; fin_cases k; rfl
    rw [ht, hp2]; simp [σ, hd_s0_1]
  have ht2 : cs.subexprStepType [0, 1, 0] σ 2 = .U1 := by
    change cs.subexprStepType [0, 1, 0] σ ((0 : Fin 1).succ.succ) = .U1
    rw [cs.subexprStepType_cons_succ, cs.subexprStepType_cons_succ, cs.subexprStepType_cons_zero]
    simp [σ, cs.not_isLeftDescent_one]
  refine ⟨hp0, ht0, ht1, ht2, ?_⟩
  rw [cs.deodharDefect_def]; change ∑ k : Fin 3, (cs.subexprStepType [0, 1, 0] σ k).defect = 0
  rw [Fin.sum_univ_three, ht0, ht1, ht2]; rfl

/-- Exhaustive realization of all four Deodhar step types (`U1`, `U0`, `D1`, `D0`) in $A_2$. -/
theorem exists_subexprStepType_all_four_coxeterMatrixA_two :
    let cs := (CoxeterMatrix.A 2).toCoxeterSystem
    ∀ t : DeodharStepType, ∃ (ω : List (Fin 2)) (σ : Fin ω.length → Bool) (k : Fin ω.length),
      cs.subexprStepType ω σ k = t := by
  intro cs t; obtain ⟨_, hD0, hU0, hU1, _⟩ :=
    deodharStepTypes_and_defect_coxeterMatrixA_two_zero_zero_one
  cases t with
  | U1 => exact ⟨[0, 1, 0], ![false, false, true], 2, hU1⟩
  | U0 => exact ⟨[0, 1, 0], ![false, false, true], 1, hU0⟩
  | D0 => exact ⟨[0, 1, 0], ![false, false, true], 0, hD0⟩
  | D1 =>
    refine ⟨[0, 0], ![true, true], 0, ?_⟩; rw [cs.subexprStepType_cons_zero]
    have hd := (braid_three_step_defects cs ℤ (i := (0 : Fin 2)) (j := 1) (by decide)
      (TauCeti.coxeterMatrixA_eq_three (.inl rfl))).2.1
    have hp : cs.subexprProd [0] ((![true, true] : Fin 2 → Bool) ∘ Fin.succ) = cs.simple 0 := by
      have htail : ((![true, true] : Fin 2 → Bool) ∘ Fin.succ) =
          (fun _ : Fin ([0] : List (Fin 2)).length ↦ true) := by ext k; fin_cases k; rfl
      rw [htail, cs.subexprProd_true, cs.wordProd_singleton]
    simp [hp, hd]
end RankTwoSeparation

end CoxeterSystem

namespace CoxeterMatrix.HeckeAlgebra

/-! ### 6. Soergel-Normalized Iwahori--Hecke Algebra, Bott--Samelson Elements & Bar Involution -/
section SoergelHecke
variable {B : Type*} (M : CoxeterMatrix B) (S : Type*) [CommRing S]
/-- The Soergel quadratic parameter $v^{-1} - v \in S[v, v^{-1}]$ ($v = T_1$, $v^{-1} = T_{-1}$). -/
noncomputable def soergelParam : LaurentPolynomial S :=
  LaurentPolynomial.T (-1) - LaurentPolynomial.T 1

/-- Unfolding equation for `soergelParam S` as $v^{-1} - v$. -/
lemma soergelParam_def : soergelParam S = LaurentPolynomial.T (-1) - LaurentPolynomial.T 1 := (rfl)

/-- Bar-inversion negates the Soergel parameter: $\overline{v^{-1} - v} = v - v^{-1}$. -/
@[simp, grind =] theorem invert_soergelParam :
    LaurentPolynomial.invert (soergelParam S) =
      LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := by simp [soergelParam_def]

/-- Coefficient base change maps `soergelParam S` to `soergelParam S'`. -/
@[simp, grind =] theorem mapRingHom_soergelParam {S' : Type*} [CommRing S'] (φ : S →+* S') :
    AddMonoidAlgebra.mapRingHom ℤ φ (soergelParam S) = soergelParam S' := by
  rw [soergelParam_def, soergelParam_def, map_sub, LaurentPolynomial.T, LaurentPolynomial.T,
    AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single, map_one]; rfl

/-- The Soergel-normalized Iwahori--Hecke algebra $\mathcal{H}(M, S[v, v^{-1}], v^{-1} - v)$. -/
abbrev SoergelHeckeAlgebra : Type _ := M.HeckeAlgebra (soergelParam S)

/-- The Kazhdan--Lusztig simple generator $\underline{H}_{s_i} := H_{s_i} + v \cdot 1$. -/
noncomputable def klSimpleElem (i : B) : SoergelHeckeAlgebra M S :=
  T M (soergelParam S) i + algebraMap (LaurentPolynomial S) _ (LaurentPolynomial.T 1)

/-- Unfolding equation for `klSimpleElem M S i` as $T_i + v \cdot 1$. -/
lemma klSimpleElem_def (i : B) : klSimpleElem M S i =
    T M (soergelParam S) i + algebraMap (LaurentPolynomial S) _ (LaurentPolynomial.T 1) := (rfl)

/-- Quadratic relation $\underline{H}_{s_i}^2 = (v + v^{-1}) \underline{H}_{s_i}$. -/
@[simp, grind =] theorem klSimpleElem_mul_self (i : B) :
    klSimpleElem M S i * klSimpleElem M S i =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial S) •
        klSimpleElem M S i := by
  let φ := algebraMap (LaurentPolynomial S) (SoergelHeckeAlgebra M S)
  have h1 : soergelParam S + (LaurentPolynomial.T 1 + LaurentPolynomial.T 1) =
      LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by rw [soergelParam_def]; abel
  have h2 : (1 : LaurentPolynomial S) + LaurentPolynomial.T 1 * LaurentPolynomial.T 1 =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) * LaurentPolynomial.T 1 := by
    rw [add_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num; rw [add_comm]
  calc klSimpleElem M S i * klSimpleElem M S i
      = (φ (soergelParam S) * T M (soergelParam S) i + φ 1) +
          φ (LaurentPolynomial.T 1) * T M (soergelParam S) i +
          (φ (LaurentPolynomial.T 1) * T M (soergelParam S) i +
            φ (LaurentPolynomial.T 1 * LaurentPolynomial.T 1)) := by
        rw [klSimpleElem_def, add_mul, mul_add, mul_add, T_mul_self, Algebra.smul_def, map_one,
          ← Algebra.commutes (LaurentPolynomial.T 1) (T M (soergelParam S) i), ← map_mul]
    _ = (φ (soergelParam S) + (φ (LaurentPolynomial.T 1) + φ (LaurentPolynomial.T 1))) *
          T M (soergelParam S) i + (φ 1 + φ (LaurentPolynomial.T 1 * LaurentPolynomial.T 1)) := by
        simp only [add_mul]; abel
    _ = (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial S) •
          klSimpleElem M S i := by
        rw [← map_add, ← map_add, h1, ← map_add, h2, klSimpleElem_def, Algebra.smul_def,
          mul_add, ← map_mul]

/-- The **Bott--Samelson Hecke element**
$\underline{H}_\omega := \underline{H}_{s_{i_1}} \cdots \underline{H}_{s_{i_r}}$. -/
noncomputable def bottSamelsonElem (ω : List B) : SoergelHeckeAlgebra M S :=
  (ω.map (klSimpleElem M S)).prod

/-- Unfolding equation for `bottSamelsonElem M S ω` as the product of simple KL generators. -/
lemma bottSamelsonElem_def (ω : List B) :
    bottSamelsonElem M S ω = (ω.map (klSimpleElem M S)).prod := (rfl)

/-- The empty-word Bott--Samelson element equals $1$. -/
@[simp, grind =] theorem bottSamelsonElem_nil : bottSamelsonElem M S [] = 1 := (rfl)

/-- Prepending a simple reflection left-multiplies the Bott--Samelson element by
`klSimpleElem M S i`. -/
@[simp, grind =] theorem bottSamelsonElem_cons (i : B) (η : List B) :
    bottSamelsonElem M S (i :: η) = klSimpleElem M S i * bottSamelsonElem M S η := (rfl)

/-- The singleton-word Bott--Samelson element equals `klSimpleElem M S i`. -/
@[grind =] theorem bottSamelsonElem_singleton (i : B) :
    bottSamelsonElem M S [i] = klSimpleElem M S i := by simp [bottSamelsonElem_def]

/-- Word concatenation corresponds to multiplication of Bott--Samelson elements. -/
@[simp, grind =] theorem bottSamelsonElem_append (ω₁ ω₂ : List B) :
    bottSamelsonElem M S (ω₁ ++ ω₂) = bottSamelsonElem M S ω₁ * bottSamelsonElem M S ω₂ := by
  simp [bottSamelsonElem_def]

/-! #### Kazhdan--Lusztig Bar Involution on `SoergelHeckeAlgebra` -/

private lemma prod_map_coe_unitT (ω : List B) :
    (((ω.map (unitT M (R := LaurentPolynomial S) (soergelParam S))).prod :
      (SoergelHeckeAlgebra M S)ˣ) : SoergelHeckeAlgebra M S) =
      (ω.map (T M (soergelParam S))).prod := by
  simpa only [List.map_map, Function.comp_def, Units.coeHom_apply, val_unitT] using
    (Units.coeHom (SoergelHeckeAlgebra M S)).map_list_prod (ω.map (unitT M (soergelParam S)))

private lemma prod_map_coe_unitT_inv (ω : List B) :
    (ω.map (fun j ↦ (↑(unitT M (R := LaurentPolynomial S) (soergelParam S) j)⁻¹ :
      SoergelHeckeAlgebra M S))).prod =
      (↑((ω.reverse.map (unitT M (R := LaurentPolynomial S) (soergelParam S))).prod)⁻¹ :
        SoergelHeckeAlgebra M S) := by
  induction ω with
  | nil => simp
  | cons j η ih =>
    rw [List.map_cons, List.prod_cons, ih, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_inv_rev, Units.val_mul]

private noncomputable def barInvertHom :
    SoergelHeckeAlgebra M S →+* M.HeckeAlgebra
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial S) :=
  ringMap M (f := (LaurentPolynomial.invert (R := S)).toRingHom) (invert_soergelParam S)

private noncomputable def barInvGenAlgHom :
    M.HeckeAlgebra (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial S)
      →ₐ[LaurentPolynomial S] SoergelHeckeAlgebra M S :=
  lift (M := M) (c := (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial S))
    (fun i ↦ ↑(unitT M (R := LaurentPolynomial S) (soergelParam S) i)⁻¹)
    (fun i ↦ by
      have hc : LaurentPolynomial.T 1 - LaurentPolynomial.T (-1 : ℤ) = -(soergelParam S) := by
        simp [soergelParam_def]
      have hcomm := Algebra.commutes (soergelParam S) (T M (soergelParam S) i)
      rw [hc, val_inv_unitT, Algebra.smul_def, map_neg, sub_mul, mul_sub, mul_sub, T_mul_self,
        Algebra.smul_def, hcomm]
      have hn := _root_.neg_mul
        ((algebraMap (LaurentPolynomial S) (SoergelHeckeAlgebra M S)) (soergelParam S))
        (T M (soergelParam S) i -
          (algebraMap (LaurentPolynomial S) (SoergelHeckeAlgebra M S)) (soergelParam S))
      rw [hn, mul_sub, hcomm]; abel_nf)
    (fun i i' ↦ by
      rw [prod_map_coe_unitT_inv, prod_map_coe_unitT_inv]; congr 2; apply Units.ext
      rw [prod_map_coe_unitT, prod_map_coe_unitT]
      simp only [braidWord, M.symmetric i' i, TauCeti.reverse_alternatingWord]
      by_cases hm : Even (M i i') <;> simp only [hm, ↓reduceIte]
      · simpa only [braidWord, M.symmetric i' i] using
          (prod_map_T_braidWord M (R := LaurentPolynomial S) (soergelParam S) i i').symm
      · simpa only [braidWord, M.symmetric i' i] using
          prod_map_T_braidWord M (R := LaurentPolynomial S) (soergelParam S) i i')

/-- The Kazhdan--Lusztig bar involution on `SoergelHeckeAlgebra M S`: the bar-semilinear involutive
ring homomorphism sending $v \mapsto v^{-1}$ and $T_i \mapsto T_i + (v - v^{-1}) \cdot 1$. -/
noncomputable def klHeckeBar : SoergelHeckeAlgebra M S →+* SoergelHeckeAlgebra M S :=
  (barInvGenAlgHom M S).toRingHom.comp (barInvertHom M S)

/-- Action of `klHeckeBar` on standard generators as unit inverses $(T_i)^{-1}$. -/
theorem klHeckeBar_T_eq_unitT_inv (i : B) :
    klHeckeBar M S (T M (soergelParam S) i) =
      (↑(unitT M (R := LaurentPolynomial S) (soergelParam S) i)⁻¹ : SoergelHeckeAlgebra M S) := by
  simp [klHeckeBar, barInvertHom, barInvGenAlgHom]

/-- Action of `klHeckeBar` on a standard generator:
$\overline{T_i} = T_i + (v - v^{-1}) \cdot 1$. -/
@[simp, grind =] theorem klHeckeBar_T (i : B) :
    klHeckeBar M S (T M (soergelParam S) i) = T M (soergelParam S) i +
      algebraMap (LaurentPolynomial S) _ (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) := by
  have hneg : -(soergelParam S) = LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := by
    rw [soergelParam_def, neg_sub]
  rw [klHeckeBar_T_eq_unitT_inv, val_inv_unitT, sub_eq_add_neg, ← map_neg, hneg]

/-- Action of `klHeckeBar` on scalars: $\overline{f \cdot 1} = \overline{f} \cdot 1$. -/
@[simp, grind =] theorem klHeckeBar_algebraMap (f : LaurentPolynomial S) :
    klHeckeBar M S (algebraMap (LaurentPolynomial S) (SoergelHeckeAlgebra M S) f) =
      algebraMap (LaurentPolynomial S) (SoergelHeckeAlgebra M S) (LaurentPolynomial.invert f) := by
  simp [klHeckeBar, barInvertHom, AlgHom.commutes]

/-- Bar-semilinearity: $\overline{f \cdot h} = \overline{f} \cdot \overline{h}$. -/
@[simp, grind =] theorem klHeckeBar_smul (f : LaurentPolynomial S) (h : SoergelHeckeAlgebra M S) :
    klHeckeBar M S (f • h) = LaurentPolynomial.invert f • klHeckeBar M S h := by
  rw [Algebra.smul_def, map_mul, klHeckeBar_algebraMap, ← Algebra.smul_def]

/-- `klHeckeBar` is an involution: $\overline{\overline{h}} = h$. -/
@[simp, grind =] theorem klHeckeBar_klHeckeBar (h : SoergelHeckeAlgebra M S) :
    klHeckeBar M S (klHeckeBar M S h) = h := by
  have hext : (klHeckeBar M S).comp (klHeckeBar M S) = RingHom.id (SoergelHeckeAlgebra M S) := by
    refine ringHom_ext (fun f ↦ by simp [LaurentPolynomial.involutive_invert f]) fun i ↦ ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, klHeckeBar_T, map_add,
      klHeckeBar_algebraMap, map_sub, LaurentPolynomial.invert_T]; abel_nf
  exact RingHom.congr_fun hext h

/-- Uniqueness characterization of `klHeckeBar M S` on scalars and generators `T_i`. -/
theorem eq_klHeckeBar_iff (F : SoergelHeckeAlgebra M S →+* SoergelHeckeAlgebra M S) :
    F = klHeckeBar M S ↔
      (∀ f : LaurentPolynomial S,
        F (algebraMap (LaurentPolynomial S) (SoergelHeckeAlgebra M S) f) =
          algebraMap (LaurentPolynomial S) (SoergelHeckeAlgebra M S)
            (LaurentPolynomial.invert f)) ∧
      (∀ i : B, F (T M (soergelParam S) i) = T M (soergelParam S) i +
        algebraMap (LaurentPolynomial S) _ (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))) :=
  ⟨fun h ↦ h ▸ ⟨klHeckeBar_algebraMap M S, klHeckeBar_T M S⟩,
   fun ⟨hf, hT⟩ ↦ ringHom_ext (fun f ↦ (hf f).trans (klHeckeBar_algebraMap M S f).symm)
     (fun i ↦ (hT i).trans (klHeckeBar_T M S i).symm)⟩

/-- `klHeckeBar M S` packaged as an involutive ring automorphism. -/
noncomputable def klHeckeBarRingEquiv : SoergelHeckeAlgebra M S ≃+* SoergelHeckeAlgebra M S :=
  RingEquiv.ofRingHom (klHeckeBar M S) (klHeckeBar M S)
    (RingHom.ext (klHeckeBar_klHeckeBar M S)) (RingHom.ext (klHeckeBar_klHeckeBar M S))

/-- Applying `klHeckeBarRingEquiv M S` agrees with `klHeckeBar M S`. -/
@[simp, grind =] theorem klHeckeBarRingEquiv_apply (h : SoergelHeckeAlgebra M S) :
    klHeckeBarRingEquiv M S h = klHeckeBar M S h := (rfl)

/-- `klHeckeBarRingEquiv M S` is its own inverse. -/
@[simp, grind =] theorem klHeckeBarRingEquiv_symm :
    (klHeckeBarRingEquiv M S).symm = klHeckeBarRingEquiv M S := (rfl)

/-- On Matsumoto basis elements, $\overline{T_w} = (T_{w^{-1}})^{-1}$. -/
@[simp, grind =] theorem klHeckeBar_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    klHeckeBar M S (Tw (soergelParam S) cs w) =
      (↑(unitTw (soergelParam S) cs w⁻¹)⁻¹ : SoergelHeckeAlgebra M S) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hcomp : ⇑(klHeckeBar M S) ∘ T M (soergelParam S) =
      fun j ↦ (↑(unitT M (R := LaurentPolynomial S) (soergelParam S) j)⁻¹ :
        SoergelHeckeAlgebra M S) := funext (klHeckeBar_T_eq_unitT_inv M S)
  rw [Tw_wordProd hω, map_list_prod, List.map_map, hcomp, prod_map_coe_unitT_inv]
  congr 2; apply Units.ext
  rw [prod_map_coe_unitT, coe_unitTw, ← cs.wordProd_reverse, Tw_wordProd hω.reverse]

/-- Every Kazhdan--Lusztig simple generator $\underline{H}_{s_i}$ is bar-invariant. -/
@[simp, grind =] theorem klHeckeBar_klSimpleElem (i : B) :
    klHeckeBar M S (klSimpleElem M S i) = klSimpleElem M S i := by
  simp only [klSimpleElem_def, map_add, klHeckeBar_T, klHeckeBar_algebraMap,
    LaurentPolynomial.invert_T, map_sub]; abel

/-- Every Bott--Samelson word element $\underline{H}_\omega$ is bar-invariant. -/
@[simp, grind =] theorem klHeckeBar_bottSamelsonElem (ω : List B) :
    klHeckeBar M S (bottSamelsonElem M S ω) = bottSamelsonElem M S ω := by
  induction ω with | nil => simp | cons _ _ ih => simp [ih]

/-! #### Functorial Base Change & Deodhar's Bott--Samelson Word Expansion -/

/-- Functorial ring homomorphism `SoergelHeckeAlgebra M S →+* SoergelHeckeAlgebra M S'` along
`φ : S →+* S'`. -/
noncomputable def soergelRingMap {S' : Type*} [CommRing S'] (φ : S →+* S') :
    SoergelHeckeAlgebra M S →+* SoergelHeckeAlgebra M S' :=
  ringMap M (mapRingHom_soergelParam S φ)

/-- Unfolding equation for `soergelRingMap M S φ` as `ringMap` along `mapRingHom_soergelParam`. -/
lemma soergelRingMap_def {S' : Type*} [CommRing S'] (φ : S →+* S') :
    soergelRingMap M S φ = ringMap M (mapRingHom_soergelParam S φ) := (rfl)

/-- Base change sends the standard generator $T_i$ to $T_i$. -/
@[simp, grind =] theorem soergelRingMap_T {S' : Type*} [CommRing S'] (φ : S →+* S') (i : B) :
    soergelRingMap M S φ (T M (soergelParam S) i) = T M (soergelParam S') i := ringMap_T M _ i

/-- Base change acts on Laurent polynomial scalars via `AddMonoidAlgebra.mapRingHom ℤ φ`. -/
@[simp, grind =] theorem soergelRingMap_algebraMap {S' : Type*} [CommRing S'] (φ : S →+* S')
    (f : LaurentPolynomial S) :
    soergelRingMap M S φ (algebraMap (LaurentPolynomial S) (SoergelHeckeAlgebra M S) f) =
      algebraMap (LaurentPolynomial S') (SoergelHeckeAlgebra M S')
        (AddMonoidAlgebra.mapRingHom ℤ φ f) := ringMap_algebraMap M _ f

/-- Base change sends each Matsumoto basis element $T_w$ to $T_w$. -/
@[simp, grind =] theorem soergelRingMap_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W)
    {S' : Type*} [CommRing S'] (φ : S →+* S') (w : W) :
    soergelRingMap M S φ (Tw (soergelParam S) cs w) = Tw (soergelParam S') cs w :=
  ringMap_Tw M cs _ w

/-- Base change sends each simple Kazhdan--Lusztig generator $\underline{H}_{s_i}$ to
$\underline{H}_{s_i}$. -/
@[simp, grind =] theorem soergelRingMap_klSimpleElem {S' : Type*} [CommRing S'] (φ : S →+* S')
    (i : B) : soergelRingMap M S φ (klSimpleElem M S i) = klSimpleElem M S' i := by
  rw [klSimpleElem_def, klSimpleElem_def, map_add, soergelRingMap_T, soergelRingMap_algebraMap,
    LaurentPolynomial.T, LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]

/-- Base change sends each Bott--Samelson element $\underline{H}_\omega$ to
$\underline{H}_\omega$. -/
@[simp, grind =] theorem soergelRingMap_bottSamelsonElem {S' : Type*} [CommRing S'] (φ : S →+* S')
    (ω : List B) : soergelRingMap M S φ (bottSamelsonElem M S ω) = bottSamelsonElem M S' ω := by
  induction ω with | nil => simp | cons _ _ ih => simp [ih]

/-- `soergelRingMap` commutes with `klHeckeBar`. -/
@[simp, grind =] theorem soergelRingMap_klHeckeBar {S' : Type*} [CommRing S'] (φ : S →+* S')
    (h : SoergelHeckeAlgebra M S) :
    soergelRingMap M S φ (klHeckeBar M S h) = klHeckeBar M S' (soergelRingMap M S φ h) := by
  have hext : (soergelRingMap M S φ).comp (klHeckeBar M S) =
      (klHeckeBar M S').comp (soergelRingMap M S φ) := by
    refine ringHom_ext (fun f ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.comp_apply, klHeckeBar_algebraMap, soergelRingMap_algebraMap]
      congr 1; ext d; simp
    · simp only [RingHom.comp_apply, klHeckeBar_T, map_add, soergelRingMap_T,
        soergelRingMap_algebraMap]; congr 2; ext d; simp
  exact RingHom.congr_fun hext h

/-- Coordinate recurrence for left multiplication by $\underline{H}_{s_i}$ in the Iwahori basis. -/
theorem basisTw_repr_klSimpleElem_mul {W : Type*} [Group W] (cs : CoxeterSystem M W) (i : B)
    (h : SoergelHeckeAlgebra M S) (x : W) :
    (basisTw (soergelParam S) cs).repr (klSimpleElem M S i * h) x =
      (basisTw (soergelParam S) cs).repr h (cs.simple i * x) +
        (if cs.IsLeftDescent x i then LaurentPolynomial.T (-1) else LaurentPolynomial.T 1) *
          (basisTw (soergelParam S) cs).repr h x := by
  rw [klSimpleElem_def, add_mul, map_add, add_apply, basisTw_repr_T_mul,
    ← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul]
  by_cases hx : cs.IsLeftDescent x i
  · simp only [hx, ↓reduceIte, soergelParam_def]; ring
  · simp only [hx, ↓reduceIte, zero_add]

/-- **Deodhar's Bott--Samelson Coordinate Formula**: the $T_x$-coordinate of
`bottSamelsonElem M S ω` in `basisTw` equals `cs.defectLaurentPoly S ω x`. -/
@[simp, grind =] theorem basisTw_repr_bottSamelsonElem {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (ω : List B) (x : W) :
    (basisTw (soergelParam S) cs).repr (bottSamelsonElem M S ω) x =
      cs.defectLaurentPoly S ω x := by
  classical
  induction ω generalizing x with
  | nil =>
    rw [bottSamelsonElem_nil, ← Tw_one (soergelParam S) cs, ← coe_basisTw, Module.Basis.repr_self,
      cs.defectLaurentPoly_nil]; by_cases hx : x = 1 <;> simp [hx]
  | cons i η ih =>
    rw [bottSamelsonElem_cons, basisTw_repr_klSimpleElem_mul, ih, ih, cs.defectLaurentPoly_cons]

/-- **Deodhar's Bott--Samelson Bruhat Expansion**:
$\underline{H}_\omega = \sum_{x \le \delta(\omega)} \Delta_{\omega, x}(v) \, T_x$. -/
theorem bottSamelsonElem_eq_sum_bruhatLE_demazureProd {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (ω : List B) : bottSamelsonElem M S ω =
      ∑ x ∈ cs.demazureBruhatFinset ω, cs.defectLaurentPoly S ω x • Tw (soergelParam S) cs x := by
  apply (basisTw (soergelParam S) cs).repr.injective; ext x : 1
  rw [basisTw_repr_bottSamelsonElem, map_sum, sum_apply]; classical
  by_cases hx : x ∈ cs.demazureBruhatFinset ω
  · symm; rw [Finset.sum_eq_single x]
    · simp [← coe_basisTw]
    · intro y _ hyx; simp [← coe_basisTw, Module.Basis.repr_self, Finsupp.single_eq_of_ne hyx.symm]
    · intro hnot; exact absurd hx hnot
  · symm; refine (Finset.sum_eq_zero fun y hy ↦ ?_).trans ?_
    · have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
      simp [← coe_basisTw, Module.Basis.repr_self, Finsupp.single_eq_of_ne hyx.symm]
    · exact (cs.defectLaurentPoly_eq_zero_of_not_bruhatLE_demazureProd S ω
        ((cs.mem_demazureBruhatFinset_iff ω x).not.mp hx)).symm

/-- Non-tautology witness for `klHeckeBar`: over any nontrivial commutative ring `S`, $v \cdot 1$
is not fixed by `klHeckeBar`, whereas every `bottSamelsonElem M S ω` is fixed. -/
theorem klHeckeBar_algebraMap_T_one_ne_self [Nontrivial S] :
    klHeckeBar M S (algebraMap (LaurentPolynomial S) _ (LaurentPolynomial.T 1)) ≠
      algebraMap (LaurentPolynomial S) _ (LaurentPolynomial.T 1) := by
  rw [klHeckeBar_algebraMap, LaurentPolynomial.invert_T]; intro h
  simpa using congrArg (fun f ↦ f.coeff 1)
    (algebraMap_injective M (LaurentPolynomial S) (soergelParam S) h)
end SoergelHecke

end CoxeterMatrix.HeckeAlgebra

end
