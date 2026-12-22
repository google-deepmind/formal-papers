module

public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic

import PaperLib.Computability.KolmogorovComplexity.UpperBound
import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import PaperLib.Computability.TuringDegree.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Medvedev and Muchnik Reducibility, Truth-Table Reductions, and WTT Complexity Bounds

This module develops Medvedev and Muchnik reducibilities on mass problems in Cantor space
`ℕ → Bool`, computable oracle use bounds, truth-table (`tt`) and weak truth-table (`wtt`) reductions
on `TauCeti.Oracle.Single.Code`, a compiler from computable prefix evaluators to truth-table
reductions, and prefix-free Kolmogorov complexity bounds for wtt-reducible sequences (including
zero-padded tail bounds).

## Main declarations

- `Computability.toSet`, `Computability.ofSet`, `Computability.boolOracle`,
  `Computability.IsTotalOn`, `Computability.evalTotalSeq`,
  `Computability.turingReducible_of_evalTotalSeq`,
  `Computability.exists_code_evalTotalSeq_eq_of_turingReducible`: bridge between `ℕ → Bool` and
  set oracles `Set.oracle`.
- `Computability.MuchnikReducible`, `Computability.MedvedevReducible`,
  `Computability.MedvedevReducible.trans`, `Computability.MedvedevReducible.muchnikReducible`,
  `Computability.exists_muchnikReducible_not_medvedevReducible`: Muchnik (`≤_w`) and Medvedev
  (`≤_s`) reducibilities and their separation.
- `Computability.HasUseBound`, `Computability.IsTruthTableReduction`,
  `Computability.TruthTableMedvedevReducible`, `Computability.IsWttReduction`,
  `Computability.WttReducible`, `Computability.WttReducible.turingReducible`,
  `Computability.exists_isWttReduction_not_isTruthTableReduction`,
  `Computability.exists_medvedevReducible_not_truthTableMedvedevReducible`: use bounds,
  truth-table and wtt reductions, and separation witnesses.
- `Computability.exists_truthTableReduction_of_computable_prefix`: compiler from computable prefix
  evaluators and computable use bounds to truth-table reductions.
- `Computability.prefixComplexity_prefixWord_evalTotalSeq_le_of_zero_pad`,
  `Computability.prefixComplexity_prefixWord_evalTotalSeq_le_two_log_of_zero_pad`,
  `Computability.prefixComplexity_prefixWord_evalTotalSeq_le`: wtt prefix-complexity bounds.
-/

@[expose] public section

namespace Computability

open Encodable TauCeti.Oracle.Single PaperLib.Oracle.Single

/-! ### Canonical bridge between Cantor space and set oracles -/

section CantorBridge

/-- The subset `{n : ℕ | X n = true}` of `ℕ` associated with `X : ℕ → Bool`. -/
def toSet (X : ℕ → Bool) : Set ℕ := {n : ℕ | X n = true}

/-- Definitional unfolding of `Computability.toSet`. -/
theorem toSet_def (X : ℕ → Bool) : toSet X = {n : ℕ | X n = true} := rfl

/-- Membership in `toSet X` holds iff `X n = true`. -/
@[simp, grind =] theorem mem_toSet {X : ℕ → Bool} {n : ℕ} : n ∈ toSet X ↔ X n = true := Iff.rfl

/-- `Computability.toSet` is injective on `ℕ → Bool`. -/
theorem toSet_injective : Function.Injective toSet := by
  intro X Y h; funext n; have hn := Set.ext_iff.mp h n; simp only [mem_toSet] at hn
  cases hX : X n <;> cases hY : Y n <;> simp_all

/-- Two sequences have equal `toSet` images iff they are equal. -/
@[simp, grind =] theorem toSet_inj {X Y : ℕ → Bool} : toSet X = toSet Y ↔ X = Y :=
  toSet_injective.eq_iff

/-- The characteristic binary sequence `ℕ → Bool` associated with `A : Set ℕ`. -/
noncomputable def ofSet (A : Set ℕ) : ℕ → Bool :=
  fun n ↦ @decide (n ∈ A) (Classical.propDecidable _)

/-- Definitional unfolding of `Computability.ofSet`. -/
theorem ofSet_def (A : Set ℕ) :
    ofSet A = fun n ↦ @decide (n ∈ A) (Classical.propDecidable _) := rfl

/-- `ofSet A n = true` holds iff `n ∈ A`. -/
@[simp, grind =] theorem ofSet_eq_true_iff {A : Set ℕ} {n : ℕ} : ofSet A n = true ↔ n ∈ A := by
  rw [ofSet_def]; exact (@decide_eq_true_eq (n ∈ A) (Classical.propDecidable _)).to_iff

/-- `ofSet A n = false` holds iff `n ∉ A`. -/
@[simp, grind =] theorem ofSet_eq_false_iff {A : Set ℕ} {n : ℕ} : ofSet A n = false ↔ n ∉ A := by
  rw [ofSet_def]; exact @decide_eq_false_iff_not (n ∈ A) (Classical.propDecidable _)

/-- Converting `ofSet A` back to a set via `toSet` recovers `A`. -/
@[simp, grind =] theorem toSet_ofSet (A : Set ℕ) : toSet (ofSet A) = A := by ext n; simp

/-- Converting `toSet X` back to a sequence via `ofSet` recovers `X`. -/
@[simp, grind =] theorem ofSet_toSet (X : ℕ → Bool) : ofSet (toSet X) = X := by
  funext n; cases h : X n <;> simp [h]

/-- `Computability.ofSet` is injective on `Set ℕ`. -/
theorem ofSet_injective : Function.Injective ofSet := fun _ _ h ↦ by simpa using congrArg toSet h

/-- Two subsets of `ℕ` have equal `ofSet` sequences iff they are equal. -/
@[simp, grind =] theorem ofSet_inj {A B : Set ℕ} : ofSet A = ofSet B ↔ A = B :=
  ofSet_injective.eq_iff

/-- The partial characteristic oracle `ℕ →. ℕ` induced by `X : ℕ → Bool`, returning `1` when
`X n = true` and `0` when `X n = false`. -/
def boolOracle (X : ℕ → Bool) : ℕ →. ℕ := fun n ↦ Part.some (if X n then 1 else 0)

/-- Definitional unfolding of `Computability.boolOracle`. -/
theorem boolOracle_def (X : ℕ → Bool) :
    boolOracle X = fun n ↦ Part.some (if X n then 1 else 0) := rfl

/-- Evaluating `boolOracle X` at `n` produces `Part.some (if X n then 1 else 0)`. -/
@[simp, grind =] theorem boolOracle_apply (X : ℕ → Bool) (n : ℕ) :
    boolOracle X n = Part.some (if X n then 1 else 0) := rfl

/-- The binary oracle `boolOracle X` coincides with the set oracle `(toSet X).oracle`. -/
theorem boolOracle_eq_toSet_oracle (X : ℕ → Bool) : boolOracle X = (toSet X).oracle := by
  funext n; rw [boolOracle_apply, Set.oracle_apply]; cases h : X n <;> simp [h]

private theorem partAnswers_boolOracle (X : ℕ → Bool) :
    Code.partAnswers (boolOracle X) = fun n ↦ some (if X n then 1 else 0) := by
  funext n; rw [boolOracle_eq_toSet_oracle, Code.partAnswers_oracle, Code.setAnswers_apply]
  cases h : X n <;> simp [h]

/-- Program `c` is total on `X : ℕ → Bool` (`IsTotalOn c X`) if `Code.eval (boolOracle X) c n`
converges for every `n : ℕ`. -/
def IsTotalOn (c : Code) (X : ℕ → Bool) : Prop := ∀ n : ℕ, (Code.eval (boolOracle X) c n).Dom

/-- Definitional unfolding of `Computability.IsTotalOn`. -/
theorem isTotalOn_def (c : Code) (X : ℕ → Bool) :
    IsTotalOn c X = ∀ n : ℕ, (Code.eval (boolOracle X) c n).Dom := rfl

/-- Logical characterization of `Computability.IsTotalOn`. -/
@[simp, grind =] theorem isTotalOn_iff {c : Code} {X : ℕ → Bool} :
    IsTotalOn c X ↔ ∀ n : ℕ, (Code.eval (boolOracle X) c n).Dom := Iff.rfl

/-- Total binary sequence `ℕ → Bool` obtained by thresholding outputs of `c` on `boolOracle X`
at `0` (`true` for nonzero outputs, `false` for `0`). -/
noncomputable def evalTotalSeq (c : Code) (X : ℕ → Bool) (h : IsTotalOn c X) : ℕ → Bool :=
  fun n ↦ decide (((Code.eval (boolOracle X) c n).get (h n)) ≠ 0)

/-- Definitional unfolding of `Computability.evalTotalSeq`. -/
theorem evalTotalSeq_def (c : Code) (X : ℕ → Bool) (h : IsTotalOn c X) :
    evalTotalSeq c X h = fun n ↦ decide (((Code.eval (boolOracle X) c n).get (h n)) ≠ 0) := rfl

/-- `evalTotalSeq c X h n = true` iff the output of `c` on `boolOracle X` at `n` is nonzero. -/
@[simp, grind =] theorem evalTotalSeq_eq_true_iff
    {c : Code} {X : ℕ → Bool} {h : IsTotalOn c X} {n : ℕ} :
    evalTotalSeq c X h n = true ↔ (Code.eval (boolOracle X) c n).get (h n) ≠ 0 := by
  rw [evalTotalSeq_def]; simp

/-- `evalTotalSeq c X h n = false` iff the output of `c` on `boolOracle X` at `n` is `0`. -/
@[simp, grind =] theorem evalTotalSeq_eq_false_iff
    {c : Code} {X : ℕ → Bool} {h : IsTotalOn c X} {n : ℕ} :
    evalTotalSeq c X h n = false ↔ (Code.eval (boolOracle X) c n).get (h n) = 0 := by
  rw [evalTotalSeq_def]; simp

/-- Whenever `c` is total on `X`, `evalTotalSeq c X h` is Turing reducible to `X`. -/
theorem turingReducible_of_evalTotalSeq {c : Code} {X : ℕ → Bool} (h : IsTotalOn c X) :
    TuringReducible (toSet (evalTotalSeq c X h)).oracle (toSet X).oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator, ← boolOracle_eq_toSet_oracle]
  have hget : ComputableIn {boolOracle X} fun n ↦ (Code.eval (boolOracle X) c n).get (h n) :=
    RecursiveIn.iff_nat.2 ((Code.recursiveIn_eval (boolOracle X) c).of_eq fun n ↦ by simp)
  have hbool : Primrec fun y : ℕ ↦ if y = 0 then (0 : ℕ) else 1 :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0) (Primrec.const 1)
  refine (hbool.computableIn.comp hget).of_eq fun n ↦ ?_
  by_cases hn : (Code.eval (boolOracle X) c n).get (h n) = 0 <;> simp [hn]

/-- If `(toSet Y).oracle` is Turing reducible to `(toSet X).oracle`, then some single-oracle
program total on `X` produces `Y` as `evalTotalSeq c X h`. -/
theorem exists_code_evalTotalSeq_eq_of_turingReducible {Y X : ℕ → Bool}
    (hYX : TuringReducible (toSet Y).oracle (toSet X).oracle) :
    ∃ (c : Code) (h : IsTotalOn c X), evalTotalSeq c X h = Y := by
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hYX
  rw [← boolOracle_eq_toSet_oracle, ← boolOracle_eq_toSet_oracle] at hc
  have htot : IsTotalOn c X := fun n ↦ by
    have hn := congrFun hc n; rw [hn, boolOracle_apply]; exact trivial
  refine ⟨c, htot, funext fun n ↦ ?_⟩
  have hval : (Code.eval (boolOracle X) c n).get (htot n) = if Y n then 1 else 0 := by
    have hn := congrFun hc n; rw [boolOracle_apply] at hn
    exact Part.get_eq_of_mem (hn ▸ Part.mem_some _) (htot n)
  cases hY : Y n <;> simp [hval, hY]

end CantorBridge

/-! ### Private helper lemmas for code evaluation and normalization -/

section CodeHelpers

private def ofPartrecCode : Nat.Partrec.Code → Code
  | .zero => Code.zero | .succ => Code.succ | .left => Code.left | .right => Code.right
  | .pair cf cg => Code.pair (ofPartrecCode cf) (ofPartrecCode cg)
  | .comp cf cg => Code.comp (ofPartrecCode cf) (ofPartrecCode cg)
  | .prec cf cg => Code.prec (ofPartrecCode cf) (ofPartrecCode cg)
  | .rfind' cf => Code.rfind' (ofPartrecCode cf)

private theorem ofPartrecCode_isQueryFree (p : Nat.Partrec.Code) :
    Code.IsQueryFree (ofPartrecCode p) := by induction p <;> simp [ofPartrecCode, *]

private theorem toPartrecCode?_ofPartrecCode (p : Nat.Partrec.Code) :
    Code.toPartrecCode? (ofPartrecCode p) = some p := by induction p <;> simp [ofPartrecCode, *]

private theorem exists_queryFree_code_of_computable {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, Code.IsQueryFree c ∧
      ∀ (O : ℕ →. ℕ) (n : ℕ), Code.evalHalt O c n = Part.some ⟨g n, 0⟩ := by
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1 hg.partrec
  refine ⟨ofPartrecCode p, ofPartrecCode_isQueryFree p, fun O n ↦ ?_⟩
  have hpe : p.eval n = Part.some (g n) := by simpa using congrFun hp n
  have heq : Code.eval O (ofPartrecCode p) = p.eval :=
    Code.eval_eq_of_toPartrecCode?_eq_some (toPartrecCode?_ofPartrecCode p) O
  obtain ⟨d, hd⟩ := Part.dom_iff_mem.1 (Code.dom_evalHalt_iff.2 (by rw [heq, hpe]; trivial))
  obtain ⟨k, hk⟩ := Code.mem_evalHalt_iff.1 hd
  have huse : d.use = 0 := (ofPartrecCode_isQueryFree p).use_eq_zero_of_evaln hk
  have hout : d.output = g n := by
    have ho := Code.output_mem_eval hd; rw [heq, hpe, Part.mem_some_iff] at ho; exact ho
  rw [Part.eq_some_iff]; exact (show d = ⟨g n, 0⟩ by ext <;> assumption) ▸ hd

private theorem exists_normBoolCode :
    ∃ c : Code, Code.IsQueryFree c ∧
      ∀ (O : ℕ →. ℕ) (n : ℕ), Code.evalHalt O c n = Part.some ⟨if n ≠ 0 then 1 else 0, 0⟩ :=
  exists_queryFree_code_of_computable
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)).not
      (Primrec.const 1) (Primrec.const 0)).to_comp

private noncomputable def normBoolCode : Code := exists_normBoolCode.choose

private theorem eval_normBoolCode (O : ℕ →. ℕ) (n : ℕ) :
    Code.eval O normBoolCode n = Part.some (if n ≠ 0 then 1 else 0) := by
  dsimp only [normBoolCode]
  rw [← Code.map_output_evalHalt, exists_normBoolCode.choose_spec.2 O n]; simp

private theorem evalHalt_prec_zero (O : ℕ →. ℕ) (cf cg : Code) (a : ℕ) :
    Code.evalHalt O (Code.prec cf cg) (Nat.pair a 0) = Code.evalHalt O cf a := by
  ext d; simp only [Code.mem_evalHalt_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨max k (Nat.pair a 0) + 1,
    Code.evaln_succ_prec_zero_eq_some.2 ⟨le_max_right _ _,
      Code.evaln_mono (Nat.le_succ_of_le (le_max_left _ _)) hk⟩⟩⟩
  cases k with
  | zero => simp at hk
  | succ k => exact ⟨k + 1, (Code.evaln_succ_prec_zero_eq_some.1 hk).2⟩

private theorem evalHalt_prec_succ_of_eq_some {O : ℕ →. ℕ} {cf cg : Code} {a m : ℕ}
    {di d' : Code.Halt}
    (hdi : Code.evalHalt O (Code.prec cf cg) (Nat.pair a m) = Part.some di)
    (hd' : Code.evalHalt O cg (Nat.pair a (Nat.pair m di.output)) = Part.some d') :
    Code.evalHalt O (Code.prec cf cg) (Nat.pair a (m + 1)) =
      Part.some ⟨d'.output, max di.use d'.use⟩ := by
  rw [Part.eq_some_iff, Code.mem_evalHalt_iff] at hdi hd' ⊢
  obtain ⟨k₁, hk₁⟩ := hdi; obtain ⟨k₂, hk₂⟩ := hd'
  exact ⟨max (max k₁ k₂) (Nat.pair a (m + 1)) + 1, Code.evaln_succ_prec_succ_eq_some.2
    ⟨le_max_right _ _, di, d', Code.evaln_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hk₁,
      Code.evaln_mono (Nat.le_succ_of_le (le_trans (le_max_right _ _) (le_max_left _ _))) hk₂, rfl⟩⟩

private theorem eval_comp_normBoolCode_eq_boolOracle {c : Code} {X : ℕ → Bool} (h : IsTotalOn c X) :
    Code.eval (boolOracle X) (Code.comp normBoolCode c) = boolOracle (evalTotalSeq c X h) := by
  funext n; rw [Code.eval_comp, Part.eq_some_iff.2 (Part.get_mem (h n))]
  change (Part.some _).bind (fun y ↦ Code.eval (boolOracle X) normBoolCode y) = _
  rw [Part.bind_some, eval_normBoolCode, boolOracle_apply]
  by_cases hn : (Code.eval (boolOracle X) c n).get (h n) = 0 <;> simp [hn]

private theorem not_computable_ofSet_jump_empty : ¬ Computable (ofSet (∅ : Set ℕ).jump) := by
  classical
  intro hc
  exact Set.not_computablePred_jump_empty ((Computable.computablePred hc).of_eq fun n ↦ by simp)

end CodeHelpers

/-! ### Muchnik and Medvedev reducibility on mass problems -/

section MassProblems

/-- **Muchnik reducibility (`≤_w`)** on mass problems `P Q : Set (ℕ → Bool)`: every `X ∈ Q`
Turing-computes some `Y ∈ P`. -/
def MuchnikReducible (P Q : Set (ℕ → Bool)) : Prop :=
  ∀ X ∈ Q, ∃ Y ∈ P, TuringReducible (toSet Y).oracle (toSet X).oracle

/-- Definitional unfolding of `Computability.MuchnikReducible`. -/
theorem muchnikReducible_def (P Q : Set (ℕ → Bool)) : MuchnikReducible P Q =
    ∀ X ∈ Q, ∃ Y ∈ P, TuringReducible (toSet Y).oracle (toSet X).oracle := rfl

/-- Logical characterization of `Computability.MuchnikReducible`. -/
@[simp, grind =] theorem muchnikReducible_iff {P Q : Set (ℕ → Bool)} : MuchnikReducible P Q ↔
    ∀ X ∈ Q, ∃ Y ∈ P, TuringReducible (toSet Y).oracle (toSet X).oracle := Iff.rfl

/-- Muchnik reducibility is reflexive on mass problems. -/
@[refl] theorem MuchnikReducible.refl (P : Set (ℕ → Bool)) : MuchnikReducible P P :=
  fun X hX ↦ ⟨X, hX, TuringReducible.refl _⟩

/-- Muchnik reducibility is transitive on mass problems. -/
theorem MuchnikReducible.trans {P Q R : Set (ℕ → Bool)}
    (h₁ : MuchnikReducible P Q) (h₂ : MuchnikReducible Q R) : MuchnikReducible P R := by
  intro X hX; obtain ⟨Y, hY, hYX⟩ := h₂ X hX; obtain ⟨Z, hZ, hZY⟩ := h₁ Y hY
  exact ⟨Z, hZ, hZY.trans hYX⟩

/-- Inclusion of mass problems reverses Muchnik reducibility: `Q ⊆ P → MuchnikReducible P Q`. -/
theorem MuchnikReducible.of_subset {P Q : Set (ℕ → Bool)} (h : Q ⊆ P) : MuchnikReducible P Q :=
  fun X hX ↦ ⟨X, h hX, TuringReducible.refl _⟩

/-- **Medvedev reducibility (`≤_s`)** on mass problems `P Q : Set (ℕ → Bool)`: a single
single-oracle program `c` uniformly maps every `X ∈ Q` to `evalTotalSeq c X h ∈ P`. -/
def MedvedevReducible (P Q : Set (ℕ → Bool)) : Prop :=
  ∃ c : Code, ∀ X ∈ Q, ∃ h : IsTotalOn c X, evalTotalSeq c X h ∈ P

/-- Definitional unfolding of `Computability.MedvedevReducible`. -/
theorem medvedevReducible_def (P Q : Set (ℕ → Bool)) : MedvedevReducible P Q =
    ∃ c : Code, ∀ X ∈ Q, ∃ h : IsTotalOn c X, evalTotalSeq c X h ∈ P := rfl

/-- Logical characterization of `Computability.MedvedevReducible`. -/
@[simp, grind =] theorem medvedevReducible_iff {P Q : Set (ℕ → Bool)} : MedvedevReducible P Q ↔
    ∃ c : Code, ∀ X ∈ Q, ∃ h : IsTotalOn c X, evalTotalSeq c X h ∈ P := Iff.rfl

private theorem isTotalOn_oracle (X : ℕ → Bool) : IsTotalOn Code.oracle X := fun n ↦ by
  rw [Code.eval_oracle, boolOracle_apply]; exact trivial

private theorem evalTotalSeq_oracle (X : ℕ → Bool) :
    evalTotalSeq Code.oracle X (isTotalOn_oracle X) = X := by
  funext n; cases hX : X n <;> simp [hX]

/-- Medvedev reducibility is reflexive on mass problems. -/
@[refl] theorem MedvedevReducible.refl (P : Set (ℕ → Bool)) : MedvedevReducible P P :=
  ⟨Code.oracle, fun X hX ↦ ⟨isTotalOn_oracle X, by simpa [evalTotalSeq_oracle] using hX⟩⟩

/-- Medvedev reducibility is transitive on mass problems, witnessed via `Code.substOracle`. -/
theorem MedvedevReducible.trans {P Q R : Set (ℕ → Bool)}
    (h₁ : MedvedevReducible P Q) (h₂ : MedvedevReducible Q R) : MedvedevReducible P R := by
  obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂; let d : Code := Code.comp normBoolCode c₂
  refine ⟨Code.substOracle c₁ d, fun X hX ↦ ?_⟩
  obtain ⟨hX₂, hY⟩ := hc₂ X hX; obtain ⟨hY₁, hZ⟩ := hc₁ (evalTotalSeq c₂ X hX₂) hY
  have heval : Code.eval (boolOracle X) (Code.substOracle c₁ d) =
      Code.eval (boolOracle (evalTotalSeq c₂ X hX₂)) c₁ := by
    rw [Code.eval_substOracle, eval_comp_normBoolCode_eq_boolOracle hX₂]
  have htot : IsTotalOn (Code.substOracle c₁ d) X := fun n ↦ by rw [heval]; exact hY₁ n
  have hseq : evalTotalSeq (Code.substOracle c₁ d) X htot =
      evalTotalSeq c₁ (evalTotalSeq c₂ X hX₂) hY₁ := by
    funext n
    have hv : (Code.eval (boolOracle X) (Code.substOracle c₁ d) n).get (htot n) ∈
        Code.eval (boolOracle (evalTotalSeq c₂ X hX₂)) c₁ n :=
      congrFun heval n ▸ Part.get_mem (htot n)
    simp only [evalTotalSeq_def, (Part.get_eq_of_mem hv (hY₁ n)).symm]
  exact ⟨htot, hseq ▸ hZ⟩

/-- Inclusion of mass problems reverses Medvedev reducibility: `Q ⊆ P → MedvedevReducible P Q`. -/
theorem MedvedevReducible.of_subset {P Q : Set (ℕ → Bool)} (h : Q ⊆ P) : MedvedevReducible P Q :=
  ⟨Code.oracle, fun X hX ↦ ⟨isTotalOn_oracle X, by simpa [evalTotalSeq_oracle] using h hX⟩⟩

/-- Every Medvedev reduction induces a Muchnik reduction. -/
theorem MedvedevReducible.muchnikReducible {P Q : Set (ℕ → Bool)}
    (h : MedvedevReducible P Q) : MuchnikReducible P Q := by
  obtain ⟨c, hc⟩ := h; intro X hX; obtain ⟨hXtot, hmem⟩ := hc X hX
  exact ⟨evalTotalSeq c X hXtot, hmem, turingReducible_of_evalTotalSeq hXtot⟩

/-- Non-vacuity witness: there exist distinct mass problems `P` and `Q` with
`MedvedevReducible P Q`, witnessed by bitwise complementation. -/
theorem exists_medvedevReducible : ∃ P Q : Set (ℕ → Bool), P ≠ Q ∧ MedvedevReducible P Q := by
  let K₀ : ℕ → Bool := ofSet (∅ : Set ℕ).jump; let K₀c : ℕ → Bool := fun n ↦ !K₀ n
  have hne : K₀ ≠ K₀c := fun h ↦ by
    have h0 := congrFun h 0; cases hK : K₀ 0 <;> simp [K₀c, hK] at h0
  refine ⟨{K₀c}, {K₀}, fun h ↦ hne (Set.singleton_eq_singleton_iff.1 h).symm, ?_⟩
  obtain ⟨cnot, _, hcnot⟩ := exists_queryFree_code_of_computable
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp
  refine ⟨Code.comp cnot Code.oracle, fun X hX ↦ ?_⟩; rcases Set.mem_singleton_iff.1 hX with rfl
  have hev (n : ℕ) : Code.eval (boolOracle K₀) (Code.comp cnot Code.oracle) n =
      Part.some (1 - (if K₀ n then 1 else 0)) := by
    rw [Code.eval_comp, Code.eval_oracle, boolOracle_apply]
    change (Part.some _).bind (fun y ↦ Code.eval (boolOracle K₀) cnot y) = _
    rw [Part.bind_some, ← Code.map_output_evalHalt, hcnot]; simp
  have htot : IsTotalOn (Code.comp cnot Code.oracle) K₀ := fun n ↦ by rw [hev n]; trivial
  refine ⟨htot, Set.mem_singleton_iff.2 (funext fun n ↦ ?_)⟩
  have hval := Part.get_eq_of_mem (hev n ▸ Part.mem_some _) (htot n)
  simp only [evalTotalSeq_def, hval]; cases hKn : K₀ n <;> simp [K₀c, hKn]

/-- Negative witness: there exist nonempty mass problems `P` and `Q` with
`¬ MuchnikReducible P Q` (and hence `¬ MedvedevReducible P Q`). -/
theorem exists_not_muchnikReducible :
    ∃ P Q : Set (ℕ → Bool), P.Nonempty ∧ Q.Nonempty ∧ ¬ MuchnikReducible P Q := by
  let K₀ : ℕ → Bool := ofSet (∅ : Set ℕ).jump; let Z : ℕ → Bool := fun _ ↦ false
  refine ⟨{K₀}, {Z}, Set.singleton_nonempty K₀, Set.singleton_nonempty Z, fun h ↦ ?_⟩
  obtain ⟨Y, hY, hred⟩ := h Z (Set.mem_singleton Z); rcases Set.mem_singleton_iff.1 hY with rfl
  have hZ : toSet Z = ∅ := by ext n; simp [Z]
  rw [toSet_ofSet, hZ, Set.turingReducible_empty_iff] at hred
  exact Set.not_computablePred_jump_empty hred

private def evalFinCode (c : Code) (n m : ℕ) : Option Code.Halt :=
  let p := (decode (α := ℕ × List Bool) m).getD (0, [])
  if p.1 ≤ p.2.length then
    Code.evaln (fun z ↦ p.2[z]?.map fun b ↦ if b then 1 else 0) p.1 c n
  else none

private theorem primrec₂_evalFinCode (c : Code) : Primrec₂ (evalFinCode c) := by
  have hdec : Primrec fun m : ℕ ↦ (decode (α := ℕ × List Bool) m).getD (0, []) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const (0, []))
  have hσ : Primrec₂ fun (τ : List Bool) (z : ℕ) ↦ τ[z]?.map fun b ↦ if b then 1 else 0 :=
    .mk <| Primrec.option_map (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)).to₂
  have hevaln : Primrec fun q : (ℕ × List Bool) × ℕ ↦
      Code.evaln (fun z ↦ q.1.2[z]?.map fun b ↦ if b then 1 else 0) q.1.1 c q.2 :=
    (Code.primrec_evaln hσ).comp <| (Primrec.snd.comp Primrec.fst).pair <|
      (Primrec.fst.comp Primrec.fst).pair <| (Primrec.const c).pair Primrec.snd
  refine .mk <| Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp (hdec.comp Primrec.snd))
      (Primrec.list_length.comp (Primrec.snd.comp (hdec.comp Primrec.snd))))
    (hevaln.comp ((hdec.comp Primrec.snd).pair Primrec.fst)) (Primrec.const none)

private theorem primrec₂_evalFinCode_output (c : Code) :
    Primrec₂ fun n m : ℕ ↦ ((evalFinCode c n m).map Code.Halt.output).getD 0 :=
  Primrec.option_getD.comp
    (Primrec.option_map (primrec₂_evalFinCode c) (Code.Halt.primrec_output.comp Primrec.snd).to₂)
    (Primrec.const 0)

/-- **Separation of Muchnik and Medvedev reducibility**: there exist nonempty mass problems `P`
and `Q` such that `MuchnikReducible P Q` holds while `MedvedevReducible P Q` fails, witnessed by
`{ofSet (∅ : Set ℕ).jump}` and all finite-prefix prepends `{PiNat.prependWord σ K₀ | σ}`. -/
theorem exists_muchnikReducible_not_medvedevReducible :
    ∃ P Q : Set (ℕ → Bool), P.Nonempty ∧ Q.Nonempty ∧
      MuchnikReducible P Q ∧ ¬ MedvedevReducible P Q := by
  let K₀ : ℕ → Bool := ofSet (∅ : Set ℕ).jump
  let P : Set (ℕ → Bool) := {K₀}
  let Q : Set (ℕ → Bool) := {X : ℕ → Bool | ∃ σ : List Bool, X = PiNat.prependWord σ K₀}
  refine ⟨P, Q, Set.singleton_nonempty K₀, ⟨K₀, [], (PiNat.prependWord_nil K₀).symm⟩, ?_, ?_⟩
  · rintro X ⟨σ, rfl⟩
    refine ⟨K₀, Set.mem_singleton K₀, ManyOneReducible.turingReducible_oracle
      ⟨fun n ↦ σ.length + n, (Primrec.nat_add.comp (Primrec.const σ.length) Primrec.id).to_comp,
        fun n ↦ by simp [PiNat.prependWord_apply_length_add]⟩⟩
  · rintro ⟨c, hc⟩
    have hpred : ComputablePred fun p : ℕ × ℕ ↦ (evalFinCode c p.1 p.2).isSome = true :=
      (Primrec.eq.comp (Primrec.option_isSome.comp (primrec₂_evalFinCode c))
        (Primrec.const true)).computablePred
    have hex : ∀ n : ℕ, ∃ m : ℕ, (evalFinCode c n m).isSome = true := fun n ↦ by
      obtain ⟨hnil, -⟩ := hc K₀ ⟨[], (PiNat.prependWord_nil K₀).symm⟩
      have hdom : (Code.evalHalt (boolOracle K₀) c n).Dom := Code.dom_evalHalt_iff.2 (hnil n)
      let d₀ := (Code.evalHalt (boolOracle K₀) c n).get hdom
      obtain ⟨k₀, hk₀⟩ := Code.mem_evalHalt_iff.1 (Part.get_mem hdom)
      rw [partAnswers_boolOracle] at hk₀
      let τ : List Bool := prefixWord K₀ k₀
      have hσ_eq : Set.EqOn (fun z ↦ some (if K₀ z then 1 else 0))
          (fun z ↦ τ[z]?.map fun b ↦ if b then 1 else 0) (Set.Iio d₀.use) := fun z hz ↦ by
        have hzτ : z < τ.length := by
          simpa [τ] using (Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hk₀)
        dsimp only; rw [List.getElem?_eq_getElem hzτ, getElem_prefixWord, Option.map_some]
      refine ⟨encode (k₀, τ), ?_⟩
      rw [evalFinCode, encodek]; simp [τ, Code.evaln_eq_some_of_eqOn hk₀ hσ_eq]
    have hcomp_out : Computable fun n : ℕ ↦
        decide ((((evalFinCode c n (Nat.find (hex n))).map Code.Halt.output).getD 0) ≠ 0) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide.to_comp.comp <|
        (primrec₂_evalFinCode_output c).to_comp.comp Computable.id (Computable.find hpred hex)
    refine not_computable_ofSet_jump_empty (hcomp_out.of_eq fun n ↦ ?_)
    obtain ⟨d, hd_orig⟩ := Option.isSome_iff_exists.1 (Nat.find_spec (hex n))
    let p := (decode (α := ℕ × List Bool) (Nat.find (hex n))).getD (0, [])
    have hd : Code.evaln (fun z ↦ p.2[z]?.map fun b ↦ if b then 1 else 0) p.1 c n = some d ∧
        p.1 ≤ p.2.length := by
      have htmp := hd_orig
      change (if p.1 ≤ p.2.length then
        Code.evaln (fun z ↦ p.2[z]?.map fun b ↦ if b then 1 else 0) p.1 c n else none) = some d
        at htmp
      split_ifs at htmp with hle; exact ⟨htmp, hle⟩
    have hsound : d.output ∈ Code.eval (boolOracle (PiNat.prependWord p.2 K₀)) c n := by
      refine Code.evaln_sound hd.1 fun z hz y hy ↦ ?_
      have hzlen : z < p.2.length := hz.trans_le ((Code.evaln_use_le hd.1).trans hd.2)
      simp only [List.getElem?_eq_getElem hzlen, Option.map_some, Option.some.injEq] at hy
      rw [boolOracle_apply, PiNat.prependWord_apply_of_lt hzlen, hy]; exact Part.mem_some _
    obtain ⟨hτtot, hτeq⟩ := hc (PiNat.prependWord p.2 K₀) ⟨p.2, rfl⟩
    rw [Set.mem_singleton_iff] at hτeq
    have hKn : K₀ n = evalTotalSeq c (PiNat.prependWord p.2 K₀) hτtot n := by rw [hτeq]
    have hget := Part.get_eq_of_mem hsound (hτtot n)
    change decide (((evalFinCode c n (Nat.find (hex n))).map Code.Halt.output).getD 0 ≠ 0) = K₀ n
    simp only [hd_orig, hKn, evalTotalSeq_def, hget]; rfl

end MassProblems

/-! ### Use bounds, truth-table reductions, and weak truth-table reductions -/

section UseBoundsAndStrongReducibilities

/-- Program `c` has computable oracle use bound `φ : ℕ → ℕ` (`HasUseBound c φ`) if `φ` is
computable and every `u ∈ Code.evalUse (boolOracle X) c n` satisfies `u ≤ φ n`. -/
def HasUseBound (c : Code) (φ : ℕ → ℕ) : Prop :=
  Computable φ ∧ ∀ (X : ℕ → Bool) (n u : ℕ), u ∈ Code.evalUse (boolOracle X) c n → u ≤ φ n

/-- Definitional unfolding of `Computability.HasUseBound`. -/
theorem hasUseBound_def (c : Code) (φ : ℕ → ℕ) : HasUseBound c φ = (Computable φ ∧
    ∀ (X : ℕ → Bool) (n u : ℕ), u ∈ Code.evalUse (boolOracle X) c n → u ≤ φ n) := rfl

/-- Logical characterization of `Computability.HasUseBound`. -/
@[simp, grind =] theorem hasUseBound_iff {c : Code} {φ : ℕ → ℕ} : HasUseBound c φ ↔
    Computable φ ∧ ∀ (X : ℕ → Bool) (n u : ℕ), u ∈ Code.evalUse (boolOracle X) c n → u ≤ φ n :=
  Iff.rfl

/-- Extracting computability of `φ` from `HasUseBound c φ`. -/
theorem HasUseBound.computable {c : Code} {φ : ℕ → ℕ} (h : HasUseBound c φ) : Computable φ := h.1

/-- Extracting the pointwise use inequality from `HasUseBound c φ`. -/
theorem HasUseBound.le {c : Code} {φ : ℕ → ℕ} (h : HasUseBound c φ) (X : ℕ → Bool) (n u : ℕ)
    (hu : u ∈ Code.evalUse (boolOracle X) c n) : u ≤ φ n := h.2 X n u hu

/-- A program `c` is a **truth-table reduction** with use bound `φ` (`IsTruthTableReduction c φ`)
if `HasUseBound c φ` holds and `c` is total on every `X : ℕ → Bool`. -/
def IsTruthTableReduction (c : Code) (φ : ℕ → ℕ) : Prop :=
  HasUseBound c φ ∧ ∀ X : ℕ → Bool, IsTotalOn c X

/-- Definitional unfolding of `Computability.IsTruthTableReduction`. -/
theorem isTruthTableReduction_def (c : Code) (φ : ℕ → ℕ) :
    IsTruthTableReduction c φ = (HasUseBound c φ ∧ ∀ X : ℕ → Bool, IsTotalOn c X) := rfl

/-- Logical characterization of `Computability.IsTruthTableReduction`. -/
@[simp, grind =] theorem isTruthTableReduction_iff {c : Code} {φ : ℕ → ℕ} :
    IsTruthTableReduction c φ ↔ HasUseBound c φ ∧ ∀ X : ℕ → Bool, IsTotalOn c X := Iff.rfl

/-- Every truth-table reduction satisfies `HasUseBound c φ`. -/
theorem IsTruthTableReduction.hasUseBound {c : Code} {φ : ℕ → ℕ}
    (h : IsTruthTableReduction c φ) : HasUseBound c φ := h.1

/-- Every truth-table reduction is total on every `X : ℕ → Bool`. -/
theorem IsTruthTableReduction.isTotalOn {c : Code} {φ : ℕ → ℕ}
    (h : IsTruthTableReduction c φ) (X : ℕ → Bool) : IsTotalOn c X := h.2 X

/-- **Truth-table Medvedev reducibility (`≤_tt,s`)** on mass problems: `P` reduces to `Q` via a
single truth-table reduction `(c, φ)`. -/
def TruthTableMedvedevReducible (P Q : Set (ℕ → Bool)) : Prop :=
  ∃ (c : Code) (φ : ℕ → ℕ),
    IsTruthTableReduction c φ ∧ ∀ X ∈ Q, ∃ h : IsTotalOn c X, evalTotalSeq c X h ∈ P

/-- Definitional unfolding of `Computability.TruthTableMedvedevReducible`. -/
theorem truthTableMedvedevReducible_def (P Q : Set (ℕ → Bool)) :
    TruthTableMedvedevReducible P Q = ∃ (c : Code) (φ : ℕ → ℕ),
      IsTruthTableReduction c φ ∧ ∀ X ∈ Q, ∃ h : IsTotalOn c X, evalTotalSeq c X h ∈ P := rfl

/-- Logical characterization of `Computability.TruthTableMedvedevReducible`. -/
@[simp, grind =] theorem truthTableMedvedevReducible_iff {P Q : Set (ℕ → Bool)} :
    TruthTableMedvedevReducible P Q ↔ ∃ (c : Code) (φ : ℕ → ℕ),
      IsTruthTableReduction c φ ∧ ∀ X ∈ Q, ∃ h : IsTotalOn c X, evalTotalSeq c X h ∈ P := Iff.rfl

/-- Every truth-table Medvedev reduction induces a Medvedev reduction. -/
theorem TruthTableMedvedevReducible.medvedevReducible {P Q : Set (ℕ → Bool)}
    (h : TruthTableMedvedevReducible P Q) : MedvedevReducible P Q := by
  obtain ⟨c, -, -, hc⟩ := h; exact ⟨c, hc⟩

/-- A program `c` is a **weak truth-table (wtt) reduction** with use bound `f`
(`IsWttReduction c f`) if `HasUseBound c f` holds. -/
def IsWttReduction (c : Code) (f : ℕ → ℕ) : Prop := HasUseBound c f

/-- Definitional unfolding of `Computability.IsWttReduction`. -/
theorem isWttReduction_def (c : Code) (f : ℕ → ℕ) :
    IsWttReduction c f = HasUseBound c f := rfl

/-- Logical characterization of `Computability.IsWttReduction`. -/
@[simp, grind =] theorem isWttReduction_iff {c : Code} {f : ℕ → ℕ} :
    IsWttReduction c f ↔ HasUseBound c f := Iff.rfl

/-- Every truth-table reduction is a weak truth-table reduction with the same use bound. -/
theorem IsTruthTableReduction.isWttReduction {c : Code} {φ : ℕ → ℕ}
    (h : IsTruthTableReduction c φ) : IsWttReduction c φ := h.hasUseBound

/-- **Weak truth-table (wtt) reducibility** on binary sequences `A B : ℕ → Bool`: there exist `c`
and computable use bound `f` with `IsWttReduction c f` computing `A` from `B`. -/
def WttReducible (A B : ℕ → Bool) : Prop :=
  ∃ (c : Code) (f : ℕ → ℕ), IsWttReduction c f ∧ ∃ h : IsTotalOn c B, evalTotalSeq c B h = A

/-- Definitional unfolding of `Computability.WttReducible`. -/
theorem wttReducible_def (A B : ℕ → Bool) : WttReducible A B = ∃ (c : Code) (f : ℕ → ℕ),
    IsWttReduction c f ∧ ∃ h : IsTotalOn c B, evalTotalSeq c B h = A := rfl

/-- Logical characterization of `Computability.WttReducible`. -/
@[simp, grind =] theorem wttReducible_iff {A B : ℕ → Bool} : WttReducible A B ↔
    ∃ (c : Code) (f : ℕ → ℕ), IsWttReduction c f ∧ ∃ h : IsTotalOn c B, evalTotalSeq c B h = A :=
  Iff.rfl

private theorem isTruthTableReduction_oracle :
    IsTruthTableReduction Code.oracle (fun n ↦ n + 1) := by
  refine ⟨⟨Primrec.succ.to_comp, fun X n u hu ↦ ?_⟩, isTotalOn_oracle⟩
  rw [Code.evalUse_oracle, boolOracle_apply, Part.map_some, Part.mem_some_iff] at hu; exact hu.le

private lemma hasUseBound_comp_normBoolCode {c : Code} {φ : ℕ → ℕ} (hc : HasUseBound c φ) :
    HasUseBound (Code.comp normBoolCode c) φ := by
  refine ⟨hc.computable, fun X n u hu ↦ ?_⟩
  rw [Code.evalUse_comp, Part.mem_bind_iff] at hu
  obtain ⟨dg, hdg, hu'⟩ := hu
  rw [Part.mem_map_iff] at hu'
  obtain ⟨uf, huf_mem, rfl⟩ := hu'
  obtain ⟨df, hdf, rfl⟩ := Code.mem_evalUse_iff.1 huf_mem
  have hqn : Code.IsQueryFree normBoolCode := exists_normBoolCode.choose_spec.1
  have huf : df.use = 0 := by
    obtain ⟨k, hk⟩ := Code.mem_evalHalt_iff.1 hdf
    exact hqn.use_eq_zero_of_evaln hk
  rw [huf, Nat.max_zero]
  exact hc.le X n dg.use (Code.use_mem_evalUse hdg)

private lemma isTotalOn_comp_normBoolCode {c : Code} {X : ℕ → Bool} (h : IsTotalOn c X) :
    IsTotalOn (Code.comp normBoolCode c) X := fun n ↦ by
  rw [Code.eval_comp, Part.eq_some_iff.2 (Part.get_mem (h n))]
  change ((Part.some _).bind fun y ↦ Code.eval (boolOracle X) normBoolCode y).Dom
  rw [Part.bind_some, eval_normBoolCode]
  exact trivial

private lemma eval_comp_normBoolCode_eq_one_or_zero {c : Code} {X : ℕ → Bool} {n : ℕ}
    (h : IsTotalOn c X) :
    Code.eval (boolOracle X) (Code.comp normBoolCode c) n =
      Part.some (if evalTotalSeq c X h n then 1 else 0) := by
  rw [eval_comp_normBoolCode_eq_boolOracle h, boolOracle_apply]

private lemma exists_sup_bound {ψ φ : ℕ → ℕ} (hψ : Computable ψ) (hφ : Computable φ) :
    ∃ χ : ℕ → ℕ, Computable χ ∧ ∀ m : ℕ, (∀ i < ψ m, φ i ≤ χ m) := by
  let χ : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun i acc ↦ max acc (φ i)) (ψ m)
  have hstep : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦ max q.2 (φ q.1) :=
    Computable₂.mk <| (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
      Primrec.snd Primrec.fst).to_comp.comp
        ((Computable.snd.comp Computable.snd).pair
          (hφ.comp (Computable.fst.comp Computable.snd)))
  have hχ : Computable χ := Computable.nat_rec hψ (Computable.const 0) hstep
  have hbound : ∀ (k i : ℕ), i < k → φ i ≤ Nat.rec 0 (fun j acc ↦ max acc (φ j)) k := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact (ih i hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  exact ⟨χ, hχ, fun m i hi ↦ hbound (ψ m) i hi⟩

private lemma hasUseBound_substOracle_comp_normBoolCode {c₁ c₂ : Code} {φ₁ φ₂ : ℕ → ℕ}
    (h₁ : HasUseBound c₁ φ₁) (h₂ : HasUseBound c₂ φ₂) :
    ∃ χ : ℕ → ℕ, HasUseBound (Code.substOracle c₁ (Code.comp normBoolCode c₂)) χ := by
  classical
  let d : Code := Code.comp normBoolCode c₂
  have hd_bound : HasUseBound d φ₂ := hasUseBound_comp_normBoolCode h₂
  obtain ⟨χ, hχ_comp, hχ_bound⟩ := exists_sup_bound h₁.computable h₂.computable
  refine ⟨χ, hχ_comp, fun X n u hu ↦ ?_⟩
  obtain ⟨k', r', hr', -, rfl⟩ := Code.mem_evalUse_iff_exists_evaln.1 hu
  have hr'_mem : r' ∈ Code.evalHalt (boolOracle X) (Code.substOracle c₁ d) n :=
    Code.mem_evalHalt_iff.2 ⟨k', hr'⟩
  have hdom_eval : (Code.eval (Code.eval (boolOracle X) d) c₁ n).Dom := by
    rw [← Code.eval_substOracle]
    exact Code.dom_evalHalt_iff.1 (Part.dom_iff_mem.2 ⟨r', hr'_mem⟩)
  obtain ⟨r₁, hr₁⟩ := Part.dom_iff_mem.1 (Code.dom_evalHalt_iff.2 hdom_eval)
  obtain ⟨k₁, hk₁⟩ := Code.mem_evalHalt_iff.1 hr₁
  let O₂ : ℕ → Bool := fun z ↦
    if hdz : (Code.eval (boolOracle X) d z).Dom then
      decide ((Code.eval (boolOracle X) d z).get hdz ≠ 0)
    else false
  have hagree : ∀ z : ℕ, ∀ y ∈ Code.eval (boolOracle X) d z, y ∈ boolOracle O₂ z := by
    intro z y hy
    have hdz : (Code.eval (boolOracle X) d z).Dom := Part.dom_iff_mem.2 ⟨y, hy⟩
    have hyget : (Code.eval (boolOracle X) d z).get hdz = y := Part.get_eq_of_mem hy hdz
    have hval : y = 1 ∨ y = 0 := by
      rw [Code.eval_comp] at hy
      obtain ⟨w, -, hnorm⟩ := Part.mem_bind_iff.1 hy
      rw [eval_normBoolCode, Part.mem_some_iff] at hnorm
      split_ifs at hnorm with hw
      · exact Or.inl hnorm
      · exact Or.inr hnorm
    have hO2 : O₂ z = decide (y ≠ 0) := by simp [O₂, hdz, hyget]
    rw [boolOracle_apply, Part.mem_some_iff, hO2]
    rcases hval with rfl | rfl <;> simp
  have hr₁_O₂ : r₁ ∈ Code.evalHalt (boolOracle O₂) c₁ n :=
    Code.mem_evalHalt_of_forall_lt_use hr₁ fun z _ y hy ↦ hagree z y hy
  have huse₁ : r₁.use ≤ φ₁ n := h₁.le O₂ n r₁.use (Code.use_mem_evalUse hr₁_O₂)
  have hd_sim : ∀ z < r₁.use, ∀ y, Code.partAnswers (Code.eval (boolOracle X) d) z = some y →
      ∃ kz rz, Code.evaln (Code.partAnswers (boolOracle X)) kz d z = some rz ∧
        rz.output = y ∧ rz.use ≤ χ n := by
    intro z hz y hy
    rw [Code.partAnswers_eq_some_iff] at hy
    have hdz : (Code.evalHalt (boolOracle X) d z).Dom :=
      Code.dom_evalHalt_iff.2 (Part.dom_iff_mem.2 ⟨y, hy⟩)
    obtain ⟨rz, hrz⟩ := Part.dom_iff_mem.1 hdz
    obtain ⟨kz, hkz⟩ := Code.mem_evalHalt_iff.1 hrz
    have hout : rz.output = y := Part.mem_unique (Code.output_mem_eval hrz) hy
    have huse_rz : rz.use ≤ φ₂ z := hd_bound.le X z rz.use (Code.use_mem_evalUse hrz)
    have hle_chi : rz.use ≤ χ n := huse_rz.trans (hχ_bound n z (hz.trans_le huse₁))
    exact ⟨kz, rz, hkz, hout, hle_chi⟩
  obtain ⟨k'', r'', hr'', -, huse''⟩ :=
    Code.exists_evaln_substOracle_of_evaln hk₁ hd_sim
  have hr''_mem : r'' ∈ Code.evalHalt (boolOracle X) (Code.substOracle c₁ d) n :=
    Code.mem_evalHalt_iff.2 ⟨k'', hr''⟩
  have hreq : r' = r'' := Part.mem_unique hr'_mem hr''_mem
  rw [hreq]
  exact huse''

/-- Truth-table Medvedev reducibility is reflexive on mass problems. -/
@[refl] theorem TruthTableMedvedevReducible.refl (P : Set (ℕ → Bool)) :
    TruthTableMedvedevReducible P P :=
  ⟨Code.oracle, fun n ↦ n + 1, isTruthTableReduction_oracle,
    fun X hX ↦ ⟨isTotalOn_oracle X, by simpa [evalTotalSeq_oracle] using hX⟩⟩

/-- Inclusion of mass problems reverses truth-table Medvedev reducibility. -/
theorem TruthTableMedvedevReducible.of_subset {P Q : Set (ℕ → Bool)} (h : Q ⊆ P) :
    TruthTableMedvedevReducible P Q :=
  ⟨Code.oracle, fun n ↦ n + 1, isTruthTableReduction_oracle,
    fun X hX ↦ ⟨isTotalOn_oracle X, by simpa [evalTotalSeq_oracle] using h hX⟩⟩

/-- Truth-table Medvedev reducibility is transitive on mass problems. -/
theorem TruthTableMedvedevReducible.trans {P Q R : Set (ℕ → Bool)}
    (h₁ : TruthTableMedvedevReducible P Q) (h₂ : TruthTableMedvedevReducible Q R) :
    TruthTableMedvedevReducible P R := by
  obtain ⟨c₁, φ₁, htt₁, hc₁⟩ := h₁
  obtain ⟨c₂, φ₂, htt₂, hc₂⟩ := h₂
  obtain ⟨χ, hχ_bound⟩ :=
    hasUseBound_substOracle_comp_normBoolCode htt₁.hasUseBound htt₂.hasUseBound
  let d : Code := Code.comp normBoolCode c₂
  let c : Code := Code.substOracle c₁ d
  have htot_all : ∀ X : ℕ → Bool, IsTotalOn c X := fun X n ↦ by
    have hX₂ : IsTotalOn c₂ X := htt₂.isTotalOn X
    have heval : Code.eval (boolOracle X) c =
        Code.eval (boolOracle (evalTotalSeq c₂ X hX₂)) c₁ := by
      rw [Code.eval_substOracle, eval_comp_normBoolCode_eq_boolOracle hX₂]
    rw [heval]
    exact htt₁.isTotalOn (evalTotalSeq c₂ X hX₂) n
  refine ⟨c, χ, ⟨hχ_bound, htot_all⟩, fun X hX ↦ ?_⟩
  obtain ⟨hX₂, hY⟩ := hc₂ X hX
  obtain ⟨hY₁, hZ⟩ := hc₁ (evalTotalSeq c₂ X hX₂) hY
  have heval : Code.eval (boolOracle X) c =
      Code.eval (boolOracle (evalTotalSeq c₂ X hX₂)) c₁ := by
    rw [Code.eval_substOracle, eval_comp_normBoolCode_eq_boolOracle hX₂]
  have hseq : evalTotalSeq c X (htot_all X) = evalTotalSeq c₁ (evalTotalSeq c₂ X hX₂) hY₁ := by
    funext n
    have hv : (Code.eval (boolOracle X) c n).get (htot_all X n) ∈
        Code.eval (boolOracle (evalTotalSeq c₂ X hX₂)) c₁ n :=
      congrFun heval n ▸ Part.get_mem (htot_all X n)
    simp only [evalTotalSeq_def, (Part.get_eq_of_mem hv (hY₁ n)).symm]
  exact ⟨htot_all X, hseq ▸ hZ⟩

/-- Weak truth-table reducibility is reflexive on `ℕ → Bool`. -/
@[refl] theorem WttReducible.refl (A : ℕ → Bool) : WttReducible A A :=
  ⟨Code.oracle, fun n ↦ n + 1, isTruthTableReduction_oracle.isWttReduction,
    isTotalOn_oracle A, evalTotalSeq_oracle A⟩

/-- Weak truth-table reducibility is transitive on `ℕ → Bool`. -/
theorem WttReducible.trans {A B C : ℕ → Bool}
    (h₁ : WttReducible A B) (h₂ : WttReducible B C) : WttReducible A C := by
  obtain ⟨c₁, φ₁, hw₁, htot₁, hseq₁⟩ := h₁
  obtain ⟨c₂, φ₂, hw₂, htot₂, hseq₂⟩ := h₂
  obtain ⟨χ, hχ_bound⟩ := hasUseBound_substOracle_comp_normBoolCode hw₁ hw₂
  let d : Code := Code.comp normBoolCode c₂
  let c : Code := Code.substOracle c₁ d
  have heval : Code.eval (boolOracle C) c =
      Code.eval (boolOracle (evalTotalSeq c₂ C htot₂)) c₁ := by
    rw [Code.eval_substOracle, eval_comp_normBoolCode_eq_boolOracle htot₂]
  have htot : IsTotalOn c C := fun n ↦ by
    rw [heval, hseq₂]
    exact htot₁ n
  have hseq : evalTotalSeq c C htot = A := by
    funext n
    have h1 : (Code.eval (boolOracle C) c n).get (htot n) ∈
        Code.eval (boolOracle (evalTotalSeq c₂ C htot₂)) c₁ n :=
      congrFun heval n ▸ Part.get_mem (htot n)
    have h2 : (Code.eval (boolOracle C) c n).get (htot n) =
        (Code.eval (boolOracle B) c₁ n).get (htot₁ n) := by
      have h1' : (Code.eval (boolOracle C) c n).get (htot n) ∈
          Code.eval (boolOracle B) c₁ n := hseq₂ ▸ h1
      exact (Part.get_eq_of_mem h1' (htot₁ n)).symm
    rw [← hseq₁]
    simp only [evalTotalSeq_def, h2]
  exact ⟨c, χ, hχ_bound, htot, hseq⟩

/-- Every weak truth-table reduction yields a Turing reduction between set oracles. -/
theorem WttReducible.turingReducible {A B : ℕ → Bool} (h : WttReducible A B) :
    TuringReducible (toSet A).oracle (toSet B).oracle := by
  obtain ⟨c, -, -, htot, rfl⟩ := h; exact turingReducible_of_evalTotalSeq htot

/-- Positive non-vacuity witness for `IsTruthTableReduction`. -/
theorem exists_isTruthTableReduction : ∃ (c : Code) (φ : ℕ → ℕ), IsTruthTableReduction c φ :=
  ⟨Code.oracle, fun n ↦ n + 1, isTruthTableReduction_oracle⟩

/-- Separation between `IsWttReduction` and `IsTruthTableReduction`: a partial reduction with a
constant computable use bound that diverges when `X 0 = true`. -/
theorem exists_isWttReduction_not_isTruthTableReduction :
    ∃ (c : Code) (f : ℕ → ℕ), IsWttReduction c f ∧ ¬ IsTruthTableReduction c f := by
  let loop : Code := Code.rfind' Code.right
  let c : Code := Code.comp loop (Code.pair Code.zero (Code.comp Code.oracle Code.zero))
  have hloop_div : ∀ d m y : ℕ, 1 ≤ m → y - m = d →
      y ∉ Code.eval (boolOracle (fun _ ↦ true)) loop (Nat.pair 0 m) := fun d ↦ by
    induction d with
    | zero => intro m y hm _ hy; obtain ⟨x, hx, ⟨_, _⟩ | ⟨-, hy'⟩⟩ := Code.mem_eval_rfind'.1 hy
              · simp at hx; omega
              · have := Code.le_of_mem_eval_rfind' hy'; omega
    | succ d ih => intro m y hm _ hy; obtain ⟨x, hx, ⟨_, _⟩ | ⟨-, hy'⟩⟩ := Code.mem_eval_rfind'.1 hy
                   · simp at hx; omega
                   · exact ih (m + 1) y (by omega) (by omega) hy'
  have hloop_zero (O : ℕ →. ℕ) : Code.evalHalt O loop (Nat.pair 0 0) = Part.some ⟨0, 0⟩ :=
    Part.eq_some_iff.2 (Code.mem_evalHalt_iff.2 ⟨1, Code.evaln_succ_rfind'_eq_some.2
      ⟨by decide, ⟨0, 0⟩, by rw [Code.evaln_succ_right_eq_some]; exact ⟨by decide, by simp⟩,
        Or.inl ⟨rfl, rfl⟩⟩⟩)
  have hpair_one (X : ℕ → Bool) (n : ℕ) (hX0 : X 0 = true) :
      Nat.pair 0 1 ∈ Code.eval (boolOracle X)
        (Code.pair Code.zero (Code.comp Code.oracle Code.zero)) n := by
    refine Code.mem_eval_pair.2 ⟨0, by simp, 1, ?_, rfl⟩
    rw [Code.eval_comp, Code.eval_zero]
    change (1 : ℕ) ∈ (Part.some 0).bind (fun z ↦ Code.eval (boolOracle X) Code.oracle z)
    rw [Part.bind_some, Code.eval_oracle, boolOracle_apply, hX0]; exact Part.mem_some 1
  refine ⟨c, fun _ ↦ 1, ⟨Computable.const 1, fun X n u hu ↦ ?_⟩, fun h ↦ ?_⟩
  · by_cases hX0 : X 0 = true
    · obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (Code.dom_evalUse_iff.1 (Part.dom_iff_mem.2 ⟨u, hu⟩))
      rw [Code.eval_comp] at hy; obtain ⟨w, hw, hyw⟩ := Part.mem_bind_iff.1 hy
      have hev_eq := congrFun ((Code.isQueryFree_rfind'.2 Code.isQueryFree_right).eval_eq
        (boolOracle X) (boolOracle fun _ ↦ true)) (Nat.pair 0 1)
      exact absurd (hev_eq ▸ (Part.mem_unique hw (hpair_one X n hX0)) ▸ hyw)
        (hloop_div (y - 1) 1 y le_rfl rfl)
    · have hX0f : X 0 = false := Bool.eq_false_iff.2 hX0
      have hev_c : Code.evalHalt (boolOracle X) c n = Part.some ⟨0, 1⟩ := by
        simp [c, Code.evalHalt_comp, Code.evalHalt_pair, hX0f, hloop_zero]
      rw [Code.evalUse_def, hev_c, Part.map_some, Part.mem_some_iff] at hu; exact hu.le
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (h.isTotalOn (fun _ ↦ true) 0)
    rw [Code.eval_comp] at hy; obtain ⟨w, hw, hyw⟩ := Part.mem_bind_iff.1 hy
    exact hloop_div (y - 1) 1 y le_rfl rfl
      ((Part.mem_unique hw (hpair_one (fun _ ↦ true) 0 rfl)) ▸ hyw)

/-- Negative witness for `WttReducible`: `(∅ : Set ℕ).jump` is not wtt-reducible to `0^∞`. -/
theorem exists_not_wttReducible : ∃ A B : ℕ → Bool, ¬ WttReducible A B := by
  refine ⟨ofSet (∅ : Set ℕ).jump, fun _ ↦ false, fun h ↦ ?_⟩
  have htr := h.turingReducible; have hZ : toSet (fun _ : ℕ ↦ false) = ∅ := by ext n; simp
  rw [toSet_ofSet, hZ, Set.turingReducible_empty_iff] at htr
  exact Set.not_computablePred_jump_empty htr

/-- **Separation of Medvedev reducibility and truth-table Medvedev reducibility**: there exist
nonempty mass problems `P` and `Q` such that `MedvedevReducible P Q` holds while
`TruthTableMedvedevReducible P Q` fails. -/
theorem exists_medvedevReducible_not_truthTableMedvedevReducible :
    ∃ P Q : Set (ℕ → Bool), P.Nonempty ∧ Q.Nonempty ∧
      MedvedevReducible P Q ∧ ¬ TruthTableMedvedevReducible P Q := by
  let K₀ : ℕ → Bool := ofSet (∅ : Set ℕ).jump
  let P : Set (ℕ → Bool) := {K₀}
  let Q : Set (ℕ → Bool) :=
    {X : ℕ → Bool | ∃ m : ℕ, X = PiNat.prependWord (List.replicate m false ++ [true]) K₀}
  refine ⟨P, Q, Set.singleton_nonempty K₀, ⟨PiNat.prependWord [true] K₀, 0, by simp⟩, ?_, ?_⟩
  · obtain ⟨csub, _, hcsub⟩ := exists_queryFree_code_of_computable
      (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp
    obtain ⟨cadd, _, hcadd⟩ := exists_queryFree_code_of_computable
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair)).to_comp
    let body : Code := Code.comp csub (Code.comp Code.oracle Code.right)
    let findTrue : Code := Code.comp (Code.rfind' body) (Code.pair Code.zero Code.zero)
    let c : Code := Code.comp Code.oracle
      (Code.comp cadd (Code.pair (Code.comp Code.succ findTrue) (Code.pair Code.left Code.right)))
    refine ⟨c, fun X ⟨m, hXm⟩ ↦ ?_⟩
    have hbody (z : ℕ) :
        Code.eval (boolOracle X) body (Nat.pair 0 z) = Part.some (1 - (if X z then 1 else 0)) := by
      rw [Code.eval_comp, Code.eval_comp, Code.eval_right, Nat.unpair_pair]
      change (Part.some z).bind (fun t ↦ Code.eval (boolOracle X) Code.oracle t) >>=
        (fun w ↦ Code.eval (boolOracle X) csub w) = _
      rw [Part.bind_some, Code.eval_oracle, boolOracle_apply]
      change (Part.some _).bind (fun w ↦ Code.eval (boolOracle X) csub w) = _
      rw [Part.bind_some, ← Code.map_output_evalHalt, hcsub]; simp
    have hfind (n : ℕ) : Code.eval (boolOracle X) findTrue n = Part.some m := by
      rw [Code.eval_comp]
      refine Part.eq_some_iff.2 (Part.mem_bind
        (Code.mem_eval_pair.2 ⟨0, by simp, 0, by simp, rfl⟩) ?_)
      rw [Code.eval_rfind', Part.mem_map_iff]; refine ⟨m, Nat.mem_rfind.2 ⟨?_, ?_⟩, Nat.add_zero m⟩
      · have hm : X m = true := by rw [hXm, PiNat.prependWord_apply_of_lt (by simp)]; simp
        rw [Nat.add_zero, hbody m, hm]; simp
      · intro i hi
        have hi_f : X i = false := by
          rw [hXm, PiNat.prependWord_apply_of_lt (by simp; omega)]
          simp [List.getElem_append_left (by simp [hi] : i < (List.replicate m false).length)]
        rw [Nat.add_zero, hbody i, hi_f]; simp
    have hev (n : ℕ) : Code.eval (boolOracle X) c n = Part.some (if K₀ n then 1 else 0) := by
      have hpr : Nat.pair (m + 1) n ∈ Code.eval (boolOracle X)
          (Code.pair (Code.comp Code.succ findTrue) (Code.pair Code.left Code.right)) n := by
        refine Code.mem_eval_pair.2 ⟨m + 1, ?_, n, by simp, rfl⟩
        rw [Code.eval_comp, hfind n]
        change m + 1 ∈ (Part.some m).bind (fun y ↦ Code.eval (boolOracle X) Code.succ y)
        rw [Part.bind_some, Code.eval_succ]; exact Part.mem_some _
      have hidx : Code.eval (boolOracle X) (Code.comp cadd
          (Code.pair (Code.comp Code.succ findTrue) (Code.pair Code.left Code.right))) n =
          Part.some (m + 1 + n) := by
        rw [Code.eval_comp, Part.eq_some_iff.2 hpr]
        change (Part.some _).bind (fun z ↦ Code.eval (boolOracle X) cadd z) = _
        rw [Part.bind_some, ← Code.map_output_evalHalt, hcadd]; simp
      rw [Code.eval_comp, hidx]
      change (Part.some (m + 1 + n)).bind (fun z ↦ Code.eval (boolOracle X) Code.oracle z) = _
      rw [Part.bind_some, Code.eval_oracle, boolOracle_apply, hXm]
      have hlen : (List.replicate m false ++ [true]).length = m + 1 := by simp
      rw [← hlen, PiNat.prependWord_apply_length_add]
    have htot : IsTotalOn c X := fun n ↦ by rw [hev n]; trivial
    refine ⟨htot, Set.mem_singleton_iff.2 (funext fun n ↦ ?_)⟩
    have hval : (Code.eval (boolOracle X) c n).get (htot n) = if K₀ n then 1 else 0 :=
      Part.get_eq_of_mem (hev n ▸ Part.mem_some _) (htot n)
    simp only [evalTotalSeq_def, hval]; cases K₀ n <;> rfl
  · rintro ⟨c, φ, htt, hc⟩
    let Z : ℕ → Bool := fun _ ↦ false; have hZtot : IsTotalOn c Z := htt.isTotalOn Z
    have hZcomp : Computable (evalTotalSeq c Z hZtot) := by
      have htr := turingReducible_of_evalTotalSeq hZtot
      have hZ_empty : toSet Z = ∅ := by ext n; simp [Z]
      rw [hZ_empty, Set.turingReducible_empty_iff] at htr; obtain ⟨_, hZdec⟩ := htr
      exact hZdec.of_eq fun n ↦ by cases h : evalTotalSeq c Z hZtot n <;> simp [h]
    refine not_computable_ofSet_jump_empty (hZcomp.of_eq fun n ↦ ?_)
    let m : ℕ := φ n; let Xm : ℕ → Bool := PiNat.prependWord (List.replicate m false ++ [true]) K₀
    obtain ⟨hXmtot, hXmeq⟩ := hc Xm ⟨m, rfl⟩; rw [Set.mem_singleton_iff] at hXmeq
    have hdomZ : (Code.evalUse (boolOracle Z) c n).Dom := Code.dom_evalUse_iff.2 (hZtot n)
    let u : ℕ := (Code.evalUse (boolOracle Z) c n).get hdomZ
    have hu : u ∈ Code.evalUse (boolOracle Z) c n := Part.get_mem hdomZ
    have heqOn : Set.EqOn (boolOracle Z) (boolOracle Xm) (Set.Iio u) := fun z hz ↦ by
      have hzm : z < m := (Set.mem_Iio.1 hz).trans_le (htt.hasUseBound.le Z n u hu)
      have hXm_z : Xm z = false := by
        rw [show Xm = PiNat.prependWord (List.replicate m false ++ [true]) K₀ from rfl,
          PiNat.prependWord_apply_of_lt (by simp; omega)]
        simp [List.getElem_append_left (by simp [hzm] : z < (List.replicate m false).length)]
      simp [Z, hXm_z]
    have hv : (Code.eval (boolOracle Z) c n).get (hZtot n) ∈ Code.eval (boolOracle Xm) c n := by
      rw [← Code.eval_eq_of_mem_evalUse_of_eqOn hu heqOn]; exact Part.get_mem (hZtot n)
    have hget : (Code.eval (boolOracle Z) c n).get (hZtot n) =
        (Code.eval (boolOracle Xm) c n).get (hXmtot n) := (Part.get_eq_of_mem hv (hXmtot n)).symm
    simp only [evalTotalSeq_def, hget] at *; exact congrFun hXmeq n

end UseBoundsAndStrongReducibilities

/-! ### Computable prefix evaluator to truth-table reduction -/

section PrefixEvaluator

/-- Any computable binary prefix evaluator `f : List Bool → ℕ → Bool` paired with a computable
use bound `φ : ℕ → ℕ` compiles to a truth-table reduction `(c, φ)` satisfying
`evalTotalSeq c X h n = f (prefixWord X (φ n)) n` for every `X : ℕ → Bool` and `n : ℕ`. -/
theorem exists_truthTableReduction_of_computable_prefix {f : List Bool → ℕ → Bool}
    (hf : Computable₂ f) {φ : ℕ → ℕ} (hφ : Computable φ) :
    ∃ c : Code, IsTruthTableReduction c φ ∧
      ∀ (X : ℕ → Bool) (n : ℕ) (h : IsTotalOn c X),
        evalTotalSeq c X h n = f (prefixWord X (φ n)) n := by
  let decList (m : ℕ) : List Bool := (decode (α := List Bool) m).getD []
  have hdecList : Computable decList :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const [])).to_comp
  obtain ⟨cNil, _, hcNil⟩ := exists_queryFree_code_of_computable
    (Computable.const (encode ([] : List Bool)))
  have hstep_fn : Computable fun m : ℕ ↦
      encode (decList m.unpair.1 ++ [decide (m.unpair.2 ≠ 0)]) :=
    Computable.encode.comp <| Primrec.list_append.to_comp.comp
      (hdecList.comp (Primrec.fst.comp Primrec.unpair).to_comp)
      (Primrec.list_cons.to_comp.comp ((Primrec.eq.comp Primrec.id
        (Primrec.const 0)).not.decide.to_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp)
        (Computable.const []))
  obtain ⟨cStep, _, hcStep⟩ := exists_queryFree_code_of_computable hstep_fn
  let stepQ : Code := Code.comp cStep (Code.pair (Code.comp Code.right Code.right)
    (Code.comp Code.oracle (Code.comp Code.left Code.right)))
  let cPrefPair : Code := Code.prec cNil stepQ
  have hcPrefPair (X : ℕ → Bool) (a k : ℕ) :
      Code.evalHalt (boolOracle X) cPrefPair (Nat.pair a k) =
        Part.some ⟨encode (prefixWord X k), k⟩ := by
    induction k with
    | zero =>
      rw [show cPrefPair = Code.prec cNil stepQ from rfl, evalHalt_prec_zero, hcNil,
        prefixWord_zero]
    | succ k ih =>
      have hstep : Code.evalHalt (boolOracle X) stepQ
          (Nat.pair a (Nat.pair k (encode (prefixWord X k)))) =
          Part.some ⟨encode (prefixWord X (k + 1)), k + 1⟩ := by
        have hdec : decList (encode (prefixWord X k)) = prefixWord X k := by simp [decList]
        simp [stepQ, Code.evalHalt_comp, Code.evalHalt_pair, hcStep, hdec, prefixWord_succ]
      rw [show cPrefPair = Code.prec cNil stepQ from rfl, evalHalt_prec_succ_of_eq_some ih hstep]
      congr 1; ext <;> simp
  let cPref : Code := Code.comp cPrefPair (Code.pair Code.zero (Code.pair Code.left Code.right))
  have hcPref (X : ℕ → Bool) (k : ℕ) :
      Code.evalHalt (boolOracle X) cPref k = Part.some ⟨encode (prefixWord X k), k⟩ := by
    have hid : Code.evalHalt (boolOracle X) (Code.pair Code.left Code.right) k =
        Part.some ⟨k, 0⟩ := by simp [Nat.pair_unpair]
    simp [cPref, Code.evalHalt_comp, Code.evalHalt_pair, hid, hcPrefPair]
  obtain ⟨cPhi, _, hcPhi⟩ := exists_queryFree_code_of_computable hφ
  have hf_nat : Computable fun m : ℕ ↦ bif f (decList m.unpair.1) m.unpair.2 then (1 : ℕ) else 0 :=
    Computable.cond (hf.comp (hdecList.comp (Primrec.fst.comp Primrec.unpair).to_comp)
      (Primrec.snd.comp Primrec.unpair).to_comp) (Computable.const 1) (Computable.const 0)
  obtain ⟨cF, _, hcF⟩ := exists_queryFree_code_of_computable hf_nat
  let c : Code := Code.comp cF (Code.pair (Code.comp cPref cPhi) (Code.pair Code.left Code.right))
  have hc (X : ℕ → Bool) (n : ℕ) :
      Code.evalHalt (boolOracle X) c n =
        Part.some ⟨bif f (prefixWord X (φ n)) n then 1 else 0, φ n⟩ := by
    have hid : Code.evalHalt (boolOracle X) (Code.pair Code.left Code.right) n =
        Part.some ⟨n, 0⟩ := by simp [Nat.pair_unpair]
    have hdec : decList (encode (prefixWord X (φ n))) = prefixWord X (φ n) := by simp [decList]
    simp [c, Code.evalHalt_comp, Code.evalHalt_pair, hid, hcPhi, hcPref, hcF, hdec]
  refine ⟨c, ⟨⟨hφ, fun X n u hu ↦ ?_⟩, fun X n ↦ ?_⟩, fun X n h ↦ ?_⟩
  · rw [Code.evalUse_def, hc, Part.map_some, Part.mem_some_iff] at hu; exact hu.le
  · rw [← Code.map_output_evalHalt, hc]; exact trivial
  · have hev : Code.eval (boolOracle X) c n =
        Part.some (bif f (prefixWord X (φ n)) n then 1 else 0) := by
      rw [← Code.map_output_evalHalt, hc]; simp
    have hval := Part.get_eq_of_mem (hev ▸ Part.mem_some _) (h n)
    simp only [evalTotalSeq_def, hval]; cases f (prefixWord X (φ n)) n <;> rfl

end PrefixEvaluator

/-! ### WTT prefix-complexity bounds -/

section WttPrefixComplexity

private def unpairStrings (z : List Bool) : Option (List Bool × List Bool) :=
  match decodeWithIndex z with
  | none => none
  | some (k, rest) => if k ≤ rest.length then some (rest.take k, rest.drop k) else none

@[simp] private theorem unpairStrings_pairStrings (x y : List Bool) :
    unpairStrings (pairStrings x y) = some (x, y) := by
  rw [unpairStrings, pairStrings_def, decodeWithIndex_encodeWithIndex]; simp

private theorem primrec_unpairStrings : Primrec unpairStrings := by
  have hpair : Primrec fun z : List Bool ↦ (decodeWithIndex z).getD (0, []) :=
    Primrec.option_getD.comp primrec_decodeWithIndex (Primrec.const (0, []))
  have hk := Primrec.fst.comp hpair; have hrest := Primrec.snd.comp hpair
  have hcond : PrimrecPred fun z : List Bool ↦
      (decodeWithIndex z).isSome = true ∧
        ((decodeWithIndex z).getD (0, [])).1 ≤ ((decodeWithIndex z).getD (0, [])).2.length :=
    (Primrec.eq.comp (Primrec.option_isSome.comp primrec_decodeWithIndex) (Primrec.const true)).and
      (Primrec.nat_le.comp hk (Primrec.list_length.comp hrest))
  refine (Primrec.ite hcond (Primrec.option_some.comp ((Primrec.list_take.comp hk hrest).pair
    (Primrec.list_drop.comp hk hrest))) (Primrec.const none)).of_eq fun z ↦ ?_
  simp only [unpairStrings]
  cases decodeWithIndex z with | none => simp | some kr => rcases kr with ⟨k, rest⟩; simp

private def zeroPadOracle (σ : List Bool) (j : ℕ) : ℕ :=
  if _ : j < σ.length then (if σ[j] then 1 else 0) else 0

private theorem zeroPadOracle_eq_getD (σ : List Bool) (j : ℕ) :
    zeroPadOracle σ j = (σ[j]?.map fun b ↦ if b then 1 else 0).getD 0 := by
  rw [zeroPadOracle]; by_cases hj : j < σ.length <;> simp [hj]

private theorem zeroPadOracle_prefixWord_of_lt {X : ℕ → Bool} {k j : ℕ} (hjk : j < k) :
    zeroPadOracle (prefixWord X k) j = if X j then 1 else 0 := by simp [zeroPadOracle, hjk]

private theorem zeroPadOracle_prefixWord_of_le {X : ℕ → Bool} {k j : ℕ} (hkj : k ≤ j) :
    zeroPadOracle (prefixWord X k) j = 0 := by simp [zeroPadOracle, Nat.not_lt.2 hkj]

private def simZeroPadStage (c : Code) (σ : List Bool) (n fuel : ℕ) : Option (List Bool) :=
  if ∀ i ∈ List.range n,
      (Code.evaln (fun j ↦ some (zeroPadOracle σ j)) fuel c i).isSome = true then
    some ((List.range n).map fun i ↦
      decide (((Code.evaln (fun j ↦ some (zeroPadOracle σ j)) fuel c i).map
        Code.Halt.output).getD 0 ≠ 0))
  else none

private def simZeroPad (c : Code) (σ : List Bool) (n : ℕ) : Part (List Bool) :=
  Nat.rfindOpt (simZeroPadStage c σ n)

private theorem primrec_simZeroPadStage (c : Code) :
    Primrec fun a : (List Bool × ℕ) × ℕ ↦ simZeroPadStage c a.1.1 a.1.2 a.2 := by
  have hσ : Primrec₂ fun (σ : List Bool) (j : ℕ) ↦ some (zeroPadOracle σ j) := by
    have hbit : Primrec₂ fun (_ : List Bool × ℕ) (b : Bool) ↦ if b then (1 : ℕ) else 0 :=
      .mk <| Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)
    exact (Primrec.option_some.comp (Primrec.option_getD.comp
      (Primrec.option_map (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) hbit)
      (Primrec.const 0))).of_eq fun p ↦ by simp [zeroPadOracle_eq_getD]
  have hevaln : Primrec₂ fun (q : List Bool × ℕ) (i : ℕ) ↦
      Code.evaln (fun j ↦ some (zeroPadOracle q.1 j)) q.2 c i :=
    .mk <| (Code.primrec_evaln hσ).comp <| (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair ((Primrec.const c).pair Primrec.snd))
  have hR : PrimrecRel fun (i : ℕ) (q : List Bool × ℕ) ↦
      (Code.evaln (fun j ↦ some (zeroPadOracle q.1 j)) q.2 c i).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (hevaln.comp Primrec.snd Primrec.fst))
      (Primrec.const true)
  have hcond : PrimrecPred fun a : (List Bool × ℕ) × ℕ ↦
      ∀ i ∈ List.range a.1.2,
        (Code.evaln (fun j ↦ some (zeroPadOracle a.1.1 j)) a.2 c i).isSome = true :=
    (PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hbit_out : Primrec₂ fun (a : (List Bool × ℕ) × ℕ) (i : ℕ) ↦
      decide (((Code.evaln (fun j ↦ some (zeroPadOracle a.1.1 j)) a.2 c i).map
        Code.Halt.output).getD 0 ≠ 0) :=
    .mk <| (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide.comp <|
      Primrec.option_getD.comp (Primrec.option_map (hevaln.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))
        Primrec.snd) (Code.Halt.primrec_output.comp Primrec.snd).to₂) (Primrec.const 0)
  exact Primrec.ite hcond (Primrec.option_some.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hbit_out))
    (Primrec.const none)

private theorem partrec₂_simZeroPad (c : Code) : Partrec₂ (simZeroPad c) :=
  Partrec.rfindOpt (primrec_simZeroPadStage c).to_comp.to₂

private theorem simZeroPadStage_unique {c : Code} {σ : List Bool} {n fuel₁ fuel₂ : ℕ}
    {res₁ res₂ : List Bool}
    (h₁ : res₁ ∈ simZeroPadStage c σ n fuel₁) (h₂ : res₂ ∈ simZeroPadStage c σ n fuel₂) :
    res₁ = res₂ := by
  simp only [simZeroPadStage, Option.mem_def] at h₁ h₂
  split_ifs at h₁ with hc₁; split_ifs at h₂ with hc₂
  simp only [Option.some.injEq] at h₁ h₂; rw [← h₁, ← h₂]
  refine List.map_congr_left fun i hi ↦ ?_
  obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.1 (hc₁ i hi)
  obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.1 (hc₂ i hi)
  obtain rfl : d₁ = d₂ := Code.evaln_unique hd₁ hd₂; simp [hd₁, hd₂]

private theorem mem_simZeroPad_of_mem_stage {c : Code} {σ : List Bool} {n fuel : ℕ}
    {res : List Bool} (h : res ∈ simZeroPadStage c σ n fuel) : res ∈ simZeroPad c σ n := by
  have hdom : (simZeroPad c σ n).Dom := Nat.rfindOpt_dom.2 ⟨fuel, res, h⟩
  obtain ⟨fuel', hfuel'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  rw [simZeroPadStage_unique h hfuel']; exact Part.get_mem hdom

private noncomputable def wttSimMachine (c : Code) (w y : List Bool) : Part (List Bool) :=
  (seqPrefixMachine univPrefixCode univPrefixCode
      (fun p : List Bool × List Bool ↦ pairStrings p.1 p.2) w y).bind
    fun z ↦ (Part.ofOption (unpairStrings z)).bind fun p ↦ simZeroPad c p.1 p.2.length

private theorem isPrefixFreeMachine_wttSimMachine (c : Code) :
    IsPrefixFreeMachine (wttSimMachine c) := by
  have hseq :=
    isPrefixFreeMachine_seqPrefixMachine univPrefixCode univPrefixCode primrec_pairStrings
  have htail : Partrec fun z : List Bool ↦
      (Part.ofOption (unpairStrings z)).bind fun p ↦ simZeroPad c p.1 p.2.length :=
    Partrec.bind primrec_unpairStrings.to_comp.ofOption <|
      ((partrec₂_simZeroPad c).comp (Computable.fst.comp Computable.snd)
        (Computable.list_length.comp (Computable.snd.comp Computable.snd))).to₂
  have hplain : IsPlainMachine (wttSimMachine c) :=
    Partrec.bind hseq.isPlainMachine (htail.comp Computable.snd).to₂
  refine isPrefixFreeMachine_iff.2 ⟨hplain, fun y ↦ ?_⟩
  refine (hseq.isPrefixFree_dom y).anti fun w hw ↦ ?_
  obtain ⟨out, hout⟩ := Part.dom_iff_mem.1 hw; obtain ⟨z, hz, -⟩ := Part.mem_bind_iff.1 hout
  exact Part.dom_iff_mem.2 ⟨z, hz⟩

/-- General zero-padded wtt prefix-complexity bound: if `c` has computable use bound `f`
(`IsWttReduction c f`) and `X` is `false` on `[k, (Finset.range n).sup f)`, then
`K(evalTotalSeq c X h ↾ n) ≤ K(X ↾ k) + K(n) + C`. -/
theorem prefixComplexity_prefixWord_evalTotalSeq_le_of_zero_pad
    {c : Code} {f : ℕ → ℕ} (hcf : IsWttReduction c f) :
    ∃ C : ℕ, ∀ (X : ℕ → Bool) (h : IsTotalOn c X) (n k : ℕ),
      (∀ j, k ≤ j → j < (Finset.range n).sup f → X j = false) →
        prefixComplexity (prefixWord (evalTotalSeq c X h) n) ≤
          prefixComplexity (prefixWord X k) + prefixComplexityNat n + C := by
  obtain ⟨C, hC⟩ := prefixComplexity_le_of_isPrefixFreeMachine (isPrefixFreeMachine_wttSimMachine c)
  refine ⟨C, fun X h n k hpad ↦ ?_⟩
  let σ : List Bool := prefixWord X k
  have hsingle : ∀ i < n, ∃ (ki : ℕ) (di : Code.Halt),
      Code.evaln (fun j ↦ some (zeroPadOracle σ j)) ki c i = some di ∧
        di.output = (Code.eval (boolOracle X) c i).get (h i) := fun i hi ↦ by
    have hdom_u : (Code.evalUse (boolOracle X) c i).Dom := Code.dom_evalUse_iff.2 (h i)
    let u : ℕ := (Code.evalUse (boolOracle X) c i).get hdom_u
    have hu : u ∈ Code.evalUse (boolOracle X) c i := Part.get_mem hdom_u
    have huf : u ≤ (Finset.range n).sup f :=
      (hcf.le X i u hu).trans (Finset.le_sup (Finset.mem_range.2 hi))
    have heqOn : Set.EqOn (boolOracle X) ((zeroPadOracle σ : ℕ → ℕ) : ℕ →. ℕ) (Set.Iio u) := by
      intro j hj; have hj_sup : j < (Finset.range n).sup f := (Set.mem_Iio.1 hj).trans_le huf
      rcases lt_or_ge j k with hjk | hkj
      · rw [boolOracle_apply]; exact congrArg Part.some (zeroPadOracle_prefixWord_of_lt hjk).symm
      · rw [boolOracle_apply, hpad j hkj hj_sup]
        exact congrArg Part.some (zeroPadOracle_prefixWord_of_le hkj).symm
    have hev_eq := Code.eval_eq_of_mem_evalUse_of_eqOn hu heqOn
    have hdom_pad : (Code.evalHalt ((zeroPadOracle σ : ℕ → ℕ) : ℕ →. ℕ) c i).Dom := by
      rw [Code.dom_evalHalt_iff, ← hev_eq]; exact h i
    obtain ⟨di, hdi⟩ := Part.dom_iff_mem.1 hdom_pad
    obtain ⟨ki, hki⟩ := Code.mem_evalHalt_iff.1 hdi; rw [Code.partAnswers_coe] at hki
    have hm := Code.output_mem_eval hdi; rw [← hev_eq] at hm
    exact ⟨ki, di, hki, (Part.get_eq_of_mem hm (h i)).symm⟩
  have hbatch : ∀ m ≤ n, ∃ fuel : ℕ, ∀ i < m, ∃ di : Code.Halt,
      Code.evaln (fun j ↦ some (zeroPadOracle σ j)) fuel c i = some di ∧
        di.output = (Code.eval (boolOracle X) c i).get (h i) := fun m hm ↦ by
    induction m with
    | zero => exact ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨fuel₁, h₁⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨fuel₂, d₂, hd₂, hd₂_out⟩ := hsingle m hm
      refine ⟨max fuel₁ fuel₂, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with him | rfl
      · obtain ⟨di, hdi, hdi_out⟩ := h₁ i him
        exact ⟨di, Code.evaln_mono (le_max_left _ _) hdi, hdi_out⟩
      · exact ⟨d₂, Code.evaln_mono (le_max_right _ _) hd₂, hd₂_out⟩
  obtain ⟨fuel, hfuel⟩ := hbatch n le_rfl
  have hstage : prefixWord (evalTotalSeq c X h) n ∈ simZeroPadStage c σ n fuel := by
    have hall : ∀ i ∈ List.range n,
        (Code.evaln (fun j ↦ some (zeroPadOracle σ j)) fuel c i).isSome = true := fun i hi ↦ by
      obtain ⟨di, hdi, -⟩ := hfuel i (List.mem_range.1 hi); simp [hdi]
    rw [simZeroPadStage]; split_ifs; rw [Option.mem_def, Option.some.injEq]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    obtain ⟨di, hdi, hdi_out⟩ := hfuel i (by simpa using hi₂)
    simp only [List.getElem_map, List.getElem_range, getElem_prefixWord, evalTotalSeq_def]
    simp [hdi, hdi_out]
  have hsim := mem_simZeroPad_of_mem_stage hstage
  obtain ⟨p₁, hp₁len, hp₁⟩ := exists_prog_prefixComplexity σ
  obtain ⟨p₂, hp₂len, hp₂⟩ := exists_prog_prefixComplexity (natAsString n)
  rw [← evalPrefixCode_univPrefixCode] at hp₁ hp₂
  have hseq := mem_seqPrefixMachine_of_mem
    (f := fun p : List Bool × List Bool ↦ pairStrings p.1 p.2) hp₁ hp₂
  have hmem : prefixWord (evalTotalSeq c X h) n ∈ wttSimMachine c (p₁ ++ p₂) [] := by
    refine Part.mem_bind hseq ?_
    change prefixWord (evalTotalSeq c X h) n ∈
      (Part.ofOption (unpairStrings (pairStrings σ (natAsString n)))).bind
        fun p ↦ simZeroPad c p.1 p.2.length
    simp only [unpairStrings_pairStrings, Part.ofOption, Part.mem_bind_iff]
    exact ⟨(σ, natAsString n), Part.mem_some _, by simpa using hsim⟩
  have hle := hC (p₁ ++ p₂) (prefixWord (evalTotalSeq c X h) n) hmem
  rw [List.length_append, hp₁len, hp₂len, ← prefixComplexityNat_def] at hle; exact hle

/-- Logarithmic zero-padded wtt prefix-complexity bound: if `IsWttReduction c f` and `X` is
`false` on `[k, (Finset.range n).sup f)`, then
`K(evalTotalSeq c X h ↾ n) ≤ K(X ↾ k) + 2 * Nat.log2 n + C`. -/
theorem prefixComplexity_prefixWord_evalTotalSeq_le_two_log_of_zero_pad
    {c : Code} {f : ℕ → ℕ} (hcf : IsWttReduction c f) :
    ∃ C : ℕ, ∀ (X : ℕ → Bool) (h : IsTotalOn c X) (n k : ℕ),
      (∀ j, k ≤ j → j < (Finset.range n).sup f → X j = false) →
        prefixComplexity (prefixWord (evalTotalSeq c X h) n) ≤
          prefixComplexity (prefixWord X k) + 2 * Nat.log2 n + C := by
  obtain ⟨C₁, hC₁⟩ := prefixComplexity_prefixWord_evalTotalSeq_le_of_zero_pad hcf
  obtain ⟨C₂, hC₂⟩ := prefixComplexityNat_le_two_log
  refine ⟨C₁ + C₂, fun X h n k hpad ↦ ?_⟩
  have h1 := hC₁ X h n k hpad; have h2 := hC₂ n; omega

/-- WTT prefix-complexity bound without zero-padding: whenever `(Finset.range n).sup f ≤ m`,
`K(evalTotalSeq c X h ↾ n) ≤ K(X ↾ m) + 2 * Nat.log2 n + C`. -/
theorem prefixComplexity_prefixWord_evalTotalSeq_le
    {c : Code} {f : ℕ → ℕ} (hcf : IsWttReduction c f) :
    ∃ C : ℕ, ∀ (X : ℕ → Bool) (h : IsTotalOn c X) (n m : ℕ),
      (Finset.range n).sup f ≤ m →
        prefixComplexity (prefixWord (evalTotalSeq c X h) n) ≤
          prefixComplexity (prefixWord X m) + 2 * Nat.log2 n + C := by
  obtain ⟨C, hC⟩ := prefixComplexity_prefixWord_evalTotalSeq_le_two_log_of_zero_pad hcf
  exact ⟨C, fun X h n m hm ↦ hC X h n m fun j hmj hjf ↦ absurd (hm.trans hmj) hjf.not_ge⟩

end WttPrefixComplexity

end Computability

end
