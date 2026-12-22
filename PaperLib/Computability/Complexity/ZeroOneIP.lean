module

public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Zero-One Integer Programming Feasibility and Unconditional $\mathrm{NP}$-Completeness

Formalizes the canonical $0$-$1$ Integer Programming feasibility decision problem
(`Computability.ZeroOneIPInstance`, `Computability.zeroOneIPLanguage`), establishes its exact
bridge to real binary vectors (`PaperLib.UnitCommitment.IsBinaryVec`) and matrix-vector equality
over `ℝ`, constructs a prefix-free unary-token encoding (`Computability.encodeZeroOneIP`) via
signed-pair decompositions `z = (z.toNat : ℤ) - ((-z).toNat : ℤ)`, proves $\mathrm{NP}$ membership
(`Computability.zeroOneIPLanguage_inNP`), constructs Karp's polynomial-time reduction
`Computability.threeSATToZeroOneIP` from canonical 3-SAT, and proves unconditional
$\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the $\mathrm{P} = \mathrm{NP}$ collapse
criterion under standard Lean axioms.

## Main declarations

- **Carrier, real bridge, & witnesses**: `ZeroOneIPInstance`, `ZeroOneIPInstance.IsFeasible`,
  `ZeroOneIPInstance.HasSol`, `zeroOneIPLanguage`, `ZeroOneIPInstance.hasSol_iff_binaryVec`,
  `yesWitnessZeroOneIP`, `noWitnessZeroOneIP`, `yesWitnessZeroOneIP_mem`,
  `noWitnessZeroOneIP_not_mem`, `exists_mem_and_not_mem_zeroOneIPLanguage`.
- **Unary encoding, extractors, & $\mathrm{NP}$**: `zeroOneIPTokens`, `encodeZeroOneIP`,
  `encodeZeroOneIP_injective`, `numVars_le_length_encodeZeroOneIP`,
  `numRows_le_length_encodeZeroOneIP`, `one_add_numRows_mul_numVars_le_length_encodeZeroOneIP`,
  `matrixPos`/`matrixNeg`/`rhsPos`/`rhsNeg` and their `ComputableInPolyTime` extractors, and
  `zeroOneIPLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**: `threeSATToZeroOneIP`,
  `threeSATToZeroOneIP_mem_iff`, `computableInPolyTime_threeSATToZeroOneIP`,
  `polyTimeManyOneReducible_threeSAT_zeroOneIP`, `zeroOneIPLanguage_isNPHard`,
  `zeroOneIPLanguage_isNPComplete`, `inP_zeroOneIPLanguage_iff_eq`,
  `threeSATToZeroOneIP_satWitness_mem`, `threeSATToZeroOneIP_unsatWitness_not_mem`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Carrier, Semantics, Real Bridge, and Non-Vacuity Witnesses -/

/-- Canonical carrier for the $0$-$1$ Integer Programming feasibility problem $A x = b$,
$x \in \{0, 1\}^n$ with integer matrix `matrix : Fin numRows → Fin numVars → ℤ` and integer
right-hand side `rhs : Fin numRows → ℤ`. -/
structure ZeroOneIPInstance where
  /-- The number of binary decision variables. -/
  numVars : ℕ
  /-- The number of linear equality constraints. -/
  numRows : ℕ
  /-- The integer constraint matrix. -/
  matrix : Fin numRows → Fin numVars → ℤ
  /-- The integer right-hand side vector. -/
  rhs : Fin numRows → ℤ
  deriving DecidableEq

/-- Extensionality for `ZeroOneIPInstance`. -/
@[ext] theorem ZeroOneIPInstance.ext {I₁ I₂ : ZeroOneIPInstance}
    (hn : I₁.numVars = I₂.numVars) (hm : I₁.numRows = I₂.numRows)
    (hA : HEq I₁.matrix I₂.matrix) (hb : HEq I₁.rhs I₂.rhs) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hm hA hb; subst hn; subst hm; cases hA; cases hb; rfl

namespace ZeroOneIPInstance

/-- Feasibility of a Boolean assignment `x : Fin I.numVars → Bool` for `I : ZeroOneIPInstance`. -/
def IsFeasible (I : ZeroOneIPInstance) (x : Fin I.numVars → Bool) : Prop :=
  ∀ i : Fin I.numRows, (∑ j : Fin I.numVars, I.matrix i j * if x j then 1 else 0) = I.rhs i

lemma isFeasible_def (I : ZeroOneIPInstance) (x : Fin I.numVars → Bool) : I.IsFeasible x =
    (∀ i : Fin I.numRows, (∑ j : Fin I.numVars, I.matrix i j * if x j then 1 else 0) = I.rhs i) :=
  rfl

@[simp, grind =] lemma isFeasible_iff {I : ZeroOneIPInstance} {x : Fin I.numVars → Bool} :
    I.IsFeasible x ↔
      ∀ i : Fin I.numRows,
        (∑ j : Fin I.numVars, I.matrix i j * if x j then 1 else 0) = I.rhs i := Iff.rfl

/-- Decidability of `ZeroOneIPInstance.IsFeasible`. -/
instance instDecidableIsFeasible (I : ZeroOneIPInstance) (x : Fin I.numVars → Bool) :
    Decidable (I.IsFeasible x) :=
  inferInstanceAs (Decidable (∀ i : Fin I.numRows,
    (∑ j : Fin I.numVars, I.matrix i j * if x j then 1 else 0) = I.rhs i))

/-- Existence of a feasible $0$-$1$ solution for `I : ZeroOneIPInstance`. -/
def HasSol (I : ZeroOneIPInstance) : Prop := ∃ x : Fin I.numVars → Bool, I.IsFeasible x

lemma hasSol_def (I : ZeroOneIPInstance) :
    I.HasSol = (∃ x : Fin I.numVars → Bool, I.IsFeasible x) := rfl

@[simp, grind =] lemma hasSol_iff {I : ZeroOneIPInstance} :
    I.HasSol ↔ ∃ x : Fin I.numVars → Bool, I.IsFeasible x := Iff.rfl

/-- Decidability of `ZeroOneIPInstance.HasSol`. -/
instance instDecidableHasSol (I : ZeroOneIPInstance) : Decidable I.HasSol :=
  inferInstanceAs (Decidable (∃ x : Fin I.numVars → Bool, I.IsFeasible x))

/-- Real-vector bridge: `I : ZeroOneIPInstance` has a feasible Boolean assignment if and only if
there exists a real binary vector `x : Fin I.numVars → ℝ` (`PaperLib.UnitCommitment.IsBinaryVec x`)
solving `((Matrix.of I.matrix).map Int.cast).mulVec x = (fun i ↦ (I.rhs i : ℝ))`. -/
theorem hasSol_iff_binaryVec (I : ZeroOneIPInstance) :
    I.HasSol ↔
      ∃ x : Fin I.numVars → ℝ, PaperLib.UnitCommitment.IsBinaryVec x ∧
        ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)).mulVec x = fun i ↦ (I.rhs i : ℝ) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ if x j then 1 else 0,
      (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun j ↦ by cases x j <;> simp, ?_⟩
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
    simpa only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one,
      Int.cast_zero] using congrArg (Int.cast : ℤ → ℝ) (hx i)
  · rintro ⟨x, hxBin, hxEq⟩
    refine ⟨fun j ↦ decide (x j = 1), fun i ↦ ?_⟩
    have hx_eq (j : Fin I.numVars) :
        ((if decide (x j = 1) then (1 : ℤ) else 0 : ℤ) : ℝ) = x j := by
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hxBin j with h0 | h1 <;> simp [*]
    have hi := congrFun hxEq i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] at hi
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sum, Int.cast_mul, hx_eq]; exact hi

end ZeroOneIPInstance

/-- The canonical $0$-$1$ Integer Programming feasibility decision language. -/
def zeroOneIPLanguage : Set ZeroOneIPInstance := {I | I.HasSol}

lemma zeroOneIPLanguage_def : zeroOneIPLanguage = {I : ZeroOneIPInstance | I.HasSol} := rfl

@[simp, grind =] lemma mem_zeroOneIPLanguage_iff {I : ZeroOneIPInstance} :
    I ∈ zeroOneIPLanguage ↔ I.HasSol := Iff.rfl

/-- Concrete feasible $0$-$1$ IP witness: $x_0 + x_1 = 1$ in two binary variables. -/
def yesWitnessZeroOneIP : ZeroOneIPInstance := ⟨2, 1, fun _ _ ↦ 1, fun _ ↦ 1⟩

/-- Concrete infeasible $0$-$1$ IP witness: $x_0 = 2$ in one binary variable. -/
def noWitnessZeroOneIP : ZeroOneIPInstance := ⟨1, 1, fun _ _ ↦ 1, fun _ ↦ 2⟩

/-- `yesWitnessZeroOneIP` belongs to `zeroOneIPLanguage`. -/
theorem yesWitnessZeroOneIP_mem : yesWitnessZeroOneIP ∈ zeroOneIPLanguage :=
  ⟨fun j ↦ decide (j.val = 0), fun i ↦ by fin_cases i; decide⟩

/-- `noWitnessZeroOneIP` does not belong to `zeroOneIPLanguage`. -/
theorem noWitnessZeroOneIP_not_mem : noWitnessZeroOneIP ∉ zeroOneIPLanguage := by
  rintro ⟨x, hx⟩; dsimp only [ZeroOneIPInstance.IsFeasible, noWitnessZeroOneIP] at hx
  have h := hx 0
  rw [Finset.sum_eq_single (0 : Fin 1) (fun j _ hj ↦ absurd (Fin.ext (by omega) : j = 0) hj)
    (fun hmem ↦ absurd (Finset.mem_univ (0 : Fin 1)) hmem)] at h
  split_ifs at h <;> simp at h

/-- Non-vacuity: `zeroOneIPLanguage` contains both feasible and infeasible instances. -/
theorem exists_mem_and_not_mem_zeroOneIPLanguage :
    ∃ I₁ I₂ : ZeroOneIPInstance, I₁ ∈ zeroOneIPLanguage ∧ I₂ ∉ zeroOneIPLanguage :=
  ⟨yesWitnessZeroOneIP, noWitnessZeroOneIP, yesWitnessZeroOneIP_mem, noWitnessZeroOneIP_not_mem⟩

/-! ### Section 2: Prefix-Free Unary-Token Encoding, Extractors, and $\mathrm{NP}$ Membership -/

/-- Token stream encoding `I : ZeroOneIPInstance` as `[numVars, numRows]` followed by signed-pair
tokens `(z.toNat, (-z).toNat)` for row-major matrix entries and the right-hand side vector. -/
def zeroOneIPTokens (I : ZeroOneIPInstance) : List ℕ :=
  [I.numVars, I.numRows] ++
    ((List.finRange I.numRows).flatMap fun i ↦
      (List.finRange I.numVars).flatMap fun j ↦
        [(I.matrix i j).toNat, (-(I.matrix i j)).toNat]) ++
    ((List.finRange I.numRows).flatMap fun i ↦ [(I.rhs i).toNat, (-(I.rhs i)).toNat])

lemma zeroOneIPTokens_def (I : ZeroOneIPInstance) :
    zeroOneIPTokens I = [I.numVars, I.numRows] ++
      ((List.finRange I.numRows).flatMap fun i ↦
        (List.finRange I.numVars).flatMap fun j ↦
          [(I.matrix i j).toNat, (-(I.matrix i j)).toNat]) ++
      ((List.finRange I.numRows).flatMap fun i ↦ [(I.rhs i).toNat, (-(I.rhs i)).toNat]) := rfl

/-- Canonical prefix-free unary bit-string encoding of `I : ZeroOneIPInstance`. -/
def encodeZeroOneIP (I : ZeroOneIPInstance) : List Bool :=
  (zeroOneIPTokens I).flatMap encodeUnaryNat

lemma encodeZeroOneIP_def (I : ZeroOneIPInstance) :
    encodeZeroOneIP I = (zeroOneIPTokens I).flatMap encodeUnaryNat := rfl

private lemma matrixTokens_length (I : ZeroOneIPInstance) :
    ((List.finRange I.numRows).flatMap fun i ↦
      (List.finRange I.numVars).flatMap fun j ↦
        [(I.matrix i j).toNat, (-(I.matrix i j)).toNat]).length = 2 * I.numRows * I.numVars := by
  rw [PaperLib.Computability.length_flatMap_const (m := 2 * I.numVars) (fun i ↦ by
    rw [PaperLib.Computability.length_flatMap_const (m := 2) (fun _ ↦ rfl),
      List.length_finRange, mul_comm]),
    List.length_finRange]; ring

private lemma getD_zeroOneIPTokens_mat (I : ZeroOneIPInstance) {i j : ℕ}
    (hi : i < I.numRows) (hj : j < I.numVars) (off : ℕ) (hoff : off < 2) :
    (zeroOneIPTokens I).getD (2 + 2 * (i * I.numVars + j) + off) 0 =
      (if off = 0 then (I.matrix ⟨i, hi⟩ ⟨j, hj⟩).toNat
       else (-(I.matrix ⟨i, hi⟩ ⟨j, hj⟩)).toNat) := by
  let mat := (List.finRange I.numRows).flatMap fun r ↦
    (List.finRange I.numVars).flatMap fun c ↦ [(I.matrix r c).toNat, (-(I.matrix r c)).toNat]
  have hlt : 2 * (i * I.numVars + j) + off < mat.length := by rw [matrixTokens_length]; nlinarith
  have hrowLen : ∀ r : Fin I.numRows, ((List.finRange I.numVars).flatMap fun c ↦
      [(I.matrix r c).toNat, (-(I.matrix r c)).toNat]).length = 2 * I.numVars := fun _ ↦ by
    rw [PaperLib.Computability.length_flatMap_const (m := 2) (fun _ ↦ rfl),
      List.length_finRange, mul_comm]
  have hpre : ([I.numVars, I.numRows] : List ℕ).length = 2 := rfl
  rw [zeroOneIPTokens_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hpre]; omega), hpre,
    show 2 + 2 * (i * I.numVars + j) + off - 2 = 2 * (i * I.numVars + j) + off by omega,
    List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
    show 2 * (i * I.numVars + j) + off = i * (2 * I.numVars) + (2 * j + off) by ring,
    PaperLib.Computability.getD_flatMap_const hrowLen _ 0 (by simpa using hi) (by omega)]
  simp only [List.getElem_finRange, Fin.cast_mk]
  rw [show 2 * j + off = j * 2 + off by ring,
    PaperLib.Computability.getD_flatMap_const (m := 2) (fun _ ↦ rfl) _ 0 (by simpa using hj) hoff]
  rcases off with _ | _ | _ <;> simp at hoff ⊢

private lemma getD_zeroOneIPTokens_rhs (I : ZeroOneIPInstance) {i : ℕ}
    (hi : i < I.numRows) (off : ℕ) (hoff : off < 2) :
    (zeroOneIPTokens I).getD (2 + 2 * I.numRows * I.numVars + 2 * i + off) 0 =
      (if off = 0 then (I.rhs ⟨i, hi⟩).toNat else (-(I.rhs ⟨i, hi⟩)).toNat) := by
  let mat := (List.finRange I.numRows).flatMap fun r ↦
    (List.finRange I.numVars).flatMap fun c ↦ [(I.matrix r c).toNat, (-(I.matrix r c)).toNat]
  let rhsT := (List.finRange I.numRows).flatMap fun r ↦ [(I.rhs r).toNat, (-(I.rhs r)).toNat]
  have hmatLen : mat.length = 2 * I.numRows * I.numVars := matrixTokens_length I
  have hpre : ([I.numVars, I.numRows] : List ℕ).length = 2 := rfl
  rw [zeroOneIPTokens_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hpre]; omega), hpre,
    show 2 + 2 * I.numRows * I.numVars + 2 * i + off - 2 =
      2 * I.numRows * I.numVars + (2 * i + off) by omega,
    List.getElem?_append_right (by change mat.length ≤ _; rw [hmatLen]; omega)]
  change rhsT.getD (2 * I.numRows * I.numVars + (2 * i + off) - mat.length) 0 = _
  rw [hmatLen, show 2 * I.numRows * I.numVars + (2 * i + off) - 2 * I.numRows * I.numVars =
      i * 2 + off by omega,
    PaperLib.Computability.getD_flatMap_const (m := 2) (fun _ ↦ rfl) _ 0 (by simpa using hi) hoff]
  rcases off with _ | _ | _ <;> simp at hoff ⊢

/-- `encodeZeroOneIP` is injective on `ZeroOneIPInstance`. -/
theorem encodeZeroOneIP_injective : Function.Injective encodeZeroOneIP := by
  intro I₁ I₂ heq
  have hn : I₁.numVars = I₂.numVars := by
    have h := congrArg (fun s ↦ nthUnaryToken s 0) heq
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat] at h; exact h
  have hm : I₁.numRows = I₂.numRows := by
    have h := congrArg (fun s ↦ nthUnaryToken s 1) heq
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat] at h; exact h
  obtain ⟨n₁, m₁, A₁, b₁⟩ := I₁; obtain ⟨n₂, m₂, A₂, b₂⟩ := I₂
  dsimp only at hn hm; subst hn; subst hm
  refine ZeroOneIPInstance.ext rfl rfl (heq_of_eq (funext fun i ↦ funext fun j ↦ ?_))
    (heq_of_eq (funext fun i ↦ ?_))
  · have h0 := congrArg (fun s ↦ nthUnaryToken s (2 + 2 * (i.val * n₁ + j.val) + 0)) heq
    have h1 := congrArg (fun s ↦ nthUnaryToken s (2 + 2 * (i.val * n₁ + j.val) + 1)) heq
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat,
      getD_zeroOneIPTokens_mat ⟨n₁, m₁, A₁, b₁⟩ i.isLt j.isLt 0 (by omega),
      getD_zeroOneIPTokens_mat ⟨n₁, m₁, A₂, b₂⟩ i.isLt j.isLt 0 (by omega)] at h0
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat,
      getD_zeroOneIPTokens_mat ⟨n₁, m₁, A₁, b₁⟩ i.isLt j.isLt 1 (by omega),
      getD_zeroOneIPTokens_mat ⟨n₁, m₁, A₂, b₂⟩ i.isLt j.isLt 1 (by omega)] at h1
    rw [ite_eq_left (rfl : (0 : ℕ) = 0)] at h0; rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at h1
    change (A₁ i j).toNat = (A₂ i j).toNat at h0
    change (-A₁ i j).toNat = (-A₂ i j).toNat at h1; change A₁ i j = A₂ i j; omega
  · have h0 := congrArg (fun s ↦ nthUnaryToken s (2 + 2 * m₁ * n₁ + 2 * i.val + 0)) heq
    have h1 := congrArg (fun s ↦ nthUnaryToken s (2 + 2 * m₁ * n₁ + 2 * i.val + 1)) heq
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat,
      getD_zeroOneIPTokens_rhs ⟨n₁, m₁, A₁, b₁⟩ i.isLt 0 (by omega),
      getD_zeroOneIPTokens_rhs ⟨n₁, m₁, A₂, b₂⟩ i.isLt 0 (by omega)] at h0
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat,
      getD_zeroOneIPTokens_rhs ⟨n₁, m₁, A₁, b₁⟩ i.isLt 1 (by omega),
      getD_zeroOneIPTokens_rhs ⟨n₁, m₁, A₂, b₂⟩ i.isLt 1 (by omega)] at h1
    rw [ite_eq_left (rfl : (0 : ℕ) = 0)] at h0; rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at h1
    change (b₁ i).toNat = (b₂ i).toNat at h0
    change (-b₁ i).toNat = (-b₂ i).toNat at h1; change b₁ i = b₂ i; omega

private lemma length_le_length_flatMap_encodeUnaryNat (ts : List ℕ) :
    ts.length ≤ (ts.flatMap encodeUnaryNat).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons]; omega

/-- The bit-length of `encodeZeroOneIP I` bounds `I.numVars`. -/
theorem numVars_le_length_encodeZeroOneIP (I : ZeroOneIPInstance) :
    I.numVars ≤ (encodeZeroOneIP I).length := by
  rw [encodeZeroOneIP_def, zeroOneIPTokens_def]
  simp only [List.cons_append, List.flatMap_cons, List.length_append, length_encodeUnaryNat]; omega

/-- The bit-length of `encodeZeroOneIP I` bounds `I.numRows`. -/
theorem numRows_le_length_encodeZeroOneIP (I : ZeroOneIPInstance) :
    I.numRows ≤ (encodeZeroOneIP I).length := by
  rw [encodeZeroOneIP_def, zeroOneIPTokens_def]
  simp only [List.cons_append, List.flatMap_cons, List.length_append, length_encodeUnaryNat]; omega

/-- The bit-length of `encodeZeroOneIP I` is at least `1 + I.numRows * I.numVars`. -/
theorem one_add_numRows_mul_numVars_le_length_encodeZeroOneIP (I : ZeroOneIPInstance) :
    1 + I.numRows * I.numVars ≤ (encodeZeroOneIP I).length := by
  have hlen := length_le_length_flatMap_encodeUnaryNat (zeroOneIPTokens I)
  have htok : (zeroOneIPTokens I).length = 2 + 2 * (I.numRows * I.numVars) + 2 * I.numRows := by
    rw [zeroOneIPTokens_def, List.length_append, List.length_append, matrixTokens_length]
    have hrhs : ((List.finRange I.numRows).flatMap fun i ↦
        [(I.rhs i).toNat, (-(I.rhs i)).toNat]).length = 2 * I.numRows := by
      rw [PaperLib.Computability.length_flatMap_const (m := 2) (fun _ ↦ rfl),
        List.length_finRange, mul_comm]
    rw [hrhs]; simp [Nat.mul_assoc]
  rw [← encodeZeroOneIP_def] at hlen; omega

namespace ZeroOneIPInstance

/-- Positive part `(I.matrix i j).toNat` of matrix entry `(i, j)` (`0` if out of bounds). -/
def matrixPos (I : ZeroOneIPInstance) (i j : ℕ) : ℕ :=
  if h : i < I.numRows ∧ j < I.numVars then (I.matrix ⟨i, h.1⟩ ⟨j, h.2⟩).toNat else 0

/-- Negative part `(-(I.matrix i j)).toNat` of matrix entry `(i, j)` (`0` if out of bounds). -/
def matrixNeg (I : ZeroOneIPInstance) (i j : ℕ) : ℕ :=
  if h : i < I.numRows ∧ j < I.numVars then (-(I.matrix ⟨i, h.1⟩ ⟨j, h.2⟩)).toNat else 0

/-- Positive part `(I.rhs i).toNat` of right-hand side entry `i` (`0` if out of bounds). -/
def rhsPos (I : ZeroOneIPInstance) (i : ℕ) : ℕ :=
  if h : i < I.numRows then (I.rhs ⟨i, h⟩).toNat else 0

/-- Negative part `(-(I.rhs i)).toNat` of right-hand side entry `i` (`0` if out of bounds). -/
def rhsNeg (I : ZeroOneIPInstance) (i : ℕ) : ℕ :=
  if h : i < I.numRows then (-(I.rhs ⟨i, h⟩)).toNat else 0

lemma matrixPos_def (I : ZeroOneIPInstance) (i j : ℕ) : I.matrixPos i j =
    if h : i < I.numRows ∧ j < I.numVars then (I.matrix ⟨i, h.1⟩ ⟨j, h.2⟩).toNat else 0 := rfl

lemma matrixNeg_def (I : ZeroOneIPInstance) (i j : ℕ) : I.matrixNeg i j =
    if h : i < I.numRows ∧ j < I.numVars then (-(I.matrix ⟨i, h.1⟩ ⟨j, h.2⟩)).toNat else 0 := rfl

lemma rhsPos_def (I : ZeroOneIPInstance) (i : ℕ) :
    I.rhsPos i = if h : i < I.numRows then (I.rhs ⟨i, h⟩).toNat else 0 := rfl

lemma rhsNeg_def (I : ZeroOneIPInstance) (i : ℕ) :
    I.rhsNeg i = if h : i < I.numRows then (-(I.rhs ⟨i, h⟩)).toNat else 0 := rfl

@[simp, grind =] lemma matrixPos_of_lt {I : ZeroOneIPInstance} {i j : ℕ}
    (hi : i < I.numRows) (hj : j < I.numVars) :
    I.matrixPos i j = (I.matrix ⟨i, hi⟩ ⟨j, hj⟩).toNat := dite_eq_left ⟨hi, hj⟩

@[simp, grind =] lemma matrixNeg_of_lt {I : ZeroOneIPInstance} {i j : ℕ}
    (hi : i < I.numRows) (hj : j < I.numVars) :
    I.matrixNeg i j = (-(I.matrix ⟨i, hi⟩ ⟨j, hj⟩)).toNat := dite_eq_left ⟨hi, hj⟩

@[simp, grind =] lemma rhsPos_of_lt {I : ZeroOneIPInstance} {i : ℕ} (hi : i < I.numRows) :
    I.rhsPos i = (I.rhs ⟨i, hi⟩).toNat := dite_eq_left hi

@[simp, grind =] lemma rhsNeg_of_lt {I : ZeroOneIPInstance} {i : ℕ} (hi : i < I.numRows) :
    I.rhsNeg i = (-(I.rhs ⟨i, hi⟩)).toNat := dite_eq_left hi
end ZeroOneIPInstance

open PaperLib.Computability PaperLib.Computability.PolyCombinators

private theorem zeroOneIP_encode_raw :
    ComputableInPolyTime encodeZeroOneIP (id : List Bool → List Bool) encodeZeroOneIP :=
  computableInPolyTime_encode_raw encodeZeroOneIP

private lemma nthUnaryToken_encodeZeroOneIP (I : ZeroOneIPInstance) (r : ℕ) :
    nthUnaryToken (encodeZeroOneIP I) r = (zeroOneIPTokens I).getD r 0 := by
  rw [encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat]

private lemma getD_zeroOneIPTokens_mat_ite (I : ZeroOneIPInstance) (i j off : ℕ) (hoff : off < 2) :
    (if i < I.numRows ∧ j < I.numVars then
        (zeroOneIPTokens I).getD (2 + 2 * (i * I.numVars + j) + off) 0 else 0) =
      if off = 0 then I.matrixPos i j else I.matrixNeg i j := by
  by_cases hc : i < I.numRows ∧ j < I.numVars
  · rw [ite_eq_left hc, getD_zeroOneIPTokens_mat I hc.left hc.right off hoff,
      ZeroOneIPInstance.matrixPos_of_lt hc.left hc.right,
      ZeroOneIPInstance.matrixNeg_of_lt hc.left hc.right]
  · rw [ite_eq_right hc, ZeroOneIPInstance.matrixPos_def, ZeroOneIPInstance.matrixNeg_def,
      dite_eq_right hc, dite_eq_right hc, ite_self]

private lemma getD_zeroOneIPTokens_rhs_ite (I : ZeroOneIPInstance) (i off : ℕ) (hoff : off < 2) :
    (if i < I.numRows then
        (zeroOneIPTokens I).getD (2 + 2 * I.numRows * I.numVars + 2 * i + off) 0 else 0) =
      if off = 0 then I.rhsPos i else I.rhsNeg i := by
  by_cases hi : i < I.numRows
  · rw [ite_eq_left hi, getD_zeroOneIPTokens_rhs I hi off hoff,
      ZeroOneIPInstance.rhsPos_of_lt hi, ZeroOneIPInstance.rhsNeg_of_lt hi]
  · rw [ite_eq_right hi, ZeroOneIPInstance.rhsPos_def, ZeroOneIPInstance.rhsNeg_def,
      dite_eq_right hi, dite_eq_right hi, ite_self]

/-- Extracting `I.numVars` (in unary) from `encodeZeroOneIP I` is computable in poly time. -/
theorem computableInPolyTime_numVars_zeroOneIP :
    ComputableInPolyTime encodeZeroOneIP unaryUnit (fun I ↦ I.numVars) :=
  ((zeroOneIP_encode_raw.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun I ↦
    nthUnaryToken_encodeZeroOneIP I 0

/-- Extracting `I.numRows` (in unary) from `encodeZeroOneIP I` is computable in poly time. -/
theorem computableInPolyTime_numRows_zeroOneIP :
    ComputableInPolyTime encodeZeroOneIP unaryUnit (fun I ↦ I.numRows) :=
  ((zeroOneIP_encode_raw.prodMk (pconst 1)).comp computableInPolyTime_nthUnaryToken).of_eq fun I ↦
    nthUnaryToken_encodeZeroOneIP I 1

private theorem zeroOneIP_matTok_poly (off : ℕ) (hoff : off < 2) :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit)
      unaryUnit (fun q : (ZeroOneIPInstance × ℕ) × ℕ ↦
        if off = 0 then q.1.1.matrixPos q.1.2 q.2 else q.1.1.matrixNeg q.1.2 q.2) := by
  let e := encodeProdList (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit
  have hI : ComputableInPolyTime e encodeZeroOneIP (fun q ↦ q.1.1) := pfst.comp pfst
  have hi : ComputableInPolyTime e unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj : ComputableInPolyTime e unaryUnit (fun q ↦ q.2) := psnd
  have hn : ComputableInPolyTime e unaryUnit (fun q ↦ q.1.1.numVars) :=
    hI.comp computableInPolyTime_numVars_zeroOneIP
  have hm : ComputableInPolyTime e unaryUnit (fun q ↦ q.1.1.numRows) :=
    hI.comp computableInPolyTime_numRows_zeroOneIP
  have hidx := padd (padd (pconst 2) (pmul (pconst 2) (padd (pmul hi hn) hj))) (pconst off)
  have htok := ((hI.comp zeroOneIP_encode_raw).prodMk hidx).comp computableInPolyTime_nthUnaryToken
  exact (ComputableInPolyTime.ite ((plt hi hm).and (plt hj hn)) htok (pconst 0)).of_eq
    fun ⟨⟨I, i⟩, j⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [nthUnaryToken_encodeZeroOneIP]
      simpa [Bool.and_eq_true, decide_eq_true_eq] using getD_zeroOneIPTokens_mat_ite I i j off hoff

private theorem zeroOneIP_rhsTok_poly (off : ℕ) (hoff : off < 2) :
    ComputableInPolyTime (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit
      (fun p : ZeroOneIPInstance × ℕ ↦ if off = 0 then p.1.rhsPos p.2 else p.1.rhsNeg p.2) := by
  let e := encodeProdList encodeZeroOneIP unaryUnit
  have hI : ComputableInPolyTime e encodeZeroOneIP (fun p ↦ p.1) := pfst
  have hi : ComputableInPolyTime e unaryUnit (fun p ↦ p.2) := psnd
  have hn : ComputableInPolyTime e unaryUnit (fun p ↦ p.1.numVars) :=
    hI.comp computableInPolyTime_numVars_zeroOneIP
  have hm : ComputableInPolyTime e unaryUnit (fun p ↦ p.1.numRows) :=
    hI.comp computableInPolyTime_numRows_zeroOneIP
  have hidx := padd (padd (padd (pconst 2) (pmul (pmul (pconst 2) hm) hn)) (pmul (pconst 2) hi))
    (pconst off)
  have htok := ((hI.comp zeroOneIP_encode_raw).prodMk hidx).comp computableInPolyTime_nthUnaryToken
  exact (ComputableInPolyTime.ite (plt hi hm) htok (pconst 0)).of_eq fun ⟨I, i⟩ ↦ by
    dsimp only [Function.comp_apply]
    rw [nthUnaryToken_encodeZeroOneIP]
    simpa [decide_eq_true_eq] using getD_zeroOneIPTokens_rhs_ite I i off hoff

/-- Extracting `I.matrixPos i j` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_matrixPos_zeroOneIP :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ q.1.1.matrixPos q.1.2 q.2) :=
  zeroOneIP_matTok_poly 0 (by omega)

/-- Extracting `I.matrixNeg i j` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_matrixNeg_zeroOneIP :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ q.1.1.matrixNeg q.1.2 q.2) :=
  zeroOneIP_matTok_poly 1 (by omega)

/-- Extracting `I.rhsPos i` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_rhsPos_zeroOneIP :
    ComputableInPolyTime (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit
      (fun p ↦ p.1.rhsPos p.2) :=
  zeroOneIP_rhsTok_poly 0 (by omega)

/-- Extracting `I.rhsNeg i` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_rhsNeg_zeroOneIP :
    ComputableInPolyTime (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit
      (fun p ↦ p.1.rhsNeg p.2) :=
  zeroOneIP_rhsTok_poly 1 (by omega)

private lemma sum_map_range_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem rowSum_poly (offM offR : ℕ) (hM : offM < 2) (hR : offR < 2) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeZeroOneIP (id : List Bool → List Bool)) unaryUnit)
      encodeBinaryNat
      (fun q : (ZeroOneIPInstance × List Bool) × ℕ ↦
        ((List.range q.fst.fst.numVars).map fun j ↦
          if q.fst.snd.getD j false then
            (if offM = 0 then q.fst.fst.matrixPos q.snd j else q.fst.fst.matrixNeg q.snd j)
          else 0).sum +
        (if offR = 0 then q.fst.fst.rhsPos q.snd else q.fst.fst.rhsNeg q.snd)) := by
  let eQ := encodeProdList (encodeProdList encodeZeroOneIP (id : List Bool → List Bool)) unaryUnit
  let eJ := encodeProdList eQ unaryUnit
  have hI : ComputableInPolyTime eQ encodeZeroOneIP (fun q ↦ q.1.1) := pfst.comp pfst
  have hi : ComputableInPolyTime eQ unaryUnit (fun q ↦ q.2) := psnd
  have hn : ComputableInPolyTime eQ unaryUnit (fun q ↦ q.1.1.numVars) :=
    hI.comp computableInPolyTime_numVars_zeroOneIP
  have hIJ : ComputableInPolyTime eJ encodeZeroOneIP (fun r ↦ r.1.1.1) := pfst.comp hI
  have hwJ : ComputableInPolyTime eJ (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hiJ : ComputableInPolyTime eJ unaryUnit (fun r ↦ r.1.2) := pfst.comp hi
  have hjJ : ComputableInPolyTime eJ unaryUnit (fun r ↦ r.2) := psnd
  have hterm : ComputableInPolyTime eJ encodeBinaryNat (fun r ↦
      if r.1.1.2.getD r.2 false then
        (if offM = 0 then r.1.1.1.matrixPos r.1.2 r.2 else r.1.1.1.matrixNeg r.1.2 r.2)
      else 0) :=
    ComputableInPolyTime.ite (pget_d hwJ hjJ)
      ((((hIJ.prodMk hiJ).prodMk hjJ).comp (zeroOneIP_matTok_poly offM hM)).comp
        computableInPolyTime_unary_to_bin)
      (pconst 0)
  have hsum : ComputableInPolyTime eQ encodeBinaryNat (fun q ↦
      ∑ j ∈ Finset.range q.1.1.numVars,
        if q.1.2.getD j false then
          (if offM = 0 then q.1.1.matrixPos q.2 j else q.1.1.matrixNeg q.2 j)
        else 0) :=
    computableInPolyTime_sum_range_binNat hn hterm
  have hrhs : ComputableInPolyTime eQ encodeBinaryNat (fun q ↦
      if offR = 0 then q.1.1.rhsPos q.2 else q.1.1.rhsNeg q.2) :=
    ((hI.prodMk hi).comp (zeroOneIP_rhsTok_poly offR hR)).comp computableInPolyTime_unary_to_bin
  exact ((hsum.prodMk hrhs).comp computableInPolyTime_add_bin).of_eq fun q ↦ by
    dsimp only [Function.comp_apply]
    rw [sum_map_range_eq_finset_sum]

/-- `zeroOneIPLanguage` belongs to `InNP encodeZeroOneIP`. -/
theorem zeroOneIPLanguage_inNP : InNP encodeZeroOneIP zeroOneIPLanguage := by
  let V : ZeroOneIPInstance × List Bool → Bool := fun p ↦
    (List.range p.fst.numRows).all fun i ↦
      (((List.range p.fst.numVars).map fun j ↦
          if p.snd.getD j false then p.fst.matrixPos i j else 0).sum + p.fst.rhsNeg i) ==
      (((List.range p.fst.numVars).map fun j ↦
          if p.snd.getD j false then p.fst.matrixNeg i j else 0).sum + p.fst.rhsPos i)
  have hV : ComputableInPolyTime
      (encodeProdList encodeZeroOneIP (id : List Bool → List Bool)) encodeBool V := by
    have hm : ComputableInPolyTime (encodeProdList encodeZeroOneIP (id : List Bool → List Bool))
        unaryUnit (fun p ↦ p.1.numRows) := pfst.comp computableInPolyTime_numRows_zeroOneIP
    have hchk := ((rowSum_poly 0 1 (by omega) (by omega)).prodMk
      (rowSum_poly 1 0 (by omega) (by omega))).comp computableInPolyTime_eq_bin
    exact (hm.forall_lt hchk).of_eq fun p ↦ by
      dsimp only [V]
      refine congrArg (List.all (List.range p.1.numRows)) (funext fun i ↦ ?_)
      dsimp only [Function.comp_apply]
      by_cases h : ((List.range p.1.numVars).map fun j ↦
            if p.2.getD j false then p.1.matrixPos i j else 0).sum + p.1.rhsNeg i =
          ((List.range p.1.numVars).map fun j ↦
            if p.2.getD j false then p.1.matrixNeg i j else 0).sum + p.1.rhsPos i
      · exact (decide_eq_true h).trans (beq_iff_eq.mpr h).symm
      · exact (decide_eq_false h).trans (beq_eq_false_iff_ne.mpr h).symm
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun I ↦ ?_⟩
  simp only [V, mem_zeroOneIPLanguage_iff, ZeroOneIPInstance.hasSol_iff,
    ZeroOneIPInstance.isFeasible_iff, Polynomial.eval_X, List.all_eq_true, List.mem_range,
    beq_iff_eq, sum_map_range_eq_finset_sum]
  have hrowEq (w : List Bool) (i : Fin I.numRows) :
      ((∑ j : Fin I.numVars, I.matrix i j * if w.getD j.val false then 1 else 0) = I.rhs i) ↔
        ((∑ j ∈ Finset.range I.numVars,
            if w.getD j false then I.matrixPos i.val j else 0) + I.rhsNeg i.val =
          (∑ j ∈ Finset.range I.numVars,
            if w.getD j false then I.matrixNeg i.val j else 0) + I.rhsPos i.val) := by
    have hsplit : (∑ j : Fin I.numVars, I.matrix i j * if w.getD j.val false then 1 else 0) =
        ((∑ j ∈ Finset.range I.numVars, if w.getD j false then I.matrixPos i.val j else 0 : ℕ) : ℤ)
          - ((∑ j ∈ Finset.range I.numVars,
              if w.getD j false then I.matrixNeg i.val j else 0 : ℕ) : ℤ) := by
      have hterm : ∀ j : Fin I.numVars,
          I.matrix i j * (if w.getD j.val false then (1 : ℤ) else 0) =
          ((if w.getD j.val false then I.matrixPos i.val j.val else 0 : ℕ) : ℤ) -
            ((if w.getD j.val false then I.matrixNeg i.val j.val else 0 : ℕ) : ℤ) := fun j ↦ by
        rw [ZeroOneIPInstance.matrixPos_of_lt i.isLt j.isLt,
          ZeroOneIPInstance.matrixNeg_of_lt i.isLt j.isLt]
        cases w.getD j.val false <;> simp
      simp_rw [hterm, Finset.sum_sub_distrib, ← Nat.cast_sum]
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hrhs_eq : I.rhs i = ((I.rhsPos i.val : ℕ) : ℤ) - ((I.rhsNeg i.val : ℕ) : ℤ) := by
      rw [ZeroOneIPInstance.rhsPos_of_lt i.isLt, ZeroOneIPInstance.rhsNeg_of_lt i.isLt, Fin.eta]
      omega
    rw [hsplit, hrhs_eq]; constructor <;> intro h <;> omega
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(List.finRange I.numVars).map x, ?_, fun i hi ↦ ?_⟩
    · simp only [List.length_map, List.length_finRange]; exact numVars_le_length_encodeZeroOneIP I
    · have hget (j : Fin I.numVars) : ((List.finRange I.numVars).map x).getD j.val false = x j :=
        getD_map_finRange x false j.isLt
      exact (hrowEq ((List.finRange I.numVars).map x) ⟨i, hi⟩).mp
        (by simpa [hget] using hx ⟨i, hi⟩)
  · rintro ⟨w, _, hw⟩
    exact ⟨fun j ↦ w.getD j.val false, fun i ↦ (hrowEq w i).mpr (hw i.val i.isLt)⟩

/-! ### Section 3: Karp Reduction `threeSATToZeroOneIP` and Unconditional $\mathrm{NP}$-Completeness
-/

/-- Canonical polynomial-time Karp reduction from 3-SAT (`ThreeSATInstance`) to $0$-$1$ Integer
Programming (`ZeroOneIPInstance`): introduces one binary variable per Boolean variable and two
binary slack variables per clause to linearize `satCount c τ ≥ 1` as `satCount c τ + s₀ + s₁ = 3`.
-/
def threeSATToZeroOneIP (Φ : ThreeSATInstance) : ZeroOneIPInstance where
  numVars := Φ.numVars + 2 * Φ.clauses.length
  numRows := Φ.clauses.length
  matrix i u :=
    if hu : u.val < Φ.numVars then
      let c := Φ.clauses[i.val]'i.isLt
      let v : Fin Φ.numVars := ⟨u.val, hu⟩
      (if v = c.1.1 then if c.1.2 then 1 else -1 else 0) +
        (if v = c.2.1.1 then if c.2.1.2 then 1 else -1 else 0) +
        (if v = c.2.2.1 then if c.2.2.2 then 1 else -1 else 0)
    else
      let d := u.val - Φ.numVars
      if d = 2 * i.val ∨ d = 2 * i.val + 1 then 1 else 0
  rhs i :=
    let c := Φ.clauses[i.val]'i.isLt
    (3 : ℤ) - (if c.1.2 then 0 else 1) - (if c.2.1.2 then 0 else 1) -
      (if c.2.2.2 then 0 else 1)

private lemma threeSATToZeroOneIP_matrix_of_lt (Φ : ThreeSATInstance)
    (i : Fin (threeSATToZeroOneIP Φ).numRows)
    (u : Fin (threeSATToZeroOneIP Φ).numVars) (hu : u.val < Φ.numVars) :
    (threeSATToZeroOneIP Φ).matrix i u =
      let c := Φ.clauses[i.val]'i.isLt; let v : Fin Φ.numVars := ⟨u.val, hu⟩
      (if v = c.1.1 then if c.1.2 then 1 else -1 else 0) +
        (if v = c.2.1.1 then if c.2.1.2 then 1 else -1 else 0) +
        (if v = c.2.2.1 then if c.2.2.2 then 1 else -1 else 0) := dite_eq_left hu

private lemma threeSATToZeroOneIP_matrix_of_ge (Φ : ThreeSATInstance)
    (i : Fin (threeSATToZeroOneIP Φ).numRows)
    (u : Fin (threeSATToZeroOneIP Φ).numVars) (hu : ¬ u.val < Φ.numVars) :
    (threeSATToZeroOneIP Φ).matrix i u =
      if u.val - Φ.numVars = 2 * i.val ∨ u.val - Φ.numVars = 2 * i.val + 1 then 1 else 0 :=
  dite_eq_right hu

private def satCount {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) : ℤ :=
  (if τ c.1.1 = c.1.2 then 1 else 0) + (if τ c.2.1.1 = c.2.1.2 then 1 else 0) +
    (if τ c.2.2.1 = c.2.2.2 then 1 else 0)

private lemma lit_sum_eq {n : ℕ} (v₀ : Fin n) (pol : Bool) (τ : Fin n → Bool) :
    (∑ v : Fin n, (if v = v₀ then (if pol then (1 : ℤ) else -1) else 0) *
      (if τ v then 1 else 0)) + (if pol then 0 else 1) = if τ v₀ = pol then 1 else 0 := by
  have hsingle : ∀ v : Fin n,
      (if v = v₀ then (if pol then (1 : ℤ) else -1) else 0) * (if τ v then 1 else 0) =
        if v = v₀ then (if pol then (if τ v₀ then 1 else 0) else -(if τ v₀ then 1 else 0))
        else 0 := fun v ↦ by
    by_cases hv : v = v₀; · subst hv; cases pol <;> cases τ v <;> simp
    · simp [hv]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ]; cases τ v₀ <;> cases pol <;> simp

private lemma row_lt (Φ : ThreeSATInstance) (i : Fin (threeSATToZeroOneIP Φ).numRows) :
    i.val < Φ.clauses.length := i.isLt

private lemma slk0_lt (Φ : ThreeSATInstance) (i : Fin (threeSATToZeroOneIP Φ).numRows) :
    Φ.numVars + 2 * i.val < (threeSATToZeroOneIP Φ).numVars := by
  have := row_lt Φ i; change Φ.numVars + 2 * i.val < Φ.numVars + 2 * Φ.clauses.length; omega

private lemma slk1_lt (Φ : ThreeSATInstance) (i : Fin (threeSATToZeroOneIP Φ).numRows) :
    Φ.numVars + 2 * i.val + 1 < (threeSATToZeroOneIP Φ).numVars := by
  have := row_lt Φ i; change Φ.numVars + 2 * i.val + 1 < Φ.numVars + 2 * Φ.clauses.length; omega

private lemma threeSATToZeroOneIP_row_eq_iff (Φ : ThreeSATInstance)
    (y : Fin (threeSATToZeroOneIP Φ).numVars → Bool)
    (i : Fin (threeSATToZeroOneIP Φ).numRows) :
    ((∑ u : Fin (threeSATToZeroOneIP Φ).numVars,
        (threeSATToZeroOneIP Φ).matrix i u * if y u then 1 else 0) =
      (threeSATToZeroOneIP Φ).rhs i) ↔
      satCount (Φ.clauses[i.val]'(row_lt Φ i))
          (fun v ↦ y ⟨v.val, by change v.val < Φ.numVars + 2 * _; omega⟩) +
        (if y ⟨Φ.numVars + 2 * i.val, slk0_lt Φ i⟩ then 1 else 0) +
        (if y ⟨Φ.numVars + 2 * i.val + 1, slk1_lt Φ i⟩ then 1 else 0) = 3 := by
  let c := Φ.clauses[i.val]'(row_lt Φ i)
  let uOf (u : Fin (Φ.numVars + 2 * Φ.clauses.length)) : Fin (threeSATToZeroOneIP Φ).numVars :=
    ⟨u.val, by change u.val < Φ.numVars + 2 * Φ.clauses.length; exact u.isLt⟩
  let τ : Fin Φ.numVars → Bool := fun v ↦ y ⟨v.val, by change v.val < Φ.numVars + 2 * _; omega⟩
  have hsum_eq : (∑ u : Fin (threeSATToZeroOneIP Φ).numVars,
        (threeSATToZeroOneIP Φ).matrix i u * if y u then 1 else 0) =
      ∑ u : Fin (Φ.numVars + 2 * Φ.clauses.length),
        (threeSATToZeroOneIP Φ).matrix i (uOf u) * if y (uOf u) then 1 else 0 := rfl
  rw [hsum_eq, Fin.sum_univ_add (a := Φ.numVars) (b := 2 * Φ.clauses.length)]
  have hvar : (∑ v : Fin Φ.numVars, (threeSATToZeroOneIP Φ).matrix i
        (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) *
        if y (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) then 1 else 0) =
      satCount c τ - (if c.1.2 then 0 else 1) - (if c.2.1.2 then 0 else 1) -
        (if c.2.2.2 then 0 else 1) := by
    have hterm (v : Fin Φ.numVars) :
        (threeSATToZeroOneIP Φ).matrix i (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) *
            (if y (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) then 1 else 0) =
          (if v = c.1.1 then if c.1.2 then 1 else -1 else 0) * (if τ v then 1 else 0) +
            (if v = c.2.1.1 then if c.2.1.2 then 1 else -1 else 0) * (if τ v then 1 else 0) +
            (if v = c.2.2.1 then if c.2.2.2 then 1 else -1 else 0) * (if τ v then 1 else 0) := by
      rw [threeSATToZeroOneIP_matrix_of_lt Φ i (uOf _) (by simp [uOf])]
      have hv : (⟨(uOf (Fin.castAdd (2 * Φ.clauses.length) v)).val,
          (by simp [uOf] : (uOf (Fin.castAdd (2 * Φ.clauses.length) v)).val < Φ.numVars)⟩ :
          Fin Φ.numVars) = v := Fin.ext rfl
      have hy : y (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) = τ v := rfl
      rw [hv, hy]; simp only [add_mul]; rfl
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 := lit_sum_eq c.1.1 c.1.2 τ; have h2 := lit_sum_eq c.2.1.1 c.2.1.2 τ
    have h3 := lit_sum_eq c.2.2.1 c.2.2.2 τ; dsimp only [satCount]; omega
  have hslk : (∑ s : Fin (2 * Φ.clauses.length), (threeSATToZeroOneIP Φ).matrix i
        (uOf (Fin.natAdd Φ.numVars s)) * if y (uOf (Fin.natAdd Φ.numVars s)) then 1 else 0) =
      (if y ⟨Φ.numVars + 2 * i.val, slk0_lt Φ i⟩ then 1 else 0) +
        (if y ⟨Φ.numVars + 2 * i.val + 1, slk1_lt Φ i⟩ then 1 else 0) := by
    have hterm (s : Fin (2 * Φ.clauses.length)) : (threeSATToZeroOneIP Φ).matrix i
          (uOf (Fin.natAdd Φ.numVars s)) * (if y (uOf (Fin.natAdd Φ.numVars s)) then 1 else 0) =
        if s.val = 2 * i.val ∨ s.val = 2 * i.val + 1 then
          (if y (uOf (Fin.natAdd Φ.numVars s)) then 1 else 0) else 0 := by
      rw [threeSATToZeroOneIP_matrix_of_ge Φ i (uOf _) (by simp [uOf])]
      simp only [uOf, Fin.val_natAdd, add_tsub_cancel_left]; split_ifs <;> simp
    simp_rw [hterm]
    have hi2 := row_lt Φ i
    let s₀ : Fin (2 * Φ.clauses.length) := ⟨2 * i.val, by omega⟩
    let s₁ : Fin (2 * Φ.clauses.length) := ⟨2 * i.val + 1, by omega⟩
    have hne : s₁ ≠ s₀ := by simp [s₀, s₁, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s₁⟩)]
    have hzero : ∑ s ∈ (Finset.univ.erase s₀).erase s₁,
        (if s.val = 2 * i.val ∨ s.val = 2 * i.val + 1 then
          (if y (uOf (Fin.natAdd Φ.numVars s)) then (1 : ℤ) else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at hs
      simp [show s.val ≠ 2 * i.val from fun h ↦ hs.2.1 (Fin.ext h),
        show s.val ≠ 2 * i.val + 1 from fun h ↦ hs.1 (Fin.ext h)]
    have h0 : (if s₀.val = 2 * i.val ∨ s₀.val = 2 * i.val + 1 then
        if y (uOf (Fin.natAdd Φ.numVars s₀)) then (1 : ℤ) else 0 else 0) =
        if y ⟨Φ.numVars + 2 * i.val, slk0_lt Φ i⟩ then 1 else 0 := by simp [s₀, uOf]
    have h1 : (if s₁.val = 2 * i.val ∨ s₁.val = 2 * i.val + 1 then
        if y (uOf (Fin.natAdd Φ.numVars s₁)) then (1 : ℤ) else 0 else 0) =
        if y ⟨Φ.numVars + 2 * i.val + 1, slk1_lt Φ i⟩ then 1 else 0 := by
      simp only [s₁, uOf, Fin.val_natAdd, or_true, ↓reduceIte]
      have hy1 : y ⟨Φ.numVars + (2 * i.val + 1), by
          change Φ.numVars + (2 * i.val + 1) < Φ.numVars + 2 * Φ.clauses.length; omega⟩ =
          y ⟨Φ.numVars + 2 * i.val + 1, slk1_lt Φ i⟩ :=
        congrArg y (Fin.ext (Nat.add_assoc Φ.numVars (2 * i.val) 1).symm)
      exact if_congr (iff_of_eq (congrArg (· = true) hy1)) rfl rfl
    rw [hzero, add_zero, h0, h1]
  rw [hvar, hslk]; dsimp only [threeSATToZeroOneIP, c, τ]; constructor <;> intro h <;> omega

/-- Exact Karp soundness and completeness: `threeSATToZeroOneIP Φ ∈ zeroOneIPLanguage` if and only
if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToZeroOneIP_mem_iff (Φ : ThreeSATInstance) :
    threeSATToZeroOneIP Φ ∈ zeroOneIPLanguage ↔ Φ ∈ threeSATLanguage := by
  simp only [mem_zeroOneIPLanguage_iff, ZeroOneIPInstance.hasSol_iff,
    ZeroOneIPInstance.isFeasible_iff, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun v ↦ y ⟨v.val, by change v.val < Φ.numVars + 2 * _; omega⟩, fun c hc ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hrow := (threeSATToZeroOneIP_row_eq_iff Φ y ⟨i, hi⟩).mp (hy ⟨i, hi⟩)
    by_contra hnsat; simp only [ThreeSATClause.satisfies_iff, not_or] at hnsat
    have hcnt : satCount (Φ.clauses[i]'hi)
        (fun v ↦ y ⟨v.val, by change v.val < Φ.numVars + 2 * _; omega⟩) = 0 := by
      simp [satCount, hnsat.1, hnsat.2.1, hnsat.2.2]
    change satCount (Φ.clauses[i]'hi) _ + _ + _ = 3 at hrow
    rw [hcnt] at hrow; split_ifs at hrow <;> omega
  · rintro ⟨τ, hτ⟩
    let y : Fin (threeSATToZeroOneIP Φ).numVars → Bool := fun u ↦
      if hu : u.val < Φ.numVars then τ ⟨u.val, hu⟩
      else let d := u.val - Φ.numVars
        if hj : d / 2 < Φ.clauses.length then
          let k : ℤ := satCount (Φ.clauses[d / 2]'hj) τ
          if d % 2 = 0 then decide (k ≤ 2) else decide (k ≤ 1)
        else false
    refine ⟨y, fun i ↦ (threeSATToZeroOneIP_row_eq_iff Φ y i).mpr ?_⟩
    have hi : i.val < Φ.clauses.length := row_lt Φ i
    have hτ_eq : (fun v : Fin Φ.numVars ↦
        y ⟨v.val, by change v.val < Φ.numVars + 2 * _; omega⟩) = τ :=
      funext fun v ↦ dite_eq_left v.isLt
    have hd0 : (Φ.numVars + 2 * i.val - Φ.numVars) / 2 = i.val := by omega
    have hd1 : (Φ.numVars + 2 * i.val + 1 - Φ.numVars) / 2 = i.val := by omega
    have hy0 : y ⟨Φ.numVars + 2 * i.val, slk0_lt Φ i⟩ =
        decide (satCount (Φ.clauses[i.val]'(row_lt Φ i)) τ ≤ 2) := by
      dsimp only [y]; rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left (by omega)]
      simp_rw [hd0]
    have hy1 : y ⟨Φ.numVars + 2 * i.val + 1, slk1_lt Φ i⟩ =
        decide (satCount (Φ.clauses[i.val]'(row_lt Φ i)) τ ≤ 1) := by
      dsimp only [y]
      rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_right (by omega)]; simp_rw [hd1]
    rw [hτ_eq, hy0, hy1]
    have hsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[i.val]'(row_lt Φ i))
      (List.getElem_mem hi))
    dsimp only [satCount] at *; rcases hsat with h | h | h <;> simp [h] <;> split_ifs <;> omega

private def threeSATTokList (Φ : ThreeSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap fun c ↦
    [c.fst.fst.val, cond c.fst.snd 1 0, c.snd.fst.fst.val, cond c.snd.fst.snd 1 0,
      c.snd.snd.fst.val, cond c.snd.snd.snd 1 0]

private lemma encodeThreeSAT_eq_tokList (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = (threeSATTokList Φ).flatMap encodeUnaryNat := by
  rw [encodeThreeSAT_def, threeSATTokList, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [List.append_assoc]

private lemma nthUnaryToken_encodeThreeSAT_tok (Φ : ThreeSATInstance) (r : ℕ) :
    nthUnaryToken (encodeThreeSAT Φ) r = (threeSATTokList Φ).getD r 0 := by
  rw [encodeThreeSAT_eq_tokList, nthUnaryToken_flatMap_encodeUnaryNat]

private lemma getD_threeSATTokList (Φ : ThreeSATInstance) {i r : ℕ}
    (hi : i < Φ.clauses.length) (hr : r < 6) :
    (threeSATTokList Φ).getD ((r + 1) + 6 * i) 0 =
      ([((Φ.clauses[i]'hi).fst.fst.val), cond (Φ.clauses[i]'hi).fst.snd 1 0,
        (Φ.clauses[i]'hi).snd.fst.fst.val, cond (Φ.clauses[i]'hi).snd.fst.snd 1 0,
        (Φ.clauses[i]'hi).snd.snd.fst.val, cond (Φ.clauses[i]'hi).snd.snd.snd 1 0]).getD r 0 := by
  rw [threeSATTokList, show (r + 1) + 6 * i = (i * 6 + r) + 1 by omega, List.getD_cons_succ,
    PaperLib.Computability.getD_flatMap_const (m := 6) (fun _ ↦ rfl) _ 0 hi hr]

private lemma flatMap_finRange_eq_range' {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private def satLitHit (tok : List ℕ) (i j p : ℕ) : ℕ :=
  ((tok.getD (1 + 6 * i) 0 == j) && (tok.getD (2 + 6 * i) 0 == p)).toNat +
  ((tok.getD (3 + 6 * i) 0 == j) && (tok.getD (4 + 6 * i) 0 == p)).toNat +
  ((tok.getD (5 + 6 * i) 0 == j) && (tok.getD (6 + 6 * i) 0 == p)).toNat

private def satPosHit (Φ : ThreeSATInstance) (i j : ℕ) : ℕ :=
  if decide (j < Φ.numVars) then satLitHit (threeSATTokList Φ) i j 1
  else ((j - Φ.numVars == 2 * i) || (j - Φ.numVars == 2 * i + 1)).toNat

private def satNegHit (Φ : ThreeSATInstance) (i j : ℕ) : ℕ :=
  if decide (j < Φ.numVars) then satLitHit (threeSATTokList Φ) i j 0 else 0

private def satRhsNat (Φ : ThreeSATInstance) (i : ℕ) : ℕ :=
  let tok := threeSATTokList Φ
  3 - (1 - tok.getD (2 + 6 * i) 0) - (1 - tok.getD (4 + 6 * i) 0) - (1 - tok.getD (6 + 6 * i) 0)

private lemma nat_decide_eq_beq (a b : ℕ) : decide (a = b) = (a == b) := by
  by_cases h : a = b <;> simp [h]

private lemma boolToNat_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).toNat) :=
  (ComputableInPolyTime.ite hf (pconst 1) (pconst 0)).of_eq fun x ↦ by cases f x <;> rfl

/-- `threeSATToZeroOneIP` is computable in polynomial time from `encodeThreeSAT` to
`encodeZeroOneIP`. -/
theorem computableInPolyTime_threeSATToZeroOneIP :
    ComputableInPolyTime encodeThreeSAT encodeZeroOneIP threeSATToZeroOneIP := by
  let e1 := encodeProdList encodeThreeSAT unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  have hraw0 : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) encodeThreeSAT :=
    computableInPolyTime_encode_raw encodeThreeSAT
  have htok2 (off : ℕ) : ComputableInPolyTime e2 unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ (threeSATTokList q.1.1).getD (off + 6 * q.1.2) 0) :=
    (((pfst.comp (pfst.comp hraw0)).prodMk
      (padd (pconst off) (pmul (pconst 6) (pfst.comp psnd)))).comp
      computableInPolyTime_nthUnaryToken).of_eq fun ⟨⟨Φ, i⟩, _⟩ ↦
      nthUnaryToken_encodeThreeSAT_tok Φ (off + 6 * i)
  have hlit (p : ℕ) : ComputableInPolyTime e2 unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ satLitHit (threeSATTokList q.1.1) q.1.2 q.2 p) :=
    (padd (padd
      (boolToNat_poly ((peq (htok2 1) psnd).and (peq (htok2 2) (pconst p))))
      (boolToNat_poly ((peq (htok2 3) psnd).and (peq (htok2 4) (pconst p)))))
      (boolToNat_poly ((peq (htok2 5) psnd).and (peq (htok2 6) (pconst p))))).of_eq fun _ ↦ by
      simp [satLitHit, nat_decide_eq_beq]
  have hn2 : ComputableInPolyTime e2 unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1.numVars) :=
    (pfst.comp pfst).comp computableInPolyTime_numVars_threeSAT
  have hi2 : ComputableInPolyTime e2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hpos : ComputableInPolyTime e2 unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ satPosHit q.1.1 q.1.2 q.2) :=
    (ComputableInPolyTime.ite (plt psnd hn2) (hlit 1)
      (boolToNat_poly ((peq (psub psnd hn2) (pmul (pconst 2) hi2)).or
        (peq (psub psnd hn2) (padd (pmul (pconst 2) hi2) (pconst 1)))))).of_eq fun _ ↦ by
      simp [satPosHit, nat_decide_eq_beq]
  have hneg : ComputableInPolyTime e2 unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ satNegHit q.1.1 q.1.2 q.2) :=
    (ComputableInPolyTime.ite (plt psnd hn2) (hlit 0) (pconst 0)).of_eq fun _ ↦ by
      simp [satNegHit]
  have htok1 (off : ℕ) : ComputableInPolyTime e1 unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ (threeSATTokList p.1).getD (off + 6 * p.2) 0) :=
    (((pfst.comp hraw0).prodMk (padd (pconst off) (pmul (pconst 6) psnd))).comp
      computableInPolyTime_nthUnaryToken).of_eq fun ⟨Φ, i⟩ ↦
      nthUnaryToken_encodeThreeSAT_tok Φ (off + 6 * i)
  have hrhs : ComputableInPolyTime e1 unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ satRhsNat p.1 p.2) :=
    psub (psub (psub (pconst 3) (psub (pconst 1) (htok1 2))) (psub (pconst 1) (htok1 4)))
      (psub (pconst 1) (htok1 6))
  have hcell : ComputableInPolyTime e2 (id : List Bool → List Bool)
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦
        encodeUnaryNat (satPosHit q.1.1 q.1.2 q.2 - satNegHit q.1.1 q.1.2 q.2) ++
          encodeUnaryNat (satNegHit q.1.1 q.1.2 q.2 - satPosHit q.1.1 q.1.2 q.2)) :=
    papp ((psub hpos hneg).comp computableInPolyTime_encodeUnaryNat)
      ((psub hneg hpos).comp computableInPolyTime_encodeUnaryNat)
  have hhdr : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ : ThreeSATInstance ↦
        encodeUnaryNat (Φ.numVars + 2 * Φ.clauses.length) ++ encodeUnaryNat Φ.clauses.length) :=
    papp ((padd computableInPolyTime_numVars_threeSAT
      (pmul (pconst 2) computableInPolyTime_numClauses_threeSAT)).comp
      computableInPolyTime_encodeUnaryNat)
      (computableInPolyTime_numClauses_threeSAT.comp computableInPolyTime_encodeUnaryNat)
  have hcols : ComputableInPolyTime e1 unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ p.1.numVars + 2 * p.1.clauses.length) :=
    padd (pfst.comp computableInPolyTime_numVars_threeSAT)
      (pmul (pconst 2) (pfst.comp computableInPolyTime_numClauses_threeSAT))
  have hmat := computableInPolyTime_numClauses_threeSAT.build_flatMap_bool
    (hcols.build_flatMap_bool hcell)
  have hrhsBits := computableInPolyTime_numClauses_threeSAT.build_flatMap_bool
    (papp (hrhs.comp computableInPolyTime_encodeUnaryNat) (pconst (encodeUnaryNat 0)))
  refine computableInPolyTime_of_encode_eq (papp (papp hhdr hmat) hrhsBits) fun Φ ↦ ?_
  rw [encodeZeroOneIP_def, zeroOneIPTokens_def]
  dsimp only [threeSATToZeroOneIP]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1
  · congr 1
    rw [flatMap_finRange_eq_range' Φ.clauses.length _ (fun i ↦
      (List.range (Φ.numVars + 2 * Φ.clauses.length)).flatMap fun j ↦
        [satPosHit Φ i j - satNegHit Φ i j, satNegHit Φ i j - satPosHit Φ i j])]
    · rw [List.flatMap_assoc]
      refine List.flatMap_congr fun i _ ↦ ?_
      rw [List.flatMap_assoc]
      refine List.flatMap_congr fun j _ ↦ ?_
      simp
    · intro i
      refine flatMap_finRange_eq_range' (Φ.numVars + 2 * Φ.clauses.length) _ _ fun u ↦ ?_
      have hentry : (if hu : u.val < Φ.numVars then
            let c := Φ.clauses[i.val]'i.isLt; let v : Fin Φ.numVars := ⟨u.val, hu⟩
            (if v = c.fst.fst then if c.fst.snd then (1 : ℤ) else -1 else 0) +
              (if v = c.snd.fst.fst then if c.snd.fst.snd then 1 else -1 else 0) +
              (if v = c.snd.snd.fst then if c.snd.snd.snd then 1 else -1 else 0)
          else let d := u.val - Φ.numVars; if d = 2 * i.val ∨ d = 2 * i.val + 1 then 1 else 0) =
          (satPosHit Φ i.val u.val : ℤ) - (satNegHit Φ i.val u.val : ℤ) := by
        by_cases hu : u.val < Φ.numVars
        · rw [dite_eq_left hu]
          simp only [satPosHit, satNegHit, satLitHit, hu, decide_true, ↓reduceIte, Fin.ext_iff,
            getD_threeSATTokList Φ i.isLt (r := 0) (by omega),
            getD_threeSATTokList Φ i.isLt (r := 1) (by omega),
            getD_threeSATTokList Φ i.isLt (r := 2) (by omega),
            getD_threeSATTokList Φ i.isLt (r := 3) (by omega),
            getD_threeSATTokList Φ i.isLt (r := 4) (by omega),
            getD_threeSATTokList Φ i.isLt (r := 5) (by omega),
            List.getD_cons_zero, List.getD_cons_succ]
          set c := Φ.clauses[i.val]'i.isLt
          have hlit (v : ℕ) (p : Bool) : (if u.val = v then if p then (1 : ℤ) else -1 else 0) =
              ((((v == u.val) && ((cond p 1 0 : ℕ) == 1)).toNat : ℕ) : ℤ) -
              ((((v == u.val) && ((cond p 1 0 : ℕ) == 0)).toNat : ℕ) : ℤ) := by
            by_cases he : u.val = v
            · subst he; cases p <;> simp
            · simp [he, beq_eq_false_iff_ne.mpr (Ne.symm he)]
          rw [hlit c.fst.fst.val c.fst.snd, hlit c.snd.fst.fst.val c.snd.fst.snd,
            hlit c.snd.snd.fst.val c.snd.snd.snd]
          push_cast; ring
        · rw [dite_eq_right hu]
          simp only [satPosHit, satNegHit, hu, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : u.val - Φ.numVars = 2 * i.val <;>
            by_cases h2 : u.val - Φ.numVars = 2 * i.val + 1
          · simp [h1]
          · simp [h1]
          · simp [h2]
          · simp [h1, h2, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      rw [hentry]
      exact List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega, rfl⟩⟩
  · rw [flatMap_finRange_eq_range' Φ.clauses.length _ (fun i ↦ [satRhsNat Φ i, 0])]
    · rw [List.flatMap_assoc]
      refine List.flatMap_congr fun i _ ↦ ?_
      simp
    · intro i
      have hrhs_eq : ((3 : ℤ) - (if (Φ.clauses[i.val]'i.isLt).fst.snd then 0 else 1) -
            (if (Φ.clauses[i.val]'i.isLt).snd.fst.snd then 0 else 1) -
            (if (Φ.clauses[i.val]'i.isLt).snd.snd.snd then 0 else 1)) =
          (satRhsNat Φ i.val : ℤ) := by
        simp only [satRhsNat,
          getD_threeSATTokList Φ i.isLt (r := 1) (by omega),
          getD_threeSATTokList Φ i.isLt (r := 3) (by omega),
          getD_threeSATTokList Φ i.isLt (r := 5) (by omega),
          List.getD_cons_zero, List.getD_cons_succ]
        cases (Φ.clauses[i.val]'i.isLt).fst.snd <;>
          cases (Φ.clauses[i.val]'i.isLt).snd.fst.snd <;>
          cases (Φ.clauses[i.val]'i.isLt).snd.snd.snd <;> rfl
      rw [hrhs_eq, Int.toNat_natCast]
      simp

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `zeroOneIPLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_zeroOneIP :
    PolyTimeManyOneReducible encodeThreeSAT encodeZeroOneIP
      threeSATLanguage zeroOneIPLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToZeroOneIP, computableInPolyTime_threeSATToZeroOneIP,
      fun Φ ↦ (threeSATToZeroOneIP_mem_iff Φ).symm⟩

/-- **Karp's Theorem**: `zeroOneIPLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem zeroOneIPLanguage_isNPHard : IsNPHard encodeZeroOneIP zeroOneIPLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_zeroOneIP

/-- **Karp's Theorem**: `zeroOneIPLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem zeroOneIPLanguage_isNPComplete : IsNPComplete encodeZeroOneIP zeroOneIPLanguage :=
  IsNPComplete.of_threeSAT_reducible zeroOneIPLanguage_inNP
    polyTimeManyOneReducible_threeSAT_zeroOneIP

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for $0$-$1$ Integer Programming**:
`zeroOneIPLanguage` belongs to `InP encodeZeroOneIP` if and only if `InP encodeZeroOneIP` and
`InNP encodeZeroOneIP` coincide on all decision languages over `ZeroOneIPInstance`. -/
theorem inP_zeroOneIPLanguage_iff_eq :
    InP encodeZeroOneIP zeroOneIPLanguage ↔
      {S : Set ZeroOneIPInstance | InP encodeZeroOneIP S} =
        {S : Set ZeroOneIPInstance | InNP encodeZeroOneIP S} :=
  zeroOneIPLanguage_isNPComplete.inP_iff_eq

/-- Yes-instance witness under Karp's reduction. -/
theorem threeSATToZeroOneIP_satWitness_mem :
    threeSATToZeroOneIP satWitnessThreeSAT ∈ zeroOneIPLanguage :=
  (threeSATToZeroOneIP_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- No-instance witness under Karp's reduction. -/
theorem threeSATToZeroOneIP_unsatWitness_not_mem :
    threeSATToZeroOneIP unsatWitnessThreeSAT ∉ zeroOneIPLanguage := fun h ↦
  unsatWitnessThreeSAT_not_mem ((threeSATToZeroOneIP_mem_iff unsatWitnessThreeSAT).mp h)
end Computability
