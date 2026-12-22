module

public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Algebraic Straight-Line Programs and Circuit Combinators

This module develops a universe-polymorphic foundation for algebraic straight-line programs
(division-free arithmetic circuits) over a commutative ring `K` in `n` variables, evaluated in
arbitrary commutative `K`-algebras `A` and universally in `MvPolynomial (Fin n) K`:

- Elementary ring operations `Computability.ArithOp` (`add`, `sub`, `mul`), evaluation
  `ArithOp.eval`, and homomorphism naturality (`map_eval_ringHom`, `map_eval_algHom`).
- Instructions `Computability.SLPInstr K m` (`scalarOp`, `binaryOp`), evaluation `SLPInstr.eval`,
  `AlgHom` naturality `SLPInstr.algHom_eval`, and index maps (`mapIdx`, `shift`, `shiftVars`).
- Straight-line programs `Computability.StraightLineProgram K n L` built from `nil` and `snoc`,
  node indices (`varIdx`, `lastIdx`, `castLEIdx`), node evaluation `evalNodes`, symbolic node
  polynomials `polyNodes`, the universal evaluation theorem `evalNodes_eq_aeval_polyNodes`, and
  computation predicates `ComputesPoly` and `ComputesFamily`.
- Compositional combinators: affine variable translation (`translationPrefix`, `translate`),
  constant synthesis (`appendZero`, `appendConst`, `appendOne`), linear sums (`sumNodes`), inner
  products (`dotProductNodes`), circuit composition (`composeIdx`, `compose`), and sequential
  concatenation (`append`).

All results hold under standard Lean axioms.

## Main declarations

- `Computability.ArithOp`, `ArithOp.eval`, `ArithOp.map_eval_ringHom`, `ArithOp.map_eval_algHom`.
- `Computability.SLPInstr`, `SLPInstr.eval`, `SLPInstr.algHom_eval`, `SLPInstr.mapIdx`,
  `SLPInstr.shift`, `SLPInstr.shiftVars`.
- `Computability.StraightLineProgram`, `evalNodes`, `polyNodes`, `evalNodes_eq_aeval_polyNodes`,
  `ComputesPoly`, `ComputesFamily`.
- `Computability.StraightLineProgram.translate`, `appendZero`, `appendConst`, `appendOne`,
  `sumNodes`, `dotProductNodes`, `compose`, `append`.

## References

* Thi Xuan Vu, *Computing Polynomial Representation in Subrings of Multivariate Polynomial
  Rings*, arXiv:2504.21708 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Elementary Arithmetic Operations and Instructions -/

/-- The three elementary ring arithmetic operations `{+, -, ×}` at a straight-line program gate. -/
inductive ArithOp : Type
  | add : ArithOp
  | sub : ArithOp
  | mul : ArithOp
  deriving DecidableEq, Repr

/-- Evaluates an elementary arithmetic operation `ArithOp` in any ring `R`. -/
def ArithOp.eval {R : Type*} [Ring R] : ArithOp → R → R → R
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- Evaluation of `ArithOp.add`. -/
@[simp] theorem ArithOp.eval_add {R : Type*} [Ring R] (x y : R) :
    ArithOp.eval .add x y = x + y := by rfl

/-- Evaluation of `ArithOp.sub`. -/
@[simp] theorem ArithOp.eval_sub {R : Type*} [Ring R] (x y : R) :
    ArithOp.eval .sub x y = x - y := by rfl

/-- Evaluation of `ArithOp.mul`. -/
@[simp] theorem ArithOp.eval_mul {R : Type*} [Ring R] (x y : R) :
    ArithOp.eval .mul x y = x * y := by rfl

/-- Every ring homomorphism commutes with `ArithOp.eval`. -/
theorem ArithOp.map_eval_ringHom {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (op : ArithOp) (x y : R) :
    φ (op.eval x y) = op.eval (φ x) (φ y) := by
  cases op <;> simp

/-- Every algebra homomorphism commutes with `ArithOp.eval`. -/
theorem ArithOp.map_eval_algHom {K A B : Type*} [CommSemiring K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (op : ArithOp) (x y : A) :
    φ (op.eval x y) = op.eval (φ x) (φ y) := by
  cases op <;> simp

/-- A single straight-line program instruction over `K` referencing `m` previously computed nodes:
either a scalar-node operation `a * vᵢ` (`scalarOp`) or a binary node-node operation `vᵢ * vⱼ`
(`binaryOp`) with `* ∈ {+, -, ×}`. -/
inductive SLPInstr (K : Type*) (m : ℕ) : Type _
  | scalarOp (op : ArithOp) (a : K) (i : Fin m) : SLPInstr K m
  | binaryOp (op : ArithOp) (i j : Fin m) : SLPInstr K m
  deriving DecidableEq, Repr

/-- Evaluates a single instruction `SLPInstr K m` given node values `nodes : Fin m → A`. -/
def SLPInstr.eval {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {m : ℕ}
    (nodes : Fin m → A) : SLPInstr K m → A
  | .scalarOp op a i => op.eval (algebraMap K A a) (nodes i)
  | .binaryOp op i j => op.eval (nodes i) (nodes j)

/-- Evaluation of `SLPInstr.scalarOp`. -/
@[simp] theorem SLPInstr.eval_scalarOp {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {m : ℕ} (nodes : Fin m → A) (op : ArithOp) (a : K) (i : Fin m) :
    (SLPInstr.scalarOp op a i).eval nodes = op.eval (algebraMap K A a) (nodes i) := by rfl

/-- Evaluation of `SLPInstr.binaryOp`. -/
@[simp] theorem SLPInstr.eval_binaryOp {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {m : ℕ} (nodes : Fin m → A) (op : ArithOp) (i j : Fin m) :
    (SLPInstr.binaryOp (K := K) op i j).eval nodes = op.eval (nodes i) (nodes j) := by rfl

/-- Every `K`-algebra homomorphism commutes with `SLPInstr.eval`. -/
theorem SLPInstr.algHom_eval {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) {m : ℕ} (nodes : Fin m → A)
    (instr : SLPInstr K m) :
    φ (instr.eval nodes) = instr.eval (fun i ↦ φ (nodes i)) := by
  cases instr <;> simp [ArithOp.map_eval_algHom]

/-- Reindexes all node references in `SLPInstr K m₁` along `f : Fin m₁ → Fin m₂`. -/
def SLPInstr.mapIdx {K : Type*} {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂) :
    SLPInstr K m₁ → SLPInstr K m₂
  | .scalarOp op a i => .scalarOp op a (f i)
  | .binaryOp op i j => .binaryOp op (f i) (f j)

/-- Reindexing a scalar-node instruction applies `f` to its node index. -/
@[simp] theorem SLPInstr.mapIdx_scalarOp {K : Type*} {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
    (op : ArithOp) (a : K) (i : Fin m₁) :
    (SLPInstr.scalarOp op a i).mapIdx f = SLPInstr.scalarOp op a (f i) := by rfl

/-- Reindexing a binary node-node instruction applies `f` to both node indices. -/
@[simp] theorem SLPInstr.mapIdx_binaryOp {K : Type*} {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
    (op : ArithOp) (i j : Fin m₁) :
    (SLPInstr.binaryOp (K := K) op i j).mapIdx f = SLPInstr.binaryOp op (f i) (f j) := by rfl

/-- Evaluating `instr.mapIdx f` on `nodes` agrees with evaluating `instr` on `nodes ∘ f`. -/
@[simp] theorem SLPInstr.eval_mapIdx {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂) (nodes : Fin m₂ → A) (instr : SLPInstr K m₁) :
    (instr.mapIdx f).eval nodes = instr.eval (fun i ↦ nodes (f i)) := by
  cases instr <;> rfl

/-- Shifts all node references in `SLPInstr K m` upward by `offset` into `Fin (offset + m)`. -/
def SLPInstr.shift {K : Type*} {m : ℕ} (offset : ℕ) : SLPInstr K m → SLPInstr K (offset + m) :=
  SLPInstr.mapIdx (fun i ↦ ⟨offset + i.val, by omega⟩)

/-- Shifting a scalar-node instruction adds `offset` to its node index. -/
@[simp] theorem SLPInstr.shift_scalarOp {K : Type*} {m : ℕ} (offset : ℕ)
    (op : ArithOp) (a : K) (i : Fin m) :
    (SLPInstr.scalarOp op a i).shift offset =
      SLPInstr.scalarOp op a ⟨offset + i.val, by omega⟩ := by rfl

/-- Shifting a binary node-node instruction adds `offset` to both node indices. -/
@[simp] theorem SLPInstr.shift_binaryOp {K : Type*} {m : ℕ} (offset : ℕ)
    (op : ArithOp) (i j : Fin m) :
    (SLPInstr.binaryOp (K := K) op i j).shift offset =
      SLPInstr.binaryOp op ⟨offset + i.val, by omega⟩ ⟨offset + j.val, by omega⟩ := by rfl

/-- Evaluating `instr.shift offset` on `nodes` agrees with evaluating `instr` on the shifted
window `fun i ↦ nodes ⟨offset + i.val, _⟩`. -/
@[simp] theorem SLPInstr.eval_shift {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {m : ℕ} (offset : ℕ) (nodes : Fin (offset + m) → A) (instr : SLPInstr K m) :
    (instr.shift offset).eval nodes =
      instr.eval (fun i : Fin m ↦ nodes ⟨offset + i.val, by omega⟩) :=
  instr.eval_mapIdx (fun i ↦ ⟨offset + i.val, by omega⟩) nodes

/-- Shifts an instruction in `SLPInstr K (n + L)` into `SLPInstr K (n + (n + L))` by `n`. -/
def SLPInstr.shiftVars {K : Type*} {n L : ℕ} :
    SLPInstr K (n + L) → SLPInstr K (n + (n + L)) :=
  SLPInstr.shift n

/-- `SLPInstr.shiftVars` on a scalar-node instruction adds `n` to its node index. -/
@[simp] theorem SLPInstr.shiftVars_scalarOp {K : Type*} {n L : ℕ}
    (op : ArithOp) (a : K) (idx : Fin (n + L)) :
    (SLPInstr.scalarOp op a idx).shiftVars (n := n) (L := L) =
      SLPInstr.scalarOp op a ⟨n + idx.val, by omega⟩ := by rfl

/-- `SLPInstr.shiftVars` on a binary node-node instruction adds `n` to both indices. -/
@[simp] theorem SLPInstr.shiftVars_binaryOp {K : Type*} {n L : ℕ}
    (op : ArithOp) (idx₁ idx₂ : Fin (n + L)) :
    (SLPInstr.binaryOp (K := K) op idx₁ idx₂).shiftVars (n := n) (L := L) =
      SLPInstr.binaryOp op ⟨n + idx₁.val, by omega⟩ ⟨n + idx₂.val, by omega⟩ := by rfl

/-- Evaluating `instr.shiftVars` agrees with evaluating `instr` on the window shifted by `n`. -/
@[simp] theorem SLPInstr.eval_shiftVars {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {n L : ℕ} (nodes : Fin (n + (n + L)) → A) (instr : SLPInstr K (n + L)) :
    (instr.shiftVars (n := n) (L := L)).eval nodes =
      instr.eval (fun i : Fin (n + L) ↦ nodes ⟨n + i.val, by omega⟩) :=
  instr.eval_shift n nodes

/-! ### Straight-Line Programs and Semantics -/

/-- A straight-line program over `K` in `n` input variables of length `L`. The first `n` nodes
hold the input variables `x₀, ..., x_{n-1}`, and each `snoc` appends one gate referencing the
preceding `n + L` nodes. -/
inductive StraightLineProgram (K : Type*) (n : ℕ) : ℕ → Type _
  | nil : StraightLineProgram K n 0
  | snoc {L : ℕ} (prog : StraightLineProgram K n L) (instr : SLPInstr K (n + L)) :
      StraightLineProgram K n (L + 1)
  deriving DecidableEq, Repr

/-- The length (number of arithmetic gates) of a straight-line program. -/
def StraightLineProgram.length {K : Type*} {n L : ℕ} (_ : StraightLineProgram K n L) : ℕ := L

/-- Definitional unfolding of `StraightLineProgram.length`. -/
@[simp] theorem StraightLineProgram.length_def {K : Type*} {n L : ℕ}
    (γ : StraightLineProgram K n L) : γ.length = L := by rfl

/-- Node index in `Fin (n + L)` of the `i`-th input variable. -/
def StraightLineProgram.varIdx {n : ℕ} (L : ℕ) (i : Fin n) : Fin (n + L) :=
  ⟨i.val, by omega⟩

/-- Definitional unfolding of `StraightLineProgram.varIdx`. -/
theorem StraightLineProgram.varIdx_def {n : ℕ} (L : ℕ) (i : Fin n) :
    StraightLineProgram.varIdx L i = ⟨i.val, by omega⟩ := by rfl

/-- Underlying natural number of `StraightLineProgram.varIdx L i`. -/
@[simp] theorem StraightLineProgram.coe_varIdx {n : ℕ} (L : ℕ) (i : Fin n) :
    (StraightLineProgram.varIdx L i : ℕ) = i.val := by rfl

/-- Node index in `Fin (n + (L + 1))` of the newly appended node in a `snoc` step. -/
def StraightLineProgram.lastIdx (n L : ℕ) : Fin (n + (L + 1)) :=
  ⟨n + L, by omega⟩

/-- Definitional unfolding of `StraightLineProgram.lastIdx`. -/
theorem StraightLineProgram.lastIdx_def (n L : ℕ) :
    StraightLineProgram.lastIdx n L = ⟨n + L, by omega⟩ := by rfl

/-- Underlying natural number of `StraightLineProgram.lastIdx n L`. -/
@[simp] theorem StraightLineProgram.coe_lastIdx (n L : ℕ) :
    (StraightLineProgram.lastIdx n L : ℕ) = n + L := by rfl

/-- Embeds a node index `Fin (n + L₁)` into `Fin (n + L₂)` when `L₁ ≤ L₂`. -/
def StraightLineProgram.castLEIdx {n L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (idx : Fin (n + L₁)) :
    Fin (n + L₂) :=
  ⟨idx.val, by omega⟩

/-- Definitional unfolding of `StraightLineProgram.castLEIdx`. -/
theorem StraightLineProgram.castLEIdx_def {n L₁ L₂ : ℕ} (h : L₁ ≤ L₂) (idx : Fin (n + L₁)) :
    StraightLineProgram.castLEIdx h idx = ⟨idx.val, by omega⟩ := by rfl

/-- Underlying natural number of `StraightLineProgram.castLEIdx`. -/
@[simp] theorem StraightLineProgram.coe_castLEIdx {n L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (idx : Fin (n + L₁)) : (StraightLineProgram.castLEIdx h idx : ℕ) = idx.val := by rfl

/-- Evaluates all `n + L` nodes of `γ` at `x : Fin n → A` in a commutative `K`-algebra `A`. -/
def StraightLineProgram.evalNodes {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {n L : ℕ} (γ : StraightLineProgram K n L) (x : Fin n → A) : Fin (n + L) → A :=
  match γ with
  | .nil => fun idx ↦ x ⟨idx.val, by omega⟩
  | .snoc prog instr => fun idx ↦
    if h : idx.val < n + _ then prog.evalNodes x ⟨idx.val, h⟩
    else instr.eval (prog.evalNodes x)

section Semantics

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Evaluation of the empty straight-line program `.nil` returns the input variables. -/
@[simp] theorem StraightLineProgram.evalNodes_nil {n : ℕ} (x : Fin n → A) (idx : Fin (n + 0)) :
    (StraightLineProgram.nil : StraightLineProgram K n 0).evalNodes x idx =
      x ⟨idx.val, by omega⟩ := by rfl

/-- Appending an instruction via `snoc` preserves the evaluation of all previous nodes. -/
@[simp] theorem StraightLineProgram.evalNodes_snoc_castLE {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : SLPInstr K (n + L))
    (x : Fin n → A) (idx : Fin (n + L)) :
    (prog.snoc instr).evalNodes x ⟨idx.val, by omega⟩ = prog.evalNodes x idx := by
  change (if h : idx.val < n + L then prog.evalNodes x ⟨idx.val, h⟩
    else instr.eval (prog.evalNodes x)) = prog.evalNodes x idx
  split_ifs with h
  · rfl
  · exact (h idx.isLt).elim

/-- The newly appended node `lastIdx n L` of `prog.snoc instr` evaluates `instr` on
`prog.evalNodes x`. -/
@[simp] theorem StraightLineProgram.evalNodes_snoc_last {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : SLPInstr K (n + L)) (x : Fin n → A) :
    (prog.snoc instr).evalNodes x (StraightLineProgram.lastIdx n L) =
      instr.eval (prog.evalNodes x) := by
  change (if h : n + L < n + L then prog.evalNodes x ⟨n + L, h⟩
    else instr.eval (prog.evalNodes x)) = instr.eval (prog.evalNodes x)
  rw [dite_eq_right_iff.mpr (fun h ↦ (Nat.lt_irrefl (n + L) h).elim)]

/-- The first `n` nodes `varIdx L i` of any straight-line program evaluate to `x i`. -/
@[simp] theorem StraightLineProgram.evalNodes_varIdx {n L : ℕ} (γ : StraightLineProgram K n L)
    (x : Fin n → A) (i : Fin n) :
    γ.evalNodes x (StraightLineProgram.varIdx L i) = x i := by
  induction γ with
  | nil => rfl
  | snoc prog instr ih =>
    exact (StraightLineProgram.evalNodes_snoc_castLE prog instr x
      (StraightLineProgram.varIdx _ i)).trans ih

/-- Every `K`-algebra homomorphism commutes with `StraightLineProgram.evalNodes`. -/
theorem StraightLineProgram.algHom_evalNodes (φ : A →ₐ[K] B) {n L : ℕ}
    (γ : StraightLineProgram K n L) (x : Fin n → A) (idx : Fin (n + L)) :
    φ (γ.evalNodes x idx) = γ.evalNodes (fun i ↦ φ (x i)) idx := by
  induction γ with
  | nil => rfl
  | @snoc L prog instr ih =>
    by_cases h : idx.val < n + L
    · have hidx : idx = ⟨idx.val, by omega⟩ := rfl
      rw [hidx, StraightLineProgram.evalNodes_snoc_castLE prog instr x ⟨idx.val, h⟩,
        StraightLineProgram.evalNodes_snoc_castLE prog instr (fun i ↦ φ (x i)) ⟨idx.val, h⟩]
      exact ih ⟨idx.val, h⟩
    · have hlast : idx = StraightLineProgram.lastIdx n L := by
        ext; simp [StraightLineProgram.lastIdx_def]; omega
      rw [hlast, StraightLineProgram.evalNodes_snoc_last,
        StraightLineProgram.evalNodes_snoc_last, SLPInstr.algHom_eval]
      have hnodes : (fun i ↦ φ (prog.evalNodes x i)) = prog.evalNodes (fun i ↦ φ (x i)) :=
        funext ih
      rw [hnodes]

/-- The symbolic polynomials in `MvPolynomial (Fin n) K` at all `n + L` nodes of `γ`. -/
noncomputable def StraightLineProgram.polyNodes {n L : ℕ}
    (γ : StraightLineProgram K n L) : Fin (n + L) → MvPolynomial (Fin n) K :=
  γ.evalNodes MvPolynomial.X

/-- Definitional unfolding of `StraightLineProgram.polyNodes`. -/
theorem StraightLineProgram.polyNodes_def {n L : ℕ} (γ : StraightLineProgram K n L) :
    γ.polyNodes = γ.evalNodes MvPolynomial.X := by rfl

/-- Symbolic polynomials of the empty straight-line program `.nil`. -/
@[simp] theorem StraightLineProgram.polyNodes_nil {n : ℕ} (idx : Fin (n + 0)) :
    (StraightLineProgram.nil : StraightLineProgram K n 0).polyNodes idx =
      MvPolynomial.X ⟨idx.val, by omega⟩ := by rfl

/-- Appending an instruction via `snoc` preserves the symbolic polynomials of all prior nodes. -/
@[simp] theorem StraightLineProgram.polyNodes_snoc_castLE {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : SLPInstr K (n + L)) (idx : Fin (n + L)) :
    (prog.snoc instr).polyNodes ⟨idx.val, by omega⟩ = prog.polyNodes idx :=
  StraightLineProgram.evalNodes_snoc_castLE prog instr MvPolynomial.X idx

/-- Symbolic polynomial at the newly appended node `lastIdx n L` of `prog.snoc instr`. -/
@[simp] theorem StraightLineProgram.polyNodes_snoc_last {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : SLPInstr K (n + L)) :
    (prog.snoc instr).polyNodes (StraightLineProgram.lastIdx n L) =
      instr.eval prog.polyNodes :=
  StraightLineProgram.evalNodes_snoc_last prog instr MvPolynomial.X

/-- Input nodes `varIdx L i` compute the coordinate polynomials `MvPolynomial.X i`. -/
@[simp] theorem StraightLineProgram.polyNodes_varIdx {n L : ℕ}
    (γ : StraightLineProgram K n L) (i : Fin n) :
    γ.polyNodes (StraightLineProgram.varIdx L i) = MvPolynomial.X i :=
  StraightLineProgram.evalNodes_varIdx γ MvPolynomial.X i

/-- Fundamental homomorphism theorem: evaluating the nodes of `γ` at `x : Fin n → A` agrees with
applying `MvPolynomial.aeval x` to `γ.polyNodes`. -/
theorem StraightLineProgram.evalNodes_eq_aeval_polyNodes {n L : ℕ}
    (γ : StraightLineProgram K n L) (x : Fin n → A) (idx : Fin (n + L)) :
    γ.evalNodes x idx = MvPolynomial.aeval x (γ.polyNodes idx) := by
  rw [StraightLineProgram.polyNodes_def,
    StraightLineProgram.algHom_evalNodes (MvPolynomial.aeval x) γ MvPolynomial.X idx]
  simp

/-- Evaluating the nodes of `γ` at `x : Fin n → K` agrees with `MvPolynomial.eval x` on
`γ.polyNodes`. -/
theorem StraightLineProgram.evalNodes_eq_eval_polyNodes {n L : ℕ}
    (γ : StraightLineProgram K n L) (x : Fin n → K) (idx : Fin (n + L)) :
    γ.evalNodes x idx = MvPolynomial.eval x (γ.polyNodes idx) :=
  γ.evalNodes_eq_aeval_polyNodes x idx

/-- A straight-line program `γ` computes `h` if `h` appears among `γ.polyNodes`. -/
def StraightLineProgram.ComputesPoly {n L : ℕ}
    (γ : StraightLineProgram K n L) (h : MvPolynomial (Fin n) K) : Prop :=
  h ∈ Set.range γ.polyNodes

/-- Definitional unfolding of `StraightLineProgram.ComputesPoly`. -/
theorem StraightLineProgram.computesPoly_def {n L : ℕ}
    (γ : StraightLineProgram K n L) (h : MvPolynomial (Fin n) K) :
    γ.ComputesPoly h = (h ∈ Set.range γ.polyNodes) := by rfl

/-- Existential characterization of `StraightLineProgram.ComputesPoly`. -/
theorem StraightLineProgram.computesPoly_iff {n L : ℕ}
    (γ : StraightLineProgram K n L) (h : MvPolynomial (Fin n) K) :
    γ.ComputesPoly h ↔ ∃ idx : Fin (n + L), γ.polyNodes idx = h := by rfl

/-- Casting the length index along an equality preserves `ComputesPoly`. -/
theorem StraightLineProgram.computesPoly_cast_length {n L₁ L₂ : ℕ}
    (hL : L₁ = L₂) (γ : StraightLineProgram K n L₁) (p : MvPolynomial (Fin n) K) :
    (hL ▸ γ).ComputesPoly p ↔ γ.ComputesPoly p := by
  subst hL; rfl

/-- Every straight-line program computes each coordinate polynomial `MvPolynomial.X i`. -/
theorem StraightLineProgram.computesPoly_X {n L : ℕ}
    (γ : StraightLineProgram K n L) (i : Fin n) :
    γ.ComputesPoly (MvPolynomial.X i) :=
  ⟨StraightLineProgram.varIdx L i, γ.polyNodes_varIdx i⟩

/-- Appending an instruction via `snoc` preserves every polynomial computed by `γ`. -/
theorem StraightLineProgram.computesPoly_snoc_of_computesPoly {n L : ℕ}
    {γ : StraightLineProgram K n L} (instr : SLPInstr K (n + L))
    {p : MvPolynomial (Fin n) K} (hp : γ.ComputesPoly p) :
    (γ.snoc instr).ComputesPoly p := by
  rcases hp with ⟨idx, rfl⟩
  exact ⟨⟨idx.val, by omega⟩, γ.polyNodes_snoc_castLE instr idx⟩

/-- Appending `instr` via `snoc` computes `instr.eval γ.polyNodes` at the final node. -/
theorem StraightLineProgram.computesPoly_snoc_last {n L : ℕ}
    (γ : StraightLineProgram K n L) (instr : SLPInstr K (n + L)) :
    (γ.snoc instr).ComputesPoly (instr.eval γ.polyNodes) :=
  ⟨StraightLineProgram.lastIdx n L, γ.polyNodes_snoc_last instr⟩

/-- A straight-line program `γ` computes a family `H` if it computes every `H j`. -/
def StraightLineProgram.ComputesFamily {n m L : ℕ}
    (γ : StraightLineProgram K n L) (H : Fin m → MvPolynomial (Fin n) K) : Prop :=
  ∀ j : Fin m, γ.ComputesPoly (H j)

/-- Definitional unfolding of `StraightLineProgram.ComputesFamily`. -/
theorem StraightLineProgram.computesFamily_def {n m L : ℕ}
    (γ : StraightLineProgram K n L) (H : Fin m → MvPolynomial (Fin n) K) :
    γ.ComputesFamily H = (∀ j : Fin m, γ.ComputesPoly (H j)) := by rfl

/-- Pointwise characterization of `StraightLineProgram.ComputesFamily`. -/
theorem StraightLineProgram.computesFamily_iff {n m L : ℕ}
    (γ : StraightLineProgram K n L) (H : Fin m → MvPolynomial (Fin n) K) :
    γ.ComputesFamily H ↔ ∀ j : Fin m, γ.ComputesPoly (H j) := by rfl

/-- Casting the length index along an equality preserves `ComputesFamily`. -/
theorem StraightLineProgram.computesFamily_cast_length {n m L₁ L₂ : ℕ}
    (hL : L₁ = L₂) (γ : StraightLineProgram K n L₁) (H : Fin m → MvPolynomial (Fin n) K) :
    (hL ▸ γ).ComputesFamily H ↔ γ.ComputesFamily H := by
  subst hL; rfl

/-- Appending an instruction via `snoc` preserves any family computed by `γ`. -/
theorem StraightLineProgram.computesFamily_snoc_of_computesFamily {n m L : ℕ}
    {γ : StraightLineProgram K n L} (instr : SLPInstr K (n + L))
    {H : Fin m → MvPolynomial (Fin n) K} (hH : γ.ComputesFamily H) :
    (γ.snoc instr).ComputesFamily H :=
  fun j ↦ γ.computesPoly_snoc_of_computesPoly instr (hH j)

end Semantics

/-! ### Affine Variable Translation -/

/-- Builds the length-`k` prefix straight-line program (`k ≤ n`) appending the translated
coordinate nodes `c₀ + x₀, ..., c_{k-1} + x_{k-1}` at indices `n, ..., n + k - 1`. -/
def StraightLineProgram.translationPrefixAux {K : Type*} {n : ℕ} (c : Fin n → K) :
    (k : ℕ) → (hk : k ≤ n) → StraightLineProgram K n k
  | 0, _ => .nil
  | k + 1, _ =>
    let prev := StraightLineProgram.translationPrefixAux c k (by omega)
    prev.snoc (SLPInstr.scalarOp .add (c ⟨k, by omega⟩) ⟨k, by omega⟩)

/-- The length-`n` prefix computing `cᵢ + xᵢ` at node `n + i` for every `i : Fin n`. -/
def StraightLineProgram.translationPrefix {K : Type*} {n : ℕ} (c : Fin n → K) :
    StraightLineProgram K n n :=
  StraightLineProgram.translationPrefixAux c n (le_refl n)

/-- Definitional unfolding of `StraightLineProgram.translationPrefix`. -/
theorem StraightLineProgram.translationPrefix_def {K : Type*} {n : ℕ} (c : Fin n → K) :
    StraightLineProgram.translationPrefix c =
      StraightLineProgram.translationPrefixAux c n (le_refl n) := by rfl

/-- Translates `γ` by the affine shift `xᵢ ↦ xᵢ + cᵢ`, yielding a program of length `n + L`. -/
def StraightLineProgram.translate {K : Type*} {n : ℕ} (c : Fin n → K) :
    {L : ℕ} → StraightLineProgram K n L → StraightLineProgram K n (n + L)
  | 0, .nil => StraightLineProgram.translationPrefix c
  | _ + 1, .snoc prog instr => (prog.translate c).snoc instr.shiftVars

/-- Translating `.nil` yields `translationPrefix c`. -/
@[simp] theorem StraightLineProgram.translate_nil {K : Type*} {n : ℕ} (c : Fin n → K) :
    (StraightLineProgram.nil : StraightLineProgram K n 0).translate c =
      StraightLineProgram.translationPrefix c := by rfl

/-- Translating `prog.snoc instr` appends `instr.shiftVars` to `prog.translate c`. -/
@[simp] theorem StraightLineProgram.translate_snoc {K : Type*} {n L : ℕ} (c : Fin n → K)
    (prog : StraightLineProgram K n L) (instr : SLPInstr K (n + L)) :
    (prog.snoc instr).translate c = (prog.translate c).snoc instr.shiftVars := by rfl

section TranslateLemmas

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- At node `n + i` (`i < k`), `translationPrefixAux c k hk` evaluates to
`algebraMap K A (c i) + x i`. -/
theorem StraightLineProgram.evalNodes_translationPrefixAux_add {n : ℕ} (c : Fin n → K)
    (x : Fin n → A) (k : ℕ) (hk : k ≤ n) (i : Fin n) (hi : i.val < k) :
    (StraightLineProgram.translationPrefixAux c k hk).evalNodes x ⟨n + i.val, by omega⟩ =
      algebraMap K A (c i) + x i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hcast := StraightLineProgram.evalNodes_snoc_castLE
        (StraightLineProgram.translationPrefixAux c k (by omega))
        (SLPInstr.scalarOp .add (c ⟨k, by omega⟩) ⟨k, by omega⟩) x ⟨n + i.val, by omega⟩
      exact hcast.trans (ih (by omega) hlt)
    · have hlast : (⟨n + i.val, by omega⟩ : Fin (n + (k + 1))) =
          StraightLineProgram.lastIdx n k := by
        ext; simp [StraightLineProgram.lastIdx_def, heq]
      rw [hlast]
      change ((StraightLineProgram.translationPrefixAux c k (by omega)).snoc
        (SLPInstr.scalarOp .add (c ⟨k, by omega⟩) ⟨k, by omega⟩)).evalNodes x
        (StraightLineProgram.lastIdx n k) = algebraMap K A (c i) + x i
      rw [StraightLineProgram.evalNodes_snoc_last]
      simp only [SLPInstr.eval_scalarOp, ArithOp.eval_add]
      have hi_eq : (⟨k, by omega⟩ : Fin n) = i := by ext; exact heq.symm
      have hvar : (StraightLineProgram.translationPrefixAux c k (by omega)).evalNodes x
          ⟨k, by omega⟩ = x i :=
        ((StraightLineProgram.translationPrefixAux c k (by omega)).evalNodes_varIdx x
          ⟨k, by omega⟩).trans (congrArg x hi_eq)
      rw [hi_eq, hvar]

/-- Node `n + i` of `translationPrefix c` evaluates to `algebraMap K A (c i) + x i`. -/
@[simp] theorem StraightLineProgram.evalNodes_translationPrefix {n : ℕ} (c : Fin n → K)
    (x : Fin n → A) (i : Fin n) :
    (StraightLineProgram.translationPrefix c).evalNodes x ⟨n + i.val, by omega⟩ =
      algebraMap K A (c i) + x i :=
  StraightLineProgram.evalNodes_translationPrefixAux_add c x n (le_refl n) i i.isLt

/-- Shifted node `n + idx` of `γ.translate c` evaluates at `x` to node `idx` of `γ` at
`fun i ↦ algebraMap K A (c i) + x i`. -/
@[simp] theorem StraightLineProgram.evalNodes_translate {n L : ℕ} (c : Fin n → K)
    (γ : StraightLineProgram K n L) (x : Fin n → A) (idx : Fin (n + L)) :
    (γ.translate c).evalNodes x ⟨n + idx.val, by omega⟩ =
      γ.evalNodes (fun i ↦ algebraMap K A (c i) + x i) idx := by
  induction γ with
  | nil =>
    exact StraightLineProgram.evalNodes_translationPrefix c x ⟨idx.val, by omega⟩
  | @snoc L prog instr ih =>
    by_cases h : idx.val < n + L
    · have hcast := StraightLineProgram.evalNodes_snoc_castLE (prog.translate c)
        instr.shiftVars x ⟨n + idx.val, by omega⟩
      have hcast₂ := StraightLineProgram.evalNodes_snoc_castLE prog instr
        (fun i ↦ algebraMap K A (c i) + x i) ⟨idx.val, h⟩
      exact hcast.trans ((ih ⟨idx.val, h⟩).trans hcast₂.symm)
    · have hlast₁ : (⟨n + idx.val, by omega⟩ : Fin (n + (n + (L + 1)))) =
          StraightLineProgram.lastIdx n (n + L) := by
        ext; simp [StraightLineProgram.lastIdx_def]; omega
      have hlast₂ : idx = StraightLineProgram.lastIdx n L := by
        ext; simp [StraightLineProgram.lastIdx_def]; omega
      rw [hlast₁, hlast₂, StraightLineProgram.translate_snoc,
        StraightLineProgram.evalNodes_snoc_last, StraightLineProgram.evalNodes_snoc_last,
        SLPInstr.eval_shiftVars]
      have hfun : (fun i : Fin (n + L) ↦ (prog.translate c).evalNodes x ⟨n + i.val, by omega⟩) =
          prog.evalNodes (fun i ↦ algebraMap K A (c i) + x i) := funext ih
      rw [hfun]

/-- Shifted node `n + idx` of `γ.translate c` computes `(γ.polyNodes idx)(X + c)`. -/
theorem StraightLineProgram.polyNodes_translate {n L : ℕ} (c : Fin n → K)
    (γ : StraightLineProgram K n L) (idx : Fin (n + L)) :
    (γ.translate c).polyNodes ⟨n + idx.val, by omega⟩ =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) (γ.polyNodes idx) := by
  rw [StraightLineProgram.polyNodes_def, StraightLineProgram.evalNodes_translate,
    γ.evalNodes_eq_aeval_polyNodes]
  have hfun : (fun i : Fin n ↦
      (algebraMap K (MvPolynomial (Fin n) K)) (c i) + MvPolynomial.X i) =
      (fun i : Fin n ↦ MvPolynomial.X i + MvPolynomial.C (c i)) :=
    funext fun _ ↦ add_comm _ _
  rw [hfun]

/-- At shifted variable node `n + i`, `γ.translate c` computes `X i + C (c i)`. -/
theorem StraightLineProgram.polyNodes_translate_var {n L : ℕ} (c : Fin n → K)
    (γ : StraightLineProgram K n L) (i : Fin n) :
    (γ.translate c).polyNodes ⟨n + i.val, by omega⟩ = MvPolynomial.X i + MvPolynomial.C (c i) := by
  have h := γ.polyNodes_translate c (StraightLineProgram.varIdx L i)
  simpa using h

/-- If `γ` computes `h`, then `γ.translate c` computes `h(X + c)`. -/
theorem StraightLineProgram.computesPoly_translate {n L : ℕ} (c : Fin n → K)
    (γ : StraightLineProgram K n L) {h : MvPolynomial (Fin n) K} (hh : γ.ComputesPoly h) :
    (γ.translate c).ComputesPoly
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) h) := by
  rcases hh with ⟨idx, rfl⟩
  exact ⟨⟨n + idx.val, by omega⟩, γ.polyNodes_translate c idx⟩

/-- If `γ` computes a family `H`, then `γ.translate c` computes `fun j ↦ (H j)(X + c)`. -/
theorem StraightLineProgram.computesFamily_translate {n m L : ℕ} (c : Fin n → K)
    (γ : StraightLineProgram K n L) {H : Fin m → MvPolynomial (Fin n) K}
    (hH : γ.ComputesFamily H) :
    (γ.translate c).ComputesFamily
      (fun j ↦ MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) (H j)) :=
  fun j ↦ γ.computesPoly_translate c (hH j)

end TranslateLemmas

/-! ### Constant Synthesis (`0`, `a`, `1`) -/

/-- Appends one gate computing `0` via `0 * x₀` whenever `0 < n`. -/
def StraightLineProgram.appendZero {K : Type*} [Zero K] {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) : StraightLineProgram K n (L + 1) :=
  γ.snoc (SLPInstr.scalarOp .mul 0 ⟨0, by omega⟩)

/-- Definitional unfolding of `StraightLineProgram.appendZero`. -/
theorem StraightLineProgram.appendZero_def {K : Type*} [Zero K] {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) :
    γ.appendZero hn = γ.snoc (SLPInstr.scalarOp .mul 0 ⟨0, by omega⟩) := by rfl

/-- Appends one gate computing the scalar constant `a : K` via `a + v_{zeroIdx}`. -/
def StraightLineProgram.appendConst {K : Type*} {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (a : K) :
    StraightLineProgram K n (L + 1) :=
  γ.snoc (SLPInstr.scalarOp .add a zeroIdx)

/-- Definitional unfolding of `StraightLineProgram.appendConst`. -/
theorem StraightLineProgram.appendConst_def {K : Type*} {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (a : K) :
    γ.appendConst zeroIdx a = γ.snoc (SLPInstr.scalarOp .add a zeroIdx) := by rfl

/-- Appends one gate computing the constant `1` via `1 + v_{zeroIdx}`. -/
def StraightLineProgram.appendOne {K : Type*} [One K] {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) :
    StraightLineProgram K n (L + 1) :=
  γ.appendConst zeroIdx 1

/-- Definitional unfolding of `StraightLineProgram.appendOne`. -/
theorem StraightLineProgram.appendOne_def {K : Type*} [One K] {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) :
    γ.appendOne zeroIdx = γ.appendConst zeroIdx 1 := by rfl

section ConstantLemmas

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- `appendZero` preserves the evaluation of all prior nodes. -/
@[simp] theorem StraightLineProgram.evalNodes_appendZero_castLE {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) (x : Fin n → A) (idx : Fin (n + L)) :
    (γ.appendZero hn).evalNodes x ⟨idx.val, by omega⟩ = γ.evalNodes x idx :=
  γ.evalNodes_snoc_castLE _ x idx

/-- The final node of `γ.appendZero hn` evaluates to `0`. -/
@[simp] theorem StraightLineProgram.evalNodes_appendZero_last {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) (x : Fin n → A) :
    (γ.appendZero hn).evalNodes x (StraightLineProgram.lastIdx n L) = 0 := by
  rw [StraightLineProgram.appendZero_def, StraightLineProgram.evalNodes_snoc_last]; simp

/-- `appendZero` preserves the symbolic polynomials of all prior nodes. -/
@[simp] theorem StraightLineProgram.polyNodes_appendZero_castLE {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) (idx : Fin (n + L)) :
    (γ.appendZero hn).polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx :=
  γ.evalNodes_appendZero_castLE hn MvPolynomial.X idx

/-- The final node of `γ.appendZero hn` computes `0`. -/
@[simp] theorem StraightLineProgram.polyNodes_appendZero_last {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) :
    (γ.appendZero hn).polyNodes (StraightLineProgram.lastIdx n L) = 0 :=
  γ.evalNodes_appendZero_last hn MvPolynomial.X

/-- `γ.appendZero hn` computes `0`. -/
theorem StraightLineProgram.computesPoly_appendZero {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) : (γ.appendZero hn).ComputesPoly 0 :=
  ⟨StraightLineProgram.lastIdx n L, γ.polyNodes_appendZero_last hn⟩

/-- `appendConst` preserves the evaluation of all prior nodes. -/
@[simp] theorem StraightLineProgram.evalNodes_appendConst_castLE {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (a : K)
    (x : Fin n → A) (idx : Fin (n + L)) :
    (γ.appendConst zeroIdx a).evalNodes x ⟨idx.val, by omega⟩ = γ.evalNodes x idx :=
  γ.evalNodes_snoc_castLE _ x idx

/-- When `zeroIdx` evaluates to `0`, the final node of `appendConst` evaluates to
`algebraMap K A a`. -/
theorem StraightLineProgram.evalNodes_appendConst_last {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (a : K)
    (x : Fin n → A) (hzero : γ.evalNodes x zeroIdx = 0) :
    (γ.appendConst zeroIdx a).evalNodes x (StraightLineProgram.lastIdx n L) =
      algebraMap K A a := by
  rw [StraightLineProgram.appendConst_def, StraightLineProgram.evalNodes_snoc_last]; simp [hzero]

/-- `appendConst` preserves the symbolic polynomials of all prior nodes. -/
@[simp] theorem StraightLineProgram.polyNodes_appendConst_castLE {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (a : K) (idx : Fin (n + L)) :
    (γ.appendConst zeroIdx a).polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx :=
  γ.evalNodes_appendConst_castLE zeroIdx a MvPolynomial.X idx

/-- When `γ.polyNodes zeroIdx = 0`, the final node of `appendConst` computes `C a`. -/
theorem StraightLineProgram.polyNodes_appendConst_last {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (a : K)
    (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.appendConst zeroIdx a).polyNodes (StraightLineProgram.lastIdx n L) = MvPolynomial.C a :=
  γ.evalNodes_appendConst_last zeroIdx a MvPolynomial.X hzero

/-- When `γ.polyNodes zeroIdx = 0`, `γ.appendConst zeroIdx a` computes `C a`. -/
theorem StraightLineProgram.computesPoly_appendConst {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (a : K)
    (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.appendConst zeroIdx a).ComputesPoly (MvPolynomial.C a) :=
  ⟨StraightLineProgram.lastIdx n L, γ.polyNodes_appendConst_last zeroIdx a hzero⟩

/-- `appendOne` preserves the evaluation of all prior nodes. -/
@[simp] theorem StraightLineProgram.evalNodes_appendOne_castLE {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L))
    (x : Fin n → A) (idx : Fin (n + L)) :
    (γ.appendOne zeroIdx).evalNodes x ⟨idx.val, by omega⟩ = γ.evalNodes x idx :=
  γ.evalNodes_appendConst_castLE zeroIdx 1 x idx

/-- When `zeroIdx` evaluates to `0`, the final node of `appendOne` evaluates to `1`. -/
theorem StraightLineProgram.evalNodes_appendOne_last {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L))
    (x : Fin n → A) (hzero : γ.evalNodes x zeroIdx = 0) :
    (γ.appendOne zeroIdx).evalNodes x (StraightLineProgram.lastIdx n L) = 1 := by
  rw [StraightLineProgram.appendOne_def, γ.evalNodes_appendConst_last zeroIdx 1 x hzero, map_one]

/-- `appendOne` preserves the symbolic polynomials of all prior nodes. -/
@[simp] theorem StraightLineProgram.polyNodes_appendOne_castLE {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (idx : Fin (n + L)) :
    (γ.appendOne zeroIdx).polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx :=
  γ.polyNodes_appendConst_castLE zeroIdx 1 idx

/-- When `γ.polyNodes zeroIdx = 0`, the final node of `appendOne` computes `1`. -/
theorem StraightLineProgram.polyNodes_appendOne_last {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.appendOne zeroIdx).polyNodes (StraightLineProgram.lastIdx n L) = 1 :=
  γ.evalNodes_appendOne_last zeroIdx MvPolynomial.X hzero

/-- When `γ.polyNodes zeroIdx = 0`, `γ.appendOne zeroIdx` computes `1`. -/
theorem StraightLineProgram.computesPoly_appendOne {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.appendOne zeroIdx).ComputesPoly 1 :=
  ⟨StraightLineProgram.lastIdx n L, γ.polyNodes_appendOne_last zeroIdx hzero⟩

end ConstantLemmas

/-! ### Linear Summation and Dot-Product Builders -/

/-- Output node index for `sumNodes`: `zeroIdx` for `0` terms, and `lastIdx n (L + k)` for
`k + 1` terms. -/
def StraightLineProgram.sumNodesOutIdx {n L : ℕ} (zeroIdx : Fin (n + L)) :
    (k : ℕ) → Fin (n + (L + k))
  | 0 => zeroIdx
  | k + 1 => StraightLineProgram.lastIdx n (L + k)

/-- `sumNodesOutIdx` for `0` summands is `zeroIdx`. -/
@[simp] theorem StraightLineProgram.sumNodesOutIdx_zero {n L : ℕ} (zeroIdx : Fin (n + L)) :
    StraightLineProgram.sumNodesOutIdx zeroIdx 0 = zeroIdx := by rfl

/-- `sumNodesOutIdx` for `k + 1` summands is `lastIdx n (L + k)`. -/
@[simp] theorem StraightLineProgram.sumNodesOutIdx_succ {n L : ℕ} (zeroIdx : Fin (n + L))
    (k : ℕ) :
    StraightLineProgram.sumNodesOutIdx zeroIdx (k + 1) =
      StraightLineProgram.lastIdx n (L + k) := by rfl

/-- Appends `k` addition gates to `γ` to accumulate `∑ j : Fin k, v_{terms j}` from `zeroIdx`. -/
def StraightLineProgram.sumNodes {K : Type*} {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) :
    {k : ℕ} → (terms : Fin k → Fin (n + L)) → StraightLineProgram K n (L + k)
  | 0, _ => γ
  | k + 1, terms =>
    let prev := γ.sumNodes zeroIdx (fun i ↦ terms i.castSucc)
    let accIdx : Fin (n + (L + k)) := StraightLineProgram.sumNodesOutIdx zeroIdx k
    prev.snoc (SLPInstr.binaryOp .add accIdx ⟨(terms (Fin.last k)).val, by omega⟩)

/-- Summing `0` terms leaves `γ` unchanged. -/
@[simp] theorem StraightLineProgram.sumNodes_zero {K : Type*} {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (terms : Fin 0 → Fin (n + L)) :
    γ.sumNodes zeroIdx terms = γ := by rfl

/-- Output node index for `dotProductNodes`: `zeroIdx` for `0` terms, and
`lastIdx n (L + 2 * k + 1)` for `k + 1` terms. -/
def StraightLineProgram.dotProductOutIdx {n L : ℕ} (zeroIdx : Fin (n + L)) :
    (k : ℕ) → Fin (n + (L + 2 * k))
  | 0 => zeroIdx
  | k + 1 => StraightLineProgram.lastIdx n (L + 2 * k + 1)

/-- `dotProductOutIdx` for `0` terms is `zeroIdx`. -/
@[simp] theorem StraightLineProgram.dotProductOutIdx_zero {n L : ℕ} (zeroIdx : Fin (n + L)) :
    StraightLineProgram.dotProductOutIdx zeroIdx 0 = zeroIdx := by rfl

/-- `dotProductOutIdx` for `k + 1` terms is `lastIdx n (L + 2 * k + 1)`. -/
@[simp] theorem StraightLineProgram.dotProductOutIdx_succ {n L : ℕ} (zeroIdx : Fin (n + L))
    (k : ℕ) :
    StraightLineProgram.dotProductOutIdx zeroIdx (k + 1) =
      StraightLineProgram.lastIdx n (L + 2 * k + 1) := by rfl

/-- Appends `2 * k` gates to `γ` to compute `∑ j : Fin k, v_{a j} * v_{b j}` from `zeroIdx`. -/
def StraightLineProgram.dotProductNodes {K : Type*} {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) :
    {k : ℕ} → (a b : Fin k → Fin (n + L)) → StraightLineProgram K n (L + 2 * k)
  | 0, _, _ => γ
  | k + 1, a, b =>
    let prev := γ.dotProductNodes zeroIdx (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    let accIdx : Fin (n + (L + 2 * k)) := StraightLineProgram.dotProductOutIdx zeroIdx k
    let prodStep := prev.snoc (SLPInstr.binaryOp .mul
      ⟨(a (Fin.last k)).val, by omega⟩ ⟨(b (Fin.last k)).val, by omega⟩)
    prodStep.snoc (SLPInstr.binaryOp .add
      ⟨accIdx.val, by omega⟩ (StraightLineProgram.lastIdx n (L + 2 * k)))

/-- A length-`0` dot product leaves `γ` unchanged. -/
@[simp] theorem StraightLineProgram.dotProductNodes_zero {K : Type*} {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) (a b : Fin 0 → Fin (n + L)) :
    γ.dotProductNodes zeroIdx a b = γ := by rfl

section LinearLemmas

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- `sumNodes` preserves the evaluation of all prior `n + L` nodes of `γ`. -/
theorem StraightLineProgram.sumNodes_evalNodes_castLE {n L : ℕ} (γ : StraightLineProgram K n L)
    (zeroIdx : Fin (n + L)) {k : ℕ} (terms : Fin k → Fin (n + L))
    (x : Fin n → A) (idx : Fin (n + L)) :
    (γ.sumNodes zeroIdx terms).evalNodes x ⟨idx.val, by omega⟩ = γ.evalNodes x idx := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := StraightLineProgram.evalNodes_snoc_castLE
      (γ.sumNodes zeroIdx (fun i ↦ terms i.castSucc))
      (SLPInstr.binaryOp .add (StraightLineProgram.sumNodesOutIdx zeroIdx k)
        ⟨(terms (Fin.last k)).val, by omega⟩) x ⟨idx.val, by omega⟩
    exact hstep.trans (ih (fun i ↦ terms i.castSucc))

/-- When `γ.evalNodes x zeroIdx = 0`, `sumNodes` evaluates at `sumNodesOutIdx zeroIdx k` to
`∑ j : Fin k, γ.evalNodes x (terms j)`. -/
theorem StraightLineProgram.sumNodes_evalNodes_outIdx {n L : ℕ} (γ : StraightLineProgram K n L)
    (zeroIdx : Fin (n + L)) {k : ℕ} (terms : Fin k → Fin (n + L))
    (x : Fin n → A) (hzero : γ.evalNodes x zeroIdx = 0) :
    (γ.sumNodes zeroIdx terms).evalNodes x (StraightLineProgram.sumNodesOutIdx zeroIdx k) =
      ∑ j : Fin k, γ.evalNodes x (terms j) := by
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    change ((γ.sumNodes zeroIdx (fun i ↦ terms i.castSucc)).snoc _).evalNodes x
      (StraightLineProgram.lastIdx n (L + k)) = _
    rw [StraightLineProgram.evalNodes_snoc_last, SLPInstr.eval_binaryOp, ArithOp.eval_add,
      ih (fun i ↦ terms i.castSucc), γ.sumNodes_evalNodes_castLE, Fin.sum_univ_castSucc]

/-- `sumNodes` preserves the symbolic polynomials of all prior `n + L` nodes of `γ`. -/
theorem StraightLineProgram.sumNodes_polyNodes_castLE {n L k : ℕ} (γ : StraightLineProgram K n L)
    (zeroIdx : Fin (n + L)) (terms : Fin k → Fin (n + L)) (idx : Fin (n + L)) :
    (γ.sumNodes zeroIdx terms).polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx :=
  γ.sumNodes_evalNodes_castLE zeroIdx terms MvPolynomial.X idx

/-- When `γ.polyNodes zeroIdx = 0`, `sumNodes` computes `∑ j, γ.polyNodes (terms j)` at
`sumNodesOutIdx zeroIdx k`. -/
theorem StraightLineProgram.sumNodes_polyNodes_outIdx {n L k : ℕ} (γ : StraightLineProgram K n L)
    (zeroIdx : Fin (n + L)) (terms : Fin k → Fin (n + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.sumNodes zeroIdx terms).polyNodes (StraightLineProgram.sumNodesOutIdx zeroIdx k) =
      ∑ j : Fin k, γ.polyNodes (terms j) :=
  γ.sumNodes_evalNodes_outIdx zeroIdx terms MvPolynomial.X hzero

/-- When `γ.polyNodes zeroIdx = 0`, the final node `lastIdx n (L + k)` of `sumNodes` for
`k + 1` summands computes `∑ j : Fin (k + 1), γ.polyNodes (terms j)`. -/
theorem StraightLineProgram.sumNodes_polyNodes_last {n L k : ℕ} (γ : StraightLineProgram K n L)
    (zeroIdx : Fin (n + L)) (terms : Fin (k + 1) → Fin (n + L))
    (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.sumNodes zeroIdx terms).polyNodes (StraightLineProgram.lastIdx n (L + k)) =
      ∑ j : Fin (k + 1), γ.polyNodes (terms j) :=
  γ.sumNodes_polyNodes_outIdx zeroIdx terms hzero

/-- When `γ.polyNodes zeroIdx = 0`, `sumNodes` computes `∑ j : Fin k, γ.polyNodes (terms j)`. -/
theorem StraightLineProgram.computesPoly_sumNodes {n L k : ℕ} (γ : StraightLineProgram K n L)
    (zeroIdx : Fin (n + L)) (terms : Fin k → Fin (n + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.sumNodes zeroIdx terms).ComputesPoly (∑ j : Fin k, γ.polyNodes (terms j)) :=
  ⟨StraightLineProgram.sumNodesOutIdx zeroIdx k, γ.sumNodes_polyNodes_outIdx zeroIdx terms hzero⟩

/-- `dotProductNodes` preserves the evaluation of all prior `n + L` nodes of `γ`. -/
theorem StraightLineProgram.dotProductNodes_evalNodes_castLE {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) {k : ℕ}
    (a b : Fin k → Fin (n + L)) (x : Fin n → A) (idx : Fin (n + L)) :
    (γ.dotProductNodes zeroIdx a b).evalNodes x ⟨idx.val, by omega⟩ = γ.evalNodes x idx := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let prev := γ.dotProductNodes zeroIdx (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    let prodStep := prev.snoc (SLPInstr.binaryOp .mul
      ⟨(a (Fin.last k)).val, by omega⟩ ⟨(b (Fin.last k)).val, by omega⟩)
    have h₁ := StraightLineProgram.evalNodes_snoc_castLE prodStep
      (SLPInstr.binaryOp .add ⟨(StraightLineProgram.dotProductOutIdx zeroIdx k).val, by omega⟩
        (StraightLineProgram.lastIdx n (L + 2 * k))) x ⟨idx.val, by omega⟩
    have h₂ := StraightLineProgram.evalNodes_snoc_castLE prev
      (SLPInstr.binaryOp .mul ⟨(a (Fin.last k)).val, by omega⟩ ⟨(b (Fin.last k)).val, by omega⟩)
      x ⟨idx.val, by omega⟩
    exact h₁.trans (h₂.trans (ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)))

/-- When `γ.evalNodes x zeroIdx = 0`, `dotProductNodes` evaluates at `dotProductOutIdx zeroIdx k`
to `∑ j : Fin k, γ.evalNodes x (a j) * γ.evalNodes x (b j)`. -/
theorem StraightLineProgram.dotProductNodes_evalNodes_outIdx {n L : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L)) {k : ℕ}
    (a b : Fin k → Fin (n + L)) (x : Fin n → A) (hzero : γ.evalNodes x zeroIdx = 0) :
    (γ.dotProductNodes zeroIdx a b).evalNodes x (StraightLineProgram.dotProductOutIdx zeroIdx k) =
      ∑ j : Fin k, γ.evalNodes x (a j) * γ.evalNodes x (b j) := by
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    let prev := γ.dotProductNodes zeroIdx (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    let prodStep := prev.snoc (SLPInstr.binaryOp .mul
      ⟨(a (Fin.last k)).val, by omega⟩ ⟨(b (Fin.last k)).val, by omega⟩)
    change (prodStep.snoc _).evalNodes x (StraightLineProgram.lastIdx n (L + 2 * k + 1)) = _
    rw [StraightLineProgram.evalNodes_snoc_last, SLPInstr.eval_binaryOp, ArithOp.eval_add]
    have hacc : prodStep.evalNodes x
        ⟨(StraightLineProgram.dotProductOutIdx zeroIdx k).val, by omega⟩ =
        ∑ j : Fin k, γ.evalNodes x (a j.castSucc) * γ.evalNodes x (b j.castSucc) :=
      (StraightLineProgram.evalNodes_snoc_castLE prev _ x
        (StraightLineProgram.dotProductOutIdx zeroIdx k)).trans
        (ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc))
    have hprod : prodStep.evalNodes x (StraightLineProgram.lastIdx n (L + 2 * k)) =
        γ.evalNodes x (a (Fin.last k)) * γ.evalNodes x (b (Fin.last k)) := by
      rw [StraightLineProgram.evalNodes_snoc_last, SLPInstr.eval_binaryOp, ArithOp.eval_mul,
        γ.dotProductNodes_evalNodes_castLE, γ.dotProductNodes_evalNodes_castLE]
    rw [hacc, hprod, Fin.sum_univ_castSucc]

/-- `dotProductNodes` preserves the symbolic polynomials of all prior `n + L` nodes of `γ`. -/
theorem StraightLineProgram.dotProductNodes_polyNodes_castLE {n L k : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L))
    (a b : Fin k → Fin (n + L)) (idx : Fin (n + L)) :
    (γ.dotProductNodes zeroIdx a b).polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx :=
  γ.dotProductNodes_evalNodes_castLE zeroIdx a b MvPolynomial.X idx

/-- When `γ.polyNodes zeroIdx = 0`, `dotProductNodes` computes
`∑ j : Fin k, γ.polyNodes (a j) * γ.polyNodes (b j)` at `dotProductOutIdx zeroIdx k`. -/
theorem StraightLineProgram.dotProductNodes_polyNodes_outIdx {n L k : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L))
    (a b : Fin k → Fin (n + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.dotProductNodes zeroIdx a b).polyNodes (StraightLineProgram.dotProductOutIdx zeroIdx k) =
      ∑ j : Fin k, γ.polyNodes (a j) * γ.polyNodes (b j) :=
  γ.dotProductNodes_evalNodes_outIdx zeroIdx a b MvPolynomial.X hzero

/-- When `γ.polyNodes zeroIdx = 0`, the final node `lastIdx n (L + 2 * k + 1)` of
`dotProductNodes` for `k + 1` terms computes the inner product. -/
theorem StraightLineProgram.dotProductNodes_polyNodes_last {n L k : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L))
    (a b : Fin (k + 1) → Fin (n + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.dotProductNodes zeroIdx a b).polyNodes (StraightLineProgram.lastIdx n (L + 2 * k + 1)) =
      ∑ j : Fin (k + 1), γ.polyNodes (a j) * γ.polyNodes (b j) :=
  γ.dotProductNodes_polyNodes_outIdx zeroIdx a b hzero

/-- When `γ.polyNodes zeroIdx = 0`, `dotProductNodes` computes
`∑ j : Fin k, γ.polyNodes (a j) * γ.polyNodes (b j)`. -/
theorem StraightLineProgram.computesPoly_dotProductNodes {n L k : ℕ}
    (γ : StraightLineProgram K n L) (zeroIdx : Fin (n + L))
    (a b : Fin k → Fin (n + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    (γ.dotProductNodes zeroIdx a b).ComputesPoly
      (∑ j : Fin k, γ.polyNodes (a j) * γ.polyNodes (b j)) :=
  ⟨StraightLineProgram.dotProductOutIdx zeroIdx k,
    γ.dotProductNodes_polyNodes_outIdx zeroIdx a b hzero⟩

end LinearLemmas

/-! ### Circuit Composition and Program Concatenation -/

/-- Node-index translation map for composing a length-`L₂` program in `m` variables onto output
nodes `outs : Fin m → Fin (n + L₁)` of a length-`L₁` program in `n` variables. -/
def StraightLineProgram.composeIdx {n m L₁ : ℕ} (outs : Fin m → Fin (n + L₁))
    (L₂ : ℕ) (idx : Fin (m + L₂)) : Fin (n + (L₁ + L₂)) :=
  if h : idx.val < m then
    ⟨(outs ⟨idx.val, h⟩).val, by omega⟩
  else
    ⟨n + L₁ + (idx.val - m), by omega⟩

/-- On an input index `idx.val < m`, `composeIdx` routes to `outs ⟨idx.val, h⟩`. -/
theorem StraightLineProgram.composeIdx_lt {n m L₁ : ℕ} (outs : Fin m → Fin (n + L₁))
    (L₂ : ℕ) (idx : Fin (m + L₂)) (h : idx.val < m) :
    StraightLineProgram.composeIdx outs L₂ idx = ⟨(outs ⟨idx.val, h⟩).val, by omega⟩ := by
  change (if h' : idx.val < m then (⟨(outs ⟨idx.val, h'⟩).val, by omega⟩ : Fin (n + (L₁ + L₂)))
    else ⟨n + L₁ + (idx.val - m), by omega⟩) = _
  split_ifs
  rfl

/-- On a computed index `m ≤ idx.val`, `composeIdx` shifts `idx.val - m` past `n + L₁`. -/
theorem StraightLineProgram.composeIdx_ge {n m L₁ : ℕ} (outs : Fin m → Fin (n + L₁))
    (L₂ : ℕ) (idx : Fin (m + L₂)) (h : m ≤ idx.val) :
    StraightLineProgram.composeIdx outs L₂ idx = ⟨n + L₁ + (idx.val - m), by omega⟩ := by
  change (if h' : idx.val < m then (⟨(outs ⟨idx.val, h'⟩).val, by omega⟩ : Fin (n + (L₁ + L₂)))
    else ⟨n + L₁ + (idx.val - m), by omega⟩) = _
  rw [dite_eq_right_iff.mpr (fun h' ↦ by omega)]

/-- On `varIdx L₂ j`, `composeIdx` routes to `outs j`. -/
@[simp] theorem StraightLineProgram.composeIdx_varIdx {n m L₁ : ℕ} (outs : Fin m → Fin (n + L₁))
    (L₂ : ℕ) (j : Fin m) :
    StraightLineProgram.composeIdx outs L₂ (StraightLineProgram.varIdx L₂ j) =
      ⟨(outs j).val, by omega⟩ := by
  rw [StraightLineProgram.composeIdx_lt outs L₂ (StraightLineProgram.varIdx L₂ j) j.isLt]
  rfl

/-- `composeIdx` commutes with embedding `Fin (m + L₂)` into `Fin (m + (L₂ + 1))`. -/
@[simp] theorem StraightLineProgram.composeIdx_castLE {n m L₁ : ℕ} (outs : Fin m → Fin (n + L₁))
    (L₂ : ℕ) (idx : Fin (m + L₂)) :
    StraightLineProgram.composeIdx outs (L₂ + 1) ⟨idx.val, by omega⟩ =
      ⟨(StraightLineProgram.composeIdx outs L₂ idx).val, by omega⟩ := by
  apply Fin.ext
  dsimp only
  by_cases h : idx.val < m
  · rw [StraightLineProgram.composeIdx_lt outs (L₂ + 1) ⟨idx.val, by omega⟩ h,
      StraightLineProgram.composeIdx_lt outs L₂ idx h]
  · have hge : m ≤ idx.val := by omega
    rw [StraightLineProgram.composeIdx_ge outs (L₂ + 1) ⟨idx.val, by omega⟩ hge,
      StraightLineProgram.composeIdx_ge outs L₂ idx hge]

/-- `composeIdx` maps `lastIdx m L₂` to `lastIdx n (L₁ + L₂)`. -/
@[simp] theorem StraightLineProgram.composeIdx_lastIdx {n m L₁ : ℕ} (outs : Fin m → Fin (n + L₁))
    (L₂ : ℕ) :
    StraightLineProgram.composeIdx outs (L₂ + 1) (StraightLineProgram.lastIdx m L₂) =
      StraightLineProgram.lastIdx n (L₁ + L₂) := by
  rw [StraightLineProgram.composeIdx_ge outs (L₂ + 1) (StraightLineProgram.lastIdx m L₂)
    (by simp)]
  ext
  simp [StraightLineProgram.lastIdx_def]
  omega

/-- Composes `γ₁` with `γ₂` by wiring the `m` inputs of `γ₂` to `outs` of `γ₁`. -/
def StraightLineProgram.compose {K : Type*} {n m L₁ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁)) :
    {L₂ : ℕ} → StraightLineProgram K m L₂ → StraightLineProgram K n (L₁ + L₂)
  | 0, .nil => γ₁
  | L₂ + 1, .snoc prog instr =>
    (γ₁.compose outs prog).snoc (instr.mapIdx (StraightLineProgram.composeIdx outs L₂))

/-- Composing with `.nil` returns `γ₁`. -/
@[simp] theorem StraightLineProgram.compose_nil {K : Type*} {n m L₁ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁)) :
    γ₁.compose outs (StraightLineProgram.nil : StraightLineProgram K m 0) = γ₁ := by rfl

/-- Composing with `prog.snoc instr` appends the reindexed gate to `γ₁.compose outs prog`. -/
@[simp] theorem StraightLineProgram.compose_snoc {K : Type*} {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (prog : StraightLineProgram K m L₂) (instr : SLPInstr K (m + L₂)) :
    γ₁.compose outs (prog.snoc instr) =
      (γ₁.compose outs prog).snoc (instr.mapIdx (StraightLineProgram.composeIdx outs L₂)) := by rfl

/-- Sequential concatenation of two straight-line programs in the same `n` variables, defined as
composition with the input variable nodes `varIdx L₁`. -/
def StraightLineProgram.append {K : Type*} {n L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂) :
    StraightLineProgram K n (L₁ + L₂) :=
  γ₁.compose (StraightLineProgram.varIdx L₁) γ₂

/-- Definitional unfolding of `StraightLineProgram.append`. -/
theorem StraightLineProgram.append_def {K : Type*} {n L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂) :
    γ₁.append γ₂ = γ₁.compose (StraightLineProgram.varIdx L₁) γ₂ := by rfl

section ComposeLemmas

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Composition preserves the evaluation of every node of `γ₁`. -/
theorem StraightLineProgram.compose_evalNodes_left {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (γ₂ : StraightLineProgram K m L₂) (x : Fin n → A) (idx : Fin (n + L₁)) :
    (γ₁.compose outs γ₂).evalNodes x ⟨idx.val, by omega⟩ = γ₁.evalNodes x idx := by
  induction γ₂ with
  | nil => rfl
  | @snoc L₂ prog instr ih =>
    rw [StraightLineProgram.compose_snoc]
    exact (StraightLineProgram.evalNodes_snoc_castLE (γ₁.compose outs prog)
      (instr.mapIdx (StraightLineProgram.composeIdx outs L₂)) x ⟨idx.val, by omega⟩).trans ih

/-- At `composeIdx outs L₂ idx`, `γ₁.compose outs γ₂` evaluates at `x` to node `idx` of `γ₂`
evaluated at `fun j ↦ γ₁.evalNodes x (outs j)`. -/
theorem StraightLineProgram.compose_evalNodes_right {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (γ₂ : StraightLineProgram K m L₂) (x : Fin n → A) (idx : Fin (m + L₂)) :
    (γ₁.compose outs γ₂).evalNodes x (StraightLineProgram.composeIdx outs L₂ idx) =
      γ₂.evalNodes (fun j ↦ γ₁.evalNodes x (outs j)) idx := by
  induction γ₂ with
  | nil =>
    rw [StraightLineProgram.compose_nil,
      StraightLineProgram.composeIdx_lt outs 0 idx (by omega),
      StraightLineProgram.evalNodes_nil]
    rfl
  | @snoc L₂ prog instr ih =>
    by_cases h : idx.val < m + L₂
    · let idx' : Fin (m + L₂) := ⟨idx.val, h⟩
      have hidx : idx = ⟨idx'.val, by omega⟩ := rfl
      rw [hidx, StraightLineProgram.compose_snoc,
        StraightLineProgram.composeIdx_castLE outs L₂ idx',
        StraightLineProgram.evalNodes_snoc_castLE, StraightLineProgram.evalNodes_snoc_castLE]
      exact ih idx'
    · have hlast : idx = StraightLineProgram.lastIdx m L₂ := by
        ext; simp [StraightLineProgram.lastIdx_def]; omega
      rw [hlast, StraightLineProgram.compose_snoc, StraightLineProgram.composeIdx_lastIdx,
        StraightLineProgram.evalNodes_snoc_last, StraightLineProgram.evalNodes_snoc_last,
        SLPInstr.eval_mapIdx]
      have hfun : (fun i : Fin (m + L₂) ↦
          (γ₁.compose outs prog).evalNodes x (StraightLineProgram.composeIdx outs L₂ i)) =
          prog.evalNodes (fun j ↦ γ₁.evalNodes x (outs j)) := funext ih
      rw [hfun]

/-- Composition preserves the symbolic polynomial of every node of `γ₁`. -/
theorem StraightLineProgram.compose_polyNodes_left {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (γ₂ : StraightLineProgram K m L₂) (idx : Fin (n + L₁)) :
    (γ₁.compose outs γ₂).polyNodes ⟨idx.val, by omega⟩ = γ₁.polyNodes idx :=
  γ₁.compose_evalNodes_left outs γ₂ MvPolynomial.X idx

/-- At `composeIdx outs L₂ idx`, the symbolic polynomial of `γ₁.compose outs γ₂` is
`MvPolynomial.aeval (fun j ↦ γ₁.polyNodes (outs j)) (γ₂.polyNodes idx)`. -/
theorem StraightLineProgram.compose_polyNodes_right {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (γ₂ : StraightLineProgram K m L₂) (idx : Fin (m + L₂)) :
    (γ₁.compose outs γ₂).polyNodes (StraightLineProgram.composeIdx outs L₂ idx) =
      MvPolynomial.aeval (fun j ↦ γ₁.polyNodes (outs j)) (γ₂.polyNodes idx) := by
  rw [StraightLineProgram.polyNodes_def, StraightLineProgram.compose_evalNodes_right,
    γ₂.evalNodes_eq_aeval_polyNodes]
  rfl

/-- Every polynomial computed by `γ₁` remains computed by `γ₁.compose outs γ₂`. -/
theorem StraightLineProgram.computesPoly_compose_of_left {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (γ₂ : StraightLineProgram K m L₂) {p : MvPolynomial (Fin n) K} (hp : γ₁.ComputesPoly p) :
    (γ₁.compose outs γ₂).ComputesPoly p := by
  rcases hp with ⟨idx, rfl⟩
  exact ⟨⟨idx.val, by omega⟩, γ₁.compose_polyNodes_left outs γ₂ idx⟩

/-- If `γ₂` computes `q`, then `γ₁.compose outs γ₂` computes
`MvPolynomial.aeval (fun j ↦ γ₁.polyNodes (outs j)) q`. -/
theorem StraightLineProgram.computesPoly_compose_of_right {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (γ₂ : StraightLineProgram K m L₂) {q : MvPolynomial (Fin m) K} (hq : γ₂.ComputesPoly q) :
    (γ₁.compose outs γ₂).ComputesPoly
      (MvPolynomial.aeval (fun j ↦ γ₁.polyNodes (outs j)) q) := by
  rcases hq with ⟨idx, rfl⟩
  exact ⟨StraightLineProgram.composeIdx outs L₂ idx, γ₁.compose_polyNodes_right outs γ₂ idx⟩

/-- Every family computed by `γ₁` remains computed by `γ₁.compose outs γ₂`. -/
theorem StraightLineProgram.computesFamily_compose_of_left {n m r L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (γ₂ : StraightLineProgram K m L₂) {H : Fin r → MvPolynomial (Fin n) K}
    (hH : γ₁.ComputesFamily H) :
    (γ₁.compose outs γ₂).ComputesFamily H :=
  fun j ↦ γ₁.computesPoly_compose_of_left outs γ₂ (hH j)

/-- If `γ₂` computes a family `Q`, then `γ₁.compose outs γ₂` computes the substituted family. -/
theorem StraightLineProgram.computesFamily_compose_of_right {n m r L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (outs : Fin m → Fin (n + L₁))
    (γ₂ : StraightLineProgram K m L₂) {Q : Fin r → MvPolynomial (Fin m) K}
    (hQ : γ₂.ComputesFamily Q) :
    (γ₁.compose outs γ₂).ComputesFamily
      (fun j ↦ MvPolynomial.aeval (fun i ↦ γ₁.polyNodes (outs i)) (Q j)) :=
  fun j ↦ γ₁.computesPoly_compose_of_right outs γ₂ (hQ j)

/-- Concatenation preserves the evaluation of every node of `γ₁`. -/
theorem StraightLineProgram.append_evalNodes_left {n L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂)
    (x : Fin n → A) (idx : Fin (n + L₁)) :
    (γ₁.append γ₂).evalNodes x ⟨idx.val, by omega⟩ = γ₁.evalNodes x idx :=
  γ₁.compose_evalNodes_left (StraightLineProgram.varIdx L₁) γ₂ x idx

/-- Concatenation preserves the evaluation of every node of `γ₂` at its translated index. -/
theorem StraightLineProgram.append_evalNodes_right {n L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂)
    (x : Fin n → A) (idx : Fin (n + L₂)) :
    (γ₁.append γ₂).evalNodes x
        (StraightLineProgram.composeIdx (StraightLineProgram.varIdx L₁) L₂ idx) =
      γ₂.evalNodes x idx := by
  rw [StraightLineProgram.append_def, StraightLineProgram.compose_evalNodes_right]
  have hx : (fun j : Fin n ↦ γ₁.evalNodes x (StraightLineProgram.varIdx L₁ j)) = x :=
    funext fun j ↦ γ₁.evalNodes_varIdx x j
  rw [hx]

/-- Concatenation preserves the symbolic polynomial of every node of `γ₁`. -/
theorem StraightLineProgram.append_polyNodes_left {n L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂) (idx : Fin (n + L₁)) :
    (γ₁.append γ₂).polyNodes ⟨idx.val, by omega⟩ = γ₁.polyNodes idx :=
  γ₁.append_evalNodes_left γ₂ MvPolynomial.X idx

/-- Concatenation preserves the symbolic polynomial of every node of `γ₂` at its translated
index. -/
theorem StraightLineProgram.append_polyNodes_right {n L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂) (idx : Fin (n + L₂)) :
    (γ₁.append γ₂).polyNodes
        (StraightLineProgram.composeIdx (StraightLineProgram.varIdx L₁) L₂ idx) =
      γ₂.polyNodes idx :=
  γ₁.append_evalNodes_right γ₂ MvPolynomial.X idx

/-- Every polynomial computed by `γ₁` is also computed by `γ₁.append γ₂`. -/
theorem StraightLineProgram.computesPoly_append_of_left {n L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂)
    {p : MvPolynomial (Fin n) K} (hp : γ₁.ComputesPoly p) :
    (γ₁.append γ₂).ComputesPoly p :=
  γ₁.computesPoly_compose_of_left (StraightLineProgram.varIdx L₁) γ₂ hp

/-- Every polynomial computed by `γ₂` is also computed by `γ₁.append γ₂`. -/
theorem StraightLineProgram.computesPoly_append_of_right {n L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂)
    {q : MvPolynomial (Fin n) K} (hq : γ₂.ComputesPoly q) :
    (γ₁.append γ₂).ComputesPoly q := by
  rcases hq with ⟨idx, rfl⟩
  exact ⟨StraightLineProgram.composeIdx (StraightLineProgram.varIdx L₁) L₂ idx,
    γ₁.append_polyNodes_right γ₂ idx⟩

/-- Every family computed by `γ₁` is also computed by `γ₁.append γ₂`. -/
theorem StraightLineProgram.computesFamily_append_of_left {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂)
    {H : Fin m → MvPolynomial (Fin n) K} (hH : γ₁.ComputesFamily H) :
    (γ₁.append γ₂).ComputesFamily H :=
  fun j ↦ γ₁.computesPoly_append_of_left γ₂ (hH j)

/-- Every family computed by `γ₂` is also computed by `γ₁.append γ₂`. -/
theorem StraightLineProgram.computesFamily_append_of_right {n m L₁ L₂ : ℕ}
    (γ₁ : StraightLineProgram K n L₁) (γ₂ : StraightLineProgram K n L₂)
    {H : Fin m → MvPolynomial (Fin n) K} (hH : γ₂.ComputesFamily H) :
    (γ₁.append γ₂).ComputesFamily H :=
  fun j ↦ γ₁.computesPoly_append_of_right γ₂ (hH j)

end ComposeLemmas

end Computability
