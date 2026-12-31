module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Function.Basic

import Mathlib.Data.List.TakeDrop

/-!
# Random-Access Machines (Word RAM), Block Composition, and Linear-Time Bounds

This module develops a unit-cost Random-Access Machine (RAM / Register Machine) model over
natural-number registers and unbounded natural-number-addressed memory, together with compositional
program-block reasoning, bounded loop invariants, cell-probe locality, linear-time complexity
predicates, nontrivial linear-time algorithms, and an $\Omega(n)$ cell-probe lower bound:

- Instruction set `PaperLib.Computability.RAMInstr` with constants, register-to-register moves,
  addition, truncated subtraction, indirect memory load/store, unconditional and conditional jumps,
  and halting, together with jump-target relocation `PaperLib.Computability.RAMInstr.relocate`.
- Machine configurations `PaperLib.Computability.RAMState` (`pc`, `reg`, `mem`, `halted`), PC
  shifting `PaperLib.Computability.RAMState.shiftPC`, and input initialization
  `PaperLib.Computability.RAMState.ofList` storing `xs.length` in register $0$ and `xs[i]` in
  memory cell $i$ (defaulting to $0$ beyond `xs.length`).
- Total deterministic single-step execution `PaperLib.Computability.RAMProgram.step`, multi-step
  traces `PaperLib.Computability.RAMProgram.run`, halting predicates
  (`PaperLib.Computability.RAMProgram.HaltsIn`, `PaperLib.Computability.RAMProgram.Halts`), least
  halting time `PaperLib.Computability.RAMProgram.evalTime`, and output functional
  `PaperLib.Computability.RAMProgram.evalOutput`.
- Sequential block concatenation `PaperLib.Computability.RAMProgram.seq`, block embedding
  `PaperLib.Computability.RAMProgram.EmbeddedAt`, simulation under relocation
  (`PaperLib.Computability.RAMProgram.run_of_embeddedAt`,
  `PaperLib.Computability.RAMProgram.seq_run_exit`), and general bounded `for`-loop and early-exit
  `while`-loop step-count theorems (`PaperLib.Computability.RAMProgram.run_forLoop`,
  `PaperLib.Computability.RAMProgram.exists_run_whileLoop`).
- Indirect read-address tracking (`PaperLib.Computability.RAMProgram.readAddresses`,
  `PaperLib.Computability.RAMProgram.card_readAddresses_le`) and cell-probe execution invariance
  (`PaperLib.Computability.RAMProgram.run_congr_of_eq_on_readAddresses`).
- Time-bounded and linear-time function/decision classes (`PaperLib.Computability.ComputesInTime`,
  `PaperLib.Computability.ComputesInLinearTime`, `PaperLib.Computability.DecidesInTime`,
  `PaperLib.Computability.DecidesInLinearTime`), explicit $O(n)$ RAM programs for list summation
  (`PaperLib.Computability.arraySumProg`, `PaperLib.Computability.computesInLinearTime_listSum`)
  and zero detection (`PaperLib.Computability.hasZeroProg`,
  `PaperLib.Computability.decidesInLinearTime_hasZero`), halting/non-halting separation
  (`PaperLib.Computability.haltProg`, `PaperLib.Computability.loopProg`), and the sharp $\Omega(n)$
  cell-probe lower bound for zero detection (`PaperLib.Computability.not_exists_sublinear_hasZero`,
  `PaperLib.Computability.not_decidesInTime_hasZero_of_exists_lt`).

## Main declarations

- `PaperLib.Computability.RAMInstr`, `PaperLib.Computability.RAMInstr.relocate`,
  `PaperLib.Computability.RAMInstr.exec`: unit-cost RAM instruction set, jump relocation, and
  single-instruction semantics.
- `PaperLib.Computability.RAMState`, `PaperLib.Computability.RAMState.shiftPC`,
  `PaperLib.Computability.RAMState.ofList`: RAM configurations, PC shifting, and list input
  encoding.
- `PaperLib.Computability.RAMProgram`, `PaperLib.Computability.RAMProgram.step`,
  `PaperLib.Computability.RAMProgram.run`, `PaperLib.Computability.RAMProgram.HaltsIn`,
  `PaperLib.Computability.RAMProgram.Halts`, `PaperLib.Computability.RAMProgram.evalTime`,
  `PaperLib.Computability.RAMProgram.evalOutput`: RAM programs, step/trace execution, halting, and
  output evaluation.
- `PaperLib.Computability.RAMProgram.seq`, `PaperLib.Computability.RAMProgram.EmbeddedAt`,
  `PaperLib.Computability.RAMProgram.run_of_embeddedAt`,
  `PaperLib.Computability.RAMProgram.seq_run_exit`, `PaperLib.Computability.RAMProgram.run_forLoop`,
  `PaperLib.Computability.RAMProgram.exists_run_whileLoop`: relocated block composition and bounded
  loop verification combinators.
- `PaperLib.Computability.RAMProgram.stepReadAddr?`,
  `PaperLib.Computability.RAMProgram.readAddresses`,
  `PaperLib.Computability.RAMProgram.card_readAddresses_le`,
  `PaperLib.Computability.RAMProgram.run_congr_of_eq_on_readAddresses`: cell-probe read tracking and
  indistinguishability theorem.
- `PaperLib.Computability.ComputesInTime`, `PaperLib.Computability.ComputesInLinearTime`,
  `PaperLib.Computability.DecidesInTime`, `PaperLib.Computability.DecidesInLinearTime`,
  `PaperLib.Computability.computesInLinearTime_listSum`,
  `PaperLib.Computability.decidesInLinearTime_hasZero`,
  `PaperLib.Computability.not_exists_sublinear_hasZero`,
  `PaperLib.Computability.not_decidesInTime_hasZero_of_exists_lt`: time-bounded RAM complexity
  classes, concrete $O(n)$ witnesses, and sublinear impossibility.

## References

* Manuel Bichler, Michael Morak, Stefan Woltran, *selp: A Single-Shot Epistemic Logic Program
  Solver*, arXiv:2001.01089 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

section SyntaxAndStates

/-- Instruction set of a unit-cost Random-Access Machine (Word RAM) over natural numbers with
registers $\mathbb{N} \to \mathbb{N}$ and random-access memory $\mathbb{N} \to \mathbb{N}$. -/
structure RAMInstr : Type where
  /-- Exact tagged-sum encoding of the thirteen RAM instruction forms. -/
  code :
    (Unit ⊕ ℕ) ⊕
    (((ℕ × ℕ) ⊕ (ℕ × ℕ)) ⊕ (((ℕ × ℕ) ⊕ (ℕ × ℕ)) ⊕ (ℕ × ℕ))) ⊕
    ((((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) ⊕ (ℕ × ℕ × ℕ)) ⊕
     (((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) ⊕ (ℕ × ℕ × ℕ)))
  deriving Repr

namespace RAMInstr

/-- Decidable equality on `RAMInstr`. -/
instance instDecidableEq : DecidableEq RAMInstr := fun a b ↦
  let h :=
    (@instDecidableEqSum _ _ instDecidableEqSum
      (@instDecidableEqSum _ _
        (@instDecidableEqSum _ _ instDecidableEqSum
          (@instDecidableEqSum _ _ instDecidableEqSum instDecidableEqProd))
        (@instDecidableEqSum _ _
          (@instDecidableEqSum _ _ instDecidableEqSum instDecidableEqProd)
          (@instDecidableEqSum _ _ instDecidableEqSum instDecidableEqProd))))
      a.code b.code
  match h with
  | isTrue heq => isTrue (by cases a; cases b; cases heq; rfl)
  | isFalse hne => isFalse (fun heq ↦ hne (congrArg RAMInstr.code heq))

/-- Halt execution immediately, leaving registers and memory unchanged. -/
@[match_pattern] abbrev halt : RAMInstr := ⟨.inl (.inl ())⟩

/-- Load immediate constant `val` into register `dst`. -/
@[match_pattern] abbrev loadConst (dst val : ℕ) : RAMInstr :=
  ⟨.inr (.inl (.inl (.inl (dst, val))))⟩

/-- Copy contents of register `src` into register `dst`. -/
@[match_pattern] abbrev mov (dst src : ℕ) : RAMInstr :=
  ⟨.inr (.inl (.inl (.inr (dst, src))))⟩

/-- Store `reg a + reg b` into register `dst`. -/
@[match_pattern] abbrev add (dst a b : ℕ) : RAMInstr :=
  ⟨.inr (.inr (.inl (.inl (.inl (dst, a, b)))))⟩

/-- Store `reg a + c` into register `dst`. -/
@[match_pattern] abbrev addConst (dst a c : ℕ) : RAMInstr :=
  ⟨.inr (.inr (.inl (.inl (.inr (dst, a, c)))))⟩

/-- Store truncated difference `reg a - reg b` into register `dst`. -/
@[match_pattern] abbrev sub (dst a b : ℕ) : RAMInstr :=
  ⟨.inr (.inr (.inl (.inr (dst, a, b))))⟩

/-- Store truncated difference `reg a - c` into register `dst`. -/
@[match_pattern] abbrev subConst (dst a c : ℕ) : RAMInstr :=
  ⟨.inr (.inr (.inr (.inl (.inl (dst, a, c)))))⟩

/-- Unit-cost indirect memory read: store `mem (reg addrReg)` into register `dst`. -/
@[match_pattern] abbrev loadMem (dst addrReg : ℕ) : RAMInstr :=
  ⟨.inr (.inl (.inr (.inl (.inl (dst, addrReg)))))⟩

/-- Unit-cost indirect memory write: store `reg src` into `mem (reg addrReg)`. -/
@[match_pattern] abbrev storeMem (addrReg src : ℕ) : RAMInstr :=
  ⟨.inr (.inl (.inr (.inl (.inr (addrReg, src)))))⟩

/-- Unconditional jump to instruction address `target`. -/
@[match_pattern] abbrev jmp (target : ℕ) : RAMInstr := ⟨.inl (.inr target)⟩

/-- Conditional jump to `target` when `reg r = 0`. -/
@[match_pattern] abbrev jz (r target : ℕ) : RAMInstr :=
  ⟨.inr (.inl (.inr (.inr (r, target))))⟩

/-- Conditional jump to `target` when `reg a < reg b`. -/
@[match_pattern] abbrev jlt (a b target : ℕ) : RAMInstr :=
  ⟨.inr (.inr (.inr (.inl (.inr (a, b, target)))))⟩

/-- Conditional jump to `target` when `reg a = reg b`. -/
@[match_pattern] abbrev jeq (a b target : ℕ) : RAMInstr :=
  ⟨.inr (.inr (.inr (.inr (a, b, target))))⟩

/-- Case-analysis eliminator for the thirteen instruction forms of `RAMInstr`. -/
@[elab_as_elim]
def cases {motive : RAMInstr → Sort*}
    (halt : motive .halt)
    (loadConst : ∀ dst val, motive (.loadConst dst val))
    (mov : ∀ dst src, motive (.mov dst src))
    (add : ∀ dst a b, motive (.add dst a b))
    (addConst : ∀ dst a c, motive (.addConst dst a c))
    (sub : ∀ dst a b, motive (.sub dst a b))
    (subConst : ∀ dst a c, motive (.subConst dst a c))
    (loadMem : ∀ dst addrReg, motive (.loadMem dst addrReg))
    (storeMem : ∀ addrReg src, motive (.storeMem addrReg src))
    (jmp : ∀ target, motive (.jmp target))
    (jz : ∀ r target, motive (.jz r target))
    (jlt : ∀ a b target, motive (.jlt a b target))
    (jeq : ∀ a b target, motive (.jeq a b target)) :
    ∀ instr : RAMInstr, motive instr
  | .halt => halt
  | .loadConst d v => loadConst d v
  | .mov d s => mov d s
  | .add d a b => add d a b
  | .addConst d a c => addConst d a c
  | .sub d a b => sub d a b
  | .subConst d a c => subConst d a c
  | .loadMem d a => loadMem d a
  | .storeMem a s => storeMem a s
  | .jmp t => jmp t
  | .jz r t => jz r t
  | .jlt a b t => jlt a b t
  | .jeq a b t => jeq a b t

/-- Canonical `Inhabited` instance on `RAMInstr`, defaulting to `RAMInstr.halt`. -/
instance instInhabited : Inhabited RAMInstr := ⟨.halt⟩

/-- The instruction type `RAMInstr` is nontrivial since `halt` and `jmp 0` are distinct. -/
theorem nontrivial : Nontrivial RAMInstr := ⟨⟨.halt, .jmp 0, fun h ↦ by cases h⟩⟩

/-- Canonical `Nontrivial` instance on `RAMInstr`. -/
instance instNontrivial : Nontrivial RAMInstr := RAMInstr.nontrivial

/-- Relocates all jump targets in a `RAMInstr` by adding `base`, leaving non-jump instructions
unchanged. -/
def relocate (base : ℕ) : RAMInstr → RAMInstr
  | .jmp target => .jmp (base + target)
  | .jz r target => .jz r (base + target)
  | .jlt a b target => .jlt a b (base + target)
  | .jeq a b target => .jeq a b (base + target)
  | instr => instr

/-- Definitional equality for `RAMInstr.relocate`. -/
lemma relocate_def (base : ℕ) (instr : RAMInstr) :
    instr.relocate base =
      match instr with
      | .jmp target => .jmp (base + target)
      | .jz r target => .jz r (base + target)
      | .jlt a b target => .jlt a b (base + target)
      | .jeq a b target => .jeq a b (base + target)
      | i => i := by induction instr using RAMInstr.cases <;> rfl

/-- Relocating `RAMInstr.halt` leaves it unchanged. -/
@[simp, grind =] lemma relocate_halt (b : ℕ) : RAMInstr.halt.relocate b = .halt := by rfl

/-- Relocating `RAMInstr.loadConst` leaves it unchanged. -/
@[simp, grind =] lemma relocate_loadConst (b d v : ℕ) :
    (RAMInstr.loadConst d v).relocate b = .loadConst d v := by rfl

/-- Relocating `RAMInstr.mov` leaves it unchanged. -/
@[simp, grind =] lemma relocate_mov (b d s : ℕ) :
    (RAMInstr.mov d s).relocate b = .mov d s := by rfl

/-- Relocating `RAMInstr.add` leaves it unchanged. -/
@[simp, grind =] lemma relocate_add (b d x y : ℕ) :
    (RAMInstr.add d x y).relocate b = .add d x y := by rfl

/-- Relocating `RAMInstr.addConst` leaves it unchanged. -/
@[simp, grind =] lemma relocate_addConst (b d x c : ℕ) :
    (RAMInstr.addConst d x c).relocate b = .addConst d x c := by rfl

/-- Relocating `RAMInstr.sub` leaves it unchanged. -/
@[simp, grind =] lemma relocate_sub (b d x y : ℕ) :
    (RAMInstr.sub d x y).relocate b = .sub d x y := by rfl

/-- Relocating `RAMInstr.subConst` leaves it unchanged. -/
@[simp, grind =] lemma relocate_subConst (b d x c : ℕ) :
    (RAMInstr.subConst d x c).relocate b = .subConst d x c := by rfl

/-- Relocating `RAMInstr.loadMem` leaves it unchanged. -/
@[simp, grind =] lemma relocate_loadMem (b d a : ℕ) :
    (RAMInstr.loadMem d a).relocate b = .loadMem d a := by rfl

/-- Relocating `RAMInstr.storeMem` leaves it unchanged. -/
@[simp, grind =] lemma relocate_storeMem (b a s : ℕ) :
    (RAMInstr.storeMem a s).relocate b = .storeMem a s := by rfl

/-- Relocating `RAMInstr.jmp t` shifts its target to `b + t`. -/
@[simp, grind =] lemma relocate_jmp (b t : ℕ) : (RAMInstr.jmp t).relocate b = .jmp (b + t) := by rfl

/-- Relocating `RAMInstr.jz r t` shifts its target to `b + t`. -/
@[simp, grind =] lemma relocate_jz (b r t : ℕ) :
    (RAMInstr.jz r t).relocate b = .jz r (b + t) := by rfl

/-- Relocating `RAMInstr.jlt x y t` shifts its target to `b + t`. -/
@[simp, grind =] lemma relocate_jlt (b x y t : ℕ) :
    (RAMInstr.jlt x y t).relocate b = .jlt x y (b + t) := by rfl

/-- Relocating `RAMInstr.jeq x y t` shifts its target to `b + t`. -/
@[simp, grind =] lemma relocate_jeq (b x y t : ℕ) :
    (RAMInstr.jeq x y t).relocate b = .jeq x y (b + t) := by rfl

/-- Relocating any instruction by offset $0$ is the identity. -/
@[simp, grind =]
theorem relocate_zero (instr : RAMInstr) : instr.relocate 0 = instr := by
  induction instr using RAMInstr.cases <;> simp

/-- Relocating first by `b₂` and then by `b₁` coincides with relocating once by `b₁ + b₂`. -/
@[simp, grind =]
theorem relocate_relocate (b₁ b₂ : ℕ) (instr : RAMInstr) :
    (instr.relocate b₂).relocate b₁ = instr.relocate (b₁ + b₂) := by
  induction instr using RAMInstr.cases <;> simp [Nat.add_assoc]

end RAMInstr

/-- Instantaneous configuration of a Random-Access Machine, consisting of a program counter `pc`,
a register file `reg : ℕ → ℕ`, a random-access memory map `mem : ℕ → ℕ`, and a halting flag
`halted : Bool`. -/
@[ext]
structure RAMState : Type where
  /-- Zero-indexed program counter into the instruction list. -/
  pc : ℕ
  /-- Register file mapping each register index to its natural-number word. -/
  reg : ℕ → ℕ
  /-- Random-access memory mapping each address to its natural-number word. -/
  mem : ℕ → ℕ
  /-- Boolean halting flag (`true` once execution has halted). -/
  halted : Bool

namespace RAMState

/-- Canonical `Inhabited` instance on `RAMState`, starting unhalted at `pc = 0` with zeroed
registers and memory. -/
instance instInhabited : Inhabited RAMState := ⟨⟨0, fun _ ↦ 0, fun _ ↦ 0, false⟩⟩

/-- The configuration type `RAMState` is nontrivial since configurations at `pc = 0` and `pc = 1`
are distinct. -/
theorem nontrivial : Nontrivial RAMState :=
  ⟨⟨⟨0, fun _ ↦ 0, fun _ ↦ 0, false⟩, ⟨1, fun _ ↦ 0, fun _ ↦ 0, false⟩,
    fun h ↦ by nomatch congrArg RAMState.pc h⟩⟩

/-- Canonical `Nontrivial` instance on `RAMState`. -/
instance instNontrivial : Nontrivial RAMState := RAMState.nontrivial

/-- Shifts the program counter of `st` by `base`, leaving `reg`, `mem`, and `halted` unchanged. -/
def shiftPC (base : ℕ) (st : RAMState) : RAMState := { st with pc := base + st.pc }

/-- Definitional equality for `RAMState.shiftPC`. -/
lemma shiftPC_def (base : ℕ) (st : RAMState) :
    st.shiftPC base = { st with pc := base + st.pc } := by rfl

/-- Program counter of `st.shiftPC base` is `base + st.pc`. -/
@[simp, grind =] lemma shiftPC_pc (b : ℕ) (st : RAMState) : (st.shiftPC b).pc = b + st.pc := by rfl

/-- Registers of `st.shiftPC base` agree with `st.reg`. -/
@[simp, grind =] lemma shiftPC_reg (b : ℕ) (st : RAMState) : (st.shiftPC b).reg = st.reg := by rfl

/-- Memory of `st.shiftPC base` agrees with `st.mem`. -/
@[simp, grind =] lemma shiftPC_mem (b : ℕ) (st : RAMState) : (st.shiftPC b).mem = st.mem := by rfl

/-- Halting flag of `st.shiftPC base` agrees with `st.halted`. -/
@[simp, grind =] lemma shiftPC_halted (b : ℕ) (st : RAMState) :
    (st.shiftPC b).halted = st.halted := by rfl

/-- Shifting PC by $0$ is the identity on `RAMState`. -/
@[simp, grind =] theorem shiftPC_zero (st : RAMState) : st.shiftPC 0 = st := by ext <;> simp

/-- Composing PC shifts by `b₂` and `b₁` shifts by `b₁ + b₂`. -/
@[simp, grind =] theorem shiftPC_shiftPC (b₁ b₂ : ℕ) (st : RAMState) :
    (st.shiftPC b₂).shiftPC b₁ = st.shiftPC (b₁ + b₂) := by ext <;> simp [Nat.add_assoc]

/-- Canonical initial RAM configuration for a list `xs : List ℕ`: sets `pc = 0`, `halted = false`,
stores `xs.length` in register $0$ (with all registers $r \ne 0$ initialized to $0$), and places
`xs[i]` at memory address $i$ (defaulting to $0$ for $i \ge \mathrm{xs.length}$). -/
def ofList (xs : List ℕ) : RAMState where
  pc := 0
  reg := fun r ↦ if r = 0 then xs.length else 0
  mem := fun i ↦ xs[i]?.getD 0
  halted := false

/-- Definitional equality for `RAMState.ofList`. -/
lemma ofList_def (xs : List ℕ) :
    ofList xs =
      { pc := 0, reg := fun r ↦ if r = 0 then xs.length else 0,
        mem := fun i ↦ xs[i]?.getD 0, halted := false } := by rfl

/-- Initial program counter of `RAMState.ofList xs` is $0$. -/
@[simp, grind =] lemma ofList_pc (xs : List ℕ) : (ofList xs).pc = 0 := by rfl

/-- Initial halting flag of `RAMState.ofList xs` is `false`. -/
@[simp, grind =] lemma ofList_halted (xs : List ℕ) : (ofList xs).halted = false := by rfl

/-- Register evaluation formula for `RAMState.ofList xs`. -/
@[simp, grind =] lemma ofList_reg (xs : List ℕ) (r : ℕ) :
    (ofList xs).reg r = if r = 0 then xs.length else 0 := by rfl

/-- Register $0$ of `RAMState.ofList xs` holds `xs.length`. -/
theorem ofList_reg_zero (xs : List ℕ) : (ofList xs).reg 0 = xs.length := by rfl

/-- Every nonzero register $r \ne 0$ of `RAMState.ofList xs` starts at $0$. -/
theorem ofList_reg_ne_zero (xs : List ℕ) {r : ℕ} (hr : r ≠ 0) :
    (ofList xs).reg r = 0 := by simp [hr]

/-- Memory evaluation formula for `RAMState.ofList xs`. -/
@[simp, grind =] lemma ofList_mem (xs : List ℕ) (i : ℕ) :
    (ofList xs).mem i = xs[i]?.getD 0 := by rfl

/-- Within `xs.length`, `(RAMState.ofList xs).mem i` equals `xs[i]`. -/
theorem ofList_mem_of_lt (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (ofList xs).mem i = xs[i] := by simp [List.getElem?_eq_getElem hi]

/-- At or beyond `xs.length`, `(RAMState.ofList xs).mem i` equals $0$. -/
theorem ofList_mem_of_le (xs : List ℕ) {i : ℕ} (hi : xs.length ≤ i) :
    (ofList xs).mem i = 0 := by simp [List.getElem?_eq_none hi]

end RAMState

namespace RAMInstr

/-- Executes a single `RAMInstr` on an unhalted configuration `st`. -/
def exec (instr : RAMInstr) (st : RAMState) : RAMState :=
  match instr with
  | .halt => { st with halted := true }
  | .loadConst dst val => { st with pc := st.pc + 1, reg := Function.update st.reg dst val }
  | .mov dst src => { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg src) }
  | .add dst a b =>
    { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg a + st.reg b) }
  | .addConst dst a c =>
    { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg a + c) }
  | .sub dst a b =>
    { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg a - st.reg b) }
  | .subConst dst a c =>
    { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg a - c) }
  | .loadMem dst addrReg =>
    { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.mem (st.reg addrReg)) }
  | .storeMem addrReg src =>
    { st with pc := st.pc + 1, mem := Function.update st.mem (st.reg addrReg) (st.reg src) }
  | .jmp target => { st with pc := target }
  | .jz r target =>
    if st.reg r = 0 then { st with pc := target } else { st with pc := st.pc + 1 }
  | .jlt a b target =>
    if st.reg a < st.reg b then { st with pc := target } else { st with pc := st.pc + 1 }
  | .jeq a b target =>
    if st.reg a = st.reg b then { st with pc := target } else { st with pc := st.pc + 1 }

/-- Definitional equality for `RAMInstr.exec`. -/
lemma exec_def (instr : RAMInstr) (st : RAMState) :
    instr.exec st =
      match instr with
      | .halt => { st with halted := true }
      | .loadConst dst val => { st with pc := st.pc + 1, reg := Function.update st.reg dst val }
      | .mov dst src =>
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg src) }
      | .add dst a b =>
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg a + st.reg b) }
      | .addConst dst a c =>
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg a + c) }
      | .sub dst a b =>
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg a - st.reg b) }
      | .subConst dst a c =>
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.reg a - c) }
      | .loadMem dst addrReg =>
        { st with pc := st.pc + 1, reg := Function.update st.reg dst (st.mem (st.reg addrReg)) }
      | .storeMem addrReg src =>
        { st with pc := st.pc + 1, mem := Function.update st.mem (st.reg addrReg) (st.reg src) }
      | .jmp target => { st with pc := target }
      | .jz r target =>
        if st.reg r = 0 then { st with pc := target } else { st with pc := st.pc + 1 }
      | .jlt a b target =>
        if st.reg a < st.reg b then { st with pc := target } else { st with pc := st.pc + 1 }
      | .jeq a b target =>
        if st.reg a = st.reg b then { st with pc := target } else { st with pc := st.pc + 1 } := by
  rfl

/-- Executing `RAMInstr.halt` sets `halted := true`. -/
@[simp, grind =] lemma exec_halt (st : RAMState) :
    RAMInstr.halt.exec st = { st with halted := true } := by rfl

/-- Executing `RAMInstr.loadConst` stores `val` in register `dst` and advances `pc`. -/
@[simp, grind =] lemma exec_loadConst (d v : ℕ) (st : RAMState) :
    (RAMInstr.loadConst d v).exec st =
      { st with pc := st.pc + 1, reg := Function.update st.reg d v } := by rfl

/-- Executing `RAMInstr.mov` copies `reg src` to `dst` and advances `pc`. -/
@[simp, grind =] lemma exec_mov (d s : ℕ) (st : RAMState) :
    (RAMInstr.mov d s).exec st =
      { st with pc := st.pc + 1, reg := Function.update st.reg d (st.reg s) } := by rfl

/-- Executing `RAMInstr.add` stores `reg a + reg b` in `dst` and advances `pc`. -/
@[simp, grind =] lemma exec_add (d a b : ℕ) (st : RAMState) :
    (RAMInstr.add d a b).exec st =
      { st with pc := st.pc + 1, reg := Function.update st.reg d (st.reg a + st.reg b) } := by rfl

/-- Executing `RAMInstr.addConst` stores `reg a + c` in `dst` and advances `pc`. -/
@[simp, grind =] lemma exec_addConst (d a c : ℕ) (st : RAMState) :
    (RAMInstr.addConst d a c).exec st =
      { st with pc := st.pc + 1, reg := Function.update st.reg d (st.reg a + c) } := by rfl

/-- Executing `RAMInstr.sub` stores `reg a - reg b` in `dst` and advances `pc`. -/
@[simp, grind =] lemma exec_sub (d a b : ℕ) (st : RAMState) :
    (RAMInstr.sub d a b).exec st =
      { st with pc := st.pc + 1, reg := Function.update st.reg d (st.reg a - st.reg b) } := by rfl

/-- Executing `RAMInstr.subConst` stores `reg a - c` in `dst` and advances `pc`. -/
@[simp, grind =] lemma exec_subConst (d a c : ℕ) (st : RAMState) :
    (RAMInstr.subConst d a c).exec st =
      { st with pc := st.pc + 1, reg := Function.update st.reg d (st.reg a - c) } := by rfl

/-- Executing `RAMInstr.loadMem` reads `mem (reg addrReg)` into `dst` and advances `pc`. -/
@[simp, grind =] lemma exec_loadMem (d a : ℕ) (st : RAMState) :
    (RAMInstr.loadMem d a).exec st =
      { st with pc := st.pc + 1, reg := Function.update st.reg d (st.mem (st.reg a)) } := by rfl

/-- Executing `RAMInstr.storeMem` writes `reg src` to `mem (reg addrReg)` and advances `pc`. -/
@[simp, grind =] lemma exec_storeMem (a s : ℕ) (st : RAMState) :
    (RAMInstr.storeMem a s).exec st =
      { st with pc := st.pc + 1, mem := Function.update st.mem (st.reg a) (st.reg s) } := by rfl

/-- Executing `RAMInstr.jmp` sets `pc := target`. -/
@[simp, grind =] lemma exec_jmp (t : ℕ) (st : RAMState) :
    (RAMInstr.jmp t).exec st = { st with pc := t } := by rfl

/-- Executing `RAMInstr.jz` jumps to `target` when `reg r = 0` and advances `pc` otherwise. -/
@[simp, grind =] lemma exec_jz (r t : ℕ) (st : RAMState) :
    (RAMInstr.jz r t).exec st =
      if st.reg r = 0 then { st with pc := t } else { st with pc := st.pc + 1 } := by rfl

/-- Executing `RAMInstr.jlt` jumps to `target` when `reg a < reg b` and advances `pc` otherwise. -/
@[simp, grind =] lemma exec_jlt (a b t : ℕ) (st : RAMState) :
    (RAMInstr.jlt a b t).exec st =
      if st.reg a < st.reg b then { st with pc := t } else { st with pc := st.pc + 1 } := by rfl

/-- Executing `RAMInstr.jeq` jumps to `target` when `reg a = reg b` and advances `pc` otherwise. -/
@[simp, grind =] lemma exec_jeq (a b t : ℕ) (st : RAMState) :
    (RAMInstr.jeq a b t).exec st =
      if st.reg a = st.reg b then { st with pc := t } else { st with pc := st.pc + 1 } := by rfl

/-- Relocating an instruction by `base` commutes with shifting the program counter by `base`. -/
theorem exec_relocate_shiftPC (base : ℕ) (instr : RAMInstr) (st : RAMState) :
    (instr.relocate base).exec (st.shiftPC base) = (instr.exec st).shiftPC base := by
  induction instr using RAMInstr.cases with
  | halt => simp [RAMState.shiftPC]
  | loadConst _ _ | mov _ _ | add _ _ _ | addConst _ _ _ | sub _ _ _ | subConst _ _ _
  | loadMem _ _ | storeMem _ _ | jmp _ => simp [RAMState.shiftPC, Nat.add_assoc]
  | jz r target =>
    simp only [relocate_jz, exec_jz, RAMState.shiftPC_reg]
    by_cases h : st.reg r = 0 <;> simp [h, RAMState.shiftPC, Nat.add_assoc]
  | jlt a b target =>
    simp only [relocate_jlt, exec_jlt, RAMState.shiftPC_reg]
    by_cases h : st.reg a < st.reg b <;> simp [h, RAMState.shiftPC, Nat.add_assoc]
  | jeq a b target =>
    simp only [relocate_jeq, exec_jeq, RAMState.shiftPC_reg]
    by_cases h : st.reg a = st.reg b <;> simp [h, RAMState.shiftPC, Nat.add_assoc]

end RAMInstr

end SyntaxAndStates

section ProgramsAndExecution

/-- A Random-Access Machine program, represented as a zero-indexed list of instructions. -/
abbrev RAMProgram : Type := List RAMInstr

namespace RAMProgram

/-- Relocates all jump targets in a program `prog` by adding `base`. -/
def relocate (base : ℕ) (prog : RAMProgram) : RAMProgram := prog.map (RAMInstr.relocate base)

/-- Definitional equality for `RAMProgram.relocate`. -/
lemma relocate_def (base : ℕ) (prog : RAMProgram) :
    prog.relocate base = prog.map (RAMInstr.relocate base) := by rfl

/-- Relocating preserves program length. -/
@[simp, grind =] theorem relocate_length (base : ℕ) (prog : RAMProgram) :
    (prog.relocate base).length = prog.length := List.length_map _

/-- Relocating a program by $0$ is the identity. -/
@[simp, grind =] theorem relocate_zero (prog : RAMProgram) : prog.relocate 0 = prog := by
  have h : RAMInstr.relocate 0 = id := funext RAMInstr.relocate_zero
  simp [relocate, h]

/-- Relocating a program sequentially by `b₂` and then `b₁` coincides with relocating by
`b₁ + b₂`. -/
@[simp, grind =] theorem relocate_relocate (b₁ b₂ : ℕ) (prog : RAMProgram) :
    (prog.relocate b₂).relocate b₁ = prog.relocate (b₁ + b₂) := by
  simp [relocate, List.map_map, Function.comp_def]

/-- Instruction lookup in a relocated program `prog.relocate base`. -/
@[simp, grind =] theorem getElem?_relocate (base : ℕ) (prog : RAMProgram) (i : ℕ) :
    (prog.relocate base)[i]? = (prog[i]?).map (RAMInstr.relocate base) := by simp [relocate]

/-- Deterministic single-step transition of a RAM program `prog` on state `st`. Halted states
remain fixed, out-of-bounds program counters set `halted := true`, and in-bounds instructions
execute via `RAMInstr.exec`. -/
def step (prog : RAMProgram) (st : RAMState) : RAMState :=
  if st.halted then st
  else match prog[st.pc]? with
    | none => { st with halted := true }
    | some instr => instr.exec st

/-- Definitional equality for `RAMProgram.step`. -/
lemma step_def (prog : RAMProgram) (st : RAMState) :
    prog.step st =
      if st.halted then st
      else match prog[st.pc]? with
        | none => { st with halted := true }
        | some instr => instr.exec st := by rfl

/-- Single-step execution fixes any state with `st.halted = true`. -/
@[simp] theorem step_of_halted {prog : RAMProgram} {st : RAMState} (hh : st.halted = true) :
    prog.step st = st := by simp [step, hh]

/-- Single-step execution halts an unhalted state whose `pc` is out of bounds. -/
@[simp] theorem step_of_getElem?_none {prog : RAMProgram} {st : RAMState}
    (hh : st.halted = false) (hc : prog[st.pc]? = none) :
    prog.step st = { st with halted := true } := by simp [step, hh, hc]

/-- Single-step execution on an unhalted state fetching `instr` applies `instr.exec`. -/
@[simp] theorem step_of_getElem? {prog : RAMProgram} {st : RAMState} {instr : RAMInstr}
    (hh : st.halted = false) (hc : prog[st.pc]? = some instr) :
    prog.step st = instr.exec st := by simp [step, hh, hc]

/-- Multi-step execution of `prog` for `t` transitions from configuration `st`. -/
def run (prog : RAMProgram) (t : ℕ) (st : RAMState) : RAMState := (prog.step)^[t] st

/-- Definitional equality for `RAMProgram.run`. -/
lemma run_def (prog : RAMProgram) (t : ℕ) (st : RAMState) :
    prog.run t st = (prog.step)^[t] st := by rfl

/-- Zero-step execution returns the starting configuration `st`. -/
@[simp, grind =] lemma run_zero (prog : RAMProgram) (st : RAMState) : prog.run 0 st = st := by rfl

/-- Running `t + 1` steps applies `prog.step` to the `t`-step configuration. -/
@[simp, grind =] lemma run_succ (prog : RAMProgram) (t : ℕ) (st : RAMState) :
    prog.run (t + 1) st = prog.step (prog.run t st) := Function.iterate_succ_apply' _ _ _

/-- Running `t + 1` steps runs `t` steps from `prog.step st`. -/
lemma run_succ' (prog : RAMProgram) (t : ℕ) (st : RAMState) :
    prog.run (t + 1) st = prog.run t (prog.step st) := Function.iterate_succ_apply _ _ _

/-- Composing executions of `t₁` steps followed by `t₂` steps equals running `t₁ + t₂` steps. -/
theorem run_add (prog : RAMProgram) (t₁ t₂ : ℕ) (st : RAMState) :
    prog.run (t₁ + t₂) st = prog.run t₂ (prog.run t₁ st) := by
  rw [run_def, run_def, run_def, Nat.add_comm, Function.iterate_add_apply]

/-- Halting persistence: any halted state remains fixed under `prog.run t`. -/
theorem run_of_halted {prog : RAMProgram} {st : RAMState} (hh : st.halted = true) (t : ℕ) :
    prog.run t st = st := by
  induction t with | zero => rfl | succ t ih => rw [run_succ, ih, step_of_halted hh]

/-- Once halted at step `s`, the configuration stays unchanged for every `t ≥ s`. -/
theorem run_eq_of_halted_le {prog : RAMProgram} {st : RAMState} {s t : ℕ}
    (hs : (prog.run s st).halted = true) (hst : s ≤ t) : prog.run t st = prog.run s st := by
  have hadd : s + (t - s) = t := Nat.add_sub_of_le hst
  rw [← hadd, run_add, run_of_halted hs]

/-- Predicate asserting that `prog` started from `st` has halted within `t` steps. -/
def HaltsIn (prog : RAMProgram) (st : RAMState) (t : ℕ) : Prop := (prog.run t st).halted = true

/-- Definitional equality for `RAMProgram.HaltsIn`. -/
lemma haltsIn_def (prog : RAMProgram) (st : RAMState) (t : ℕ) :
    prog.HaltsIn st t = ((prog.run t st).halted = true) := by rfl

/-- Unfolding equivalence for `RAMProgram.HaltsIn`. -/
@[simp, grind =] lemma haltsIn_iff (prog : RAMProgram) (st : RAMState) (t : ℕ) :
    prog.HaltsIn st t ↔ (prog.run t st).halted = true := Iff.rfl

/-- Decidability of step-bounded halting `RAMProgram.HaltsIn`. -/
instance instDecidableHaltsIn (prog : RAMProgram) (st : RAMState) (t : ℕ) :
    Decidable (prog.HaltsIn st t) :=
  inferInstanceAs (Decidable ((prog.run t st).halted = true))

/-- Step-bounded halting `HaltsIn st t` holds if and only if `prog` halts at some `s ≤ t`. -/
theorem haltsIn_iff_exists_le (prog : RAMProgram) (st : RAMState) (t : ℕ) :
    prog.HaltsIn st t ↔ ∃ s ≤ t, (prog.run s st).halted = true := by
  refine ⟨fun h ↦ ⟨t, le_rfl, h⟩, fun ⟨s, hst, hs⟩ ↦ ?_⟩
  rw [haltsIn_iff, run_eq_of_halted_le hs hst, hs]

/-- Monotonicity of `HaltsIn` with respect to the step budget. -/
theorem HaltsIn.mono {prog : RAMProgram} {st : RAMState} {t₁ t₂ : ℕ}
    (h : prog.HaltsIn st t₁) (hle : t₁ ≤ t₂) : prog.HaltsIn st t₂ := by
  rw [haltsIn_iff, run_eq_of_halted_le h hle, h]

/-- Predicate asserting that `prog` started from `st` eventually halts. -/
@[expose] def Halts (prog : RAMProgram) (st : RAMState) : Prop := ∃ t : ℕ, prog.HaltsIn st t

/-- Definitional equality for `RAMProgram.Halts`. -/
lemma halts_def (prog : RAMProgram) (st : RAMState) :
    prog.Halts st = (∃ t : ℕ, prog.HaltsIn st t) := by rfl

/-- Unfolding equivalence for `RAMProgram.Halts`. -/
@[grind =] lemma halts_iff (prog : RAMProgram) (st : RAMState) :
    prog.Halts st ↔ ∃ t : ℕ, prog.HaltsIn st t := Iff.rfl

/-- Least halting time of `prog` on `st`, defaulting to $0$ when `prog` does not halt. -/
noncomputable def evalTime (prog : RAMProgram) (st : RAMState) : ℕ := by
  classical exact if h : prog.Halts st then Nat.find h else 0

/-- Definitional equality for `RAMProgram.evalTime`. -/
lemma evalTime_def (prog : RAMProgram) (st : RAMState) :
    prog.evalTime st = (by classical exact if h : prog.Halts st then Nat.find h else 0) := by rfl

/-- When `prog` halts on `st`, `evalTime` equals the least halting step `Nat.find h`. -/
lemma evalTime_of_halts {prog : RAMProgram} {st : RAMState} (h : prog.Halts st) :
    prog.evalTime st = Nat.find h := by classical dsimp [evalTime]; rw [dite_eq_left h]

/-- When `prog` does not halt on `st`, `evalTime` defaults to $0$. -/
lemma evalTime_of_not_halts {prog : RAMProgram} {st : RAMState} (h : ¬ prog.Halts st) :
    prog.evalTime st = 0 := by classical dsimp [evalTime]; rw [dite_eq_right h]

/-- When `prog` halts on `st`, it is halted at step `prog.evalTime st`. -/
theorem haltsIn_evalTime {prog : RAMProgram} {st : RAMState} (h : prog.Halts st) :
    prog.HaltsIn st (prog.evalTime st) := by rw [evalTime_of_halts h]; exact Nat.find_spec h

/-- Any step bound `t` witnessing `HaltsIn` upper-bounds `prog.evalTime st`. -/
theorem evalTime_le_of_haltsIn {prog : RAMProgram} {st : RAMState} {t : ℕ}
    (ht : prog.HaltsIn st t) : prog.evalTime st ≤ t := by
  have h : prog.Halts st := ⟨t, ht⟩
  rw [evalTime_of_halts h]; exact Nat.find_min' h ht

/-- Uniqueness of the first halting step for `RAMProgram.evalTime`. -/
theorem evalTime_eq_of_first_halt {prog : RAMProgram} {st : RAMState} {t : ℕ}
    (ht : prog.HaltsIn st t) (hmin : ∀ s < t, ¬ prog.HaltsIn st s) :
    prog.evalTime st = t := by
  apply le_antisymm (evalTime_le_of_haltsIn ht)
  by_contra! hlt
  exact hmin (prog.evalTime st) hlt (haltsIn_evalTime ⟨t, ht⟩)

/-- Output value produced in register $0$ upon halting (or at step $0$ if `prog` does not
halt). -/
noncomputable def evalOutput (prog : RAMProgram) (st : RAMState) : ℕ :=
  (prog.run (prog.evalTime st) st).reg 0

/-- Definitional equality for `RAMProgram.evalOutput`. -/
lemma evalOutput_def (prog : RAMProgram) (st : RAMState) :
    prog.evalOutput st = (prog.run (prog.evalTime st) st).reg 0 := by rfl

/-- If `prog` has halted within `t` steps on `st`, then `evalOutput` agrees with `(prog.run t
st).reg 0`. -/
theorem evalOutput_eq_of_haltsIn {prog : RAMProgram} {st : RAMState} {t : ℕ}
    (ht : prog.HaltsIn st t) : prog.evalOutput st = (prog.run t st).reg 0 := by
  rw [evalOutput_def, run_eq_of_halted_le (haltsIn_evalTime ⟨t, ht⟩) (evalTime_le_of_haltsIn ht)]

/-- When `prog` does not halt on `st`, `evalOutput` defaults to `st.reg 0`. -/
theorem evalOutput_of_not_halts {prog : RAMProgram} {st : RAMState} (h : ¬ prog.Halts st) :
    prog.evalOutput st = st.reg 0 := by
  rw [evalOutput_def, evalTime_of_not_halts h, run_zero]

end RAMProgram

end ProgramsAndExecution

section BlockCompositionAndLoops

namespace RAMProgram

/-- Sequential concatenation of two RAM blocks `b₁` and `b₂`, automatically relocating `b₂` to
offset `b₁.length`. -/
def seq (b₁ b₂ : RAMProgram) : RAMProgram := b₁ ++ b₂.relocate b₁.length

/-- Definitional equality for `RAMProgram.seq`. -/
lemma seq_def (b₁ b₂ : RAMProgram) : b₁.seq b₂ = b₁ ++ b₂.relocate b₁.length := by rfl

/-- Length of `b₁.seq b₂` equals `b₁.length + b₂.length`. -/
@[simp, grind =] theorem seq_length (b₁ b₂ : RAMProgram) :
    (b₁.seq b₂).length = b₁.length + b₂.length := by simp [seq]

/-- Predicate asserting that `prog` embeds a relocated copy of `block` starting at instruction
offset `base`. -/
def EmbeddedAt (prog : RAMProgram) (base : ℕ) (block : RAMProgram) : Prop :=
  ∀ i : ℕ, i < block.length → prog[base + i]? = (block[i]?).map (RAMInstr.relocate base)

/-- Definitional equality for `RAMProgram.EmbeddedAt`. -/
lemma embeddedAt_def (prog : RAMProgram) (base : ℕ) (block : RAMProgram) :
    prog.EmbeddedAt base block =
      (∀ i : ℕ, i < block.length → prog[base + i]? = (block[i]?).map (RAMInstr.relocate base)) := by
  rfl

/-- Unfolding equivalence for `RAMProgram.EmbeddedAt`. -/
@[grind =] lemma embeddedAt_iff (prog : RAMProgram) (base : ℕ) (block : RAMProgram) :
    prog.EmbeddedAt base block ↔
      ∀ i : ℕ, i < block.length → prog[base + i]? = (block[i]?).map (RAMInstr.relocate base) :=
  Iff.rfl

/-- Every program embeds itself at offset $0$. -/
theorem embeddedAt_self_zero (block : RAMProgram) : block.EmbeddedAt 0 block := by
  intro i _
  have h : RAMInstr.relocate 0 = id := funext RAMInstr.relocate_zero
  simp [h]

/-- Splicing `block.relocate pre.length` between `pre` and `post` yields an embedding of `block`
at `pre.length`. -/
theorem embeddedAt_append_relocate (pre block post : RAMProgram) :
    (pre ++ block.relocate pre.length ++ post).EmbeddedAt pre.length block := by
  intro i hi
  have hi' : i < (block.relocate pre.length).length := by simpa using hi
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hi', getElem?_relocate]

/-- Left block of `b₁.seq b₂` is embedded at offset $0$. -/
theorem embeddedAt_seq_left (b₁ b₂ : RAMProgram) : (b₁.seq b₂).EmbeddedAt 0 b₁ := by
  intro i hi
  have h : RAMInstr.relocate 0 = id := funext RAMInstr.relocate_zero
  simp [seq, List.getElem?_append_left hi, h]

/-- Right block of `b₁.seq b₂` is embedded at offset `b₁.length`. -/
theorem embeddedAt_seq_right (b₁ b₂ : RAMProgram) : (b₁.seq b₂).EmbeddedAt b₁.length b₂ := by
  simpa [seq] using embeddedAt_append_relocate b₁ b₂ []

/-- Block embedding composes transitively with additive offset relocation. -/
theorem embeddedAt_trans {prog : RAMProgram} {base₁ base₂ : ℕ} {b₁ b₂ : RAMProgram}
    (h₁ : prog.EmbeddedAt base₁ b₁) (h₂ : b₁.EmbeddedAt base₂ b₂)
    (hbound : base₂ + b₂.length ≤ b₁.length) :
    prog.EmbeddedAt (base₁ + base₂) b₂ := by
  intro i hi
  have h1 : base₂ + i < b₁.length := by omega
  rw [Nat.add_assoc, h₁ (base₂ + i) h1, h₂ i hi, Option.map_map]
  cases b₂[i]? with | none => rfl | some instr => simp [Function.comp_def]

/-- Simulates `t` execution steps of an embedded block inside a host program `prog`, provided the
block execution stays unhalted and within `[0, block.length)` for every step `k < t`. -/
theorem run_of_embeddedAt {prog : RAMProgram} {base : ℕ} {block : RAMProgram}
    (hemb : prog.EmbeddedAt base block) {t : ℕ} {st : RAMState}
    (hin : ∀ k < t, (block.run k st).halted = false ∧ (block.run k st).pc < block.length) :
    prog.run t (st.shiftPC base) = (block.run t st).shiftPC base := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have iht : prog.run t (st.shiftPC base) = (block.run t st).shiftPC base :=
      ih fun k hk ↦ hin k (Nat.lt_succ_of_lt hk)
    obtain ⟨hh, hpc⟩ := hin t (Nat.lt_succ_self t)
    have hget : block[(block.run t st).pc]? = some block[(block.run t st).pc] :=
      List.getElem?_eq_getElem hpc
    have hprog :
        prog[(base + (block.run t st).pc)]? =
          some (block[(block.run t st).pc].relocate base) := by
      rw [hemb _ hpc, hget, Option.map_some]
    have hh' : ((block.run t st).shiftPC base).halted = false := hh
    have hpc' : ((block.run t st).shiftPC base).pc = base + (block.run t st).pc := rfl
    rw [run_succ, iht, run_succ]
    rw [step_of_getElem? hh' (by rw [hpc']; exact hprog), step_of_getElem? hh hget,
      RAMInstr.exec_relocate_shiftPC]

/-- Sequential composition of two blocks `b₁` and `b₂`: if `b₁` transitions `st₀` to `st₁` at
`st₁.pc = b₁.length` without halting while staying within `b₁`, and `b₂` transitions `{ st₁ with
pc := 0 }` to `st₂` while staying within `b₂`, then `b₁.seq b₂` transitions `st₀` to `st₂.shiftPC
b₁.length` in `t₁ + t₂` steps. -/
theorem seq_run_exit {b₁ b₂ : RAMProgram} {t₁ t₂ : ℕ} {st₀ st₁ st₂ : RAMState}
    (hin₁ : ∀ k < t₁, (b₁.run k st₀).halted = false ∧ (b₁.run k st₀).pc < b₁.length)
    (hres₁ : b₁.run t₁ st₀ = st₁) (hpc₁ : st₁.pc = b₁.length)
    (hin₂ : ∀ k < t₂,
      (b₂.run k { st₁ with pc := 0 }).halted = false ∧
        (b₂.run k { st₁ with pc := 0 }).pc < b₂.length)
    (hres₂ : b₂.run t₂ { st₁ with pc := 0 } = st₂) :
    (b₁.seq b₂).run (t₁ + t₂) st₀ = st₂.shiftPC b₁.length := by
  have h1 : (b₁.seq b₂).run t₁ st₀ = st₁ := by
    simpa [hres₁] using run_of_embeddedAt (embeddedAt_seq_left b₁ b₂) hin₁
  have hshift : ({ st₁ with pc := 0 } : RAMState).shiftPC b₁.length = st₁ := by
    ext <;> simp [hpc₁]
  rw [run_add, h1, ← hshift, run_of_embeddedAt (embeddedAt_seq_right b₁ b₂) hin₂, hres₂]

/-- Bounded `for`-loop step-count lemma: if each `c`-step execution advances an iteration invariant
`Inv (k + 1) st` to `Inv k (prog.run c st)`, then starting from `Inv m st` produces `Inv 0
(prog.run (m * c) st)`. -/
theorem run_forLoop (prog : RAMProgram) (Inv : ℕ → RAMState → Prop) (c : ℕ)
    (hstep : ∀ k st, Inv (k + 1) st → Inv k (prog.run c st))
    (m : ℕ) (st : RAMState) (hinit : Inv m st) : Inv 0 (prog.run (m * c) st) := by
  induction m generalizing st with
  | zero => simpa using hinit
  | succ m ih => rw [Nat.succ_mul, Nat.add_comm, run_add]; exact ih _ (hstep m st hinit)

/-- Bounded `while`-loop step-count lemma with early-exit support: given a loop invariant `Inv`,
exit condition `Done`, and decreasing variant `φ : RAMState → ℕ` such that each active state
either satisfies `Done` or advances within `≤ B` steps to `Done` or strictly decreases `φ`, any
initial state satisfying `Inv st` reaches `Done` in at most `B * φ st` steps. -/
theorem exists_run_whileLoop (prog : RAMProgram) (Inv Done : RAMState → Prop)
    (φ : RAMState → ℕ) (B : ℕ)
    (hstep : ∀ st, Inv st →
      Done st ∨
        (0 < φ st ∧ ∃ s ≤ B,
          (Done (prog.run s st) ∧ Inv (prog.run s st)) ∨
          (Inv (prog.run s st) ∧ φ (prog.run s st) < φ st)))
    (st : RAMState) (hinit : Inv st) :
    ∃ t ≤ B * φ st, Done (prog.run t st) ∧ Inv (prog.run t st) := by
  have hbound : ∀ n st, φ st ≤ n → Inv st →
      ∃ t ≤ B * φ st, Done (prog.run t st) ∧ Inv (prog.run t st) := by
    intro n
    induction n with
    | zero =>
      intro st hle hinv
      rcases hstep st hinv with hdone | ⟨hpos, _⟩
      · exact ⟨0, Nat.zero_le _, hdone, hinv⟩
      · omega
    | succ n ih =>
      intro st hle hinv
      rcases hstep st hinv with hdone | ⟨hpos, s, hsB, ⟨hds', his'⟩ | ⟨his', hdec⟩⟩
      · exact ⟨0, Nat.zero_le _, hdone, hinv⟩
      · exact ⟨s, hsB.trans (by simpa using Nat.mul_le_mul_left B hpos), hds', his'⟩
      · obtain ⟨t', ht', hd', hi'⟩ := ih (prog.run s st) (by omega) his'
        refine ⟨s + t', ?_, by rwa [run_add], by rwa [run_add]⟩
        have hmul : B + B * φ (prog.run s st) = B * (φ (prog.run s st) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        exact (Nat.add_le_add hsB ht').trans (hmul ▸ Nat.mul_le_mul_left B hdec)
  exact hbound (φ st) st le_rfl hinit

end RAMProgram

end BlockCompositionAndLoops

section CellProbeLocality

namespace RAMProgram

/-- Memory address read in one step from `st` if `st` is unhalted and executing `loadMem`. -/
def stepReadAddr? (prog : RAMProgram) (st : RAMState) : Option ℕ :=
  if st.halted then none
  else match prog[st.pc]? with
    | some (.loadMem _ addrReg) => some (st.reg addrReg)
    | _ => none

/-- Definitional equality for `RAMProgram.stepReadAddr?`. -/
lemma stepReadAddr?_def (prog : RAMProgram) (st : RAMState) :
    prog.stepReadAddr? st =
      if st.halted then none
      else match prog[st.pc]? with
        | some (.loadMem _ addrReg) => some (st.reg addrReg)
        | _ => none := by rfl

/-- Finite set of all indirect memory addresses read by `prog` during `t` steps starting from
`st`. -/
def readAddresses (prog : RAMProgram) (t : ℕ) (st : RAMState) : Finset ℕ :=
  Nat.rec (fun _ ↦ ∅)
    (fun _ rec s ↦
      if s.halted then ∅
      else (match prog.stepReadAddr? s with | some a => {a} | none => ∅) ∪ rec (prog.step s))
    t st

/-- Zero steps read no memory addresses. -/
@[simp, grind =] lemma readAddresses_zero (prog : RAMProgram) (st : RAMState) :
    prog.readAddresses 0 st = ∅ := by rfl

/-- Recursive unfolding for `RAMProgram.readAddresses`. -/
lemma readAddresses_succ (prog : RAMProgram) (t : ℕ) (st : RAMState) :
    prog.readAddresses (t + 1) st =
      if st.halted then ∅
      else (match prog.stepReadAddr? st with | some a => {a} | none => ∅) ∪
        prog.readAddresses t (prog.step st) := by rfl

/-- In `t` steps, a RAM program reads at most `t` distinct memory addresses. -/
theorem card_readAddresses_le (prog : RAMProgram) (t : ℕ) (st : RAMState) :
    (prog.readAddresses t st).card ≤ t := by
  induction t generalizing st with
  | zero => simp
  | succ t ih =>
    rw [readAddresses_succ]
    split_ifs
    · simp
    · refine (Finset.card_union_le _ _).trans ?_
      have h2 := ih (prog.step st)
      cases prog.stepReadAddr? st <;> simp <;> omega

private theorem step_congr_of_mem_eq (prog : RAMProgram) {st₁ st₂ : RAMState}
    (hpc : st₁.pc = st₂.pc) (hreg : st₁.reg = st₂.reg) (hhalt : st₁.halted = st₂.halted)
    (hprobe : ∀ a, prog.stepReadAddr? st₁ = some a → st₁.mem a = st₂.mem a) :
    (prog.step st₁).pc = (prog.step st₂).pc ∧
      (prog.step st₁).reg = (prog.step st₂).reg ∧
      (prog.step st₁).halted = (prog.step st₂).halted ∧
      ∀ a, st₁.mem a = st₂.mem a → (prog.step st₁).mem a = (prog.step st₂).mem a := by
  rcases st₁ with ⟨pc, reg, mem₁, halted⟩
  rcases st₂ with ⟨_, _, mem₂, _⟩
  dsimp only at hpc hreg hhalt
  subst hpc hreg hhalt
  cases halted
  · cases hc : prog[pc]? with
    | none => simp [step, hc]
    | some instr =>
      simp only [step, hc, Bool.false_eq_true, ↓reduceIte]
      induction instr using RAMInstr.cases with
      | halt | loadConst _ _ | mov _ _ | add _ _ _ | addConst _ _ _ | sub _ _ _
      | subConst _ _ _ | jmp _ => simp
      | loadMem dst addrReg =>
        have ha : mem₁ (reg addrReg) = mem₂ (reg addrReg) :=
          hprobe (reg addrReg) (by simp [stepReadAddr?, hc])
        simp [ha]
      | storeMem addrReg src =>
        refine ⟨rfl, rfl, rfl, fun a ha ↦ ?_⟩
        by_cases heq : a = reg addrReg
        · subst heq; simp
        · simp [Function.update_of_ne heq, ha]
      | jz r target => by_cases h : reg r = 0 <;> simp [h]
      | jlt a b target => by_cases h : reg a < reg b <;> simp [h]
      | jeq a b target => by_cases h : reg a = reg b <;> simp [h]
  · simp

/-- **Cell-probe execution invariance.** If `st₁` and `st₂` share `pc`, `reg`, and `halted` and
agree on `prog.readAddresses t st₁`, then `prog.run t st₁` and `prog.run t st₂` share `pc`, `reg`,
and `halted` and preserve pointwise agreement on `mem`. -/
theorem run_congr_of_eq_on_readAddresses (prog : RAMProgram) (t : ℕ) {st₁ st₂ : RAMState}
    (hpc : st₁.pc = st₂.pc) (hreg : st₁.reg = st₂.reg) (hhalt : st₁.halted = st₂.halted)
    (hread : ∀ a ∈ prog.readAddresses t st₁, st₁.mem a = st₂.mem a) :
    (prog.run t st₁).pc = (prog.run t st₂).pc ∧
      (prog.run t st₁).reg = (prog.run t st₂).reg ∧
      (prog.run t st₁).halted = (prog.run t st₂).halted ∧
      ∀ a, st₁.mem a = st₂.mem a → (prog.run t st₁).mem a = (prog.run t st₂).mem a := by
  induction t generalizing st₁ st₂ with
  | zero => exact ⟨hpc, hreg, hhalt, fun _ ha ↦ ha⟩
  | succ t ih =>
    by_cases hh : st₁.halted = true
    · have hh₂ : st₂.halted = true := hhalt ▸ hh
      rw [run_of_halted hh, run_of_halted hh₂]
      exact ⟨hpc, hreg, hhalt, fun _ ha ↦ ha⟩
    · have hh₁ : st₁.halted = false := Bool.eq_false_iff.mpr hh
      have hprobe : ∀ a, prog.stepReadAddr? st₁ = some a → st₁.mem a = st₂.mem a := by
        intro a ha
        exact hread a (by simp [readAddresses_succ, hh₁, ha])
      obtain ⟨hpc', hreg', hhalt', hmem'⟩ := step_congr_of_mem_eq prog hpc hreg hhalt hprobe
      have hread' : ∀ a ∈ prog.readAddresses t (prog.step st₁),
          (prog.step st₁).mem a = (prog.step st₂).mem a := by
        intro a ha
        exact hmem' a (hread a (by simp [readAddresses_succ, hh₁, ha]))
      obtain ⟨hpco, hrego, hhalto, hmemo⟩ := ih hpc' hreg' hhalt' hread'
      rw [run_succ', run_succ']
      exact ⟨hpco, hrego, hhalto, fun a ha ↦ hmemo a (hmem' a ha)⟩

end RAMProgram

end CellProbeLocality

section ComplexityAndWitnesses

/-- Predicate asserting that a fixed RAM program `prog` computes `f : α → ℕ` within time bound
`T (size x)` from canonical input encoding `RAMState.ofList (encode x)`. -/
def RAMProgram.ComputesInTime {α : Type*} (prog : RAMProgram) (encode : α → List ℕ)
    (size : α → ℕ) (T : ℕ → ℕ) (f : α → ℕ) : Prop :=
  ∀ x : α,
    prog.HaltsIn (RAMState.ofList (encode x)) (T (size x)) ∧
      prog.evalOutput (RAMState.ofList (encode x)) = f x

/-- Definitional equality for `RAMProgram.ComputesInTime`. -/
lemma RAMProgram.computesInTime_def {α : Type*} (prog : RAMProgram) (encode : α → List ℕ)
    (size : α → ℕ) (T : ℕ → ℕ) (f : α → ℕ) :
    prog.ComputesInTime encode size T f =
      (∀ x : α, prog.HaltsIn (RAMState.ofList (encode x)) (T (size x)) ∧
        prog.evalOutput (RAMState.ofList (encode x)) = f x) := by rfl

/-- Unfolding equivalence for `RAMProgram.ComputesInTime`. -/
@[grind =] lemma RAMProgram.computesInTime_iff {α : Type*} {prog : RAMProgram}
    {encode : α → List ℕ} {size : α → ℕ} {T : ℕ → ℕ} {f : α → ℕ} :
    prog.ComputesInTime encode size T f ↔
      ∀ x : α, prog.HaltsIn (RAMState.ofList (encode x)) (T (size x)) ∧
        prog.evalOutput (RAMState.ofList (encode x)) = f x := Iff.rfl

/-- Equivalent explicit-step characterization of `RAMProgram.ComputesInTime`. -/
theorem RAMProgram.computesInTime_iff_exists_le {α : Type*} {prog : RAMProgram}
    {encode : α → List ℕ} {size : α → ℕ} {T : ℕ → ℕ} {f : α → ℕ} :
    prog.ComputesInTime encode size T f ↔
      ∀ x : α, ∃ t ≤ T (size x),
        prog.HaltsIn (RAMState.ofList (encode x)) t ∧
          (prog.run t (RAMState.ofList (encode x))).reg 0 = f x := by
  constructor
  · intro h x
    rcases h x with ⟨hh, hout⟩
    exact ⟨T (size x), le_rfl, hh, by rw [← prog.evalOutput_eq_of_haltsIn hh, hout]⟩
  · intro h x
    rcases h x with ⟨t, ht, hh, hreg⟩
    exact ⟨hh.mono ht, by rw [prog.evalOutput_eq_of_haltsIn hh, hreg]⟩

/-- Monotone weakening of the time bound for `RAMProgram.ComputesInTime`. -/
theorem RAMProgram.ComputesInTime.mono {α : Type*} {prog : RAMProgram}
    {encode : α → List ℕ} {size : α → ℕ} {T₁ T₂ : ℕ → ℕ} {f : α → ℕ}
    (h : prog.ComputesInTime encode size T₁ f) (hT : ∀ n, T₁ n ≤ T₂ n) :
    prog.ComputesInTime encode size T₂ f :=
  fun x ↦ ⟨(h x).1.mono (hT (size x)), (h x).2⟩

/-- Predicate asserting that `f : α → ℕ` is computable in time `T` on a unit-cost RAM. -/
def ComputesInTime {α : Type*} (encode : α → List ℕ) (size : α → ℕ)
    (T : ℕ → ℕ) (f : α → ℕ) : Prop :=
  ∃ prog : RAMProgram, prog.ComputesInTime encode size T f

/-- Definitional equality for `ComputesInTime`. -/
lemma computesInTime_def {α : Type*} (encode : α → List ℕ) (size : α → ℕ)
    (T : ℕ → ℕ) (f : α → ℕ) :
    ComputesInTime encode size T f =
      (∃ prog : RAMProgram, prog.ComputesInTime encode size T f) := by rfl

/-- Unfolding equivalence for `ComputesInTime`. -/
@[grind =] lemma computesInTime_iff {α : Type*} {encode : α → List ℕ} {size : α → ℕ}
    {T : ℕ → ℕ} {f : α → ℕ} :
    ComputesInTime encode size T f ↔
      ∃ prog : RAMProgram, prog.ComputesInTime encode size T f := Iff.rfl

/-- Predicate asserting that `f : α → ℕ` is computable in linear time $O(\mathrm{size}(x))$ on a
unit-cost RAM: there exist a fixed program `prog` and constants `C D : ℕ` running in at most
`C * size x + D` steps. -/
def ComputesInLinearTime {α : Type*} (encode : α → List ℕ) (size : α → ℕ) (f : α → ℕ) : Prop :=
  ∃ (prog : RAMProgram) (C D : ℕ), prog.ComputesInTime encode size (fun n ↦ C * n + D) f

/-- Definitional equality for `ComputesInLinearTime`. -/
lemma computesInLinearTime_def {α : Type*} (encode : α → List ℕ) (size : α → ℕ) (f : α → ℕ) :
    ComputesInLinearTime encode size f =
      (∃ (prog : RAMProgram) (C D : ℕ), prog.ComputesInTime encode size (fun n ↦ C * n + D) f) := by
  rfl

/-- Unfolding equivalence for `ComputesInLinearTime`. -/
@[grind =] lemma computesInLinearTime_iff {α : Type*} {encode : α → List ℕ} {size : α → ℕ}
    {f : α → ℕ} :
    ComputesInLinearTime encode size f ↔
      ∃ (prog : RAMProgram) (C D : ℕ), prog.ComputesInTime encode size (fun n ↦ C * n + D) f :=
  Iff.rfl

/-- Predicate asserting that a decision problem `L : Set α` is decided in time `T` on a unit-cost
RAM (returning $1$ when `x ∈ L` and $0$ when `x ∉ L`). -/
def DecidesInTime {α : Type*} (encode : α → List ℕ) (size : α → ℕ)
    (T : ℕ → ℕ) (L : Set α) : Prop :=
  ∃ prog : RAMProgram, ∀ x : α,
    prog.HaltsIn (RAMState.ofList (encode x)) (T (size x)) ∧
      (x ∈ L → prog.evalOutput (RAMState.ofList (encode x)) = 1) ∧
      (x ∉ L → prog.evalOutput (RAMState.ofList (encode x)) = 0)

/-- Definitional equality for `DecidesInTime`. -/
lemma decidesInTime_def {α : Type*} (encode : α → List ℕ) (size : α → ℕ)
    (T : ℕ → ℕ) (L : Set α) :
    DecidesInTime encode size T L =
      (∃ prog : RAMProgram, ∀ x : α,
        prog.HaltsIn (RAMState.ofList (encode x)) (T (size x)) ∧
          (x ∈ L → prog.evalOutput (RAMState.ofList (encode x)) = 1) ∧
          (x ∉ L → prog.evalOutput (RAMState.ofList (encode x)) = 0)) := by rfl

/-- Unfolding equivalence for `DecidesInTime`. -/
@[grind =] lemma decidesInTime_iff {α : Type*} {encode : α → List ℕ} {size : α → ℕ}
    {T : ℕ → ℕ} {L : Set α} :
    DecidesInTime encode size T L ↔
      ∃ prog : RAMProgram, ∀ x : α,
        prog.HaltsIn (RAMState.ofList (encode x)) (T (size x)) ∧
          (x ∈ L → prog.evalOutput (RAMState.ofList (encode x)) = 1) ∧
          (x ∉ L → prog.evalOutput (RAMState.ofList (encode x)) = 0) := Iff.rfl

/-- Monotone weakening of time bounds for `DecidesInTime`. -/
theorem DecidesInTime.mono {α : Type*} {encode : α → List ℕ} {size : α → ℕ}
    {T₁ T₂ : ℕ → ℕ} {L : Set α} (h : DecidesInTime encode size T₁ L)
    (hT : ∀ n, T₁ n ≤ T₂ n) : DecidesInTime encode size T₂ L := by
  obtain ⟨prog, hprog⟩ := h
  exact ⟨prog, fun x ↦ ⟨(hprog x).1.mono (hT (size x)), (hprog x).2⟩⟩

/-- Predicate asserting that `L : Set α` is decided in linear time $O(\mathrm{size}(x))$ on a
unit-cost RAM. -/
def DecidesInLinearTime {α : Type*} (encode : α → List ℕ) (size : α → ℕ) (L : Set α) : Prop :=
  ∃ (C D : ℕ), DecidesInTime encode size (fun n ↦ C * n + D) L

/-- Definitional equality for `DecidesInLinearTime`. -/
lemma decidesInLinearTime_def {α : Type*} (encode : α → List ℕ) (size : α → ℕ) (L : Set α) :
    DecidesInLinearTime encode size L =
      (∃ (C D : ℕ), DecidesInTime encode size (fun n ↦ C * n + D) L) := by rfl

/-- Unfolding equivalence for `DecidesInLinearTime`. -/
@[grind =] lemma decidesInLinearTime_iff {α : Type*} {encode : α → List ℕ} {size : α → ℕ}
    {L : Set α} :
    DecidesInLinearTime encode size L ↔
      (∃ (C D : ℕ), DecidesInTime encode size (fun n ↦ C * n + D) L) := Iff.rfl

/-- Trivial $1$-instruction halting RAM program. -/
def haltProg : RAMProgram := [.halt]

/-- `haltProg` halts in $1$ step on every initial list input. -/
theorem haltProg_haltsIn (xs : List ℕ) : haltProg.HaltsIn (RAMState.ofList xs) 1 := by
  simp [RAMProgram.HaltsIn, RAMProgram.run, RAMProgram.step, haltProg]

/-- Trivial non-halting $1$-instruction looping RAM program. -/
def loopProg : RAMProgram := [.jmp 0]

/-- Running `loopProg` for `t` steps from `RAMState.ofList xs` leaves the state unchanged. -/
@[simp, grind =] theorem loopProg_run (t : ℕ) (xs : List ℕ) :
    loopProg.run t (RAMState.ofList xs) = RAMState.ofList xs := by
  induction t with
  | zero => rfl
  | succ t ih => rw [RAMProgram.run_succ, ih]; ext <;> simp [RAMProgram.step, loopProg]

/-- `loopProg` never halts on any list input. -/
theorem not_halts_loopProg (xs : List ℕ) : ¬ loopProg.Halts (RAMState.ofList xs) := by
  rintro ⟨t, ht⟩
  simp [RAMProgram.HaltsIn] at ht

/-- Explicit $9$-instruction RAM program summing the input list stored at `mem 0, ..., mem (n - 1)`
into register $0$ in `5 * xs.length + 5` steps. -/
def arraySumProg : RAMProgram :=
  [ .mov 3 0, .loadConst 0 0, .loadConst 1 0, .jeq 1 3 8, .loadMem 2 1,
    .add 0 0 2, .addConst 1 1 1, .jmp 3, .halt ]

private lemma arraySumProg_loop_step (xs : List ℕ) (k : ℕ) (st : RAMState)
    (hpc : st.pc = 3) (hh : st.halted = false) (hr3 : st.reg 3 = xs.length)
    (hk : st.reg 1 + (k + 1) = xs.length) (hr0 : st.reg 0 = (xs.take (st.reg 1)).sum)
    (hmem : st.mem = (RAMState.ofList xs).mem) :
    (arraySumProg.run 5 st).pc = 3 ∧
      (arraySumProg.run 5 st).halted = false ∧
      (arraySumProg.run 5 st).reg 3 = xs.length ∧
      (arraySumProg.run 5 st).reg 1 + k = xs.length ∧
      (arraySumProg.run 5 st).reg 0 = (xs.take ((arraySumProg.run 5 st).reg 1)).sum ∧
      (arraySumProg.run 5 st).mem = (RAMState.ofList xs).mem := by
  have hi : st.reg 1 < xs.length := by omega
  have hne : st.reg 1 ≠ st.reg 3 := by omega
  have hmemi : st.mem (st.reg 1) = xs[st.reg 1] := hmem ▸ RAMState.ofList_mem_of_lt xs hi
  have hs0 : arraySumProg.step st = { st with pc := 4 } := by
    simp [RAMProgram.step, hh, hpc, arraySumProg, hne]
  have hs1 : arraySumProg.step (arraySumProg.step st) =
      { st with pc := 5, reg := Function.update st.reg 2 xs[st.reg 1] } := by
    rw [hs0]; simp [RAMProgram.step, hh, arraySumProg, hmemi]
  have hs2 : arraySumProg.step (arraySumProg.step (arraySumProg.step st)) =
      { st with
        pc := 6
        reg := Function.update (Function.update st.reg 2 xs[st.reg 1]) 0
          (st.reg 0 + xs[st.reg 1]) } := by
    rw [hs1]; simp [RAMProgram.step, hh, arraySumProg]
  have hs3 : arraySumProg.step (arraySumProg.step (arraySumProg.step (arraySumProg.step st))) =
      { st with
        pc := 7
        reg := Function.update (Function.update (Function.update st.reg 2 xs[st.reg 1]) 0
          (st.reg 0 + xs[st.reg 1])) 1 (st.reg 1 + 1) } := by
    rw [hs2]; simp [RAMProgram.step, hh, arraySumProg]
  have hs4 : arraySumProg.run 5 st =
      { st with
        pc := 3
        reg := Function.update (Function.update (Function.update st.reg 2 xs[st.reg 1]) 0
          (st.reg 0 + xs[st.reg 1])) 1 (st.reg 1 + 1) } := by
    rw [RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_succ,
      RAMProgram.run_succ, RAMProgram.run_zero, hs3]
    simp [RAMProgram.step, hh, arraySumProg]
  rw [hs4]
  refine ⟨rfl, hh, by simpa using hr3, by simp; omega, ?_, hmem⟩
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), hr0]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append,
    List.sum_singleton]

private theorem arraySumProg_spec (xs : List ℕ) :
    arraySumProg.HaltsIn (RAMState.ofList xs) (5 * xs.length + 5) ∧
      arraySumProg.evalOutput (RAMState.ofList xs) = xs.sum := by
  let Inv : ℕ → RAMState → Prop := fun k st ↦
    st.pc = 3 ∧ st.halted = false ∧ st.reg 3 = xs.length ∧ st.reg 1 + k = xs.length ∧
      st.reg 0 = (xs.take (st.reg 1)).sum ∧ st.mem = (RAMState.ofList xs).mem
  have hsetup : arraySumProg.run 3 (RAMState.ofList xs) =
      ⟨3, Function.update (Function.update (Function.update
        (RAMState.ofList xs).reg 3 xs.length) 0 0) 1 0,
        (RAMState.ofList xs).mem, false⟩ := by
    simp [RAMProgram.run, RAMProgram.step, arraySumProg]
  have hinit : Inv xs.length (arraySumProg.run 3 (RAMState.ofList xs)) := by
    rw [hsetup]; simp [Inv]
  have hloop :
      Inv 0 (arraySumProg.run (xs.length * 5) (arraySumProg.run 3 (RAMState.ofList xs))) :=
    RAMProgram.run_forLoop arraySumProg Inv 5
      (fun k st ⟨hpc, hh, hr3, hk, hr0, hmem⟩ ↦
        arraySumProg_loop_step xs k st hpc hh hr3 hk hr0 hmem)
      xs.length _ hinit
  rw [← RAMProgram.run_add] at hloop
  rcases hloop with ⟨hpc, hh, hr3, hk, hr0, _⟩
  have hlen : (arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs)).reg 1 = xs.length := by
    omega
  have heq : (arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs)).reg 1 =
      (arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs)).reg 3 := by omega
  have hc3 : arraySumProg[(arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs)).pc]? =
      some (.jeq 1 3 8) := by rw [hpc]; rfl
  have hexit1 : arraySumProg.step (arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs)) =
      { arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs) with pc := 8 } := by
    rw [RAMProgram.step_of_getElem? hh hc3]; simp [heq]
  have hexit2 : arraySumProg.step
      (arraySumProg.step (arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs))) =
      { arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs) with
        pc := 8, halted := true } := by
    rw [hexit1, RAMProgram.step]; dsimp only; rw [hh]; simp [arraySumProg]
  have htime : 5 * xs.length + 5 = (3 + xs.length * 5) + 2 := by omega
  have hrun : arraySumProg.run (5 * xs.length + 5) (RAMState.ofList xs) =
      { arraySumProg.run (3 + xs.length * 5) (RAMState.ofList xs) with
        pc := 8, halted := true } := by
    rw [htime, RAMProgram.run_add]
    simpa [RAMProgram.run] using hexit2
  have hhalts : arraySumProg.HaltsIn (RAMState.ofList xs) (5 * xs.length + 5) := by
    rw [RAMProgram.haltsIn_iff, hrun]
  refine ⟨hhalts, ?_⟩
  rw [RAMProgram.evalOutput_eq_of_haltsIn hhalts, hrun]
  dsimp only
  rw [hr0, hlen, List.take_length]

/-- `arraySumProg` halts on `RAMState.ofList xs` in `5 * xs.length + 5` steps. -/
theorem arraySumProg_haltsIn (xs : List ℕ) :
    arraySumProg.HaltsIn (RAMState.ofList xs) (5 * xs.length + 5) := (arraySumProg_spec xs).1

/-- `arraySumProg` outputs `xs.sum` on `RAMState.ofList xs`. -/
theorem arraySumProg_evalOutput (xs : List ℕ) :
    arraySumProg.evalOutput (RAMState.ofList xs) = xs.sum := (arraySumProg_spec xs).2

/-- Witness theorem: `List.sum` is computable in linear time on a unit-cost RAM. -/
theorem computesInLinearTime_listSum : ComputesInLinearTime id List.length List.sum :=
  ⟨arraySumProg, 5, 5, fun xs ↦ ⟨arraySumProg_haltsIn xs, arraySumProg_evalOutput xs⟩⟩

/-- Explicit $11$-instruction RAM program deciding whether `0 ∈ xs` in `≤ 5 * xs.length + 7`
steps. -/
def hasZeroProg : RAMProgram :=
  [ .mov 3 0, .loadConst 1 0, .jeq 1 3 7, .loadMem 2 1, .jz 2 9,
    .addConst 1 1 1, .jmp 2, .loadConst 0 0, .halt, .loadConst 0 1, .halt ]

private lemma hasZeroProg_loop_step (xs : List ℕ) (st : RAMState)
    (hpc : st.pc = 2) (hh : st.halted = false) (hr3 : st.reg 3 = xs.length)
    (hbound : st.reg 1 ≤ xs.length) (hnz : ∀ j < st.reg 1, xs[j]?.getD 0 ≠ 0)
    (hmem : st.mem = (RAMState.ofList xs).mem) :
    ∃ s ≤ 5,
      ((hasZeroProg.run s st).halted = true ∧
        (hasZeroProg.run s st).reg 0 = if 0 ∈ xs then 1 else 0) ∨
      ((hasZeroProg.run s st).pc = 2 ∧ (hasZeroProg.run s st).halted = false ∧
        (hasZeroProg.run s st).reg 3 = xs.length ∧ (hasZeroProg.run s st).reg 1 ≤ xs.length ∧
        (∀ j < (hasZeroProg.run s st).reg 1, xs[j]?.getD 0 ≠ 0) ∧
        (hasZeroProg.run s st).mem = (RAMState.ofList xs).mem ∧
        xs.length - (hasZeroProg.run s st).reg 1 + 1 < xs.length - st.reg 1 + 1) := by
  by_cases hdone : st.reg 1 = xs.length
  · have hnot : 0 ∉ xs := by
      intro hmem0
      rcases List.mem_iff_getElem.mp hmem0 with ⟨j, hj, hzj⟩
      have hnzj := hnz j (hdone ▸ hj)
      rw [List.getElem?_eq_getElem hj] at hnzj
      exact hnzj hzj
    have hs0 : hasZeroProg.step st = { st with pc := 7 } := by
      simp [RAMProgram.step, hh, hpc, hasZeroProg, hdone, hr3]
    have hs1 : hasZeroProg.step (hasZeroProg.step st) =
        { st with pc := 8, reg := Function.update st.reg 0 0 } := by
      rw [hs0]; simp [RAMProgram.step, hh, hasZeroProg]
    have hs2 : hasZeroProg.run 3 st =
        { st with pc := 8, reg := Function.update st.reg 0 0, halted := true } := by
      rw [RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_zero, hs1]
      simp [RAMProgram.step, hh, hasZeroProg]
    refine ⟨3, by decide, Or.inl ?_⟩
    rw [hs2]; exact ⟨rfl, by simp [hnot]⟩
  · have hi : st.reg 1 < xs.length := lt_of_le_of_ne hbound hdone
    have hne : st.reg 1 ≠ st.reg 3 := by omega
    have hmemi : st.mem (st.reg 1) = xs[st.reg 1] := hmem ▸ RAMState.ofList_mem_of_lt xs hi
    have hs0 : hasZeroProg.step st = { st with pc := 3 } := by
      simp [RAMProgram.step, hh, hpc, hasZeroProg, hne]
    have hs1 : hasZeroProg.step (hasZeroProg.step st) =
        { st with pc := 4, reg := Function.update st.reg 2 xs[st.reg 1] } := by
      rw [hs0]; simp [RAMProgram.step, hh, hasZeroProg, hmemi]
    by_cases hzi : xs[st.reg 1] = 0
    · have hmem0 : 0 ∈ xs := hzi ▸ List.getElem_mem hi
      have hs2 : hasZeroProg.step (hasZeroProg.step (hasZeroProg.step st)) =
          { st with pc := 9, reg := Function.update st.reg 2 xs[st.reg 1] } := by
        rw [hs1]; simp [RAMProgram.step, hh, hasZeroProg, hzi]
      have hs3 : hasZeroProg.step (hasZeroProg.step (hasZeroProg.step (hasZeroProg.step st))) =
          { st with
            pc := 10
            reg := Function.update (Function.update st.reg 2 xs[st.reg 1]) 0 1 } := by
        rw [hs2]; simp [RAMProgram.step, hh, hasZeroProg]
      have hs4 : hasZeroProg.run 5 st =
          { st with
            pc := 10
            reg := Function.update (Function.update st.reg 2 xs[st.reg 1]) 0 1
            halted := true } := by
        rw [RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_succ,
          RAMProgram.run_succ, RAMProgram.run_zero, hs3]
        simp [RAMProgram.step, hh, hasZeroProg]
      refine ⟨5, le_rfl, Or.inl ?_⟩
      rw [hs4]; exact ⟨rfl, by simp [hmem0]⟩
    · have hs2 : hasZeroProg.step (hasZeroProg.step (hasZeroProg.step st)) =
          { st with pc := 5, reg := Function.update st.reg 2 xs[st.reg 1] } := by
        rw [hs1]; simp [RAMProgram.step, hh, hasZeroProg, hzi]
      have hs3 : hasZeroProg.step (hasZeroProg.step (hasZeroProg.step (hasZeroProg.step st))) =
          { st with
            pc := 6
            reg := Function.update (Function.update st.reg 2 xs[st.reg 1]) 1 (st.reg 1 + 1) } := by
        rw [hs2]; simp [RAMProgram.step, hh, hasZeroProg]
      have hs4 : hasZeroProg.run 5 st =
          { st with
            pc := 2
            reg := Function.update (Function.update st.reg 2 xs[st.reg 1]) 1 (st.reg 1 + 1) } := by
        rw [RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_succ, RAMProgram.run_succ,
          RAMProgram.run_succ, RAMProgram.run_zero, hs3]
        simp [RAMProgram.step, hh, hasZeroProg]
      refine ⟨5, le_rfl, Or.inr ?_⟩
      rw [hs4]
      refine ⟨rfl, hh, by simpa using hr3, by simp; omega, ?_, hmem, by simp; omega⟩
      intro j hj
      simp only [Function.update_self] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hnz j hlt
      · subst heq; simp [List.getElem?_eq_getElem hi, hzi]

/-- `hasZeroProg` halts in `≤ 5 * xs.length + 7` steps and outputs `1` iff `0 ∈ xs`. -/
theorem hasZeroProg_haltsIn_and_evalOutput (xs : List ℕ) :
    hasZeroProg.HaltsIn (RAMState.ofList xs) (5 * xs.length + 7) ∧
      hasZeroProg.evalOutput (RAMState.ofList xs) = (if 0 ∈ xs then 1 else 0) := by
  let Done : RAMState → Prop := fun st ↦
    st.halted = true ∧ st.reg 0 = if 0 ∈ xs then 1 else 0
  let Inv : RAMState → Prop := fun st ↦
    Done st ∨
      (st.pc = 2 ∧ st.halted = false ∧ st.reg 3 = xs.length ∧ st.reg 1 ≤ xs.length ∧
        (∀ j < st.reg 1, xs[j]?.getD 0 ≠ 0) ∧ st.mem = (RAMState.ofList xs).mem)
  let φ : RAMState → ℕ := fun st ↦ if st.halted then 0 else xs.length - st.reg 1 + 1
  have hsetup : hasZeroProg.run 2 (RAMState.ofList xs) =
      ⟨2, Function.update (Function.update (RAMState.ofList xs).reg 3 xs.length) 1 0,
        (RAMState.ofList xs).mem, false⟩ := by
    simp [RAMProgram.run, RAMProgram.step, hasZeroProg]
  have hstep : ∀ st, Inv st →
      Done st ∨
        (0 < φ st ∧ ∃ s ≤ 5,
          (Done (hasZeroProg.run s st) ∧ Inv (hasZeroProg.run s st)) ∨
          (Inv (hasZeroProg.run s st) ∧ φ (hasZeroProg.run s st) < φ st)) := by
    intro st hinv
    rcases hinv with hdone | ⟨hpc, hh, hr3, hbound, hnz, hmem⟩
    · exact Or.inl hdone
    · refine Or.inr ⟨by simp [φ, hh], ?_⟩
      obtain ⟨s, hs, hres⟩ := hasZeroProg_loop_step xs st hpc hh hr3 hbound hnz hmem
      refine ⟨s, hs, ?_⟩
      rcases hres with ⟨hhs, hregs⟩ | ⟨hpc', hh', hr3', hbound', hnz', hmem', hdec⟩
      · exact Or.inl ⟨⟨hhs, hregs⟩, Or.inl ⟨hhs, hregs⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hpc', hh', hr3', hbound', hnz', hmem'⟩,
          by simpa [φ, hh, hh'] using hdec⟩
  have hinit : Inv (hasZeroProg.run 2 (RAMState.ofList xs)) := by
    rw [hsetup]; exact Or.inr ⟨rfl, rfl, by simp, by simp, fun j hj ↦ by simp at hj, rfl⟩
  obtain ⟨t, ht, ⟨hhalt, hreg0⟩, _⟩ :=
    RAMProgram.exists_run_whileLoop hasZeroProg Inv Done φ 5 hstep _ hinit
  have hphi : φ (hasZeroProg.run 2 (RAMState.ofList xs)) = xs.length + 1 := by
    rw [hsetup]; simp [φ]
  have hle : 2 + t ≤ 5 * xs.length + 7 := by rw [hphi] at ht; omega
  have hrun : hasZeroProg.HaltsIn (RAMState.ofList xs) (2 + t) := by
    rw [RAMProgram.haltsIn_iff, RAMProgram.run_add]; exact hhalt
  refine ⟨hrun.mono hle, ?_⟩
  rw [RAMProgram.evalOutput_eq_of_haltsIn hrun, RAMProgram.run_add, hreg0]

/-- Witness theorem: deciding whether a list contains $0$ is in `DecidesInLinearTime`. -/
theorem decidesInLinearTime_hasZero :
    DecidesInLinearTime id List.length {xs : List ℕ | 0 ∈ xs} := by
  refine ⟨5, 7, hasZeroProg, fun xs ↦ ?_⟩
  obtain ⟨hh, hout⟩ := hasZeroProg_haltsIn_and_evalOutput xs
  refine ⟨hh, fun h ↦ ?_, fun h ↦ ?_⟩
  · change 0 ∈ xs at h; dsimp only [id]; rw [hout]; simp [h]
  · change 0 ∉ xs at h; dsimp only [id]; rw [hout]; simp [h]

/-- **Cell-probe lower bound for zero detection.** No RAM program running in strictly fewer than
`n` steps can decide `0 ∈ xs` on all length-`n` lists `xs : List ℕ`. -/
theorem not_exists_sublinear_hasZero (prog : RAMProgram) {n t : ℕ} (ht : t < n) :
    ¬ ∀ xs : List ℕ, xs.length = n →
      prog.HaltsIn (RAMState.ofList xs) t ∧
        prog.evalOutput (RAMState.ofList xs) = (if 0 ∈ xs then 1 else 0) := by
  intro hprog
  let xs₀ : List ℕ := List.replicate n 1
  have hlen₀ : xs₀.length = n := List.length_replicate
  have hcard : (prog.readAddresses t (RAMState.ofList xs₀)).card < (Finset.range n).card := by
    rw [Finset.card_range]
    exact (prog.card_readAddresses_le t _).trans_lt ht
  obtain ⟨i, hirange, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hi : i < n := Finset.mem_range.mp hirange
  let xs₁ : List ℕ := xs₀.set i 0
  have hlen₁ : xs₁.length = n := by simp [xs₁, xs₀]
  have hreg_eq : (RAMState.ofList xs₀).reg = (RAMState.ofList xs₁).reg := by
    ext r; simp [hlen₀, hlen₁]
  have hread_eq : ∀ a ∈ prog.readAddresses t (RAMState.ofList xs₀),
      (RAMState.ofList xs₀).mem a = (RAMState.ofList xs₁).mem a := by
    intro a ha
    have hne : a ≠ i := fun h ↦ hi_not (h ▸ ha)
    simp [xs₁, List.getElem?_set_ne hne.symm]
  have hcongr := prog.run_congr_of_eq_on_readAddresses t
    (st₁ := RAMState.ofList xs₀) (st₂ := RAMState.ofList xs₁) rfl hreg_eq rfl hread_eq
  obtain ⟨hh₀, hout₀⟩ := hprog xs₀ hlen₀
  obtain ⟨hh₁, hout₁⟩ := hprog xs₁ hlen₁
  have hnot0 : 0 ∉ xs₀ := by simp [xs₀]
  have hi₁ : i < xs₁.length := by simpa [xs₁, hlen₀] using hi
  have hmem0 : 0 ∈ xs₁ := by
    have hset : xs₁[i]'hi₁ = 0 := List.getElem_set_self (by simpa [xs₁] using hi₁)
    exact hset ▸ List.getElem_mem hi₁
  rw [prog.evalOutput_eq_of_haltsIn hh₀] at hout₀
  rw [prog.evalOutput_eq_of_haltsIn hh₁] at hout₁
  simp only [hnot0, ↓reduceIte] at hout₀
  simp only [hmem0, ↓reduceIte] at hout₁
  have hreg_t : (prog.run t (RAMState.ofList xs₀)).reg 0 =
      (prog.run t (RAMState.ofList xs₁)).reg 0 := congrFun hcongr.2.1 0
  rw [hout₀, hout₁] at hreg_t
  omega

/-- No RAM program decides `{xs : List ℕ | 0 ∈ xs}` in time `T` whenever `∃ n, T n < n`. -/
theorem not_decidesInTime_hasZero_of_exists_lt {T : ℕ → ℕ} (hT : ∃ n : ℕ, T n < n) :
    ¬ DecidesInTime id List.length T {xs : List ℕ | 0 ∈ xs} := by
  rintro ⟨prog, hprog⟩
  rcases hT with ⟨n, hn⟩
  refine not_exists_sublinear_hasZero prog hn fun xs hlen ↦ ?_
  obtain ⟨hh, hyes, hno⟩ := hprog xs
  refine ⟨hlen ▸ hh, ?_⟩
  by_cases h0 : 0 ∈ xs
  · simp only [h0, ↓reduceIte]
    exact hyes h0
  · simp only [h0, ↓reduceIte]
    exact hno h0

/-- Tightness corollary: `{xs : List ℕ | 0 ∈ xs}` cannot be decided in `n - 1` RAM steps. -/
theorem not_decidesInTime_hasZero_pred :
    ¬ DecidesInTime id List.length (fun n ↦ n - 1) {xs : List ℕ | 0 ∈ xs} :=
  not_decidesInTime_hasZero_of_exists_lt ⟨1, by decide⟩

end ComplexityAndWitnesses

namespace RAMInstr

/-- Definitional computation rule for the dependent case-analysis eliminator. -/
lemma cases_def {motive : RAMInstr → Sort*}
    (halt : motive .halt) (loadConst : ∀ d v, motive (.loadConst d v))
    (mov : ∀ d s, motive (.mov d s)) (add : ∀ d a b, motive (.add d a b))
    (addConst : ∀ d a c, motive (.addConst d a c)) (sub : ∀ d a b, motive (.sub d a b))
    (subConst : ∀ d a c, motive (.subConst d a c)) (loadMem : ∀ d a, motive (.loadMem d a))
    (storeMem : ∀ a s, motive (.storeMem a s)) (jmp : ∀ t, motive (.jmp t))
    (jz : ∀ r t, motive (.jz r t)) (jlt : ∀ a b t, motive (.jlt a b t))
    (jeq : ∀ a b t, motive (.jeq a b t)) (instr : RAMInstr) :
    @RAMInstr.cases motive halt loadConst mov add addConst sub subConst loadMem storeMem
        jmp jz jlt jeq instr =
      (match (motive := ∀ i : RAMInstr, motive i) instr with
      | .halt => halt
      | .loadConst d v => loadConst d v
      | .mov d s => mov d s
      | .add d a b => add d a b
      | .addConst d a c => addConst d a c
      | .sub d a b => sub d a b
      | .subConst d a c => subConst d a c
      | .loadMem d a => loadMem d a
      | .storeMem a s => storeMem a s
      | .jmp t => jmp t
      | .jz r t => jz r t
      | .jlt a b t => jlt a b t
      | .jeq a b t => jeq a b t) := by induction instr using RAMInstr.cases <;> rfl
end RAMInstr
end PaperLib.Computability
