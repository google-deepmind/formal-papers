module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card

/-!
# Two-Bank Real Random-Access Machines: Instructions, States, and Operational Semantics

This module defines the canonical two-bank Real RAM model over an infinite bank of real-valued
registers $\mathrm{rmem} : \mathbb{N} \to \mathbb{R}$ and an infinite bank of integer/index
registers $\mathrm{imem} : \mathbb{N} \to \mathbb{Z}$, supporting direct arithmetic, square-root
extraction, integer modulo/division, indirect addressing via `Int.natAbs`, direct and indirect real
comparisons, and unconditional/conditional branching:

- `PaperLib.Computability.RealRAM.Instr`: the 24-constructor instruction set comprising `halt`,
  integer register and memory instructions (`iConst`, `iMov`, `iLoad`, `iStore`, `iAdd`, `iSub`,
  `iMul`, `iDiv`, `iMod`, `iLt`), real register and memory instructions (`rConst`, `rMov`, `rLoad`,
  `rStore`, `rAdd`, `rSub`, `rMul`, `rDiv`, `rSqrt`, `rLt`, `rLtInd`), and control flow (`jmp`,
  `jz`).
- `PaperLib.Computability.RealRAM.State`, `State.init`, `State.spaceUsed`: machine configurations
  tracking the program counter `pc`, memory banks `rmem` and `imem`, executed instruction count
  `steps`, written address sets `writtenR` and `writtenI`, and halting flag `halted`, with total
  active space `spaceUsed s = s.writtenR.card + s.writtenI.card`.
- `PaperLib.Computability.RealRAM.execInstr`, `step`, `run`, `HaltsIn`, `Halts`: single-step
  transition semantics, $t$-step execution trajectories, and halting predicates.
- `constHaltProg`, `constValHaltProg`, `loopForeverProg`: explicit halting and non-halting program
  witnesses establishing non-vacuity and separation of halting vs. diverging executions.

## Main declarations

- `PaperLib.Computability.RealRAM.Instr`, `PaperLib.Computability.RealRAM.Instr.instInhabited`,
  `PaperLib.Computability.RealRAM.Instr.instNontrivial`
- `PaperLib.Computability.RealRAM.State`, `PaperLib.Computability.RealRAM.State.init`,
  `PaperLib.Computability.RealRAM.State.spaceUsed`, `PaperLib.Computability.RealRAM.State.writeI`,
  `PaperLib.Computability.RealRAM.State.writeR`
- `PaperLib.Computability.RealRAM.execInstr`, `PaperLib.Computability.RealRAM.step`,
  `PaperLib.Computability.RealRAM.run`, `PaperLib.Computability.RealRAM.HaltsIn`,
  `PaperLib.Computability.RealRAM.Halts`
- `PaperLib.Computability.RealRAM.constHaltProg`, `PaperLib.Computability.RealRAM.constValHaltProg`,
  `PaperLib.Computability.RealRAM.loopForeverProg`, `PaperLib.Computability.RealRAM.exists_halts`,
  `PaperLib.Computability.RealRAM.exists_not_halts`

## References

* Mikkel Abrahamsen, Viktor Fredslund-Hansen, *Degree of Convexity and Expected Distances in
  Polygons*, arXiv:2208.07106 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.RealRAM

section Instr

/-- Instructions of the two-bank Real RAM operating over real registers
$\mathbb{N} \to \mathbb{R}$ and integer/index registers $\mathbb{N} \to \mathbb{Z}$. -/
inductive Instr : Type
  /-- Halt machine execution without advancing the program counter. -/
  | halt : Instr
  /-- Load integer constant `v` into integer register `dst`. -/
  | iConst (dst : ℕ) (v : ℤ) : Instr
  /-- Copy integer register `src` into integer register `dst`. -/
  | iMov (dst src : ℕ) : Instr
  /-- Load integer memory at address `(imem ptr).natAbs` into integer register `dst`. -/
  | iLoad (dst ptr : ℕ) : Instr
  /-- Store integer register `src` into integer memory at address `(imem ptr).natAbs`. -/
  | iStore (ptr src : ℕ) : Instr
  /-- Store `imem a + imem b` into integer register `dst`. -/
  | iAdd (dst a b : ℕ) : Instr
  /-- Store `imem a - imem b` into integer register `dst`. -/
  | iSub (dst a b : ℕ) : Instr
  /-- Store `imem a * imem b` into integer register `dst`. -/
  | iMul (dst a b : ℕ) : Instr
  /-- Store integer quotient `imem a / imem b` into integer register `dst`. -/
  | iDiv (dst a b : ℕ) : Instr
  /-- Store integer remainder `imem a % imem b` into integer register `dst`. -/
  | iMod (dst a b : ℕ) : Instr
  /-- Set integer register `dst` to `1` if `imem a < imem b`, else `0`. -/
  | iLt (dst a b : ℕ) : Instr
  /-- Load real constant `v` into real register `dst`. -/
  | rConst (dst : ℕ) (v : ℝ) : Instr
  /-- Copy real register `src` into real register `dst`. -/
  | rMov (dst src : ℕ) : Instr
  /-- Load real memory at address `(imem ptr).natAbs` into real register `dst`. -/
  | rLoad (dst ptr : ℕ) : Instr
  /-- Store real register `src` into real memory at address `(imem ptr).natAbs`. -/
  | rStore (ptr src : ℕ) : Instr
  /-- Store `rmem a + rmem b` into real register `dst`. -/
  | rAdd (dst a b : ℕ) : Instr
  /-- Store `rmem a - rmem b` into real register `dst`. -/
  | rSub (dst a b : ℕ) : Instr
  /-- Store `rmem a * rmem b` into real register `dst`. -/
  | rMul (dst a b : ℕ) : Instr
  /-- Store `rmem a / rmem b` into real register `dst`. -/
  | rDiv (dst a b : ℕ) : Instr
  /-- Store `Real.sqrt (rmem a)` into real register `dst`. -/
  | rSqrt (dst a : ℕ) : Instr
  /-- Set integer register `dst` to `1` if `rmem a < rmem b`, else `0`. -/
  | rLt (dst a b : ℕ) : Instr
  /-- Indirect real comparison: set integer register `dst` to `1` if
  `rmem (imem ptrA).natAbs < rmem (imem ptrB).natAbs`, else `0`. -/
  | rLtInd (dst ptrA ptrB : ℕ) : Instr
  /-- Unconditional jump to program counter `target`. -/
  | jmp (target : ℕ) : Instr
  /-- Conditional jump to `target` if `imem cond = 0`, otherwise advance to `pc + 1`. -/
  | jz (cond target : ℕ) : Instr
  deriving Inhabited

namespace Instr

/-- `Instr` is nontrivial, witnessed by `Instr.halt ≠ Instr.jmp 0`. -/
instance instNontrivial : Nontrivial Instr :=
  ⟨⟨.halt, .jmp 0, by intro h; cases h⟩⟩

end Instr

end Instr

section State

/-- Configuration of a two-bank Real RAM, recording program counter, real and integer memory
banks, executed step count, written real and integer register sets, and halting status. -/
@[ext]
structure State : Type where
  /-- Current program counter (0-based instruction index). -/
  pc : ℕ
  /-- Real-valued register/memory bank $\mathbb{N} \to \mathbb{R}$. -/
  rmem : ℕ → ℝ
  /-- Integer/index register/memory bank $\mathbb{N} \to \mathbb{Z}$. -/
  imem : ℕ → ℤ
  /-- Number of instructions executed so far. -/
  steps : ℕ
  /-- Finite set of real memory addresses written so far. -/
  writtenR : Finset ℕ
  /-- Finite set of integer memory addresses written so far. -/
  writtenI : Finset ℕ
  /-- Boolean flag indicating whether execution has halted. -/
  halted : Bool

namespace State

/-- Canonical initial configuration starting at `pc = 0` with initial memory banks `rmem`, `imem`,
zero executed steps, empty written address sets, and `halted = false`. -/
@[expose] def init (rmem : ℕ → ℝ) (imem : ℕ → ℤ) : State :=
  ⟨0, rmem, imem, 0, ∅, ∅, false⟩

/-- Definitional unfolding of `State.init`. -/
lemma init_def (rmem : ℕ → ℝ) (imem : ℕ → ℤ) :
    init rmem imem = ⟨0, rmem, imem, 0, ∅, ∅, false⟩ := rfl

@[simp] lemma init_pc (rmem : ℕ → ℝ) (imem : ℕ → ℤ) : (init rmem imem).pc = 0 := rfl

@[simp] lemma init_rmem (rmem : ℕ → ℝ) (imem : ℕ → ℤ) : (init rmem imem).rmem = rmem := rfl

@[simp] lemma init_imem (rmem : ℕ → ℝ) (imem : ℕ → ℤ) : (init rmem imem).imem = imem := rfl

@[simp] lemma init_steps (rmem : ℕ → ℝ) (imem : ℕ → ℤ) : (init rmem imem).steps = 0 := rfl

@[simp] lemma init_writtenR (rmem : ℕ → ℝ) (imem : ℕ → ℤ) :
    (init rmem imem).writtenR = ∅ := rfl

@[simp] lemma init_writtenI (rmem : ℕ → ℝ) (imem : ℕ → ℤ) :
    (init rmem imem).writtenI = ∅ := rfl

@[simp] lemma init_halted (rmem : ℕ → ℝ) (imem : ℕ → ℤ) :
    (init rmem imem).halted = false := rfl

instance instInhabited : Inhabited State :=
  ⟨init (fun _ => 0) (fun _ => 0)⟩

instance instNontrivial : Nontrivial State :=
  ⟨⟨init (fun _ => 0) (fun _ => 0), { init (fun _ => 0) (fun _ => 0) with pc := 1 },
    fun h => by have := congrArg State.pc h; simp at this⟩⟩

/-- Total number of distinct real and integer registers written during execution. -/
@[expose] def spaceUsed (s : State) : ℕ :=
  s.writtenR.card + s.writtenI.card

/-- Definitional unfolding of `State.spaceUsed`. -/
lemma spaceUsed_def (s : State) :
    s.spaceUsed = s.writtenR.card + s.writtenI.card := rfl

/-- Initial states have zero active written space. -/
@[simp] lemma spaceUsed_init (rmem : ℕ → ℝ) (imem : ℕ → ℤ) :
    (init rmem imem).spaceUsed = 0 := by
  simp [spaceUsed]

/-- Write an integer value `v` to integer register `dst`, advancing `pc` and `steps` by `1` and
recording `dst` in `writtenI`. -/
@[expose] def writeI (s : State) (dst : ℕ) (v : ℤ) : State :=
  { s with
    pc := s.pc + 1
    imem := Function.update s.imem dst v
    steps := s.steps + 1
    writtenI := insert dst s.writtenI }

/-- Definitional unfolding of `State.writeI`. -/
lemma writeI_def (s : State) (dst : ℕ) (v : ℤ) :
    s.writeI dst v =
      { s with
        pc := s.pc + 1
        imem := Function.update s.imem dst v
        steps := s.steps + 1
        writtenI := insert dst s.writtenI } := rfl

@[simp] lemma writeI_pc (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).pc = s.pc + 1 := rfl

@[simp] lemma writeI_rmem (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).rmem = s.rmem := rfl

@[simp] lemma writeI_imem (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).imem = Function.update s.imem dst v := rfl

@[simp] lemma writeI_steps (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).steps = s.steps + 1 := rfl

@[simp] lemma writeI_writtenR (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).writtenR = s.writtenR := rfl

@[simp] lemma writeI_writtenI (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).writtenI = insert dst s.writtenI := rfl

@[simp] lemma writeI_halted (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).halted = s.halted := rfl

/-- Reading back the destination of `State.writeI` yields `v`. -/
lemma writeI_imem_self (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).imem dst = v := by
  simp

/-- Reading any address distinct from `dst` after `State.writeI` leaves `imem` unchanged. -/
lemma writeI_imem_of_ne (s : State) {dst i : ℕ} (hi : i ≠ dst) (v : ℤ) :
    (s.writeI dst v).imem i = s.imem i := by
  simp [hi]

/-- Write a real value `v` to real register `dst`, advancing `pc` and `steps` by `1` and
recording `dst` in `writtenR`. -/
@[expose] def writeR (s : State) (dst : ℕ) (v : ℝ) : State :=
  { s with
    pc := s.pc + 1
    rmem := Function.update s.rmem dst v
    steps := s.steps + 1
    writtenR := insert dst s.writtenR }

/-- Definitional unfolding of `State.writeR`. -/
lemma writeR_def (s : State) (dst : ℕ) (v : ℝ) :
    s.writeR dst v =
      { s with
        pc := s.pc + 1
        rmem := Function.update s.rmem dst v
        steps := s.steps + 1
        writtenR := insert dst s.writtenR } := rfl

@[simp] lemma writeR_pc (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).pc = s.pc + 1 := rfl

@[simp] lemma writeR_rmem (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).rmem = Function.update s.rmem dst v := rfl

@[simp] lemma writeR_imem (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).imem = s.imem := rfl

@[simp] lemma writeR_steps (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).steps = s.steps + 1 := rfl

@[simp] lemma writeR_writtenR (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).writtenR = insert dst s.writtenR := rfl

@[simp] lemma writeR_writtenI (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).writtenI = s.writtenI := rfl

@[simp] lemma writeR_halted (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).halted = s.halted := rfl

/-- Reading back the destination of `State.writeR` yields `v`. -/
lemma writeR_rmem_self (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).rmem dst = v := by
  simp

/-- Reading any address distinct from `dst` after `State.writeR` leaves `rmem` unchanged. -/
lemma writeR_rmem_of_ne (s : State) {dst i : ℕ} (hi : i ≠ dst) (v : ℝ) :
    (s.writeR dst v).rmem i = s.rmem i := by
  simp [hi]

end State

end State

section Semantics

/-- Executes a single Real RAM instruction `instr` on a non-halted configuration `s`. -/
@[expose] noncomputable def execInstr (instr : Instr) (s : State) : State :=
  match instr with
  | .halt => { s with steps := s.steps + 1, halted := true }
  | .iConst dst v => s.writeI dst v
  | .iMov dst src => s.writeI dst (s.imem src)
  | .iLoad dst ptr => s.writeI dst (s.imem (s.imem ptr).natAbs)
  | .iStore ptr src => s.writeI (s.imem ptr).natAbs (s.imem src)
  | .iAdd dst a b => s.writeI dst (s.imem a + s.imem b)
  | .iSub dst a b => s.writeI dst (s.imem a - s.imem b)
  | .iMul dst a b => s.writeI dst (s.imem a * s.imem b)
  | .iDiv dst a b => s.writeI dst (s.imem a / s.imem b)
  | .iMod dst a b => s.writeI dst (s.imem a % s.imem b)
  | .iLt dst a b => s.writeI dst (if s.imem a < s.imem b then 1 else 0)
  | .rConst dst v => s.writeR dst v
  | .rMov dst src => s.writeR dst (s.rmem src)
  | .rLoad dst ptr => s.writeR dst (s.rmem (s.imem ptr).natAbs)
  | .rStore ptr src => s.writeR (s.imem ptr).natAbs (s.rmem src)
  | .rAdd dst a b => s.writeR dst (s.rmem a + s.rmem b)
  | .rSub dst a b => s.writeR dst (s.rmem a - s.rmem b)
  | .rMul dst a b => s.writeR dst (s.rmem a * s.rmem b)
  | .rDiv dst a b => s.writeR dst (s.rmem a / s.rmem b)
  | .rSqrt dst a => s.writeR dst (Real.sqrt (s.rmem a))
  | .rLt dst a b => s.writeI dst (if s.rmem a < s.rmem b then 1 else 0)
  | .rLtInd dst ptrA ptrB =>
      s.writeI dst (if s.rmem (s.imem ptrA).natAbs < s.rmem (s.imem ptrB).natAbs then 1 else 0)
  | .jmp target => { s with pc := target, steps := s.steps + 1 }
  | .jz cond target =>
      { s with pc := if s.imem cond = 0 then target else s.pc + 1, steps := s.steps + 1 }

@[simp] lemma execInstr_halt (s : State) :
    execInstr .halt s = { s with steps := s.steps + 1, halted := true } := rfl

@[simp] lemma execInstr_iConst (dst : ℕ) (v : ℤ) (s : State) :
    execInstr (.iConst dst v) s = s.writeI dst v := rfl

@[simp] lemma execInstr_iMov (dst src : ℕ) (s : State) :
    execInstr (.iMov dst src) s = s.writeI dst (s.imem src) := rfl

@[simp] lemma execInstr_iLoad (dst ptr : ℕ) (s : State) :
    execInstr (.iLoad dst ptr) s = s.writeI dst (s.imem (s.imem ptr).natAbs) := rfl

@[simp] lemma execInstr_iStore (ptr src : ℕ) (s : State) :
    execInstr (.iStore ptr src) s = s.writeI (s.imem ptr).natAbs (s.imem src) := rfl

@[simp] lemma execInstr_iAdd (dst a b : ℕ) (s : State) :
    execInstr (.iAdd dst a b) s = s.writeI dst (s.imem a + s.imem b) := rfl

@[simp] lemma execInstr_iSub (dst a b : ℕ) (s : State) :
    execInstr (.iSub dst a b) s = s.writeI dst (s.imem a - s.imem b) := rfl

@[simp] lemma execInstr_iMul (dst a b : ℕ) (s : State) :
    execInstr (.iMul dst a b) s = s.writeI dst (s.imem a * s.imem b) := rfl

@[simp] lemma execInstr_iDiv (dst a b : ℕ) (s : State) :
    execInstr (.iDiv dst a b) s = s.writeI dst (s.imem a / s.imem b) := rfl

@[simp] lemma execInstr_iMod (dst a b : ℕ) (s : State) :
    execInstr (.iMod dst a b) s = s.writeI dst (s.imem a % s.imem b) := rfl

@[simp] lemma execInstr_iLt (dst a b : ℕ) (s : State) :
    execInstr (.iLt dst a b) s = s.writeI dst (if s.imem a < s.imem b then 1 else 0) := rfl

@[simp] lemma execInstr_rConst (dst : ℕ) (v : ℝ) (s : State) :
    execInstr (.rConst dst v) s = s.writeR dst v := rfl

@[simp] lemma execInstr_rMov (dst src : ℕ) (s : State) :
    execInstr (.rMov dst src) s = s.writeR dst (s.rmem src) := rfl

@[simp] lemma execInstr_rLoad (dst ptr : ℕ) (s : State) :
    execInstr (.rLoad dst ptr) s = s.writeR dst (s.rmem (s.imem ptr).natAbs) := rfl

@[simp] lemma execInstr_rStore (ptr src : ℕ) (s : State) :
    execInstr (.rStore ptr src) s = s.writeR (s.imem ptr).natAbs (s.rmem src) := rfl

@[simp] lemma execInstr_rAdd (dst a b : ℕ) (s : State) :
    execInstr (.rAdd dst a b) s = s.writeR dst (s.rmem a + s.rmem b) := rfl

@[simp] lemma execInstr_rSub (dst a b : ℕ) (s : State) :
    execInstr (.rSub dst a b) s = s.writeR dst (s.rmem a - s.rmem b) := rfl

@[simp] lemma execInstr_rMul (dst a b : ℕ) (s : State) :
    execInstr (.rMul dst a b) s = s.writeR dst (s.rmem a * s.rmem b) := rfl

@[simp] lemma execInstr_rDiv (dst a b : ℕ) (s : State) :
    execInstr (.rDiv dst a b) s = s.writeR dst (s.rmem a / s.rmem b) := rfl

@[simp] lemma execInstr_rSqrt (dst a : ℕ) (s : State) :
    execInstr (.rSqrt dst a) s = s.writeR dst (Real.sqrt (s.rmem a)) := rfl

@[simp] lemma execInstr_rLt (dst a b : ℕ) (s : State) :
    execInstr (.rLt dst a b) s = s.writeI dst (if s.rmem a < s.rmem b then 1 else 0) := rfl

@[simp] lemma execInstr_rLtInd (dst ptrA ptrB : ℕ) (s : State) :
    execInstr (.rLtInd dst ptrA ptrB) s =
      s.writeI dst
        (if s.rmem (s.imem ptrA).natAbs < s.rmem (s.imem ptrB).natAbs then 1 else 0) :=
  rfl

@[simp] lemma execInstr_jmp (target : ℕ) (s : State) :
    execInstr (.jmp target) s = { s with pc := target, steps := s.steps + 1 } := rfl

@[simp] lemma execInstr_jz (cond target : ℕ) (s : State) :
    execInstr (.jz cond target) s =
      { s with pc := if s.imem cond = 0 then target else s.pc + 1, steps := s.steps + 1 } := rfl

/-- Single-step transition of a Real RAM running program `prog`. Already-halted states remain
fixed; running off the end of `prog` (`prog[s.pc]? = none`) sets `halted := true`. -/
@[expose] noncomputable def step (prog : List Instr) (s : State) : State :=
  if s.halted then s
  else match prog[s.pc]? with
    | none => { s with halted := true }
    | some instr => execInstr instr s

/-- Definitional unfolding of `step`. -/
lemma step_def (prog : List Instr) (s : State) :
    step prog s =
      if s.halted then s
      else match prog[s.pc]? with
        | none => { s with halted := true }
        | some instr => execInstr instr s := rfl

/-- Halted states are fixed points of `step`. -/
@[simp] lemma step_of_halted {prog : List Instr} {s : State} (h : s.halted = true) :
    step prog s = s := by
  simp [step, h]

/-- Executing `step` at an out-of-bounds program counter halts without changing registers or
step counts. -/
lemma step_of_getElem?_none {prog : List Instr} {s : State} (hh : s.halted = false)
    (hpc : prog[s.pc]? = none) :
    step prog s = { s with halted := true } := by
  simp [step, hh, hpc]

/-- Executing `step` at a valid instruction executes `execInstr`. -/
lemma step_of_getElem?_some {prog : List Instr} {s : State} {instr : Instr}
    (hh : s.halted = false) (hpc : prog[s.pc]? = some instr) :
    step prog s = execInstr instr s := by
  simp [step, hh, hpc]

/-- Multi-step execution trajectory of `prog` for `t` steps starting from state `s`. -/
@[expose] noncomputable def run (prog : List Instr) : ℕ → State → State
  | 0, s => s
  | t + 1, s => run prog t (step prog s)

/-- Zero steps of `run` leave the state unchanged. -/
@[simp] lemma run_zero (prog : List Instr) (s : State) : run prog 0 s = s := rfl

/-- Unfolding `run` at `t + 1` steps from the initial state. -/
@[simp] lemma run_succ (prog : List Instr) (t : ℕ) (s : State) :
    run prog (t + 1) s = run prog t (step prog s) := rfl

/-- Unfolding `run` at `t + 1` steps from the final step. -/
lemma run_succ' (prog : List Instr) (t : ℕ) (s : State) :
    run prog (t + 1) s = step prog (run prog t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [run_succ, ih (step prog s), run_succ]

/-- `run prog t` equals `t`-fold iteration of `step prog`. -/
lemma run_eq_iterate (prog : List Instr) (t : ℕ) (s : State) :
    run prog t s = (step prog)^[t] s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp [run, Function.iterate_succ_apply, ih]

/-- Running from an already-halted state leaves it unchanged for all `t`. -/
@[simp] lemma run_of_halted {prog : List Instr} {s : State} (h : s.halted = true) (t : ℕ) :
    run prog t s = s := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, h, ih]

/-- Predicate asserting that `prog` started from `s` has halted within `t` steps. -/
@[expose] def HaltsIn (prog : List Instr) (s : State) (t : ℕ) : Prop :=
  (run prog t s).halted = true

/-- Definitional unfolding of `HaltsIn`. -/
lemma haltsIn_def (prog : List Instr) (s : State) (t : ℕ) :
    HaltsIn prog s t = ((run prog t s).halted = true) := rfl

/-- Characterization of `HaltsIn` in terms of `run`. -/
lemma haltsIn_iff (prog : List Instr) (s : State) (t : ℕ) :
    HaltsIn prog s t ↔ (run prog t s).halted = true := Iff.rfl

/-- `HaltsIn prog s 0` holds iff `s.halted = true`. -/
@[simp] lemma haltsIn_zero (prog : List Instr) (s : State) :
    HaltsIn prog s 0 ↔ s.halted = true := Iff.rfl

/-- Any already-halted state halts in `0` steps. -/
lemma haltsIn_of_halted {prog : List Instr} {s : State} (h : s.halted = true) :
    HaltsIn prog s 0 := h

/-- Predicate asserting that `prog` started from `s` eventually halts. -/
@[expose] def Halts (prog : List Instr) (s : State) : Prop :=
  ∃ t, HaltsIn prog s t

/-- Definitional unfolding of `Halts`. -/
lemma halts_def (prog : List Instr) (s : State) :
    Halts prog s = ∃ t, HaltsIn prog s t := rfl

/-- Characterization of `Halts` in terms of `HaltsIn`. -/
lemma halts_iff (prog : List Instr) (s : State) :
    Halts prog s ↔ ∃ t, HaltsIn prog s t := Iff.rfl

/-- A bounded halting witness yields general halting. -/
lemma HaltsIn.halts {prog : List Instr} {s : State} {t : ℕ} (h : HaltsIn prog s t) :
    Halts prog s :=
  ⟨t, h⟩

end Semantics

section Witnesses

/-- Witness program storing an arbitrary real constant `v : ℝ` in `rmem 0` and halting. -/
@[expose] noncomputable def constValHaltProg (v : ℝ) : List Instr :=
  [.rConst 0 v, .halt]

/-- Definitional unfolding of `constValHaltProg`. -/
lemma constValHaltProg_def (v : ℝ) :
    constValHaltProg v = [.rConst 0 v, .halt] := rfl

/-- `constValHaltProg v` halts in `2` steps from any initial memory. -/
lemma constValHaltProg_haltsIn (v : ℝ) (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) :
    HaltsIn (constValHaltProg v) (State.init r0 i0) 2 := by
  simp [HaltsIn, run, step, constValHaltProg]

/-- `constValHaltProg v` halts from any initial memory. -/
lemma constValHaltProg_halts (v : ℝ) (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) :
    Halts (constValHaltProg v) (State.init r0 i0) :=
  (constValHaltProg_haltsIn v r0 i0).halts

/-- After `2` steps, `constValHaltProg v` writes `v` to `rmem 0` and leaves `imem` untouched. -/
lemma constValHaltProg_rmem_zero (v : ℝ) (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) :
    (run (constValHaltProg v) 2 (State.init r0 i0)).rmem 0 = v := by
  simp [run, step, constValHaltProg]

/-- Canonical zero-parameter halting witness loading `1` into `rmem 0` and halting. -/
@[expose] noncomputable def constHaltProg : List Instr :=
  constValHaltProg 1

/-- Definitional unfolding of `constHaltProg`. -/
lemma constHaltProg_def : constHaltProg = [.rConst 0 1, .halt] := rfl

/-- `constHaltProg` halts in `2` steps from any initial memory. -/
lemma constHaltProg_haltsIn (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) :
    HaltsIn constHaltProg (State.init r0 i0) 2 :=
  constValHaltProg_haltsIn 1 r0 i0

/-- `constHaltProg` halts from any initial memory. -/
lemma constHaltProg_halts (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) :
    Halts constHaltProg (State.init r0 i0) :=
  constValHaltProg_halts 1 r0 i0

/-- `constHaltProg` uses exactly `1` cell of space (`rmem 0`). -/
lemma constHaltProg_spaceUsed (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) :
    (run constHaltProg 2 (State.init r0 i0)).spaceUsed = 1 := by
  simp [constHaltProg, constValHaltProg, run, step, State.spaceUsed]

/-- Canonical non-halting witness program consisting of a single self-jump `jmp 0`. -/
@[expose] def loopForeverProg : List Instr :=
  [.jmp 0]

/-- Definitional unfolding of `loopForeverProg`. -/
lemma loopForeverProg_def : loopForeverProg = [.jmp 0] := rfl

/-- Exact trajectory of `loopForeverProg` after `t` steps from `State.init r0 i0`. -/
lemma loopForeverProg_run (t : ℕ) (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) :
    run loopForeverProg t (State.init r0 i0) = ⟨0, r0, i0, t, ∅, ∅, false⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ', ih]
    simp [step, loopForeverProg]

/-- `loopForeverProg` never halts on any initial memory. -/
theorem not_halts_loopForeverProg (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) :
    ¬ Halts loopForeverProg (State.init r0 i0) := by
  rintro ⟨t, ht⟩
  rw [HaltsIn, loopForeverProg_run] at ht
  simp at ht

/-- Witness of a halting Real RAM program on standard zero-initialized memory. -/
theorem exists_halts :
    ∃ prog : List Instr, Halts prog (State.init (fun _ => 0) (fun _ => 0)) :=
  ⟨constHaltProg, constHaltProg_halts _ _⟩

/-- Witness of a non-halting Real RAM program on standard zero-initialized memory. -/
theorem exists_not_halts :
    ∃ prog : List Instr, ¬ Halts prog (State.init (fun _ => 0) (fun _ => 0)) :=
  ⟨loopForeverProg, not_halts_loopForeverProg _ _⟩

end Witnesses

end PaperLib.Computability.RealRAM
