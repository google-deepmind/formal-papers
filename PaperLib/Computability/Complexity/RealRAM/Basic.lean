module

public import PaperLib.Computability.Complexity.RealRAM.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith

/-!
# Real RAM Execution Calculus, Relocatability, Structured Combinators, and Prefix Sums

This module develops compositional reasoning infrastructure for `PaperLib.Computability.RealRAM`:

1. **Trajectory and resource laws**: `run_add`, `HaltsIn.mono`, `HaltsIn.run_eq_of_le`,
   `steps_run_le`, `writtenR_run_subset`, `writtenI_run_subset`, `spaceUsed_le_spaceUsed_run`,
   `spaceUsed_run_le`, and exact memory-framing invariance outside written register sets
   (`rmem_run_eq_of_not_mem_writtenR`, `imem_run_eq_of_not_mem_writtenI`, and fresh-write
   strengthenings via `State.clearWritten`).
2. **Relocatability**: `Instr.shiftTarget`, `shiftTargets`, `progConcat`, `IsRelocatable`,
   `EmbedsAt`, and `ExitsAt`, together with the relocation theorem `run_embedsAt_of_exitsAt`.
3. **Structured control combinators**: `seq`, `ifZero`, and `whileNZ`, preserving
   `IsRelocatable` and supporting compositional exit theorems (`seq_exitsAt`, `ifZero_exitsAt`,
   `whileNZ_exitsAt_of_variant`, `whileNZ_exitsAt_of_potential`).
4. **Linear-time, $O(1)$-auxiliary-space prefix sums**: a fixed zero-parameter Real RAM program
   `prefixSumProg : List Instr` computing $\sum_{j \le i} a_j$ on `rmem` in at most $9n + 6$
   steps and at most $7$ auxiliary registers outside the output array (supporting both disjoint
   and in-place output).

## Main declarations

- `PaperLib.Computability.RealRAM.run_add`, `PaperLib.Computability.RealRAM.HaltsIn.mono`,
  `PaperLib.Computability.RealRAM.HaltsIn.run_eq_of_le`,
  `PaperLib.Computability.RealRAM.steps_run_le`,
  `PaperLib.Computability.RealRAM.writtenR_run_subset`,
  `PaperLib.Computability.RealRAM.writtenI_run_subset`,
  `PaperLib.Computability.RealRAM.spaceUsed_run_le`
- `PaperLib.Computability.RealRAM.rmem_run_eq_of_not_mem_writtenR`,
  `PaperLib.Computability.RealRAM.imem_run_eq_of_not_mem_writtenI`,
  `PaperLib.Computability.RealRAM.State.clearWritten`,
  `PaperLib.Computability.RealRAM.run_clearWritten`
- `PaperLib.Computability.RealRAM.Instr.shiftTarget`, `PaperLib.Computability.RealRAM.shiftTargets`,
  `PaperLib.Computability.RealRAM.progConcat`, `PaperLib.Computability.RealRAM.IsRelocatable`,
  `PaperLib.Computability.RealRAM.EmbedsAt`, `PaperLib.Computability.RealRAM.ExitsAt`,
  `PaperLib.Computability.RealRAM.run_embedsAt_of_exitsAt`
- `PaperLib.Computability.RealRAM.seq`, `PaperLib.Computability.RealRAM.ifZero`,
  `PaperLib.Computability.RealRAM.whileNZ`, `PaperLib.Computability.RealRAM.seq_exitsAt`,
  `PaperLib.Computability.RealRAM.ifZero_exitsAt`,
  `PaperLib.Computability.RealRAM.whileNZ_exitsAt_of_variant`,
  `PaperLib.Computability.RealRAM.whileNZ_exitsAt_of_potential`
- `PaperLib.Computability.RealRAM.prefixSumProg`,
  `PaperLib.Computability.RealRAM.prefixSumProg_correct`

## References

* Mikkel Abrahamsen, Viktor Fredslund-Hansen, *Degree of Convexity and Expected Distances in
  Polygons*, arXiv:2208.07106 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.RealRAM

section Trajectory

/-- Concatenated multi-step execution satisfies
`run prog (t₁ + t₂) s = run prog t₂ (run prog t₁ s)`. -/
theorem run_add (prog : List Instr) (t₁ t₂ : ℕ) (s : State) :
    run prog (t₁ + t₂) s = run prog t₂ (run prog t₁ s) := by
  induction t₁ generalizing s with
  | zero => simp
  | succ t₁ ih =>
    rw [Nat.succ_add, run_succ, run_succ, ih (step prog s)]

/-- Halting is monotone in the step budget. -/
theorem HaltsIn.mono {prog : List Instr} {s : State} {t₁ t₂ : ℕ}
    (h : HaltsIn prog s t₁) (hle : t₁ ≤ t₂) : HaltsIn prog s t₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [haltsIn_def, run_add, run_of_halted h k]
  exact h

/-- Once a program halts at step `t₁`, running for any `t₂ ≥ t₁` steps yields the exact same
configuration. -/
theorem HaltsIn.run_eq_of_le {prog : List Instr} {s : State} {t₁ t₂ : ℕ}
    (h : HaltsIn prog s t₁) (hle : t₁ ≤ t₂) : run prog t₂ s = run prog t₁ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [run_add, run_of_halted h k]

/-- A single `step` advances `steps` by at most `1`. -/
lemma steps_step_le (prog : List Instr) (s : State) :
    (step prog s).steps ≤ s.steps + 1 := by
  rw [step_def]
  split_ifs
  · omega
  · cases prog[s.pc]? with
    | none => simp
    | some instr => cases instr <;> simp

/-- Executing `t` steps advances `steps` by at most `t`. -/
theorem steps_run_le (prog : List Instr) (t : ℕ) (s : State) :
    (run prog t s).steps ≤ s.steps + t := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [run_succ]
    have hs := steps_step_le prog s
    have iht := ih (step prog s)
    omega

/-- A single `step` never shrinks `writtenR`. -/
lemma writtenR_step_subset (prog : List Instr) (s : State) :
    s.writtenR ⊆ (step prog s).writtenR := by
  rw [step_def]
  split_ifs
  · exact Finset.Subset.rfl
  · cases prog[s.pc]? with
    | none => simp
    | some instr => cases instr <;> simp

/-- A single `step` never shrinks `writtenI`. -/
lemma writtenI_step_subset (prog : List Instr) (s : State) :
    s.writtenI ⊆ (step prog s).writtenI := by
  rw [step_def]
  split_ifs
  · exact Finset.Subset.rfl
  · cases prog[s.pc]? with
    | none => simp
    | some instr => cases instr <;> simp

/-- `writtenR` grows monotonically along execution trajectories. -/
theorem writtenR_run_subset (prog : List Instr) (t : ℕ) (s : State) :
    s.writtenR ⊆ (run prog t s).writtenR := by
  induction t generalizing s with
  | zero => exact Finset.Subset.rfl
  | succ t ih =>
    rw [run_succ]
    exact (writtenR_step_subset prog s).trans (ih (step prog s))

/-- `writtenI` grows monotonically along execution trajectories. -/
theorem writtenI_run_subset (prog : List Instr) (t : ℕ) (s : State) :
    s.writtenI ⊆ (run prog t s).writtenI := by
  induction t generalizing s with
  | zero => exact Finset.Subset.rfl
  | succ t ih =>
    rw [run_succ]
    exact (writtenI_step_subset prog s).trans (ih (step prog s))

/-- `spaceUsed` grows monotonically along execution trajectories. -/
theorem spaceUsed_le_spaceUsed_run (prog : List Instr) (t : ℕ) (s : State) :
    s.spaceUsed ≤ (run prog t s).spaceUsed := by
  rw [State.spaceUsed_def, State.spaceUsed_def]
  exact Nat.add_le_add (Finset.card_le_card (writtenR_run_subset prog t s))
    (Finset.card_le_card (writtenI_run_subset prog t s))

private lemma spaceUsed_writeI_le (s : State) (dst : ℕ) (v : ℤ) :
    (s.writeI dst v).spaceUsed ≤ s.spaceUsed + 1 := by
  rw [State.spaceUsed_def, State.spaceUsed_def]
  simp only [State.writeI_writtenR, State.writeI_writtenI]
  have h := Finset.card_insert_le dst s.writtenI
  omega

private lemma spaceUsed_writeR_le (s : State) (dst : ℕ) (v : ℝ) :
    (s.writeR dst v).spaceUsed ≤ s.spaceUsed + 1 := by
  rw [State.spaceUsed_def, State.spaceUsed_def]
  simp only [State.writeR_writtenR, State.writeR_writtenI]
  have h := Finset.card_insert_le dst s.writtenR
  omega

/-- A single `step` increases `spaceUsed` by at most `1`. -/
lemma spaceUsed_step_le (prog : List Instr) (s : State) :
    (step prog s).spaceUsed ≤ s.spaceUsed + 1 := by
  rw [step_def]
  split_ifs
  · omega
  · cases prog[s.pc]? with
    | none => simp [State.spaceUsed_def]
    | some instr =>
      cases instr
      all_goals
        first
        | (simp only [execInstr_halt, State.spaceUsed_def]; omega)
        | (simp only [execInstr_jmp, State.spaceUsed_def]; omega)
        | (simp only [execInstr_jz, State.spaceUsed_def]; omega)
        | exact spaceUsed_writeI_le _ _ _
        | exact spaceUsed_writeR_le _ _ _

/-- Executing `t` steps increases `spaceUsed` by at most `t`. -/
theorem spaceUsed_run_le (prog : List Instr) (t : ℕ) (s : State) :
    (run prog t s).spaceUsed ≤ s.spaceUsed + t := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [run_succ]
    have hs := spaceUsed_step_le prog s
    have iht := ih (step prog s)
    omega

end Trajectory

section Framing

private lemma rmem_execInstr_eq_of_not_mem {instr : Instr} {s : State} {i : ℕ}
    (hi : i ∉ (execInstr instr s).writtenR) : (execInstr instr s).rmem i = s.rmem i := by
  cases instr <;>
    first
    | exact rfl
    | exact Function.update_of_ne (fun h => hi (by simp [h])) _ _

private lemma imem_execInstr_eq_of_not_mem {instr : Instr} {s : State} {i : ℕ}
    (hi : i ∉ (execInstr instr s).writtenI) : (execInstr instr s).imem i = s.imem i := by
  cases instr <;>
    first
    | exact rfl
    | exact Function.update_of_ne (fun h => hi (by simp [h])) _ _

/-- If `i` is not in `(step prog s).writtenR`, then `step` preserves `rmem i`. -/
lemma rmem_step_eq_of_not_mem_writtenR (prog : List Instr) (s : State) {i : ℕ}
    (hi : i ∉ (step prog s).writtenR) : (step prog s).rmem i = s.rmem i := by
  rw [step_def] at hi ⊢
  by_cases hh : s.halted = true
  · simp [hh]
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    cases hget : prog[s.pc]? with
    | none => simp
    | some instr =>
      rw [hget] at hi
      exact rmem_execInstr_eq_of_not_mem hi

/-- If `i` is not in `(step prog s).writtenI`, then `step` preserves `imem i`. -/
lemma imem_step_eq_of_not_mem_writtenI (prog : List Instr) (s : State) {i : ℕ}
    (hi : i ∉ (step prog s).writtenI) : (step prog s).imem i = s.imem i := by
  rw [step_def] at hi ⊢
  by_cases hh : s.halted = true
  · simp [hh]
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    cases hget : prog[s.pc]? with
    | none => simp
    | some instr =>
      rw [hget] at hi
      exact imem_execInstr_eq_of_not_mem hi

/-- Any real address outside `(run prog t s).writtenR` retains its initial value `s.rmem i`. -/
theorem rmem_run_eq_of_not_mem_writtenR (prog : List Instr) (t : ℕ) (s : State) {i : ℕ}
    (hi : i ∉ (run prog t s).writtenR) : (run prog t s).rmem i = s.rmem i := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [run_succ] at hi ⊢
    have hstep : i ∉ (step prog s).writtenR :=
      fun h => hi (writtenR_run_subset prog t (step prog s) h)
    rw [ih (step prog s) hi, rmem_step_eq_of_not_mem_writtenR prog s hstep]

/-- Any integer address outside `(run prog t s).writtenI` retains its initial value `s.imem i`. -/
theorem imem_run_eq_of_not_mem_writtenI (prog : List Instr) (t : ℕ) (s : State) {i : ℕ}
    (hi : i ∉ (run prog t s).writtenI) : (run prog t s).imem i = s.imem i := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [run_succ] at hi ⊢
    have hstep : i ∉ (step prog s).writtenI :=
      fun h => hi (writtenI_run_subset prog t (step prog s) h)
    rw [ih (step prog s) hi, imem_step_eq_of_not_mem_writtenI prog s hstep]

/-- Resets the ghost write-tracking logs `writtenR` and `writtenI` to `∅` without altering
program counter, memory, step count, or halting status. -/
@[expose] def State.clearWritten (s : State) : State :=
  { s with writtenR := ∅, writtenI := ∅ }

/-- Definitional unfolding of `State.clearWritten`. -/
lemma State.clearWritten_def (s : State) :
    s.clearWritten = { s with writtenR := ∅, writtenI := ∅ } := rfl

@[simp] lemma State.clearWritten_pc (s : State) : s.clearWritten.pc = s.pc := rfl
@[simp] lemma State.clearWritten_rmem (s : State) : s.clearWritten.rmem = s.rmem := rfl
@[simp] lemma State.clearWritten_imem (s : State) : s.clearWritten.imem = s.imem := rfl
@[simp] lemma State.clearWritten_steps (s : State) : s.clearWritten.steps = s.steps := rfl
@[simp] lemma State.clearWritten_writtenR (s : State) : s.clearWritten.writtenR = ∅ := rfl
@[simp] lemma State.clearWritten_writtenI (s : State) : s.clearWritten.writtenI = ∅ := rfl
@[simp] lemma State.clearWritten_halted (s : State) : s.clearWritten.halted = s.halted := rfl

@[simp] lemma State.clearWritten_clearWritten (s : State) :
    s.clearWritten.clearWritten = s.clearWritten := rfl

private lemma step_with_written_aux (prog : List Instr) (s : State) (wR wI : Finset ℕ) :
    let s0 := step prog s.clearWritten
    step prog { s with writtenR := wR, writtenI := wI } =
      { s0 with
        writtenR := wR ∪ s0.writtenR
        writtenI := wI ∪ s0.writtenI } := by
  dsimp only
  rw [step_def, step_def]
  simp only [State.clearWritten_halted, State.clearWritten_pc, State.clearWritten_rmem,
    State.clearWritten_imem, State.clearWritten_writtenR, State.clearWritten_writtenI]
  by_cases hh : s.halted = true
  · simp [hh, State.clearWritten]
  · have hhf : s.halted = false := Bool.eq_false_iff.mpr hh
    simp only [hh, Bool.false_eq_true, ↓reduceIte]
    cases prog[s.pc]? with
    | none => simp [State.clearWritten]
    | some instr =>
      cases instr <;> simp [State.clearWritten, State.writeI_def, State.writeR_def, hhf]

private lemma step_clearWritten_fields (prog : List Instr) (s : State) :
    (step prog s.clearWritten).pc = (step prog s).pc ∧
    (step prog s.clearWritten).rmem = (step prog s).rmem ∧
    (step prog s.clearWritten).imem = (step prog s).imem ∧
    (step prog s.clearWritten).steps = (step prog s).steps ∧
    (step prog s.clearWritten).halted = (step prog s).halted := by
  have h1 := step_with_written_aux prog s s.writtenR s.writtenI
  have hs : ({ s with writtenR := s.writtenR, writtenI := s.writtenI } : State) = s := by
    ext <;> rfl
  rw [hs] at h1
  rw [h1]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma run_with_written_aux (prog : List Instr) (t : ℕ) (s : State) (wR wI : Finset ℕ) :
    let s0 := run prog t s.clearWritten
    run prog t { s with writtenR := wR, writtenI := wI } =
      { s0 with
        writtenR := wR ∪ s0.writtenR
        writtenI := wI ∪ s0.writtenI } := by
  induction t generalizing s wR wI with
  | zero =>
    simp [State.clearWritten]
  | succ t ih =>
    dsimp only
    rw [run_succ, step_with_written_aux]
    let s1 := step prog s.clearWritten
    have ih1 := ih s1 (wR ∪ s1.writtenR) (wI ∪ s1.writtenI)
    dsimp only at ih1
    have ih2 := ih s1 s1.writtenR s1.writtenI
    dsimp only at ih2
    have hs1_self :
        ({ s1 with writtenR := s1.writtenR, writtenI := s1.writtenI } : State) = s1 := by
      ext <;> rfl
    rw [hs1_self] at ih2
    have hrun1 : run prog (t + 1) s.clearWritten = run prog t s1 := rfl
    have hwr := congrArg State.writtenR ih2
    have hwi := congrArg State.writtenI ih2
    rw [ih1, hrun1]
    refine State.ext (congrArg State.pc ih2).symm (congrArg State.rmem ih2).symm
      (congrArg State.imem ih2).symm (congrArg State.steps ih2).symm ?_ ?_
      (congrArg State.halted ih2).symm
    · simp only [hwr, Finset.union_assoc]
    · simp only [hwi, Finset.union_assoc]

/-- Running from `s.clearWritten` produces the exact same `pc`, `rmem`, `imem`, `steps`, and
`halted` as running from `s`, while recording only the addresses written during those `t` steps. -/
theorem run_clearWritten (prog : List Instr) (t : ℕ) (s : State) :
    run prog t s =
      { run prog t s.clearWritten with
        writtenR := s.writtenR ∪ (run prog t s.clearWritten).writtenR
        writtenI := s.writtenI ∪ (run prog t s.clearWritten).writtenI } := by
  have h := run_with_written_aux prog t s s.writtenR s.writtenI
  have hs : ({ s with writtenR := s.writtenR, writtenI := s.writtenI } : State) = s := by
    ext <;> rfl
  rw [hs] at h
  exact h

/-- Any real address not written during `t` steps from `s.clearWritten` keeps its value `s.rmem i`,
even if `i` already belonged to `s.writtenR`. -/
theorem rmem_run_eq_of_not_mem_fresh_writtenR (prog : List Instr) (t : ℕ) (s : State) {i : ℕ}
    (hi : i ∉ (run prog t s.clearWritten).writtenR) : (run prog t s).rmem i = s.rmem i := by
  rw [run_clearWritten]
  exact rmem_run_eq_of_not_mem_writtenR prog t s.clearWritten hi

/-- Any integer address not written during `t` steps from `s.clearWritten` keeps its value
`s.imem i`, even if `i` already belonged to `s.writtenI`. -/
theorem imem_run_eq_of_not_mem_fresh_writtenI (prog : List Instr) (t : ℕ) (s : State) {i : ℕ}
    (hi : i ∉ (run prog t s.clearWritten).writtenI) : (run prog t s).imem i = s.imem i := by
  rw [run_clearWritten]
  exact imem_run_eq_of_not_mem_writtenI prog t s.clearWritten hi

end Framing

section Relocatability

/-- Shifts jump targets of an instruction by `offset`. -/
@[expose] def Instr.shiftTarget (offset : ℕ) : Instr → Instr
  | .jmp target => .jmp (offset + target)
  | .jz cond target => .jz cond (offset + target)
  | instr => instr

/-- Definitional unfolding of `Instr.shiftTarget`. -/
lemma Instr.shiftTarget_def (offset : ℕ) (instr : Instr) :
    instr.shiftTarget offset =
      match instr with
      | .jmp target => .jmp (offset + target)
      | .jz cond target => .jz cond (offset + target)
      | i => i := by
  cases instr <;> rfl

@[simp] lemma Instr.shiftTarget_zero (instr : Instr) : instr.shiftTarget 0 = instr := by
  cases instr <;> simp [Instr.shiftTarget]

lemma Instr.shiftTarget_add (a b : ℕ) (instr : Instr) :
    instr.shiftTarget (a + b) = (instr.shiftTarget b).shiftTarget a := by
  cases instr <;> simp [Instr.shiftTarget, Nat.add_assoc]

/-- Relocates all jump targets in a program fragment by `offset`. -/
@[expose] def shiftTargets (offset : ℕ) (prog : List Instr) : List Instr :=
  prog.map (Instr.shiftTarget offset)

/-- Definitional unfolding of `shiftTargets`. -/
lemma shiftTargets_def (offset : ℕ) (prog : List Instr) :
    shiftTargets offset prog = prog.map (Instr.shiftTarget offset) := rfl

@[simp] lemma shiftTargets_zero (prog : List Instr) : shiftTargets 0 prog = prog := by
  induction prog with
  | nil => rfl
  | cons x xs ih =>
    simp only [shiftTargets, List.map_cons, Instr.shiftTarget_zero]
    exact congrArg (x :: ·) ih

lemma shiftTargets_add (a b : ℕ) (prog : List Instr) :
    shiftTargets (a + b) prog = shiftTargets a (shiftTargets b prog) := by
  simp [shiftTargets, List.map_map, Function.comp_def, Instr.shiftTarget_add]

@[simp] lemma shiftTargets_length (offset : ℕ) (prog : List Instr) :
    (shiftTargets offset prog).length = prog.length := by
  simp [shiftTargets]

/-- Relocatable concatenation of `p₁` followed by `p₂` shifted to start at `p₁.length`. -/
@[expose] def progConcat (p₁ p₂ : List Instr) : List Instr :=
  p₁ ++ shiftTargets p₁.length p₂

/-- Definitional unfolding of `progConcat`. -/
lemma progConcat_def (p₁ p₂ : List Instr) :
    progConcat p₁ p₂ = p₁ ++ shiftTargets p₁.length p₂ := rfl

@[simp] lemma progConcat_length (p₁ p₂ : List Instr) :
    (progConcat p₁ p₂).length = p₁.length + p₂.length := by
  simp [progConcat]

/-- `progConcat` is associative. -/
theorem progConcat_assoc (p₁ p₂ p₃ : List Instr) :
    progConcat (progConcat p₁ p₂) p₃ = progConcat p₁ (progConcat p₂ p₃) := by
  simp [progConcat, shiftTargets, List.map_append, List.map_map, Function.comp_def,
    Instr.shiftTarget_add, List.append_assoc]

/-- Predicate asserting that a single instruction never halts and jumps only within `[0, bound]`. -/
@[expose] def Instr.IsRelocatable (bound : ℕ) : Instr → Prop
  | .halt => False
  | .jmp target => target ≤ bound
  | .jz _ target => target ≤ bound
  | _ => True

/-- Definitional unfolding of `Instr.IsRelocatable`. -/
lemma Instr.isRelocatable_def (bound : ℕ) (instr : Instr) :
    instr.IsRelocatable bound =
      match instr with
      | .halt => False
      | .jmp target => target ≤ bound
      | .jz _ target => target ≤ bound
      | _ => True := by
  cases instr <;> rfl

/-- Weakening the target bound in `Instr.IsRelocatable`. -/
lemma Instr.IsRelocatable.mono {b₁ b₂ : ℕ} {instr : Instr} (h : instr.IsRelocatable b₁)
    (hle : b₁ ≤ b₂) : instr.IsRelocatable b₂ := by
  cases instr <;> simp [Instr.IsRelocatable] at h ⊢ <;> omega

lemma Instr.isRelocatable_shiftTarget {bound offset : ℕ} {instr : Instr}
    (h : instr.IsRelocatable bound) :
    (instr.shiftTarget offset).IsRelocatable (offset + bound) := by
  cases instr <;> simp [Instr.IsRelocatable, Instr.shiftTarget] at h ⊢ <;> omega

/-- A program fragment `prog` is relocatable if it contains no `.halt` instruction and every
branch target lies in `[0, prog.length]`. -/
@[expose] def IsRelocatable (prog : List Instr) : Prop :=
  ∀ instr ∈ prog, instr.IsRelocatable prog.length

/-- Definitional unfolding of `IsRelocatable`. -/
lemma isRelocatable_def (prog : List Instr) :
    IsRelocatable prog = ∀ instr ∈ prog, instr.IsRelocatable prog.length := rfl

/-- Characterization of `IsRelocatable` for a program fragment. -/
lemma isRelocatable_iff (prog : List Instr) :
    IsRelocatable prog ↔ ∀ instr ∈ prog, instr.IsRelocatable prog.length := Iff.rfl

/-- Single non-halt instructions with target `≤ 1` are relocatable. -/
lemma isRelocatable_singleton {instr : Instr} (h : instr.IsRelocatable 1) :
    IsRelocatable [instr] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact h

/-- `progConcat` preserves relocatability. -/
theorem isRelocatable_progConcat {p₁ p₂ : List Instr}
    (h₁ : IsRelocatable p₁) (h₂ : IsRelocatable p₂) : IsRelocatable (progConcat p₁ p₂) := by
  intro instr hmem
  rw [progConcat_def, List.mem_append] at hmem
  rcases hmem with hmem₁ | hmem₂
  · exact (h₁ instr hmem₁).mono (by simp)
  · simp only [shiftTargets, List.mem_map] at hmem₂
    rcases hmem₂ with ⟨instr₂, hmem₂, rfl⟩
    simpa [progConcat_length] using Instr.isRelocatable_shiftTarget (h₂ instr₂ hmem₂)

/-- Predicate stating that program `P` embeds a shifted copy of `prog` starting at `base`. -/
@[expose] def EmbedsAt (P : List Instr) (base : ℕ) (prog : List Instr) : Prop :=
  ∀ i < prog.length, P[base + i]? = (prog[i]?).map (Instr.shiftTarget base)

/-- Definitional unfolding of `EmbedsAt`. -/
lemma embedsAt_def (P : List Instr) (base : ℕ) (prog : List Instr) :
    EmbedsAt P base prog =
      ∀ i < prog.length, P[base + i]? = (prog[i]?).map (Instr.shiftTarget base) := rfl

lemma embedsAt_self (prog : List Instr) : EmbedsAt prog 0 prog := by
  intro i hi
  rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  simp

lemma embedsAt_append_left (p₁ p₂ : List Instr) : EmbedsAt (p₁ ++ p₂) 0 p₁ := by
  intro i hi
  simp [hi, List.getElem?_append_left]

lemma embedsAt_progConcat_left (p₁ p₂ : List Instr) : EmbedsAt (progConcat p₁ p₂) 0 p₁ :=
  embedsAt_append_left p₁ (shiftTargets p₁.length p₂)

lemma embedsAt_progConcat_right (p₁ p₂ : List Instr) :
    EmbedsAt (progConcat p₁ p₂) p₁.length p₂ := by
  intro i hi
  rw [progConcat_def, List.getElem?_append_right (by omega)]
  have : p₁.length + i - p₁.length = i := by omega
  simp [this, shiftTargets, hi]

/-- Transitivity of shifted embedding along `EmbedsAt`. -/
lemma EmbedsAt.trans {P Q : List Instr} {b₁ b₂ : ℕ} {prog : List Instr}
    (hPQ : EmbedsAt P b₁ Q) (hQ : EmbedsAt Q b₂ prog) (hle : b₂ + prog.length ≤ Q.length) :
    EmbedsAt P (b₁ + b₂) prog := by
  intro i hi
  have hiQ : b₂ + i < Q.length := by omega
  have h1 := hPQ (b₂ + i) hiQ
  have h2 := hQ i hi
  rw [Nat.add_assoc, h1, h2]
  cases hget : prog[i]? with
  | none => simp at hget; omega
  | some instr => simp [Instr.shiftTarget_add]

/-- Predicate asserting that relocatable fragment `prog`, started at `s`, stays strictly within
`[0, prog.length)` for the first `t` steps without halting, and arrives at `s'` with
`s'.pc = prog.length` and `s'.halted = false`. -/
@[expose] def ExitsAt (prog : List Instr) (s : State) (t : ℕ) (s' : State) : Prop :=
  (∀ k < t, (run prog k s).pc < prog.length ∧ (run prog k s).halted = false) ∧
  run prog t s = s' ∧
  s'.pc = prog.length ∧
  s'.halted = false

/-- Definitional unfolding of `ExitsAt`. -/
lemma exitsAt_def (prog : List Instr) (s : State) (t : ℕ) (s' : State) :
    ExitsAt prog s t s' =
      ((∀ k < t, (run prog k s).pc < prog.length ∧ (run prog k s).halted = false) ∧
      run prog t s = s' ∧
      s'.pc = prog.length ∧
      s'.halted = false) := rfl

private lemma execInstr_shiftTarget (instr : Instr) (base : ℕ) (s : State) :
    execInstr (instr.shiftTarget base) { s with pc := base + s.pc } =
      { execInstr instr s with pc := base + (execInstr instr s).pc } := by
  cases instr with
  | jz cond target =>
    simp only [Instr.shiftTarget, execInstr_jz]
    split_ifs <;> simp [Nat.add_assoc]
  | _ =>
    simp [Instr.shiftTarget, State.writeI_def, State.writeR_def, Nat.add_assoc]

private lemma run_embedsAt_aux {P : List Instr} {base : ℕ} {prog : List Instr}
    (hEmb : EmbedsAt P base prog) (k : ℕ) (s : State)
    (hk : ∀ j < k, (run prog j s).pc < prog.length ∧ (run prog j s).halted = false) :
    run P k { s with pc := base + s.pc } =
      { run prog k s with pc := base + (run prog k s).pc } := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h0 := hk 0 (Nat.zero_lt_succ k)
    simp only [run_zero] at h0
    have hgetP := hEmb s.pc h0.1
    cases hget : prog[s.pc]? with
    | none => simp at hget; omega
    | some instr =>
      rw [hget, Option.map_some] at hgetP
      have hstepP : step P { s with pc := base + s.pc } =
          { step prog s with pc := base + (step prog s).pc } := by
        rw [step_of_getElem?_some (s := { s with pc := base + s.pc }) h0.2 hgetP,
          step_of_getElem?_some (s := s) h0.2 hget, execInstr_shiftTarget]
      rw [run_succ, hstepP, run_succ]
      apply ih (step prog s)
      intro j hj
      simpa [run_succ] using hk (j + 1) (Nat.succ_lt_succ hj)

/-- Relocation execution theorem: if `prog` exits cleanly at `s'` in `t` steps (`ExitsAt`) and `P`
embeds `shiftTargets base prog` at `base`, then running `P` from `{ s with pc := base + s.pc }`
for `t` steps reaches `{ s' with pc := base + prog.length }` with identical memory, step count,
written sets, and halting flag. -/
theorem run_embedsAt_of_exitsAt {P : List Instr} {base : ℕ} {prog : List Instr}
    (hEmb : EmbedsAt P base prog) {s : State} {t : ℕ} {s' : State}
    (hExit : ExitsAt prog s t s') :
    run P t { s with pc := base + s.pc } = { s' with pc := base + prog.length } := by
  have hrun := run_embedsAt_aux hEmb t s hExit.1
  rw [hExit.2.1, hExit.2.2.1] at hrun
  exact hrun

/-- Intermediate states during a relocated `ExitsAt` run stay strictly before `base + prog.length`
and remain unhalted. -/
lemma run_embedsAt_lt {P : List Instr} {base : ℕ} {prog : List Instr}
    (hEmb : EmbedsAt P base prog) {s : State} {t : ℕ} {s' : State}
    (hExit : ExitsAt prog s t s') {k : ℕ} (hk : k < t) :
    (run P k { s with pc := base + s.pc }).pc < base + prog.length ∧
      (run P k { s with pc := base + s.pc }).halted = false := by
  have hsub : ∀ j < k, (run prog j s).pc < prog.length ∧ (run prog j s).halted = false :=
    fun j hj => hExit.1 j (lt_trans hj hk)
  rw [run_embedsAt_aux hEmb k s hsub]
  have h := hExit.1 k hk
  exact ⟨by dsimp; omega, h.2⟩

/-- Running a relocatable `ExitsAt` fragment after `State.clearWritten` preserves `ExitsAt` and
merges the original written sets via `∪`. -/
lemma ExitsAt.clearWritten_lift {prog : List Instr} {s : State} {t : ℕ} {s' : State}
    (hExit : ExitsAt prog s.clearWritten t s') :
    ExitsAt prog s t
      { s' with
        writtenR := s.writtenR ∪ s'.writtenR
        writtenI := s.writtenI ∪ s'.writtenI } := by
  rcases hExit with ⟨hlt, rfl, hpc, hhalted⟩
  refine ⟨?_, ?_, hpc, hhalted⟩
  · intro k hk
    have h := hlt k hk
    rw [run_clearWritten prog k s]
    exact h
  · exact run_clearWritten prog t s

/-- A single relocatable instruction exits in `1` step with explicit post-state `execInstr instr s`.
-/
lemma exitsAt_singleton {instr : Instr} (hRel : instr.IsRelocatable 1)
    {s : State} (hpc : s.pc = 0) (hh : s.halted = false)
    (hpc' : (execInstr instr s).pc = 1) :
    ExitsAt [instr] s 1 (execInstr instr s) := by
  have hh' : (execInstr instr s).halted = false := by
    cases instr <;> first | exact False.elim hRel | exact hh
  refine ⟨?_, ?_, hpc', hh'⟩
  · intro k hk
    obtain rfl : k = 0 := by omega
    simp [hpc, hh]
  · rw [run_succ, run_zero, step_of_getElem?_some (instr := instr) hh (by simp [hpc])]

end Relocatability

section Combinators

/-- Sequential composition `p₁ ; p₂` of relocatable program fragments. -/
@[expose] def seq (p₁ p₂ : List Instr) : List Instr :=
  progConcat p₁ p₂

/-- Definitional unfolding of `seq`. -/
lemma seq_def (p₁ p₂ : List Instr) : seq p₁ p₂ = progConcat p₁ p₂ := rfl

@[simp] lemma seq_length (p₁ p₂ : List Instr) : (seq p₁ p₂).length = p₁.length + p₂.length :=
  progConcat_length p₁ p₂

lemma isRelocatable_seq {p₁ p₂ : List Instr} (h₁ : IsRelocatable p₁) (h₂ : IsRelocatable p₂) :
    IsRelocatable (seq p₁ p₂) :=
  isRelocatable_progConcat h₁ h₂

/-- Structured conditional `if (imem cond = 0) then pThen else pElse`. -/
@[expose] def ifZero (cond : ℕ) (pThen pElse : List Instr) : List Instr :=
  [.jz cond (2 + pElse.length)] ++
    shiftTargets 1 pElse ++
    [.jmp (2 + pElse.length + pThen.length)] ++
    shiftTargets (2 + pElse.length) pThen

/-- Definitional unfolding of `ifZero`. -/
lemma ifZero_def (cond : ℕ) (pThen pElse : List Instr) :
    ifZero cond pThen pElse =
      [.jz cond (2 + pElse.length)] ++
        shiftTargets 1 pElse ++
        [.jmp (2 + pElse.length + pThen.length)] ++
        shiftTargets (2 + pElse.length) pThen := rfl

@[simp] lemma ifZero_length (cond : ℕ) (pThen pElse : List Instr) :
    (ifZero cond pThen pElse).length = 2 + pElse.length + pThen.length := by
  simp [ifZero]
  omega

/-- `ifZero` preserves relocatability. -/
theorem isRelocatable_ifZero (cond : ℕ) {pThen pElse : List Instr}
    (hThen : IsRelocatable pThen) (hElse : IsRelocatable pElse) :
    IsRelocatable (ifZero cond pThen pElse) := by
  intro instr hmem
  rw [ifZero_def] at hmem
  rw [ifZero_length]
  simp only [List.mem_append, List.mem_singleton, shiftTargets, List.mem_map] at hmem
  rcases hmem with ((rfl | ⟨x, hx, rfl⟩) | rfl) | ⟨x, hx, rfl⟩
  · simp [Instr.IsRelocatable]
  · exact (Instr.isRelocatable_shiftTarget (hElse x hx)).mono (by omega)
  · simp [Instr.IsRelocatable]
  · exact (Instr.isRelocatable_shiftTarget (hThen x hx)).mono (by omega)

/-- Structured loop `while (imem cond ≠ 0) do body`. -/
@[expose] def whileNZ (cond : ℕ) (body : List Instr) : List Instr :=
  [.jz cond (2 + body.length)] ++ shiftTargets 1 body ++ [.jmp 0]

/-- Definitional unfolding of `whileNZ`. -/
lemma whileNZ_def (cond : ℕ) (body : List Instr) :
    whileNZ cond body = [.jz cond (2 + body.length)] ++ shiftTargets 1 body ++ [.jmp 0] := rfl

@[simp] lemma whileNZ_length (cond : ℕ) (body : List Instr) :
    (whileNZ cond body).length = 2 + body.length := by
  simp [whileNZ]
  omega

/-- `whileNZ` preserves relocatability. -/
theorem isRelocatable_whileNZ (cond : ℕ) {body : List Instr} (hBody : IsRelocatable body) :
    IsRelocatable (whileNZ cond body) := by
  intro instr hmem
  rw [whileNZ_def] at hmem
  rw [whileNZ_length]
  simp only [List.mem_append, List.mem_singleton, shiftTargets, List.mem_map] at hmem
  rcases hmem with (rfl | ⟨x, hx, rfl⟩) | rfl
  · simp [Instr.IsRelocatable]
  · exact (Instr.isRelocatable_shiftTarget (hBody x hx)).mono (by omega)
  · simp [Instr.IsRelocatable]

lemma embedsAt_ifZero_else (cond : ℕ) (pThen pElse : List Instr) :
    EmbedsAt (ifZero cond pThen pElse) 1 pElse := by
  intro i hi
  rw [ifZero_def]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hi])]
  simp [shiftTargets, hi]

lemma embedsAt_ifZero_then (cond : ℕ) (pThen pElse : List Instr) :
    EmbedsAt (ifZero cond pThen pElse) (2 + pElse.length) pThen := by
  intro i hi
  rw [ifZero_def]
  have hlen : ([Instr.jz cond (2 + pElse.length)] ++ shiftTargets 1 pElse ++
      [Instr.jmp (2 + pElse.length + pThen.length)]).length = 2 + pElse.length := by
    simp; omega
  rw [List.getElem?_append_right (by omega)]
  have hsub : 2 + pElse.length + i -
      ([Instr.jz cond (2 + pElse.length)] ++ shiftTargets 1 pElse ++
        [Instr.jmp (2 + pElse.length + pThen.length)]).length = i := by
    omega
  rw [hsub]
  simp [shiftTargets, hi]

lemma embedsAt_whileNZ_body (cond : ℕ) (body : List Instr) :
    EmbedsAt (whileNZ cond body) 1 body := by
  intro i hi
  rw [whileNZ_def, List.append_assoc, List.getElem?_append_right (by simp)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hi])]
  simp [shiftTargets, hi]

private lemma run_add_lt {P : List Instr} {s : State} {t₁ t₂ : ℕ}
    (h₁ : ∀ k < t₁, (run P k s).pc < P.length ∧ (run P k s).halted = false)
    (h₂ : ∀ k < t₂, (run P k (run P t₁ s)).pc < P.length ∧
      (run P k (run P t₁ s)).halted = false)
    {k : ℕ} (hk : k < t₁ + t₂) :
    (run P k s).pc < P.length ∧ (run P k s).halted = false := by
  by_cases hlt : k < t₁
  · exact h₁ k hlt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [run_add]
    exact h₂ j (by omega)

/-- Compositional execution rule for `seq p₁ p₂`. -/
theorem seq_exitsAt {p₁ p₂ : List Instr} {s s₁ s₂ : State} {t₁ t₂ : ℕ}
    (hs : s.pc = 0)
    (h₁ : ExitsAt p₁ s t₁ s₁)
    (h₂ : ExitsAt p₂ { s₁ with pc := 0 } t₂ s₂) :
    ExitsAt (seq p₁ p₂) s (t₁ + t₂) { s₂ with pc := (seq p₁ p₂).length } := by
  have hEmb₁ : EmbedsAt (seq p₁ p₂) 0 p₁ := embedsAt_progConcat_left p₁ p₂
  have hEmb₂ : EmbedsAt (seq p₁ p₂) p₁.length p₂ := embedsAt_progConcat_right p₁ p₂
  have hs0 : { s with pc := 0 + s.pc } = s := by ext <;> simp [hs]
  have hrun₁ : run (seq p₁ p₂) t₁ s = { s₁ with pc := p₁.length } := by
    have hr := run_embedsAt_of_exitsAt hEmb₁ h₁
    rw [hs0] at hr
    simpa using hr
  have hs₁ : { { s₁ with pc := 0 } with pc := p₁.length + ({ s₁ with pc := 0 } : State).pc } =
      { s₁ with pc := p₁.length } := by
    ext <;> simp
  have hrun₂ : run (seq p₁ p₂) t₂ { s₁ with pc := p₁.length } =
      { s₂ with pc := (seq p₁ p₂).length } := by
    have hr := run_embedsAt_of_exitsAt hEmb₂ h₂
    rw [hs₁] at hr
    simpa [seq_length] using hr
  refine ⟨?_, ?_, rfl, h₂.2.2.2⟩
  · apply run_add_lt
    · intro k hk
      have hlt := run_embedsAt_lt hEmb₁ h₁ hk
      rw [hs0] at hlt
      exact ⟨by simp [seq_length]; omega, hlt.2⟩
    · intro k hk
      rw [hrun₁, ← hs₁]
      have hlt := run_embedsAt_lt hEmb₂ h₂ hk
      exact ⟨by rw [seq_length]; exact hlt.1, hlt.2⟩
  · rw [run_add, hrun₁, hrun₂]

private lemma run_step0_lt (P : List Instr) {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (hP : 0 < P.length) {k : ℕ} (hk : k < 1) :
    (run P k s).pc < P.length ∧ (run P k s).halted = false := by
  obtain rfl : k = 0 := by omega
  simpa [hs, hh] using hP

/-- Execution of `ifZero` on the `then` branch (`imem cond = 0`). -/
theorem ifZero_exitsAt_then {cond : ℕ} {pThen pElse : List Instr} {s s' : State} {t : ℕ}
    (hs : s.pc = 0) (hh : s.halted = false) (hcond : s.imem cond = 0)
    (hThen : ExitsAt pThen { s with steps := s.steps + 1 } t s') :
    ExitsAt (ifZero cond pThen pElse) s (1 + t)
      { s' with pc := (ifZero cond pThen pElse).length } := by
  let P := ifZero cond pThen pElse
  have hEmb := embedsAt_ifZero_then cond pThen pElse
  have h0_get : P[s.pc]? = some (.jz cond (2 + pElse.length)) := by
    simp [P, ifZero, hs]
  have hstep0 : step P s = { { s with steps := s.steps + 1 } with pc := 2 + pElse.length } := by
    rw [step_of_getElem?_some hh h0_get]
    simp [hcond]
  have hs₁ : { { s with steps := s.steps + 1 } with
      pc := (2 + pElse.length) + ({ s with steps := s.steps + 1 } : State).pc } =
      { { s with steps := s.steps + 1 } with pc := 2 + pElse.length } := by
    ext <;> simp [hs]
  have hrunThen := run_embedsAt_of_exitsAt hEmb hThen
  rw [hs₁] at hrunThen
  refine ⟨?_, ?_, rfl, hThen.2.2.2⟩
  · apply run_add_lt
    · intro k hk
      exact run_step0_lt P hs hh (by simp [P]) hk
    · intro k hk
      rw [run_succ, run_zero]
      change (run P k (step P s)).pc < P.length ∧ (run P k (step P s)).halted = false
      rw [hstep0, ← hs₁]
      have hlt := run_embedsAt_lt hEmb hThen hk
      exact ⟨by rw [ifZero_length]; exact hlt.1, hlt.2⟩
  · rw [run_add, run_succ, run_zero]
    change run P t (step P s) = { s' with pc := P.length }
    rw [hstep0, hrunThen, ifZero_length]

/-- Execution of `ifZero` on the `else` branch (`imem cond ≠ 0`). -/
theorem ifZero_exitsAt_else {cond : ℕ} {pThen pElse : List Instr} {s s' : State} {t : ℕ}
    (hs : s.pc = 0) (hh : s.halted = false) (hcond : s.imem cond ≠ 0)
    (hElse : ExitsAt pElse { s with pc := 0, steps := s.steps + 1 } t s') :
    ExitsAt (ifZero cond pThen pElse) s (1 + t + 1)
      { s' with pc := (ifZero cond pThen pElse).length, steps := s'.steps + 1 } := by
  let P := ifZero cond pThen pElse
  have hEmb := embedsAt_ifZero_else cond pThen pElse
  have h0_get : P[s.pc]? = some (.jz cond (2 + pElse.length)) := by
    simp [P, ifZero, hs]
  have hstep0 : step P s = { { s with pc := 0, steps := s.steps + 1 } with pc := 1 } := by
    rw [step_of_getElem?_some hh h0_get]
    simp [hs, hcond]
  have hs₁ : { { s with pc := 0, steps := s.steps + 1 } with
      pc := 1 + ({ s with pc := 0, steps := s.steps + 1 } : State).pc } =
      { { s with pc := 0, steps := s.steps + 1 } with pc := 1 } := by
    ext <;> simp
  have hrunElse := run_embedsAt_of_exitsAt hEmb hElse
  rw [hs₁] at hrunElse
  have hjmp_get : P[1 + pElse.length]? = some (.jmp (2 + pElse.length + pThen.length)) := by
    dsimp [P]; rw [ifZero_def]
    have hlen : ([Instr.jz cond (2 + pElse.length)] ++ shiftTargets 1 pElse).length =
        1 + pElse.length := by
      simp; omega
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    have hsub : 1 + pElse.length -
        ([Instr.jz cond (2 + pElse.length)] ++ shiftTargets 1 pElse).length = 0 := by omega
    rw [hsub]
    simp
  have hstepEnd :
      step P { s' with pc := 1 + pElse.length } =
        { s' with pc := P.length, steps := s'.steps + 1 } := by
    rw [step_of_getElem?_some (s := { s' with pc := 1 + pElse.length }) hElse.2.2.2 hjmp_get]
    simp [P]
  refine ⟨?_, ?_, rfl, hElse.2.2.2⟩
  · apply run_add_lt
    · apply run_add_lt
      · intro k hk
        exact run_step0_lt P hs hh (by simp [P]) hk
      · intro k hk
        rw [run_succ, run_zero]
        change (run P k (step P s)).pc < P.length ∧ (run P k (step P s)).halted = false
        rw [hstep0, ← hs₁]
        have hlt := run_embedsAt_lt hEmb hElse hk
        exact ⟨by rw [ifZero_length]; exact lt_of_lt_of_le hlt.1 (by omega), hlt.2⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [run_zero, run_add, run_succ, run_zero]
      change (run P t (step P s)).pc < P.length ∧ (run P t (step P s)).halted = false
      rw [hstep0, hrunElse]
      dsimp only
      exact ⟨by rw [ifZero_length]; omega, hElse.2.2.2⟩
  · rw [run_add, run_add, run_succ, run_zero, run_succ, run_zero]
    change step P (run P t (step P s)) =
      { s' with pc := P.length, steps := s'.steps + 1 }
    rw [hstep0, hrunElse, hstepEnd]

/-- Unified branching rule for `ifZero`. -/
theorem ifZero_exitsAt {cond : ℕ} {pThen pElse : List Instr} {s sThen sElse : State}
    {tThen tElse : ℕ}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hThen : s.imem cond = 0 → ExitsAt pThen { s with steps := s.steps + 1 } tThen sThen)
    (hElse : s.imem cond ≠ 0 →
      ExitsAt pElse { s with pc := 0, steps := s.steps + 1 } tElse sElse) :
    ∃ t s',
      ExitsAt (ifZero cond pThen pElse) s t s' ∧
      (s.imem cond = 0 →
        t = 1 + tThen ∧ s' = { sThen with pc := (ifZero cond pThen pElse).length }) ∧
      (s.imem cond ≠ 0 →
        t = 1 + tElse + 1 ∧
        s' = { sElse with pc := (ifZero cond pThen pElse).length, steps := sElse.steps + 1 }) := by
  by_cases hcond : s.imem cond = 0
  · refine ⟨1 + tThen, { sThen with pc := (ifZero cond pThen pElse).length },
      ifZero_exitsAt_then hs hh hcond (hThen hcond), fun _ => ⟨rfl, rfl⟩,
      fun hc => absurd hcond hc⟩
  · refine ⟨1 + tElse + 1,
      { sElse with pc := (ifZero cond pThen pElse).length, steps := sElse.steps + 1 },
      ifZero_exitsAt_else hs hh hcond (hElse hcond), fun hc => absurd hc hcond,
      fun _ => ⟨rfl, rfl⟩⟩

private lemma whileNZ_exit_step (cond : ℕ) (body : List Instr) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false) (hcond : s.imem cond = 0) :
    ExitsAt (whileNZ cond body) s 1
      { s with pc := (whileNZ cond body).length, steps := s.steps + 1 } := by
  let P := whileNZ cond body
  have h0_get : P[s.pc]? = some (.jz cond (2 + body.length)) := by
    simp [P, whileNZ, hs]
  have hstep0 : step P s = { s with pc := P.length, steps := s.steps + 1 } := by
    rw [step_of_getElem?_some hh h0_get]
    simp [hcond, P]
  refine ⟨?_, ?_, rfl, hh⟩
  · intro k hk
    exact run_step0_lt P hs hh (by simp [P]) hk
  · rw [run_succ, run_zero]
    exact hstep0

private lemma whileNZ_iter_exitsAt (cond : ℕ) (body : List Instr) {s s' : State} {tBody : ℕ}
    (hs : s.pc = 0) (hh : s.halted = false) (hcond : s.imem cond ≠ 0)
    (hBody : ExitsAt body { s with pc := 0, steps := s.steps + 1 } tBody s') :
    (∀ k < 1 + tBody + 1,
      (run (whileNZ cond body) k s).pc < (whileNZ cond body).length ∧
      (run (whileNZ cond body) k s).halted = false) ∧
    run (whileNZ cond body) (1 + tBody + 1) s =
      { s' with pc := 0, steps := s'.steps + 1 } := by
  let P := whileNZ cond body
  have hEmb := embedsAt_whileNZ_body cond body
  have h0_get : P[s.pc]? = some (.jz cond (2 + body.length)) := by
    simp [P, whileNZ, hs]
  have hstep0 : step P s = { { s with pc := 0, steps := s.steps + 1 } with pc := 1 } := by
    rw [step_of_getElem?_some hh h0_get]
    simp [hs, hcond]
  have hs₁ : { { s with pc := 0, steps := s.steps + 1 } with
      pc := 1 + ({ s with pc := 0, steps := s.steps + 1 } : State).pc } =
      { { s with pc := 0, steps := s.steps + 1 } with pc := 1 } := by
    ext <;> simp
  have hrunBody := run_embedsAt_of_exitsAt hEmb hBody
  rw [hs₁] at hrunBody
  have hjmp_get : P[1 + body.length]? = some (.jmp 0) := by
    dsimp [P]; rw [whileNZ_def]
    have hlen : ([Instr.jz cond (2 + body.length)] ++ shiftTargets 1 body).length =
        1 + body.length := by
      simp; omega
    rw [List.getElem?_append_right (by omega)]
    have hsub : 1 + body.length -
        ([Instr.jz cond (2 + body.length)] ++ shiftTargets 1 body).length = 0 := by omega
    rw [hsub]
    simp
  have hstepEnd :
      step P { s' with pc := 1 + body.length } = { s' with pc := 0, steps := s'.steps + 1 } := by
    rw [step_of_getElem?_some (s := { s' with pc := 1 + body.length }) hBody.2.2.2 hjmp_get]
    simp
  constructor
  · apply run_add_lt
    · apply run_add_lt
      · intro k hk
        exact run_step0_lt P hs hh (by simp [P]) hk
      · intro k hk
        rw [run_succ, run_zero]
        change (run P k (step P s)).pc < P.length ∧ (run P k (step P s)).halted = false
        rw [hstep0, ← hs₁]
        have hlt := run_embedsAt_lt hEmb hBody hk
        exact ⟨by rw [whileNZ_length]; exact lt_of_lt_of_le hlt.1 (by omega), hlt.2⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [run_zero, run_add, run_succ, run_zero]
      change (run P tBody (step P s)).pc < P.length ∧ (run P tBody (step P s)).halted = false
      rw [hstep0, hrunBody]
      dsimp only
      exact ⟨by rw [whileNZ_length]; omega, hBody.2.2.2⟩
  · rw [run_add, run_add, run_succ, run_zero, run_succ, run_zero]
    change step P (run P tBody (step P s)) =
      { s' with pc := 0, steps := s'.steps + 1 }
    rw [hstep0, hrunBody, hstepEnd]

/-- Potential-based termination and invariant theorem for `whileNZ`: if each non-zero iteration of
`body` preserves `Inv`, writes at most within `W_R` and `W_I`, and consumes at least `tBody + 2`
units of a nonnegative potential `pot`, then `whileNZ cond body` exits in at most `pot + 1` steps
with `imem cond = 0` and `Inv` preserved. -/
theorem whileNZ_exitsAt_of_potential (cond : ℕ) (body : List Instr)
    (Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop)
    (pot : (ℕ → ℝ) → (ℕ → ℤ) → ℕ)
    (W_R W_I : Finset ℕ)
    (hStep : ∀ s : State, s.pc = 0 → s.halted = false → Inv s.rmem s.imem → s.imem cond ≠ 0 →
      ∃ tBody s',
        ExitsAt body { s with pc := 0, steps := s.steps + 1 } tBody s' ∧
        Inv s'.rmem s'.imem ∧
        tBody + 2 + pot s'.rmem s'.imem ≤ pot s.rmem s.imem ∧
        s'.writtenR ⊆ s.writtenR ∪ W_R ∧
        s'.writtenI ⊆ s.writtenI ∪ W_I)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false) (hInv : Inv s.rmem s.imem) :
    ∃ t s',
      ExitsAt (whileNZ cond body) s t s' ∧
      t ≤ pot s.rmem s.imem + 1 ∧
      Inv s'.rmem s'.imem ∧
      s'.imem cond = 0 ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  suffices h : ∀ N (s : State), pot s.rmem s.imem ≤ N → s.pc = 0 → s.halted = false →
      Inv s.rmem s.imem →
      ∃ t s',
        ExitsAt (whileNZ cond body) s t s' ∧
        t ≤ pot s.rmem s.imem + 1 ∧
        Inv s'.rmem s'.imem ∧
        s'.imem cond = 0 ∧
        s'.writtenR ⊆ s.writtenR ∪ W_R ∧
        s'.writtenI ⊆ s.writtenI ∪ W_I from
    h (pot s.rmem s.imem) s le_rfl hs hh hInv
  intro N
  induction N with
  | zero =>
    intro s hpot hspc hsh hInvS
    by_cases hcond : s.imem cond = 0
    · refine ⟨1, { s with pc := (whileNZ cond body).length, steps := s.steps + 1 },
        whileNZ_exit_step cond body hspc hsh hcond, by omega, hInvS, hcond,
        Finset.subset_union_left, Finset.subset_union_left⟩
    · exfalso
      obtain ⟨tBody, s', _, _, hdec, _, _⟩ := hStep s hspc hsh hInvS hcond
      omega
  | succ N ih =>
    intro s hpot hspc hsh hInvS
    by_cases hcond : s.imem cond = 0
    · refine ⟨1, { s with pc := (whileNZ cond body).length, steps := s.steps + 1 },
        whileNZ_exit_step cond body hspc hsh hcond, by omega, hInvS, hcond,
        Finset.subset_union_left, Finset.subset_union_left⟩
    · obtain ⟨tBody, s', hBody, hInv', hdec, hWR, hWI⟩ := hStep s hspc hsh hInvS hcond
      have hiter := whileNZ_iter_exitsAt cond body hspc hsh hcond hBody
      let s_next : State := { s' with pc := 0, steps := s'.steps + 1 }
      have hpot_next : pot s_next.rmem s_next.imem ≤ N := by
        dsimp [s_next]
        omega
      obtain ⟨t_rest, s_final, hExit_rest, ht_rest, hInv_final, hcond_final, hWR_rest, hWI_rest⟩ :=
        ih s_next hpot_next rfl hBody.2.2.2 hInv'
      refine ⟨(1 + tBody + 1) + t_rest, s_final, ⟨?_, ?_, hExit_rest.2.2.1, hExit_rest.2.2.2⟩,
        by dsimp [s_next] at ht_rest; omega, hInv_final, hcond_final, ?_, ?_⟩
      · apply run_add_lt hiter.1
        rw [hiter.2]
        exact hExit_rest.1
      · rw [run_add, hiter.2, hExit_rest.2.1]
      · exact hWR_rest.trans (Finset.union_subset hWR Finset.subset_union_right)
      · exact hWI_rest.trans (Finset.union_subset hWI Finset.subset_union_right)

/-- Variant-based termination and invariant theorem for `whileNZ`: if each non-zero iteration of
`body` runs in at most `stepBound` steps, preserves `Inv`, writes within `W_R` and `W_I`, and
strictly decreases `variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ`, then `whileNZ cond body` exits in at most
`variant s.rmem s.imem * (stepBound + 2) + 1` steps. -/
theorem whileNZ_exitsAt_of_variant (cond : ℕ) (body : List Instr)
    (Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop)
    (variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ)
    (stepBound : ℕ)
    (W_R W_I : Finset ℕ)
    (hStep : ∀ s : State, s.pc = 0 → s.halted = false → Inv s.rmem s.imem → s.imem cond ≠ 0 →
      ∃ tBody s',
        ExitsAt body { s with pc := 0, steps := s.steps + 1 } tBody s' ∧
        tBody ≤ stepBound ∧
        Inv s'.rmem s'.imem ∧
        variant s'.rmem s'.imem < variant s.rmem s.imem ∧
        s'.writtenR ⊆ s.writtenR ∪ W_R ∧
        s'.writtenI ⊆ s.writtenI ∪ W_I)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false) (hInv : Inv s.rmem s.imem) :
    ∃ t s',
      ExitsAt (whileNZ cond body) s t s' ∧
      t ≤ variant s.rmem s.imem * (stepBound + 2) + 1 ∧
      Inv s'.rmem s'.imem ∧
      s'.imem cond = 0 ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  let pot : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun r i => variant r i * (stepBound + 2)
  refine whileNZ_exitsAt_of_potential cond body Inv pot W_R W_I ?_ hs hh hInv
  intro s hspc hsh hInvS hcond
  obtain ⟨tBody, s', hBody, ht, hInv', hlt, hWR, hWI⟩ := hStep s hspc hsh hInvS hcond
  refine ⟨tBody, s', hBody, hInv', ?_, hWR, hWI⟩
  have hv : variant s'.rmem s'.imem + 1 ≤ variant s.rmem s.imem := hlt
  have hmul : (variant s'.rmem s'.imem + 1) * (stepBound + 2) ≤ pot s.rmem s.imem :=
    Nat.mul_le_mul_right (stepBound + 2) hv
  dsimp [pot] at hmul ⊢
  linarith

/-- Predicate asserting that a program fragment contains no `halt`, `jmp`, or `jz` instructions. -/
@[expose] def IsStraightLine : List Instr → Prop
  | [] => True
  | .halt :: _ => False
  | .jmp _ :: _ => False
  | .jz _ _ :: _ => False
  | _ :: rest => IsStraightLine rest

/-- Sequential state transformer executing a list of instructions without control-flow jumps. -/
@[expose] noncomputable def execList : List Instr → State → State
  | [], s => s
  | instr :: rest, s => execList rest (execInstr instr s)

@[simp] lemma execList_nil (s : State) : execList [] s = s := rfl
@[simp] lemma execList_cons (instr : Instr) (rest : List Instr) (s : State) :
    execList (instr :: rest) s = execList rest (execInstr instr s) := rfl

lemma isStraightLine_execInstr_pc {instr : Instr} (h : IsStraightLine [instr]) (s : State) :
    (execInstr instr s).pc = s.pc + 1 ∧ (execInstr instr s).halted = s.halted := by
  cases instr <;> first | exact False.elim h | exact ⟨rfl, rfl⟩

lemma shiftTargets_of_isStraightLine {prog : List Instr} (offset : ℕ) (h : IsStraightLine prog) :
    shiftTargets offset prog = prog := by
  induction prog with
  | nil => rfl
  | cons instr rest ih =>
    have hi : instr.shiftTarget offset = instr := by
      cases instr <;> first | exact False.elim h | rfl
    have hrest : IsStraightLine rest := by
      cases instr <;> first | exact False.elim h | exact h
    exact Eq.trans (by simp [shiftTargets, hi]) (congrArg (instr :: ·) (ih hrest))

lemma isRelocatable_of_isStraightLine {prog : List Instr} (h : IsStraightLine prog) :
    IsRelocatable prog := by
  induction prog with
  | nil => intro x hx; simp at hx
  | cons instr rest ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    have hrest : IsStraightLine rest := by
      cases instr <;> first | exact False.elim h | exact h
    rcases hx with rfl | hx
    · have hi : x.IsRelocatable 1 := by
        cases x <;> first | exact False.elim h | simp [Instr.IsRelocatable]
      exact hi.mono (by simp)
    · exact (ih hrest x hx).mono (by simp)

private lemma run_of_isStraightLine_aux {P prog : List Instr}
    (hSL : IsStraightLine prog) (s : State) (hh : s.halted = false)
    (hEmb : ∀ i < prog.length, P[s.pc + i]? = prog[i]?) :
    (∀ k < prog.length, (run P k s).pc < s.pc + prog.length ∧ (run P k s).halted = false) ∧
    run P prog.length s = execList prog s ∧
    (execList prog s).pc = s.pc + prog.length ∧
    (execList prog s).halted = false := by
  induction prog generalizing s with
  | nil =>
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), rfl, rfl, hh⟩
  | cons instr rest ih =>
    have hiSL : IsStraightLine [instr] := by
      cases instr <;> first | exact False.elim hSL | trivial
    have hrestSL : IsStraightLine rest := by
      cases instr <;> first | exact False.elim hSL | exact hSL
    have hstep0_get : P[s.pc]? = some instr := by
      simpa using hEmb 0 (by simp)
    have hstep0 : step P s = execInstr instr s :=
      step_of_getElem?_some hh hstep0_get
    obtain ⟨hpc1, hh1⟩ := isStraightLine_execInstr_pc hiSL s
    have hh1' : (execInstr instr s).halted = false := hh1.trans hh
    have hEmb_rest : ∀ i < rest.length, P[(execInstr instr s).pc + i]? = rest[i]? := by
      intro i hi
      have hidx : (execInstr instr s).pc + i = s.pc + (i + 1) := by omega
      rw [hidx]
      exact hEmb (i + 1) (by simp; omega)
    obtain ⟨ih_lt, ih_run, ih_pc, ih_hh⟩ := ih hrestSL (execInstr instr s) hh1' hEmb_rest
    refine ⟨?_, ?_, ?_, ih_hh⟩
    · intro k hk
      cases k with
      | zero => simp [hh]
      | succ k =>
        rw [run_succ, hstep0]
        have h := ih_lt k (by simp at hk; omega)
        rw [hpc1] at h
        exact ⟨by simp; omega, h.2⟩
    · have hlen1 : (instr :: rest).length = rest.length + 1 := rfl
      rw [hlen1, run_succ, hstep0]
      exact ih_run
    · simp only [execList_cons, ih_pc, hpc1, List.length_cons]
      omega

/-- Any straight-line fragment `prog` starting at `s.pc = 0`, `s.halted = false` exits cleanly in
`prog.length` steps at state `execList prog s`. -/
theorem exitsAt_of_isStraightLine {prog : List Instr} (hSL : IsStraightLine prog)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ExitsAt prog s prog.length (execList prog s) := by
  have hEmb : ∀ i < prog.length, prog[s.pc + i]? = prog[i]? := by
    intro i _; simp [hs]
  obtain ⟨hlt, hrun, hpc, hhh⟩ := run_of_isStraightLine_aux hSL s hh hEmb
  rw [hs, Nat.zero_add] at hlt hpc
  exact ⟨hlt, hrun, hpc, hhh⟩

end Combinators

section PrefixSum

/-- Initialization fragment for `prefixSumProg`. -/
@[expose] def prefixSumInit : List Instr :=
  [.rConst 0 0, .iConst 3 0, .iConst 7 1, .iLt 6 3 0]

/-- Loop body fragment for `prefixSumProg`. -/
@[expose] def prefixSumBody : List Instr :=
  [.iAdd 4 1 3, .rLoad 1 4, .rAdd 0 0 1, .iAdd 5 2 3, .rStore 5 0, .iAdd 3 3 7, .iLt 6 3 0]

/-- Fixed zero-parameter Real RAM program computing prefix sums of
`rmem[arrBase .. arrBase + n - 1]` into `rmem[outBase .. outBase + n - 1]`, reading
`(n, arrBase, outBase)` from integer registers `0..2` and using integer scratch registers `3..7`
and real scratch registers `0..1`. -/
@[expose] noncomputable def prefixSumProg : List Instr :=
  seq (seq prefixSumInit (whileNZ 6 prefixSumBody)) [.halt]

/-- Definitional unfolding of `prefixSumProg`. -/
lemma prefixSumProg_def :
    prefixSumProg = seq (seq prefixSumInit (whileNZ 6 prefixSumBody)) [.halt] := rfl

private lemma prefixSumInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s',
      ExitsAt prefixSumInit s 4 s' ∧
      s'.rmem 0 = 0 ∧
      (∀ addr ≥ 1, s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧
      s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = 0 ∧
      s'.imem 6 = (if (0 : ℤ) < s.imem 0 then 1 else 0) ∧
      s'.imem 7 = 1 ∧
      s'.writtenR ⊆ insert 0 s.writtenR ∧
      s'.writtenI ⊆ s.writtenI ∪ {3, 6, 7} := by
  have hSL : IsStraightLine prefixSumInit := by simp [prefixSumInit, IsStraightLine]
  refine ⟨execList prefixSumInit s, exitsAt_of_isStraightLine hSL hs hh, ?_⟩
  refine ⟨by simp [prefixSumInit], fun addr haddr => by
    have hne : addr ≠ 0 := by omega
    simp [prefixSumInit, hne],
    by simp [prefixSumInit], by simp [prefixSumInit], by simp [prefixSumInit],
    by simp [prefixSumInit], by simp [prefixSumInit], by simp [prefixSumInit],
    by simp [prefixSumInit], ?_⟩
  intro x hx
  simp only [prefixSumInit, execList, execInstr_rConst, execInstr_iConst, execInstr_iLt,
    State.writeI_writtenI, State.writeR_writtenI,
    Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
  tauto

private lemma prefixSumBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    let arrAddr := (s.imem 1 + s.imem 3).natAbs
    let dstAddr := (s.imem 2 + s.imem 3).natAbs
    let newAcc := s.rmem 0 + s.rmem arrAddr
    ∃ s',
      ExitsAt prefixSumBody s 7 s' ∧
      s'.rmem 0 = newAcc ∧
      (∀ addr, addr ≠ 0 → addr ≠ 1 → addr ≠ dstAddr → s'.rmem addr = s.rmem addr) ∧
      s'.rmem dstAddr = newAcc ∧
      s'.imem 0 = s.imem 0 ∧
      s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = s.imem 3 + s.imem 7 ∧
      s'.imem 6 = (if s.imem 3 + s.imem 7 < s.imem 0 then 1 else 0) ∧
      s'.imem 7 = s.imem 7 ∧
      s'.writtenR ⊆ s.writtenR ∪ {0, 1, dstAddr} ∧
      s'.writtenI ⊆ s.writtenI ∪ {3, 4, 5, 6} := by
  have hSL : IsStraightLine prefixSumBody := by simp [prefixSumBody, IsStraightLine]
  refine ⟨execList prefixSumBody s, exitsAt_of_isStraightLine hSL hs hh, ?_⟩
  have hacc : (execList prefixSumBody s).rmem 0 =
      s.rmem 0 + s.rmem (s.imem 1 + s.imem 3).natAbs := by
    by_cases hd : (s.imem 2 + s.imem 3).natAbs = 0
    · simp [prefixSumBody, hd]
    · simp [prefixSumBody, Ne.symm hd]
  refine ⟨hacc, fun addr h0 h1 hdst => by simp [prefixSumBody, h0, h1, hdst],
    by simp [prefixSumBody], by simp [prefixSumBody], by simp [prefixSumBody],
    by simp [prefixSumBody], by simp [prefixSumBody], by simp [prefixSumBody],
    by simp [prefixSumBody], ?_, ?_⟩
  · intro x hx
    simp only [prefixSumBody, execList, execInstr_iAdd, execInstr_rLoad, execInstr_rAdd,
      execInstr_rStore, execInstr_iLt, State.writeI_writtenR, State.writeR_writtenR,
      State.writeR_imem, State.writeI_imem, Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · intro x hx
    simp only [prefixSumBody, execList, execInstr_iAdd, execInstr_rLoad, execInstr_rAdd,
      execInstr_rStore, execInstr_iLt, State.writeI_writtenI, State.writeR_writtenI,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

/-- Correctness, $O(n)$ step bound (`≤ 9 * n + 6`), and $O(1)$ auxiliary space bound for
`prefixSumProg`: given `n = imem 0`, `arrBase = imem 1`, `outBase = imem 2` with `2 ≤ arrBase`,
`2 ≤ outBase`, and either in-place (`outBase = arrBase`) or disjoint
(`outBase + n ≤ arrBase ∨ arrBase + n ≤ outBase`) arrays, `prefixSumProg` halts within `9 * n + 6`
steps, stores $\sum_{u \le j} \mathrm{rmem}_0(\mathrm{arrBase} + u)$ at `rmem (outBase + j)` for
all $j < n$, writes at most $7$ auxiliary registers outside `[outBase, outBase + n)`, and leaves all
unrelated memory untouched. -/
theorem prefixSumProg_correct (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) (n arrBase outBase : ℕ)
    (hn : i0 0 = n) (harr : i0 1 = arrBase) (hout : i0 2 = outBase)
    (harr2 : 2 ≤ arrBase) (hout2 : 2 ≤ outBase)
    (hsep : outBase = arrBase ∨ outBase + n ≤ arrBase ∨ arrBase + n ≤ outBase) :
    let sf := run prefixSumProg (9 * n + 6) (State.init r0 i0)
    sf.halted = true ∧
    sf.steps ≤ 9 * n + 6 ∧
    (∀ j < n, sf.rmem (outBase + j) = ∑ u ∈ Finset.range (j + 1), r0 (arrBase + u)) ∧
    sf.writtenR ⊆ {0, 1} ∪ Finset.Ico outBase (outBase + n) ∧
    sf.writtenI ⊆ {3, 4, 5, 6, 7} ∧
    (sf.writtenR \ Finset.Ico outBase (outBase + n)).card + sf.writtenI.card ≤ 7 ∧
    sf.spaceUsed ≤ n + 7 ∧
    (∀ addr ∉ ({0, 1} : Finset ℕ) ∪ Finset.Ico outBase (outBase + n), sf.rmem addr = r0 addr) ∧
    (∀ addr ∉ ({3, 4, 5, 6, 7} : Finset ℕ), sf.imem addr = i0 addr) := by
  set s0 := State.init r0 i0
  obtain ⟨s1, hExit1, hs1_acc, hs1_rmem, hs1_i0, hs1_i1, hs1_i2, hs1_i3, hs1_i6, hs1_i7,
    hs1_wR, hs1_wI⟩ := prefixSumInit_exitsAt (s := s0) rfl rfl
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im =>
    im 0 = n ∧ im 1 = arrBase ∧ im 2 = outBase ∧ im 7 = 1 ∧
    (∃ k ≤ n,
      im 3 = k ∧
      im 6 = (if k < n then 1 else 0) ∧
      rm 0 = ∑ u ∈ Finset.range k, r0 (arrBase + u) ∧
      (∀ j < k, rm (outBase + j) = ∑ u ∈ Finset.range (j + 1), r0 (arrBase + u)) ∧
      (∀ j, k ≤ j → j < n → rm (arrBase + j) = r0 (arrBase + j)))
  let pot : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im => 9 * (n - im 3 |>.natAbs)
  let W_R : Finset ℕ := {0, 1} ∪ Finset.Ico outBase (outBase + n)
  let W_I : Finset ℕ := {3, 4, 5, 6, 7}
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨by simpa [s0] using hs1_i0.trans hn, by simpa [s0] using hs1_i1.trans harr,
      by simpa [s0] using hs1_i2.trans hout, hs1_i7, 0, Nat.zero_le n, hs1_i3, ?_, ?_, ?_, ?_⟩
    · rw [hs1_i6]
      change (if (0 : ℤ) < i0 0 then (1 : ℤ) else 0) = if 0 < n then 1 else 0
      rw [hn]
      split_ifs with h1 h2 h2 <;> try rfl
      · exfalso; exact h2 (Int.ofNat_lt.mp h1)
      · exfalso; exact h1 (Int.ofNat_lt.mpr h2)
    · simp [hs1_acc]
    · intro j hj; omega
    · intro j _ _hjn
      have hge1 : arrBase + j ≥ 1 := by omega
      exact hs1_rmem (arrBase + j) hge1
  have hLoop : ∃ t2 s2,
      ExitsAt (whileNZ 6 prefixSumBody) { s1 with pc := 0 } t2 s2 ∧
      t2 ≤ pot s1.rmem s1.imem + 1 ∧
      Inv s2.rmem s2.imem ∧
      s2.imem 6 = 0 ∧
      s2.writtenR ⊆ s1.writtenR ∪ W_R ∧
      s2.writtenI ⊆ s1.writtenI ∪ W_I := by
    apply whileNZ_exitsAt_of_potential 6 prefixSumBody Inv pot W_R W_I _
      (s := { s1 with pc := 0 }) rfl hExit1.2.2.2 hInv1
    intro s _ hsh hInvS hcond
    rcases hInvS with ⟨hi0, hi1, hi2, hi7, k, _hkn, hi3, hi6, hacc, hout_pref, harr_tail⟩
    have hkn_lt : k < n := by
      by_contra hge
      rw [show (if k < n then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr fun h => absurd h hge]
        at hi6
      exact hcond hi6
    obtain ⟨s', hBody, hs'_acc, hs'_rmem, hs'_dst, hs'_i0, hs'_i1, hs'_i2, hs'_i3, hs'_i6, hs'_i7,
      hs'_wR, hs'_wI⟩ :=
      prefixSumBody_exitsAt (s := { s with pc := 0, steps := s.steps + 1 }) rfl hsh
    dsimp only at hs'_acc hs'_rmem hs'_dst hs'_i0 hs'_i1 hs'_i2 hs'_i3 hs'_i6 hs'_i7 hs'_wR hs'_wI
    have harrAddr : (s.imem 1 + s.imem 3).natAbs = arrBase + k := by
      rw [hi1, hi3]; exact Int.natAbs_natCast (arrBase + k)
    have hdstAddr : (s.imem 2 + s.imem 3).natAbs = outBase + k := by
      rw [hi2, hi3]; exact Int.natAbs_natCast (outBase + k)
    rw [harrAddr] at hs'_acc hs'_dst
    rw [hdstAddr] at hs'_rmem hs'_dst hs'_wR
    refine ⟨7, s', hBody, ⟨?_, ?_, ?_, ?_, k + 1, hkn_lt, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hs'_i0, hi0]
    · rw [hs'_i1, hi1]
    · rw [hs'_i2, hi2]
    · rw [hs'_i7, hi7]
    · rw [hs'_i3, hi3, hi7]; norm_cast
    · rw [hs'_i6, hi3, hi7, hi0]
      split_ifs with h1 h2 h2 <;> try rfl
      · exfalso; exact h2 (by omega)
      · exfalso; exact h1 (by omega)
    · rw [hs'_acc, hacc, harr_tail k (le_refl k) hkn_lt, Finset.sum_range_succ]
    · intro j hj
      by_cases hjk : j = k
      · rw [hjk, hs'_dst, hacc, harr_tail k (le_refl k) hkn_lt, Finset.sum_range_succ]
      · have hjlt : j < k := by omega
        have hne : outBase + j ≠ outBase + k := by omega
        have hne0 : outBase + j ≠ 0 := by omega
        have hne1 : outBase + j ≠ 1 := by omega
        rw [hs'_rmem (outBase + j) hne0 hne1 hne]
        exact hout_pref j hjlt
    · intro j hkj hjn
      have hne0 : arrBase + j ≠ 0 := by omega
      have hne1 : arrBase + j ≠ 1 := by omega
      have hne_dst : arrBase + j ≠ outBase + k := by rcases hsep with rfl | h | h <;> omega
      rw [hs'_rmem (arrBase + j) hne0 hne1 hne_dst]
      exact harr_tail j (by omega) hjn
    · dsimp [pot]
      rw [hs'_i3, hi3, hi7]
      have hsub1 : ((n : ℤ) - (k + 1 : ℤ)).natAbs = n - (k + 1) := by omega
      have hsub0 : ((n : ℤ) - (k : ℤ)).natAbs = n - k := by omega
      have hcast : (↑k + (1 : ℤ)) = (k + 1 : ℤ) := by omega
      rw [hcast, hsub1, hsub0]
      omega
    · intro x hx
      have hx' := hs'_wR hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with hx_s | (rfl | rfl | rfl)
      · exact Finset.mem_union_left _ hx_s
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        simp [Finset.mem_Ico]; omega
    · intro x hx
      have hx' := hs'_wI hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with hx_s | (rfl | rfl | rfl | rfl)
      · exact Finset.mem_union_left _ hx_s
      · exact Finset.mem_union_right _ (by simp [W_I])
      · exact Finset.mem_union_right _ (by simp [W_I])
      · exact Finset.mem_union_right _ (by simp [W_I])
      · exact Finset.mem_union_right _ (by simp [W_I])
  obtain ⟨t2, s2, hExit2, ht2_le, hInv2, hcond2, hs2_wR, hs2_wI⟩ := hLoop
  rcases hInv2 with ⟨_, _, _, _, k2, hk2n, _, hk2_cond, _, hk2_pref, _⟩
  have hk2_eq : k2 = n := by
    by_contra hne
    have hlt : k2 < n := by omega
    rw [show (if k2 < n then (1 : ℤ) else 0) = 1 from ite_eq_left_iff.mpr fun h => absurd hlt h]
      at hk2_cond
    omega
  have hpot1 : pot s1.rmem s1.imem = 9 * n := by
    dsimp [pot]; rw [hs1_i3]; simp
  have _ht2_bound : t2 ≤ 9 * n + 1 := by omega
  let core := seq prefixSumInit (whileNZ 6 prefixSumBody)
  let sc : State := { s2 with pc := core.length }
  have hExitCore : ExitsAt core s0 (4 + t2) sc := seq_exitsAt rfl hExit1 hExit2
  have hEmbCore : EmbedsAt prefixSumProg 0 core := by
    rw [prefixSumProg_def, seq_def]; exact embedsAt_progConcat_left core [.halt]
  have hEmbHalt : EmbedsAt prefixSumProg core.length [.halt] := by
    rw [prefixSumProg_def, seq_def]; exact embedsAt_progConcat_right core [.halt]
  have hrun_core : run prefixSumProg (4 + t2) s0 = sc := by
    have hs0_pc : ({ s0 with pc := 0 + s0.pc } : State) = s0 := by ext <;> simp [s0]
    have hr := run_embedsAt_of_exitsAt hEmbCore hExitCore
    rw [hs0_pc] at hr; exact hr
  have hget_halt : prefixSumProg[core.length]? = some .halt := by
    have hg := hEmbHalt 0 (by simp); simpa [Instr.shiftTarget] using hg
  let tExact := (4 + t2) + 1
  have hrun_halt : run prefixSumProg tExact s0 =
      { sc with steps := sc.steps + 1, halted := true } := by
    rw [run_add, hrun_core, run_succ, run_zero]
    rw [step_of_getElem?_some (by simp [sc, hExit2.2.2.2]) (by simpa [sc] using hget_halt)]
    simp [sc]
  have ht_le : tExact ≤ 9 * n + 6 := by omega
  have hHalts : HaltsIn prefixSumProg s0 tExact := by rw [haltsIn_def, hrun_halt]
  have hsf : run prefixSumProg (9 * n + 6) s0 = run prefixSumProg tExact s0 :=
    hHalts.run_eq_of_le ht_le
  have hsf_eq : run prefixSumProg (9 * n + 6) s0 =
      { sc with steps := sc.steps + 1, halted := true } := by
    rw [hsf, hrun_halt]
  have hwR_sub : (run prefixSumProg (9 * n + 6) s0).writtenR ⊆ W_R := by
    rw [hsf_eq]; intro x hx
    rcases Finset.mem_union.mp (hs2_wR hx) with hx_s1 | hx_W
    · rcases Finset.mem_insert.mp (hs1_wR hx_s1) with rfl | hx_empty
      · exact Finset.mem_union_left _ (by simp)
      · simp [s0] at hx_empty
    · exact hx_W
  have hwI_sub : (run prefixSumProg (9 * n + 6) s0).writtenI ⊆ W_I := by
    rw [hsf_eq]; intro x hx
    rcases Finset.mem_union.mp (hs2_wI hx) with hx_s1 | hx_W
    · rcases Finset.mem_union.mp (hs1_wI hx_s1) with hx_empty | hx_init
      · simp [s0] at hx_empty
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_init
        rcases hx_init with rfl | rfl | rfl <;> simp [W_I]
    · exact hx_W
  have hcardI : (run prefixSumProg (9 * n + 6) s0).writtenI.card ≤ 5 :=
    (Finset.card_le_card hwI_sub).trans (by decide)
  refine ⟨by rw [hsf_eq], ?_, ?_, hwR_sub, hwI_sub, ?_, ?_, ?_, ?_⟩
  · simpa [s0] using steps_run_le prefixSumProg (9 * n + 6) s0
  · intro j hj; rw [hsf_eq]; exact hk2_pref j (hk2_eq ▸ hj)
  · have hsdiff : (run prefixSumProg (9 * n + 6) s0).writtenR \ Finset.Ico outBase (outBase + n) ⊆
        ({0, 1} : Finset ℕ) := by
      intro x hx; rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp (hwR_sub hx.1) with h01 | hico
      · exact h01
      · exact absurd hico hx.2
    have hcardR : ((run prefixSumProg (9 * n + 6) s0).writtenR \
        Finset.Ico outBase (outBase + n)).card ≤ 2 :=
      (Finset.card_le_card hsdiff).trans (by decide)
    omega
  · rw [State.spaceUsed_def]
    have hcardR : (run prefixSumProg (9 * n + 6) s0).writtenR.card ≤ n + 2 := by
      have h01 : ({0, 1} : Finset ℕ).card ≤ 2 := by decide
      have hico : (Finset.Ico outBase (outBase + n)).card = n := by simp
      have hu := (Finset.card_le_card hwR_sub).trans (Finset.card_union_le _ _)
      omega
    omega
  · intro addr haddr
    exact rmem_run_eq_of_not_mem_writtenR prefixSumProg (9 * n + 6) s0
      fun h => haddr (hwR_sub h)
  · intro addr haddr
    exact imem_run_eq_of_not_mem_writtenI prefixSumProg (9 * n + 6) s0
      fun h => haddr (hwI_sub h)

end PrefixSum

end PaperLib.Computability.RealRAM
