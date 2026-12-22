module

public import Mathlib.Computability.RE
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Computability.Primrec.NormalForm
import Mathlib.Tactic.FinCases

/-!
# Deterministic Register Machines and Recursively Enumerable Halting Sets

Deterministic $r$-register Minsky machines with unique halting state `Fin.last m` having no
outgoing transitions, modular program combinators, structural compilation of `Nat.Primrec'`, and
realization of every `REPred P` on `ℕ` as the zero-register halting set of a register machine.

## Main declarations

- `RegisterMachine.Instr`, `RegisterMachine.Program`, `RegisterMachine.Config`: instructions
  (`inc`, `jzdec`), programs, and configurations over `m` non-halting states and `r` registers.
- `RegisterMachine.Program.step`, `step_def`, `step_last`, `step_castSucc_inc`,
  `step_castSucc_jzdec_zero`, `step_castSucc_jzdec_pos`: single-step deterministic semantics.
- `RegisterMachine.Program.stepOrStay`, `run`, `run_zero`, `run_succ`, `run_add`: multi-step runs.
- `RegisterMachine.Program.HaltsAtZero`, `haltsAtZero_def`, `haltsAtZero_iff`, `haltsAtZero_halt`,
  `haltsAtZero_iff_of_step`, `haltsAtZero_least`: zero-register halting and least fixed point.
- `RegisterMachine.Program.Terminates`, `mapRegs`, `seq`, `loopWhileNonzero`, `empty`, `incReg`,
  `clearReg`, `clearAll`, `addMoveReg`, `moveReg`, `copyReg`: program combinators and primitives.
- `RegisterMachine.Program.Computes`, `RegisterMachine.exists_computes_of_primrec'`: compilation
  of `Nat.Primrec'` preserving inputs and restoring scratch registers to `0`.
- `REPred.exists_registerMachine_haltsAtZero`: every recursively enumerable predicate on `ℕ` is
  the zero-register halting set of a deterministic register machine.
- `RegisterMachine.evenProg`, `evenProg_haltsAtZero_iff`: 1-register witness accepting `Even`.

## References

* Igor Dolinka, Robert D. Gray, *Prefix monoids of groups and right units of special inverse
  monoids*, arXiv:2304.08084 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace RegisterMachine

/-! ### Instructions, programs, and configurations -/

/-- An instruction of a deterministic register machine with `m` non-halting states
`0, ..., m - 1`, unique halting state `Fin.last m`, and `r` natural-number registers. -/
inductive Instr (m r : ℕ) where
  /-- Increment register `reg` by `1` and jump to state `next`. -/
  | inc (reg : Fin r) (next : Fin (m + 1))
  /-- Test register `reg`: if `0`, jump to `zeroNext`; if `k + 1`, write `k` and jump to
  `posNext`. -/
  | jzdec (reg : Fin r) (zeroNext posNext : Fin (m + 1))
  deriving DecidableEq

/-- Relabel the target states of an instruction via `φ : Fin (m₁ + 1) → Fin (m₂ + 1)`. -/
def Instr.mapStates {m₁ m₂ r : ℕ} (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) : Instr m₁ r → Instr m₂ r
  | .inc j q' => .inc j (φ q')
  | .jzdec j q₀ q₁ => .jzdec j (φ q₀) (φ q₁)

/-- Relabel the registers of an instruction via `ρ : Fin r₁ → Fin r₂`. -/
def Instr.mapRegs {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂) : Instr m r₁ → Instr m r₂
  | .inc j q' => .inc (ρ j) q'
  | .jzdec j q₀ q₁ => .jzdec (ρ j) q₀ q₁

@[simp, grind =] theorem Instr.mapStates_inc {m₁ m₂ r : ℕ} (φ : Fin (m₁ + 1) → Fin (m₂ + 1))
    (j : Fin r) (q' : Fin (m₁ + 1)) : (Instr.inc j q').mapStates φ = .inc j (φ q') := (rfl)

@[simp, grind =] theorem Instr.mapStates_jzdec {m₁ m₂ r : ℕ} (φ : Fin (m₁ + 1) → Fin (m₂ + 1))
    (j : Fin r) (q₀ q₁ : Fin (m₁ + 1)) :
    (Instr.jzdec j q₀ q₁).mapStates φ = .jzdec j (φ q₀) (φ q₁) := (rfl)

@[simp, grind =] theorem Instr.mapRegs_inc {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂)
    (j : Fin r₁) (q' : Fin (m + 1)) : (Instr.inc j q').mapRegs ρ = .inc (ρ j) q' := (rfl)

@[simp, grind =] theorem Instr.mapRegs_jzdec {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂)
    (j : Fin r₁) (q₀ q₁ : Fin (m + 1)) :
    (Instr.jzdec j q₀ q₁).mapRegs ρ = .jzdec (ρ j) q₀ q₁ := (rfl)

/-- A deterministic register machine program assigns one instruction to each non-halting state
`i : Fin m`; state `Fin.last m` is the unique halting state with no outgoing instruction. -/
abbrev Program (m r : ℕ) := Fin m → Instr m r

/-- A machine configuration consists of a control state `q : Fin (m + 1)` and register contents
`reg : Fin r → ℕ`. -/
abbrev Config (m r : ℕ) := Fin (m + 1) × (Fin r → ℕ)

namespace Program

/-! ### Transition semantics and halting at zero -/

/-- Single deterministic transition of `M` on configuration `c`; returns `none` at `Fin.last m`. -/
def step {m r : ℕ} (M : Program m r) : Config m r → Option (Config m r)
  | (q, reg) =>
    Fin.lastCases none (fun i ↦ match M i with
      | .inc j q' => some (q', Function.update reg j (reg j + 1))
      | .jzdec j q₀ q₁ =>
        match reg j with
        | 0 => some (q₀, reg)
        | k + 1 => some (q₁, Function.update reg j k)) q

/-- Unfolding formula for `RegisterMachine.Program.step`. -/
theorem step_def {m r : ℕ} (M : Program m r) (c : Config m r) :
    M.step c = Fin.lastCases none (fun i ↦ match M i with
      | .inc j q' => some (q', Function.update c.2 j (c.2 j + 1))
      | .jzdec j q₀ q₁ =>
        match c.2 j with
        | 0 => some (q₀, c.2)
        | k + 1 => some (q₁, Function.update c.2 j k)) c.1 := (rfl)

@[simp, grind =] theorem step_last {m r : ℕ} (M : Program m r) (reg : Fin r → ℕ) :
    M.step (Fin.last m, reg) = none := by simp [step]

theorem step_castSucc_inc {m r : ℕ} (M : Program m r) {i : Fin m} {j : Fin r}
    {q' : Fin (m + 1)} (hM : M i = .inc j q') (reg : Fin r → ℕ) :
    M.step (i.castSucc, reg) = some (q', Function.update reg j (reg j + 1)) := by simp [step, hM]

theorem step_castSucc_jzdec_zero {m r : ℕ} (M : Program m r) {i : Fin m} {j : Fin r}
    {q₀ q₁ : Fin (m + 1)} (hM : M i = .jzdec j q₀ q₁) {reg : Fin r → ℕ} (hj : reg j = 0) :
    M.step (i.castSucc, reg) = some (q₀, reg) := by simp [step, hM, hj]

theorem step_castSucc_jzdec_pos {m r : ℕ} (M : Program m r) {i : Fin m} {j : Fin r}
    {q₀ q₁ : Fin (m + 1)} (hM : M i = .jzdec j q₀ q₁) {reg : Fin r → ℕ} {k : ℕ}
    (hj : reg j = k + 1) :
    M.step (i.castSucc, reg) = some (q₁, Function.update reg j k) := by simp [step, hM, hj]

/-- A configuration has no outgoing transition under `M.step` iff its state is `Fin.last m`. -/
@[simp, grind =] theorem step_eq_none_iff {m r : ℕ} (M : Program m r) (c : Config m r) :
    M.step c = none ↔ c.1 = Fin.last m := by
  rcases c with ⟨q, reg⟩
  refine Fin.lastCases (by simp) (fun i ↦ ?_) q
  cases hM : M i with
  | inc j q' => rw [step_castSucc_inc M hM]; simp [Fin.castSucc_ne_last]
  | jzdec j q₀ q₁ =>
    cases hj : reg j with
    | zero => rw [step_castSucc_jzdec_zero M hM hj]; simp [Fin.castSucc_ne_last]
    | succ k => rw [step_castSucc_jzdec_pos M hM hj]; simp [Fin.castSucc_ne_last]

/-- Totalized single-step transition fixing configurations at `Fin.last m`. -/
def stepOrStay {m r : ℕ} (M : Program m r) (c : Config m r) : Config m r := (M.step c).getD c

/-- Unfolding formula for `RegisterMachine.Program.stepOrStay`. -/
theorem stepOrStay_def {m r : ℕ} (M : Program m r) (c : Config m r) :
    M.stepOrStay c = (M.step c).getD c := (rfl)

@[simp, grind =] theorem stepOrStay_last {m r : ℕ} (M : Program m r) (reg : Fin r → ℕ) :
    M.stepOrStay (Fin.last m, reg) = (Fin.last m, reg) := by simp [stepOrStay]

theorem stepOrStay_of_step {m r : ℕ} {M : Program m r} {c c' : Config m r}
    (h : M.step c = some c') : M.stepOrStay c = c' := by simp [stepOrStay, h]

/-- Iterate `M.stepOrStay` for `k` steps starting from configuration `c`. -/
def run {m r : ℕ} (M : Program m r) (k : ℕ) (c : Config m r) : Config m r := (M.stepOrStay)^[k] c

/-- Unfolding formula for `RegisterMachine.Program.run`. -/
theorem run_def {m r : ℕ} (M : Program m r) (k : ℕ) (c : Config m r) :
    M.run k c = (M.stepOrStay)^[k] c := (rfl)

@[simp, grind =] theorem run_zero {m r : ℕ} (M : Program m r) (c : Config m r) :
    M.run 0 c = c := (rfl)

@[simp, grind =] theorem run_succ {m r : ℕ} (M : Program m r) (k : ℕ) (c : Config m r) :
    M.run (k + 1) c = M.run k (M.stepOrStay c) := Function.iterate_succ_apply M.stepOrStay k c

theorem run_succ' {m r : ℕ} (M : Program m r) (k : ℕ) (c : Config m r) :
    M.run (k + 1) c = M.stepOrStay (M.run k c) := Function.iterate_succ_apply' M.stepOrStay k c

theorem run_add {m r : ℕ} (M : Program m r) (k₁ k₂ : ℕ) (c : Config m r) :
    M.run (k₁ + k₂) c = M.run k₂ (M.run k₁ c) := by
  rw [run, Nat.add_comm, Function.iterate_add_apply]; rfl

@[simp, grind =] theorem run_last {m r : ℕ} (M : Program m r) (k : ℕ) (reg : Fin r → ℕ) :
    M.run k (Fin.last m, reg) = (Fin.last m, reg) := by
  induction k with | zero => rfl | succ k ih => rw [run_succ, stepOrStay_last, ih]

/-- Once `M.run` reaches `Fin.last m`, the configuration stays fixed for all later step counts. -/
theorem run_eq_of_le {m r : ℕ} {M : Program m r} {k k' : ℕ} {c : Config m r} {reg : Fin r → ℕ}
    (hk : M.run k c = (Fin.last m, reg)) (hle : k ≤ k') : M.run k' c = (Fin.last m, reg) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [run_add, hk, run_last]

/-- Configuration `c` halts at zero under `M` if `M.run` reaches `(Fin.last m, fun _ ↦ 0)`. -/
def HaltsAtZero {m r : ℕ} (M : Program m r) (c : Config m r) : Prop :=
  ∃ k : ℕ, M.run k c = (Fin.last m, fun _ ↦ 0)

/-- Unfolding formula for `RegisterMachine.Program.HaltsAtZero`. -/
theorem haltsAtZero_def {m r : ℕ} (M : Program m r) :
    M.HaltsAtZero = fun c ↦ ∃ k : ℕ, M.run k c = (Fin.last m, fun _ ↦ 0) := (rfl)

@[grind =] theorem haltsAtZero_iff {m r : ℕ} (M : Program m r) (c : Config m r) :
    M.HaltsAtZero c ↔ ∃ k : ℕ, M.run k c = (Fin.last m, fun _ ↦ 0) := Iff.rfl

theorem haltsAtZero_halt {m r : ℕ} (M : Program m r) :
    M.HaltsAtZero (Fin.last m, fun _ ↦ 0) := ⟨0, rfl⟩

@[simp] theorem haltsAtZero_last_iff {m r : ℕ} (M : Program m r) (reg : Fin r → ℕ) :
    M.HaltsAtZero (Fin.last m, reg) ↔ reg = fun _ ↦ 0 := by simp [HaltsAtZero]

/-- `HaltsAtZero` is invariant along any single transition `M.step c = some c'`. -/
theorem haltsAtZero_iff_of_step {m r : ℕ} {M : Program m r} {c c' : Config m r}
    (h : M.step c = some c') : M.HaltsAtZero c ↔ M.HaltsAtZero c' := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [run_succ, stepOrStay_of_step h, hk]⟩⟩
  cases k with
  | zero => have hc : c = (Fin.last m, fun _ ↦ 0) := hk; rw [hc, step_last] at h; cases h
  | succ k => exact ⟨k, by rwa [run_succ, stepOrStay_of_step h] at hk⟩

/-- `HaltsAtZero` is invariant along any finite prefix `M.run k c = c'`. -/
theorem haltsAtZero_iff_of_run {m r : ℕ} {M : Program m r} {k : ℕ} {c c' : Config m r}
    (h : M.run k c = c') : M.HaltsAtZero c ↔ M.HaltsAtZero c' := by
  refine ⟨fun ⟨k', hk'⟩ ↦ ?_, fun ⟨k', hk'⟩ ↦ ⟨k + k', by rw [run_add, h, hk']⟩⟩
  rcases le_total k k' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; exact ⟨d, by rwa [run_add, h] at hk'⟩
  · exact ⟨0, h.symm.trans (run_eq_of_le hk' hle)⟩

/-- `M.HaltsAtZero` is the least set of configurations containing `(Fin.last m, 0)` and closed
under backward transitions of `M.step`. -/
theorem haltsAtZero_least {m r : ℕ} (M : Program m r) {S : Set (Config m r)}
    (hlast : (Fin.last m, 0) ∈ S)
    (hstep : ∀ c c', M.step c = some c' → c' ∈ S → c ∈ S) :
    ∀ c, M.HaltsAtZero c → c ∈ S := by
  intro c ⟨k, hk⟩
  induction k generalizing c with
  | zero => rw [run_zero] at hk; rw [hk]; exact hlast
  | succ k ih =>
    cases hs : M.step c with
    | none => rw [run_succ, show M.stepOrStay c = c by simp [stepOrStay, hs]] at hk; exact ih c hk
    | some c' => rw [run_succ, stepOrStay_of_step hs] at hk; exact hstep c c' hs (ih c' hk)

/-! ### Termination and program combinators -/

/-- Program `M` terminates from `reg` at `reg'` if `(0, reg)` reaches `(Fin.last m, reg')`. -/
def Terminates {m r : ℕ} (M : Program m r) (reg reg' : Fin r → ℕ) : Prop :=
  ∃ k : ℕ, M.run k (0, reg) = (Fin.last m, reg')

/-- Unfolding formula for `RegisterMachine.Program.Terminates`. -/
theorem terminates_def {m r : ℕ} (M : Program m r) (reg reg' : Fin r → ℕ) :
    M.Terminates reg reg' = ∃ k : ℕ, M.run k (0, reg) = (Fin.last m, reg') := (rfl)

@[grind =] theorem terminates_iff {m r : ℕ} (M : Program m r) (reg reg' : Fin r → ℕ) :
    M.Terminates reg reg' ↔ ∃ k : ℕ, M.run k (0, reg) = (Fin.last m, reg') := Iff.rfl

/-- Every terminating execution admits a least step count at which `Fin.last m` is reached. -/
theorem Terminates.exists_minimal {m r : ℕ} {M : Program m r} {reg reg' : Fin r → ℕ}
    (h : M.Terminates reg reg') :
    ∃ k : ℕ, M.run k (0, reg) = (Fin.last m, reg') ∧
      ∀ t < k, (M.run t (0, reg)).1 ≠ Fin.last m := by
  classical
  obtain ⟨k₀, hk₀⟩ := h
  have hex : ∃ k : ℕ, (M.run k (0, reg)).1 = Fin.last m := ⟨k₀, congrArg Prod.fst hk₀⟩
  let k := Nat.find hex
  have hk_eq : M.run k (0, reg) = (Fin.last m, (M.run k (0, reg)).2) :=
    Prod.ext (Nat.find_spec hex) rfl
  have hreg : (M.run k (0, reg)).2 = reg' := by
    have h1 := run_eq_of_le hk_eq (Nat.find_min' hex (congrArg Prod.fst hk₀))
    rw [hk₀] at h1; exact congrArg Prod.snd h1.symm
  exact ⟨k, hk_eq.trans (by rw [hreg]), fun t ht ↦ Nat.find_min hex ht⟩

private theorem step_of_embed {m₁ m₂ r : ℕ} {M₁ : Program m₁ r} {M₂ : Program m₂ r}
    (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (ψ : Fin m₁ → Fin m₂)
    (hφ : ∀ i : Fin m₁, φ i.castSucc = (ψ i).castSucc)
    (hM : ∀ i : Fin m₁, M₂ (ψ i) = (M₁ i).mapStates φ)
    {q q' : Fin (m₁ + 1)} {reg reg' : Fin r → ℕ}
    (h : M₁.step (q, reg) = some (q', reg')) : M₂.step (φ q, reg) = some (φ q', reg') := by
  refine Fin.lastCases (fun h ↦ by simp at h) (fun i h ↦ ?_) q h
  rw [hφ i]
  cases hMi : M₁ i with
  | inc j q₁ =>
    simp only [step_castSucc_inc M₁ hMi, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact step_castSucc_inc M₂ (by rw [hM i, hMi]; rfl) reg
  | jzdec j q₀ q₁ =>
    cases hj : reg j with
    | zero =>
      simp only [step_castSucc_jzdec_zero M₁ hMi hj, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact step_castSucc_jzdec_zero M₂ (q₁ := φ q₁) (by rw [hM i, hMi]; rfl) hj
    | succ d =>
      simp only [step_castSucc_jzdec_pos M₁ hMi hj, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact step_castSucc_jzdec_pos M₂ (q₀ := φ q₀) (by rw [hM i, hMi]; rfl) hj

private theorem run_of_embed {m₁ m₂ r : ℕ} {M₁ : Program m₁ r} {M₂ : Program m₂ r}
    (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (ψ : Fin m₁ → Fin m₂)
    (hφ : ∀ i : Fin m₁, φ i.castSucc = (ψ i).castSucc)
    (hM : ∀ i : Fin m₁, M₂ (ψ i) = (M₁ i).mapStates φ)
    {k : ℕ} {q : Fin (m₁ + 1)} {reg : Fin r → ℕ}
    (hne : ∀ t < k, (M₁.run t (q, reg)).1 ≠ Fin.last m₁) :
    M₂.run k (φ q, reg) = (φ (M₁.run k (q, reg)).1, (M₁.run k (q, reg)).2) := by
  induction k generalizing q reg with
  | zero => rfl
  | succ k ih =>
    have hsne : M₁.step (q, reg) ≠ none := by
      rw [ne_eq, step_eq_none_iff]; exact hne 0 (Nat.zero_lt_succ k)
    obtain ⟨⟨q₁, reg₁⟩, hs⟩ := Option.ne_none_iff_exists'.1 hsne
    have hs' := step_of_embed φ ψ hφ hM hs
    rw [run_succ, stepOrStay_of_step hs', run_succ, stepOrStay_of_step hs]
    exact ih fun t ht ↦ by
      have h := hne (t + 1) (Nat.succ_lt_succ ht); rwa [run_succ, stepOrStay_of_step hs] at h

/-- Empty (no-op) program with `0` non-halting states. -/
def empty (r : ℕ) : Program 0 r := Fin.elim0

theorem terminates_empty (r : ℕ) (reg : Fin r → ℕ) : (empty r).Terminates reg reg := ⟨0, rfl⟩

/-- Single-instruction program incrementing register `j` by `1` and halting. -/
def incReg {r : ℕ} (j : Fin r) : Program 1 r := fun _ ↦ .inc j (Fin.last 1)

theorem terminates_incReg {r : ℕ} (j : Fin r) (reg : Fin r → ℕ) :
    (incReg j).Terminates reg (Function.update reg j (reg j + 1)) := by
  refine ⟨1, ?_⟩
  have hs := step_castSucc_inc (incReg j) (i := 0) rfl reg
  change (incReg j).run 1 ((0 : Fin 1).castSucc, reg) = _
  rw [run_succ, stepOrStay_of_step hs, run_zero]

/-- Embed `M : Program m r₁` into register space `Fin r₂` along `ρ : Fin r₁ → Fin r₂`. -/
def mapRegs {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂) (M : Program m r₁) : Program m r₂ :=
  fun i ↦ (M i).mapRegs ρ

private theorem step_mapRegs {m r₁ r₂ : ℕ} {ρ : Fin r₁ → Fin r₂} (hρ : Function.Injective ρ)
    (M : Program m r₁) {q q' : Fin (m + 1)} {reg₁' : Fin r₁ → ℕ} {reg₂ : Fin r₂ → ℕ}
    (hstep : M.step (q, reg₂ ∘ ρ) = some (q', reg₁')) :
    ∃ reg₂' : Fin r₂ → ℕ,
      (M.mapRegs ρ).step (q, reg₂) = some (q', reg₂') ∧
      reg₂' ∘ ρ = reg₁' ∧ ∀ k, k ∉ Set.range ρ → reg₂' k = reg₂ k := by
  refine Fin.lastCases (fun h ↦ by simp at h) (fun i h ↦ ?_) q hstep
  cases hM : M i with
  | inc j q₁ =>
    simp only [step_castSucc_inc M hM, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Function.update reg₂ (ρ j) (reg₂ (ρ j) + 1),
      step_castSucc_inc (M.mapRegs ρ) (by simp [mapRegs, hM]) reg₂,
      funext fun a ↦ by by_cases ha : a = j <;> simp [ha, hρ.eq_iff],
      fun k hk ↦ by simp [show k ≠ ρ j from fun h ↦ hk ⟨j, h.symm⟩]⟩
  | jzdec j q₀ q₁ =>
    cases hj : (reg₂ ∘ ρ) j with
    | zero =>
      simp only [step_castSucc_jzdec_zero M hM hj, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨reg₂, step_castSucc_jzdec_zero (M.mapRegs ρ) (q₁ := q₁) (by simp [mapRegs, hM]) hj,
        rfl, fun _ _ ↦ rfl⟩
    | succ d =>
      simp only [step_castSucc_jzdec_pos M hM hj, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨Function.update reg₂ (ρ j) d,
        step_castSucc_jzdec_pos (M.mapRegs ρ) (q₀ := q₀) (by simp [mapRegs, hM]) hj,
        funext fun a ↦ by by_cases ha : a = j <;> simp [ha, hρ.eq_iff],
        fun k hk ↦ by simp [show k ≠ ρ j from fun h ↦ hk ⟨j, h.symm⟩]⟩

/-- Under injective `ρ`, `M.mapRegs ρ` simulates `M` on `Set.range ρ` and preserves all other
registers. -/
theorem run_mapRegs {m r₁ r₂ : ℕ} {ρ : Fin r₁ → Fin r₂} (hρ : Function.Injective ρ)
    (M : Program m r₁) (k : ℕ) (q : Fin (m + 1)) (reg₂ : Fin r₂ → ℕ) :
    ∃ reg₂' : Fin r₂ → ℕ,
      (M.mapRegs ρ).run k (q, reg₂) = ((M.run k (q, reg₂ ∘ ρ)).1, reg₂') ∧
      reg₂' ∘ ρ = (M.run k (q, reg₂ ∘ ρ)).2 ∧ ∀ j, j ∉ Set.range ρ → reg₂' j = reg₂ j := by
  induction k generalizing q reg₂ with
  | zero => exact ⟨reg₂, rfl, rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    cases hs : M.step (q, reg₂ ∘ ρ) with
    | none =>
      have hq : q = Fin.last m := (step_eq_none_iff M (q, reg₂ ∘ ρ)).1 hs
      subst hq; exact ⟨reg₂, by simp, by simp, fun _ _ ↦ rfl⟩
    | some c' =>
      rcases c' with ⟨q₁, reg₁'⟩
      obtain ⟨reg₂₁, hs₂, hcomp₁, hout₁⟩ := step_mapRegs hρ M hs
      obtain ⟨reg₂', hrun₂, hcomp₂, hout₂⟩ := ih q₁ reg₂₁
      refine ⟨reg₂', ?_, ?_, fun j hj ↦ (hout₂ j hj).trans (hout₁ j hj)⟩
      · rw [run_succ, stepOrStay_of_step hs₂, hrun₂, run_succ, stepOrStay_of_step hs, ← hcomp₁]
      · rw [run_succ, stepOrStay_of_step hs, ← hcomp₁, hcomp₂]

/-- Termination transport along an injective register relabeling `ρ`. -/
theorem terminates_mapRegs {m r₁ r₂ : ℕ} {ρ : Fin r₁ → Fin r₂} (hρ : Function.Injective ρ)
    {M : Program m r₁} {reg₂ reg₂' : Fin r₂ → ℕ} {reg₁' : Fin r₁ → ℕ}
    (h : M.Terminates (reg₂ ∘ ρ) reg₁')
    (himg : ∀ i, reg₂' (ρ i) = reg₁' i) (hout : ∀ j, j ∉ Set.range ρ → reg₂' j = reg₂ j) :
    (M.mapRegs ρ).Terminates reg₂ reg₂' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨reg₂'', hrun, hcomp, hout''⟩ := run_mapRegs hρ M k 0 reg₂
  refine ⟨k, ?_⟩
  rw [hrun, hk]
  refine Prod.ext rfl (funext fun j ↦ ?_)
  by_cases hj : j ∈ Set.range ρ
  · obtain ⟨i, rfl⟩ := hj
    exact (by simpa [hk] using congrFun hcomp i : reg₂'' (ρ i) = reg₁' i).trans (himg i).symm
  · exact (hout'' j hj).trans (hout j hj).symm

/-- State inclusion of the left component `M₁ : Program m₁ r` into `M₁.seq M₂`. -/
def castLeft {m₁ : ℕ} (m₂ : ℕ) (q : Fin (m₁ + 1)) : Fin (m₁ + m₂ + 1) :=
  Fin.castLE (Nat.add_le_add_right (Nat.le_add_right m₁ m₂) 1) q

@[simp] theorem castLeft_zero (m₁ m₂ : ℕ) : castLeft m₂ (0 : Fin (m₁ + 1)) = 0 := Fin.ext rfl

@[simp] theorem castLeft_last (m₁ m₂ : ℕ) :
    castLeft m₂ (Fin.last m₁) = Fin.natAdd m₁ (0 : Fin (m₂ + 1)) := Fin.ext (by simp [castLeft])

@[simp] theorem castLeft_castSucc {m₁ : ℕ} (m₂ : ℕ) (i : Fin m₁) :
    castLeft m₂ i.castSucc = (Fin.castAdd m₂ i).castSucc := Fin.ext rfl

/-- Sequential composition `M₁.seq M₂`: runs `M₁`, redirects `Fin.last m₁` to `M₂`, and halts at
`Fin.last (m₁ + m₂)`. -/
def seq {m₁ m₂ r : ℕ} (M₁ : Program m₁ r) (M₂ : Program m₂ r) : Program (m₁ + m₂) r :=
  Fin.addCases (fun i ↦ (M₁ i).mapStates (castLeft m₂)) (fun i ↦ (M₂ i).mapStates (Fin.natAdd m₁))

theorem run_seq_left_of_ne_last {m₁ m₂ r : ℕ} (M₁ : Program m₁ r) (M₂ : Program m₂ r)
    {k : ℕ} {q : Fin (m₁ + 1)} {reg : Fin r → ℕ}
    (hne : ∀ t < k, (M₁.run t (q, reg)).1 ≠ Fin.last m₁) :
    (M₁.seq M₂).run k (castLeft m₂ q, reg) =
      (castLeft m₂ (M₁.run k (q, reg)).1, (M₁.run k (q, reg)).2) :=
  run_of_embed (castLeft m₂) (Fin.castAdd m₂) (castLeft_castSucc m₂) (fun i ↦ by simp [seq]) hne

/-- Sequential composition of terminating programs terminates with the composed state transform. -/
theorem terminates_seq {m₁ m₂ r : ℕ} {M₁ : Program m₁ r} {M₂ : Program m₂ r}
    {reg₀ reg₁ reg₂ : Fin r → ℕ}
    (h₁ : M₁.Terminates reg₀ reg₁) (h₂ : M₂.Terminates reg₁ reg₂) :
    (M₁.seq M₂).Terminates reg₀ reg₂ := by
  obtain ⟨k₁, hk₁, hne₁⟩ := h₁.exists_minimal; obtain ⟨k₂, hk₂, hne₂⟩ := h₂.exists_minimal
  refine ⟨k₁ + k₂, ?_⟩; rw [run_add]
  have hL : (M₁.seq M₂).run k₁ (0, reg₀) = (Fin.natAdd m₁ (0 : Fin (m₂ + 1)), reg₁) := by
    rw [← castLeft_zero m₁ m₂, run_seq_left_of_ne_last M₁ M₂ hne₁, hk₁, castLeft_last]
  have hR := run_of_embed (M₁ := M₂) (M₂ := M₁.seq M₂) (Fin.natAdd m₁) (Fin.natAdd m₁)
    (fun _ ↦ Fin.ext rfl) (fun i ↦ by simp [seq]) hne₂
  rw [hL, hR, hk₂]; exact Prod.ext (Fin.ext rfl) rfl

private def loopTarget {m : ℕ} (q : Fin (m + 1)) : Fin (m + 2) :=
  Fin.lastCases 0 (fun i ↦ i.succ.castSucc) q

/-- While register `j` is nonzero, decrement `j` and execute `body`; otherwise halt. -/
def loopWhileNonzero {m r : ℕ} (j : Fin r) (body : Program m r) : Program (m + 1) r :=
  Fin.cases (.jzdec j (Fin.last (m + 1)) (loopTarget (0 : Fin (m + 1))))
    (fun i ↦ (body i).mapStates loopTarget)

/-- Termination criterion for `loopWhileNonzero j body` along a counter-indexed invariant `F`. -/
theorem terminates_loopWhileNonzero {m r : ℕ} {j : Fin r} {body : Program m r}
    {F : ℕ → Fin r → ℕ} {n : ℕ} (hval : ∀ d ≤ n, F d j = d)
    (hbody : ∀ d < n, body.Terminates (Function.update (F (d + 1)) j d) (F d)) :
    (loopWhileNonzero j body).Terminates (F n) (F 0) := by
  have h0 : loopWhileNonzero j body 0 =
      .jzdec j (Fin.last (m + 1)) (loopTarget (0 : Fin (m + 1))) := by simp [loopWhileNonzero]
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    have hs := step_castSucc_jzdec_zero (loopWhileNonzero j body) h0 (hval 0 le_rfl)
    change (loopWhileNonzero j body).run 1 ((0 : Fin (m + 1)).castSucc, F 0) = _
    rw [run_succ, stepOrStay_of_step hs, run_zero]
  | succ n ih =>
    obtain ⟨k₁, hk₁, hne₁⟩ := (hbody n (Nat.lt_succ_self n)).exists_minimal
    obtain ⟨k₂, hk₂⟩ := ih (fun d hd ↦ hval d (Nat.le_succ_of_le hd))
      (fun d hd ↦ hbody d (Nat.lt_succ_of_lt hd))
    refine ⟨1 + k₁ + k₂, ?_⟩
    have hs0 := step_castSucc_jzdec_pos (loopWhileNonzero j body) h0 (hval (n + 1) le_rfl)
    have hbody_run := run_of_embed (M₁ := body) (M₂ := loopWhileNonzero j body)
      loopTarget Fin.succ (fun i ↦ by simp [loopTarget]) (fun i ↦ by simp [loopWhileNonzero]) hne₁
    have hiter : (loopWhileNonzero j body).run (1 + k₁) (0, F (n + 1)) = (0, F n) := by
      change (loopWhileNonzero j body).run (1 + k₁) ((0 : Fin (m + 1)).castSucc, F (n + 1)) = _
      rw [Nat.add_comm 1 k₁, run_succ, stepOrStay_of_step hs0, hbody_run, hk₁]; simp [loopTarget]
    rw [run_add, hiter, hk₂]

/-! ### Elementary register primitives: clear, move, copy -/

/-- Clear register `j` to `0`, leaving all other registers unchanged. -/
def clearReg {r : ℕ} (j : Fin r) : Program 1 r := loopWhileNonzero j (empty r)

theorem terminates_clearReg {r : ℕ} (j : Fin r) (reg : Fin r → ℕ) :
    (clearReg j).Terminates reg (Function.update reg j 0) := by
  let F : ℕ → Fin r → ℕ := Function.update reg j
  simpa [clearReg, F, Function.update_eq_self] using
    terminates_loopWhileNonzero (j := j) (body := empty r) (F := F) (n := reg j)
      (fun d _ ↦ by simp [F]) (fun d _ ↦ by
        rw [show Function.update (F (d + 1)) j d = F d by
          ext k; by_cases hkj : k = j <;> simp [F, hkj]]
        exact terminates_empty r (F d))

/-- Clear all `r` registers to `0`. -/
def clearAll (r : ℕ) : Program r r := fun i ↦ .jzdec i i.succ i.castSucc

private theorem run_clearAll_reg {r : ℕ} (i : Fin r) (reg : Fin r → ℕ) :
    (clearAll r).run (reg i + 1) (i.castSucc, reg) = (i.succ, Function.update reg i 0) := by
  generalize hn : reg i = n
  induction n generalizing reg with
  | zero =>
    rw [Nat.zero_add, run_succ, stepOrStay_of_step (step_castSucc_jzdec_zero (clearAll r) rfl hn),
      run_zero, ← hn, Function.update_eq_self]
  | succ n ih =>
    rw [run_succ, stepOrStay_of_step (step_castSucc_jzdec_pos (clearAll r) rfl hn)]
    have hrec := ih (Function.update reg i n) (Function.update_self i n reg)
    rwa [show Function.update (Function.update reg i n) i 0 = Function.update reg i 0 by
      ext k; by_cases hki : k = i <;> simp [hki]] at hrec

private theorem exists_run_clearAll_from {r : ℕ} :
    ∀ (d : ℕ) (hd : d ≤ r) (reg : Fin r → ℕ), (∀ j : Fin r, j.val < r - d → reg j = 0) →
      ∃ k : ℕ, (clearAll r).run k (⟨r - d, by omega⟩, reg) = (Fin.last r, fun _ ↦ 0)
  | 0, _, reg, hzero => ⟨0, Prod.ext (Fin.ext (by simp)) (funext fun j ↦ hzero j (by omega))⟩
  | d + 1, hd, reg, hzero => by
    let i : Fin r := ⟨r - (d + 1), by omega⟩
    obtain ⟨k, hk⟩ := exists_run_clearAll_from d (by omega) (Function.update reg i 0) (fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        have : j.val ≠ i.val :=
          Fin.val_ne_of_ne hji; exact hzero j (by simp only [i] at this; omega))
    refine ⟨reg i + 1 + k, ?_⟩
    rw [run_add, show (⟨r - (d + 1), by omega⟩ : Fin (r + 1)) = i.castSucc from Fin.ext rfl,
      run_clearAll_reg i reg, show i.succ = ⟨r - d, by omega⟩ from Fin.ext (by simp [i]; omega), hk]

theorem terminates_clearAll (r : ℕ) (reg : Fin r → ℕ) :
    (clearAll r).Terminates reg (fun _ ↦ 0) := by
  simpa [Terminates, show (⟨r - r, by omega⟩ : Fin (r + 1)) = 0 from Fin.ext (by simp)] using
    exists_run_clearAll_from r le_rfl reg (fun j hj ↦ by omega)

/-- Add register `src` into `dst` while clearing `src` to `0` (assuming `src ≠ dst`). -/
def addMoveReg {r : ℕ} (src dst : Fin r) : Program 2 r := loopWhileNonzero src (incReg dst)

theorem terminates_addMoveReg {r : ℕ} {src dst : Fin r} (hne : src ≠ dst) (reg : Fin r → ℕ) :
    (addMoveReg src dst).Terminates reg
      (Function.update (Function.update reg dst (reg dst + reg src)) src 0) := by
  let F : ℕ → Fin r → ℕ := fun d ↦
    Function.update (Function.update reg dst (reg dst + (reg src - d))) src d
  have h : (loopWhileNonzero src (incReg dst)).Terminates (F (reg src)) (F 0) :=
    terminates_loopWhileNonzero (F := F) (n := reg src) (fun d _ ↦ by simp [F]) (fun d hd ↦ by
      have hstep := terminates_incReg dst (Function.update (F (d + 1)) src d)
      have hsub : reg src - (d + 1) + 1 = reg src - d := by omega
      rwa [show Function.update (Function.update (F (d + 1)) src d) dst
          (Function.update (F (d + 1)) src d dst + 1) = F d by
        ext k; rcases eq_or_ne k src with rfl | hks
        · simp [F, hne]
        · rcases eq_or_ne k dst with rfl | hkd
          · simp [F, hne.symm, Nat.add_assoc, hsub]
          · simp [F, hks, hkd]] at hstep)
  rw [show F (reg src) = reg by
    ext k; rcases eq_or_ne k src with rfl | hks
    · simp [F]
    · rcases eq_or_ne k dst with rfl | hkd
      · simp [F, hne.symm]
      · simp [F, hks, hkd]] at h
  simpa [addMoveReg, F] using h

/-- Move register `src` into `dst`, overwriting `dst` and clearing `src` to `0`
(assuming `src ≠ dst`). -/
def moveReg {r : ℕ} (src dst : Fin r) : Program 3 r := (clearReg dst).seq (addMoveReg src dst)

theorem terminates_moveReg {r : ℕ} {src dst : Fin r} (hne : src ≠ dst) (reg : Fin r → ℕ) :
    (moveReg src dst).Terminates reg
      (Function.update (Function.update reg dst (reg src)) src 0) := by
  have h2 := terminates_addMoveReg hne (Function.update reg dst 0)
  rw [show Function.update (Function.update (Function.update reg dst 0) dst
        (Function.update reg dst 0 dst + Function.update reg dst 0 src)) src 0 =
      Function.update (Function.update reg dst (reg src)) src 0 by
    ext k; rcases eq_or_ne k src with rfl | hks
    · simp
    · rcases eq_or_ne k dst with rfl | hkd
      · simp [hne]
      · simp [hks, hkd]] at h2
  exact terminates_seq (terminates_clearReg dst reg) h2

/-- Copy register `src` into `dst` using scratch `tmp` (pairwise distinct), leaving `tmp = 0`. -/
def copyReg {r : ℕ} (src dst tmp : Fin r) : Program 7 r :=
  ((((clearReg dst).seq (clearReg tmp)).seq
      (loopWhileNonzero src ((incReg dst).seq (incReg tmp)))).seq
    (addMoveReg tmp src))

theorem terminates_copyReg {r : ℕ} {src dst tmp : Fin r}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (reg : Fin r → ℕ) :
    (copyReg src dst tmp).Terminates reg
      (Function.update (Function.update reg dst (reg src)) tmp 0) := by
  let reg₁ := Function.update (Function.update reg dst 0) tmp 0
  have hclear : ((clearReg dst).seq (clearReg tmp)).Terminates reg reg₁ :=
    terminates_seq (terminates_clearReg dst reg)
      (terminates_clearReg tmp (Function.update reg dst 0))
  let F : ℕ → Fin r → ℕ := fun d ↦
    Function.update (Function.update (Function.update reg dst (reg src - d)) tmp (reg src - d))
      src d
  have hloop :
      (loopWhileNonzero src ((incReg dst).seq (incReg tmp))).Terminates (F (reg src)) (F 0) :=
    terminates_loopWhileNonzero (F := F) (n := reg src) (fun d _ ↦ by simp [F]) (fun d hd ↦ by
      let base := Function.update (F (d + 1)) src d
      have hcomp := terminates_seq (terminates_incReg dst base)
        (terminates_incReg tmp (Function.update base dst (base dst + 1)))
      have hsub : reg src - (d + 1) + 1 = reg src - d := by omega
      rwa [show Function.update (Function.update base dst (base dst + 1)) tmp
          (Function.update base dst (base dst + 1) tmp + 1) = F d by
        ext k; rcases eq_or_ne k src with rfl | hks
        · simp [base, F, hsd, hst]
        · rcases eq_or_ne k tmp with rfl | hkt
          · simp [base, F, hst.symm, hdt.symm, hsub]
          · rcases eq_or_ne k dst with rfl | hkd
            · simp [base, F, hsd.symm, hdt, hsub]
            · simp [base, F, hks, hkt, hkd]] at hcomp)
  rw [show F (reg src) = reg₁ by
    ext k; rcases eq_or_ne k src with rfl | hks
    · simp [F, reg₁, hsd, hst]
    · rcases eq_or_ne k tmp with rfl | hkt
      · simp [F, reg₁, hst.symm]
      · rcases eq_or_ne k dst with rfl | hkd
        · simp [F, reg₁, hsd.symm, hdt]
        · simp [F, reg₁, hks, hkt, hkd]] at hloop
  have hrestore := terminates_addMoveReg hst.symm (F 0)
  rw [show Function.update (Function.update (F 0) src (F 0 src + F 0 tmp)) tmp 0 =
      Function.update (Function.update reg dst (reg src)) tmp 0 by
    ext k; rcases eq_or_ne k tmp with rfl | hkt
    · simp
    · rcases eq_or_ne k src with rfl | hks
      · simp [F, hkt, hst.symm, hsd]
      · rcases eq_or_ne k dst with rfl | hkd
        · simp [F, hsd.symm, hdt]
        · simp [F, hkt, hks, hkd]] at hrestore
  exact terminates_seq (terminates_seq hclear hloop) hrestore

end Program

/-! ### Compilation of `Nat.Primrec'` functions -/

/-- Canonical input register state placing `v : List.Vector ℕ n` in registers `0, ..., n - 1`
and `0` in output register `n` and all `s` scratch registers `n + 1, ..., n + s`. -/
def inputConfig {n : ℕ} (s : ℕ) (v : List.Vector ℕ n) : Fin (n + s + 1) → ℕ :=
  fun i ↦ if h : i.val < n then v.get ⟨i.val, h⟩ else 0

/-- Canonical output register state placing `v` in `0, ..., n - 1`, `y` in `n`, and `0` in all
`s` scratch registers. -/
def outputConfig {n : ℕ} (s : ℕ) (v : List.Vector ℕ n) (y : ℕ) : Fin (n + s + 1) → ℕ :=
  Function.update (inputConfig s v) ⟨n, by omega⟩ y

@[simp, grind =] theorem inputConfig_lt {n s : ℕ} (v : List.Vector ℕ n) (i : Fin (n + s + 1))
    (hi : i.val < n) : inputConfig s v i = v.get ⟨i.val, hi⟩ := by simp [inputConfig, hi]

@[simp, grind =] theorem inputConfig_ge {n s : ℕ} (v : List.Vector ℕ n) (i : Fin (n + s + 1))
    (hi : n ≤ i.val) : inputConfig s v i = 0 := by simp [inputConfig, Nat.not_lt.2 hi]

@[simp, grind =] theorem outputConfig_out {n s : ℕ} (v : List.Vector ℕ n) (y : ℕ) :
    outputConfig s v y ⟨n, by omega⟩ = y := by simp [outputConfig]

@[simp] theorem outputConfig_lt {n s : ℕ} (v : List.Vector ℕ n) (y : ℕ) (i : Fin (n + s + 1))
    (hi : i.val < n) : outputConfig s v y i = v.get ⟨i.val, hi⟩ := by
  simp [outputConfig, Fin.ne_of_val_ne (j := ⟨n, by omega⟩) (show i.val ≠ n by omega), hi]

@[simp] theorem outputConfig_gt {n s : ℕ} (v : List.Vector ℕ n) (y : ℕ) (i : Fin (n + s + 1))
    (hi : n < i.val) : outputConfig s v y i = 0 := by
  simp [outputConfig, Fin.ne_of_val_ne (j := ⟨n, by omega⟩) (show i.val ≠ n by omega),
    inputConfig_ge v i (Nat.le_of_lt hi)]

/-- A register machine `M : Program m (n + s + 1)` computes `f : List.Vector ℕ n → ℕ` if it
terminates from `inputConfig s v` at `outputConfig s v (f v)` for every input vector `v`. -/
def Program.Computes {m n s : ℕ} (M : Program m (n + s + 1)) (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ v : List.Vector ℕ n, M.Terminates (inputConfig s v) (outputConfig s v (f v))

@[grind =] theorem Program.computes_iff {m n s : ℕ} (M : Program m (n + s + 1))
    (f : List.Vector ℕ n → ℕ) :
    M.Computes f ↔ ∀ v : List.Vector ℕ n, M.Terminates (inputConfig s v) (outputConfig s v (f v)) :=
  Iff.rfl

/-- Running a compiled program `M` computing `f` through an injective register map `ρ` writes
`f v` to `ρ ⟨n, _⟩` and leaves every other register unchanged, provided the input registers hold
`v` and the output/scratch registers start at `0`. -/
theorem Program.Computes.terminates_mapRegs {m n s R : ℕ} {M : Program m (n + s + 1)}
    {f : List.Vector ℕ n → ℕ} (hM : M.Computes f)
    {ρ : Fin (n + s + 1) → Fin R} (hρ : Function.Injective ρ)
    {v : List.Vector ℕ n} {reg : Fin R → ℕ}
    (hin : ∀ i : Fin n, reg (ρ ⟨i.val, by omega⟩) = v.get i)
    (hzero : ∀ i : Fin (n + s + 1), n ≤ i.val → reg (ρ i) = 0) :
    (M.mapRegs ρ).Terminates reg (Function.update reg (ρ ⟨n, by omega⟩) (f v)) := by
  have hcomp : reg ∘ ρ = inputConfig s v := by
    ext i; by_cases h : i.val < n
    · simpa [inputConfig, h] using hin ⟨i.val, h⟩
    · simpa [inputConfig, h] using hzero i (Nat.not_lt.1 h)
  refine Program.terminates_mapRegs hρ (by rw [hcomp]; exact hM v) (fun i ↦ ?_) (fun j hj ↦ ?_)
  · by_cases hi : i = ⟨n, by omega⟩
    · subst hi; simp
    · rw [Function.update_of_ne (hρ.ne hi), outputConfig, Function.update_of_ne hi]
      exact congrFun hcomp i
  · rw [Function.update_of_ne (fun h ↦ hj ⟨⟨n, by omega⟩, h.symm⟩)]

private theorem exists_bound_fin {b : ℕ} (s : Fin b → ℕ) : ∃ S : ℕ, ∀ i : Fin b, s i ≤ S := by
  induction b with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ b ih =>
    obtain ⟨S, hS⟩ := ih fun i ↦ s i.castSucc
    refine ⟨max S (s (Fin.last b)), Fin.lastCases (Nat.le_max_right _ _)
      (fun i ↦ (hS i).trans (Nat.le_max_left _ _))⟩

private def compRegMapG {a b sgi S : ℕ} (i : Fin b) (hsg : sgi ≤ S) :
    Fin (a + sgi + 1) → Fin (a + (b + S) + 1) := fun j ↦
  ⟨if j.val < a then j.val else if j.val = a then a + 1 + i.val else a + 1 + b + (j.val - (a + 1)),
    by have := j.isLt; have := i.isLt; split_ifs <;> omega⟩

private theorem compRegMapG_injective {a b sgi S : ℕ} (i : Fin b) (hsg : sgi ≤ S) :
    Function.Injective (compRegMapG (a := a) i hsg) := by
  intro j₁ j₂ h; have hv := congrArg Fin.val h; dsimp only [compRegMapG] at hv
  apply Fin.ext; have := j₁.isLt; have := j₂.isLt; have := i.isLt; split_ifs at hv <;> omega

private def compRegMapF {a b sf S : ℕ} (hsf : sf ≤ S) :
    Fin (b + sf + 1) → Fin (a + (b + S) + 1) := fun j ↦
  ⟨if j.val < b then a + 1 + j.val else if j.val = b then a else a + 1 + b + (j.val - (b + 1)),
    by have := j.isLt; split_ifs <;> omega⟩

private theorem compRegMapF_injective {a b sf S : ℕ} (hsf : sf ≤ S) :
    Function.Injective (compRegMapF (a := a) (b := b) hsf) := by
  intro j₁ j₂ h; have hv := congrArg Fin.val h; dsimp only [compRegMapF] at hv
  apply Fin.ext; have := j₁.isLt; have := j₂.isLt; split_ifs at hv <;> omega

private theorem exists_computes_comp {a b : ℕ} {f : List.Vector ℕ b → ℕ}
    {g : Fin b → List.Vector ℕ a → ℕ}
    (hf : ∃ (mf sf : ℕ) (Mf : Program mf (b + sf + 1)), Mf.Computes f)
    (hg : ∀ i : Fin b, ∃ (mg sg : ℕ) (Mg : Program mg (a + sg + 1)), Mg.Computes (g i)) :
    ∃ (m s : ℕ) (M : Program m (a + s + 1)),
      M.Computes fun v ↦ f (List.Vector.ofFn fun i ↦ g i v) := by
  classical
  obtain ⟨mf, sf, Mf, hMf⟩ := hf; choose mg sg Mg hMg using hg
  obtain ⟨Sg, hSg⟩ := exists_bound_fin sg
  let S := max Sg sf; let s := b + S; let R := a + s + 1
  let midCfg (k : ℕ) (v : List.Vector ℕ a) : Fin R → ℕ := fun j ↦
    if h₁ : j.val < a then v.get ⟨j.val, h₁⟩
    else if a + 1 ≤ j.val ∧ j.val < a + 1 + k then
      if h₃ : j.val - (a + 1) < b then g ⟨j.val - (a + 1), h₃⟩ v else 0
    else 0
  have hmid_zero (k : ℕ) (v : List.Vector ℕ a) (j : Fin R) (h1 : a ≤ j.val)
      (h2 : j.val = a ∨ a + 1 + k ≤ j.val) : midCfg k v j = 0 := by
    simp only [midCfg, Nat.not_lt.2 h1, ↓reduceDIte,
      show ¬ (a + 1 ≤ j.val ∧ j.val < a + 1 + k) by omega, ↓reduceIte]
  have hprefix : ∀ k (hk : k ≤ b), ∃ (mk : ℕ) (Mk : Program mk R),
      ∀ v : List.Vector ℕ a, Mk.Terminates (inputConfig s v) (midCfg k v) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨0, Program.empty R, fun v ↦ ?_⟩
      rw [show midCfg 0 v = inputConfig s v by
        ext j; by_cases hj : j.val < a <;> simp [midCfg, inputConfig, hj]]
      exact Program.terminates_empty R (inputConfig s v)
    | succ k ih =>
      intro hk; obtain ⟨mk, Mk, hMk⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin b := ⟨k, hk⟩
      let hle : sg idx ≤ S := (hSg idx).trans (Nat.le_max_left _ _)
      refine ⟨mk + mg idx, Mk.seq ((Mg idx).mapRegs (compRegMapG idx hle)), fun v ↦ ?_⟩
      have hstep := (hMg idx).terminates_mapRegs (compRegMapG_injective idx hle)
        (reg := midCfg k v) (v := v) (fun i ↦ by simp [compRegMapG, midCfg, i.isLt])
        (fun j hj ↦ hmid_zero k v _ (by dsimp only [compRegMapG]; split_ifs <;> omega)
          (by dsimp only [compRegMapG]; split_ifs <;> right <;> simp [idx] <;> omega))
      rw [show Function.update (midCfg k v) (compRegMapG idx hle ⟨a, by omega⟩) (g idx v) =
          midCfg (k + 1) v by
        ext j; rw [show compRegMapG idx hle ⟨a, by omega⟩ = ⟨a + 1 + k, by omega⟩ from
          Fin.ext (by simp [compRegMapG, idx])]
        by_cases hj : j.val = a + 1 + k
        · rw [show j = ⟨a + 1 + k, by omega⟩ from Fin.ext hj]
          simp [midCfg, idx, show ¬ (a + 1 + k < a) by omega, show k < b by omega]
        · rw [Function.update_of_ne (fun h ↦ hj (congrArg Fin.val h))]
          by_cases h1 : j.val < a
          · simp [midCfg, h1]
          · by_cases h2 : a + 1 ≤ j.val ∧ j.val < a + 1 + k
            · simp [midCfg, h1, h2, show a + 1 ≤ j.val ∧ j.val < a + 1 + (k + 1) by omega]
            · simp [midCfg, h1, h2, show ¬ (a + 1 ≤ j.val ∧ j.val < a + 1 + (k + 1)) by omega]]
        at hstep
      exact Program.terminates_seq (hMk v) hstep
  obtain ⟨m1, M1, hM1⟩ := hprefix b le_rfl
  let hsf : sf ≤ S := Nat.le_max_right _ _
  let ρclr : Fin b → Fin R := fun j ↦ ⟨a + 1 + j.val, by omega⟩
  have hρclr : Function.Injective ρclr := fun j₁ j₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp only [ρclr] at this; omega)
  refine ⟨m1 + mf + b, s,
    (M1.seq (Mf.mapRegs (compRegMapF hsf))).seq ((Program.clearAll b).mapRegs ρclr), fun v ↦ ?_⟩
  let gv : List.Vector ℕ b := List.Vector.ofFn fun i ↦ g i v
  have hphase2 := hMf.terminates_mapRegs (compRegMapF_injective (a := a) hsf)
    (reg := midCfg b v) (v := gv)
    (fun i ↦ by simp [compRegMapF, i.isLt, midCfg, gv, show ¬ (a + 1 + i.val < a) by omega])
    (fun j hj ↦ hmid_zero b v _ (by dsimp only [compRegMapF]; split_ifs <;> omega)
      (by dsimp only [compRegMapF]; split_ifs <;> omega))
  rw [show compRegMapF (a := a) hsf ⟨b, by omega⟩ = ⟨a, by omega⟩ from
    Fin.ext (by simp [compRegMapF])] at hphase2
  let afterF := Function.update (midCfg b v) ⟨a, by omega⟩ (f gv)
  have hphase3 :
      ((Program.clearAll b).mapRegs ρclr).Terminates afterF (outputConfig s v (f gv)) := by
    refine Program.terminates_mapRegs hρclr (Program.terminates_clearAll b (afterF ∘ ρclr))
      (fun j ↦ outputConfig_gt v (f gv) (ρclr j) (by simp [ρclr]; omega)) (fun j hj ↦ ?_)
    by_cases hlt : j.val < a
    · simp [afterF, Fin.ne_of_val_ne (j := ⟨a, by omega⟩) (show j.val ≠ a by omega), midCfg, hlt]
    · by_cases heq : j.val = a
      · rw [show j = ⟨a, by omega⟩ from Fin.ext heq]; simp [afterF]
      · have hge_b : a + 1 + b ≤ j.val := by
          by_contra hltb
          exact hj ⟨⟨j.val - (a + 1), by omega⟩, Fin.ext (by simp only [ρclr]; omega)⟩
        rw [outputConfig_gt v (f gv) j (by omega)]
        simp only [afterF,
          Function.update_of_ne (Fin.ne_of_val_ne (j := ⟨a, by omega⟩) (show j.val ≠ a by omega))]
        exact (hmid_zero b v j (by omega) (Or.inr hge_b)).symm
  exact Program.terminates_seq (Program.terminates_seq (hM1 v) hphase2) hphase3

private def precRegMapF {n sf S : ℕ} (hsf : sf ≤ S) :
    Fin (n + sf + 1) → Fin (n + 1 + (3 + S) + 1) := fun j ↦
  ⟨if j.val < n then j.val + 1 else if j.val = n then n + 1 else n + 5 + (j.val - (n + 1)),
    by have := j.isLt; split_ifs <;> omega⟩

private theorem precRegMapF_injective {n sf S : ℕ} (hsf : sf ≤ S) :
    Function.Injective (precRegMapF (n := n) hsf) := by
  intro j₁ j₂ h; have hv := congrArg Fin.val h; dsimp only [precRegMapF] at hv
  apply Fin.ext; have := j₁.isLt; have := j₂.isLt; split_ifs at hv <;> omega

private def precRegMapG {n sg S : ℕ} (hsg : sg ≤ S) :
    Fin (n + 2 + sg + 1) → Fin (n + 1 + (3 + S) + 1) := fun j ↦
  ⟨if j.val = 0 then n + 3 else if j.val = 1 then n + 1 else if j.val < n + 2 then j.val - 1
    else if j.val = n + 2 then n + 4 else n + 5 + (j.val - (n + 3)),
    by have := j.isLt; split_ifs <;> omega⟩

private theorem precRegMapG_injective {n sg S : ℕ} (hsg : sg ≤ S) :
    Function.Injective (precRegMapG (n := n) hsg) := by
  intro j₁ j₂ h; have hv := congrArg Fin.val h; dsimp only [precRegMapG] at hv
  apply Fin.ext; have := j₁.isLt; have := j₂.isLt; split_ifs at hv <;> omega

private theorem exists_computes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : ∃ (mf sf : ℕ) (Mf : Program mf (n + sf + 1)), Mf.Computes f)
    (hg : ∃ (mg sg : ℕ) (Mg : Program mg (n + 2 + sg + 1)), Mg.Computes g) :
    ∃ (m s : ℕ) (M : Program m (n + 1 + s + 1)),
      M.Computes fun v : List.Vector ℕ (n + 1) ↦
        v.head.rec (f v.tail) fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail) := by
  obtain ⟨mf, sf, Mf, hMf⟩ := hf; obtain ⟨mg, sg, Mg, hMg⟩ := hg
  let S := max sf sg; let s := 3 + S; let R := n + 1 + s + 1
  let r0 : Fin R := ⟨0, by omega⟩; let rIH : Fin R := ⟨n + 1, by omega⟩
  let rRem : Fin R := ⟨n + 2, by omega⟩; let rY : Fin R := ⟨n + 3, by omega⟩
  let rTmp : Fin R := ⟨n + 4, by omega⟩
  let hsf : sf ≤ S := Nat.le_max_left sf sg; let hsg : sg ≤ S := Nat.le_max_right sf sg
  let body :=
    ((Mg.mapRegs (precRegMapG (n := n) hsg)).seq (Program.moveReg rTmp rIH)).seq (Program.incReg rY)
  let prog := (((Program.copyReg r0 rRem rTmp).seq (Mf.mapRegs (precRegMapF (n := n) hsf))).seq
      (Program.loopWhileNonzero rRem body)).seq (Program.clearReg rY)
  refine ⟨_, s, prog, fun v ↦ ?_⟩
  let recVal : ℕ → ℕ := fun y ↦ y.rec (f v.tail) fun k ih ↦ g (k ::ᵥ ih ::ᵥ v.tail)
  let st (ih rem y tmp : ℕ) : Fin R → ℕ := fun j ↦
    if h : j.val < n + 1 then v.get ⟨j.val, h⟩ else if j.val = n + 1 then ih
    else if j.val = n + 2 then rem else if j.val = n + 3 then y
    else if j.val = n + 4 then tmp else 0
  have hst_ge (ih rem y tmp : ℕ) (k : Fin R) (hk : n + 5 ≤ k.val) : st ih rem y tmp k = 0 := by
    simp only [st]; split_ifs <;> first | rfl | omega
  have hst_ih (ih ih' rem y tmp : ℕ) :
      Function.update (st ih rem y tmp) rIH ih' = st ih' rem y tmp := by
    ext j; by_cases h : j.val = n + 1
    · rw [show j = rIH from Fin.ext h]; simp [st, rIH]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne h)]; simp [st, h]
  have hst_rem (ih rem rem' y tmp : ℕ) :
      Function.update (st ih rem y tmp) rRem rem' = st ih rem' y tmp := by
    ext j; by_cases h : j.val = n + 2
    · rw [show j = rRem from Fin.ext h]; simp [st, rRem]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne h)]; simp [st, h]
  have hst_y (ih rem y y' tmp : ℕ) :
      Function.update (st ih rem y tmp) rY y' = st ih rem y' tmp := by
    ext j; by_cases h : j.val = n + 3
    · rw [show j = rY from Fin.ext h]; simp [st, rY]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne h)]; simp [st, h]
  have hst_tmp (ih rem y tmp tmp' : ℕ) :
      Function.update (st ih rem y tmp) rTmp tmp' = st ih rem y tmp' := by
    ext j; by_cases h : j.val = n + 4
    · rw [show j = rTmp from Fin.ext h]; simp [st, rTmp]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne h)]; simp [st, h]
  have hst0 : st 0 0 0 0 = inputConfig s v := by
    ext j; by_cases h : j.val < n + 1 <;> simp [st, inputConfig, h]
  have h1 : (Program.copyReg r0 rRem rTmp).Terminates (inputConfig s v) (st 0 v.head 0 0) := by
    rw [← hst0]
    have hcopy := Program.terminates_copyReg (src := r0) (dst := rRem) (tmp := rTmp)
      (Fin.ne_of_val_ne (by simp [r0, rRem])) (Fin.ne_of_val_ne (by simp [r0, rTmp]))
      (Fin.ne_of_val_ne (by simp [rRem, rTmp])) (st 0 0 0 0)
    rwa [show st 0 0 0 0 r0 = v.head by simp [st, r0, List.Vector.get_zero], hst_rem, hst_tmp]
      at hcopy
  have h2 : (Mf.mapRegs (precRegMapF (n := n) hsf)).Terminates
      (st 0 v.head 0 0) (st (recVal 0) v.head 0 0) := by
    have hstep := hMf.terminates_mapRegs (precRegMapF_injective (n := n) hsf)
      (reg := st 0 v.head 0 0) (v := v.tail)
      (fun i ↦ by
        have hlt : (precRegMapF (n := n) hsf ⟨i.val, by omega⟩).val < n + 1 := by
          dsimp only [precRegMapF]; simp [i.isLt]
        simp only [st, hlt, ↓reduceDIte]
        rw [show (⟨(precRegMapF (n :=
          n) hsf ⟨i.val, by omega⟩).val, hlt⟩ : Fin (n + 1)) = i.succ from
          Fin.ext (by simp [precRegMapF, i.isLt])]; exact (List.Vector.get_tail_succ v i).symm)
      (fun j hj ↦ by
        by_cases hjn : j.val = n
        · simp [precRegMapF, hjn, st]
        · exact hst_ge _ _ _ _ _ (by dsimp only [precRegMapF]; split_ifs <;> omega))
    rwa [show precRegMapF (n := n) hsf ⟨n, by omega⟩ = rIH from
      Fin.ext (by simp [precRegMapF, rIH]), hst_ih] at hstep
  let F : ℕ → Fin R → ℕ := fun d ↦ st (recVal (v.head - d)) d (v.head - d) 0
  have h3 : (Program.loopWhileNonzero rRem body).Terminates (F v.head) (F 0) :=
    Program.terminates_loopWhileNonzero (F := F) (n := v.head)
      (fun d _ ↦ by simp [F, st, rRem]) (fun d hd ↦ by
        let y := v.head - (d + 1); have hy_succ : v.head - d = y + 1 := by omega
        change body.Terminates (Function.update (st (recVal y) (d + 1) y 0) rRem d) (F d)
        rw [hst_rem]
        let argVec : List.Vector ℕ (n + 2) := y ::ᵥ recVal y ::ᵥ v.tail
        have hG : (Mg.mapRegs (precRegMapG (n := n) hsg)).Terminates (st (recVal y) d y 0)
            (st (recVal y) d y (g argVec)) := by
          have hstep := hMg.terminates_mapRegs (precRegMapG_injective (n := n) hsg)
            (reg := st (recVal y) d y 0) (v := argVec)
            (fun i ↦ by
              by_cases h0 : i.val = 0
              · rw [show i = 0 from Fin.ext h0]; simp [precRegMapG, st, argVec]
              · by_cases h1 : i.val = 1
                · rw [show i = Fin.succ (0 : Fin (n + 1)) from Fin.ext h1]
                  simp [precRegMapG, st, argVec]; rfl
                · have hk : i.val - 2 < n := by omega
                  have hlt : (precRegMapG (n := n) hsg ⟨i.val, by omega⟩).val < n + 1 := by
                    dsimp only [precRegMapG]; simp [h0, h1, i.isLt]; omega
                  simp only [st, hlt, ↓reduceDIte]
                  rw [show (⟨(precRegMapG (n := n) hsg ⟨i.val, by omega⟩).val, hlt⟩ : Fin (n + 1)) =
                      Fin.succ ⟨i.val - 2, hk⟩ from
                        Fin.ext (by simp [precRegMapG, h0, h1, i.isLt]; omega),
                    show argVec.get i = argVec.get (Fin.succ (Fin.succ ⟨i.val - 2, hk⟩)) from
                      congrArg argVec.get (Fin.ext (by simp; omega))]
                  simp only [argVec, List.Vector.get_cons_succ]
                  exact (List.Vector.get_tail_succ v ⟨i.val - 2, hk⟩).symm)
            (fun j hj ↦ by
              by_cases hj2 : j.val = n + 2
              · simp [precRegMapG, hj2, st, show n + 2 ≠ 1 by omega]
              · exact hst_ge _ _ _ _ _ (by dsimp only [precRegMapG]; split_ifs <;> omega))
          rwa [show precRegMapG (n := n) hsg ⟨n + 2, by omega⟩ = rTmp from
            Fin.ext (by simp [precRegMapG, rTmp, show n + 2 ≠ 1 by omega]), hst_tmp] at hstep
        have hMove : (Program.moveReg rTmp rIH).Terminates
            (st (recVal y) d y (g argVec)) (st (recVal (y + 1)) d y 0) := by
          have hm := Program.terminates_moveReg (src := rTmp) (dst := rIH)
            (Fin.ne_of_val_ne (by simp [rTmp, rIH])) (st (recVal y) d y (g argVec))
          rwa [show st (recVal y) d y (g argVec) rTmp = g argVec by simp [st, rTmp],
            hst_ih, hst_tmp] at hm
        have hInc : (Program.incReg rY).Terminates (st (recVal (y + 1)) d y 0) (F d) := by
          have hi := Program.terminates_incReg rY (st (recVal (y + 1)) d y 0)
          rwa [show st (recVal (y + 1)) d y 0 rY = y by simp [st, rY], hst_y,
            show st (recVal (y + 1)) d (y + 1) 0 = F d by simp [F, hy_succ]] at hi
        exact Program.terminates_seq (Program.terminates_seq hG hMove) hInc)
  have h4 : (Program.clearReg rY).Terminates (F 0) (outputConfig s v (recVal v.head)) := by
    have hc := Program.terminates_clearReg rY (F 0)
    rwa [show Function.update (F 0) rY 0 = outputConfig s v (recVal v.head) by
      simp only [F, Nat.sub_zero]; rw [hst_y, outputConfig, ← hst0, hst_ih]] at hc
  rw [show F v.head = st (recVal 0) v.head 0 0 by simp [F]] at h3
  exact Program.terminates_seq (Program.terminates_seq (Program.terminates_seq h1 h2) h3) h4

/-- **Primitive recursive compilation**: every vector primitive recursive function
`f : List.Vector ℕ n → ℕ` (`Nat.Primrec' f`) is computed by a deterministic register machine
preserving its `n` input registers and restoring all scratch registers to `0`. -/
theorem exists_computes_of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∃ (m s : ℕ) (M : Program m (n + s + 1)), M.Computes f := by
  induction hf with
  | zero =>
    refine ⟨0, 0, Program.empty 1, fun v ↦ ?_⟩
    rw [show outputConfig 0 v 0 = inputConfig 0 v by
      ext j; fin_cases j; simp [outputConfig, inputConfig]]
    exact Program.terminates_empty 1 (inputConfig 0 v)
  | succ =>
    refine ⟨8, 1, (Program.copyReg 0 1 2).seq (Program.incReg 1), fun v ↦ ?_⟩
    let c := Function.update (Function.update (inputConfig 1 v) 1 (inputConfig 1 v 0)) 2 0
    have h1 := Program.terminates_copyReg (r := 3) (src := 0) (dst := 1) (tmp := 2)
      (by decide) (by decide) (by decide) (inputConfig 1 v)
    have h2 := Program.terminates_incReg (r := 3) 1 c
    rw [show Function.update c 1 (c 1 + 1) = outputConfig 1 v (v.head + 1) by
      ext j; fin_cases j <;> simp [c, outputConfig, inputConfig, List.Vector.get_zero]] at h2
    exact Program.terminates_seq h1 h2
  | @get n i =>
    let rSrc : Fin (n + 1 + 1) := ⟨i.val, by omega⟩; let rOut : Fin (n + 1 + 1) := ⟨n, by omega⟩
    let rTmp : Fin (n + 1 + 1) := ⟨n + 1, by omega⟩
    refine ⟨7, 1, Program.copyReg rSrc rOut rTmp, fun v ↦ ?_⟩
    have hcopy := Program.terminates_copyReg (src := rSrc) (dst := rOut) (tmp := rTmp)
      (Fin.ne_of_val_ne (by simp [rSrc, rOut]; omega))
      (Fin.ne_of_val_ne (by simp [rSrc, rTmp]; omega))
      (Fin.ne_of_val_ne (by simp [rOut, rTmp])) (inputConfig 1 v)
    rwa [show Function.update (Function.update (inputConfig 1 v) rOut (inputConfig 1 v rSrc))
        rTmp 0 = outputConfig 1 v (v.get i) by
      ext j; by_cases hjT : j = rTmp
      · subst hjT; simp [outputConfig_gt v (v.get i) rTmp (by simp [rTmp])]
      · by_cases hjO : j = rOut
        · subst hjO; rw [Function.update_of_ne hjT]; simp [rSrc, rOut, outputConfig]
        · simp [hjT, hjO, rOut, outputConfig]] at hcopy
  | comp _ _ _ ihf ihg => exact exists_computes_comp ihf ihg
  | prec _ _ ihf ihg => exact exists_computes_prec ihf ihg

/-! ### Unbounded search and `REPred` realization -/

section
open Program

private def searchStep {mf sf : ℕ} (Mf : Program mf (2 + sf + 1)) :
    Program (mf + 3) (2 + sf + 1) :=
  Fin.addCases (fun i ↦ (Mf i).mapStates (castLeft 3)) fun j : Fin 3 ↦
    match j with
    | ⟨0, _⟩ => .jzdec ⟨2, by omega⟩ (Fin.last (mf + 3)) ⟨mf + 1, by omega⟩
    | ⟨1, _⟩ => .jzdec ⟨2, by omega⟩ ⟨mf + 2, by omega⟩ ⟨mf + 1, by omega⟩
    | ⟨2, _⟩ => .inc ⟨1, by omega⟩ 0

private theorem searchStep_q0 {mf sf : ℕ} (Mf : Program mf (2 + sf + 1)) :
    searchStep Mf (Fin.natAdd mf ⟨0, by omega⟩) =
      .jzdec ⟨2, by omega⟩ (Fin.last (mf + 3)) ⟨mf + 1, by omega⟩ := by
  rw [searchStep, Fin.addCases_right]

private theorem searchStep_q1 {mf sf : ℕ} (Mf : Program mf (2 + sf + 1)) :
    searchStep Mf (Fin.natAdd mf ⟨1, by omega⟩) =
      .jzdec ⟨2, by omega⟩ ⟨mf + 2, by omega⟩ ⟨mf + 1, by omega⟩ := by
  rw [searchStep, Fin.addCases_right]

private theorem searchStep_q2 {mf sf : ℕ} (Mf : Program mf (2 + sf + 1)) :
    searchStep Mf (Fin.natAdd mf ⟨2, by omega⟩) = .inc ⟨1, by omega⟩ 0 := by
  rw [searchStep, Fin.addCases_right]

private theorem run_searchStep_Mf {mf sf : ℕ} {Mf : Program mf (2 + sf + 1)}
    {reg reg' : Fin (2 + sf + 1) → ℕ} (h : Mf.Terminates reg reg') :
    ∃ k : ℕ, (searchStep Mf).run k (0, reg) = ((Fin.natAdd mf ⟨0, by omega⟩).castSucc, reg') := by
  obtain ⟨k, hk, hne⟩ := h.exists_minimal
  have hrun := run_of_embed (M₁ := Mf) (M₂ := searchStep Mf)
    (castLeft 3) (Fin.castAdd 3) (castLeft_castSucc 3) (fun i ↦ by simp [searchStep]) hne
  refine ⟨k, ?_⟩
  rw [← castLeft_zero mf 3, hrun, hk]; exact Prod.ext (Fin.ext (by simp [castLeft])) rfl

private theorem run_searchStep_clear_out {mf sf : ℕ} (Mf : Program mf (2 + sf + 1))
    (reg : Fin (2 + sf + 1) → ℕ) :
    (searchStep Mf).run (reg ⟨2, by omega⟩ + 1) (⟨mf + 1, by omega⟩, reg) =
      (⟨mf + 2, by omega⟩, Function.update reg ⟨2, by omega⟩ 0) := by
  have hq1 : (⟨mf + 1, by omega⟩ : Fin (mf + 3 + 1)) = (Fin.natAdd mf ⟨1, by omega⟩).castSucc :=
    Fin.ext rfl
  generalize hd : reg ⟨2, by omega⟩ = d
  induction d generalizing reg with
  | zero =>
    have hs := step_castSucc_jzdec_zero (searchStep Mf) (searchStep_q1 Mf) hd
    rw [hq1, Nat.zero_add, run_succ, stepOrStay_of_step hs, run_zero, ← hd, Function.update_eq_self]
  | succ d ih =>
    have hs := step_castSucc_jzdec_pos (searchStep Mf) (searchStep_q1 Mf) hd
    rw [hq1, run_succ, stepOrStay_of_step hs]
    have hrec := ih (Function.update reg ⟨2, by omega⟩ d) (Function.update_self _ d reg)
    rwa [show Function.update (Function.update reg ⟨2, by omega⟩ d) ⟨2, by omega⟩ 0 =
      Function.update reg ⟨2, by omega⟩ 0 by ext k; by_cases hk : k = ⟨2, by omega⟩ <;> simp [hk]]
      at hrec

private theorem searchStep_zero_halts {mf sf : ℕ} {f : ℕ → ℕ → ℕ}
    {Mf : Program mf (2 + sf + 1)}
    (hMf : Mf.Computes fun v : List.Vector ℕ 2 ↦ f v.head v.tail.head)
    {n w : ℕ} (h0 : f n w = 0) :
    (searchStep Mf).Terminates (inputConfig sf (n ::ᵥ w ::ᵥ List.Vector.nil))
      (inputConfig sf (n ::ᵥ w ::ᵥ List.Vector.nil)) := by
  let v : List.Vector ℕ 2 := n ::ᵥ w ::ᵥ List.Vector.nil
  obtain ⟨k, hL⟩ := run_searchStep_Mf (by
    have h := hMf v
    rwa [show outputConfig sf v ((fun v ↦ f v.head v.tail.head) v) = inputConfig sf v by
      dsimp only; rw [show f v.head v.tail.head = 0 by simpa [v] using h0]
      ext j; by_cases hj : j = ⟨2, by omega⟩ <;> simp [outputConfig, inputConfig, hj]] at h)
  have hs0 := step_castSucc_jzdec_zero (searchStep Mf) (searchStep_q0 Mf)
    (inputConfig_ge v ⟨2, by omega⟩ le_rfl)
  exact ⟨k + 1, by rw [run_add, hL, run_succ, stepOrStay_of_step hs0, run_zero]⟩

private theorem searchStep_pos_advances {mf sf : ℕ} {f : ℕ → ℕ → ℕ}
    {Mf : Program mf (2 + sf + 1)}
    (hMf : Mf.Computes fun v : List.Vector ℕ 2 ↦ f v.head v.tail.head)
    {n w : ℕ} (hpos : f n w ≠ 0) :
    ∃ t ≥ 1,
      (searchStep Mf).run t (0, inputConfig sf (n ::ᵥ w ::ᵥ List.Vector.nil)) =
        (0, inputConfig sf (n ::ᵥ (w + 1) ::ᵥ List.Vector.nil)) ∧
      ∀ j < t, ((searchStep Mf).run j (0, inputConfig sf (n ::ᵥ w ::ᵥ List.Vector.nil))).1 ≠
        Fin.last (mf + 3) := by
  let v : List.Vector ℕ 2 := n ::ᵥ w ::ᵥ List.Vector.nil
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  obtain ⟨k, hL⟩ := run_searchStep_Mf (by
    have h := hMf v
    rwa [show (fun v : List.Vector ℕ 2 ↦ f v.head v.tail.head) v = d + 1 by simpa [v] using hd]
      at h)
  have hs0 : (searchStep Mf).run 1
      ((Fin.natAdd mf ⟨0, by omega⟩).castSucc, outputConfig sf v (d + 1)) =
      (⟨mf + 1, by omega⟩, outputConfig sf v d) := by
    have h := step_castSucc_jzdec_pos (searchStep Mf) (searchStep_q0 Mf)
      (outputConfig_out v (d + 1))
    rw [show Function.update (outputConfig sf v (d + 1)) ⟨2, by omega⟩ d = outputConfig sf v d by
      ext j; by_cases hj : j = ⟨2, by omega⟩ <;> simp [outputConfig, hj]] at h
    rw [run_succ, stepOrStay_of_step h, run_zero]
  have hclr := run_searchStep_clear_out Mf (outputConfig sf v d)
  rw [outputConfig_out v d, show Function.update (outputConfig sf v d) ⟨2, by omega⟩ 0 =
      inputConfig sf v by
    ext j; by_cases hj : j = ⟨2, by omega⟩ <;> simp [outputConfig, inputConfig, hj]] at hclr
  have hs2 : (searchStep Mf).run 1 (⟨mf + 2, by omega⟩, inputConfig sf v) =
      (0, inputConfig sf (n ::ᵥ (w + 1) ::ᵥ List.Vector.nil)) := by
    have h := step_castSucc_inc (searchStep Mf) (searchStep_q2 Mf) (inputConfig sf v)
    rw [show Function.update (inputConfig sf v) ⟨1, by omega⟩
        (inputConfig sf v ⟨1, by omega⟩ + 1) =
        inputConfig sf (n ::ᵥ (w + 1) ::ᵥ List.Vector.nil) by
      ext j; by_cases hj1 : j = ⟨1, by omega⟩
      · subst hj1; simp [inputConfig, v]; rfl
      · by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0; simp [inputConfig, v]
        · have h0 : j.val ≠ 0 := Fin.val_ne_of_ne hj0; have h1 : j.val ≠ 1 := Fin.val_ne_of_ne hj1
          simp [hj1, inputConfig_ge _ j (by omega)]] at h
    rw [show (⟨mf + 2, by omega⟩ : Fin (mf + 3 + 1)) = (Fin.natAdd mf ⟨2, by omega⟩).castSucc from
      Fin.ext rfl, run_succ, stepOrStay_of_step h, run_zero]
  have htotal : (searchStep Mf).run (k + 1 + (d + 1) + 1) (0, inputConfig sf v) =
      (0, inputConfig sf (n ::ᵥ (w + 1) ::ᵥ List.Vector.nil)) := by
    rw [run_add (k₁ := k + 1 + (d + 1)), run_add (k₁ := k + 1), run_add (k₁ := k), hL, hs0, hclr,
      hs2]
  refine ⟨k + 1 + (d + 1) + 1, by omega, htotal, fun j hj hlast ↦ ?_⟩
  have hstay := run_eq_of_le (Prod.ext hlast rfl) (Nat.le_of_lt hj)
  rw [htotal] at hstay; have := congrArg Fin.val (congrArg Prod.fst hstay.symm); simp at this

end

end RegisterMachine

open RegisterMachine RegisterMachine.Program in
/-- **Register-machine characterization of recursively enumerable predicates**: every recursively
enumerable predicate `P : ℕ → Prop` (`REPred P`) is the zero-register halting set of a
deterministic register machine `M : RegisterMachine.Program m (r + 1)` started at `(0, n, 0, ...)`.
-/
theorem REPred.exists_registerMachine_haltsAtZero {P : ℕ → Prop} (hP : REPred P) :
    ∃ (m r : ℕ) (M : RegisterMachine.Program m (r + 1)),
      ∀ n : ℕ, P n ↔ M.HaltsAtZero (0, Fin.cons n (fun _ ↦ 0)) := by
  obtain ⟨r, hr, hrP⟩ := rePred_iff_exists_primrec₂_bool.1 hP
  let f : ℕ → ℕ → ℕ := fun n w ↦ cond (r n w) 0 1
  have hf_prim' : Nat.Primrec' (fun v : List.Vector ℕ 2 ↦ f v.head v.tail.head) :=
    Nat.Primrec'.prim_iff₂.2 (Primrec.cond hr (Primrec.const 0) (Primrec.const 1))
  obtain ⟨mf, sf, Mf, hMf⟩ := exists_computes_of_primrec' hf_prim'
  let R := 2 + sf + 1
  let M : Program (mf + 3 + R) (2 + sf + 1) := (searchStep Mf).seq (clearAll R)
  refine ⟨mf + 3 + R, 2 + sf, M, fun n ↦ ?_⟩
  let cfg (w : ℕ) : Fin (2 + sf + 1) → ℕ := inputConfig sf (n ::ᵥ w ::ᵥ List.Vector.nil)
  have hcfg0 : Fin.cons n (fun _ : Fin (2 + sf) ↦ 0) = cfg 0 := by
    ext j; refine Fin.cases (by simp [cfg, inputConfig]) (fun i ↦ ?_) j
    simp only [Fin.cons_succ, cfg, inputConfig]; split_ifs with hlt
    · have hi : i.val = 0 := by simp at hlt; omega
      rw [show (⟨i.succ.val, hlt⟩ : Fin 2) = 1 from Fin.ext (by simp [hi])]; rfl
    · rfl
  rw [hcfg0, hrP n]
  have hf_iff : ∀ w : ℕ, r n w = true ↔ f n w = 0 := fun w ↦ by simp only [f]; cases r n w <;> simp
  have hzero_halts : ∀ w : ℕ, f n w = 0 → M.HaltsAtZero (0, cfg w) := fun w hw ↦
    terminates_seq (searchStep_zero_halts hMf hw) (terminates_clearAll R (cfg w))
  have hpos_step : ∀ w : ℕ, f n w ≠ 0 → ∃ t ≥ 1, M.run t (0, cfg w) = (0, cfg (w + 1)) := by
    intro w hw; obtain ⟨t, ht, hrun, hne⟩ := searchStep_pos_advances hMf hw
    have hL := run_seq_left_of_ne_last (searchStep Mf) (clearAll R) hne
    rw [castLeft_zero] at hL; refine ⟨t, ht, ?_⟩
    rw [show M = (searchStep Mf).seq (clearAll R) from rfl, hL, hrun, castLeft_zero]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hhalt ↦ ?_⟩
  · have haux : ∀ d w : ℕ, f n (w + d) = 0 → M.HaltsAtZero (0, cfg w) := by
      intro d; induction d with
      | zero => exact hzero_halts
      | succ d ih =>
        intro w hw; by_cases h0 : f n w = 0
        · exact hzero_halts w h0
        · obtain ⟨t, _, hrun⟩ := hpos_step w h0
          rw [haltsAtZero_iff_of_run hrun]
          exact ih (w + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hw)
    exact haux w 0 (by simpa using (hf_iff w).1 hw)
  · by_contra hno
    have hne : ∀ w : ℕ, f n w ≠ 0 := fun w hw ↦ hno ⟨w, (hf_iff w).2 hw⟩
    have hreach : ∀ w : ℕ, ∃ T ≥ w, M.run T (0, cfg 0) = (0, cfg w) := by
      intro w; induction w with
      | zero => exact ⟨0, le_rfl, rfl⟩
      | succ w ih =>
        obtain ⟨T, hTw, hT⟩ := ih; obtain ⟨t, ht, hstep⟩ := hpos_step w (hne w)
        exact ⟨T + t, by omega, by rw [run_add, hT, hstep]⟩
    obtain ⟨k, hk⟩ := hhalt; obtain ⟨T, hTk, hT⟩ := hreach k
    have hstay := run_eq_of_le hk hTk
    rw [hT] at hstay; have hval := congrArg Fin.val (congrArg Prod.fst hstay); simp [R] at hval

/-! ### Concrete non-vacuity witness: even-number acceptor -/

namespace RegisterMachine
open Program

/-- Explicit 2-state, 1-register machine accepting precisely the even natural numbers. -/
def evenProg : Program 2 1 := ![.jzdec 0 (Fin.last 2) 1, .jzdec 0 1 0]

private theorem evenProg_step_zero : evenProg.step (0, ![0]) = some (Fin.last 2, ![0]) :=
  step_castSucc_jzdec_zero evenProg (i := 0) (q₀ := Fin.last 2) (q₁ := 1) rfl rfl

private theorem evenProg_step_succ (k : ℕ) : evenProg.step (0, ![k + 1]) = some (1, ![k]) := by
  simpa [show Function.update (![k + 1] : Fin 1 → ℕ) 0 k = ![k] by ext j; fin_cases j; simp] using
    step_castSucc_jzdec_pos evenProg (i := 0) (q₀ := Fin.last 2) (q₁ := 1) rfl (reg := ![k + 1]) rfl

private theorem evenProg_step_one_zero : evenProg.step (1, ![0]) = some (1, ![0]) :=
  step_castSucc_jzdec_zero evenProg (i := 1) (q₀ := 1) (q₁ := 0) rfl rfl

private theorem evenProg_step_one_succ (k : ℕ) : evenProg.step (1, ![k + 1]) = some (0, ![k]) := by
  simpa [show Function.update (![k + 1] : Fin 1 → ℕ) 0 k = ![k] by ext j; fin_cases j; simp] using
    step_castSucc_jzdec_pos evenProg (i := 1) (q₀ := 1) (q₁ := 0) rfl (reg := ![k + 1]) rfl

private theorem evenProg_run_one_zero (k : ℕ) : evenProg.run k (1, ![0]) = (1, ![0]) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run_succ, stepOrStay_of_step evenProg_step_one_zero, ih]

/-- Concrete witness: `evenProg` accepts `0`. -/
theorem evenProg_haltsAtZero_zero : evenProg.HaltsAtZero (0, ![0]) :=
  ⟨1, by rw [run_succ, stepOrStay_of_step evenProg_step_zero, run_zero]
         exact Prod.ext rfl (funext fun j ↦ by fin_cases j; rfl)⟩

/-- Concrete non-halting witness: `evenProg` does not halt on `1`. -/
theorem evenProg_not_haltsAtZero_one : ¬ evenProg.HaltsAtZero (0, ![1]) := by
  rw [haltsAtZero_iff_of_step (evenProg_step_succ 0)]; rintro ⟨k, hk⟩
  rw [evenProg_run_one_zero] at hk; exact absurd (congrArg Prod.fst hk) (by decide)

/-- The 1-register machine `evenProg` halts at zero on input `n` if and only if `n` is even. -/
theorem evenProg_haltsAtZero_iff (n : ℕ) : evenProg.HaltsAtZero (0, ![n]) ↔ Even n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ evenProg_haltsAtZero_zero⟩
    | 1 => exact ⟨fun h ↦ (evenProg_not_haltsAtZero_one h).elim, fun h ↦ by simp at h⟩
    | k + 2 =>
      rw [haltsAtZero_iff_of_step (evenProg_step_succ (k + 1)),
        haltsAtZero_iff_of_step (evenProg_step_one_succ k), ih k (by omega)]
      simp [Nat.even_add]

/-- Concrete witness: `evenProg` accepts `2`. -/
theorem evenProg_haltsAtZero_two : evenProg.HaltsAtZero (0, ![2]) :=
  (evenProg_haltsAtZero_iff 2).2 ⟨1, rfl⟩

end RegisterMachine
