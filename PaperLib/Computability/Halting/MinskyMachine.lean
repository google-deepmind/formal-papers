module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Prime.Nth

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

/-!
# Minsky Two-Register Machines and Multi-Counter Compilation

Deterministic two-register Minsky machines (`Minsky.Machine`), finite-state $k$-counter
machines (`Minsky.CounterMachine`), prime-power Gödel encodings (`Minsky.encodeRegs`), and
compilation of $k$-counter machines on `Fin n` into two-register machines on `Fin m` with
bidirectional reachability simulation.

## Main declarations
- Two-register: `Minsky.Instruction`, `Minsky.Config`, `Minsky.Machine`, `step`, `evalSteps`,
  `Reachable`, `IsHalted`, `Halts`, `mapEquiv`.
- Multi-counter: `Minsky.CounterInstruction`, `Minsky.CounterConfig`, `Minsky.CounterMachine`.
- Encoding: `Minsky.encodeRegs`, `Minsky.factorization_encodeRegs_nthPrime`,
  `Minsky.encodeRegs_injective`, `Minsky.encodeRegs_update_succ`,
  `Minsky.nthPrime_dvd_encodeRegs_iff`, `Minsky.encodeRegs_div_nthPrime`.
- Compilation: `Minsky.MulState`, `Minsky.mulConst`, `Minsky.mulConst_exec`, `Minsky.DivState`,
  `Minsky.divBranchConst`, `Minsky.divBranchConst_exec`, `Minsky.CompiledState`,
  `Minsky.compiledStateCount`, `Minsky.CompiledState.equivFin`,
  `Minsky.CounterMachine.compileBase`, `Minsky.CounterMachine.compile`,
  `Minsky.CounterMachine.embedConfig`, `Minsky.CounterMachine.compile_reachable_iff`,
  `Minsky.CounterMachine.exists_twoRegister_simulation`.
- Witnesses: `Minsky.addLeftToRight`, `Minsky.loopMachine`, `Minsky.transferThreeCounter`.

## References

* Qian Chen, Tenyo Takahashi, *Most Properties are Undecidable for Transitive Tense Logics*,
  arXiv:2606.31863 (2026) (source licensed under CC BY 4.0).
-/

public section
namespace Minsky
universe u v

/-! ### Shared option-transition operational helpers -/

section SharedEval
variable {α : Type u}
private def optEval (f : α → Option α) : ℕ → α → Option α
  | 0, a => some a | n + 1, a => (f a).bind (optEval f n)

private theorem optEval_one (f : α → Option α) (a : α) : optEval f 1 a = f a := by
  rw [optEval]; cases f a <;> rfl

private theorem optEval_add (f : α → Option α) (m n : ℕ) (a : α) :
    optEval f (m + n) a = (optEval f m a).bind (optEval f n) := by
  induction m generalizing a with | zero => simp [optEval] | succ m ih =>
    rw [Nat.succ_add, optEval, optEval, Option.bind_assoc]; cases f a <;> simp [ih]

private theorem optEval_succ_right (f : α → Option α) (n : ℕ) (a : α) :
    optEval f (n + 1) a = (optEval f n a).bind f := by
  rw [optEval_add]; cases optEval f n a <;> simp [optEval_one]

private theorem optReach_trans {f : α → Option α} {a₁ a₂ a₃ : α}
    (h₁ : ∃ m, optEval f m a₁ = some a₂) (h₂ : ∃ n, optEval f n a₂ = some a₃) :
    ∃ k, optEval f k a₁ = some a₃ :=
  let ⟨m, hm⟩ := h₁; let ⟨n, hn⟩ := h₂; ⟨m + n, by rw [optEval_add, hm, Option.bind_some, hn]⟩

private theorem optReach_cases_head {f : α → Option α} {a₁ a₂ : α}
    (h : ∃ n, optEval f n a₁ = some a₂) :
    a₁ = a₂ ∨ ∃ a', f a₁ = some a' ∧ ∃ n, optEval f n a' = some a₂ := by
  rcases h with ⟨_ | n, hn⟩
  · exact Or.inl (Option.some.inj (by simpa [optEval] using hn))
  · rw [optEval, Option.bind_eq_some_iff] at hn; let ⟨a', h₁, h₂⟩ := hn
    exact Or.inr ⟨a', h₁, n, h₂⟩

private theorem optReach_head_induction {f : α → Option α} {a₂ : α} {P : α → Prop} (hbase : P a₂)
    (hstep : ∀ {a₁ a'}, f a₁ = some a' → (∃ n, optEval f n a' = some a₂) → P a' → P a₁)
    {a₁ : α} (h : ∃ n, optEval f n a₁ = some a₂) : P a₁ := by
  rcases h with ⟨n, hn⟩; induction n generalizing a₁ with
  | zero => simp only [optEval, Option.some.injEq] at hn; exact hn ▸ hbase
  | succ n ih =>
    rw [optEval, Option.bind_eq_some_iff] at hn; rcases hn with ⟨a', h₁, h₂⟩
    exact hstep h₁ ⟨n, h₂⟩ (ih h₂)
end SharedEval

/-! ### Two-register Minsky instructions, configurations, and machines -/

/-- Instructions of a deterministic two-register Minsky machine over control states `S`. -/
inductive Instruction (S : Type u) : Type u
  /-- Increment register 1 and jump to `next`. -/ | incLeft (next : S)
  /-- Increment register 2 and jump to `next`. -/ | incRight (next : S)
  /-- If register 1 is positive, decrement it and jump to `posNext`; else `zeroNext`. -/
  | decLeft (posNext zeroNext : S)
  /-- If register 2 is positive, decrement it and jump to `posNext`; else `zeroNext`. -/
  | decRight (posNext zeroNext : S)
  deriving DecidableEq, Repr

namespace Instruction
variable {S : Type u} {T : Type v}
/-- Map control states appearing in an instruction along `f : S → T`. -/
def map (f : S → T) : Instruction S → Instruction T
  | .incLeft n => .incLeft (f n) | .incRight n => .incRight (f n)
  | .decLeft p z => .decLeft (f p) (f z) | .decRight p z => .decRight (f p) (f z)

@[simp, grind =] theorem map_incLeft (f : S → T) (n : S) :
    (incLeft n).map f = incLeft (f n) := by rfl

@[simp, grind =] theorem map_incRight (f : S → T) (n : S) :
    (incRight n).map f = incRight (f n) := by rfl

@[simp, grind =] theorem map_decLeft (f : S → T) (p z : S) :
    (decLeft p z).map f = decLeft (f p) (f z) := by rfl

@[simp, grind =] theorem map_decRight (f : S → T) (p z : S) :
    (decRight p z).map f = decRight (f p) (f z) := by rfl

@[simp] theorem map_id (i : Instruction S) : i.map id = i := by cases i <;> rfl

/-- Equivalence between `Instruction S` and `(S ⊕ S) ⊕ ((S × S) ⊕ (S × S))`. -/
def equivSum (S : Type u) : Instruction S ≃ (S ⊕ S) ⊕ ((S × S) ⊕ (S × S)) where
  toFun | .incLeft n => .inl (.inl n) | .incRight n => .inl (.inr n)
        | .decLeft p z => .inr (.inl (p, z)) | .decRight p z => .inr (.inr (p, z))
  invFun | .inl (.inl n) => .incLeft n | .inl (.inr n) => .incRight n
         | .inr (.inl (p, z)) => .decLeft p z | .inr (.inr (p, z)) => .decRight p z
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (s | s) | (⟨p, z⟩ | ⟨p, z⟩) <;> rfl

@[simp, grind =] theorem equivSum_apply_incLeft (n : S) :
    equivSum S (.incLeft n) = .inl (.inl n) := by rfl

@[simp, grind =] theorem equivSum_apply_incRight (n : S) :
    equivSum S (.incRight n) = .inl (.inr n) := by rfl

@[simp, grind =] theorem equivSum_apply_decLeft (p z : S) :
    equivSum S (.decLeft p z) = .inr (.inl (p, z)) := by rfl

@[simp, grind =] theorem equivSum_apply_decRight (p z : S) :
    equivSum S (.decRight p z) = .inr (.inr (p, z)) := by rfl

/-- Primitive-codable instance on `Instruction S`. -/
instance instPrimcodable [Primcodable S] : Primcodable (Instruction S) :=
  Primcodable.ofEquiv _ (equivSum S)

/-- Canonical `Inhabited` instance on `Instruction S`. -/
instance instInhabited [Inhabited S] : Inhabited (Instruction S) := ⟨.incLeft default⟩

/-- Whenever `S` is nonempty, `Instruction S` is nontrivial. -/
instance instNontrivial [Nonempty S] : Nontrivial (Instruction S) :=
  let ⟨s⟩ := ‹Nonempty S›; ⟨⟨.incLeft s, .incRight s, fun h ↦ by cases h⟩⟩
end Instruction

/-- Instantaneous configuration `(state, reg₁, reg₂)` of a two-register Minsky machine. -/
@[ext]
structure Config (S : Type u) : Type u where
  /-- Current control state. -/ state : S
  /-- Contents of the first register. -/ reg₁ : ℕ
  /-- Contents of the second register. -/ reg₂ : ℕ
  deriving DecidableEq, Repr

namespace Config
variable {S : Type u} {T : Type v}
/-- Relabel the control state of a configuration along `f : S → T`. -/
def map (f : S → T) (c : Config S) : Config T := ⟨f c.state, c.reg₁, c.reg₂⟩

theorem map_def (f : S → T) (c : Config S) : c.map f = ⟨f c.state, c.reg₁, c.reg₂⟩ := by rfl

@[simp, grind =] theorem map_state (f : S → T) (c : Config S) :
    (c.map f).state = f c.state := by rfl

@[simp, grind =] theorem map_reg₁ (f : S → T) (c : Config S) : (c.map f).reg₁ = c.reg₁ := by rfl

@[simp, grind =] theorem map_reg₂ (f : S → T) (c : Config S) : (c.map f).reg₂ = c.reg₂ := by rfl

@[simp] theorem map_id (c : Config S) : c.map id = c := by rfl

/-- Injectivity of `Config.map f` whenever `f` is injective. -/
theorem map_injective {f : S → T} (hf : Function.Injective f) :
    Function.Injective (Config.map f) := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
  simp only [map_def, mk.injEq] at h; exact Config.ext (hf h.1) h.2.1 h.2.2

/-- Equivalence between `Config S` and `S × ℕ × ℕ`. -/
def equivProd (S : Type u) : Config S ≃ S × ℕ × ℕ where
  toFun c := (c.state, c.reg₁, c.reg₂); invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨s, a, b⟩; rfl

@[simp, grind =] theorem equivProd_apply (c : Config S) :
    equivProd S c = (c.state, c.reg₁, c.reg₂) := by rfl

@[simp, grind =] theorem equivProd_symm_apply (p : S × ℕ × ℕ) :
    (equivProd S).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

/-- Primitive-codable instance on `Config S`. -/
instance instPrimcodable [Primcodable S] : Primcodable (Config S) :=
  Primcodable.ofEquiv _ (equivProd S)

/-- Canonical `Inhabited` instance on `Config S`. -/
instance instInhabited [Inhabited S] : Inhabited (Config S) := ⟨⟨default, 0, 0⟩⟩

/-- Whenever `S` is nonempty, `Config S` is nontrivial. -/
instance instNontrivial [Nonempty S] : Nontrivial (Config S) :=
  let ⟨s⟩ := ‹Nonempty S›; ⟨⟨⟨s, 0, 0⟩, ⟨s, 1, 0⟩, fun h ↦ by cases h⟩⟩
end Config

/-- Deterministic two-register Minsky machine over control states `S`. -/
@[ext]
structure Machine (S : Type u) : Type u where
  /-- Instruction assigned to each control state, or `none` if halting. -/
  trans : S → Option (Instruction S)

namespace Machine
variable {S : Type u} {T : Type v}
/-- Default halting machine with `trans _ = none`. -/
instance instInhabited : Inhabited (Machine S) := ⟨⟨fun _ ↦ none⟩⟩

/-- Whenever `S` is nonempty, `Machine S` is nontrivial. -/
instance instNontrivial [Nonempty S] : Nontrivial (Machine S) :=
  let ⟨s⟩ := ‹Nonempty S›
  ⟨⟨⟨fun _ ↦ none⟩, ⟨fun _ ↦ some (.incLeft s)⟩, fun h ↦ by cases congrFun (congrArg trans h) s⟩⟩

/-- Single-step operational semantics of `M : Machine S` on configuration `c`. -/
def step (M : Machine S) (c : Config S) : Option (Config S) :=
  match M.trans c.state with
  | none => none | some (.incLeft n) => some ⟨n, c.reg₁ + 1, c.reg₂⟩
  | some (.incRight n) => some ⟨n, c.reg₁, c.reg₂ + 1⟩
  | some (.decLeft p z) => match c.reg₁ with
    | 0 => some ⟨z, 0, c.reg₂⟩ | r₁ + 1 => some ⟨p, r₁, c.reg₂⟩
  | some (.decRight p z) => match c.reg₂ with
    | 0 => some ⟨z, c.reg₁, 0⟩ | r₂ + 1 => some ⟨p, c.reg₁, r₂⟩

theorem step_def (M : Machine S) (c : Config S) :
    M.step c = match M.trans c.state with
      | none => none | some (.incLeft n) => some ⟨n, c.reg₁ + 1, c.reg₂⟩
      | some (.incRight n) => some ⟨n, c.reg₁, c.reg₂ + 1⟩
      | some (.decLeft p z) => match c.reg₁ with
        | 0 => some ⟨z, 0, c.reg₂⟩ | r₁ + 1 => some ⟨p, r₁, c.reg₂⟩
      | some (.decRight p z) => match c.reg₂ with
        | 0 => some ⟨z, c.reg₁, 0⟩ | r₂ + 1 => some ⟨p, c.reg₁, r₂⟩ := by rfl

@[simp, grind =] theorem step_of_trans_none {M : Machine S} {c : Config S}
    (h : M.trans c.state = none) : M.step c = none := by rw [step_def, h]

theorem step_of_trans_incLeft {M : Machine S} {c : Config S} {n : S}
    (h : M.trans c.state = some (.incLeft n)) :
    M.step c = some ⟨n, c.reg₁ + 1, c.reg₂⟩ := by rw [step_def, h]

theorem step_of_trans_incRight {M : Machine S} {c : Config S} {n : S}
    (h : M.trans c.state = some (.incRight n)) :
    M.step c = some ⟨n, c.reg₁, c.reg₂ + 1⟩ := by rw [step_def, h]

theorem step_of_trans_decLeft_zero {M : Machine S} {c : Config S} {p z : S}
    (h : M.trans c.state = some (.decLeft p z)) (hr : c.reg₁ = 0) :
    M.step c = some ⟨z, 0, c.reg₂⟩ := by rw [step_def, h]; dsimp only; rw [hr]

theorem step_of_trans_decLeft_succ {M : Machine S} {c : Config S} {p z : S} {r₁ : ℕ}
    (h : M.trans c.state = some (.decLeft p z)) (hr : c.reg₁ = r₁ + 1) :
    M.step c = some ⟨p, r₁, c.reg₂⟩ := by rw [step_def, h]; dsimp only; rw [hr]

theorem step_of_trans_decRight_zero {M : Machine S} {c : Config S} {p z : S}
    (h : M.trans c.state = some (.decRight p z)) (hr : c.reg₂ = 0) :
    M.step c = some ⟨z, c.reg₁, 0⟩ := by rw [step_def, h]; dsimp only; rw [hr]

theorem step_of_trans_decRight_succ {M : Machine S} {c : Config S} {p z : S} {r₂ : ℕ}
    (h : M.trans c.state = some (.decRight p z)) (hr : c.reg₂ = r₂ + 1) :
    M.step c = some ⟨p, c.reg₁, r₂⟩ := by rw [step_def, h]; dsimp only; rw [hr]

@[simp] theorem step_eq_none_iff (M : Machine S) (c : Config S) :
    M.step c = none ↔ M.trans c.state = none := by
  rw [step_def]; cases M.trans c.state with | none => simp | some i =>
    cases i <;> [simp; simp; (cases c.reg₁ <;> simp); (cases c.reg₂ <;> simp)]

/-- `n`-step operational evaluation of `M : Machine S` starting at `c`. -/
def evalSteps (M : Machine S) : ℕ → Config S → Option (Config S) := optEval M.step

@[simp, grind =] theorem evalSteps_zero (M : Machine S) (c : Config S) :
    M.evalSteps 0 c = some c := by rfl

@[simp, grind =] theorem evalSteps_succ (M : Machine S) (n : ℕ) (c : Config S) :
    M.evalSteps (n + 1) c = (M.step c).bind (M.evalSteps n) := by rfl

theorem evalSteps_one (M : Machine S) (c : Config S) :
    M.evalSteps 1 c = M.step c := optEval_one M.step c

theorem evalSteps_add (M : Machine S) (m n : ℕ) (c : Config S) :
    M.evalSteps (m + n) c = (M.evalSteps m c).bind (M.evalSteps n) := optEval_add M.step m n c

theorem evalSteps_succ_right (M : Machine S) (n : ℕ) (c : Config S) :
    M.evalSteps (n + 1) c = (M.evalSteps n c).bind M.step := optEval_succ_right M.step n c

theorem evalSteps_eq_none_of_trans_none {M : Machine S} {c : Config S} {n : ℕ}
    (h : M.trans c.state = none) (hn : 0 < n) : M.evalSteps n c = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp [h]

/-- Reachability relation on two-register configurations. -/
def Reachable (M : Machine S) (c₀ c : Config S) : Prop := ∃ n : ℕ, M.evalSteps n c₀ = some c

theorem reachable_def (M : Machine S) (c₀ c : Config S) :
    M.Reachable c₀ c = ∃ n : ℕ, M.evalSteps n c₀ = some c := by rfl

theorem reachable_iff_exists_evalSteps (M : Machine S) (c₀ c : Config S) :
    M.Reachable c₀ c ↔ ∃ n : ℕ, M.evalSteps n c₀ = some c := Iff.rfl

@[refl] theorem Reachable.refl {M : Machine S} (c : Config S) : M.Reachable c c := ⟨0, by simp⟩

theorem Reachable.step {M : Machine S} {c₁ c₂ : Config S} (h : M.step c₁ = some c₂) :
    M.Reachable c₁ c₂ := ⟨1, by simpa using h⟩

theorem Reachable.trans {M : Machine S} {c₁ c₂ c₃ : Config S}
    (h₁ : M.Reachable c₁ c₂) (h₂ : M.Reachable c₂ c₃) : M.Reachable c₁ c₃ := optReach_trans h₁ h₂

theorem Reachable.of_evalSteps {M : Machine S} {n : ℕ} {c₁ c₂ : Config S}
    (h : M.evalSteps n c₁ = some c₂) : M.Reachable c₁ c₂ := ⟨n, h⟩

theorem Reachable.cases_head {M : Machine S} {c₁ c₂ : Config S} (h : M.Reachable c₁ c₂) :
    c₁ = c₂ ∨ ∃ c', M.step c₁ = some c' ∧ M.Reachable c' c₂ := optReach_cases_head h

theorem Reachable.head_induction {M : Machine S} {c₂ : Config S} {P : Config S → Prop}
    (hbase : P c₂) (hstep : ∀ {c₁ c'}, M.step c₁ = some c' → M.Reachable c' c₂ → P c' → P c₁)
    {c₁ : Config S} (h : M.Reachable c₁ c₂) : P c₁ := optReach_head_induction hbase hstep h

theorem Reachable.eq_of_trans_none {M : Machine S} {c₀ c : Config S}
    (hr : M.Reachable c₀ c) (h : M.trans c₀.state = none) : c = c₀ :=
  (hr.cases_head).elim Eq.symm fun ⟨_, hs, _⟩ ↦ by rw [step_of_trans_none h] at hs; cases hs

/-- Halting predicate for a two-register configuration under machine `M`. -/
def IsHalted (M : Machine S) (c : Config S) : Prop := M.trans c.state = none

theorem isHalted_def (M : Machine S) (c : Config S) :
    M.IsHalted c = (M.trans c.state = none) := by rfl

@[simp, grind =] theorem isHalted_iff (M : Machine S) (c : Config S) :
    M.IsHalted c ↔ M.trans c.state = none := Iff.rfl

/-- `M.Halts c` asserts that `M` reaches a halting configuration from `c`. -/
def Halts (M : Machine S) (c : Config S) : Prop := ∃ c', M.Reachable c c' ∧ M.IsHalted c'

theorem halts_def (M : Machine S) (c : Config S) :
    M.Halts c = ∃ c', M.Reachable c c' ∧ M.IsHalted c' := by rfl

@[simp, grind =] theorem halts_iff (M : Machine S) (c : Config S) :
    M.Halts c ↔ ∃ c', M.Reachable c c' ∧ M.IsHalted c' := Iff.rfl

/-- Transport a two-register machine along a state equivalence `e : S ≃ T`. -/
def mapEquiv (e : S ≃ T) (M : Machine S) : Machine T :=
  ⟨fun t ↦ (M.trans (e.symm t)).map (Instruction.map e)⟩

theorem mapEquiv_def (e : S ≃ T) (M : Machine S) :
    M.mapEquiv e = ⟨fun t ↦ (M.trans (e.symm t)).map (Instruction.map e)⟩ := by rfl

@[simp, grind =] theorem mapEquiv_trans (e : S ≃ T) (M : Machine S) (s : S) :
    (M.mapEquiv e).trans (e s) = (M.trans s).map (Instruction.map e) := by rw [mapEquiv_def]; simp

@[simp] theorem step_mapEquiv (e : S ≃ T) (M : Machine S) (c : Config S) :
    (M.mapEquiv e).step (c.map e) = (M.step c).map (Config.map e) := by
  rw [step_def, step_def, Config.map_state, mapEquiv_trans]; cases M.trans c.state with
  | none => rfl | some i => cases i <;>
    [rfl; rfl; (cases h : c.reg₁ <;> simp [Config.map_def, h]);
      (cases h : c.reg₂ <;> simp [Config.map_def, h])]

@[simp] theorem evalSteps_mapEquiv (e : S ≃ T) (M : Machine S) (n : ℕ) (c : Config S) :
    (M.mapEquiv e).evalSteps n (c.map e) = (M.evalSteps n c).map (Config.map e) := by
  induction n generalizing c with | zero => rfl | succ n ih =>
    rw [evalSteps_succ, evalSteps_succ, step_mapEquiv]
    cases M.step c with | none => rfl | some c' => simpa using ih c'

@[simp] theorem reachable_mapEquiv_iff (e : S ≃ T) (M : Machine S) (c₀ c : Config S) :
    (M.mapEquiv e).Reachable (c₀.map e) (c.map e) ↔ M.Reachable c₀ c := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, by rw [evalSteps_mapEquiv, hn]; rfl⟩⟩
  obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.1 (by simpa [evalSteps_mapEquiv] using hn)
  exact (Config.map_injective e.injective heq) ▸ hc'

/-- Halting equivalence under `Machine.mapEquiv`. -/
theorem halts_mapEquiv_iff (e : S ≃ T) (M : Machine S) (c : Config S) :
    (M.mapEquiv e).Halts (c.map e) ↔ M.Halts c := by
  refine ⟨fun ⟨d, hd, hh⟩ ↦ ?_, fun ⟨c', hc', hh⟩ ↦
    ⟨c'.map e, (reachable_mapEquiv_iff e M c c').2 hc', by simpa [isHalted_iff] using hh⟩⟩
  have hd' : d = (d.map e.symm).map e := by ext <;> simp
  rw [hd', reachable_mapEquiv_iff] at hd; rw [isHalted_iff, mapEquiv_def] at hh
  exact ⟨d.map e.symm, hd, by simpa [isHalted_iff, Option.map_eq_none_iff] using hh⟩
end Machine

/-! ### Multi-counter instructions, configurations, and machines -/

/-- Instructions of a deterministic `k`-counter machine over control states `S`. -/
inductive CounterInstruction (k : ℕ) (S : Type u) : Type u
  /-- Increment counter `r : Fin k` and jump to `next`. -/ | inc (r : Fin k) (next : S)
  /-- If counter `r : Fin k` is positive, decrement it and jump to `posNext`; else `zeroNext`. -/
  | dec (r : Fin k) (posNext zeroNext : S)
  deriving DecidableEq, Repr

namespace CounterInstruction
variable {k : ℕ} {S : Type u}
/-- Equivalence between `CounterInstruction k S` and `(Fin k × S) ⊕ (Fin k × S × S)`. -/
def equivSum (k : ℕ) (S : Type u) : CounterInstruction k S ≃ (Fin k × S) ⊕ (Fin k × S × S) where
  toFun | .inc r next => .inl (r, next) | .dec r p z => .inr (r, p, z)
  invFun | .inl (r, next) => .inc r next | .inr (r, p, z) => .dec r p z
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨r, s⟩ | ⟨r, p, z⟩ <;> rfl

@[simp, grind =] theorem equivSum_apply_inc (r : Fin k) (n : S) :
    equivSum k S (.inc r n) = .inl (r, n) := by rfl

@[simp, grind =] theorem equivSum_apply_dec (r : Fin k) (p z : S) :
    equivSum k S (.dec r p z) = .inr (r, p, z) := by rfl

/-- Primitive-codable instance on `CounterInstruction k S`. -/
instance instPrimcodable [Primcodable S] : Primcodable (CounterInstruction k S) :=
  Primcodable.ofEquiv _ (equivSum k S)

/-- Canonical `Inhabited` instance on `CounterInstruction k S`. -/
instance instInhabited [NeZero k] [Inhabited S] : Inhabited (CounterInstruction k S) :=
  ⟨.inc 0 default⟩

/-- Whenever `k > 0` and `S` is nonempty, `CounterInstruction k S` is nontrivial. -/
instance instNontrivial [NeZero k] [Nonempty S] : Nontrivial (CounterInstruction k S) :=
  let ⟨s⟩ := ‹Nonempty S›; ⟨⟨.inc 0 s, .dec 0 s s, fun h ↦ by cases h⟩⟩
end CounterInstruction

/-- Instantaneous configuration of a `k`-counter machine with state space `S`. -/
@[ext]
structure CounterConfig (k : ℕ) (S : Type u) : Type u where
  /-- Current control state. -/ state : S
  /-- Contents of the `k` registers. -/ regs : Fin k → ℕ

namespace CounterConfig
variable {k : ℕ} {S : Type u}
/-- Equivalence between `CounterConfig k S` and `S × (Fin k → ℕ)`. -/
def equivProd (k : ℕ) (S : Type u) : CounterConfig k S ≃ S × (Fin k → ℕ) where
  toFun c := (c.state, c.regs); invFun p := ⟨p.1, p.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨s, r⟩; rfl

@[simp, grind =] theorem equivProd_apply (c : CounterConfig k S) :
    equivProd k S c = (c.state, c.regs) := by rfl

@[simp, grind =] theorem equivProd_symm_apply (p : S × (Fin k → ℕ)) :
    (equivProd k S).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Decidable equality on `CounterConfig k S` whenever `[DecidableEq S]`. -/
instance instDecidableEq [DecidableEq S] : DecidableEq (CounterConfig k S) :=
  Equiv.decidableEq (equivProd k S)

/-- Primitive-codable instance on `CounterConfig k S`. -/
instance instPrimcodable [Primcodable S] : Primcodable (CounterConfig k S) :=
  Primcodable.ofEquiv _ (equivProd k S)

/-- Canonical `Inhabited` instance on `CounterConfig k S`. -/
instance instInhabited [Inhabited S] : Inhabited (CounterConfig k S) := ⟨⟨default, fun _ ↦ 0⟩⟩

/-- Whenever `k > 0` and `S` is nonempty, `CounterConfig k S` is nontrivial. -/
instance instNontrivial [NeZero k] [Nonempty S] : Nontrivial (CounterConfig k S) :=
  let ⟨s⟩ := ‹Nonempty S›
  ⟨⟨⟨s, fun _ ↦ 0⟩, ⟨s, fun _ ↦ 1⟩, fun h ↦ absurd (congrFun (congrArg regs h) 0) (by simp)⟩⟩
end CounterConfig

/-- Deterministic `k`-counter Minsky machine with control states `S`. -/
@[ext]
structure CounterMachine (k : ℕ) (S : Type u) : Type u where
  /-- Instruction assigned to each control state, or `none` if halting. -/
  trans : S → Option (CounterInstruction k S)

namespace CounterMachine
variable {k : ℕ} {S : Type u}
/-- Default halting `k`-counter machine with `trans _ = none`. -/
instance instInhabited : Inhabited (CounterMachine k S) := ⟨⟨fun _ ↦ none⟩⟩

/-- Whenever `k > 0` and `S` is nonempty, `CounterMachine k S` is nontrivial. -/
instance instNontrivial [NeZero k] [Nonempty S] : Nontrivial (CounterMachine k S) :=
  let ⟨s⟩ := ‹Nonempty S›
  ⟨⟨⟨fun _ ↦ none⟩, ⟨fun _ ↦ some (.inc 0 s)⟩, fun h ↦ by cases congrFun (congrArg trans h) s⟩⟩

/-- Single-step operational semantics of `M : CounterMachine k S` on `c`. -/
def step (M : CounterMachine k S) (c : CounterConfig k S) : Option (CounterConfig k S) :=
  match M.trans c.state with
  | none => none | some (.inc r n) => some ⟨n, Function.update c.regs r (c.regs r + 1)⟩
  | some (.dec r p z) => match c.regs r with
    | 0 => some ⟨z, c.regs⟩ | v + 1 => some ⟨p, Function.update c.regs r v⟩

theorem step_def (M : CounterMachine k S) (c : CounterConfig k S) :
    M.step c = match M.trans c.state with
      | none => none | some (.inc r n) => some ⟨n, Function.update c.regs r (c.regs r + 1)⟩
      | some (.dec r p z) => match c.regs r with
        | 0 => some ⟨z, c.regs⟩ | v + 1 => some ⟨p, Function.update c.regs r v⟩ := by rfl

@[simp, grind =] theorem step_of_trans_none {M : CounterMachine k S} {c : CounterConfig k S}
    (h : M.trans c.state = none) : M.step c = none := by rw [step_def, h]

theorem step_of_trans_inc {M : CounterMachine k S} {c : CounterConfig k S} {r : Fin k} {n : S}
    (h : M.trans c.state = some (.inc r n)) :
    M.step c = some ⟨n, Function.update c.regs r (c.regs r + 1)⟩ := by rw [step_def, h]

theorem step_of_trans_dec_zero {M : CounterMachine k S} {c : CounterConfig k S}
    {r : Fin k} {p z : S} (h : M.trans c.state = some (.dec r p z)) (hr : c.regs r = 0) :
    M.step c = some ⟨z, c.regs⟩ := by rw [step_def, h]; dsimp only; rw [hr]

theorem step_of_trans_dec_succ {M : CounterMachine k S} {c : CounterConfig k S}
    {r : Fin k} {p z : S} {v : ℕ} (h : M.trans c.state = some (.dec r p z))
    (hr : c.regs r = v + 1) :
    M.step c = some ⟨p, Function.update c.regs r v⟩ := by rw [step_def, h]; dsimp only; rw [hr]

@[simp] theorem step_eq_none_iff (M : CounterMachine k S) (c : CounterConfig k S) :
    M.step c = none ↔ M.trans c.state = none := by
  rw [step_def]; cases M.trans c.state with | none => simp | some i =>
    cases i with | inc _ _ => simp | dec r _ _ => cases h : c.regs r <;> simp [h]

/-- `n`-step operational evaluation of `M : CounterMachine k S` starting at `c`. -/
def evalSteps (M : CounterMachine k S) : ℕ → CounterConfig k S → Option (CounterConfig k S) :=
  optEval M.step

@[simp, grind =] theorem evalSteps_zero (M : CounterMachine k S) (c : CounterConfig k S) :
    M.evalSteps 0 c = some c := by rfl

@[simp, grind =] theorem evalSteps_succ (M : CounterMachine k S) (n : ℕ) (c : CounterConfig k S) :
    M.evalSteps (n + 1) c = (M.step c).bind (M.evalSteps n) := by rfl

theorem evalSteps_one (M : CounterMachine k S) (c : CounterConfig k S) :
    M.evalSteps 1 c = M.step c := optEval_one M.step c

theorem evalSteps_add (M : CounterMachine k S) (m n : ℕ) (c : CounterConfig k S) :
    M.evalSteps (m + n) c = (M.evalSteps m c).bind (M.evalSteps n) := optEval_add M.step m n c

theorem evalSteps_succ_right (M : CounterMachine k S) (n : ℕ) (c : CounterConfig k S) :
    M.evalSteps (n + 1) c = (M.evalSteps n c).bind M.step := optEval_succ_right M.step n c

theorem evalSteps_eq_none_of_trans_none {M : CounterMachine k S} {c : CounterConfig k S} {n : ℕ}
    (h : M.trans c.state = none) (hn : 0 < n) : M.evalSteps n c = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp [h]

/-- Reachability relation on `k`-counter configurations. -/
def Reachable (M : CounterMachine k S) (c₀ c : CounterConfig k S) : Prop :=
  ∃ n : ℕ, M.evalSteps n c₀ = some c

theorem reachable_def (M : CounterMachine k S) (c₀ c : CounterConfig k S) :
    M.Reachable c₀ c = ∃ n : ℕ, M.evalSteps n c₀ = some c := by rfl

theorem reachable_iff_exists_evalSteps (M : CounterMachine k S) (c₀ c : CounterConfig k S) :
    M.Reachable c₀ c ↔ ∃ n : ℕ, M.evalSteps n c₀ = some c := Iff.rfl

@[refl] theorem Reachable.refl {M : CounterMachine k S} (c : CounterConfig k S) :
    M.Reachable c c := ⟨0, by simp⟩

theorem Reachable.step {M : CounterMachine k S} {c₁ c₂ : CounterConfig k S}
    (h : M.step c₁ = some c₂) : M.Reachable c₁ c₂ := ⟨1, by simpa using h⟩

theorem Reachable.trans {M : CounterMachine k S} {c₁ c₂ c₃ : CounterConfig k S}
    (h₁ : M.Reachable c₁ c₂) (h₂ : M.Reachable c₂ c₃) : M.Reachable c₁ c₃ := optReach_trans h₁ h₂

theorem Reachable.of_evalSteps {M : CounterMachine k S} {n : ℕ} {c₁ c₂ : CounterConfig k S}
    (h : M.evalSteps n c₁ = some c₂) : M.Reachable c₁ c₂ := ⟨n, h⟩

theorem Reachable.cases_head {M : CounterMachine k S} {c₁ c₂ : CounterConfig k S}
    (h : M.Reachable c₁ c₂) : c₁ = c₂ ∨ ∃ c', M.step c₁ = some c' ∧ M.Reachable c' c₂ :=
  optReach_cases_head h

theorem Reachable.head_induction {M : CounterMachine k S} {c₂ : CounterConfig k S}
    {P : CounterConfig k S → Prop} (hbase : P c₂)
    (hstep : ∀ {c₁ c'}, M.step c₁ = some c' → M.Reachable c' c₂ → P c' → P c₁)
    {c₁ : CounterConfig k S} (h : M.Reachable c₁ c₂) : P c₁ :=
  optReach_head_induction hbase hstep h

theorem Reachable.eq_of_trans_none {M : CounterMachine k S} {c₀ c : CounterConfig k S}
    (hr : M.Reachable c₀ c) (h : M.trans c₀.state = none) : c = c₀ :=
  (hr.cases_head).elim Eq.symm fun ⟨_, hs, _⟩ ↦ by rw [step_of_trans_none h] at hs; cases hs

/-- Halting predicate for a `k`-counter configuration under `M`. -/
def IsHalted (M : CounterMachine k S) (c : CounterConfig k S) : Prop := M.trans c.state = none

theorem isHalted_def (M : CounterMachine k S) (c : CounterConfig k S) :
    M.IsHalted c = (M.trans c.state = none) := by rfl

@[simp, grind =] theorem isHalted_iff (M : CounterMachine k S) (c : CounterConfig k S) :
    M.IsHalted c ↔ M.trans c.state = none := Iff.rfl

/-- `M.Halts c` asserts that `M` reaches a halting configuration from `c`. -/
def Halts (M : CounterMachine k S) (c : CounterConfig k S) : Prop :=
  ∃ c', M.Reachable c c' ∧ M.IsHalted c'

theorem halts_def (M : CounterMachine k S) (c : CounterConfig k S) :
    M.Halts c = ∃ c', M.Reachable c c' ∧ M.IsHalted c' := by rfl

@[simp, grind =] theorem halts_iff (M : CounterMachine k S) (c : CounterConfig k S) :
    M.Halts c ↔ ∃ c', M.Reachable c c' ∧ M.IsHalted c' := Iff.rfl
end CounterMachine

/-! ### Prime-power Gödel encoding of multi-counter registers -/

section Encoding
variable {k : ℕ}
private theorem nthPrime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem nthPrime_pos (i : ℕ) : 0 < Nat.nth Nat.Prime i := (nthPrime_prime i).pos

private theorem nthPrime_injective : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

/-- Prime-power Gödel encoding $\prod_{i < k} p_i^{\mathrm{regs}(i)}$ of `regs`. -/
noncomputable def encodeRegs (regs : Fin k → ℕ) : ℕ :=
  ∏ i : Fin k, (Nat.nth Nat.Prime i.val) ^ (regs i)

theorem encodeRegs_def (regs : Fin k → ℕ) :
    encodeRegs regs = ∏ i : Fin k, (Nat.nth Nat.Prime i.val) ^ (regs i) := by rfl

/-- Every prime-power register encoding is nonzero. -/
theorem encodeRegs_ne_zero (regs : Fin k → ℕ) : encodeRegs regs ≠ 0 :=
  (Finset.prod_ne_zero_iff).2 fun i _ ↦ (Nat.pow_pos (nthPrime_pos i.val)).ne'

/-- Every prime-power register encoding is strictly positive. -/
theorem encodeRegs_pos (regs : Fin k → ℕ) : 0 < encodeRegs regs :=
  Nat.pos_of_ne_zero (encodeRegs_ne_zero regs)

/-- Recovering register `r` from `encodeRegs regs` via prime factorization at `p_r`. -/
theorem factorization_encodeRegs_nthPrime (regs : Fin k → ℕ) (r : Fin k) :
    (encodeRegs regs).factorization (Nat.nth Nat.Prime r.val) = regs r := by
  rw [encodeRegs_def, Nat.factorization_prod (fun i _ ↦ (Nat.pow_pos (nthPrime_pos i.val)).ne'),
    sum_apply]
  simp only [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r (fun i _ hir ↦ ?_) (fun h ↦ absurd (Finset.mem_univ r) h),
    (nthPrime_prime r.val).factorization_self, mul_one]
  rw [(nthPrime_prime i.val).factorization, Finsupp.single_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext (nthPrime_injective h.symm)) hir), mul_zero]

/-- The prime-power register encoding `encodeRegs` is injective on `Fin k → ℕ`. -/
theorem encodeRegs_injective : Function.Injective (encodeRegs (k := k)) := fun r₁ r₂ h ↦ by
  ext r; rw [← factorization_encodeRegs_nthPrime r₁ r, h, factorization_encodeRegs_nthPrime]

/-- Incrementing register `r` multiplies `encodeRegs regs` by the `r`-th prime. -/
theorem encodeRegs_update_succ (regs : Fin k → ℕ) (r : Fin k) :
    encodeRegs (Function.update regs r (regs r + 1)) =
      encodeRegs regs * Nat.nth Nat.Prime r.val := by
  rw [encodeRegs_def, encodeRegs_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ (Nat.nth Nat.Prime i.val) ^ regs i)
      (Finset.mem_univ r), Function.update_self, pow_succ,
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  ac_rfl

/-- The `r`-th prime divides `encodeRegs regs` if and only if register `r` is nonzero. -/
theorem nthPrime_dvd_encodeRegs_iff (regs : Fin k → ℕ) (r : Fin k) :
    Nat.nth Nat.Prime r.val ∣ encodeRegs regs ↔ regs r ≠ 0 := by
  rw [(nthPrime_prime r.val).dvd_iff_one_le_factorization (encodeRegs_ne_zero regs),
    factorization_encodeRegs_nthPrime]; omega

/-- Dividing `encodeRegs regs` by `p_r` when `regs r = v + 1` updates register `r` to `v`. -/
theorem encodeRegs_div_nthPrime (regs : Fin k → ℕ) (r : Fin k) {v : ℕ} (hv : regs r = v + 1) :
    encodeRegs regs / Nat.nth Nat.Prime r.val = encodeRegs (Function.update regs r v) := by
  have h1 := encodeRegs_update_succ (Function.update regs r v) r
  rw [Function.update_self, Function.update_idem, show Function.update regs r (v + 1) = regs by
    ext i; by_cases hi : i = r <;> simp [hi, hv, Function.update_of_ne]] at h1
  rw [h1, Nat.mul_div_cancel _ (nthPrime_pos r.val)]
end Encoding

/-! ### Constant multiplication and divisibility-branching gadgets -/

section GadgetHelpers
variable {S : Type u}
private theorem evalSteps_chain {M : Machine S} (cfg : ℕ → Config S) (n : ℕ)
    (hstep : ∀ i < n, M.step (cfg i) = some (cfg (i + 1))) :
    ∀ k ≤ n, M.evalSteps k (cfg 0) = some (cfg k) := fun k hk ↦ by
  induction k with | zero => rfl | succ k ih =>
    rw [Machine.evalSteps_succ_right, ih (by omega), Option.bind_some, hstep k (by omega)]

private theorem evalSteps_incLeft_seq {M : Machine S} (st : ℕ → S) (m : ℕ)
    (htrans : ∀ i < m, M.trans (st i) = some (.incLeft (st (i + 1)))) (r₁ r₂ : ℕ) :
    ∀ t ≤ m, M.evalSteps t ⟨st 0, r₁, r₂⟩ = some ⟨st t, r₁ + t, r₂⟩ :=
  evalSteps_chain (fun t ↦ ⟨st t, r₁ + t, r₂⟩) m fun i hi ↦
    Machine.step_of_trans_incLeft (htrans i hi)

private theorem evalSteps_incRight_seq {M : Machine S} (st : ℕ → S) (m : ℕ)
    (htrans : ∀ i < m, M.trans (st i) = some (.incRight (st (i + 1)))) (r₁ r₂ : ℕ) :
    ∀ t ≤ m, M.evalSteps t ⟨st 0, r₁, r₂⟩ = some ⟨st t, r₁, r₂ + t⟩ :=
  evalSteps_chain (fun t ↦ ⟨st t, r₁, r₂ + t⟩) m fun i hi ↦
    Machine.step_of_trans_incRight (htrans i hi)

private theorem evalSteps_decLeft_seq {M : Machine S} (st : ℕ → S) (m r₁ r₂ : ℕ) (hm : m ≤ r₁)
    (htrans : ∀ i < m, ∃ z, M.trans (st i) = some (.decLeft (st (i + 1)) z)) :
    ∀ t ≤ m, M.evalSteps t ⟨st 0, r₁, r₂⟩ = some ⟨st t, r₁ - t, r₂⟩ :=
  evalSteps_chain (fun t ↦ ⟨st t, r₁ - t, r₂⟩) m fun i hi ↦ let ⟨_, hz⟩ := htrans i hi
    Machine.step_of_trans_decLeft_succ hz (show r₁ - i = r₁ - (i + 1) + 1 by omega)

private theorem evalSteps_step_seq {M : Machine S} {m : ℕ} {c₀ c₁ : Config S} (g : ℕ → Config S)
    (P : Config S → Prop) (h0 : M.step c₀ = some c₁)
    (hseq : ∀ t ≤ m, M.evalSteps t c₁ = some (g t)) (hP : ∀ t ≤ m, P (g t)) :
    M.evalSteps (m + 1) c₀ = some (g m) ∧
      ∀ t, 0 < t → t ≤ m + 1 → ∃ c, M.evalSteps t c₀ = some c ∧ P c :=
  ⟨by rw [Machine.evalSteps_succ, h0, Option.bind_some, hseq m le_rfl], fun t ht hle ↦ by
    rw [show t = (t - 1) + 1 by omega, Machine.evalSteps_succ, h0, Option.bind_some,
      hseq (t - 1) (by omega)]; exact ⟨g (t - 1), rfl, hP (t - 1) (by omega)⟩⟩

private theorem evalSteps_countdown {M : Machine S} {α : Type*} (L : ℕ)
    (cfg : ℕ → α → Config S) (next : α → α) (P : Config S → Prop)
    (hbody : ∀ k a, M.evalSteps L (cfg (k + 1) a) = some (cfg k (next a)) ∧
      ∀ t, 0 < t → t ≤ L → ∃ c, M.evalSteps t (cfg (k + 1) a) = some c ∧ P c)
    (k : ℕ) (a : α) : M.evalSteps (k * L) (cfg k a) = some (cfg 0 (next^[k] a)) ∧
      ∀ t, 0 < t → t ≤ k * L → ∃ c, M.evalSteps t (cfg k a) = some c ∧ P c := by
  induction k generalizing a with
  | zero => exact ⟨by simp, fun t ht hle ↦ by omega⟩
  | succ k ih =>
    obtain ⟨hend, hih⟩ := ih (next a)
    refine ⟨by rw [Nat.add_mul, one_mul, Nat.add_comm _ L, Machine.evalSteps_add, (hbody k a).1,
      Option.bind_some, hend, Function.iterate_succ_apply], fun t ht hle ↦ ?_⟩
    by_cases htL : t ≤ L; · exact (hbody k a).2 t ht htL
    · rw [Nat.add_mul, one_mul] at hle; obtain ⟨c, hc, hPc⟩ := hih (t - L) (by omega) (by omega)
      exact ⟨c, by rw [show t = L + (t - L) by omega, Machine.evalSteps_add, (hbody k a).1,
        Option.bind_some, hc], hPc⟩

private theorem evalSteps_join_lt {M : Machine S} {T₁ T₂ : ℕ} {c₀ c₁ c₂ : Config S}
    (P : Config S → Prop) (h₁ : M.evalSteps T₁ c₀ = some c₁) (h₂ : M.evalSteps T₂ c₁ = some c₂)
    (hm₁ : ∀ t, 0 < t → t ≤ T₁ → ∃ c, M.evalSteps t c₀ = some c ∧ P c)
    (hm₂ : ∀ t, 0 < t → t < T₂ → ∃ c, M.evalSteps t c₁ = some c ∧ P c) :
    M.evalSteps (T₁ + T₂) c₀ = some c₂ ∧
      ∀ t, 0 < t → t < T₁ + T₂ → ∃ c, M.evalSteps t c₀ = some c ∧ P c :=
  ⟨by rw [Machine.evalSteps_add, h₁, Option.bind_some, h₂], fun t ht hlt ↦ by
    by_cases ht₁ : t ≤ T₁; · exact hm₁ t ht ht₁
    · obtain ⟨c, hc, hPc⟩ := hm₂ (t - T₁) (by omega) (by omega)
      exact ⟨c, by rw [show t = T₁ + (t - T₁) by omega, Machine.evalSteps_add, h₁,
        Option.bind_some, hc], hPc⟩⟩

private theorem evalSteps_join_step {M : Machine S} {T₁ T₂ : ℕ} {c₀ c₁ c₂ c₃ : Config S}
    (P : Config S → Prop) (h₁ : M.evalSteps T₁ c₀ = some c₁) (hs : M.step c₁ = some c₂)
    (h₂ : M.evalSteps T₂ c₂ = some c₃)
    (hm₁ : ∀ t, 0 < t → t ≤ T₁ → ∃ c, M.evalSteps t c₀ = some c ∧ P c)
    (hm₂ : ∀ t, t < T₂ → ∃ c, M.evalSteps t c₂ = some c ∧ P c) :
    M.evalSteps (T₁ + 1 + T₂) c₀ = some c₃ ∧
      ∀ t, 0 < t → t < T₁ + 1 + T₂ → ∃ c, M.evalSteps t c₀ = some c ∧ P c := by
  rw [Nat.add_assoc]; refine evalSteps_join_lt P h₁ (by
    rw [Machine.evalSteps_add, Machine.evalSteps_one, hs, Option.bind_some, h₂]) hm₁ fun t ht _ ↦
    let ⟨c, hc, hPc⟩ := hm₂ (t - 1) (by omega)
    ⟨c, by rw [show t = 1 + (t - 1) by omega, Machine.evalSteps_add, Machine.evalSteps_one,
      hs, Option.bind_some, hc], hPc⟩

private theorem evalSteps_loop_add {M : Machine S} {sA sB exit : S}
    (hA : M.trans sA = some (.decRight sB exit))
    (hB : M.trans sB = some (.incLeft sA)) (r₁ r₂ : ℕ) :
    M.evalSteps (2 * r₂ + 1) ⟨sA, r₁, r₂⟩ = some ⟨exit, r₁ + r₂, 0⟩ ∧ ∀ t, t < 2 * r₂ + 1 →
      ∃ c, M.evalSteps t ⟨sA, r₁, r₂⟩ = some c ∧ (c.state = sA ∨ c.state = sB) := by
  induction r₂ generalizing r₁ with
  | zero => exact ⟨by simpa using Machine.step_of_trans_decRight_zero (c := ⟨sA, r₁, 0⟩) hA rfl,
      fun t ht ↦ by obtain rfl : t = 0 := (by omega); exact ⟨_, rfl, Or.inl rfl⟩⟩
  | succ r₂ ih =>
    have h1 := Machine.step_of_trans_decRight_succ (c := ⟨sA, r₁, r₂ + 1⟩) hA rfl
    have h2 := Machine.step_of_trans_incLeft (c := ⟨sB, r₁, r₂⟩) hB
    obtain ⟨hend, hmid⟩ := ih (r₁ + 1)
    refine ⟨by rw [show 2 * (r₂ + 1) + 1 = 2 + (2 * r₂ + 1) by omega, Machine.evalSteps_add,
      Machine.evalSteps_succ, h1, Option.bind_some, Machine.evalSteps_one, h2, Option.bind_some,
      hend, show r₁ + 1 + r₂ = r₁ + (r₂ + 1) by omega], (fun
      | 0, _ => ⟨_, rfl, Or.inl rfl⟩ | 1, _ => ⟨_, by simpa using h1, Or.inr rfl⟩
      | t + 2, ht => by
        obtain ⟨c, hc, hs⟩ := hmid t (by omega)
        exact ⟨c, by rw [Machine.evalSteps_succ, h1, Option.bind_some, Machine.evalSteps_succ, h2,
          Option.bind_some, hc], hs⟩)⟩
end GadgetHelpers

/-- Control states of the constant-multiplication gadget `mulConst p`. -/
inductive MulState (p : ℕ) : Type
  /-- Main loop decrementing `reg₁`. -/ | loop : MulState p
  /-- Sequential `p`-step increment of `reg₂`. -/ | addRight (j : Fin p) : MulState p
  /-- Second phase loop transferring `reg₂` back into `reg₁`. -/ | restoreLoop : MulState p
  /-- Incrementing `reg₁` inside the restore loop. -/ | restoreInc : MulState p
  deriving DecidableEq, Repr

/-- Instruction table for the `mulConst` gadget multiplying `reg₁` by `p > 0`. -/
def mulConst (p : ℕ) (hp : 0 < p) {S : Type u} (ι : MulState p → S) (exit : S) :
    MulState p → Instruction S
  | .loop => .decLeft (ι (.addRight ⟨0, hp⟩)) (ι .restoreLoop)
  | .addRight j =>
    .incRight (if h : j.val + 1 < p then ι (.addRight ⟨j.val + 1, h⟩) else ι .loop)
  | .restoreLoop => .decRight (ι .restoreInc) exit | .restoreInc => .incLeft (ι .restoreLoop)

/-- Definitional equality for `mulConst`. -/
theorem mulConst_def (p : ℕ) (hp : 0 < p) {S : Type u} (ι : MulState p → S) (exit : S)
    (q : MulState p) :
    mulConst p hp ι exit q = match q with
      | .loop => .decLeft (ι (.addRight ⟨0, hp⟩)) (ι .restoreLoop)
      | .addRight j => .incRight (if h : j.val + 1 < p then ι (.addRight ⟨j.val +
        1, h⟩) else ι .loop)
      | .restoreLoop => .decRight (ι .restoreInc) exit
      | .restoreInc => .incLeft (ι .restoreLoop) := by cases q <;> rfl

/-- Phase-1 loop invariant for `mulConst`: `r₁ * (p + 1)` steps transfer `p * r₁` into `reg₂`. -/
theorem mulConst_phase1_loop {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : MulState p → S} {exit : S} (hM : ∀ q, M.trans (ι q) = some (mulConst p hp ι exit q))
    (r₁ r₂ : ℕ) :
    M.evalSteps (r₁ * (p + 1)) ⟨ι .loop, r₁, r₂⟩ = some ⟨ι .loop, 0, r₂ + p * r₁⟩ ∧
      ∀ t, 0 < t → t ≤ r₁ * (p + 1) →
        ∃ c, M.evalSteps t ⟨ι .loop, r₁, r₂⟩ = some c ∧
          ∃ q : MulState p, c.state = ι q ∧ (q = .loop → 0 < c.reg₂) := by
  let st : ℕ → S := fun i ↦ if h : i < p then ι (.addRight ⟨i, h⟩) else ι .loop
  obtain ⟨hend, hmid⟩ := evalSteps_countdown (M := M) (p + 1) (fun k y ↦ ⟨ι .loop, k, y⟩)
    (· + p) (fun c ↦ ∃ q : MulState p, c.state = ι q ∧ (q = .loop → 0 < c.reg₂)) (fun k y ↦ by
      have hseq := evalSteps_incRight_seq (M := M) st p (fun i hi ↦ by
        simp only [st, hi, ↓reduceDIte, hM, mulConst_def]) k y
      rw [show st 0 = ι (.addRight ⟨0, hp⟩) by simp [st, hp]] at hseq
      simpa [st] using evalSteps_step_seq (fun t ↦ ⟨st t, k, y + t⟩) _
        (Machine.step_of_trans_decLeft_succ (c := ⟨ι .loop, k + 1, y⟩) (hM .loop) rfl) hseq
        fun t ht ↦ if htp : t < p then ⟨.addRight ⟨t, htp⟩, by simp [st, htp], fun h ↦ by cases h⟩
          else ⟨.loop, by simp [st, show t = p by omega], fun _ ↦ by dsimp; omega⟩) r₁ r₂
  exact ⟨by simpa [Nat.mul_comm p r₁] using hend, hmid⟩

/-- Phase-2 restore invariant for `mulConst`: `2 * r₂ + 1` steps move `reg₂` into `reg₁`. -/
theorem mulConst_phase2_restore {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : MulState p → S} {exit : S} (hM : ∀ q, M.trans (ι q) = some (mulConst p hp ι exit q))
    (r₁ r₂ : ℕ) :
    M.evalSteps (2 * r₂ + 1) ⟨ι .restoreLoop, r₁, r₂⟩ = some ⟨exit, r₁ + r₂, 0⟩ ∧
      ∀ t, t < 2 * r₂ + 1 → ∃ c, M.evalSteps t ⟨ι .restoreLoop, r₁, r₂⟩ = some c ∧
        (c.state = ι .restoreLoop ∨ c.state = ι .restoreInc) :=
  evalSteps_loop_add (hM .restoreLoop) (hM .restoreInc) r₁ r₂

/-- Complete execution specification for `mulConst`. -/
theorem mulConst_exec {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : MulState p → S} {exit : S} (hM : ∀ q, M.trans (ι q) = some (mulConst p hp ι exit q))
    (R : ℕ) :
    ∃ T : ℕ, 0 < T ∧ M.evalSteps T ⟨ι .loop, R, 0⟩ = some ⟨exit, p * R, 0⟩ ∧
      ∀ t, 0 < t → t < T → ∃ c, M.evalSteps t ⟨ι .loop, R, 0⟩ = some c ∧
        ∃ q : MulState p, c.state = ι q ∧ (q = .loop → 0 < c.reg₂) := by
  obtain ⟨hp1, hmid1⟩ := mulConst_phase1_loop hM R 0
  obtain ⟨hp2, hmid2⟩ := mulConst_phase2_restore hM 0 (p * R); rw [Nat.zero_add] at hp1 hp2
  obtain ⟨hfin, hmid⟩ := evalSteps_join_step _ hp1
    (Machine.step_of_trans_decLeft_zero (c := ⟨ι .loop, 0, p * R⟩) (hM .loop) rfl) hp2 hmid1
    fun t ht ↦ let ⟨c, hc, hs⟩ := hmid2 t ht; ⟨c, hc, hs.elim
      (fun h ↦ ⟨.restoreLoop, h, fun h' ↦ by cases h'⟩)
      (fun h ↦ ⟨.restoreInc, h, fun h' ↦ by cases h'⟩)⟩
  exact ⟨R * (p + 1) + 1 + (2 * (p * R) + 1), by omega, hfin, hmid⟩

/-- Control states of the exact-divisibility branching gadget `divBranchConst p`. -/
inductive DivState (p : ℕ) : Type
  /-- Subtraction counter tracking `reg₁ mod p`. -/ | sub (j : Fin p) : DivState p
  /-- Quotient increment state after subtracting `p` from `reg₁`. -/ | incQuo : DivState p
  /-- Moving quotient from `reg₂` to `reg₁` when `p ∣ reg₁`. -/ | movePos : DivState p
  /-- Incrementing `reg₁` in the quotient-move loop. -/ | movePosInc : DivState p
  /-- Restoring the positive remainder `j + 1` to `reg₁` when `¬ p ∣ reg₁`. -/
  | addBack (j : Fin p) : DivState p
  /-- Restoring `p * reg₂` back into `reg₁` when `¬ p ∣ reg₁`. -/ | restoreMul : DivState p
  /-- Adding `p` to `reg₁` per unit of `reg₂` during restoration. -/
  | restoreAdd (j : Fin p) : DivState p
  deriving DecidableEq, Repr

/-- Instruction table for the `divBranchConst` gadget testing `p ∣ reg₁` (`p > 0`). -/
def divBranchConst (p : ℕ) (hp : 0 < p) {S : Type u} (ι : DivState p → S)
    (posExit zeroExit : S) : DivState p → Instruction S
  | .sub j => .decLeft (if h : j.val + 1 < p then ι (.sub ⟨j.val + 1, h⟩) else ι .incQuo)
      (if _hj : j.val = 0 then ι .movePos else ι (.addBack ⟨j.val - 1, by omega⟩))
  | .incQuo => .incRight (ι (.sub ⟨0, hp⟩))
  | .movePos => .decRight (ι .movePosInc) posExit | .movePosInc => .incLeft (ι .movePos)
  | .addBack j =>
    .incLeft (if _hj : j.val = 0 then ι .restoreMul else ι (.addBack ⟨j.val - 1, by omega⟩))
  | .restoreMul => .decRight (ι (.restoreAdd ⟨0, hp⟩)) zeroExit
  | .restoreAdd j =>
    .incLeft (if h : j.val + 1 < p then ι (.restoreAdd ⟨j.val + 1, h⟩) else ι .restoreMul)

/-- Definitional equality for `divBranchConst`. -/
theorem divBranchConst_def (p : ℕ) (hp : 0 < p) {S : Type u} (ι : DivState p → S)
    (posExit zeroExit : S) (q : DivState p) :
    divBranchConst p hp ι posExit zeroExit q = match q with
      | .sub j => .decLeft (if h : j.val + 1 < p then ι (.sub ⟨j.val + 1, h⟩) else ι .incQuo)
          (if _hj : j.val = 0 then ι .movePos else ι (.addBack ⟨j.val - 1, by omega⟩))
      | .incQuo => .incRight (ι (.sub ⟨0, hp⟩))
      | .movePos => .decRight (ι .movePosInc) posExit | .movePosInc => .incLeft (ι .movePos)
      | .addBack j =>
        .incLeft (if _hj : j.val = 0 then ι .restoreMul else ι (.addBack ⟨j.val - 1, by omega⟩))
      | .restoreMul => .decRight (ι (.restoreAdd ⟨0, hp⟩)) zeroExit
      | .restoreAdd j =>
        .incLeft (if h : j.val + 1 < p then ι (.restoreAdd ⟨j.val + 1, h⟩) else ι .restoreMul) := by
  cases q <;> rfl

private theorem divBranchConst_sub_seq {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : DivState p → S} {posExit zeroExit : S}
    (hM : ∀ q, M.trans (ι q) = some (divBranchConst p hp ι posExit zeroExit q))
    (m r₁ r₂ : ℕ) (hm : m ≤ p) (hr₁ : m ≤ r₁) :
    ∀ t ≤ m, M.evalSteps t ⟨ι (.sub ⟨0, hp⟩), r₁, r₂⟩ =
      some ⟨if h : t < p then ι (.sub ⟨t, h⟩) else ι .incQuo, r₁ - t, r₂⟩ := by
  let st : ℕ → S := fun i ↦ if h : i < p then ι (.sub ⟨i, h⟩) else ι .incQuo
  simpa only [st, hp, ↓reduceDIte] using evalSteps_decLeft_seq (M := M) st m r₁ r₂ hr₁ fun i hi ↦
    ⟨if _ : i = 0 then ι .movePos else ι (.addBack ⟨i - 1, by omega⟩), by
      have hip : i < p := (by omega); simp only [st, hip, ↓reduceDIte, hM, divBranchConst_def]⟩

/-- Division-loop invariant for `divBranchConst` yielding `⟨ι (.sub ⟨0, hp⟩), rem, b + q⟩`. -/
theorem divBranchConst_div_loop {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : DivState p → S} {posExit zeroExit : S}
    (hM : ∀ q, M.trans (ι q) = some (divBranchConst p hp ι posExit zeroExit q)) (q rem b : ℕ) :
    M.evalSteps (q * (p + 1)) ⟨ι (.sub ⟨0, hp⟩), q * p + rem, b⟩ =
        some ⟨ι (.sub ⟨0, hp⟩), rem, b + q⟩ ∧
      ∀ t, 0 < t → t ≤ q * (p + 1) →
        ∃ c, M.evalSteps t ⟨ι (.sub ⟨0, hp⟩), q * p + rem, b⟩ = some c ∧
          ∃ u : DivState p, c.state = ι u ∧ (u = .sub ⟨0, hp⟩ → 0 < c.reg₂) := by
  obtain ⟨hend, hmid⟩ := evalSteps_countdown (M := M) (p + 1)
    (fun k y ↦ ⟨ι (.sub ⟨0, hp⟩), k * p + rem, y⟩) (· + 1)
    (fun c ↦ ∃ u : DivState p, c.state = ι u ∧ (u = .sub ⟨0, hp⟩ → 0 < c.reg₂)) (fun k y ↦ by
      have hseq := divBranchConst_sub_seq hM p ((k + 1) * p + rem) y le_rfl
        (by rw [Nat.add_mul, one_mul]; omega)
      have hfin := hseq p le_rfl; simp only [lt_irrefl, ↓reduceDIte] at hfin
      have hfull : M.evalSteps (p + 1) ⟨ι (.sub ⟨0, hp⟩), (k + 1) * p + rem, y⟩ =
          some ⟨ι (.sub ⟨0, hp⟩), k * p + rem, y + 1⟩ := by
        rw [Machine.evalSteps_add, hfin, Option.bind_some, Machine.evalSteps_one,
          Machine.step_of_trans_incRight (hM .incQuo)]
        congr 3; dsimp only; rw [Nat.add_mul, one_mul]; omega
      refine ⟨hfull, fun t ht _ ↦ ?_⟩
      rcases lt_trichotomy t p with htp | rfl | hgt
      · exact ⟨_, hseq t htp.le, .sub ⟨t, htp⟩, by simp [htp],
          fun h ↦ absurd (congrArg Fin.val (DivState.sub.inj h)) (by simp; omega)⟩
      · exact ⟨_, hfin, .incQuo, rfl, fun h ↦ by cases h⟩
      · obtain rfl : t = p + 1 := (by omega)
        exact ⟨_, hfull, .sub ⟨0, hp⟩, rfl, fun _ ↦ by dsimp only; omega⟩) q b
  simpa using And.intro hend hmid

/-- Quotient-transfer invariant for `divBranchConst` on the divisible branch. -/
theorem divBranchConst_movePos_loop {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : DivState p → S} {posExit zeroExit : S}
    (hM : ∀ q, M.trans (ι q) = some (divBranchConst p hp ι posExit zeroExit q)) (r₁ r₂ : ℕ) :
    M.evalSteps (2 * r₂ + 1) ⟨ι .movePos, r₁, r₂⟩ = some ⟨posExit, r₁ + r₂, 0⟩ ∧
      ∀ t, t < 2 * r₂ + 1 → ∃ c, M.evalSteps t ⟨ι .movePos, r₁, r₂⟩ = some c ∧
        (c.state = ι .movePos ∨ c.state = ι .movePosInc) :=
  evalSteps_loop_add (hM .movePos) (hM .movePosInc) r₁ r₂

/-- Restoration loop invariant for `divBranchConst` on the non-divisible branch. -/
theorem divBranchConst_restoreMul_loop {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : DivState p → S} {posExit zeroExit : S}
    (hM : ∀ q, M.trans (ι q) = some (divBranchConst p hp ι posExit zeroExit q)) (r₁ r₂ : ℕ) :
    M.evalSteps (r₂ * (p + 1) + 1) ⟨ι .restoreMul, r₁, r₂⟩ = some ⟨zeroExit, r₁ + p * r₂, 0⟩ ∧
      ∀ t, t < r₂ * (p + 1) + 1 → ∃ c, M.evalSteps t ⟨ι .restoreMul, r₁, r₂⟩ = some c ∧
        ∃ u : DivState p, c.state = ι u ∧ u ≠ .sub ⟨0, hp⟩ := by
  let st : ℕ → S := fun i ↦ if h : i < p then ι (.restoreAdd ⟨i, h⟩) else ι .restoreMul
  obtain ⟨hend, hmid⟩ := evalSteps_countdown (M := M) (p + 1)
    (fun k x ↦ ⟨ι .restoreMul, x, k⟩) (· + p)
    (fun c ↦ ∃ u : DivState p, c.state = ι u ∧ u ≠ .sub ⟨0, hp⟩) (fun k x ↦ by
      have hseq := evalSteps_incLeft_seq (M := M) st p (fun i hi ↦ by
        simp only [st, hi, ↓reduceDIte, hM, divBranchConst_def]) x k
      rw [show st 0 = ι (.restoreAdd ⟨0, hp⟩) by simp [st, hp]] at hseq
      simpa [st] using evalSteps_step_seq (fun t ↦ ⟨st t, x + t, k⟩) _
        (Machine.step_of_trans_decRight_succ (c := ⟨ι .restoreMul, x, k + 1⟩)
          (hM .restoreMul) rfl) hseq fun t ht ↦
        if htp : t < p then ⟨.restoreAdd ⟨t, htp⟩, by simp [st, htp], fun h ↦ by cases h⟩
        else ⟨.restoreMul, by simp [st, show t = p by omega], fun h ↦ by cases h⟩) r₂ r₁
  have h0 := Machine.step_of_trans_decRight_zero
    (c := ⟨ι .restoreMul, r₁ + p * r₂, 0⟩) (hM .restoreMul) rfl
  refine ⟨by rw [Machine.evalSteps_add, show M.evalSteps (r₂ * (p + 1)) ⟨ι .restoreMul, r₁, r₂⟩ =
      some ⟨ι .restoreMul, r₁ + p * r₂, 0⟩ by simpa [Nat.mul_comm p r₂] using hend,
    Option.bind_some, Machine.evalSteps_one, h0], (fun
    | 0, _ => ⟨_, rfl, .restoreMul, rfl, fun h ↦ by cases h⟩
    | t + 1, ht => hmid (t + 1) (Nat.succ_pos t) (by omega))⟩

private theorem divBranchConst_not_dvd_suffix {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : DivState p → S} {posExit zeroExit : S}
    (hM : ∀ q, M.trans (ι q) = some (divBranchConst p hp ι posExit zeroExit q))
    {rem q : ℕ} (hrem_pos : 0 < rem) (hrem_lt : rem < p) :
    ∃ T : ℕ, 0 < T ∧
      M.evalSteps T ⟨ι (.sub ⟨0, hp⟩), rem, q⟩ = some ⟨zeroExit, rem + p * q, 0⟩ ∧
      ∀ t, 0 < t → t < T → ∃ c, M.evalSteps t ⟨ι (.sub ⟨0, hp⟩), rem, q⟩ = some c ∧
        ∃ u : DivState p, c.state = ι u ∧ u ≠ .sub ⟨0, hp⟩ := by
  have hseq₁ := divBranchConst_sub_seq hM rem rem q hrem_lt.le le_rfl
  have hsub_end := hseq₁ rem le_rfl; simp only [hrem_lt, ↓reduceDIte, Nat.sub_self] at hsub_end
  have hzero := Machine.step_of_trans_decLeft_zero
    (c := ⟨ι (.sub ⟨rem, hrem_lt⟩), 0, q⟩) (hM (.sub ⟨rem, hrem_lt⟩)) rfl
  simp only [hrem_pos.ne', ↓reduceDIte] at hzero
  let st₂ : ℕ → S := fun i ↦
    if h : i < rem then ι (.addBack ⟨rem - 1 - i, by omega⟩) else ι .restoreMul
  have hseq₂ := evalSteps_incLeft_seq (M := M) st₂ rem (fun i hi ↦ by
    simp only [st₂, hi, ↓reduceDIte, hM, divBranchConst_def]
    by_cases hi1 : i + 1 < rem
    · simp [show rem - 1 - i ≠ 0 by omega, hi1, show rem - 1 - i - 1 = rem - 1 - (i + 1) by omega]
    · simp [show rem - 1 - i = 0 by omega, hi1]) 0 q
  rw [show st₂ 0 = ι (.addBack ⟨rem - 1, by omega⟩) by simp [st₂, hrem_pos]] at hseq₂
  have hadd_end : M.evalSteps rem ⟨ι (.addBack ⟨rem - 1, by omega⟩), 0, q⟩ =
      some ⟨ι .restoreMul, rem, q⟩ := by simpa [st₂] using hseq₂ rem le_rfl
  obtain ⟨hres_end, hres_mid⟩ := divBranchConst_restoreMul_loop hM rem q
  let P : Config S → Prop := fun c ↦ ∃ u : DivState p, c.state = ι u ∧ u ≠ .sub ⟨0, hp⟩
  obtain ⟨hsuf_end, hsuf_mid⟩ := evalSteps_join_lt P hadd_end hres_end (fun t _ hle ↦
    if htr : t < rem then ⟨_, hseq₂ t hle, .addBack ⟨rem - 1 - t, by omega⟩, by simp [st₂, htr],
      fun h ↦ by cases h⟩
    else by
      obtain rfl : t = rem := (by omega)
      exact ⟨_, hadd_end, .restoreMul, rfl, fun h ↦ by cases h⟩) (fun t _ ↦ hres_mid t)
  obtain ⟨hfin, hmid⟩ := evalSteps_join_step P hsub_end hzero hsuf_end (fun t _ hle ↦ by
      refine ⟨_, hseq₁ t hle, .sub ⟨t, by omega⟩, by simp [show t < p by omega], fun h ↦ ?_⟩
      have := congrArg Fin.val (DivState.sub.inj h); simp at this; omega)
    (fun | 0, _ => ⟨_, rfl, .addBack ⟨rem - 1, by omega⟩, rfl, fun h ↦ by cases h⟩
         | t + 1, ht => hsuf_mid (t + 1) (Nat.succ_pos t) ht)
  exact ⟨rem + 1 + (rem + (q * (p + 1) + 1)), by omega, hfin, hmid⟩

/-- Complete execution specification for `divBranchConst`. -/
theorem divBranchConst_exec {p : ℕ} {hp : 0 < p} {S : Type u} {M : Machine S}
    {ι : DivState p → S} {posExit zeroExit : S}
    (hM : ∀ q, M.trans (ι q) = some (divBranchConst p hp ι posExit zeroExit q)) (R : ℕ) :
    ∃ T : ℕ, 0 < T ∧
      M.evalSteps T ⟨ι (.sub ⟨0, hp⟩), R, 0⟩ =
        some (if p ∣ R then ⟨posExit, R / p, 0⟩ else ⟨zeroExit, R, 0⟩) ∧
      ∀ t, 0 < t → t < T → ∃ c, M.evalSteps t ⟨ι (.sub ⟨0, hp⟩), R, 0⟩ = some c ∧
        ∃ u : DivState p, c.state = ι u ∧ (u = .sub ⟨0, hp⟩ → 0 < c.reg₂) := by
  let q := R / p; let rem := R % p
  have hR : q * p + rem = R := by simpa [q, rem, mul_comm] using Nat.div_add_mod R p
  obtain ⟨hdiv_end, hdiv_mid⟩ := divBranchConst_div_loop hM q rem 0
  rw [hR] at hdiv_end hdiv_mid; rw [Nat.zero_add] at hdiv_end
  by_cases hdvd : p ∣ R
  · rw [show rem = 0 from Nat.mod_eq_zero_of_dvd hdvd] at hdiv_end
    have hzero := Machine.step_of_trans_decLeft_zero
      (c := ⟨ι (.sub ⟨0, hp⟩), 0, q⟩) (hM (.sub ⟨0, hp⟩)) rfl
    simp only [↓reduceDIte] at hzero
    obtain ⟨hmov_end, hmov_mid⟩ := divBranchConst_movePos_loop hM 0 q
    rw [Nat.zero_add] at hmov_end
    obtain ⟨hfin, hmid⟩ := evalSteps_join_step _ hdiv_end hzero hmov_end hdiv_mid
      fun t ht ↦ let ⟨c, hc, hs⟩ := hmov_mid t ht; ⟨c, hc, hs.elim
        (fun h ↦ ⟨.movePos, h, fun h' ↦ by cases h'⟩)
        (fun h ↦ ⟨.movePosInc, h, fun h' ↦ by cases h'⟩)⟩
    exact ⟨q * (p + 1) + 1 + (2 * q + 1), by omega, by simpa [hdvd, q] using hfin, hmid⟩
  · obtain ⟨Ts, _, hs_end, hs_mid⟩ := divBranchConst_not_dvd_suffix hM (q := q)
      (show 0 < rem from Nat.pos_of_ne_zero fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h))
      (Nat.mod_lt R hp)
    have hs_end' : M.evalSteps Ts ⟨ι (.sub ⟨0, hp⟩), rem, q⟩ = some ⟨zeroExit, R, 0⟩ := by
      simpa [show rem + p * q = R by rw [← hR, mul_comm q p]; omega] using hs_end
    obtain ⟨hfin, hmid⟩ := evalSteps_join_lt _ hdiv_end hs_end' hdiv_mid
      fun t ht hlt ↦ let ⟨c, hc, u, hcu, hu⟩ := hs_mid t ht hlt
        ⟨c, hc, u, hcu, fun heq ↦ absurd heq hu⟩
    exact ⟨q * (p + 1) + Ts, by omega, by simpa [hdvd] using hfin, hmid⟩

/-! ### Compilation from multi-counter machines to two-register machines -/

/-- Compiled control states for a `k`-counter machine over `Fin n`. -/
inductive CompiledState (k n : ℕ) : Type
  /-- Entry state corresponding to multi-counter control state `s`. -/ | entry (s : Fin n)
  /-- Multiplication gadget step adding `p_r` to `reg₂` while simulating `inc r` at `s`. -/
  | mulAdd (s : Fin n) (r : Fin k) (j : Fin (Nat.nth Nat.Prime r.val))
  /-- Multiplication restore loop at `s`. -/ | mulRestore (s : Fin n)
  /-- Multiplication gadget increment of `reg₁` at `s`. -/ | mulRestoreInc (s : Fin n)
  /-- Division gadget remainder counter step at `s` for prime `p_r`. -/
  | divSub (s : Fin n) (r : Fin k) (j : Fin (Nat.nth Nat.Prime r.val))
  /-- Division gadget quotient increment state at `s`. -/ | divIncQuo (s : Fin n)
  /-- Division gadget quotient-move loop at `s`. -/ | divMovePos (s : Fin n)
  /-- Division gadget quotient-move increment at `s`. -/ | divMovePosInc (s : Fin n)
  /-- Division gadget remainder restoration state at `s` for prime `p_r`. -/
  | divAddBack (s : Fin n) (r : Fin k) (j : Fin (Nat.nth Nat.Prime r.val))
  /-- Division gadget product-restoration loop at `s`. -/ | divRestoreMul (s : Fin n)
  /-- Division gadget product-restoration increment step at `s` for prime `p_r`. -/
  | divRestoreAdd (s : Fin n) (r : Fin k) (j : Fin (Nat.nth Nat.Prime r.val))

/-- Exact finite state count of `CompiledState k n`. -/
noncomputable def compiledStateCount (k n : ℕ) : ℕ :=
  n * (7 + 4 * ∑ r : Fin k, Nat.nth Nat.Prime r.val)

theorem compiledStateCount_def (k n : ℕ) :
    compiledStateCount k n = n * (7 + 4 * ∑ r : Fin k, Nat.nth Nat.Prime r.val) := by rfl

/-- Whenever `[NeZero n]`, the compiled state count `compiledStateCount k n` is nonzero. -/
instance instNeZero_compiledStateCount {k n : ℕ} [NeZero n] :
    NeZero (compiledStateCount k n) := by
  rw [compiledStateCount_def]; exact ⟨Nat.mul_ne_zero (NeZero.ne n) (by omega)⟩

private def compiledStateEquivSigma (k n : ℕ) :
    CompiledState k n ≃
      Fin n × (Fin 7 ⊕ (Fin 4 × ((r : Fin k) × Fin (Nat.nth Nat.Prime r.val)))) where
  toFun
    | .entry s => (s, .inl 0) | .mulRestore s => (s, .inl 1) | .mulRestoreInc s => (s, .inl 2)
    | .divIncQuo s => (s, .inl 3) | .divMovePos s => (s, .inl 4)
    | .divMovePosInc s => (s, .inl 5) | .divRestoreMul s => (s, .inl 6)
    | .mulAdd s r j => (s, .inr (0, ⟨r, j⟩)) | .divSub s r j => (s, .inr (1, ⟨r, j⟩))
    | .divAddBack s r j => (s, .inr (2, ⟨r, j⟩)) | .divRestoreAdd s r j => (s, .inr (3, ⟨r, j⟩))
  invFun
    | (s, .inl ⟨0, _⟩) => .entry s | (s, .inl ⟨1, _⟩) => .mulRestore s
    | (s, .inl ⟨2, _⟩) => .mulRestoreInc s | (s, .inl ⟨3, _⟩) => .divIncQuo s
    | (s, .inl ⟨4, _⟩) => .divMovePos s | (s, .inl ⟨5, _⟩) => .divMovePosInc s
    | (s, .inl ⟨6, _⟩) => .divRestoreMul s | (s, .inr (⟨0, _⟩, x)) => .mulAdd s x.1 x.2
    | (s, .inr (⟨1, _⟩, x)) => .divSub s x.1 x.2 | (s, .inr (⟨2, _⟩, x)) => .divAddBack s x.1 x.2
    | (s, .inr (⟨3, _⟩, x)) => .divRestoreAdd s x.1 x.2
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨s, ⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨r, j⟩⟩⟩
    · rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
    · rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

/-- Explicit bijection from `CompiledState k n` onto `Fin (compiledStateCount k n)`. -/
noncomputable def CompiledState.equivFin (k n : ℕ) :
    CompiledState k n ≃ Fin (compiledStateCount k n) :=
  (compiledStateEquivSigma k n).trans <| ((Equiv.refl (Fin n)).prodCongr
    (((Equiv.refl (Fin 7)).sumCongr (((Equiv.refl (Fin 4)).prodCongr finSigmaFinEquiv).trans
      finProdFinEquiv)).trans finSumFinEquiv)).trans finProdFinEquiv

private def mulEmb {k n : ℕ} (s : Fin n) (r : Fin k) :
    MulState (Nat.nth Nat.Prime r.val) → CompiledState k n
  | .loop => .entry s | .addRight j => .mulAdd s r j
  | .restoreLoop => .mulRestore s | .restoreInc => .mulRestoreInc s

private def divEmb {k n : ℕ} (s : Fin n) (r : Fin k) :
    DivState (Nat.nth Nat.Prime r.val) → CompiledState k n
  | .sub j => if j.val = 0 then .entry s else .divSub s r j
  | .incQuo => .divIncQuo s | .movePos => .divMovePos s | .movePosInc => .divMovePosInc s
  | .addBack j => .divAddBack s r j | .restoreMul => .divRestoreMul s
  | .restoreAdd j => .divRestoreAdd s r j

private theorem mulEmb_eq_entry_iff {k n : ℕ} {s s' : Fin n} {r : Fin k}
    {q : MulState (Nat.nth Nat.Prime r.val)} : mulEmb s r q = .entry s' ↔ q = .loop ∧ s = s' := by
  cases q <;> simp [mulEmb]

private theorem divEmb_eq_entry_iff {k n : ℕ} {s s' : Fin n} {r : Fin k}
    {q : DivState (Nat.nth Nat.Prime r.val)} :
    divEmb s r q = .entry s' ↔ q = .sub ⟨0, nthPrime_pos r.val⟩ ∧ s = s' := by
  cases q with
  | sub j =>
    dsimp [divEmb]; split_ifs with hj
    · obtain rfl : j = ⟨0, nthPrime_pos r.val⟩ := Fin.ext hj; simp
    · exact ⟨fun h ↦ by contradiction,
        fun h ↦ absurd (congrArg Fin.val (DivState.sub.inj h.1)) hj⟩
  | incQuo | movePos | movePosInc | addBack _ | restoreMul | restoreAdd _ => simp [divEmb]

namespace CounterMachine
variable {k n : ℕ}
private noncomputable def mulFor (s next : Fin n) (r : Fin k)
    (q : MulState (Nat.nth Nat.Prime r.val)) : Option (Instruction (CompiledState k n)) :=
  some (mulConst (Nat.nth Nat.Prime r.val) (nthPrime_pos r.val) (mulEmb s r) (.entry next) q)

private noncomputable def divFor (s p z : Fin n) (r : Fin k)
    (q : DivState (Nat.nth Nat.Prime r.val)) : Option (Instruction (CompiledState k n)) :=
  some (divBranchConst (Nat.nth Nat.Prime r.val) (nthPrime_pos r.val) (divEmb s r)
    (.entry p) (.entry z) q)

private noncomputable def onInc (M : CounterMachine k (Fin n)) (s : Fin n)
    (f : (r : Fin k) → Option (MulState (Nat.nth Nat.Prime r.val))) :
    Option (Instruction (CompiledState k n)) :=
  match M.trans s with | some (.inc r next) => (f r).bind (mulFor s next r) | _ => none

private noncomputable def onDec (M : CounterMachine k (Fin n)) (s : Fin n)
    (f : (r : Fin k) → Option (DivState (Nat.nth Nat.Prime r.val))) :
    Option (Instruction (CompiledState k n)) :=
  match M.trans s with | some (.dec r p z) => (f r).bind (divFor s p z r) | _ => none

/-- Compiled two-register machine on `CompiledState k n` simulating `M`. -/
noncomputable def compileBase (M : CounterMachine k (Fin n)) : Machine (CompiledState k n) where
  trans
    | .entry s => match M.trans s with
      | none => none | some (.inc r next) => mulFor s next r .loop
      | some (.dec r p z) => divFor s p z r (.sub ⟨0, nthPrime_pos r.val⟩)
    | .mulAdd s r j => onInc M s fun r' ↦ if h : r = r' then some (.addRight (h ▸ j)) else none
    | .mulRestore s => onInc M s fun _ ↦ some .restoreLoop
    | .mulRestoreInc s => onInc M s fun _ ↦ some .restoreInc
    | .divSub s r j => onDec M s fun r' ↦ if h : r = r' then some (.sub (h ▸ j)) else none
    | .divIncQuo s => onDec M s fun _ ↦ some .incQuo
    | .divMovePos s => onDec M s fun _ ↦ some .movePos
    | .divMovePosInc s => onDec M s fun _ ↦ some .movePosInc
    | .divAddBack s r j => onDec M s fun r' ↦ if h : r = r' then some (.addBack (h ▸ j)) else none
    | .divRestoreMul s => onDec M s fun _ ↦ some .restoreMul
    | .divRestoreAdd s r j =>
      onDec M s fun r' ↦ if h : r = r' then some (.restoreAdd (h ▸ j)) else none

private theorem compileBase_trans_entry_none {M : CounterMachine k (Fin n)} {s : Fin n}
    (h : M.trans s = none) : (compileBase M).trans (.entry s) = none := by simp [compileBase, h]

private theorem compileBase_trans_mulEmb {M : CounterMachine k (Fin n)} {s next : Fin n}
    {r : Fin k} (h : M.trans s = some (.inc r next)) (q : MulState (Nat.nth Nat.Prime r.val)) :
    (compileBase M).trans (mulEmb s r q) = some
      (mulConst (Nat.nth Nat.Prime r.val) (nthPrime_pos r.val) (mulEmb s r) (.entry next) q) := by
  cases q <;> simp [compileBase, mulEmb, onInc, mulFor, h]

private theorem compileBase_trans_divEmb {M : CounterMachine k (Fin n)}
    {s posNext zeroNext : Fin n} {r : Fin k} (h : M.trans s = some (.dec r posNext zeroNext))
    (q : DivState (Nat.nth Nat.Prime r.val)) :
    (compileBase M).trans (divEmb s r q) =
      some (divBranchConst (Nat.nth Nat.Prime r.val) (nthPrime_pos r.val) (divEmb s r)
        (.entry posNext) (.entry zeroNext) q) := by
  cases q <;> first
    | (dsimp [divEmb]; split_ifs with hj
       · obtain rfl : _ = ⟨0, nthPrime_pos r.val⟩ := Fin.ext hj; simp [compileBase, divFor, h]
       · simp [compileBase, onDec, divFor, h])
    | simp [compileBase, divEmb, onDec, divFor, h]

private noncomputable def embedBase (c : CounterConfig k (Fin n)) : Config (CompiledState k n) :=
  ⟨.entry c.state, encodeRegs c.regs, 0⟩

private theorem embedBase_injective : Function.Injective (embedBase (k := k) (n := n)) := by
  intro c₁ c₂ h; simp only [embedBase, Config.mk.injEq, CompiledState.entry.injEq] at h
  exact CounterConfig.ext h.1 (encodeRegs_injective h.2.1)

private theorem evalSteps_ne_embedBase {M : Machine (CompiledState k n)} {Q : Type*}
    (emb : Q → CompiledState k n) {start : Q} {c₀ : CounterConfig k (Fin n)} {t : ℕ}
    (hemb0 : emb start = .entry c₀.state) (hemb_iff : ∀ q s', emb q = .entry s' → q = start)
    (hmid : ∃ c, M.evalSteps t ⟨emb start, encodeRegs c₀.regs, 0⟩ = some c ∧
      ∃ q, c.state = emb q ∧ (q = start → 0 < c.reg₂)) (c' : CounterConfig k (Fin n)) :
    M.evalSteps t (embedBase c₀) ≠ some (embedBase c') := by
  intro heq; obtain ⟨c, hc, q, hcq, hpos⟩ := hmid
  rw [embedBase, ← hemb0, hc, Option.some.injEq] at heq; subst heq
  have := hpos (hemb_iff q c'.state hcq.symm); simp [embedBase] at this

private theorem compileBase_macro_step (M : CounterMachine k (Fin n))
    {c₀ : CounterConfig k (Fin n)} {inst : CounterInstruction k (Fin n)}
    (h : M.trans c₀.state = some inst) :
    ∃ T c₁, 0 < T ∧ M.step c₀ = some c₁ ∧
      (compileBase M).evalSteps T (embedBase c₀) = some (embedBase c₁) ∧
      ∀ t, 0 < t → t < T →
        ∀ c', (compileBase M).evalSteps t (embedBase c₀) ≠ some (embedBase c') := by
  cases inst with
  | inc r next =>
    obtain ⟨T, hT, hfin, hmid⟩ :=
      mulConst_exec (compileBase_trans_mulEmb (M := M) h) (encodeRegs c₀.regs)
    exact ⟨T, ⟨next, Function.update c₀.regs r (c₀.regs r + 1)⟩, hT,
      CounterMachine.step_of_trans_inc h,
      by simpa [embedBase, mulEmb, encodeRegs_update_succ, mul_comm] using hfin,
      fun t ht hlt c' ↦ evalSteps_ne_embedBase (mulEmb c₀.state r) rfl
        (fun _ _ hs ↦ (mulEmb_eq_entry_iff.1 hs).1) (hmid t ht hlt) c'⟩
  | dec r posNext zeroNext =>
    obtain ⟨T, hT, hfin, hmid⟩ :=
      divBranchConst_exec (compileBase_trans_divEmb (M := M) h) (encodeRegs c₀.regs)
    have hfin' : (compileBase M).evalSteps T (embedBase c₀) =
        some (if Nat.nth Nat.Prime r.val ∣ encodeRegs c₀.regs then
          ⟨.entry posNext, encodeRegs c₀.regs / Nat.nth Nat.Prime r.val, 0⟩
        else ⟨.entry zeroNext, encodeRegs c₀.regs, 0⟩) := by simpa [embedBase, divEmb] using hfin
    let hmid' := fun t ht hlt c' ↦ evalSteps_ne_embedBase (divEmb c₀.state r) (by simp [divEmb])
      (fun _ _ hs ↦ (divEmb_eq_entry_iff.1 hs).1) (hmid t ht hlt) c'
    have hdvd := nthPrime_dvd_encodeRegs_iff c₀.regs r
    rcases hr : c₀.regs r with _ | v
    · exact ⟨T, ⟨zeroNext, c₀.regs⟩, hT, CounterMachine.step_of_trans_dec_zero h hr,
        by simpa [embedBase, hdvd, hr] using hfin', hmid'⟩
    · exact ⟨T, ⟨posNext, Function.update c₀.regs r v⟩, hT,
        CounterMachine.step_of_trans_dec_succ h hr,
        by simpa [embedBase, hdvd, hr, encodeRegs_div_nthPrime c₀.regs r hr] using hfin', hmid'⟩

private theorem compileBase_reachable_of_reachable (M : CounterMachine k (Fin n))
    {c₀ c : CounterConfig k (Fin n)} (h : M.Reachable c₀ c) :
    (compileBase M).Reachable (embedBase c₀) (embedBase c) := by
  refine CounterMachine.Reachable.head_induction
    (P := fun x ↦ (compileBase M).Reachable (embedBase x) (embedBase c))
    (Machine.Reachable.refl (embedBase c)) (fun {c₁ c'} hstep _ ih ↦ ?_) h
  rcases hm : M.trans c₁.state with _ | inst
  · rw [CounterMachine.step_of_trans_none hm] at hstep; cases hstep
  · obtain ⟨T, c₁', _, hstep', hev, _⟩ := compileBase_macro_step M hm
    rw [hstep] at hstep'; cases hstep'; exact (Machine.Reachable.of_evalSteps hev).trans ih

private theorem reachable_of_compileBase_reachable (M : CounterMachine k (Fin n))
    {c₀ c : CounterConfig k (Fin n)}
    (h : (compileBase M).Reachable (embedBase c₀) (embedBase c)) : M.Reachable c₀ c := by
  rcases h with ⟨N, hN⟩; induction N using Nat.strong_induction_on generalizing c₀ with
  | _ N ih => cases N with
    | zero =>
      simp only [Machine.evalSteps_zero, Option.some.injEq] at hN; rw [embedBase_injective hN]
    | succ N' =>
      rcases hm : M.trans c₀.state with _ | inst
      · rw [Machine.evalSteps_eq_none_of_trans_none (compileBase_trans_entry_none hm)
          (Nat.succ_pos N')] at hN; cases hN
      · obtain ⟨T, c₁, hT, hstep, hev, hno⟩ := compileBase_macro_step M hm
        by_cases hlt : N' + 1 < T; · exact absurd hN (hno (N' + 1) (Nat.succ_pos N') hlt c)
        · have hadd := (compileBase M).evalSteps_add T (N' + 1 - T) (embedBase c₀)
          rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt), hN, hev, Option.bind_some] at hadd
          exact (CounterMachine.Reachable.step hstep).trans
            (ih (N' + 1 - T) (Nat.sub_lt (Nat.succ_pos N') hT) hadd.symm)

/-- Compiled two-register machine on `Fin (compiledStateCount k n)` simulating `M`. -/
noncomputable def compile (M : CounterMachine k (Fin n)) :
    Machine (Fin (compiledStateCount k n)) :=
  (compileBase M).mapEquiv (CompiledState.equivFin k n)

/-- Definitional equality for `CounterMachine.compile`. -/
theorem compile_def (M : CounterMachine k (Fin n)) :
    M.compile = (compileBase M).mapEquiv (CompiledState.equivFin k n) := by rfl

/-- Embedding of `c` storing `encodeRegs c.regs` in `reg₁` and `0` in `reg₂`. -/
noncomputable def embedConfig (k n : ℕ) (c : CounterConfig k (Fin n)) :
    Config (Fin (compiledStateCount k n)) :=
  ⟨CompiledState.equivFin k n (.entry c.state), encodeRegs c.regs, 0⟩

/-- Definitional equality for `CounterMachine.embedConfig`. -/
theorem embedConfig_def (k n : ℕ) (c : CounterConfig k (Fin n)) : embedConfig k n c =
    ⟨CompiledState.equivFin k n (.entry c.state), encodeRegs c.regs, 0⟩ := by rfl

/-- The configuration embedding `CounterMachine.embedConfig k n` is injective. -/
theorem embedConfig_injective (k n : ℕ) : Function.Injective (embedConfig k n) := fun _ _ h ↦
  embedBase_injective (Config.map_injective (CompiledState.equivFin k n).injective h)

/-- Exact forward and backward simulation between `M` and `M.compile`. -/
theorem compile_reachable_iff (M : CounterMachine k (Fin n)) (c₀ c : CounterConfig k (Fin n)) :
    M.Reachable c₀ c ↔ M.compile.Reachable (embedConfig k n c₀) (embedConfig k n c) := by
  have hemb (x : CounterConfig k (Fin n)) :
      embedConfig k n x = (embedBase x).map (CompiledState.equivFin k n) := rfl
  rw [hemb c₀, hemb c, compile_def, Machine.reachable_mapEquiv_iff]
  exact ⟨compileBase_reachable_of_reachable M, reachable_of_compileBase_reachable M⟩

/-- Every `k`-counter machine on `Fin n` simulates via a two-register machine on `Fin m`. -/
theorem exists_twoRegister_simulation {k n : ℕ} [NeZero n] (M : CounterMachine k (Fin n)) :
    ∃ (m : ℕ) (_ : NeZero m) (M' : Machine (Fin m))
      (embed : CounterConfig k (Fin n) → Config (Fin m)),
      Function.Injective embed ∧ ∀ c₀ c, M.Reachable c₀ c ↔ M'.Reachable (embed c₀) (embed c) :=
  ⟨compiledStateCount k n, instNeZero_compiledStateCount, M.compile,
    embedConfig k n, embedConfig_injective k n, M.compile_reachable_iff⟩
end CounterMachine

/-! ### Non-vacuity and separation witnesses -/

/-- Three-state two-register Minsky machine transferring `reg₁` into `reg₂`. -/
def addLeftToRight : Machine (Fin 3) where
  trans | 0 => some (.decLeft 1 2) | 1 => some (.incRight 0) | 2 => none

theorem addLeftToRight_def : addLeftToRight =
    ⟨fun | 0 => some (.decLeft 1 2) | 1 => some (.incRight 0) | 2 => none⟩ := by rfl

/-- `addLeftToRight` computes addition `a + b` in `reg₂` and halts in state `2`. -/
theorem addLeftToRight_reachable (a b : ℕ) :
    addLeftToRight.Reachable ⟨0, a, b⟩ ⟨2, 0, a + b⟩ := by
  induction a generalizing b with
  | zero =>
    simpa using Machine.Reachable.step
      (Machine.step_of_trans_decLeft_zero (M := addLeftToRight) (c := ⟨0, 0, b⟩) rfl rfl)
  | succ a ih =>
    have h1 :=
      Machine.step_of_trans_decLeft_succ (M := addLeftToRight) (c := ⟨0, a + 1, b⟩) rfl rfl
    have h2 := Machine.step_of_trans_incRight (M := addLeftToRight) (c := ⟨1, a, b⟩) rfl
    exact (Machine.Reachable.step h1).trans ((Machine.Reachable.step h2).trans
      (by simpa [show a + (b + 1) = a + 1 + b by omega] using ih (b + 1)))

/-- `addLeftToRight` halts from every initial configuration `⟨0, a, b⟩`. -/
theorem addLeftToRight_halts (a b : ℕ) : addLeftToRight.Halts ⟨0, a, b⟩ :=
  ⟨⟨2, 0, a + b⟩, addLeftToRight_reachable a b, rfl⟩

/-- Two-state machine looping forever in state `0` while incrementing `reg₁`. -/
def loopMachine : Machine (Fin 2) where
  trans | 0 => some (.incLeft 0) | 1 => none

theorem loopMachine_def : loopMachine = ⟨fun | 0 => some (.incLeft 0) | 1 => none⟩ := by rfl

private theorem loopMachine_state_invariant {c₀ c : Config (Fin 2)}
    (hr : loopMachine.Reachable c₀ c) (hc : c₀.state = 0) : c.state = 0 := by
  rcases hr with ⟨n, hn⟩; induction n generalizing c₀ with
  | zero => simp only [Machine.evalSteps_zero, Option.some.injEq] at hn; exact hn ▸ hc
  | succ n ih => rw [Machine.evalSteps_succ, Machine.step_of_trans_incLeft
      (show loopMachine.trans c₀.state = some (.incLeft 0) by simp [loopMachine, hc]),
      Option.bind_some] at hn; exact ih rfl hn

/-- State `1` is unreachable from `⟨0, 0, 0⟩` in `loopMachine`. -/
theorem not_reachable_loopMachine : ¬ loopMachine.Reachable ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ := fun hr ↦ by
  have hst := loopMachine_state_invariant hr rfl; simp at hst

/-- `loopMachine` never halts from `⟨0, 0, 0⟩`. -/
theorem not_halts_loopMachine : ¬ loopMachine.Halts ⟨0, 0, 0⟩ := by
  rintro ⟨c', hr, hhalt⟩; have hst := loopMachine_state_invariant hr rfl
  rw [Machine.isHalted_iff] at hhalt; simp [loopMachine, hst] at hhalt

/-- Five-state 3-counter machine adding counters `0` and `1` into counter `2`. -/
def transferThreeCounter : CounterMachine 3 (Fin 5) where
  trans
    | 0 => some (.dec 0 1 2) | 1 => some (.inc 2 0)
    | 2 => some (.dec 1 3 4) | 3 => some (.inc 2 2) | 4 => none

theorem transferThreeCounter_def :
    transferThreeCounter = ⟨fun
      | 0 => some (.dec 0 1 2) | 1 => some (.inc 2 0)
      | 2 => some (.dec 1 3 4) | 3 => some (.inc 2 2) | 4 => none⟩ := by rfl

/-- The compiled image of `transferThreeCounter` reaches `![0, 0, 3]` from `![2, 1, 0]`. -/
theorem transferThreeCounter_compiled_reachable :
    transferThreeCounter.compile.Reachable (CounterMachine.embedConfig 3 5 ⟨0, ![2, 1, 0]⟩)
      (CounterMachine.embedConfig 3 5 ⟨4, ![0, 0, 3]⟩) := by
  refine (transferThreeCounter.compile_reachable_iff _ _).1 ⟨8, ?_⟩
  simp only [CounterMachine.evalSteps_succ, CounterMachine.evalSteps_zero,
    CounterMachine.step_def, transferThreeCounter, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Function.update_apply, Fin.reduceEq, ↓reduceIte, Option.bind_some,
    Option.some.injEq]
  exact CounterConfig.ext rfl (funext fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ | i <;> [rfl; rfl; rfl; omega])

private def threeCounterPotential (c : CounterConfig 3 (Fin 5)) : ℕ :=
  c.regs 0 + c.regs 1 + c.regs 2 + if c.state = 1 ∨ c.state = 3 then 1 else 0

private theorem transferThreeCounter_step_potential {c₁ c₂ : CounterConfig 3 (Fin 5)}
    (h : transferThreeCounter.step c₁ = some c₂) :
    threeCounterPotential c₂ = threeCounterPotential c₁ := by
  rcases c₁ with ⟨⟨s, hs⟩, regs⟩; rw [CounterMachine.step_def] at h
  rcases show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega with
    rfl | rfl | rfl | rfl | rfl <;> dsimp [transferThreeCounter] at h
  · cases hr : regs 0 <;> rw [hr] at h <;> cases h <;> simp [threeCounterPotential, hr]; omega
  · cases h; simp [threeCounterPotential]; omega
  · cases hr : regs 1 <;> rw [hr] at h <;> cases h <;> simp [threeCounterPotential, hr]; omega
  · cases h; simp [threeCounterPotential]; omega
  · cases h

/-- `transferThreeCounter.compile` cannot reach `![0, 0, 2]` from `![2, 1, 0]`. -/
theorem transferThreeCounter_compiled_not_reachable :
    ¬ transferThreeCounter.compile.Reachable (CounterMachine.embedConfig 3 5 ⟨0, ![2, 1, 0]⟩)
      (CounterMachine.embedConfig 3 5 ⟨4, ![0, 0, 2]⟩) := fun hr ↦ by
  have hpot := CounterMachine.Reachable.head_induction
    (P := fun x ↦ threeCounterPotential ⟨4, ![0, 0, 2]⟩ = threeCounterPotential x) rfl
    (fun hs _ ih ↦ ih.trans (transferThreeCounter_step_potential hs))
    ((transferThreeCounter.compile_reachable_iff _ _).2 hr)
  simp [threeCounterPotential] at hpot
end Minsky
