module

public import PaperLib.Computability.Halting.MinskyMachine

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Composable Counter Programs and Compilation of Primitive Recursive Functions

This module develops composable finite-state $k$-counter submachines (`Minsky.CounterProgram`)
with universal embedding into ambient `CounterMachine`s, register-relabeling transport, arithmetic
and Cantor pairing/unpairing gadgets, and a compiler from all unary primitive recursive functions
(`Nat.Primrec`) to finite-state $k$-counter machines under standard Lean axioms.

## Main declarations

- `Minsky.CounterInstruction.{map, mapRegs}`, `Minsky.CounterConfig.map`,
  `Minsky.CounterMachine.{mapEquiv, halts_mapEquiv_iff, reachable_unique_of_isHalted}`,
  `Minsky.Machine.reachable_unique_of_isHalted`: maps, equivalence transport, and determinism.
- `Minsky.resolveExit`, `Minsky.CounterProgram`, `Minsky.CounterProgram.{toMachine,
  embed_evalSteps, embed_reachable, mapEquiv, noop, inc1, decClamp, seq, decBranch, decLoop,
  mapRegs, toFinMachine}`: composable open $k$-counter submachines and embedding.
- `Minsky.CounterProgram.{clearReg, moveAdd, copyAdd, copyReg, ifZero, subClamp, mulAdd, cmpLt,
  pairProg, sqrtProg, unpairProg}`: arithmetic and Cantor pairing/unpairing gadgets.
- `Minsky.succProgram`, `Minsky.succProgram_runsTo`, `Minsky.CounterProgram.exists_of_natPrimrec`,
  `Minsky.CounterMachine.compile_natPrimrec`: compilation of all unary primitive recursive
  functions into finite-state $k$-counter machines.

## References

* Qian Chen, Tenyo Takahashi, *Most Properties are Undecidable for Transitive Tense Logics*,
  arXiv:2606.31863 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Minsky

universe u v w

/-! ### Counter instruction maps, configuration maps, and determinism -/

namespace CounterInstruction
variable {k k₁ k₂ : ℕ} {S : Type u} {T : Type v}
/-- Map control states in `CounterInstruction k S` along `f : S → T`. -/
def map (f : S → T) : CounterInstruction k S → CounterInstruction k T
  | .inc r n => .inc r (f n) | .dec r p z => .dec r (f p) (f z)

@[simp, grind =] theorem map_inc (f : S → T) (r : Fin k) (n : S) :
    (inc r n).map f = inc r (f n) := by rfl

@[simp, grind =] theorem map_dec (f : S → T) (r : Fin k) (p z : S) :
    (dec r p z).map f = dec r (f p) (f z) := by rfl

@[simp] theorem map_id (i : CounterInstruction k S) : i.map id = i := by cases i <;> rfl

@[simp] theorem map_comp {U : Type w} (g : T → U) (f : S → T) (i : CounterInstruction k S) :
    (i.map f).map g = i.map (g ∘ f) := by cases i <;> rfl

/-- Relabel counter indices in `CounterInstruction k₁ S` along `σ : Fin k₁ → Fin k₂`. -/
def mapRegs (σ : Fin k₁ → Fin k₂) : CounterInstruction k₁ S → CounterInstruction k₂ S
  | .inc r n => .inc (σ r) n | .dec r p z => .dec (σ r) p z

@[simp, grind =] theorem mapRegs_inc (σ : Fin k₁ → Fin k₂) (r : Fin k₁) (n : S) :
    (inc r n).mapRegs σ = inc (σ r) n := by rfl

@[simp, grind =] theorem mapRegs_dec (σ : Fin k₁ → Fin k₂) (r : Fin k₁) (p z : S) :
    (dec r p z).mapRegs σ = dec (σ r) p z := by rfl

@[simp] theorem mapRegs_id (i : CounterInstruction k S) : i.mapRegs id = i := by cases i <;> rfl
end CounterInstruction

namespace CounterConfig
variable {k : ℕ} {S : Type u} {T : Type v}
/-- Relabel the control state of `CounterConfig k S` along `f : S → T`. -/
def map (f : S → T) (c : CounterConfig k S) : CounterConfig k T := ⟨f c.state, c.regs⟩

theorem map_def (f : S → T) (c : CounterConfig k S) : c.map f = ⟨f c.state, c.regs⟩ := by rfl

@[simp, grind =] theorem map_state (f : S → T) (c : CounterConfig k S) :
    (c.map f).state = f c.state := by rfl

@[simp, grind =] theorem map_regs (f : S → T) (c : CounterConfig k S) :
    (c.map f).regs = c.regs := by rfl

@[simp] theorem map_id (c : CounterConfig k S) : c.map id = c := by rfl

/-- Injectivity of `CounterConfig.map f` whenever `f` is injective. -/
theorem map_injective {f : S → T} (hf : Function.Injective f) :
    Function.Injective (CounterConfig.map (k := k) f) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
  simp only [map_def, mk.injEq] at h; exact CounterConfig.ext (hf h.1) h.2
end CounterConfig

namespace CounterMachine
variable {k : ℕ} {S : Type u} {T : Type v}
/-- Transport a `k`-counter machine along a state equivalence `e : S ≃ T`. -/
def mapEquiv (e : S ≃ T) (M : CounterMachine k S) : CounterMachine k T :=
  ⟨fun t ↦ (M.trans (e.symm t)).map (CounterInstruction.map e)⟩

theorem mapEquiv_def (e : S ≃ T) (M : CounterMachine k S) :
    M.mapEquiv e = ⟨fun t ↦ (M.trans (e.symm t)).map (CounterInstruction.map e)⟩ := by rfl

@[simp, grind =] theorem mapEquiv_trans (e : S ≃ T) (M : CounterMachine k S) (s : S) :
    (M.mapEquiv e).trans (e s) = (M.trans s).map (CounterInstruction.map e) := by
  rw [mapEquiv_def]; simp

@[simp] theorem step_mapEquiv (e : S ≃ T) (M : CounterMachine k S) (c : CounterConfig k S) :
    (M.mapEquiv e).step (c.map e) = (M.step c).map (CounterConfig.map e) := by
  rw [step_def, step_def, CounterConfig.map_state, mapEquiv_trans]
  cases M.trans c.state with | none => rfl | some i => cases i with
    | inc r n => rfl | dec r p z => cases h : c.regs r <;> simp [CounterConfig.map_def, h]

@[simp] theorem evalSteps_mapEquiv (e : S ≃ T) (M : CounterMachine k S) (n : ℕ)
    (c : CounterConfig k S) :
    (M.mapEquiv e).evalSteps n (c.map e) = (M.evalSteps n c).map (CounterConfig.map e) := by
  induction n generalizing c with | zero => simp [evalSteps_zero] | succ n ih =>
    rw [evalSteps_succ, evalSteps_succ, step_mapEquiv]
    cases M.step c with | none => rfl | some c' => simpa using ih c'

@[simp] theorem reachable_mapEquiv_iff (e : S ≃ T) (M : CounterMachine k S)
    (c₀ c : CounterConfig k S) :
    (M.mapEquiv e).Reachable (c₀.map e) (c.map e) ↔ M.Reachable c₀ c := by
  simp only [reachable_iff_exists_evalSteps, evalSteps_mapEquiv]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n, by rw [hn]; rfl⟩⟩
  obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.1 hn
  exact ⟨n, (CounterConfig.map_injective e.injective heq) ▸ hc'⟩

/-- Halting equivalence under `CounterMachine.mapEquiv`. -/
theorem halts_mapEquiv_iff (e : S ≃ T) (M : CounterMachine k S) (c : CounterConfig k S) :
    (M.mapEquiv e).Halts (c.map e) ↔ M.Halts c := by
  simp only [halts_iff]
  refine ⟨fun ⟨d, hd, hh⟩ ↦ ⟨d.map e.symm, (reachable_mapEquiv_iff e M c _).1
      (by rwa [show (d.map e.symm).map e = d by ext <;> simp]),
      by simpa [isHalted_iff, mapEquiv_def, Option.map_eq_none_iff] using hh⟩,
    fun ⟨c', hc', hh⟩ ↦ ⟨c'.map e, (reachable_mapEquiv_iff e M c c').2 hc',
      by simpa [isHalted_iff] using hh⟩⟩

/-- Determinism of `CounterMachine`: at most one halted configuration is reachable from `c₀`. -/
theorem reachable_unique_of_isHalted {M : CounterMachine k S} {c₀ c₁ c₂ : CounterConfig k S}
    (h₁ : M.Reachable c₀ c₁) (hh₁ : M.IsHalted c₁)
    (h₂ : M.Reachable c₀ c₂) (hh₂ : M.IsHalted c₂) : c₁ = c₂ := by
  obtain ⟨n₁, hn₁⟩ := (reachable_iff_exists_evalSteps _ _ _).1 h₁
  obtain ⟨n₂, hn₂⟩ := (reachable_iff_exists_evalSteps _ _ _).1 h₂
  rcases le_total n₁ n₂ with hle | hle
  · have ha := M.evalSteps_add n₁ (n₂ - n₁) c₀; rw [Nat.add_sub_cancel' hle, hn₁, hn₂] at ha
    exact ((Reachable.of_evalSteps ha.symm).eq_of_trans_none ((isHalted_iff M c₁).1 hh₁)).symm
  · have ha := M.evalSteps_add n₂ (n₁ - n₂) c₀; rw [Nat.add_sub_cancel' hle, hn₂, hn₁] at ha
    exact (Reachable.of_evalSteps ha.symm).eq_of_trans_none ((isHalted_iff M c₂).1 hh₂)
end CounterMachine

namespace Machine
variable {S : Type u}
/-- Determinism of `Machine`: at most one halted configuration is reachable from `c₀`. -/
theorem reachable_unique_of_isHalted {M : Machine S} {c₀ c₁ c₂ : Config S}
    (h₁ : M.Reachable c₀ c₁) (hh₁ : M.IsHalted c₁)
    (h₂ : M.Reachable c₀ c₂) (hh₂ : M.IsHalted c₂) : c₁ = c₂ := by
  obtain ⟨n₁, hn₁⟩ := (reachable_iff_exists_evalSteps _ _ _).1 h₁
  obtain ⟨n₂, hn₂⟩ := (reachable_iff_exists_evalSteps _ _ _).1 h₂
  rcases le_total n₁ n₂ with hle | hle
  · have ha := M.evalSteps_add n₁ (n₂ - n₁) c₀; rw [Nat.add_sub_cancel' hle, hn₁, hn₂] at ha
    exact ((Reachable.of_evalSteps ha.symm).eq_of_trans_none ((isHalted_iff M c₁).1 hh₁)).symm
  · have ha := M.evalSteps_add n₂ (n₁ - n₂) c₀; rw [Nat.add_sub_cancel' hle, hn₂, hn₁] at ha
    exact (Reachable.of_evalSteps ha.symm).eq_of_trans_none ((isHalted_iff M c₂).1 hh₂)
end Machine

/-! ### Composable open `k`-counter programs and universal embedding -/

/-- Resolve `Option Q` into `S`, mapping `none` to `exit` and `some q` to `ι q`. -/
def resolveExit {Q : Type u} {S : Type v} (ι : Q → S) (exit : S) : Option Q → S
  | none => exit | some q => ι q

@[simp, grind =] theorem resolveExit_none {Q : Type u} {S : Type v} (ι : Q → S) (exit : S) :
    resolveExit ι exit none = exit := by rfl

@[simp, grind =] theorem resolveExit_some {Q : Type u} {S : Type v} (ι : Q → S) (exit : S) (q : Q) :
    resolveExit ι exit (some q) = ι q := by rfl

/-- Open deterministic `k`-counter submachine over internal states `Q` with exit sentinel `none`. -/
@[ext] structure CounterProgram (k : ℕ) (Q : Type u) : Type u where
  /-- Initial internal state, or `none` to exit immediately without taking steps. -/
  entry : Option Q
  /-- Instruction assigned to each internal control state `q : Q`, targeting `Option Q`. -/
  next : Q → CounterInstruction k (Option Q)

namespace CounterProgram
variable {k : ℕ} {Q : Type u}

/-- Default no-op `CounterProgram` when `NeZero k`. -/
instance instInhabited [NeZero k] : Inhabited (CounterProgram k Q) := ⟨⟨none, fun _ ↦ .inc 0 none⟩⟩

/-- Nontriviality of `CounterProgram k Q` when `NeZero k` and `Nonempty Q`. -/
instance instNontrivial [NeZero k] [Nonempty Q] : Nontrivial (CounterProgram k Q) :=
  let ⟨q⟩ := ‹Nonempty Q›
  ⟨⟨⟨none, fun _ ↦ .inc 0 none⟩, ⟨some q, fun _ ↦ .inc 0 none⟩, fun h ↦ by cases h⟩⟩

/-- Standalone `CounterMachine k (Option Q)` halting at `none`. -/
def toMachine (P : CounterProgram k Q) : CounterMachine k (Option Q) where
  trans | none => none | some q => some (P.next q)

theorem toMachine_def (P : CounterProgram k Q) :
    P.toMachine = ⟨fun | none => none | some q => some (P.next q)⟩ := by rfl

@[simp, grind =] theorem toMachine_trans_none (P : CounterProgram k Q) :
    P.toMachine.trans none = none := by rfl

@[simp, grind =] theorem toMachine_trans_some (P : CounterProgram k Q) (q : Q) :
    P.toMachine.trans (some q) = some (P.next q) := by rfl

/-- Universal embedding theorem: any `T`-step run of `P.toMachine` to `none` executes identically
inside any ambient `M : CounterMachine k S` matching `P.next` along `ι` with exit `exit`. -/
theorem embed_evalSteps {S : Type v} (P : CounterProgram k Q) {M : CounterMachine k S}
    {ι : Q → S} {exit : S}
    (hM : ∀ q, M.trans (ι q) = some ((P.next q).map (resolveExit ι exit)))
    {T : ℕ} {r₀ r₁ : Fin k → ℕ}
    (hrun : P.toMachine.evalSteps T ⟨P.entry, r₀⟩ = some ⟨none, r₁⟩) :
    M.evalSteps T ⟨resolveExit ι exit P.entry, r₀⟩ = some ⟨exit, r₁⟩ ∧
      ∀ t < T, ∃ (c : CounterConfig k (Option Q)) (q : Q),
        P.toMachine.evalSteps t ⟨P.entry, r₀⟩ = some c ∧ c.state = some q ∧
          M.evalSteps t ⟨resolveExit ι exit P.entry, r₀⟩ = some ⟨ι q, c.regs⟩ := by
  have hp : ∀ t ≤ T, ∃ c : CounterConfig k (Option Q),
      P.toMachine.evalSteps t ⟨P.entry, r₀⟩ = some c ∧ (t < T → ∃ q : Q, c.state = some q) ∧
        M.evalSteps t ⟨resolveExit ι exit P.entry, r₀⟩ =
          some ⟨resolveExit ι exit c.state, c.regs⟩ := fun t ht ↦ by
    induction t with
    | zero =>
      refine ⟨⟨P.entry, r₀⟩, P.toMachine.evalSteps_zero _, fun h0 ↦ ?_, M.evalSteps_zero _⟩
      cases he : P.entry with
      | none => rw [he, CounterMachine.evalSteps_eq_none_of_trans_none rfl h0] at hrun; cases hrun
      | some q => exact ⟨q, rfl⟩
    | succ t ih =>
      obtain ⟨ct, hct, hqt, hMt⟩ := ih (Nat.le_of_succ_le ht); obtain ⟨q, hq⟩ := hqt (by omega)
      have htP : P.toMachine.trans ct.state = some (P.next q) := by rw [hq, toMachine_trans_some]
      obtain ⟨c', hc', hMe⟩ : ∃ c', P.toMachine.step ct = some c' ∧
          M.step ⟨ι q, ct.regs⟩ = some ⟨resolveExit ι exit c'.state, c'.regs⟩ := by
        rw [CounterMachine.step_def, htP, CounterMachine.step_def, hM q]
        dsimp only
        cases P.next q with
        | inc r n => exact ⟨⟨n, Function.update ct.regs r (ct.regs r + 1)⟩, rfl, rfl⟩
        | dec r p z =>
          cases hreg : ct.regs r with
          | zero => exact ⟨⟨z, ct.regs⟩, by simp [hreg], by simp [hreg]⟩
          | succ v => exact ⟨⟨p, Function.update ct.regs r v⟩, by simp [hreg], by simp [hreg]⟩
      have hP1 : P.toMachine.evalSteps (t + 1) ⟨P.entry, r₀⟩ = some c' := by
        rw [CounterMachine.evalSteps_succ_right, hct, Option.bind_some, hc']
      refine ⟨c', hP1, fun hlt ↦ ?_, by
        rw [CounterMachine.evalSteps_succ_right, hMt, Option.bind_some, hq]; exact hMe⟩
      have ha := P.toMachine.evalSteps_add (t + 1) (T - (t + 1)) ⟨P.entry, r₀⟩
      rw [Nat.add_sub_cancel' ht, hrun, hP1, Option.bind_some] at ha
      cases hcs : c'.state with
      | none => rw [CounterMachine.evalSteps_eq_none_of_trans_none
          (by rw [hcs, toMachine_trans_none]) (Nat.sub_pos_of_lt hlt)] at ha; cases ha
      | some q' => exact ⟨q', rfl⟩
  obtain ⟨cT, hcT, _, hMT⟩ := hp T le_rfl; rw [hrun, Option.some.injEq] at hcT; subst hcT
  exact ⟨by simpa using hMT, fun t ht ↦ let ⟨ct, hct, hqt, hMt⟩ := hp t ht.le
    let ⟨q, hq⟩ := hqt ht; ⟨ct, q, hct, hq, by simpa [hq] using hMt⟩⟩

/-- Reachability corollary of `CounterProgram.embed_evalSteps`. -/
theorem embed_reachable {S : Type v} (P : CounterProgram k Q) {M : CounterMachine k S}
    {ι : Q → S} {exit : S}
    (hM : ∀ q, M.trans (ι q) = some ((P.next q).map (resolveExit ι exit)))
    {r₀ r₁ : Fin k → ℕ} (hrun : P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, r₁⟩) :
    M.Reachable ⟨resolveExit ι exit P.entry, r₀⟩ ⟨exit, r₁⟩ :=
  let ⟨_, hT⟩ := (CounterMachine.reachable_iff_exists_evalSteps _ _ _).1 hrun
  CounterMachine.Reachable.of_evalSteps (P.embed_evalSteps hM hT).1

/-- Transport a `CounterProgram k Q` along a state equivalence `e : Q ≃ Q'`. -/
def mapEquiv {Q' : Type v} (e : Q ≃ Q') (P : CounterProgram k Q) : CounterProgram k Q' where
  entry := P.entry.map e; next q' := (P.next (e.symm q')).map (Option.map e)

theorem mapEquiv_def {Q' : Type v} (e : Q ≃ Q') (P : CounterProgram k Q) :
    P.mapEquiv e = ⟨P.entry.map e, fun q' ↦ (P.next (e.symm q')).map (Option.map e)⟩ := by rfl

theorem mapEquiv_reachable_iff {Q' : Type v} (e : Q ≃ Q') (P : CounterProgram k Q)
    (r₀ r₁ : Fin k → ℕ) :
    (P.mapEquiv e).toMachine.Reachable ⟨(P.mapEquiv e).entry, r₀⟩ ⟨none, r₁⟩ ↔
      P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, r₁⟩ := by
  have heq : (P.mapEquiv e).toMachine = P.toMachine.mapEquiv (Equiv.optionCongr e) := by
    refine CounterMachine.ext (funext fun | none => rfl | some q' => ?_)
    have hcoe : (⇑(Equiv.optionCongr e) : Option Q → Option Q') = Option.map e :=
      funext fun | none => rfl | some _ => rfl
    dsimp [toMachine, mapEquiv, CounterMachine.mapEquiv]; rw [hcoe]; rfl
  rw [heq]; exact CounterMachine.reachable_mapEquiv_iff _ P.toMachine ⟨P.entry, r₀⟩ ⟨none, r₁⟩

/-- Zero-step no-op `CounterProgram` over `Fin 0`. -/
def noop (k : ℕ) : CounterProgram k (Fin 0) := ⟨none, Fin.elim0⟩

theorem noop_def (k : ℕ) : noop k = ⟨none, Fin.elim0⟩ := by rfl

theorem noop_reachable (k : ℕ) (r : Fin k → ℕ) :
    (noop k).toMachine.Reachable ⟨(noop k).entry, r⟩ ⟨none, r⟩ := CounterMachine.Reachable.refl _

/-- Single-step increment program on register `r : Fin k` over `Fin 1`. -/
def inc1 (k : ℕ) (r : Fin k) : CounterProgram k (Fin 1) := ⟨some 0, fun _ ↦ .inc r none⟩

theorem inc1_def (k : ℕ) (r : Fin k) : inc1 k r = ⟨some 0, fun _ ↦ .inc r none⟩ := by rfl

theorem inc1_reachable (k : ℕ) (r : Fin k) (regs : Fin k → ℕ) :
    (inc1 k r).toMachine.Reachable ⟨(inc1 k r).entry, regs⟩
      ⟨none, Function.update regs r (regs r + 1)⟩ :=
  CounterMachine.Reachable.step (CounterMachine.step_of_trans_inc rfl)

/-- Single-step clamped decrement program on register `r : Fin k` over `Fin 1`. -/
def decClamp (k : ℕ) (r : Fin k) : CounterProgram k (Fin 1) :=
  ⟨some 0, fun _ ↦ .dec r none none⟩

theorem decClamp_def (k : ℕ) (r : Fin k) :
    decClamp k r = ⟨some 0, fun _ ↦ .dec r none none⟩ := by rfl

theorem decClamp_reachable (k : ℕ) (r : Fin k) (regs : Fin k → ℕ) :
    (decClamp k r).toMachine.Reachable ⟨(decClamp k r).entry, regs⟩
      ⟨none, Function.update regs r (regs r - 1)⟩ := by
  cases hr : regs r with
  | zero =>
    rw [show Function.update regs r 0 = regs by ext i; by_cases hi : i = r <;> simp [hi, hr]]
    exact CounterMachine.Reachable.step (CounterMachine.step_of_trans_dec_zero rfl hr)
  | succ _ => exact CounterMachine.Reachable.step (CounterMachine.step_of_trans_dec_succ rfl hr)

private def seqRaw {Q₁ : Type u} {Q₂ : Type v} (P₁ : CounterProgram k Q₁)
    (P₂ : CounterProgram k Q₂) : CounterProgram k (Q₁ ⊕ Q₂) where
  entry := resolveExit (some ∘ Sum.inl) (resolveExit (some ∘ Sum.inr) none P₂.entry) P₁.entry
  next := Sum.elim (fun q₁ ↦ (P₁.next q₁).map
      (resolveExit (some ∘ Sum.inl) (resolveExit (some ∘ Sum.inr) none P₂.entry)))
    (fun q₂ ↦ (P₂.next q₂).map (resolveExit (some ∘ Sum.inr) none))

/-- Finite-state sequential composition `P₁ ;; P₂` over `Fin (m₁ + m₂)`. -/
def seq {m₁ m₂ : ℕ} (P₁ : CounterProgram k (Fin m₁)) (P₂ : CounterProgram k (Fin m₂)) :
    CounterProgram k (Fin (m₁ + m₂)) := (seqRaw P₁ P₂).mapEquiv finSumFinEquiv

theorem seq_def {m₁ m₂ : ℕ} (P₁ : CounterProgram k (Fin m₁)) (P₂ : CounterProgram k (Fin m₂)) :
    seq P₁ P₂ = (⟨resolveExit (some ∘ Sum.inl) (resolveExit (some ∘ Sum.inr) none P₂.entry)
      P₁.entry, Sum.elim (fun q₁ ↦ (P₁.next q₁).map (resolveExit (some ∘ Sum.inl)
        (resolveExit (some ∘ Sum.inr) none P₂.entry)))
      (fun q₂ ↦ (P₂.next q₂).map (resolveExit (some ∘ Sum.inr) none))⟩ :
        CounterProgram k (Fin m₁ ⊕ Fin m₂)).mapEquiv finSumFinEquiv := by rfl

theorem seq_reachable {m₁ m₂ : ℕ} {P₁ : CounterProgram k (Fin m₁)}
    {P₂ : CounterProgram k (Fin m₂)} {r₀ r₁ r₂ : Fin k → ℕ}
    (h₁ : P₁.toMachine.Reachable ⟨P₁.entry, r₀⟩ ⟨none, r₁⟩)
    (h₂ : P₂.toMachine.Reachable ⟨P₂.entry, r₁⟩ ⟨none, r₂⟩) :
    (seq P₁ P₂).toMachine.Reachable ⟨(seq P₁ P₂).entry, r₀⟩ ⟨none, r₂⟩ :=
  (mapEquiv_reachable_iff _ _ _ _).2 <|
    (P₁.embed_reachable (M := (seqRaw P₁ P₂).toMachine) (ι := some ∘ Sum.inl)
      (exit := resolveExit (some ∘ Sum.inr) none P₂.entry) (fun _ ↦ rfl) h₁).trans
      (P₂.embed_reachable (M := (seqRaw P₁ P₂).toMachine) (ι := some ∘ Sum.inr)
        (exit := none) (fun _ ↦ rfl) h₂)

private theorem seq_eq {m₁ m₂ : ℕ} {P₁ : CounterProgram k (Fin m₁)}
    {P₂ : CounterProgram k (Fin m₂)} {r₀ r₁ : Fin k → ℕ} (r₁' : Fin k → ℕ) {r₂ : Fin k → ℕ}
    (h₁ : P₁.toMachine.Reachable ⟨P₁.entry, r₀⟩ ⟨none, r₁⟩) (heq : r₁ = r₁')
    (h₂ : P₂.toMachine.Reachable ⟨P₂.entry, r₁'⟩ ⟨none, r₂⟩) :
    (seq P₁ P₂).toMachine.Reachable ⟨(seq P₁ P₂).entry, r₀⟩ ⟨none, r₂⟩ :=
  seq_reachable h₁ (heq ▸ h₂)

private def decBranchRaw {Q₁ : Type u} {Q₂ : Type v} (r : Fin k) (P_pos : CounterProgram k Q₁)
    (P_zero : CounterProgram k Q₂) : CounterProgram k (Fin 1 ⊕ (Q₁ ⊕ Q₂)) where
  entry := some (.inl 0)
  next := Sum.elim (fun _ ↦ .dec r (resolveExit (some ∘ .inr ∘ .inl) none P_pos.entry)
      (resolveExit (some ∘ .inr ∘ .inr) none P_zero.entry))
    (Sum.elim (fun q₁ ↦ (P_pos.next q₁).map (resolveExit (some ∘ .inr ∘ .inl) none))
      (fun q₂ ↦ (P_zero.next q₂).map (resolveExit (some ∘ .inr ∘ .inr) none)))

/-- Finite-state conditional decrement branch over `Fin (1 + (m₁ + m₂))`. -/
def decBranch {m₁ m₂ : ℕ} (r : Fin k) (P_pos : CounterProgram k (Fin m₁))
    (P_zero : CounterProgram k (Fin m₂)) : CounterProgram k (Fin (1 + (m₁ + m₂))) :=
  (decBranchRaw r P_pos P_zero).mapEquiv
    (((Equiv.refl (Fin 1)).sumCongr finSumFinEquiv).trans finSumFinEquiv)

theorem decBranch_def {m₁ m₂ : ℕ} (r : Fin k) (P_pos : CounterProgram k (Fin m₁))
    (P_zero : CounterProgram k (Fin m₂)) : decBranch r P_pos P_zero =
    (⟨some (.inl 0), Sum.elim (fun _ ↦ .dec r (resolveExit (some ∘ .inr ∘ .inl) none P_pos.entry)
        (resolveExit (some ∘ .inr ∘ .inr) none P_zero.entry))
      (Sum.elim (fun q₁ ↦ (P_pos.next q₁).map (resolveExit (some ∘ .inr ∘ .inl) none))
        (fun q₂ ↦ (P_zero.next q₂).map (resolveExit (some ∘ .inr ∘ .inr) none)))⟩ :
      CounterProgram k (Fin 1 ⊕ (Fin m₁ ⊕ Fin m₂))).mapEquiv
        (((Equiv.refl (Fin 1)).sumCongr finSumFinEquiv).trans finSumFinEquiv) := by rfl

theorem decBranch_zero {m₁ m₂ : ℕ} {r : Fin k} {P_pos : CounterProgram k (Fin m₁)}
    {P_zero : CounterProgram k (Fin m₂)} {r₀ r₁ : Fin k → ℕ} (hr : r₀ r = 0)
    (hrun : P_zero.toMachine.Reachable ⟨P_zero.entry, r₀⟩ ⟨none, r₁⟩) :
    (decBranch r P_pos P_zero).toMachine.Reachable
      ⟨(decBranch r P_pos P_zero).entry, r₀⟩ ⟨none, r₁⟩ :=
  (mapEquiv_reachable_iff _ _ _ _).2 <|
    (CounterMachine.Reachable.step (CounterMachine.step_of_trans_dec_zero rfl hr)).trans
      (P_zero.embed_reachable (M := (decBranchRaw r P_pos P_zero).toMachine)
        (ι := some ∘ .inr ∘ .inr) (exit := none) (fun _ ↦ rfl) hrun)

theorem decBranch_pos {m₁ m₂ : ℕ} {r : Fin k} {P_pos : CounterProgram k (Fin m₁)}
    {P_zero : CounterProgram k (Fin m₂)} {r₀ r₁ : Fin k → ℕ} {v : ℕ} (hr : r₀ r = v + 1)
    (hrun : P_pos.toMachine.Reachable ⟨P_pos.entry, Function.update r₀ r v⟩ ⟨none, r₁⟩) :
    (decBranch r P_pos P_zero).toMachine.Reachable
      ⟨(decBranch r P_pos P_zero).entry, r₀⟩ ⟨none, r₁⟩ :=
  (mapEquiv_reachable_iff _ _ _ _).2 <|
    (CounterMachine.Reachable.step (CounterMachine.step_of_trans_dec_succ rfl hr)).trans
      (P_pos.embed_reachable (M := (decBranchRaw r P_pos P_zero).toMachine)
        (ι := some ∘ .inr ∘ .inl) (exit := none) (fun _ ↦ rfl) hrun)

private def decLoopRaw (r : Fin k) (body : CounterProgram k Q) : CounterProgram k (Fin 1 ⊕ Q) where
  entry := some (.inl 0)
  next := Sum.elim (fun _ ↦ .dec r (resolveExit (some ∘ Sum.inr) (some (.inl 0)) body.entry) none)
    (fun q ↦ (body.next q).map (resolveExit (some ∘ Sum.inr) (some (.inl 0))))

/-- Finite-state bounded countdown loop over `Fin (1 + m)`, decrementing `r` until `r = 0`. -/
def decLoop {m : ℕ} (r : Fin k) (body : CounterProgram k (Fin m)) :
    CounterProgram k (Fin (1 + m)) := (decLoopRaw r body).mapEquiv finSumFinEquiv

theorem decLoop_def {m : ℕ} (r : Fin k) (body : CounterProgram k (Fin m)) :
    decLoop r body = (⟨some (.inl 0), Sum.elim
      (fun _ ↦ .dec r (resolveExit (some ∘ Sum.inr) (some (.inl 0)) body.entry) none)
      (fun q ↦ (body.next q).map (resolveExit (some ∘ Sum.inr) (some (.inl 0))))⟩ :
        CounterProgram k (Fin 1 ⊕ Fin m)).mapEquiv finSumFinEquiv := by rfl

theorem decLoop_iterate {m : ℕ} {r : Fin k} {body : CounterProgram k (Fin m)}
    (Inv : (Fin k → ℕ) → Prop) (stepFn : (Fin k → ℕ) → (Fin k → ℕ))
    (hstep : ∀ regs, Inv regs → 0 < regs r →
      Inv (stepFn regs) ∧ stepFn regs r = regs r - 1 ∧
        body.toMachine.Reachable ⟨body.entry, Function.update regs r (regs r - 1)⟩
          ⟨none, stepFn regs⟩)
    {regs : Fin k → ℕ} (hInv : Inv regs) :
    (decLoop r body).toMachine.Reachable ⟨(decLoop r body).entry, regs⟩
      ⟨none, stepFn^[regs r] regs⟩ := by
  refine (mapEquiv_reachable_iff _ _ _ _).2 ?_
  suffices H : ∀ n regs, regs r = n → Inv regs →
      (decLoopRaw r body).toMachine.Reachable ⟨(decLoopRaw r body).entry, regs⟩
        ⟨none, stepFn^[n] regs⟩ from H (regs r) regs rfl hInv
  intro n; induction n with
  | zero => exact fun rg hr _ ↦
      CounterMachine.Reachable.step (CounterMachine.step_of_trans_dec_zero rfl hr)
  | succ n ih =>
    intro rg hr hI; obtain ⟨hI', hr', hbody⟩ := hstep rg hI (by omega)
    rw [hr, Nat.add_sub_cancel] at hbody hr'; rw [Function.iterate_succ_apply]
    exact (CounterMachine.Reachable.step
      (CounterMachine.step_of_trans_dec_succ (M := (decLoopRaw r body).toMachine) rfl hr)).trans
      ((body.embed_reachable (M := (decLoopRaw r body).toMachine) (ι := some ∘ Sum.inr)
        (exit := some (.inl 0)) (fun _ ↦ rfl) hbody).trans (ih (stepFn rg) hr' hI'))

/-- Relabel the registers of `P : CounterProgram k₁ Q` along `σ : Fin k₁ → Fin k₂`. -/
def mapRegs {k₁ k₂ : ℕ} (σ : Fin k₁ → Fin k₂) (P : CounterProgram k₁ Q) : CounterProgram k₂ Q :=
  ⟨P.entry, fun q ↦ (P.next q).mapRegs σ⟩

theorem mapRegs_def {k₁ k₂ : ℕ} (σ : Fin k₁ → Fin k₂) (P : CounterProgram k₁ Q) :
    P.mapRegs σ = ⟨P.entry, fun q ↦ (P.next q).mapRegs σ⟩ := by rfl

theorem mapRegs_reachable {k₁ k₂ : ℕ} {σ : Fin k₁ → Fin k₂} (hσ : Function.Injective σ)
    {P : CounterProgram k₁ Q} {R : Fin k₂ → ℕ} {out : Fin k₁ → ℕ}
    (hrun : P.toMachine.Reachable ⟨P.entry, R ∘ σ⟩ ⟨none, out⟩) :
    ∃ out' : Fin k₂ → ℕ, (∀ i : Fin k₁, out' (σ i) = out i) ∧
      (∀ j : Fin k₂, (∀ i : Fin k₁, σ i ≠ j) → out' j = R j) ∧
      (P.mapRegs σ).toMachine.Reachable ⟨(P.mapRegs σ).entry, R⟩ ⟨none, out'⟩ := by
  classical
  let patch (v : Fin k₁ → ℕ) (j : Fin k₂) : ℕ := if hj : ∃ i, σ i = j then v hj.choose else R j
  have hhit (v : Fin k₁ → ℕ) (i : Fin k₁) : patch v (σ i) = v i := by
    have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩; simp only [patch, h, ↓reduceDIte]; rw [hσ h.choose_spec]
  have hmiss (v : Fin k₁ → ℕ) (j : Fin k₂) (hj : ∀ i, σ i ≠ j) : patch v j = R j := by
    simp only [patch, show ¬ ∃ i, σ i = j from fun ⟨i, hi⟩ ↦ hj i hi, ↓reduceDIte]
  have hupd (v : Fin k₁ → ℕ) (r : Fin k₁) (w : ℕ) :
      patch (Function.update v r w) = Function.update (patch v) (σ r) w := by
    ext j; by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj; rw [hhit]; by_cases hir : i = r
      · subst hir; simp
      · simp [Function.update_of_ne hir, Function.update_of_ne (hσ.ne hir), hhit]
    · rw [hmiss _ _ fun i hi ↦ hj ⟨i, hi⟩,
        Function.update_of_ne fun h ↦ hj ⟨r, h.symm⟩, hmiss _ _ fun i hi ↦ hj ⟨i, hi⟩]
  have hstep {c₁ c₂ : CounterConfig k₁ (Option Q)} (h : P.toMachine.step c₁ = some c₂) :
      (P.mapRegs σ).toMachine.step ⟨c₁.state, patch c₁.regs⟩ =
        some ⟨c₂.state, patch c₂.regs⟩ := by
    rcases c₁ with ⟨_ | q, v⟩
    · simp at h
    · rw [CounterMachine.step_def, toMachine_trans_some] at h
      cases hi : P.next q with
      | inc r d =>
        rw [hi] at h; cases h
        rw [CounterMachine.step_def, toMachine_trans_some]; dsimp only [mapRegs]; rw [hi]
        simp [CounterInstruction.mapRegs, hhit, hupd]
      | dec r p z =>
        rw [hi] at h; dsimp only at h
        rw [CounterMachine.step_def, toMachine_trans_some]; dsimp only [mapRegs]; rw [hi]
        dsimp only [CounterInstruction.mapRegs]
        cases hr : v r with
        | zero => rw [hr] at h; cases h; simp [hhit, hr]
        | succ _ => rw [hr] at h; cases h; simp [hhit, hr, hupd]
  have hev : ∀ n c₁ c₂, P.toMachine.evalSteps n c₁ = some c₂ →
      (P.mapRegs σ).toMachine.evalSteps n ⟨c₁.state, patch c₁.regs⟩ =
        some ⟨c₂.state, patch c₂.regs⟩ := fun n ↦ by
    induction n with | zero => intro _ _ h; simp_all | succ n ih =>
      intro c₁ c₂ h; rw [CounterMachine.evalSteps_succ, Option.bind_eq_some_iff] at h
      obtain ⟨c', h1, h2⟩ := h; rw [CounterMachine.evalSteps_succ, hstep h1, Option.bind_some]
      exact ih c' c₂ h2
  obtain ⟨T, hT⟩ := (CounterMachine.reachable_iff_exists_evalSteps _ _ _).1 hrun
  have hres := hev T ⟨P.entry, R ∘ σ⟩ ⟨none, out⟩ hT
  rw [show patch (R ∘ σ) = R from funext fun j ↦ if hj : ∃ i, σ i = j then
    let ⟨i, hi⟩ := hj; hi ▸ hhit (R ∘ σ) i else hmiss (R ∘ σ) j fun i hi ↦ hj ⟨i, hi⟩] at hres
  exact ⟨patch out, hhit out, hmiss out, CounterMachine.Reachable.of_evalSteps hres⟩

/-- Standalone `CounterMachine k (Fin (m + 1))` halting at state `0`, wrapping `P`. -/
def toFinMachine {m : ℕ} (P : CounterProgram k (Fin m)) : CounterMachine k (Fin (m + 1)) :=
  P.toMachine.mapEquiv (finSuccEquiv m).symm

theorem toFinMachine_def {m : ℕ} (P : CounterProgram k (Fin m)) :
    P.toFinMachine = P.toMachine.mapEquiv (finSuccEquiv m).symm := by rfl

theorem toFinMachine_trans_zero {m : ℕ} (P : CounterProgram k (Fin m)) :
    P.toFinMachine.trans 0 = none := by
  rw [toFinMachine_def, ← finSuccEquiv_symm_none (n := m), CounterMachine.mapEquiv_trans]; rfl

theorem toFinMachine_reachable_iff {m : ℕ} (P : CounterProgram k (Fin m))
    (s : Option (Fin m)) (r₀ r₁ : Fin k → ℕ) :
    P.toFinMachine.Reachable ⟨(finSuccEquiv m).symm s, r₀⟩ ⟨0, r₁⟩ ↔
      P.toMachine.Reachable ⟨s, r₀⟩ ⟨none, r₁⟩ := by
  rw [toFinMachine_def, ← finSuccEquiv_symm_none (n := m)]
  exact CounterMachine.reachable_mapEquiv_iff _ P.toMachine ⟨s, r₀⟩ ⟨none, r₁⟩
end CounterProgram

/-! ### Reusable arithmetic and Cantor pairing gadgets -/

namespace CounterProgram

private theorem iter_upd {k : ℕ} (r : Fin k) (f : ℕ → ℕ) (n : ℕ) (rg : Fin k → ℕ) :
    (fun g : Fin k → ℕ ↦ Function.update g r (f (g r)))^[n] rg =
      Function.update rg r (f^[n] (rg r)) := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp

private theorem iter_add (d n x : ℕ) : (· + d)^[n] x = x + n * d := by
  induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', ih]; ring

private theorem iter_sub1 (n x : ℕ) : (· - 1)^[n] x = x - n := by
  induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', ih]; omega

private theorem reach_eq {k m : ℕ} {P : CounterProgram k (Fin m)} {r₀ r₁ : Fin k → ℕ}
    (r₁' : Fin k → ℕ) (h : P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, r₁⟩) (heq : r₁ = r₁') :
    P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, r₁'⟩ := heq ▸ h

/-- Clear register `r` to `0`, preserving all other registers. -/
def clearReg (k : ℕ) (r : Fin k) := decLoop r (noop k)

theorem clearReg_def (k : ℕ) (r : Fin k) : clearReg k r = decLoop r (noop k) := by rfl

theorem clearReg_reachable (k : ℕ) (r : Fin k) (regs : Fin k → ℕ) :
    (clearReg k r).toMachine.Reachable ⟨(clearReg k r).entry, regs⟩
      ⟨none, Function.update regs r 0⟩ := by
  have hl := decLoop_iterate (r := r) (body := noop k) (fun _ ↦ True)
    (fun rg ↦ Function.update rg r (rg r - 1))
    (fun rg _ _ ↦ ⟨trivial, by simp, noop_reachable k _⟩) (regs := regs) trivial
  rwa [iter_upd r (· - 1), iter_sub1, Nat.sub_self] at hl

/-- Move-add register `src` into `dst` (`dst := dst + src`, `src := 0`). -/
def moveAdd (k : ℕ) (src dst : Fin k) := decLoop src (inc1 k dst)

theorem moveAdd_def (k : ℕ) (src dst : Fin k) :
    moveAdd k src dst = decLoop src (inc1 k dst) := by rfl

theorem moveAdd_reachable {k : ℕ} {src dst : Fin k} (h : src ≠ dst) (regs : Fin k → ℕ) :
    (moveAdd k src dst).toMachine.Reachable ⟨(moveAdd k src dst).entry, regs⟩
      ⟨none, Function.update (Function.update regs src 0) dst (regs dst + regs src)⟩ := by
  let stepFn (rg : Fin k → ℕ) :=
    Function.update (Function.update rg src (rg src - 1)) dst (rg dst + 1)
  have hl := decLoop_iterate (r := src) (body := inc1 k dst) (fun _ ↦ True) stepFn
    (fun rg _ _ ↦ ⟨trivial, by simp [stepFn, h], by
      simpa [Function.update_of_ne h.symm] using
        inc1_reachable k dst (Function.update rg src (rg src - 1))⟩) (regs := regs) trivial
  have hit : ∀ n (rg : Fin k → ℕ), rg src = n →
      stepFn^[n] rg = Function.update (Function.update rg src 0) dst (rg dst + n) := fun n ↦ by
    induction n with
    | zero => intro rg h0; ext i; simp only [Function.iterate_zero_apply, Function.update_apply]
              split_ifs <;> simp_all
    | succ n ih =>
      intro rg hsn; rw [Function.iterate_succ_apply, ih (stepFn rg) (by simp [stepFn, hsn, h])]
      ext i; simp only [stepFn, Function.update_apply]; split_ifs <;> simp_all; omega
  rwa [hit (regs src) regs rfl] at hl

private theorem decLoop_restore_reachable {k m : ℕ} {r d tmp : Fin k}
    (hrd : r ≠ d) (hrt : r ≠ tmp) (hdt : d ≠ tmp) {body : CounterProgram k (Fin m)}
    (Inv : (Fin k → ℕ) → Prop) (f : ℕ → ℕ)
    (hInv_d : ∀ rg v, Inv rg → Inv (Function.update rg d v))
    (hInv_r : ∀ rg v, Inv rg → Inv (Function.update rg r v))
    (hInv_tmp : ∀ rg w, Inv rg → Inv (Function.update rg tmp w))
    (hbody : ∀ rg, Inv rg → body.toMachine.Reachable ⟨body.entry, rg⟩
      ⟨none, Function.update rg d (f (rg d))⟩)
    {regs : Fin k → ℕ} (hInv : Inv regs) (htmp : regs tmp = 0) :
    (seq (decLoop r (seq body (inc1 k tmp))) (moveAdd k tmp r)).toMachine.Reachable
      ⟨(seq (decLoop r (seq body (inc1 k tmp))) (moveAdd k tmp r)).entry, regs⟩
      ⟨none, Function.update regs d (f^[regs r] (regs d))⟩ := by
  let op (rg : Fin k → ℕ) := Function.update rg d (f (rg d))
  let loopFn (rg : Fin k → ℕ) :=
    Function.update (Function.update (op rg) r (rg r - 1)) tmp (rg tmp + 1)
  have hl := decLoop_iterate (r := r) (body := seq body (inc1 k tmp)) Inv loopFn
    (fun rg hI _ ↦ ⟨hInv_tmp _ _ (hInv_r _ _ (hInv_d _ _ hI)), by simp [loopFn, hrt], by
      have hb := hbody _ (hInv_r rg (rg r - 1) hI)
      rw [show Function.update (Function.update rg r (rg r - 1)) d
        (f (Function.update rg r (rg r - 1) d)) = Function.update (op rg) r (rg r - 1) by
          simp [op, hrd.symm, Function.update_comm hrd]] at hb
      have hi := inc1_reachable k tmp (Function.update (op rg) r (rg r - 1))
      rw [Function.update_of_ne hrt.symm, show op rg tmp = rg tmp by simp [op, hdt.symm]] at hi
      exact seq_reachable hb hi⟩) hInv
  have hit : ∀ n rg, rg r = n → loopFn^[n] rg =
      Function.update (Function.update (Function.update rg d (f^[n] (rg d))) r 0)
        tmp (rg tmp + n) := fun n ↦ by
    induction n with
    | zero => intro rg h0; ext i; simp only [Function.iterate_zero_apply, Function.update_apply]
              split_ifs <;> simp_all
    | succ n ih =>
      intro rg hsn
      rw [Function.iterate_succ_apply, ih (loopFn rg) (by
        dsimp [loopFn]
        rw [Function.update_of_ne hrt, Function.update_self, hsn, Nat.add_sub_cancel]),
        Function.iterate_succ_apply]
      ext i; simp only [loopFn, op, Function.update_apply]; split_ifs <;> simp_all; omega
  rw [hit (regs r) regs rfl, htmp, Nat.zero_add] at hl
  refine seq_eq _ hl rfl <| reach_eq _ (moveAdd_reachable hrt.symm _) ?_
  ext i; simp only [Function.update_apply]; split_ifs <;> simp_all

/-- Copy-add `src` into `dst` using scratch `tmp` (`dst := dst + src`, preserving `src`). -/
def copyAdd (k : ℕ) (src dst tmp : Fin k) :=
  seq (decLoop src (seq (inc1 k dst) (inc1 k tmp))) (moveAdd k tmp src)

theorem copyAdd_def (k : ℕ) (src dst tmp : Fin k) : copyAdd k src dst tmp =
    seq (decLoop src (seq (inc1 k dst) (inc1 k tmp))) (moveAdd k tmp src) := by rfl

theorem copyAdd_reachable {k : ℕ} {src dst tmp : Fin k}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    {regs : Fin k → ℕ} (htmp : regs tmp = 0) :
    (copyAdd k src dst tmp).toMachine.Reachable ⟨(copyAdd k src dst tmp).entry, regs⟩
      ⟨none, Function.update regs dst (regs dst + regs src)⟩ := by
  have hd := decLoop_restore_reachable hsd hst hdt (fun _ ↦ True) (· + 1) (fun _ _ _ ↦ trivial)
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun rg _ ↦ inc1_reachable k dst rg) trivial htmp
  rwa [iter_add 1 (regs src) (regs dst), Nat.mul_one] at hd

/-- Copy `src` into `dst` using scratch `tmp` (`dst := src`, leaving `tmp = 0`). -/
def copyReg (k : ℕ) (src dst tmp : Fin k) := seq (clearReg k dst) (copyAdd k src dst tmp)

theorem copyReg_def (k : ℕ) (src dst tmp : Fin k) :
    copyReg k src dst tmp = seq (clearReg k dst) (copyAdd k src dst tmp) := by rfl

theorem copyReg_reachable {k : ℕ} {src dst tmp : Fin k}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    {regs : Fin k → ℕ} (htmp : regs tmp = 0) :
    (copyReg k src dst tmp).toMachine.Reachable ⟨(copyReg k src dst tmp).entry, regs⟩
      ⟨none, Function.update regs dst (regs src)⟩ := by
  refine seq_reachable (clearReg_reachable k dst regs) ?_
  simpa [Function.update_of_ne hsd, Function.update_idem] using
    copyAdd_reachable hsd hst hdt (regs := Function.update regs dst 0) (by simp [hdt.symm, htmp])

/-- Non-destructive conditional branch on `regs r = 0` vs `0 < regs r`. -/
def ifZero {m₁ m₂ : ℕ} (k : ℕ) (r : Fin k) (P_zero : CounterProgram k (Fin m₁))
    (P_pos : CounterProgram k (Fin m₂)) := decBranch r (seq (inc1 k r) P_pos) P_zero

theorem ifZero_def {m₁ m₂ : ℕ} (k : ℕ) (r : Fin k) (P_zero : CounterProgram k (Fin m₁))
    (P_pos : CounterProgram k (Fin m₂)) :
    ifZero k r P_zero P_pos = decBranch r (seq (inc1 k r) P_pos) P_zero := by rfl

theorem ifZero_zero {m₁ m₂ : ℕ} {k : ℕ} {r : Fin k} {P_zero : CounterProgram k (Fin m₁)}
    {P_pos : CounterProgram k (Fin m₂)} {r₀ r₁ : Fin k → ℕ} (hr : r₀ r = 0)
    (hrun : P_zero.toMachine.Reachable ⟨P_zero.entry, r₀⟩ ⟨none, r₁⟩) :
    (ifZero k r P_zero P_pos).toMachine.Reachable
      ⟨(ifZero k r P_zero P_pos).entry, r₀⟩ ⟨none, r₁⟩ := decBranch_zero hr hrun

theorem ifZero_pos {m₁ m₂ : ℕ} {k : ℕ} {r : Fin k} {P_zero : CounterProgram k (Fin m₁)}
    {P_pos : CounterProgram k (Fin m₂)} {r₀ r₁ : Fin k → ℕ} (hr : 0 < r₀ r)
    (hrun : P_pos.toMachine.Reachable ⟨P_pos.entry, r₀⟩ ⟨none, r₁⟩) :
    (ifZero k r P_zero P_pos).toMachine.Reachable
      ⟨(ifZero k r P_zero P_pos).entry, r₀⟩ ⟨none, r₁⟩ := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact decBranch_pos hv (seq_eq r₀ (inc1_reachable k r (Function.update r₀ r v))
    (by ext i; by_cases hi : i = r <;> simp [hi, hv]) hrun)

/-- Clamped subtraction `r₁ := r₁ - r₂`, preserving `r₂` using scratch `tmp`. -/
def subClamp (k : ℕ) (r₁ r₂ tmp : Fin k) :=
  seq (decLoop r₂ (seq (decClamp k r₁) (inc1 k tmp))) (moveAdd k tmp r₂)

theorem subClamp_def (k : ℕ) (r₁ r₂ tmp : Fin k) : subClamp k r₁ r₂ tmp =
    seq (decLoop r₂ (seq (decClamp k r₁) (inc1 k tmp))) (moveAdd k tmp r₂) := by rfl

theorem subClamp_reachable {k : ℕ} {r₁ r₂ tmp : Fin k}
    (h12 : r₁ ≠ r₂) (h1t : r₁ ≠ tmp) (h2t : r₂ ≠ tmp)
    {regs : Fin k → ℕ} (htmp : regs tmp = 0) :
    (subClamp k r₁ r₂ tmp).toMachine.Reachable ⟨(subClamp k r₁ r₂ tmp).entry, regs⟩
      ⟨none, Function.update regs r₁ (regs r₁ - regs r₂)⟩ := by
  have hd := decLoop_restore_reachable h12.symm h2t h1t (fun _ ↦ True) (· - 1)
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (fun rg _ ↦ decClamp_reachable k r₁ rg) trivial htmp
  rwa [iter_sub1] at hd

/-- Multiply-accumulate `rOut := rOut + r₁ * r₂`, preserving `r₁, r₂` using `tmp₁, tmp₂`. -/
def mulAdd (k : ℕ) (r₁ r₂ rOut tmp₁ tmp₂ : Fin k) :=
  seq (decLoop r₁ (seq (copyAdd k r₂ rOut tmp₂) (inc1 k tmp₁))) (moveAdd k tmp₁ r₁)

theorem mulAdd_def (k : ℕ) (r₁ r₂ rOut tmp₁ tmp₂ : Fin k) : mulAdd k r₁ r₂ rOut tmp₁ tmp₂ =
    seq (decLoop r₁ (seq (copyAdd k r₂ rOut tmp₂) (inc1 k tmp₁))) (moveAdd k tmp₁ r₁) := by rfl

theorem mulAdd_reachable {k : ℕ} {r₁ r₂ rOut tmp₁ tmp₂ : Fin k}
    (h12 : r₁ ≠ r₂) (h1o : r₁ ≠ rOut) (h1t1 : r₁ ≠ tmp₁) (h1t2 : r₁ ≠ tmp₂)
    (h2o : r₂ ≠ rOut) (h2t1 : r₂ ≠ tmp₁) (h2t2 : r₂ ≠ tmp₂) (hot1 : rOut ≠ tmp₁)
    (hot2 : rOut ≠ tmp₂) (ht12 : tmp₁ ≠ tmp₂) {regs : Fin k → ℕ}
    (ht1 : regs tmp₁ = 0) (ht2 : regs tmp₂ = 0) :
    (mulAdd k r₁ r₂ rOut tmp₁ tmp₂).toMachine.Reachable
      ⟨(mulAdd k r₁ r₂ rOut tmp₁ tmp₂).entry, regs⟩
      ⟨none, Function.update regs rOut (regs rOut + regs r₁ * regs r₂)⟩ := by
  have hd := decLoop_restore_reachable h1o h1t1 hot1 (fun rg ↦ rg r₂ = regs r₂ ∧ rg tmp₂ = 0)
    (· + regs r₂) (fun _ _ ⟨h1, h2⟩ ↦ ⟨by simp [h2o, h1], by simp [hot2.symm, h2]⟩)
    (fun _ _ ⟨h1, h2⟩ ↦ ⟨by simp [h12.symm, h1], by simp [h1t2.symm, h2]⟩)
    (fun _ _ ⟨h1, h2⟩ ↦ ⟨by simp [h2t1, h1], by simp [ht12.symm, h2]⟩)
    (fun rg ⟨h1, h2⟩ ↦ by simpa [h1] using copyAdd_reachable h2o h2t2 hot2 h2) ⟨rfl, ht2⟩ ht1
  rwa [iter_add (regs r₂) (regs r₁) (regs rOut)] at hd

/-- Strict comparison `rOut := if r₁ < r₂ then 1 else 0`, preserving `r₁, r₂` using
`tmp₁, tmp₂`. -/
def cmpLt (k : ℕ) (r₁ r₂ rOut tmp₁ tmp₂ : Fin k) :=
  seq (copyReg k r₁ tmp₁ tmp₂) (seq (inc1 k tmp₁) (seq (subClamp k tmp₁ r₂ tmp₂)
    (seq (clearReg k rOut) (ifZero k tmp₁ (inc1 k rOut) (clearReg k tmp₁)))))

theorem cmpLt_def (k : ℕ) (r₁ r₂ rOut tmp₁ tmp₂ : Fin k) : cmpLt k r₁ r₂ rOut tmp₁ tmp₂ =
    seq (copyReg k r₁ tmp₁ tmp₂) (seq (inc1 k tmp₁) (seq (subClamp k tmp₁ r₂ tmp₂)
      (seq (clearReg k rOut) (ifZero k tmp₁ (inc1 k rOut) (clearReg k tmp₁))))) := by rfl

theorem cmpLt_reachable {k : ℕ} {r₁ r₂ rOut tmp₁ tmp₂ : Fin k}
    (h1t1 : r₁ ≠ tmp₁) (h1t2 : r₁ ≠ tmp₂) (h2t1 : r₂ ≠ tmp₁) (h2t2 : r₂ ≠ tmp₂)
    (hot1 : rOut ≠ tmp₁) (ht12 : tmp₁ ≠ tmp₂)
    {regs : Fin k → ℕ} (ht1 : regs tmp₁ = 0) (ht2 : regs tmp₂ = 0) :
    (cmpLt k r₁ r₂ rOut tmp₁ tmp₂).toMachine.Reachable
      ⟨(cmpLt k r₁ r₂ rOut tmp₁ tmp₂).entry, regs⟩
      ⟨none, Function.update regs rOut (if regs r₁ < regs r₂ then 1 else 0)⟩ := by
  refine seq_reachable (copyReg_reachable h1t1 h1t2 ht12 ht2) <|
    seq_eq (Function.update regs tmp₁ (regs r₁ + 1)) (inc1_reachable k tmp₁ _)
      (by simp only [Function.update_self, Function.update_idem]) <|
    seq_eq (Function.update regs tmp₁ (regs r₁ + 1 - regs r₂))
      (subClamp_reachable h2t1.symm ht12 h2t2 (by simp [ht12.symm, ht2]))
      (by simp only [Function.update_self, Function.update_of_ne h2t1, Function.update_idem]) <|
    seq_reachable (clearReg_reachable k rOut _) ?_
  by_cases hlt : regs r₁ < regs r₂
  · refine ifZero_zero (by rw [Function.update_of_ne hot1.symm, Function.update_self]; omega) ?_
    exact reach_eq _ (inc1_reachable k rOut _)
      (by ext i; simp only [Function.update_apply]; split_ifs <;> simp_all)
  · refine ifZero_pos (by rw [Function.update_of_ne hot1.symm, Function.update_self]; omega) ?_
    exact reach_eq _ (clearReg_reachable k tmp₁ _)
      (by ext i; simp only [Function.update_apply]; split_ifs <;> simp_all)

private theorem copyAdd_d {k : ℕ} {s d t : Fin k} (rg : Fin k → ℕ)
    (hsd : s ≠ d := by decide) (hst : s ≠ t := by decide) (hdt : d ≠ t := by decide)
    (ht : rg t = 0 := by rfl) :
    (copyAdd k s d t).toMachine.Reachable ⟨(copyAdd k s d t).entry, rg⟩
      ⟨none, Function.update rg d (rg d + rg s)⟩ := copyAdd_reachable hsd hst hdt ht

private theorem copyReg_d {k : ℕ} {s d t : Fin k} (rg : Fin k → ℕ)
    (hsd : s ≠ d := by decide) (hst : s ≠ t := by decide) (hdt : d ≠ t := by decide)
    (ht : rg t = 0 := by rfl) :
    (copyReg k s d t).toMachine.Reachable ⟨(copyReg k s d t).entry, rg⟩
      ⟨none, Function.update rg d (rg s)⟩ := copyReg_reachable hsd hst hdt ht

private theorem moveAdd_d {k : ℕ} {s d : Fin k} (rg : Fin k → ℕ) (h : s ≠ d := by decide) :
    (moveAdd k s d).toMachine.Reachable ⟨(moveAdd k s d).entry, rg⟩
      ⟨none, Function.update (Function.update rg s 0) d (rg d + rg s)⟩ := moveAdd_reachable h rg

private theorem subClamp_d {k : ℕ} {r₁ r₂ t : Fin k} (rg : Fin k → ℕ)
    (h12 : r₁ ≠ r₂ := by decide) (h1t : r₁ ≠ t := by decide) (h2t : r₂ ≠ t := by decide)
    (ht : rg t = 0 := by rfl) :
    (subClamp k r₁ r₂ t).toMachine.Reachable ⟨(subClamp k r₁ r₂ t).entry, rg⟩
      ⟨none, Function.update rg r₁ (rg r₁ - rg r₂)⟩ := subClamp_reachable h12 h1t h2t ht

private theorem mulAdd_d {k : ℕ} {r₁ r₂ rO t₁ t₂ : Fin k} (rg : Fin k → ℕ)
    (h1 : r₁ ≠ r₂ := by decide) (h2 : r₁ ≠ rO := by decide) (h3 : r₁ ≠ t₁ := by decide)
    (h4 : r₁ ≠ t₂ := by decide) (h5 : r₂ ≠ rO := by decide) (h6 : r₂ ≠ t₁ := by decide)
    (h7 : r₂ ≠ t₂ := by decide) (h8 : rO ≠ t₁ := by decide) (h9 : rO ≠ t₂ := by decide)
    (h10 : t₁ ≠ t₂ := by decide) (ht1 : rg t₁ = 0 := by rfl) (ht2 : rg t₂ = 0 := by rfl) :
    (mulAdd k r₁ r₂ rO t₁ t₂).toMachine.Reachable ⟨(mulAdd k r₁ r₂ rO t₁ t₂).entry, rg⟩
      ⟨none, Function.update rg rO (rg rO + rg r₁ * rg r₂)⟩ :=
  mulAdd_reachable h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ht1 ht2

private theorem cmpLt_d {k : ℕ} {r₁ r₂ rO t₁ t₂ : Fin k} (rg : Fin k → ℕ)
    (h1 : r₁ ≠ t₁ := by decide) (h2 : r₁ ≠ t₂ := by decide) (h3 : r₂ ≠ t₁ := by decide)
    (h4 : r₂ ≠ t₂ := by decide) (h5 : rO ≠ t₁ := by decide) (h6 : t₁ ≠ t₂ := by decide)
    (ht1 : rg t₁ = 0 := by rfl) (ht2 : rg t₂ = 0 := by rfl) :
    (cmpLt k r₁ r₂ rO t₁ t₂).toMachine.Reachable ⟨(cmpLt k r₁ r₂ rO t₁ t₂).entry, rg⟩
      ⟨none, Function.update rg rO (if rg r₁ < rg r₂ then 1 else 0)⟩ :=
  cmpLt_reachable h1 h2 h3 h4 h5 h6 ht1 ht2

private theorem seq_fin {k m₁ m₂ : ℕ} {P₁ : CounterProgram k (Fin m₁)}
    {P₂ : CounterProgram k (Fin m₂)} {r₀ r₁ : Fin k → ℕ} (r₁' : Fin k → ℕ) {r₂ : Fin k → ℕ}
    (h₁ : P₁.toMachine.Reachable ⟨P₁.entry, r₀⟩ ⟨none, r₁⟩)
    (h₂ : P₂.toMachine.Reachable ⟨P₂.entry, r₁'⟩ ⟨none, r₂⟩)
    (heq : r₁ = r₁' := by ext i; fin_cases i <;> simp) :
    (seq P₁ P₂).toMachine.Reachable ⟨(seq P₁ P₂).entry, r₀⟩ ⟨none, r₂⟩ := seq_eq r₁' h₁ heq h₂

private theorem reach_fin {k m : ℕ} {P : CounterProgram k (Fin m)} {r₀ r₁ : Fin k → ℕ}
    (r₁' : Fin k → ℕ) (h : P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, r₁⟩)
    (heq : r₁ = r₁' := by ext i; fin_cases i <;> simp) :
    P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, r₁'⟩ := heq ▸ h

/-- Cantor pairing program `pairProg` computing `Nat.pair a b` in register `2` from inputs
`a` (register `0`) and `b` (register `1`), preserving `0, 1` and restoring `3..7`. -/
def pairProg :=
  seq (cmpLt 8 0 1 3 6 7) (ifZero 8 3
    (seq (copyReg 8 0 4 6) (seq (mulAdd 8 0 4 2 6 7)
      (seq (clearReg 8 4) (seq (copyAdd 8 0 2 6) (copyAdd 8 1 2 6)))))
    (seq (clearReg 8 3) (seq (copyReg 8 1 5 6)
      (seq (mulAdd 8 1 5 2 6 7) (seq (clearReg 8 5) (copyAdd 8 0 2 6))))))

theorem pairProg_def : pairProg = seq (cmpLt 8 0 1 3 6 7) (ifZero 8 3
    (seq (copyReg 8 0 4 6) (seq (mulAdd 8 0 4 2 6 7)
      (seq (clearReg 8 4) (seq (copyAdd 8 0 2 6) (copyAdd 8 1 2 6)))))
    (seq (clearReg 8 3) (seq (copyReg 8 1 5 6)
      (seq (mulAdd 8 1 5 2 6 7) (seq (clearReg 8 5) (copyAdd 8 0 2 6)))))) := by rfl

theorem pairProg_reachable {a b : ℕ} :
    pairProg.toMachine.Reachable ⟨pairProg.entry, ![a, b, 0, 0, 0, 0, 0, 0]⟩
      ⟨none, ![a, b, Nat.pair a b, 0, 0, 0, 0, 0]⟩ := by
  refine seq_reachable (cmpLt_d ![a, b, 0, 0, 0, 0, 0, 0]) ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]; refine ifZero_pos (by simp) ?_
    refine seq_fin ![a, b, 0, 0, 0, 0, 0, 0] (clearReg_reachable 8 3 _) <|
      seq_reachable (copyReg_d _) <| seq_reachable (mulAdd_d _) <|
      seq_fin ![a, b, b * b, 0, 0, 0, 0, 0] (clearReg_reachable 8 5 _) ?_
    exact reach_eq _ (copyAdd_d (s := 0) (d := 2) (t := 6) ![a, b, b * b, 0, 0, 0, 0, 0])
      (by ext i; fin_cases i <;> simp [Nat.pair, hlt])
  · simp only [hlt, ↓reduceIte]; refine ifZero_zero (by simp) ?_
    refine seq_fin ![a, b, 0, 0, a, 0, 0, 0] (copyReg_d _) <| seq_reachable (mulAdd_d _) <|
      seq_fin ![a, b, a * a, 0, 0, 0, 0, 0] (clearReg_reachable 8 4 _) <|
      seq_fin ![a, b, a * a + a, 0, 0, 0, 0, 0] (copyAdd_d _) ?_
    exact reach_eq _ (copyAdd_d (s := 1) (d := 2) (t := 6) ![a, b, a * a + a, 0, 0, 0, 0, 0])
      (by ext i; fin_cases i <;> simp [Nat.pair, hlt])

/-- Integer square root program `sqrtProg` computing `Nat.sqrt n` in register `1` from `n` in
register `0`, preserving `0` and restoring `2..8`. -/
def sqrtProg :=
  seq (copyReg 9 0 2 7) (decLoop 2 (seq (copyReg 9 1 3 7) (seq (inc1 9 3)
    (seq (copyReg 9 3 4 7) (seq (mulAdd 9 3 4 5 7 8) (seq (clearReg 9 3)
      (seq (clearReg 9 4) (seq (cmpLt 9 0 5 6 7 8) (seq (clearReg 9 5)
        (ifZero 9 6 (inc1 9 1) (clearReg 9 6)))))))))))

theorem sqrtProg_def : sqrtProg = seq (copyReg 9 0 2 7) (decLoop 2 (seq (copyReg 9 1 3 7)
    (seq (inc1 9 3) (seq (copyReg 9 3 4 7) (seq (mulAdd 9 3 4 5 7 8)
      (seq (clearReg 9 3) (seq (clearReg 9 4) (seq (cmpLt 9 0 5 6 7 8)
        (seq (clearReg 9 5) (ifZero 9 6 (inc1 9 1) (clearReg 9 6))))))))))) := by rfl

theorem sqrtProg_reachable (n : ℕ) :
    sqrtProg.toMachine.Reachable ⟨sqrtProg.entry, ![n, 0, 0, 0, 0, 0, 0, 0, 0]⟩
      ⟨none, ![n, Nat.sqrt n, 0, 0, 0, 0, 0, 0, 0]⟩ := by
  let body := seq (copyReg 9 1 3 7) (seq (inc1 9 3) (seq (copyReg 9 3 4 7)
    (seq (mulAdd 9 3 4 5 7 8) (seq (clearReg 9 3) (seq (clearReg 9 4)
      (seq (cmpLt 9 0 5 6 7 8) (seq (clearReg 9 5) (ifZero 9 6 (inc1 9 1) (clearReg 9 6)))))))))
  change (seq (copyReg 9 0 2 7) (decLoop 2 body)).toMachine.Reachable _ _
  let sc (s c : ℕ) : Fin 9 → ℕ := ![n, s, c, 0, 0, 0, 0, 0, 0]
  refine seq_eq (sc 0 n) (copyReg_d _) (by ext i; fin_cases i <;> rfl) ?_
  let Inv (rg : Fin 9 → ℕ) := ∃ s c, c ≤ n ∧ s = min (n - c) (Nat.sqrt n) ∧ rg = sc s c
  let stepFn (rg : Fin 9 → ℕ) :=
    sc (if n < (rg 1 + 1) * (rg 1 + 1) then rg 1 else rg 1 + 1) (rg 2 - 1)
  have hInv : ∀ rg, Inv rg → 0 < rg 2 → Inv (stepFn rg) := fun rg ⟨s, c, hcn, hs, hrg⟩ hp ↦ by
    subst hrg; dsimp only [sc, Matrix.cons_val] at hp; refine ⟨_, c - 1, by omega, ?_, rfl⟩
    dsimp only [sc, Matrix.cons_val_one, Matrix.cons_val]
    have hc1 : n - (c - 1) = n - c + 1 := by omega
    by_cases hlt : n - c < Nat.sqrt n
    · have : ¬ n < (s + 1) * (s + 1) := not_lt.2 (Nat.le_sqrt.1 (by omega))
      simp only [this, ite_false, hc1]; omega
    · have : n < (s + 1) * (s + 1) := lt_of_not_ge fun h ↦ by
        have := Nat.le_sqrt.2 h; omega
      simp only [this, ite_true]; omega
  have hl := decLoop_iterate (r := 2) (body := body) Inv stepFn (fun rg hI hp ↦ by
    refine ⟨hInv rg hI hp, by simp [stepFn, sc], ?_⟩; rcases hI with ⟨s, c, _, _, hrg⟩; subst hrg
    rw [show Function.update (sc s c) 2 (sc s c 2 - 1) = sc s (c - 1) by ext i; fin_cases i <;> rfl]
    refine seq_eq ![n, s, c - 1, s, 0, 0, 0, 0, 0] (copyReg_d _)
        (by ext i; fin_cases i <;> rfl) <|
      seq_fin ![n, s, c - 1, s + 1, 0, 0, 0, 0, 0] (inc1_reachable 9 3 _) <|
      seq_reachable (copyReg_d _) <|
      seq_fin ![n, s, c - 1, s + 1, s + 1, (s + 1) * (s + 1), 0, 0, 0] (mulAdd_d _) <|
      seq_reachable (clearReg_reachable 9 3 _) <|
      seq_fin ![n, s, c - 1, 0, 0, (s + 1) * (s + 1), 0, 0, 0] (clearReg_reachable 9 4 _) <|
      seq_reachable (cmpLt_d _) <|
      seq_eq ![n, s, c - 1, 0, 0, 0, if n < (s + 1) * (s + 1) then 1 else 0, 0, 0]
        (clearReg_reachable 9 5 _) (by ext i; fin_cases i <;> rfl) ?_
    by_cases hlt : n < (s + 1) * (s + 1)
    · simp only [hlt, ↓reduceIte]; refine ifZero_pos (by simp) ?_
      exact reach_eq _ (clearReg_reachable 9 6 ![n, s, c - 1, 0, 0, 0, 1, 0, 0])
        (by ext i; fin_cases i <;> simp [stepFn, sc, hlt])
    · simp only [hlt, ↓reduceIte]; refine ifZero_zero rfl ?_
      exact reach_eq _ (inc1_reachable 9 1 ![n, s, c - 1, 0, 0, 0, 0, 0, 0])
        (by ext i; fin_cases i <;> simp [stepFn, sc, hlt]))
    (regs := sc 0 n) ⟨0, n, le_rfl, by simp, rfl⟩
  have hfin : ∀ c s, c ≤ n → s = min (n - c) (Nat.sqrt n) →
      stepFn^[c] (sc s c) = sc (Nat.sqrt n) 0 := fun c ↦ by
    induction c with
    | zero => intro s _ hs; simp [hs, min_eq_right (Nat.sqrt_le_self n)]
    | succ c ih =>
      intro s hc hs
      obtain ⟨s', c', hc', hs', hstep⟩ :=
        hInv (sc s (c + 1)) ⟨s, c + 1, hc, hs, rfl⟩ (by simp [sc])
      have hceq : c' = c := Eq.symm (by simpa [stepFn, sc] using congrArg (· 2) hstep)
      subst hceq; rw [Function.iterate_succ_apply, hstep]; exact ih s' hc' hs'
  rw [show sc 0 n 2 = n from rfl, hfin n 0 le_rfl (by simp)] at hl; exact hl

/-- Cantor unpairing program `unpairProg` computing `n.unpair` in registers `1` and `2` from `n`
in register `0`, preserving `0` and restoring `3..10`. -/
def unpairProg :=
  seq (mapRegs (![0, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 9 → Fin 11) sqrtProg)
    (seq (copyReg 11 3 4 8) (seq (mulAdd 11 3 4 5 8 9) (seq (clearReg 11 4)
      (seq (copyReg 11 0 6 8) (seq (subClamp 11 6 5 8) (seq (clearReg 11 5)
        (seq (cmpLt 11 6 3 7 8 9) (ifZero 11 7
          (seq (moveAdd 11 3 1) (seq (subClamp 11 6 1 8) (moveAdd 11 6 2)))
          (seq (clearReg 11 7) (seq (moveAdd 11 6 1) (moveAdd 11 3 2)))))))))))

theorem unpairProg_def : unpairProg =
    seq (mapRegs (![0, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 9 → Fin 11) sqrtProg)
      (seq (copyReg 11 3 4 8) (seq (mulAdd 11 3 4 5 8 9) (seq (clearReg 11 4)
        (seq (copyReg 11 0 6 8) (seq (subClamp 11 6 5 8) (seq (clearReg 11 5)
          (seq (cmpLt 11 6 3 7 8 9) (ifZero 11 7
            (seq (moveAdd 11 3 1) (seq (subClamp 11 6 1 8) (moveAdd 11 6 2)))
            (seq (clearReg 11 7) (seq (moveAdd 11 6 1) (moveAdd 11 3 2))))))))))) := by rfl

theorem unpairProg_reachable (n : ℕ) :
    unpairProg.toMachine.Reachable ⟨unpairProg.entry, ![n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
      ⟨none, ![n, n.unpair.1, n.unpair.2, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by
  let s := Nat.sqrt n
  have hinj : Function.Injective (![0, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 9 → Fin 11) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨out', ho1, ho2, hsqrt⟩ := mapRegs_reachable hinj (R := ![n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    (by rw [show ![n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∘ ![0, 3, 4, 5, 6, 7, 8, 9, 10] =
      ![n, 0, 0, 0, 0, 0, 0, 0, 0] by ext i; fin_cases i <;> rfl]; exact sqrtProg_reachable n)
  refine seq_eq ![n, 0, 0, s, 0, 0, 0, 0, 0, 0, 0] hsqrt (by
      ext i; fin_cases i <;> dsimp
      · exact ho1 0
      · exact ho2 1 (by decide)
      · exact ho2 2 (by decide)
      · exact ho1 1
      · exact ho1 2
      · exact ho1 3
      · exact ho1 4
      · exact ho1 5
      · exact ho1 6
      · exact ho1 7
      · exact ho1 8) <|
    seq_reachable (copyReg_d _) <| seq_reachable (mulAdd_d _) <|
    seq_fin ![n, 0, 0, s, 0, s * s, 0, 0, 0, 0, 0] (clearReg_reachable 11 4 _) <|
    seq_reachable (copyReg_d _) <| seq_reachable (subClamp_d _) <|
    seq_fin ![n, 0, 0, s, 0, 0, n - s * s, 0, 0, 0, 0] (clearReg_reachable 11 5 _) <|
    seq_reachable (cmpLt_d _) ?_
  simp only [Matrix.cons_val]; by_cases hlt : n - s * s < s
  · simp only [hlt, ↓reduceIte]; refine ifZero_pos (by simp) ?_
    refine seq_fin ![n, 0, 0, s, 0, 0, n - s * s, 0, 0, 0, 0] (clearReg_reachable 11 7 _) <|
      seq_fin ![n, n - s * s, 0, s, 0, 0, 0, 0, 0, 0, 0] (moveAdd_d _) ?_
    exact reach_eq _ (moveAdd_d (s := 3) (d := 2) ![n, n - s * s, 0, s, 0, 0, 0, 0, 0, 0, 0])
      (by ext i; fin_cases i <;> simp [Nat.unpair, s, hlt])
  · simp only [hlt, ↓reduceIte]; refine ifZero_zero (by simp) ?_
    refine seq_fin ![n, s, 0, 0, 0, 0, n - s * s, 0, 0, 0, 0] (moveAdd_d _) <|
      seq_fin ![n, s, 0, 0, 0, 0, n - s * s - s, 0, 0, 0, 0] (subClamp_d _) ?_
    exact reach_eq _ (moveAdd_d (s := 6) (d := 2) ![n, s, 0, 0, 0, 0, n - s * s - s, 0, 0, 0, 0])
      (by ext i; fin_cases i <;> simp [Nat.unpair, s, hlt])

end CounterProgram

/-! ### Compilation of unary primitive recursive functions -/

/-- Program computing `Nat.succ` on `Fin 3` (`[x, 0, 0]` to `[x, x + 1, 0]`). -/
def succProgram := CounterProgram.seq (CounterProgram.copyReg 3 0 1 2) (CounterProgram.inc1 3 1)

theorem succProgram_def : succProgram =
    CounterProgram.seq (CounterProgram.copyReg 3 0 1 2) (CounterProgram.inc1 3 1) := by rfl

/-- Correctness of `Minsky.succProgram`: from `[x, 0, 0]`, it reaches `[x, x + 1, 0]`. -/
theorem succProgram_runsTo (x : ℕ) :
    succProgram.toMachine.Reachable ⟨succProgram.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then x + 1 else 0⟩ := by
  refine CounterProgram.seq_reachable (CounterProgram.copyReg_reachable (k := 3) (src := 0)
    (dst := 1) (tmp := 2) (by decide) (by decide) (by decide) rfl) ?_
  simpa [-Fin.val_eq_zero_iff, show Function.update (Function.update
    (fun i : Fin 3 ↦ if i.val = 0 then x else 0) 1 x) 1 (x + 1) =
    fun i : Fin 3 ↦ if i.val = 0 then x else if i.val = 1 then x + 1 else 0 by
    ext i; fin_cases i <;> rfl] using
    CounterProgram.inc1_reachable 3 1
      (Function.update (fun i : Fin 3 ↦ if i.val = 0 then x else 0) 1 x)

private theorem castLE_inj {m n : ℕ} (h : m ≤ n) : Function.Injective (Fin.castLE h) :=
  fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)

private def padW {K W : ℕ} (v : Fin W → ℕ) (j : Fin K) : ℕ :=
  if hj : j.val < W then v ⟨j.val, hj⟩ else 0

private theorem padW_castLE {K W : ℕ} (h : W ≤ K) (v : Fin W → ℕ) (a : Fin W) :
    padW v (Fin.castLE h a) = v a := by simp only [padW, Fin.val_castLE, a.isLt, ↓reduceDIte]

private theorem padW_hi {K W : ℕ} (v : Fin W → ℕ) {j : Fin K} (hj : W ≤ j.val) :
    padW v j = 0 := by simp only [padW, Nat.not_lt.2 hj, ↓reduceDIte]

private theorem padW_update {K W : ℕ} (h : W ≤ K) (v : Fin W → ℕ) (a : Fin W) (x : ℕ) :
    Function.update (padW v) (Fin.castLE h a) x = padW (Function.update v a x) := by
  ext j; by_cases hj : j.val < W
  · simp only [padW, hj, ↓reduceDIte, Function.update_apply, Fin.ext_iff, Fin.val_castLE]
  · rw [Function.update_of_ne (fun heq ↦ hj (by rw [heq]; exact a.isLt)),
      padW_hi _ (Nat.not_lt.1 hj), padW_hi _ (Nat.not_lt.1 hj)]

private def callMap {K kf : ℕ} (hK : 15 + kf ≤ K) (arg dst : Fin 15) (i : Fin kf) : Fin K :=
  if _ : i.val = 0 then ⟨arg.val, by omega⟩
  else if _ : i.val = 1 then ⟨dst.val, by omega⟩
  else ⟨15 + (i.val - 2), by omega⟩

private theorem callMap_inj {K kf : ℕ} (hK : 15 + kf ≤ K) {arg dst : Fin 15} (hne : arg ≠ dst) :
    Function.Injective (callMap hK arg dst) := fun i j h ↦ by
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · exact Fin.ext (by omega)
  · by_cases hj1 : j.val = 1
    · exfalso; apply hne; ext
      simpa [callMap, hi0, hj0, hj1] using congrArg Fin.val h
    · exfalso; have hj2 := congrArg Fin.val h
      simp only [callMap, hi0, ↓reduceDIte, hj0, hj1] at hj2
      have := arg.isLt; omega
  · by_cases hi1 : i.val = 1
    · exfalso; apply hne.symm; ext
      simpa [callMap, hi0, hi1, hj0] using congrArg Fin.val h
    · exfalso; have hi2 := congrArg Fin.val h
      simp only [callMap, hi0, hi1, hj0, ↓reduceDIte] at hi2
      have := arg.isLt; omega
  · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
    · exact Fin.ext (by omega)
    · exfalso; have hj2 := congrArg Fin.val h
      simp only [callMap, hi1, hj0, hj1, Nat.one_ne_zero, ↓reduceDIte] at hj2
      have := dst.isLt; omega
    · exfalso; have hi2 := congrArg Fin.val h
      simp only [callMap, hi0, hi1, hj1, Nat.one_ne_zero, ↓reduceDIte] at hi2
      have := dst.isLt; omega
    · have hij := congrArg Fin.val h
      simp only [callMap, hi0, hi1, hj0, hj1, ↓reduceDIte] at hij
      exact Fin.ext (by omega)

private theorem callMap_reachable {K kf mf : ℕ} (hK : 15 + kf ≤ K) (hk2 : 2 ≤ kf)
    {arg dst : Fin 15} (hne : arg ≠ dst) {P : CounterProgram kf (Fin mf)} {f : ℕ → ℕ}
    (hP : ∀ x, P.toMachine.Reachable ⟨P.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then f x else 0⟩)
    {regs : Fin 15 → ℕ} (hd0 : regs dst = 0) :
    (P.mapRegs (callMap hK arg dst)).toMachine.Reachable
      ⟨(P.mapRegs (callMap hK arg dst)).entry, padW regs⟩
      ⟨none, padW (Function.update regs dst (f (regs arg)))⟩ := by
  obtain ⟨out', ho1, ho2, hr⟩ := CounterProgram.mapRegs_reachable (callMap_inj hK hne)
    (R := padW regs) (by
      rw [show padW regs ∘ callMap hK arg dst = fun i ↦ if i.val = 0 then regs arg else 0 by
        ext i; dsimp only [Function.comp_apply, callMap]; split_ifs with h0 h1
        · simp [padW, arg.isLt]
        · simp [padW, hd0, dst.isLt]
        · simp [padW]]
      exact hP (regs arg))
  rwa [show out' = padW (Function.update regs dst (f (regs arg))) by
    ext j; by_cases hj : j.val < 15
    · by_cases hj0 : j.val = arg.val
      · have hjc : j = callMap hK arg dst ⟨0, by omega⟩ := Fin.ext (by simp [callMap, hj0])
        rw [show out' j = regs arg by rw [hjc, ho1]; simp]
        simp only [padW, hj, ↓reduceDIte]
        rw [Function.update_of_ne (fun h ↦ hne (Fin.ext (by rw [← h, hj0])))]
        exact congrArg regs (Fin.ext hj0.symm)
      · by_cases hj1 : j.val = dst.val
        · have hjc : j = callMap hK arg dst ⟨1, by omega⟩ := Fin.ext (by simp [callMap, hj1])
          rw [show out' j = f (regs arg) by rw [hjc, ho1]; simp]
          simp only [padW, hj, ↓reduceDIte]
          rw [show (⟨j.val, hj⟩ : Fin 15) = dst from Fin.ext hj1, Function.update_self]
        · have hnot : ∀ i : Fin kf, callMap hK arg dst i ≠ j := by
            intro i hi
            have ha := arg.isLt; have hd := dst.isLt; have hv := congrArg Fin.val hi
            dsimp only [callMap] at hv
            by_cases h0 : i.val = 0
            · simp only [h0, ↓reduceDIte] at hv; exact hj0 hv.symm
            · by_cases h1 : i.val = 1
              · simp only [h1, ↓reduceDIte] at hv; exact hj1 hv.symm
              · simp only [h0, h1, ↓reduceDIte] at hv; omega
          rw [ho2 j hnot]; simp only [padW, hj, ↓reduceDIte]
          rw [Function.update_of_ne (fun h ↦ hj1 (congrArg Fin.val h))]
    · rw [padW_hi _ (Nat.not_lt.1 hj)]
      by_cases hex : ∃ i, callMap hK arg dst i = j
      · obtain ⟨i, rfl⟩ := hex; rw [ho1 i]; dsimp only [callMap] at hj
        split_ifs at hj with h0 h1
        · exact absurd arg.isLt hj
        · exact absurd dst.isLt hj
        · simp [h0, h1]
      · rw [ho2 j fun i hi ↦ hex ⟨i, hi⟩, padW_hi _ (Nat.not_lt.1 hj)]] at hr

private theorem clearReg_padW {K W : ℕ} (h : W ≤ K) (r : Fin W) (v : Fin W → ℕ) :
    (CounterProgram.clearReg K (Fin.castLE h r)).toMachine.Reachable
      ⟨(CounterProgram.clearReg K (Fin.castLE h r)).entry, padW v⟩
      ⟨none, padW (Function.update v r 0)⟩ := by
  rw [← padW_update]; exact CounterProgram.clearReg_reachable K (Fin.castLE h r) (padW v)

private theorem inc1_padW {K W : ℕ} (h : W ≤ K) (r : Fin W) (v : Fin W → ℕ) :
    (CounterProgram.inc1 K (Fin.castLE h r)).toMachine.Reachable
      ⟨(CounterProgram.inc1 K (Fin.castLE h r)).entry, padW v⟩
      ⟨none, padW (Function.update v r (v r + 1))⟩ := by
  rw [← padW_update, ← padW_castLE h v r]
  exact CounterProgram.inc1_reachable K (Fin.castLE h r) (padW v)

private theorem padW_seq15 {K m₁ m₂ : ℕ} {P₁ : CounterProgram K (Fin m₁)}
    {P₂ : CounterProgram K (Fin m₂)} {r₀ : Fin K → ℕ} {v₁ : Fin 15 → ℕ} (v₁' : Fin 15 → ℕ)
    {r₂ : Fin K → ℕ} (h₁ : P₁.toMachine.Reachable ⟨P₁.entry, r₀⟩ ⟨none, padW v₁⟩)
    (h₂ : P₂.toMachine.Reachable ⟨P₂.entry, padW v₁'⟩ ⟨none, r₂⟩)
    (heq : v₁ = v₁' := by ext a; fin_cases a <;> simp) :
    (CounterProgram.seq P₁ P₂).toMachine.Reachable ⟨(CounterProgram.seq P₁ P₂).entry, r₀⟩
      ⟨none, r₂⟩ := CounterProgram.seq_eq (padW v₁') h₁ (congrArg padW heq) h₂

private theorem padW_reach15 {K m : ℕ} {P : CounterProgram K (Fin m)}
    {r₀ : Fin K → ℕ} {v₁ : Fin 15 → ℕ} (v₁' : Fin 15 → ℕ)
    (h : P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, padW v₁⟩)
    (heq : v₁ = v₁' := by ext a; fin_cases a <;> simp) :
    P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, padW v₁'⟩ := (congrArg padW heq) ▸ h

private theorem mapRegs_castLE_reachable {K W k₀ : ℕ} {Q : Type*} (hK : W ≤ K)
    {σ : Fin k₀ → Fin W} (hσ : Function.Injective σ) {P : CounterProgram k₀ Q}
    {regs outW : Fin W → ℕ} {out₀ : Fin k₀ → ℕ}
    (hrun : P.toMachine.Reachable ⟨P.entry, regs ∘ σ⟩ ⟨none, out₀⟩)
    (hout : ∀ w : Fin W,
      (∀ i, σ i = w → outW w = out₀ i) ∧ ((∀ i, σ i ≠ w) → outW w = regs w)) :
    (P.mapRegs (Fin.castLE hK ∘ σ)).toMachine.Reachable
      ⟨(P.mapRegs (Fin.castLE hK ∘ σ)).entry, padW regs⟩ ⟨none, padW outW⟩ := by
  let τ := Fin.castLE hK ∘ σ
  obtain ⟨out', ho1, ho2, hr⟩ := CounterProgram.mapRegs_reachable ((castLE_inj hK).comp hσ)
    (R := padW regs) (by rwa [show padW regs ∘ τ = regs ∘ σ from
      funext fun i ↦ padW_castLE hK regs (σ i)])
  rwa [show out' = padW outW by
    ext j; by_cases hj : ∃ i, τ i = j
    · obtain ⟨i, rfl⟩ := hj; rw [ho1 i]; dsimp only [τ]
      rw [Function.comp_apply, padW_castLE, (hout (σ i)).1 i rfl]
    · rw [ho2 j fun i hi ↦ hj ⟨i, hi⟩]; by_cases hjw : j.val < W
      · rw [show j = Fin.castLE hK ⟨j.val, hjw⟩ from rfl, padW_castLE, padW_castLE]
        exact ((hout ⟨j.val, hjw⟩).2 fun i hi ↦ hj ⟨i, congrArg (Fin.castLE hK) hi⟩).symm
      · rw [padW_hi _ (Nat.not_lt.1 hjw), padW_hi _ (Nat.not_lt.1 hjw)]] at hr

private theorem mapRegs_pair_reachable {K W : ℕ} (hK : W ≤ K) {σ : Fin 8 → Fin W}
    (hσ : Function.Injective σ) {regs : Fin W → ℕ}
    (hz : ∀ i : Fin 8, 2 ≤ i.val → regs (σ i) = 0) :
    (CounterProgram.pairProg.mapRegs (Fin.castLE hK ∘ σ)).toMachine.Reachable
      ⟨(CounterProgram.pairProg.mapRegs (Fin.castLE hK ∘ σ)).entry, padW regs⟩
      ⟨none, padW (Function.update regs (σ 2) (Nat.pair (regs (σ 0)) (regs (σ 1))))⟩ :=
  mapRegs_castLE_reachable hK hσ (by
    rw [show regs ∘ σ = ![regs (σ 0), regs (σ 1), 0, 0, 0, 0, 0, 0] by
      ext i; fin_cases i <;> simp [hz]]
    exact CounterProgram.pairProg_reachable) fun w ↦ ⟨fun i hi ↦ by
    subst hi; fin_cases i <;> simp [hσ.eq_iff] <;> simp [hz],
    fun hne ↦ Function.update_of_ne (hne (2 : Fin 8)).symm _ _⟩

private theorem mapRegs_unpair_reachable {K W : ℕ} (hK : W ≤ K) {σ : Fin 11 → Fin W}
    (hσ : Function.Injective σ) {regs : Fin W → ℕ}
    (hz : ∀ i : Fin 11, i.val ≠ 0 → regs (σ i) = 0) :
    (CounterProgram.unpairProg.mapRegs (Fin.castLE hK ∘ σ)).toMachine.Reachable
      ⟨(CounterProgram.unpairProg.mapRegs (Fin.castLE hK ∘ σ)).entry, padW regs⟩
      ⟨none, padW (Function.update (Function.update regs (σ 1)
        (regs (σ 0)).unpair.1) (σ 2) (regs (σ 0)).unpair.2)⟩ :=
  mapRegs_castLE_reachable hK hσ (by
    rw [show regs ∘ σ = ![regs (σ 0), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by
      ext i; fin_cases i <;> simp [hz]]
    exact CounterProgram.unpairProg_reachable (regs (σ 0))) fun w ↦ ⟨fun i hi ↦ by
    subst hi; fin_cases i <;> simp [hσ.eq_iff] <;> simp [hz],
    fun hne ↦ by rw [Function.update_of_ne (hne (2 : Fin 11)).symm,
      Function.update_of_ne (hne (1 : Fin 11)).symm]⟩

private theorem padW_basis_eq {K W : ℕ} [NeZero W] (x : ℕ) :
    (fun i : Fin K ↦ if i.val = 0 then x else 0) =
      padW (fun i : Fin W ↦ if i.val = 0 then x else 0) := by
  have hW : 0 < W := NeZero.pos W
  ext j; by_cases hj : j.val < W
  · simp [padW, hj]
  · simp [padW, hj, show j.val ≠ 0 by omega]

private theorem padW_out_eq {K W : ℕ} (h : 2 ≤ W) (x y : ℕ) :
    (fun i : Fin K ↦ if i.val = 0 then x else if i.val = 1 then y else 0) =
      padW (fun i : Fin W ↦ if i.val = 0 then x else if i.val = 1 then y else 0) := by
  ext j; by_cases hj : j.val < W
  · simp [padW, hj]
  · simp [padW, hj, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]

private theorem prim_pair_aux {f g : ℕ → ℕ} {kf mf kg mg : ℕ} (hkf : 2 ≤ kf) (hkg : 2 ≤ kg)
    {Pf : CounterProgram kf (Fin mf)} {Pg : CounterProgram kg (Fin mg)}
    (hPf : ∀ x, Pf.toMachine.Reachable ⟨Pf.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then f x else 0⟩)
    (hPg : ∀ x, Pg.toMachine.Reachable ⟨Pg.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then g x else 0⟩) :
    ∃ (k m : ℕ) (_ : 2 ≤ k) (P : CounterProgram k (Fin m)),
      ∀ x : ℕ, P.toMachine.Reachable ⟨P.entry, fun i ↦ if i.val = 0 then x else 0⟩
        ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then Nat.pair (f x) (g x) else 0⟩ := by
  let K := 15 + max kf kg
  have hKf : 15 + kf ≤ K := by omega
  have hKg : 15 + kg ≤ K := by omega
  have h15 : 15 ≤ K := by omega
  let σ : Fin 8 → Fin 15 := ![2, 3, 1, 4, 5, 6, 7, 8]
  have hσ : Function.Injective σ := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [σ]
  refine ⟨K, _, by omega, CounterProgram.seq (Pf.mapRegs (callMap hKf 0 2))
    (CounterProgram.seq (Pg.mapRegs (callMap hKg 0 3))
      (CounterProgram.seq (CounterProgram.pairProg.mapRegs (Fin.castLE h15 ∘ σ))
        (CounterProgram.seq (CounterProgram.clearReg K (Fin.castLE h15 2))
          (CounterProgram.clearReg K (Fin.castLE h15 3))))), fun x ↦ ?_⟩
  let r₀ : Fin 15 → ℕ := fun i ↦ if i.val = 0 then x else 0
  let r₁ := Function.update r₀ 2 (f x); let r₂ := Function.update r₁ 3 (g x)
  rw [padW_basis_eq (W := 15) x, padW_out_eq (W := 15) (by omega) x (Nat.pair (f x) (g x))]
  refine CounterProgram.seq_eq (padW r₁) (callMap_reachable hKf hkf (by decide) hPf rfl)
    rfl <| CounterProgram.seq_eq (padW r₂) (callMap_reachable hKg hkg (by decide) hPg rfl)
      (by simp [r₂, r₁, r₀]) <|
    CounterProgram.seq_reachable (mapRegs_pair_reachable h15 hσ fun i hi ↦ by
      fin_cases i <;> first | exact absurd (by decide) hi.not_gt | rfl) <|
    CounterProgram.seq_reachable (clearReg_padW h15 2 _) ?_
  exact padW_reach15 _ (clearReg_padW h15 3 _) (by
    ext a; fin_cases a <;> simp [σ, r₂, r₁, r₀])

private theorem prim_comp_aux {f g : ℕ → ℕ} {kf mf kg mg : ℕ} (hkf : 2 ≤ kf) (hkg : 2 ≤ kg)
    {Pf : CounterProgram kf (Fin mf)} {Pg : CounterProgram kg (Fin mg)}
    (hPf : ∀ x, Pf.toMachine.Reachable ⟨Pf.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then f x else 0⟩)
    (hPg : ∀ x, Pg.toMachine.Reachable ⟨Pg.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then g x else 0⟩) :
    ∃ (k m : ℕ) (_ : 2 ≤ k) (P : CounterProgram k (Fin m)),
      ∀ x : ℕ, P.toMachine.Reachable ⟨P.entry, fun i ↦ if i.val = 0 then x else 0⟩
        ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then f (g x) else 0⟩ := by
  let K := 15 + max kf kg
  have hKf : 15 + kf ≤ K := by omega
  have hKg : 15 + kg ≤ K := by omega
  have h15 : 15 ≤ K := by omega
  refine ⟨K, _, by omega, CounterProgram.seq (Pg.mapRegs (callMap hKg 0 2))
    (CounterProgram.seq (Pf.mapRegs (callMap hKf 2 1))
      (CounterProgram.clearReg K (Fin.castLE h15 2))), fun x ↦ ?_⟩
  let r₀ : Fin 15 → ℕ := fun i ↦ if i.val = 0 then x else 0; let r₁ := Function.update r₀ 2 (g x)
  rw [padW_basis_eq (W := 15) x, padW_out_eq (W := 15) (by omega) x (f (g x))]
  refine CounterProgram.seq_eq (padW r₁) (callMap_reachable hKg hkg (by decide) hPg rfl)
    rfl <| CounterProgram.seq_reachable (callMap_reachable hKf hkf (by decide) hPf rfl) ?_
  exact padW_reach15 _ (clearReg_padW h15 2 _) (by
    ext a; fin_cases a <;> simp [r₁, r₀])

private theorem prim_prec_aux {f g : ℕ → ℕ} {kf mf kg mg : ℕ} (hkf : 2 ≤ kf) (hkg : 2 ≤ kg)
    {Pf : CounterProgram kf (Fin mf)} {Pg : CounterProgram kg (Fin mg)}
    (hPf : ∀ x, Pf.toMachine.Reachable ⟨Pf.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then f x else 0⟩)
    (hPg : ∀ x, Pg.toMachine.Reachable ⟨Pg.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then g x else 0⟩) :
    ∃ (k m : ℕ) (_ : 2 ≤ k) (P : CounterProgram k (Fin m)),
      ∀ x : ℕ, P.toMachine.Reachable ⟨P.entry, fun i ↦ if i.val = 0 then x else 0⟩
        ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then
          Nat.unpaired (fun z n ↦ n.rec (f z) fun y IH ↦ g (Nat.pair z (Nat.pair y IH))) x
        else 0⟩ := by
  let K := 15 + max kf kg
  have hKf : 15 + kf ≤ K := by omega
  have hKg : 15 + kg ≤ K := by omega
  have h15 : 15 ≤ K := by omega
  let σu : Fin 11 → Fin 15 := ![0, 12, 13, 2, 3, 4, 5, 6, 7, 8, 9]
  let σ1 : Fin 8 → Fin 15 := ![14, 1, 2, 3, 4, 5, 6, 7]
  let σ2 : Fin 8 → Fin 15 := ![12, 2, 3, 4, 5, 6, 7, 8]
  have hσu : Function.Injective σu := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [σu]
  have hσ1 : Function.Injective σ1 := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [σ1]
  have hσ2 : Function.Injective σ2 := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [σ2]
  let body := CounterProgram.seq (CounterProgram.pairProg.mapRegs (Fin.castLE h15 ∘ σ1))
    (CounterProgram.seq (CounterProgram.pairProg.mapRegs (Fin.castLE h15 ∘ σ2))
      (CounterProgram.seq (CounterProgram.clearReg K (Fin.castLE h15 2))
        (CounterProgram.seq (CounterProgram.clearReg K (Fin.castLE h15 1))
          (CounterProgram.seq (Pg.mapRegs (callMap hKg 3 1))
            (CounterProgram.seq (CounterProgram.clearReg K (Fin.castLE h15 3))
              (CounterProgram.inc1 K (Fin.castLE h15 14)))))))
  refine ⟨K, _, by omega,
    CounterProgram.seq (CounterProgram.unpairProg.mapRegs (Fin.castLE h15 ∘ σu))
      (CounterProgram.seq (Pf.mapRegs (callMap hKf 12 1))
        (CounterProgram.seq (CounterProgram.decLoop (Fin.castLE h15 13) body)
          (CounterProgram.seq (CounterProgram.clearReg K (Fin.castLE h15 12))
            (CounterProgram.clearReg K (Fin.castLE h15 14))))), fun x ↦ ?_⟩
  let z := x.unpair.1; let n := x.unpair.2
  let rv : ℕ → ℕ :=
    Nat.rec (motive := fun _ ↦ ℕ) (f z) fun y IH ↦ g (Nat.pair z (Nat.pair y IH))
  let cfg (y c : ℕ) : Fin 15 → ℕ := ![x, rv y, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, z, c, y]
  rw [padW_basis_eq (W := 15) x, padW_out_eq (W := 15) (by omega) x (rv n)]
  let r₀ : Fin 15 → ℕ := fun i ↦ if i.val = 0 then x else 0
  refine CounterProgram.seq_eq (padW (Function.update (Function.update r₀ 12 z) 13 n))
    (mapRegs_unpair_reachable h15 hσu fun i hi ↦ by
      fin_cases i <;> first | exact absurd rfl hi | rfl)
    rfl <| padW_seq15 (cfg 0 n) (callMap_reachable hKf hkf (by decide) hPf rfl) ?_
    (by ext a; fin_cases a <;> simp [cfg, r₀, rv, z])
  let Inv (rg : Fin K → ℕ) := ∃ y c, rg = padW (cfg y c)
  let stepFn (rg : Fin K → ℕ) :=
    Function.update (Function.update (Function.update rg (Fin.castLE h15 13)
      (rg (Fin.castLE h15 13) - 1)) (Fin.castLE h15 14) (rg (Fin.castLE h15 14) + 1))
      (Fin.castLE h15 1) (g (Nat.pair (rg (Fin.castLE h15 12))
        (Nat.pair (rg (Fin.castLE h15 14)) (rg (Fin.castLE h15 1)))))
  have hsc : ∀ y c, stepFn (padW (cfg y (c + 1))) = padW (cfg (y + 1) c) := fun y c ↦ by
    simp only [stepFn, padW_castLE, padW_update]
    exact congrArg padW (by ext a; fin_cases a <;> simp [cfg, rv])
  have hloop := CounterProgram.decLoop_iterate (r := Fin.castLE h15 13) (body := body) Inv stepFn
    (fun rg ⟨y, c, hrg⟩ hpos ↦ by
      subst hrg; obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (by simpa [cfg, padW_castLE] using hpos.ne')
      refine ⟨⟨y + 1, c, hsc y c⟩, by simp [hsc, cfg, padW_castLE], ?_⟩
      rw [show Function.update (padW (cfg y (c + 1))) (Fin.castLE h15 13)
          (padW (cfg y (c + 1)) (Fin.castLE h15 13) - 1) = padW (cfg y c) by
        rw [padW_castLE, padW_update]
        exact congrArg padW (by ext a; fin_cases a <;> simp [cfg])]
      let p1 := Nat.pair y (rv y); let p2 := Nat.pair z p1
      refine padW_seq15 ![x, rv y, p1, 0, 0, 0, 0, 0, 0, 0, 0, 0, z, c, y]
          (mapRegs_pair_reachable h15 hσ1 fun i hi ↦ by
            fin_cases i <;> first | exact absurd (by decide) hi.not_gt | rfl)
        (padW_seq15 ![x, rv y, p1, p2, 0, 0, 0, 0, 0, 0, 0, 0, z, c, y]
          (mapRegs_pair_reachable h15 hσ2 fun i hi ↦ by
            fin_cases i <;> first | exact absurd (by decide) hi.not_gt | rfl)
          (CounterProgram.seq_reachable (clearReg_padW h15 2 _) <|
            padW_seq15 ![x, 0, 0, p2, 0, 0, 0, 0, 0, 0, 0, 0, z, c, y] (clearReg_padW h15 1 _)
              (padW_seq15 ![x, rv (y + 1), 0, p2, 0, 0, 0, 0, 0, 0, 0, 0, z, c, y]
                (callMap_reachable hKg hkg (by decide) hPg rfl)
                (CounterProgram.seq_reachable (clearReg_padW h15 3 _) ?_)
                (by ext a; fin_cases a <;> simp [rv, p2, p1]))
              (by ext a; fin_cases a <;> rfl))
          (by ext a; fin_cases a <;> simp [σ2, p2, p1]))
        (by ext a; fin_cases a <;> simp [cfg, σ1, p1])
      rw [hsc y c]; exact padW_reach15 _ (inc1_padW h15 14 _)
        (by ext a; fin_cases a <;> simp [cfg, rv]))
    (regs := padW (cfg 0 n)) ⟨0, n, rfl⟩
  have hit : ∀ k y, stepFn^[k] (padW (cfg y k)) = padW (cfg (y + k) 0) := fun k ↦ by
    induction k with | zero => intro y; simp | succ k ih =>
      intro y; rw [Function.iterate_succ_apply, hsc, ih (y + 1)]
      rw [show y + 1 + k = y + (k + 1) by omega]
  rw [show padW (cfg 0 n) (Fin.castLE h15 13) = n by simp [cfg, padW_castLE], hit n 0,
    Nat.zero_add] at hloop
  exact CounterProgram.seq_reachable hloop <|
    CounterProgram.seq_reachable (clearReg_padW h15 12 _)
      (padW_reach15 _ (clearReg_padW h15 14 _) (by ext a; fin_cases a <;> simp [cfg]))

/-- Every unary primitive recursive function `f : ℕ → ℕ` compiles into a finite-state
`CounterProgram k (Fin m)` (`2 ≤ k`) computing `f x` in register `1` while preserving `0 = x`
and restoring all auxiliary registers `≥ 2` to `0`. -/
theorem CounterProgram.exists_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ (k m : ℕ) (_ : 2 ≤ k) (P : CounterProgram k (Fin m)),
      ∀ x : ℕ, P.toMachine.Reachable ⟨P.entry, fun i ↦ if i.val = 0 then x else 0⟩
        ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then f x else 0⟩ := by
  induction hf with
  | zero => exact ⟨2, _, le_rfl, noop 2, fun x ↦ by simpa using noop_reachable 2 _⟩
  | succ => exact ⟨3, _, by omega, succProgram, succProgram_runsTo⟩
  | left =>
    refine ⟨11, _, by omega, seq unpairProg (clearReg 11 2), fun x ↦ ?_⟩
    rw [show (fun i : Fin 11 ↦ if i.val = 0 then x else 0) = ![x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by
      ext i; fin_cases i <;> rfl]
    exact seq_reachable (unpairProg_reachable x) (reach_fin _ (clearReg_reachable 11 2 _))
  | right =>
    refine ⟨11, _, by omega, seq unpairProg (seq (clearReg 11 1) (moveAdd 11 2 1)), fun x ↦ ?_⟩
    rw [show (fun i : Fin 11 ↦ if i.val = 0 then x else 0) = ![x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by
      ext i; fin_cases i <;> rfl]
    exact seq_reachable (unpairProg_reachable x)
      (seq_reachable (clearReg_reachable 11 1 _)
        (reach_fin _ (moveAdd_d (k := 11) (s := 2) (d := 1) _)))
  | pair _ _ ihf ihg =>
    obtain ⟨kf, mf, hkf, Pf, hPf⟩ := ihf; obtain ⟨kg, mg, hkg, Pg, hPg⟩ := ihg
    exact prim_pair_aux hkf hkg hPf hPg
  | comp _ _ ihf ihg =>
    obtain ⟨kf, mf, hkf, Pf, hPf⟩ := ihf; obtain ⟨kg, mg, hkg, Pg, hPg⟩ := ihg
    exact prim_comp_aux hkf hkg hPf hPg
  | prec _ _ ihf ihg =>
    obtain ⟨kf, mf, hkf, Pf, hPf⟩ := ihf; obtain ⟨kg, mg, hkg, Pg, hPg⟩ := ihg
    exact prim_prec_aux hkf hkg hPf hPg


/-- Every unary primitive recursive function `f : ℕ → ℕ` compiles into a finite-state
`CounterMachine k S` (`2 ≤ k`) computing `f x` in register `1`. -/
theorem CounterMachine.compile_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ (k : ℕ) (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (M : CounterMachine k S) (start halt : S) (_ : 2 ≤ k),
      M.trans halt = none ∧
      ∀ x : ℕ, M.Reachable ⟨start, fun i ↦ if i.val = 0 then x else 0⟩
        ⟨halt, fun i ↦ if i.val = 0 then x else if i.val = 1 then f x else 0⟩ := by
  obtain ⟨k, m, hk, P, hP⟩ := CounterProgram.exists_of_natPrimrec hf
  exact ⟨k, Fin (m + 1), inferInstance, inferInstance, P.toFinMachine,
    (finSuccEquiv m).symm P.entry, 0, hk, P.toFinMachine_trans_zero,
    fun x ↦ (P.toFinMachine_reachable_iff P.entry _ _).2 (hP x)⟩

end Minsky
