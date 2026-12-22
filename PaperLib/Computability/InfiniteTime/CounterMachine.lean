module

public import PaperLib.Computability.InfiniteTime.Basic

/-!
# Tape-Counter Machines and Verified Compilation to 3-Tape ITTMs

This module develops the Tape-Counter Machine (`TCMMachine N f Q`) abstraction and its verified
compiler `TCMMachine.toITTM3` into $3$-tape Infinite-Time Turing Machines (`ITTM3`), providing
composable finite-step, $\omega$-step, and limit-ordinal semantics over $N$ interleaved binary
tracks and $f$ global Boolean flags.

## Main declarations

- `tcmWallTape`, `tcmEncodedTape`, `tcmEncodedTape_injective`, `tcmEncodedTape_eq_iff`:
  left-wall sentinel (`unaryTape 1`) and interleaved scratch-tape encoding (cell $0$ blank, flags
  at $1 + j$, tracks at $f + 1 + N \cdot i + t$).
- `ITTM3.evalConfig_isSuccLimit_of_bounds`, `ITTM3.evalConfig_isSuccLimit_of_eventually_eq`:
  general limit-ordinal `limsup` evaluators for $3$-tape ITTM trajectories.
- `TCMInstr`, `TCMMachine`: instruction set (`halt`, `inc`, `dec`, `readBit`, `writeBit`,
  `readFlag`, `setFlag`, `flashFlag`, `sweepClear`) and machine bundle with `limDispatch`.
- `TCMRewindTarget`, `TCMWalkTarget`, `TCMMicroState`, `tcmStateCount`, `tcmMicroEquiv`,
  `tcmWork`, `tcmReadyState`: finite micro-state space and `Fin`-index encoding.
- `TCMMachine.toITTM3`, `TCMMachine.Matches`, `TCMMachine.exists_nat_startup`: verified compiler,
  ready-state invariant, and finite-time unary input startup into track $0$.
- `TCMMachine.step_inc`, `TCMMachine.step_dec_zero`, `TCMMachine.step_dec_pos`,
  `TCMMachine.step_readBit`, `TCMMachine.step_writeBit`, `TCMMachine.step_readFlag`,
  `TCMMachine.step_setFlag`, `TCMMachine.step_flashFlag`, `TCMMachine.step_halt`,
  `TCMMachine.step_sweepClear`, `TCMMachine.limDispatchSteps`, `TCMMachine.step_limDispatch`.
-/

@[expose] public section

section WallAndScratchEncoding

/-- Left-wall sentinel tape holding `true` solely at cell $0$ and `false` at all cells $p \ge 1$. -/
def tcmWallTape : ℕ → Bool := fun p ↦ decide (p = 0)
lemma tcmWallTape_def : tcmWallTape = fun p ↦ decide (p = 0) := rfl
@[simp, grind =] lemma tcmWallTape_apply (p : ℕ) : tcmWallTape p = decide (p = 0) := rfl
lemma tcmWallTape_zero : tcmWallTape 0 = true := rfl
lemma tcmWallTape_of_ne_zero {p : ℕ} (hp : p ≠ 0) : tcmWallTape p = false := decide_eq_false hp
/-- `tcmWallTape` coincides with `unaryTape 1`. -/
theorem tcmWallTape_eq_unaryTape_one : tcmWallTape = unaryTape 1 := by ext p; cases p <;> rfl
/-- Clearing cell $0$ of `tcmWallTape` yields `unaryTape 0`. -/
theorem update_tcmWallTape_zero_false : Function.update tcmWallTape 0 false = unaryTape 0 := by
  rw [tcmWallTape_eq_unaryTape_one]; exact update_unaryTape_false_self 0
/-- Setting cell $0$ of `unaryTape 0` to `true` yields `tcmWallTape`. -/
theorem update_unaryTape_zero_true : Function.update (unaryTape 0) 0 true = tcmWallTape := by
  rw [tcmWallTape_eq_unaryTape_one]; exact update_unaryTape_self 0

variable {N f : ℕ}
/-- Interleaved scratch-tape encoding: cell $0$ is `false`, cells $1, \dots, f$ store `flags`,
and cells $f + 1 + N \cdot i + t$ store `tracks t i`. -/
def tcmEncodedTape (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) : ℕ → Bool := fun p ↦
  if p = 0 then false else if h : p - 1 < f then flags ⟨p - 1, h⟩
  else if hN : 0 < N then tracks ⟨(p - (f + 1)) % N, Nat.mod_lt _ hN⟩ ((p - (f + 1)) / N)
  else false
lemma tcmEncodedTape_def (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) :
    tcmEncodedTape tracks flags = fun p ↦
      if p = 0 then false else if h : p - 1 < f then flags ⟨p - 1, h⟩
      else if hN : 0 < N then tracks ⟨(p - (f + 1)) % N, Nat.mod_lt _ hN⟩ ((p - (f + 1)) / N)
      else false := rfl
@[simp, grind =] lemma tcmEncodedTape_zero (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) :
    tcmEncodedTape tracks flags 0 = false := rfl
@[simp, grind =] lemma tcmEncodedTape_flag (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool)
    (j : Fin f) : tcmEncodedTape tracks flags (1 + j.val) = flags j := by
  have h1 : 1 + j.val ≠ 0 := by omega
  have h2 : 1 + j.val - 1 < f := by omega
  rw [tcmEncodedTape_def]; dsimp only; simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
  congr 1; ext; dsimp; omega
@[simp, grind =] lemma tcmEncodedTape_track (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool)
    (t : Fin N) (i : ℕ) : tcmEncodedTape tracks flags (f + 1 + N * i + t.val) = tracks t i := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  have h1 : f + 1 + N * i + t.val ≠ 0 := by omega
  have h2 : ¬ (f + 1 + N * i + t.val - 1 < f) := by omega
  have hsub : f + 1 + N * i + t.val - (f + 1) = N * i + t.val := by omega
  have hmod : (N * i + t.val) % N = t.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  have hdiv : (N * i + t.val) / N = i := by
    rw [Nat.mul_add_div hN, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  rw [tcmEncodedTape_def]; simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hN, hsub, hmod, hdiv]
@[simp] lemma tcmEncodedTape_update_flag (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool)
    (j : Fin f) (v : Bool) : Function.update (tcmEncodedTape tracks flags) (1 + j.val) v =
      tcmEncodedTape tracks (Function.update flags j v) := by
  ext p; rcases eq_or_ne p (1 + j.val) with rfl | hne
  · simp
  · rw [Function.update_of_ne hne, tcmEncodedTape_def, tcmEncodedTape_def]; dsimp only
    split_ifs <;> try rfl
    rw [Function.update_of_ne fun heq ↦ hne (by have := congrArg Fin.val heq; dsimp at this; omega)]
@[simp] lemma tcmEncodedTape_update_track (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool)
    (t : Fin N) (i : ℕ) (v : Bool) :
    Function.update (tcmEncodedTape tracks flags) (f + 1 + N * i + t.val) v =
      tcmEncodedTape (Function.update tracks t (Function.update (tracks t) i v)) flags := by
  ext p; rcases eq_or_ne p (f + 1 + N * i + t.val) with rfl | hne
  · simp
  · rw [Function.update_of_ne hne, tcmEncodedTape_def, tcmEncodedTape_def]; dsimp only
    split_ifs with h0 hf hN <;> try rfl
    set d := p - (f + 1)
    have hp : p = f + 1 + N * (d / N) + d % N := by have := Nat.div_add_mod d N; omega
    rcases eq_or_ne (⟨d % N, Nat.mod_lt d hN⟩ : Fin N) t with ht | hnt
    · have hi : d / N ≠ i := fun h ↦ hne (by
        have ht' : d % N = t.val := congrArg Fin.val ht; rw [hp, h, ht'])
      rw [ht, Function.update_self, Function.update_of_ne hi]
    · rw [Function.update_of_ne hnt]
/-- Encoding all-`false` tracks and all-`false` flags yields the blank tape `unaryTape 0`. -/
theorem tcmEncodedTape_zero_all :
    tcmEncodedTape (fun (_ : Fin N) (_ : ℕ) ↦ false) (fun (_ : Fin f) ↦ false) = unaryTape 0 := by
  ext p; rw [tcmEncodedTape_def, unaryTape_apply]; dsimp only; split_ifs <;> simp
/-- `tcmEncodedTape` is injective on pairs `(tracks, flags)`. -/
theorem tcmEncodedTape_injective :
    Function.Injective
      (fun p : (Fin N → ℕ → Bool) × (Fin f → Bool) ↦ tcmEncodedTape p.1 p.2) := by
  rintro ⟨tracks₁, flags₁⟩ ⟨tracks₂, flags₂⟩ h
  exact Prod.ext
    (funext fun t ↦ funext fun i ↦ by simpa using congrFun h (f + 1 + N * i + t.val))
    (funext fun j ↦ by simpa using congrFun h (1 + j.val))
/-- Two encoded scratch tapes are equal if and only if their tracks and flags coincide. -/
@[simp] theorem tcmEncodedTape_eq_iff {tracks₁ tracks₂ : Fin N → ℕ → Bool}
    {flags₁ flags₂ : Fin f → Bool} :
    tcmEncodedTape tracks₁ flags₁ = tcmEncodedTape tracks₂ flags₂ ↔
      tracks₁ = tracks₂ ∧ flags₁ = flags₂ :=
  ⟨fun h ↦ Prod.mk.inj (@tcmEncodedTape_injective N f (tracks₁, flags₁) (tracks₂, flags₂) h),
    by rintro ⟨rfl, rfl⟩; rfl⟩
end WallAndScratchEncoding

section LimitOrdinalHelpers
private lemma bool_limsup_Iio_eq_true_iff_of_lt {L α₀ : Ordinal.{0}}
    (hL : Order.IsSuccLimit L) (hα₀ : α₀ < L) (g : Ordinal.{0} → Bool) :
    Filter.limsup (fun γ : Set.Iio L ↦ g γ.val) Filter.atTop = true ↔
      ∀ β, α₀ ≤ β → β < L → ∃ γ, β ≤ γ ∧ γ < L ∧ g γ = true := by
  have : Nonempty (Set.Iio L) := ⟨⟨0, hL.bot_lt⟩⟩
  rw [bool_limsup_atTop_eq_true_iff]
  simp only [Subtype.forall, Subtype.exists, Set.mem_Iio, Subtype.mk_le_mk]
  refine ⟨fun h β _ hβ ↦ let ⟨a, ha, hle, hg⟩ := h β hβ; ⟨a, hle, ha, hg⟩, fun h b hb ↦ ?_⟩
  obtain ⟨γ, hle, hγL, hg⟩ := h (max α₀ b) (le_max_left _ _) (max_lt hα₀ hb)
  exact ⟨γ, hγL, (le_max_right α₀ b).trans hle, hg⟩
private lemma bool_limsup_Iio_of_eventually_eq {L : Ordinal.{0}}
    (hL : Order.IsSuccLimit L) (g : Ordinal.{0} → Bool) {v : Bool}
    (hev : ∃ α₀ < L, ∀ β, α₀ ≤ β → β < L → g β = v) :
    Filter.limsup (fun γ : Set.Iio L ↦ g γ.val) Filter.atTop = v := by
  have : Nonempty (Set.Iio L) := ⟨⟨0, hL.bot_lt⟩⟩
  obtain ⟨α₀, hα₀, hg⟩ := hev
  exact bool_limsup_eq_of_eventually_eq
    (Filter.eventually_atTop.mpr ⟨⟨α₀, hα₀⟩, fun ⟨β, hβ⟩ hle ↦ hg β hle hβ⟩)

namespace ITTM3
/-- General limit-ordinal evaluator for `ITTM3.evalConfig`: at a successor-limit ordinal `L`, if
each cell of the three tapes satisfies a cofinal `true`-witness characterization on `[α₀, L)` for
some `α₀ < L`, then `M.evalConfig input L = ⟨.limit, 0, inLim, scrLim, outLim⟩`. -/
theorem evalConfig_isSuccLimit_of_bounds {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool)
    {L α₀ : Ordinal.{0}} (hL : Order.IsSuccLimit L) (hα₀ : α₀ < L)
    {inLim scrLim outLim : ℕ → Bool}
    (hin : ∀ p, inLim p = true ↔ ∀ β, α₀ ≤ β → β < L →
      ∃ γ, β ≤ γ ∧ γ < L ∧ (M.evalConfig input γ).inputTape p = true)
    (hscr : ∀ p, scrLim p = true ↔ ∀ β, α₀ ≤ β → β < L →
      ∃ γ, β ≤ γ ∧ γ < L ∧ (M.evalConfig input γ).scratchTape p = true)
    (hout : ∀ p, outLim p = true ↔ ∀ β, α₀ ≤ β → β < L →
      ∃ γ, β ≤ γ ∧ γ < L ∧ (M.evalConfig input γ).outputTape p = true) :
    M.evalConfig input L = ⟨.limit, 0, inLim, scrLim, outLim⟩ := by
  ext p
  · exact M.evalConfig_state_of_isSuccLimit input hL
  · exact M.evalConfig_head_of_isSuccLimit input hL
  · rw [M.evalConfig_inputTape_of_isSuccLimit input hL p]
    exact Bool.eq_iff_iff.mpr ((bool_limsup_Iio_eq_true_iff_of_lt hL hα₀
      (fun γ ↦ (M.evalConfig input γ).inputTape p)).trans (hin p).symm)
  · rw [M.evalConfig_scratchTape_of_isSuccLimit input hL p]
    exact Bool.eq_iff_iff.mpr ((bool_limsup_Iio_eq_true_iff_of_lt hL hα₀
      (fun γ ↦ (M.evalConfig input γ).scratchTape p)).trans (hscr p).symm)
  · rw [M.evalConfig_outputTape_of_isSuccLimit input hL p]
    exact Bool.eq_iff_iff.mpr ((bool_limsup_Iio_eq_true_iff_of_lt hL hα₀
      (fun γ ↦ (M.evalConfig input γ).outputTape p)).trans (hout p).symm)
/-- Limit value of an eventually constant `inputTape` cell at a successor-limit ordinal `L`. -/
theorem evalConfig_inputTape_of_isSuccLimit_of_eventually_eq {n : ℕ} (M : ITTM3 n)
    (input : ℕ → Bool) {L : Ordinal.{0}} (hL : Order.IsSuccLimit L) (p : ℕ) {v : Bool}
    (hev : ∃ α₀ < L, ∀ β, α₀ ≤ β → β < L → (M.evalConfig input β).inputTape p = v) :
    (M.evalConfig input L).inputTape p = v :=
  (M.evalConfig_inputTape_of_isSuccLimit input hL p).trans
    (bool_limsup_Iio_of_eventually_eq hL (fun γ ↦ (M.evalConfig input γ).inputTape p) hev)
/-- Limit value of an eventually constant `scratchTape` cell at a successor-limit ordinal `L`. -/
theorem evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq {n : ℕ} (M : ITTM3 n)
    (input : ℕ → Bool) {L : Ordinal.{0}} (hL : Order.IsSuccLimit L) (p : ℕ) {v : Bool}
    (hev : ∃ α₀ < L, ∀ β, α₀ ≤ β → β < L → (M.evalConfig input β).scratchTape p = v) :
    (M.evalConfig input L).scratchTape p = v :=
  (M.evalConfig_scratchTape_of_isSuccLimit input hL p).trans
    (bool_limsup_Iio_of_eventually_eq hL (fun γ ↦ (M.evalConfig input γ).scratchTape p) hev)
/-- Limit value of an eventually constant `outputTape` cell at a successor-limit ordinal `L`. -/
theorem evalConfig_outputTape_of_isSuccLimit_of_eventually_eq {n : ℕ} (M : ITTM3 n)
    (input : ℕ → Bool) {L : Ordinal.{0}} (hL : Order.IsSuccLimit L) (p : ℕ) {v : Bool}
    (hev : ∃ α₀ < L, ∀ β, α₀ ≤ β → β < L → (M.evalConfig input β).outputTape p = v) :
    (M.evalConfig input L).outputTape p = v :=
  (M.evalConfig_outputTape_of_isSuccLimit input hL p).trans
    (bool_limsup_Iio_of_eventually_eq hL (fun γ ↦ (M.evalConfig input γ).outputTape p) hev)
/-- At a successor-limit ordinal `L`, if every cell of all three tapes eventually stabilizes before
`L`, then `M.evalConfig input L = ⟨.limit, 0, inLim, scrLim, outLim⟩`. -/
theorem evalConfig_isSuccLimit_of_eventually_eq {n : ℕ} (M : ITTM3 n) (input : ℕ → Bool)
    {L : Ordinal.{0}} (hL : Order.IsSuccLimit L) {inLim scrLim outLim : ℕ → Bool}
    (hin : ∀ p, ∃ α₀ < L, ∀ β, α₀ ≤ β → β < L → (M.evalConfig input β).inputTape p = inLim p)
    (hscr : ∀ p, ∃ α₀ < L, ∀ β, α₀ ≤ β → β < L → (M.evalConfig input β).scratchTape p = scrLim p)
    (hout : ∀ p, ∃ α₀ < L, ∀ β, α₀ ≤ β → β < L → (M.evalConfig input β).outputTape p = outLim p) :
    M.evalConfig input L = ⟨.limit, 0, inLim, scrLim, outLim⟩ :=
  ITTM3Config.ext (M.evalConfig_state_of_isSuccLimit input hL)
    (M.evalConfig_head_of_isSuccLimit input hL)
    (funext fun p ↦ M.evalConfig_inputTape_of_isSuccLimit_of_eventually_eq input hL p (hin p))
    (funext fun p ↦ M.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq input hL p (hscr p))
    (funext fun p ↦ M.evalConfig_outputTape_of_isSuccLimit_of_eventually_eq input hL p (hout p))
end ITTM3
end LimitOrdinalHelpers

section TCMDefinitions
/-- Instruction set of a Tape-Counter Machine with `N` interleaved binary tracks, `f` global
Boolean flags, and control state space `Q`. -/
inductive TCMInstr (N f : ℕ) (Q : Type) : Type
  /-- Destructively unpack unary track `r` onto `outputTape` and halt. -/
  | halt (r : Fin N)
  /-- Increment unary track `r` by appending `true` at its first `false` cell. -/
  | inc (r : Fin N) (next : Q)
  /-- Branch to `qZero` if `tracks r 0 = false`, else decrement track `r` and jump to `qPos`. -/
  | dec (r : Fin N) (qPos qZero : Q)
  /-- Scan track `r` to its first `false` index `i`, read `tracks t i`, and branch. -/
  | readBit (t r : Fin N) (qTrue qFalse : Q)
  /-- Scan track `r` to its first `false` index `i`, write `v` to `tracks t i`, and jump. -/
  | writeBit (t r : Fin N) (v : Bool) (next : Q)
  /-- Read global flag `j` and branch to `qTrue` or `qFalse`. -/
  | readFlag (j : Fin f) (qTrue qFalse : Q)
  /-- Set global flag `j` to `v` and jump to `next`. -/
  | setFlag (j : Fin f) (v : Bool) (next : Q)
  /-- Transiently set global flag `j` to `true`, immediately reset to `false`, and jump. -/
  | flashFlag (j : Fin f) (next : Q)
  /-- Sweep rightward indefinitely clearing tracks with `mask t = true` until `δ + ω`. -/
  | sweepClear (mask : Fin N → Bool)
/-- Canonical `Inhabited` instance on `TCMInstr N f Q`, defaulting to a no-op `sweepClear`. -/
instance TCMInstr.instInhabited {N f : ℕ} {Q : Type} : Inhabited (TCMInstr N f Q) :=
  ⟨.sweepClear (fun _ ↦ false)⟩
/-- Whenever `N > 0`, `TCMInstr N f Q` is nontrivial, witnessed by constant `sweepClear` masks. -/
theorem TCMInstr.nontrivial (N f : ℕ) [NeZero N] (Q : Type) : Nontrivial (TCMInstr N f Q) :=
  ⟨⟨.sweepClear (fun _ ↦ false), .sweepClear (fun _ ↦ true), fun h ↦ by
    injection h with hm; exact Bool.false_ne_true (congrFun hm (0 : Fin N))⟩⟩
/-- A Tape-Counter Machine with `N` interleaved binary tracks, `f` global Boolean flags, and control
state space `Q`, specified by `init`, `prog`, and limit-ordinal dispatcher `limDispatch`. -/
@[ext] structure TCMMachine (N f : ℕ) (Q : Type) where
  /-- Initial control state entered after unary input startup completes. -/
  init : Q
  /-- Instruction executed when control is ready in state `q`. -/
  prog : Q → TCMInstr N f Q
  /-- Control state dispatched at limit ordinals from the collected global flags. -/
  limDispatch : (Fin f → Bool) → Q
/-- Canonical `Inhabited` instance on `TCMMachine N f Q` when `Q` is inhabited. -/
instance TCMMachine.instInhabited {N f : ℕ} {Q : Type} [Inhabited Q] :
    Inhabited (TCMMachine N f Q) :=
  ⟨⟨default, fun _ ↦ .sweepClear (fun _ ↦ false), fun _ ↦ default⟩⟩
/-- Whenever `Q` is nontrivial, `TCMMachine N f Q` is nontrivial. -/
theorem TCMMachine.nontrivial (N f : ℕ) {Q : Type} [Nontrivial Q] :
    Nontrivial (TCMMachine N f Q) := by
  obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne Q
  exact ⟨⟨⟨q₁, fun _ ↦ .sweepClear (fun _ ↦ false), fun _ ↦ q₁⟩,
    ⟨q₂, fun _ ↦ .sweepClear (fun _ ↦ false), fun _ ↦ q₂⟩, fun h ↦ hne (congrArg init h)⟩⟩
end TCMDefinitions

section MicroStatesAndCompiler
/-- Control targets entered at head position $0$ immediately after rewinding to `tcmWallTape`. -/
inductive TCMRewindTarget (N : ℕ) (Q : Type) : Type
  | ready : Q → TCMRewindTarget N Q | doHalt
  | haltAppend : Fin N → TCMRewindTarget N Q | haltLoop : Fin N → TCMRewindTarget N Q
/-- Finite enumeration of `TCMRewindTarget N Q`. -/
noncomputable instance TCMRewindTarget.instFintype {N : ℕ} {Q : Type} [Fintype Q] :
    Fintype (TCMRewindTarget N Q) :=
  let g : TCMRewindTarget N Q → (Q ⊕ Unit) ⊕ (Fin N ⊕ Fin N)
    | .ready q => .inl (.inl q) | .doHalt => .inl (.inr ())
    | .haltAppend r => .inr (.inl r) | .haltLoop r => .inr (.inr r)
  @Fintype.ofFinite _ (Finite.of_injective g (by intro a b h; cases a <;> cases b <;> simp_all [g]))
/-- Atomic actions executed at the current head cell after a fixed horizontal walk. -/
inductive TCMWalkTarget (N : ℕ) (Q : Type) : Type
  | bootScanInc | scanInc (q : Q) | checkDec (qP qZ : Q) | scanDec (qP : Q)
  | scanRead (r t : Fin N) (qT qF : Q) | scanWrite (r t : Fin N) (v : Bool) (q : Q)
  | branchScr (qT qF : Q) | writeScr (v : Bool) (q : Q) | flashSet (q : Q)
  | sweepStep (q : Q) (t : Fin N)
  | haltCheck (r : Fin N) | haltScan (r : Fin N) | haltErase (r : Fin N)
/-- Finite enumeration of `TCMWalkTarget N Q`. -/
noncomputable instance TCMWalkTarget.instFintype {N : ℕ} {Q : Type} [Fintype Q] :
    Fintype (TCMWalkTarget N Q) :=
  let g : TCMWalkTarget N Q →
      ((Unit ⊕ Q) ⊕ ((Q × Q) ⊕ Q)) ⊕
      ((((Fin N × Fin N) × (Q × Q)) ⊕ ((Fin N × Fin N) × (Bool × Q))) ⊕
        (((Q × Q) ⊕ (Bool × Q)) ⊕ ((Q ⊕ (Q × Fin N)) ⊕ (Fin N ⊕ Fin N ⊕ Fin N))))
    | .bootScanInc => .inl (.inl (.inl ())) | .scanInc q => .inl (.inl (.inr q))
    | .checkDec q₁ q₂ => .inl (.inr (.inl (q₁, q₂))) | .scanDec q => .inl (.inr (.inr q))
    | .scanRead r t q₁ q₂ => .inr (.inl (.inl ((r, t), (q₁, q₂))))
    | .scanWrite r t v q => .inr (.inl (.inr ((r, t), (v, q))))
    | .branchScr q₁ q₂ => .inr (.inr (.inl (.inl (q₁, q₂))))
    | .writeScr v q => .inr (.inr (.inl (.inr (v, q))))
    | .flashSet q => .inr (.inr (.inr (.inl (.inl q))))
    | .sweepStep q t => .inr (.inr (.inr (.inl (.inr (q, t)))))
    | .haltCheck r => .inr (.inr (.inr (.inr (.inl r))))
    | .haltScan r => .inr (.inr (.inr (.inr (.inr (.inl r)))))
    | .haltErase r => .inr (.inr (.inr (.inr (.inr (.inr r)))))
  @Fintype.ofFinite _ (Finite.of_injective g (by intro a b h; cases a <;> cases b <;> simp_all [g]))
/-- Internal finite control micro-states of the compiled $3$-tape ITTM simulating
`TCMMachine N f Q`. -/
inductive TCMMicroState (N f : ℕ) (Q : Type) : Type
  | bootCheck0 | bootLoopHead | bootCheck1 | bootScanInput | bootEraseInput | bootFinish
  | bootRewind (afterInc : Bool)
  | at0 (tgt : TCMRewindTarget N Q) | rewind (tgt : TCMRewindTarget N Q)
  | act (tgt : TCMWalkTarget N Q)
  | walkR (rem : Fin (f + N)) (tgt : TCMWalkTarget N Q)
  | walkL (rem : Fin N) (tgt : TCMWalkTarget N Q)
  | limCollect (j : Fin f) (acc : Fin f → Bool)
/-- Finite enumeration of `TCMMicroState N f Q`. -/
noncomputable instance TCMMicroState.instFintype {N f : ℕ} {Q : Type} [Fintype Q] :
    Fintype (TCMMicroState N f Q) :=
  let g : TCMMicroState N f Q →
      ((Fin 6 ⊕ Bool) ⊕ (TCMRewindTarget N Q ⊕ TCMRewindTarget N Q)) ⊕
      ((TCMWalkTarget N Q ⊕ (Fin (f + N) × TCMWalkTarget N Q)) ⊕
        ((Fin N × TCMWalkTarget N Q) ⊕ (Fin f × (Fin f → Bool))))
    | .bootCheck0 => .inl (.inl (.inl 0)) | .bootLoopHead => .inl (.inl (.inl 1))
    | .bootCheck1 => .inl (.inl (.inl 2)) | .bootScanInput => .inl (.inl (.inl 3))
    | .bootEraseInput => .inl (.inl (.inl 4)) | .bootFinish => .inl (.inl (.inl 5))
    | .bootRewind b => .inl (.inl (.inr b)) | .at0 tgt => .inl (.inr (.inl tgt))
    | .rewind tgt => .inl (.inr (.inr tgt)) | .act tgt => .inr (.inl (.inl tgt))
    | .walkR k tgt => .inr (.inl (.inr (k, tgt))) | .walkL k tgt => .inr (.inr (.inl (k, tgt)))
    | .limCollect j acc => .inr (.inr (.inr (j, acc)))
  @Fintype.ofFinite _ (Finite.of_injective g (by intro a b h; cases a <;> cases b <;> simp_all [g]))

/-- Number of working micro-states in the compiled $3$-tape ITTM for `TCMMachine N f Q`. -/
noncomputable def tcmStateCount (N f : ℕ) (Q : Type) [Fintype Q] : ℕ :=
  Fintype.card (TCMMicroState N f Q)
lemma tcmStateCount_def (N f : ℕ) (Q : Type) [Fintype Q] :
    tcmStateCount N f Q = Fintype.card (TCMMicroState N f Q) := rfl
/-- Canonical equivalence enumerating `TCMMicroState N f Q` by `Fin (tcmStateCount N f Q)`. -/
noncomputable def tcmMicroEquiv (N f : ℕ) (Q : Type) [Fintype Q] :
    TCMMicroState N f Q ≃ Fin (tcmStateCount N f Q) := Fintype.equivFin (TCMMicroState N f Q)
lemma tcmMicroEquiv_def (N f : ℕ) (Q : Type) [Fintype Q] :
    tcmMicroEquiv N f Q = Fintype.equivFin (TCMMicroState N f Q) := rfl

section WorkAndReadyState
variable {N f : ℕ} {Q : Type} [Fintype Q]
/-- Embeds a micro-state `s : TCMMicroState N f Q` as a working `ITTMState`. -/
noncomputable def tcmWork (s : TCMMicroState N f Q) : ITTMState (tcmStateCount N f Q) :=
  .work (tcmMicroEquiv N f Q s)
lemma tcmWork_def (s : TCMMicroState N f Q) : tcmWork s = .work (tcmMicroEquiv N f Q s) := rfl
@[simp] lemma tcmWork_ne_halt (s : TCMMicroState N f Q) : tcmWork s ≠ .halt := by
  rw [tcmWork_def]; nofun
@[simp] lemma tcmWork_ne_limit (s : TCMMicroState N f Q) : tcmWork s ≠ .limit := by
  rw [tcmWork_def]; nofun
/-- `tcmWork` is injective on `TCMMicroState N f Q`. -/
theorem tcmWork_injective : Function.Injective (tcmWork (N := N) (f := f) (Q := Q)) :=
  fun _ _ h ↦ by
    simp only [tcmWork_def, ITTMState.work.injEq] at h; exact (tcmMicroEquiv N f Q).injective h
@[simp] lemma tcmWork_inj {s₁ s₂ : TCMMicroState N f Q} :
    tcmWork s₁ = tcmWork s₂ ↔ s₁ = s₂ := tcmWork_injective.eq_iff
/-- Working `ITTMState` corresponding to the ready control state `q : Q`. -/
noncomputable def tcmReadyState (q : Q) : ITTMState (tcmStateCount N f Q) :=
  tcmWork (N := N) (f := f) (.at0 (.ready q))
lemma tcmReadyState_def (q : Q) :
    tcmReadyState (N := N) (f := f) q = tcmWork (N := N) (f := f) (.at0 (.ready q)) := rfl
@[simp] lemma tcmReadyState_ne_halt (q : Q) : tcmReadyState (N := N) (f := f) q ≠ .halt :=
  tcmWork_ne_halt _
/-- `tcmReadyState` is injective on `Q`. -/
theorem tcmReadyState_injective : Function.Injective (tcmReadyState (N := N) (f := f) (Q := Q)) :=
  fun _ _ h ↦ by have h' := tcmWork_injective h; cases h'; rfl
@[simp] lemma tcmReadyState_inj {q₁ q₂ : Q} :
    tcmReadyState (N := N) (f := f) q₁ = tcmReadyState (N := N) (f := f) q₂ ↔ q₁ = q₂ :=
  tcmReadyState_injective.eq_iff
end WorkAndReadyState

/-- Cyclic successor track modulo `N`. -/
def tcmNextTrack {N : ℕ} [NeZero N] (t : Fin N) : Fin N :=
  if h : t.val + 1 < N then ⟨t.val + 1, h⟩ else ⟨0, NeZero.pos N⟩
lemma tcmNextTrack_def {N : ℕ} [NeZero N] (t : Fin N) :
    tcmNextTrack t = if h : t.val + 1 < N then ⟨t.val + 1, h⟩ else ⟨0, NeZero.pos N⟩ := rfl
private lemma tcmNextTrack_mod {N : ℕ} [NeZero N] (m : ℕ) :
    tcmNextTrack (⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩ : Fin N) =
      ⟨(m + 1) % N, Nat.mod_lt (m + 1) (NeZero.pos N)⟩ := by
  rw [tcmNextTrack_def]; have hN : 0 < N := NeZero.pos N; have hlt : m % N < N := Nat.mod_lt m hN
  split_ifs with h
  · dsimp at h; ext; dsimp
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega), Nat.mod_eq_of_lt h]
  · dsimp at h; ext; dsimp; rcases eq_or_ne N 1 with rfl | hne
    · exact (Nat.mod_one (m + 1)).symm
    · rw [Nat.add_mod, show m % N = N - 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < N),
        show N - 1 + 1 = N by omega, Nat.mod_self]
/-- Micro-state initiating a rightward walk of length `m ≤ f + N` ending in `act tgt`. -/
def tcmGotoWalkR {N f : ℕ} {Q : Type} (m : ℕ) (hm : m ≤ f + N)
    (tgt : TCMWalkTarget N Q) : TCMMicroState N f Q :=
  match m with | 0 => .act tgt | k + 1 => .walkR ⟨k, by omega⟩ tgt
/-- Zero-step rightward walk lands immediately in `act tgt`. -/
@[simp, grind =] lemma tcmGotoWalkR_zero {N f : ℕ} {Q : Type} (hm : 0 ≤ f + N)
    (tgt : TCMWalkTarget N Q) : tcmGotoWalkR 0 hm tgt = .act tgt := rfl
/-- Positive-step rightward walk enters `walkR`. -/
@[simp, grind =] lemma tcmGotoWalkR_succ {N f : ℕ} {Q : Type} (k : ℕ) (hm : k + 1 ≤ f + N)
    (tgt : TCMWalkTarget N Q) :
    tcmGotoWalkR (k + 1) hm tgt = .walkR ⟨k, by omega⟩ tgt := rfl
/-- Micro-state initiating a leftward walk of length `m ≤ N` ending in `act tgt`. -/
def tcmGotoWalkL {N f : ℕ} {Q : Type} (m : ℕ) (hm : m ≤ N)
    (tgt : TCMWalkTarget N Q) : TCMMicroState N f Q :=
  match m with | 0 => .act tgt | k + 1 => .walkL ⟨k, by omega⟩ tgt
/-- Micro-state transition function of `TCMMachine.toITTM3` (`none` encodes `ITTMActiveState.limit`
on input and `ITTMState.halt` on output). -/
def tcmMicroTrans {N f : ℕ} [NeZero N] {Q : Type} (M : TCMMachine N f Q)
    (s : Option (TCMMicroState N f Q)) (bIn bScr bOut : Bool) :
    Option (TCMMicroState N f Q) × (Bool × Bool × Bool) × HeadDir :=
  have hN : 0 < N := NeZero.pos N
  let stay (s' : TCMMicroState N f Q) := (some s', (bIn, bScr, bOut), HeadDir.stay)
  let goR (s' : TCMMicroState N f Q) := (some s', (bIn, bScr, bOut), HeadDir.right)
  let goL (s' : TCMMicroState N f Q) := (some s', (bIn, bScr, bOut), HeadDir.left)
  match s with
  | none => if hf : 0 < f then goR (.limCollect ⟨0, hf⟩ (fun _ ↦ false))
    else stay (.at0 (.ready (M.limDispatch (fun _ ↦ false))))
  | some .bootCheck0 =>
    if bIn then (some (tcmGotoWalkR (f + 1) (by omega) .bootScanInc), (true, bScr, true), .stay)
    else (some (.at0 (.ready M.init)), (true, bScr, bOut), .stay)
  | some .bootLoopHead => goR .bootCheck1
  | some .bootCheck1 => if bIn then goR .bootScanInput else goL .bootFinish
  | some .bootScanInput => if bIn then goR .bootScanInput else goL .bootEraseInput
  | some .bootEraseInput => (some (.bootRewind false), (false, bScr, bOut), .left)
  | some (.bootRewind afterInc) => if bOut then
      if afterInc then stay .bootLoopHead else stay (tcmGotoWalkR (f + 1) (by omega) .bootScanInc)
    else goL (.bootRewind afterInc)
  | some .bootFinish => (some (.at0 (.ready M.init)), (bIn, bScr, false), .stay)
  | some (.at0 .doHalt) => (none, (bIn, bScr, bOut), .stay)
  | some (.at0 (.haltLoop r)) => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.haltCheck r))
  | some (.at0 (.haltAppend r)) => if bOut then goR (.at0 (.haltAppend r))
    else (some (.rewind (.haltLoop r)), (bIn, bScr, true), .stay)
  | some (.at0 (.ready q)) => match M.prog q with
    | .halt r => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.haltCheck r))
    | .inc r next => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.scanInc next))
    | .dec r qP qZ => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.checkDec qP qZ))
    | .readBit t r qT qF => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.scanRead r t qT qF))
    | .writeBit t r v q' => stay (tcmGotoWalkR (f + 1 + r.val) (by omega) (.scanWrite r t v q'))
    | .readFlag j qT qF => stay (tcmGotoWalkR (1 + j.val) (by omega) (.branchScr qT qF))
    | .setFlag j v q' => stay (tcmGotoWalkR (1 + j.val) (by omega) (.writeScr v q'))
    | .flashFlag j q' => stay (tcmGotoWalkR (1 + j.val) (by omega) (.flashSet q'))
    | .sweepClear _ => stay (tcmGotoWalkR (f + 1) (by omega) (.sweepStep q ⟨0, hN⟩))
  | some (.rewind tgt) => if bIn then stay (.at0 tgt) else goL (.rewind tgt)
  | some (.walkR rem tgt) =>
    if h : rem.val = 0 then goR (.act tgt) else goR (.walkR ⟨rem.val - 1, by omega⟩ tgt)
  | some (.walkL rem tgt) =>
    if h : rem.val = 0 then goL (.act tgt) else goL (.walkL ⟨rem.val - 1, by omega⟩ tgt)
  | some (.act .bootScanInc) => if bScr then stay (tcmGotoWalkR N (by omega) .bootScanInc)
    else (some (.bootRewind true), (bIn, true, bOut), .stay)
  | some (.act (.scanInc next)) => if bScr then stay (tcmGotoWalkR N (by omega) (.scanInc next))
    else (some (.rewind (.ready next)), (bIn, true, bOut), .stay)
  | some (.act (.checkDec qP qZ)) =>
    if bScr then stay (tcmGotoWalkR N (by omega) (.scanDec qP)) else stay (.rewind (.ready qZ))
  | some (.act (.scanDec qP)) => if bScr then stay (tcmGotoWalkR N (by omega) (.scanDec qP))
    else stay (tcmGotoWalkL N (by omega) (.writeScr false qP))
  | some (.act (.scanRead r t qT qF)) =>
    if bScr then stay (tcmGotoWalkR N (by omega) (.scanRead r t qT qF))
    else if hrt : r.val ≤ t.val then
      stay (tcmGotoWalkR (t.val - r.val) (by omega) (.branchScr qT qF))
    else stay (tcmGotoWalkL (r.val - t.val) (by omega) (.branchScr qT qF))
  | some (.act (.scanWrite r t v next)) =>
    if bScr then stay (tcmGotoWalkR N (by omega) (.scanWrite r t v next))
    else if hrt : r.val ≤ t.val then
      stay (tcmGotoWalkR (t.val - r.val) (by omega) (.writeScr v next))
    else stay (tcmGotoWalkL (r.val - t.val) (by omega) (.writeScr v next))
  | some (.act (.branchScr qT qF)) => stay (.rewind (.ready (if bScr then qT else qF)))
  | some (.act (.writeScr v next)) => (some (.rewind (.ready next)), (bIn, v, bOut), .stay)
  | some (.act (.flashSet next)) => (some (.act (.writeScr false next)), (bIn, true, bOut), .stay)
  | some (.act (.sweepStep q t)) =>
    let cl := match M.prog q with | .sweepClear mask => mask t | _ => false
    (some (.act (.sweepStep q (tcmNextTrack t))), (bIn, if cl then false else bScr, bOut), .right)
  | some (.act (.haltCheck r)) =>
    if bScr then stay (tcmGotoWalkR N (by omega) (.haltScan r)) else stay (.rewind .doHalt)
  | some (.act (.haltScan r)) => if bScr then stay (tcmGotoWalkR N (by omega) (.haltScan r))
    else stay (tcmGotoWalkL N (by omega) (.haltErase r))
  | some (.act (.haltErase r)) => (some (.rewind (.haltAppend r)), (bIn, false, bOut), .stay)
  | some (.limCollect j acc) => let acc' := Function.update acc j bScr
    if hj : j.val + 1 < f then goR (.limCollect ⟨j.val + 1, hj⟩ acc')
    else stay (.rewind (.ready (M.limDispatch acc')))
/-- Evaluation of `tcmMicroTrans` on a rightward walking micro-state. -/
@[simp, grind =] lemma tcmMicroTrans_walkR {N f : ℕ} [NeZero N] {Q : Type} (M : TCMMachine N f Q)
    (rem : Fin (f + N)) (tgt : TCMWalkTarget N Q) (bIn bScr bOut : Bool) :
    tcmMicroTrans M (some (.walkR rem tgt)) bIn bScr bOut =
      if rem.val = 0 then (some (.act tgt), (bIn, bScr, bOut), .right)
      else (some (.walkR ⟨rem.val - 1, by omega⟩ tgt), (bIn, bScr, bOut), .right) := rfl
/-- Evaluation of `tcmMicroTrans` when dispatching `TCMInstr.sweepClear` from `ready q`. -/
lemma tcmMicroTrans_ready_sweepClear {N f : ℕ} [NeZero N] {Q : Type} (M : TCMMachine N f Q)
    {q : Q} {mask : Fin N → Bool} (hprog : M.prog q = .sweepClear mask) (bIn bScr bOut : Bool) :
    tcmMicroTrans M (some (.at0 (.ready q))) bIn bScr bOut =
      (some (tcmGotoWalkR (f + 1) (Nat.add_le_add_left (NeZero.pos N) f)
        (.sweepStep q ⟨0, NeZero.pos N⟩)), (bIn, bScr, bOut), .stay) := by
  simp [tcmMicroTrans, hprog]
/-- Evaluation of `tcmMicroTrans` during a `sweepStep` of `TCMInstr.sweepClear`. -/
lemma tcmMicroTrans_sweepStep_sweepClear {N f : ℕ} [NeZero N] {Q : Type} (M : TCMMachine N f Q)
    {q : Q} {mask : Fin N → Bool} (hprog : M.prog q = .sweepClear mask) (t : Fin N)
    (bIn bScr bOut : Bool) :
    tcmMicroTrans M (some (.act (.sweepStep q t))) bIn bScr bOut =
      (some (.act (.sweepStep q (tcmNextTrack t))),
        (bIn, if mask t then false else bScr, bOut), .right) := by
  simp [tcmMicroTrans, hprog]

namespace TCMMachine
/-- Converts an optional next micro-state into an `ITTMState (tcmStateCount N f Q)`. -/
noncomputable def liftNextState {N f : ℕ} {Q : Type} [Fintype Q] :
    Option (TCMMicroState N f Q) → ITTMState (tcmStateCount N f Q)
  | none => .halt | some s => tcmWork s
/-- `liftNextState` sends `none` to `ITTMState.halt`. -/
@[simp, grind =] lemma liftNextState_none {N f : ℕ} {Q : Type} [Fintype Q] :
    liftNextState (N := N) (f := f) (Q := Q) none = .halt := rfl
/-- `liftNextState` sends `some s` to `tcmWork s`. -/
@[simp, grind =] lemma liftNextState_some {N f : ℕ} {Q : Type} [Fintype Q]
    (s : TCMMicroState N f Q) : liftNextState (some s) = tcmWork s := rfl
section CompilerDefs
variable {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
/-- Verified compiler mapping `TCMMachine N f Q` to `ITTM3 (tcmStateCount N f Q)`. -/
noncomputable def toITTM3 (M : TCMMachine N f Q) : ITTM3 (tcmStateCount N f Q) where
  initState := tcmWork (N := N) (f := f) .bootCheck0
  trans q bIn bScr bOut :=
    let res := match q with
      | .limit => tcmMicroTrans M none bIn bScr bOut
      | .work i => tcmMicroTrans M (some ((tcmMicroEquiv N f Q).symm i)) bIn bScr bOut
    (liftNextState res.1, res.2.1, res.2.2)
lemma toITTM3_def (M : TCMMachine N f Q) :
    M.toITTM3 = { initState := tcmWork (N := N) (f := f) .bootCheck0, trans := fun q bIn bScr bOut ↦
      let res := match q with
        | .limit => tcmMicroTrans M none bIn bScr bOut
        | .work i => tcmMicroTrans M (some ((tcmMicroEquiv N f Q).symm i)) bIn bScr bOut
      (liftNextState res.1, res.2.1, res.2.2) } := rfl
@[simp, grind =] lemma toITTM3_initState (M : TCMMachine N f Q) :
    M.toITTM3.initState = tcmWork (N := N) (f := f) .bootCheck0 := rfl
/-- Matching predicate asserting that at stage `α`, `M.toITTM3` on `input` is at head $0$, in
ready state `tcmReadyState q`, with `inputTape = tcmWallTape`,
`scratchTape = tcmEncodedTape tracks flags`, and `outputTape = unaryTape 0`. -/
def Matches (M : TCMMachine N f Q) (input : ℕ → Bool) (α : Ordinal.{0})
    (q : Q) (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) : Prop :=
  M.toITTM3.evalConfig input α =
    ⟨tcmReadyState (N := N) (f := f) q, 0, tcmWallTape, tcmEncodedTape tracks flags, unaryTape 0⟩
lemma matches_def (M : TCMMachine N f Q) (input : ℕ → Bool) (α : Ordinal.{0})
    (q : Q) (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) :
    M.Matches input α q tracks flags = (M.toITTM3.evalConfig input α =
      ⟨tcmReadyState (N := N) (f := f) q, 0, tcmWallTape,
        tcmEncodedTape tracks flags, unaryTape 0⟩) := rfl
/-- Componentwise characterization of `TCMMachine.Matches`. -/
lemma matches_iff (M : TCMMachine N f Q) (input : ℕ → Bool) (α : Ordinal.{0})
    (q : Q) (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) :
    M.Matches input α q tracks flags ↔
      (M.toITTM3.evalConfig input α).state = tcmReadyState (N := N) (f := f) q ∧
      (M.toITTM3.evalConfig input α).head = 0 ∧
      (M.toITTM3.evalConfig input α).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input α).scratchTape = tcmEncodedTape tracks flags ∧
      (M.toITTM3.evalConfig input α).outputTape = unaryTape 0 :=
  ⟨fun h ↦ by rw [matches_def] at h; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ITTM3Config.ext h1 h2 h3 h4 h5⟩
section MatchesAPI
variable {M : TCMMachine N f Q} {input : ℕ → Bool} {α : Ordinal.{0}} {q : Q}
  {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
lemma Matches.state_eq (h : M.Matches input α q tracks flags) :
    (M.toITTM3.evalConfig input α).state = tcmReadyState (N := N) (f := f) q :=
  congrArg ITTM3Config.state h
lemma Matches.head_eq (h : M.Matches input α q tracks flags) :
    (M.toITTM3.evalConfig input α).head = 0 := congrArg ITTM3Config.head h
lemma Matches.inputTape_eq (h : M.Matches input α q tracks flags) :
    (M.toITTM3.evalConfig input α).inputTape = tcmWallTape := congrArg ITTM3Config.inputTape h
lemma Matches.scratchTape_eq (h : M.Matches input α q tracks flags) :
    (M.toITTM3.evalConfig input α).scratchTape = tcmEncodedTape tracks flags :=
  congrArg ITTM3Config.scratchTape h
lemma Matches.outputTape_eq (h : M.Matches input α q tracks flags) :
    (M.toITTM3.evalConfig input α).outputTape = unaryTape 0 := congrArg ITTM3Config.outputTape h
lemma Matches.state_ne_halt (h : M.Matches input α q tracks flags) :
    (M.toITTM3.evalConfig input α).state ≠ .halt := by
  rw [h.state_eq]; exact tcmReadyState_ne_halt q
end MatchesAPI
end CompilerDefs
end TCMMachine
end MicroStatesAndCompiler

section LocomotionPrimitives
private abbrev TCMCfg (N f : ℕ) (Q : Type) [Fintype Q] :=
  ITTM3Config (ITTMState (tcmStateCount N f Q))

section PurePreds
variable {N f : ℕ} {Q : Type} [Fintype Q]
private abbrev ConstTapes (inT scrT outT : ℕ → Bool) (c : TCMCfg N f Q) : Prop :=
  c.state ≠ .halt ∧ c.inputTape = inT ∧ c.scratchTape = scrT ∧ c.outputTape = outT
private abbrev LocalInv (scr : ℕ → Bool) (cell : ℕ) (c : TCMCfg N f Q) : Prop :=
  c.state ≠ .halt ∧ c.inputTape = tcmWallTape ∧ c.outputTape = unaryTape 0 ∧
  ∀ p ≠ cell, c.scratchTape p = scr p
private abbrev LocalValInv (scr : ℕ → Bool) (cell : ℕ) (oldV newV : Bool)
    (c : TCMCfg N f Q) : Prop :=
  c.state ≠ .halt ∧ c.inputTape = tcmWallTape ∧ c.outputTape = unaryTape 0 ∧
  (c.scratchTape cell = oldV ∨ c.scratchTape cell = newV) ∧ ∀ p ≠ cell, c.scratchTape p = scr p
private lemma to_local {scr : ℕ → Bool} {cell : ℕ} {c : TCMCfg N f Q}
    (h : ConstTapes tcmWallTape scr (unaryTape 0) c) : LocalInv scr cell c :=
  ⟨h.1, h.2.1, h.2.2.2, fun _ _ ↦ by rw [h.2.2.1]⟩
private lemma upd_to_local {scr : ℕ → Bool} {cell : ℕ} {b : Bool} {c : TCMCfg N f Q}
    (h : ConstTapes tcmWallTape (Function.update scr cell b) (unaryTape 0) c) :
    LocalInv scr cell c :=
  ⟨h.1, h.2.1, h.2.2.2, fun _ hp ↦ by rw [h.2.2.1, Function.update_of_ne hp]⟩
private lemma to_localVal {scr : ℕ → Bool} {cell : ℕ} {oldV newV : Bool} (ho : scr cell = oldV)
    {c : TCMCfg N f Q} (h : ConstTapes tcmWallTape scr (unaryTape 0) c) :
    LocalValInv scr cell oldV newV c :=
  ⟨h.1, h.2.1, h.2.2.2, Or.inl (by rw [h.2.2.1, ho]), fun _ _ ↦ by rw [h.2.2.1]⟩
private lemma upd_to_localVal {scr : ℕ → Bool} {cell : ℕ} {oldV newV : Bool} {c : TCMCfg N f Q}
    (h : ConstTapes tcmWallTape (Function.update scr cell newV) (unaryTape 0) c) :
    LocalValInv scr cell oldV newV c :=
  ⟨h.1, h.2.1, h.2.2.2, Or.inr (by rw [h.2.2.1, Function.update_self]),
    fun _ hp ↦ by rw [h.2.2.1, Function.update_of_ne hp]⟩
end PurePreds

private lemma track_at_zero {N f : ℕ} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {r : Fin N} : tcmEncodedTape tracks flags (f + 1 + r.val) = tracks r 0 := by
  simpa [Nat.mul_zero, Nat.add_zero] using tcmEncodedTape_track tracks flags r 0
private lemma track_at_false {N f : ℕ} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    {r : Fin N} {v : ℕ} (hr : tracks r = unaryTape v) :
    tcmEncodedTape tracks flags (f + 1 + N * v + r.val) = false := by
  rw [tcmEncodedTape_track, hr, unaryTape_apply]; exact decide_eq_false (Nat.lt_irrefl v)
private lemma update_track_same {N f : ℕ} (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool)
    (r : Fin N) (u : ℕ → Bool) (i : ℕ) (b : Bool) :
    Function.update (tcmEncodedTape (Function.update tracks r u) flags)
      (f + 1 + N * i + r.val) b =
      tcmEncodedTape (Function.update tracks r (Function.update u i b)) flags := by
  rw [tcmEncodedTape_update_track, Function.update_self, Function.update_idem]

variable {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]

private def Runs (M : TCMMachine N f Q) (input : ℕ → Bool) (P : TCMCfg N f Q → Prop)
    (α : Ordinal.{0}) (k : ℕ) (c : TCMCfg N f Q) : Prop :=
  M.toITTM3.evalConfig input (α + (k : Ordinal.{0})) = c ∧
  ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) → P (M.toITTM3.evalConfig input β)
private def Reaches (M : TCMMachine N f Q) (input : ℕ → Bool) (P : TCMCfg N f Q → Prop)
    (α : Ordinal.{0}) (c : TCMCfg N f Q) : Prop := ∃ k : ℕ, Runs M input P α k c
private def ReachesPos (M : TCMMachine N f Q) (input : ℕ → Bool) (P : TCMCfg N f Q → Prop)
    (α : Ordinal.{0}) (c : TCMCfg N f Q) : Prop := ∃ k : ℕ, 0 < k ∧ Runs M input P α k c

private lemma runs_zero {M : TCMMachine N f Q} {input : ℕ → Bool} {P : TCMCfg N f Q → Prop}
    {α : Ordinal.{0}} {c : TCMCfg N f Q} (h : M.toITTM3.evalConfig input α = c) :
    Runs M input P α 0 c :=
  ⟨by simpa using h, fun _ hle hlt ↦ absurd (by simpa using hlt) (not_lt.mpr hle)⟩
private lemma runs_one {M : TCMMachine N f Q} {input : ℕ → Bool} {P : TCMCfg N f Q → Prop}
    {α : Ordinal.{0}} {c : TCMCfg N f Q} (hp : P (M.toITTM3.evalConfig input α))
    (h : M.toITTM3.evalConfig input (α + 1) = c) : Runs M input P α 1 c :=
  ⟨by simpa using h, fun _ hle hlt ↦ by
    rw [Nat.cast_one, Order.lt_add_one_iff] at hlt; rwa [le_antisymm hlt hle]⟩
private lemma Runs.mono {M : TCMMachine N f Q} {input : ℕ → Bool}
    {P₁ P₂ : TCMCfg N f Q → Prop} {α : Ordinal.{0}} {k : ℕ} {c : TCMCfg N f Q}
    (h : Runs M input P₁ α k c) (him : ∀ x, P₁ x → P₂ x) : Runs M input P₂ α k c :=
  ⟨h.1, fun β h₁ h₂ ↦ him _ (h.2 β h₁ h₂)⟩
private lemma Runs.trans {M : TCMMachine N f Q} {input : ℕ → Bool} {P : TCMCfg N f Q → Prop}
    {α : Ordinal.{0}} {k₁ k₂ : ℕ} {c₁ c₂ : TCMCfg N f Q}
    (h₁ : Runs M input P α k₁ c₁) (h₂ : Runs M input P (α + (k₁ : Ordinal.{0})) k₂ c₂) :
    Runs M input P α (k₁ + k₂) c₂ := by
  refine ⟨by rw [Nat.cast_add, ← add_assoc]; exact h₂.1, fun β hle hlt ↦ ?_⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · exact h₁.2 β hle hl
  · exact h₂.2 β hg hlt
private lemma ReachesPos.trans {M : TCMMachine N f Q} {input : ℕ → Bool}
    {P : TCMCfg N f Q → Prop} {α : Ordinal.{0}} {c₁ c₂ : TCMCfg N f Q}
    (h₁ : ReachesPos M input P α c₁)
    (h₂ : ∀ α', M.toITTM3.evalConfig input α' = c₁ → Reaches M input P α' c₂) :
    ReachesPos M input P α c₂ :=
  let ⟨k₁, _, hr₁⟩ := h₁; let ⟨k₂, hr₂⟩ := h₂ _ hr₁.1; ⟨k₁ + k₂, by omega, hr₁.trans hr₂⟩
private lemma ReachesPos.mono {M : TCMMachine N f Q} {input : ℕ → Bool}
    {P₁ P₂ : TCMCfg N f Q → Prop} {α : Ordinal.{0}} {c : TCMCfg N f Q}
    (h : ReachesPos M input P₁ α c) (him : ∀ x, P₁ x → P₂ x) : ReachesPos M input P₂ α c :=
  let ⟨k, hk, hr⟩ := h; ⟨k, hk, hr.mono him⟩

section StepHelpers
variable (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
  {s : TCMMicroState N f Q} {h : ℕ} {inT scrT outT : ℕ → Bool}
private lemma step_micro_work
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, h, inT, scrT, outT⟩) :
    M.toITTM3.evalConfig input (α + 1) =
      let res := tcmMicroTrans M (some s) (inT h) (scrT h) (outT h)
      ⟨TCMMachine.liftNextState res.1, res.2.2.move h, Function.update inT h res.2.1.1,
        Function.update scrT h res.2.1.2.1, Function.update outT h res.2.1.2.2⟩ := by
  rw [ITTM3.evalConfig_add_one, hc, tcmWork_def, ITTM3.step_work, TCMMachine.toITTM3_def]
  simp only [Equiv.symm_apply_apply]
private lemma step_const {h' : ℕ}
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, h, inT, scrT, outT⟩)
    (s' : TCMMicroState N f Q) (dir : HeadDir) (hm : dir.move h = h')
    (ht : tcmMicroTrans M (some s) (inT h) (scrT h) (outT h) =
      (some s', (inT h, scrT h, outT h), dir)) :
    Runs M input (ConstTapes inT scrT outT) α 1 ⟨tcmWork s', h', inT, scrT, outT⟩ := by
  refine runs_one (by rw [hc]; exact ⟨tcmWork_ne_halt s, rfl, rfl, rfl⟩) ?_
  rw [step_micro_work M input hc, ht]
  simp [TCMMachine.liftNextState, hm, Function.update_eq_self]
private lemma step_stay (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, h, inT, scrT, outT⟩)
    (s' : TCMMicroState N f Q) (ht : tcmMicroTrans M (some s) (inT h) (scrT h) (outT h) =
      (some s', (inT h, scrT h, outT h), .stay)) :
    Runs M input (ConstTapes inT scrT outT) α 1 ⟨tcmWork s', h, inT, scrT, outT⟩ :=
  step_const M input hc s' .stay (HeadDir.move_stay h) ht
private lemma step_right (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, h, inT, scrT, outT⟩)
    (s' : TCMMicroState N f Q) (ht : tcmMicroTrans M (some s) (inT h) (scrT h) (outT h) =
      (some s', (inT h, scrT h, outT h), .right)) :
    Runs M input (ConstTapes inT scrT outT) α 1 ⟨tcmWork s', h + 1, inT, scrT, outT⟩ :=
  step_const M input hc s' .right (HeadDir.move_right h) ht
private lemma step_left (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, h, inT, scrT, outT⟩)
    (s' : TCMMicroState N f Q) (ht : tcmMicroTrans M (some s) (inT h) (scrT h) (outT h) =
      (some s', (inT h, scrT h, outT h), .left)) :
    Runs M input (ConstTapes inT scrT outT) α 1 ⟨tcmWork s', h - 1, inT, scrT, outT⟩ :=
  step_const M input hc s' .left (HeadDir.move_left h) ht
private lemma step_scr (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, h, inT, scrT, outT⟩)
    (s' : TCMMicroState N f Q) (b : Bool)
    (ht : tcmMicroTrans M (some s) (inT h) (scrT h) (outT h) =
      (some s', (inT h, b, outT h), .stay)) :
    Runs M input (ConstTapes inT scrT outT) α 1
      ⟨tcmWork s', h, inT, Function.update scrT h b, outT⟩ := by
  refine runs_one (by rw [hc]; exact ⟨tcmWork_ne_halt s, rfl, rfl, rfl⟩) ?_
  rw [step_micro_work M input hc, ht]
  simp [TCMMachine.liftNextState, HeadDir.move_stay, Function.update_eq_self]
end StepHelpers

section RunHelpers
variable (M : TCMMachine N f Q) (input : ℕ → Bool)
private lemma step_limit_const {α : Ordinal.{0}} {h : ℕ} {inT scrT outT : ℕ → Bool}
    (hc : M.toITTM3.evalConfig input α = ⟨.limit, h, inT, scrT, outT⟩)
    (s' : TCMMicroState N f Q) (dir : HeadDir)
    (ht : tcmMicroTrans M none (inT h) (scrT h) (outT h) =
      (some s', (inT h, scrT h, outT h), dir)) :
    Runs M input (ConstTapes inT scrT outT) α 1 ⟨tcmWork s', dir.move h, inT, scrT, outT⟩ := by
  refine runs_one (by rw [hc]; exact ⟨by nofun, rfl, rfl, rfl⟩) ?_
  rw [ITTM3.evalConfig_add_one, hc, ITTM3.step_limit, TCMMachine.toITTM3_def]
  simp only [ht, TCMMachine.liftNextState, Function.update_eq_self]
private lemma walkWhile_run (s : TCMMicroState N f Q) {α : Ordinal.{0}} {p : ℕ} (d : ℕ)
    {inT scrT outT : ℕ → Bool}
    (ht : ∀ j < d, tcmMicroTrans M (some s) (inT (p + j)) (scrT (p + j)) (outT (p + j)) =
      (some s, (inT (p + j), scrT (p + j), outT (p + j)), .right))
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork s, p, inT, scrT, outT⟩) :
    Runs M input (ConstTapes inT scrT outT) α d ⟨tcmWork s, p + d, inT, scrT, outT⟩ := by
  induction d generalizing α p with
  | zero => exact runs_zero hc
  | succ k ih =>
    have h1 := step_right M input hc s (by simpa using ht 0 (Nat.zero_lt_succ k))
    have hr := h1.trans (ih (fun j hj ↦ by
      rw [show p + 1 + j = p + (j + 1) by omega]; exact ht (j + 1) (Nat.succ_lt_succ hj)) h1.1)
    rwa [show 1 + k = k + 1 by omega, show p + 1 + k = p + (k + 1) by omega] at hr
private lemma walkR_run (m : ℕ) (hm : m ≤ f + N) (tgt : TCMWalkTarget N Q)
    {α : Ordinal.{0}} {h : ℕ} {inT scrT outT : ℕ → Bool}
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork (tcmGotoWalkR m hm tgt), h, inT, scrT, outT⟩) :
    Runs M input (ConstTapes inT scrT outT) α m ⟨tcmWork (.act tgt), h + m, inT, scrT, outT⟩ := by
  induction m generalizing α h with
  | zero => exact runs_zero hc
  | succ k ih =>
    have h1 := step_right M input hc (tcmGotoWalkR k (by omega) tgt)
      (by cases k <;> simp [tcmGotoWalkR, tcmMicroTrans])
    have hr := h1.trans (ih (by omega) h1.1)
    rwa [show 1 + k = k + 1 by omega, show h + 1 + k = h + (k + 1) by omega] at hr
private lemma walkL_run (m : ℕ) (hm : m ≤ N) (tgt : TCMWalkTarget N Q)
    {α : Ordinal.{0}} {h : ℕ} {inT scrT outT : ℕ → Bool}
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork (tcmGotoWalkL m hm tgt), h, inT, scrT, outT⟩)
    (hge : m ≤ h) :
    Runs M input (ConstTapes inT scrT outT) α m ⟨tcmWork (.act tgt), h - m, inT, scrT, outT⟩ := by
  induction m generalizing α h with
  | zero => exact runs_zero hc
  | succ k ih =>
    have h1 := step_left M input hc (tcmGotoWalkL k (by omega) tgt)
      (by cases k <;> simp [tcmGotoWalkL, tcmMicroTrans])
    have hr := h1.trans (ih (by omega) h1.1 (by omega))
    rwa [show 1 + k = k + 1 by omega, show h - 1 - k = h - (k + 1) by omega] at hr
private lemma rewind_run (tgt : TCMRewindTarget N Q) {α : Ordinal.{0}} (h : ℕ)
    {scrT outT : ℕ → Bool}
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork (.rewind tgt), h, tcmWallTape, scrT, outT⟩) :
    Runs M input (ConstTapes tcmWallTape scrT outT) α (h + 1)
      ⟨tcmWork (.at0 tgt), 0, tcmWallTape, scrT, outT⟩ := by
  induction h generalizing α with
  | zero => exact step_stay M input hc (.at0 tgt) (by simp [tcmMicroTrans])
  | succ k ih =>
    have h1 := step_left M input hc (.rewind tgt) (by simp [tcmMicroTrans])
    have h1' := h1.1; rw [Nat.add_sub_cancel] at h1'
    have hr := h1.trans (ih h1'); rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at hr
private lemma bootRewind_run (afterInc : Bool) {α : Ordinal.{0}} (h : ℕ) {inT scrT : ℕ → Bool}
    (hc : M.toITTM3.evalConfig input α =
      ⟨tcmWork (.bootRewind afterInc), h, inT, scrT, tcmWallTape⟩) :
    Runs M input (ConstTapes inT scrT tcmWallTape) α (h + 1)
      ⟨tcmWork (if afterInc then .bootLoopHead
        else tcmGotoWalkR (f + 1) (by have := NeZero.pos N; omega) .bootScanInc),
        0, inT, scrT, tcmWallTape⟩ := by
  induction h generalizing α with
  | zero => exact step_stay M input hc _ (by cases afterInc <;> simp [tcmMicroTrans])
  | succ k ih =>
    have h1 := step_left M input hc (.bootRewind afterInc) (by simp [tcmMicroTrans])
    have h1' := h1.1; rw [Nat.add_sub_cancel] at h1'
    have hr := h1.trans (ih h1'); rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at hr
private lemma scanStride_run (tgt : TCMWalkTarget N Q)
    (htgt : ∀ bIn bOut, tcmMicroTrans M (some (.act tgt)) bIn true bOut =
      (some (tcmGotoWalkR N (by omega) tgt), (bIn, true, bOut), .stay))
    {α : Ordinal.{0}} {h₀ : ℕ} (d : ℕ) {inT scrT outT : ℕ → Bool}
    (hscr : ∀ j < d, scrT (h₀ + N * j) = true)
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork (.act tgt), h₀, inT, scrT, outT⟩) :
    Runs M input (ConstTapes inT scrT outT) α (d * (N + 1))
      ⟨tcmWork (.act tgt), h₀ + N * d, inT, scrT, outT⟩ := by
  induction d generalizing α h₀ with
  | zero => simpa using runs_zero hc
  | succ k ih =>
    have h0 : scrT h₀ = true := by simpa using hscr 0 (Nat.zero_lt_succ k)
    have h1 := step_stay M input hc (tcmGotoWalkR N (by omega) tgt) (by rw [h0, htgt])
    have h12 := h1.trans (walkR_run M input N (by omega) tgt h1.1)
    have hr := h12.trans (ih (fun j hj ↦ by
      have hm : N * (j + 1) = N + N * j := by rw [Nat.mul_succ, Nat.add_comm]
      have := hscr (j + 1) (Nat.succ_lt_succ hj)
      rwa [show h₀ + N + N * j = h₀ + N * (j + 1) by omega]) h12.1)
    have htot : 1 + N + k * (N + 1) = (k + 1) * (N + 1) := by
      rw [Nat.succ_mul, Nat.add_comm (k * (N + 1))]; omega
    have hpos : h₀ + N + N * k = h₀ + N * (k + 1) := by rw [Nat.mul_succ]; omega
    rwa [htot, hpos] at hr
private lemma walkAndScan_run (r : Fin N) (v : ℕ) (tgt : TCMWalkTarget N Q)
    (htgt : ∀ bIn bOut, tcmMicroTrans M (some (.act tgt)) bIn true bOut =
      (some (tcmGotoWalkR N (by omega) tgt), (bIn, true, bOut), .stay))
    {α : Ordinal.{0}} {inT outT : ℕ → Bool} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hr : tracks r = unaryTape v)
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork (tcmGotoWalkR (f + 1 + r.val) (by omega) tgt),
      0, inT, tcmEncodedTape tracks flags, outT⟩) :
    Reaches M input (ConstTapes inT (tcmEncodedTape tracks flags) outT) α
      ⟨tcmWork (.act tgt), f + 1 + N * v + r.val, inT, tcmEncodedTape tracks flags, outT⟩ := by
  have h1 := walkR_run M input (f + 1 + r.val) (by omega) tgt hc; rw [Nat.zero_add] at h1
  have h12 := h1.trans (scanStride_run M input tgt htgt v (fun j hj ↦ by
    rw [show f + 1 + r.val + N * j = f + 1 + N * j + r.val by omega,
      tcmEncodedTape_track, hr, unaryTape_apply]; exact decide_eq_true hj) h1.1)
  rw [show f + 1 + r.val + N * v = f + 1 + N * v + r.val by omega] at h12; exact ⟨_, h12⟩
private lemma scanTrackTail_run (r : Fin N) (v : ℕ) (tgt : TCMWalkTarget N Q)
    (htgt : ∀ bIn bOut, tcmMicroTrans M (some (.act tgt)) bIn true bOut =
      (some (tcmGotoWalkR N (by omega) tgt), (bIn, true, bOut), .stay))
    {α : Ordinal.{0}} {outT : ℕ → Bool} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hr : tracks r = unaryTape (v + 1))
    (hc : M.toITTM3.evalConfig input α = ⟨tcmWork (tcmGotoWalkR N (by omega) tgt),
      f + 1 + r.val, tcmWallTape, tcmEncodedTape tracks flags, outT⟩) :
    Reaches M input (ConstTapes tcmWallTape (tcmEncodedTape tracks flags) outT) α
      ⟨tcmWork (.act tgt), f + 1 + N * (v + 1) + r.val,
        tcmWallTape, tcmEncodedTape tracks flags, outT⟩ := by
  have h1 := walkR_run M input N (by omega) tgt hc
  have h12 := h1.trans (scanStride_run M input tgt htgt v (fun j hj ↦ by
    have hm : N * (j + 1) = N + N * j := by rw [Nat.mul_succ, Nat.add_comm]
    rw [show f + 1 + r.val + N + N * j = f + 1 + N * (j + 1) + r.val by omega,
      tcmEncodedTape_track, hr, unaryTape_apply]; exact decide_eq_true (Nat.succ_lt_succ hj)) h1.1)
  have hm : N * (v + 1) = N + N * v := by rw [Nat.mul_succ, Nat.add_comm]
  rw [show f + 1 + r.val + N + N * v = f + 1 + N * (v + 1) + r.val by omega] at h12; exact ⟨_, h12⟩
private lemma ready_walk {α : Ordinal.{0}} {q : Q}
    {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (d : ℕ) (hd : d ≤ f + N) (tgt : TCMWalkTarget N Q)
    (ht : tcmMicroTrans M (some (.at0 (.ready q))) true false false =
      (some (tcmGotoWalkR d hd tgt), (true, false, false), .stay)) :
    Runs M input (ConstTapes tcmWallTape (tcmEncodedTape tracks flags) (unaryTape 0)) α (1 + d)
      ⟨tcmWork (.act tgt), d, tcmWallTape, tcmEncodedTape tracks flags, unaryTape 0⟩ := by
  have h1 := step_stay M input hM (tcmGotoWalkR d hd tgt) (by simpa using ht)
  have h2 := walkR_run M input d hd tgt h1.1; rw [Nat.zero_add] at h2; exact h1.trans h2
private lemma ready_scan {α : Ordinal.{0}} {q : Q} (r : Fin N) {v : ℕ}
    {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hr : tracks r = unaryTape v) (tgt : TCMWalkTarget N Q)
    (ht : tcmMicroTrans M (some (.at0 (.ready q))) true false false =
      (some (tcmGotoWalkR (f + 1 + r.val) (by omega) tgt), (true, false, false), .stay))
    (htgt : ∀ bIn bOut, tcmMicroTrans M (some (.act tgt)) bIn true bOut =
      (some (tcmGotoWalkR N (by omega) tgt), (bIn, true, bOut), .stay)) :
    ReachesPos M input (ConstTapes tcmWallTape (tcmEncodedTape tracks flags) (unaryTape 0)) α
      ⟨tcmWork (.act tgt), f + 1 + N * v + r.val, tcmWallTape,
        tcmEncodedTape tracks flags, unaryTape 0⟩ :=
  ReachesPos.trans ⟨1, Nat.one_pos, step_stay M input hM _ (by simpa using ht)⟩
    (fun _ hc ↦ walkAndScan_run M input r v tgt htgt hr hc)
private lemma ready_scan_shift {α : Ordinal.{0}} {q : Q} (r t : Fin N) {v : ℕ}
    {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hr : tracks r = unaryTape v)
    (tgt₁ tgt₂ : TCMWalkTarget N Q)
    (ht : tcmMicroTrans M (some (.at0 (.ready q))) true false false =
      (some (tcmGotoWalkR (f + 1 + r.val) (by omega) tgt₁), (true, false, false), .stay))
    (htgt : ∀ bIn bOut, tcmMicroTrans M (some (.act tgt₁)) bIn true bOut =
      (some (tcmGotoWalkR N (by omega) tgt₁), (bIn, true, bOut), .stay))
    (hshift : ∀ bIn bOut, tcmMicroTrans M (some (.act tgt₁)) bIn false bOut =
      (some (if hrt : r.val ≤ t.val then tcmGotoWalkR (t.val - r.val) (by omega) tgt₂
        else tcmGotoWalkL (r.val - t.val) (by omega) tgt₂), (bIn, false, bOut), .stay)) :
    ReachesPos M input (ConstTapes tcmWallTape (tcmEncodedTape tracks flags) (unaryTape 0)) α
      ⟨tcmWork (.act tgt₂), f + 1 + N * v + t.val, tcmWallTape,
        tcmEncodedTape tracks flags, unaryTape 0⟩ :=
  ((ready_scan M input r hM hr tgt₁ ht htgt).trans fun _ hc ↦ ⟨1, step_stay M input hc _
    (by rw [track_at_false hr]; exact hshift _ _)⟩).trans fun _ hc ↦ by
      by_cases hrt : r.val ≤ t.val
      · simp only [hrt, ↓reduceDIte] at hc
        have h := walkR_run M input (t.val - r.val) (by omega) tgt₂ hc
        rw [show f + 1 + N * v + r.val + (t.val - r.val) = f + 1 + N * v + t.val by omega] at h
        exact ⟨_, h⟩
      · simp only [hrt, ↓reduceDIte] at hc
        have h := walkL_run M input (r.val - t.val) (by omega) tgt₂ hc (by omega)
        rw [show f + 1 + N * v + r.val - (r.val - t.val) = f + 1 + N * v + t.val by omega] at h
        exact ⟨_, h⟩
end RunHelpers
end LocomotionPrimitives

section StartupSemantics
private abbrev bootScr (N f : ℕ) [NeZero N] (m : ℕ) : ℕ → Bool :=
  tcmEncodedTape (Function.update (fun (_ : Fin N) _ ↦ false) (0 : Fin N) (unaryTape m))
    (fun (_ : Fin f) ↦ false)
variable {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
private lemma bootInc_run (M : TCMMachine N f Q) (input : ℕ → Bool)
    {α : Ordinal.{0}} {inT : ℕ → Bool} (m : ℕ)
    (hc : M.toITTM3.evalConfig input α =
      ⟨tcmWork (tcmGotoWalkR (f + 1) (by have := NeZero.pos N; omega) .bootScanInc), 0, inT,
        bootScr N f m, tcmWallTape⟩) :
    ReachesPos M input (fun c ↦ c.state ≠ .halt) α
      ⟨tcmWork .bootLoopHead, 0, inT, bootScr N f (m + 1), tcmWallTape⟩ := by
  obtain ⟨_, hr1⟩ := walkAndScan_run M input (0 : Fin N) m .bootScanInc
    (fun _ _ ↦ by simp [tcmMicroTrans]) (Function.update_self (0 : Fin N) _ _) (by simpa using hc)
  have hscr_m := track_at_false (f := f) (flags := fun _ ↦ false)
    (Function.update_self (0 : Fin N) (unaryTape m) (fun _ _ ↦ false))
  have hs := step_scr M input hr1.1 (.bootRewind true) true (by rw [hscr_m]; simp [tcmMicroTrans])
  rw [update_track_same, update_unaryTape_self] at hs
  have h12 := (hr1.trans hs).mono (fun _ h ↦ h.1)
  have hrew := bootRewind_run M input true (f + 1 + N * m + (0 : Fin N).val) h12.1
  simp only [↓reduceIte] at hrew; exact ⟨_, by omega, h12.trans (hrew.mono (fun _ h ↦ h.1))⟩
private lemma bootLoop_run (M : TCMMachine N f Q) (input : ℕ → Bool) :
    ∀ (k m : ℕ) {α : Ordinal.{0}},
      M.toITTM3.evalConfig input α =
        ⟨tcmWork .bootLoopHead, 0, unaryTape (k + 1), bootScr N f m, tcmWallTape⟩ →
      ReachesPos M input (fun c ↦ c.state ≠ .halt) α
        ⟨tcmReadyState (N := N) (f := f) M.init, 0, tcmWallTape, bootScr N f (k + m), unaryTape 0⟩
  | 0, m, α, hc => by
    have h1 := step_right M input hc .bootCheck1 (by simp [tcmMicroTrans])
    have h12 := h1.trans (step_left M input h1.1 .bootFinish (by simp [tcmMicroTrans]))
    have h3 : Runs M input (fun c ↦ c.state ≠ .halt) (α + ((1 + 1 : ℕ) : Ordinal.{0})) 1
        ⟨tcmReadyState (N := N) (f := f) M.init, 0, tcmWallTape, bootScr N f m, unaryTape 0⟩ :=
      runs_one (by rw [h12.1]; exact tcmWork_ne_halt _) (by
        rw [step_micro_work M input h12.1]
        simp [tcmMicroTrans, TCMMachine.liftNextState, HeadDir.move_stay,
          tcmReadyState_def, tcmWallTape_eq_unaryTape_one])
    exact ⟨1 + 1 + 1, by omega, by simpa using (h12.mono (fun _ h ↦ h.1)).trans h3⟩
  | k + 1, m, α, hc => by
    have h1 := step_right M input hc .bootCheck1 (by simp [tcmMicroTrans])
    have h12 := h1.trans (step_right M input h1.1 .bootScanInput (by
      have hu : unaryTape (k + 1 + 1) (0 + 1) = true := decide_eq_true (by omega)
      rw [hu]; simp [tcmMicroTrans]))
    have h123 := h12.trans (walkWhile_run M input .bootScanInput k (fun j hj ↦ by
      have hu : unaryTape (k + 1 + 1) (0 + 1 + 1 + j) = true := decide_eq_true (by omega)
      rw [hu]; simp [tcmMicroTrans]) h12.1)
    have h1234 := h123.trans (step_left M input h123.1 .bootEraseInput (by
      have hu : unaryTape (k + 1 + 1) (0 + 1 + 1 + k) = false := decide_eq_false (by omega)
      rw [hu]; simp [tcmMicroTrans]))
    have h5 : Runs M input (fun c ↦ c.state ≠ .halt) (α + ((1 + 1 + k + 1 : ℕ) : Ordinal.{0})) 1
        ⟨tcmWork (.bootRewind false), k, unaryTape (k + 1), bootScr N f m, tcmWallTape⟩ :=
      runs_one (by rw [h1234.1]; exact tcmWork_ne_halt _) (by
        rw [step_micro_work M input h1234.1]; have hpos : 0 + 1 + 1 + k - 1 = k + 1 := by omega
        simp [tcmMicroTrans, TCMMachine.liftNextState, HeadDir.move_left,
          Function.update_eq_self, hpos])
    have h12345 := (h1234.mono (fun _ h ↦ h.1)).trans h5
    have h6 := bootRewind_run M input false k h12345.1
    simp only [Bool.false_eq_true, ↓reduceIte] at h6
    have hp : ReachesPos M input (fun c ↦ c.state ≠ .halt) α _ :=
      ⟨_, by omega, h12345.trans (h6.mono (fun _ h ↦ h.1))⟩
    have hp3 := (hp.trans fun _ h' ↦ let ⟨d, _, hr⟩ := bootInc_run M input m h'; ⟨d, hr⟩).trans
      fun _ h' ↦ let ⟨d, _, hr⟩ := bootLoop_run M input k (m + 1) h'; ⟨d, hr⟩
    rwa [show k + (m + 1) = k + 1 + m by omega] at hp3

namespace TCMMachine
/-- Startup theorem: for every natural input `x : ℕ`, `M.toITTM3` on `unaryTape x` terminates
startup in finite positive time `t₀ : ℕ` without halting earlier, reaching
`M.Matches (unaryTape x) t₀ M.init` with `tracks 0 = unaryTape x`, all other tracks blank, and all
flags `false`. -/
theorem exists_nat_startup (M : TCMMachine N f Q) (x : ℕ) :
    ∃ t₀ : ℕ, 0 < t₀ ∧
      (∀ β < (t₀ : Ordinal.{0}), (M.toITTM3.evalConfig (unaryTape x) β).state ≠ .halt) ∧
      M.Matches (unaryTape x) (t₀ : Ordinal.{0}) M.init
        (Function.update (fun _ _ ↦ false) (0 : Fin N) (unaryTape x)) (fun _ ↦ false) := by
  have h0 : M.toITTM3.evalConfig (unaryTape x) 0 =
      ⟨tcmWork .bootCheck0, 0, unaryTape x, unaryTape 0, unaryTape 0⟩ := by
    rw [ITTM3.evalConfig_zero, ITTM3.initConfig_def, ITTM3.initConfigTapes_def, toITTM3_initState]
  have htr0 : Function.update (fun (_ : Fin N) (_ : ℕ) ↦ false) (0 : Fin N) (unaryTape 0) =
      fun _ _ ↦ false := by
    ext t i; rcases eq_or_ne t 0 with rfl | hnt <;> simp [*, unaryTape_zero]
  cases x with
  | zero =>
    have h1 : M.toITTM3.evalConfig (unaryTape 0) 1 =
        ⟨tcmReadyState (N := N) (f := f) M.init, 0, tcmWallTape, unaryTape 0, unaryTape 0⟩ := by
      have h' := step_micro_work M (unaryTape 0) h0; rw [zero_add] at h'; rw [h']
      simp [tcmMicroTrans, liftNextState, HeadDir.move_stay, tcmReadyState_def,
        ← tcmWallTape_eq_unaryTape_one]
    refine ⟨1, Nat.one_pos, fun β hβ ↦ ?_, ?_⟩
    · rw [Nat.cast_one, Order.lt_one_iff] at hβ; rw [hβ, h0]; exact tcmWork_ne_halt _
    · rw [matches_def, Nat.cast_one, htr0, tcmEncodedTape_zero_all]; exact h1
  | succ k =>
    have hs0 : unaryTape 0 = bootScr N f 0 := by rw [bootScr, htr0, tcmEncodedTape_zero_all]
    have h1 : Runs M (unaryTape (k + 1)) (fun c ↦ c.state ≠ .halt) 0 1
        ⟨tcmWork (tcmGotoWalkR (f + 1) (by have := NeZero.pos N; omega) .bootScanInc), 0,
          unaryTape (k + 1), bootScr N f 0, tcmWallTape⟩ := by
      refine runs_one (by rw [h0]; exact tcmWork_ne_halt _) ?_
      rw [step_micro_work M (unaryTape (k + 1)) h0]
      have hupd : Function.update (unaryTape (k + 1)) 0 true = unaryTape (k + 1) := by
        rw [← show unaryTape (k + 1) 0 = true by simp, Function.update_eq_self]
      simp [tcmMicroTrans, liftNextState, HeadDir.move_stay, hupd,
        ← tcmWallTape_eq_unaryTape_one, ← hs0]
    have hp : ReachesPos M (unaryTape (k + 1)) (fun c ↦ c.state ≠ .halt) 0 _ := ⟨1, Nat.one_pos, h1⟩
    have hp3 := (hp.trans fun _ h' ↦ let ⟨d, _, hr⟩ := bootInc_run M _ 0 h'; ⟨d, hr⟩).trans
      fun _ h' ↦ let ⟨d, _, hr⟩ := bootLoop_run M _ k 1 h'; ⟨d, hr⟩
    obtain ⟨t₀, ht₀, hend, hseg⟩ := hp3; rw [zero_add] at hend
    exact ⟨t₀, ht₀, fun β hβ ↦ hseg β zero_le (by simpa using hβ), hend⟩
end TCMMachine
end StartupSemantics

section InstructionSemantics
namespace TCMMachine
variable {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]

/-- Single-instruction theorem for `TCMInstr.inc`: increments unary track `r` from `unaryTape v` to
`unaryTape (v + 1)` in finite positive steps, leaving `inputTape`, `outputTape`, and all scratch
cells other than `f + 1 + N * v + r.val` unchanged throughout `[α, α + k)`. -/
theorem step_inc (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q next : Q} {r : Fin N} {v : ℕ} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .inc r next)
    (hr : tracks r = unaryTape v) :
    ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) next
        (Function.update tracks r (unaryTape (v + 1))) flags ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        ∀ p ≠ f + 1 + N * v + r.val,
          (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape tracks flags p) := by
  have h1 := ready_scan M input r hM hr (.scanInc next)
    (by simp [tcmMicroTrans, hprog]) (fun _ _ ↦ by simp [tcmMicroTrans])
  have h2 := (h1.mono (fun _ ↦ to_local (cell := f + 1 + N * v + r.val))).trans fun _ hc ↦
    ⟨1, (step_scr M input hc (.rewind (.ready next)) true
      (by rw [track_at_false hr]; simp [tcmMicroTrans])).mono (fun _ ↦ to_local)⟩
  obtain ⟨k, hk, hend, hseg⟩ := h2.trans fun _ hc ↦
    ⟨_, (rewind_run M input (.ready next) (f + 1 + N * v + r.val) hc).mono (fun _ ↦ upd_to_local)⟩
  rw [tcmEncodedTape_update_track, hr, update_unaryTape_self] at hend; exact ⟨k, hk, hend, hseg⟩

/-- Single-instruction theorem for `TCMInstr.dec` when `tracks r 0 = false`: branches to `qZero` in
finite positive steps without modifying any cell of any tape. -/
theorem step_dec_zero (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q qPos qZero : Q} {r : Fin N} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .dec r qPos qZero)
    (hr : tracks r 0 = false) :
    ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) qZero tracks flags ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).scratchTape = tcmEncodedTape tracks flags ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0) := by
  have h1 := ready_walk M input hM (f + 1 + r.val) (by omega) (.checkDec qPos qZero)
    (by simp [tcmMicroTrans, hprog])
  have h2 := h1.trans (step_stay M input h1.1 (.rewind (.ready qZero))
    (by rw [track_at_zero, hr]; simp [tcmMicroTrans]))
  have h3 := h2.trans (rewind_run M input (.ready qZero) (f + 1 + r.val) h2.1)
  exact ⟨_, by omega, h3.1, h3.2⟩

/-- Single-instruction theorem for `TCMInstr.dec` when `tracks r = unaryTape (v + 1)`: decrements
track `r` to `unaryTape v` and branches to `qPos` in finite positive steps, leaving `inputTape`,
`outputTape`, and all scratch cells other than `f + 1 + N * v + r.val` unchanged on `[α, α + k)`.
-/
theorem step_dec_pos (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q qPos qZero : Q} {r : Fin N} {v : ℕ} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .dec r qPos qZero)
    (hr : tracks r = unaryTape (v + 1)) :
    ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) qPos
        (Function.update tracks r (unaryTape v)) flags ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        ∀ p ≠ f + 1 + N * v + r.val,
          (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape tracks flags p) := by
  have hmul : N * (v + 1) = N * v + N := by rw [Nat.mul_succ]
  have h1 := ready_walk M input hM (f + 1 + r.val) (by omega) (.checkDec qPos qZero)
    (by simp [tcmMicroTrans, hprog])
  have hp : ReachesPos M input _ α _ := ⟨_, by omega, h1.trans (step_stay M input h1.1
    (tcmGotoWalkR N (by omega) (.scanDec qPos)) (by rw [track_at_zero, hr]; simp [tcmMicroTrans]))⟩
  have h6 := ((hp.trans fun _ hc ↦
    scanTrackTail_run M input r v (.scanDec qPos) (fun _ _ ↦ by simp [tcmMicroTrans]) hr hc).trans
      fun _ hc ↦ ⟨1, step_stay M input hc (tcmGotoWalkL N (by omega) (.writeScr false qPos))
        (by rw [track_at_false hr]; simp [tcmMicroTrans])⟩).trans fun _ hc ↦
      ⟨_, walkL_run M input N (by omega) (.writeScr false qPos) hc (by omega)⟩
  have h7 := (h6.mono (fun _ ↦ to_local (cell := f + 1 + N * v + r.val))).trans fun _ hc ↦ by
    rw [show f + 1 + N * (v + 1) + r.val - N = f + 1 + N * v + r.val by omega] at hc
    exact ⟨1, (step_scr M input hc (.rewind (.ready qPos)) false
      (by simp [tcmMicroTrans])).mono (fun _ ↦ to_local)⟩
  obtain ⟨k, hk, hend, hseg⟩ := h7.trans fun _ hc ↦
    ⟨_, (rewind_run M input (.ready qPos) (f + 1 + N * v + r.val) hc).mono (fun _ ↦ upd_to_local)⟩
  rw [tcmEncodedTape_update_track, hr, update_unaryTape_false_self] at hend
  exact ⟨k, hk, hend, hseg⟩

/-- Single-instruction theorem for `TCMInstr.readBit`: when `tracks r = unaryTape v`, reads
`tracks t v` and branches to `qTrue` or `qFalse` in finite positive steps without modifying any
cell of any tape. -/
theorem step_readBit (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q qTrue qFalse : Q} {t r : Fin N} {v : ℕ}
    {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .readBit t r qTrue qFalse)
    (hr : tracks r = unaryTape v) :
    ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0}))
        (if tracks t v then qTrue else qFalse) tracks flags ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).scratchTape = tcmEncodedTape tracks flags ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0) := by
  have h3 := ready_scan_shift M input r t hM hr (.scanRead r t qTrue qFalse)
    (.branchScr qTrue qFalse) (by simp [tcmMicroTrans, hprog]) (fun _ _ ↦ by simp [tcmMicroTrans])
    (fun _ _ ↦ by by_cases hrt : r.val ≤ t.val <;> simp [tcmMicroTrans, hrt])
  have h4 := h3.trans fun _ hc ↦ ⟨1, step_stay M input hc
    (.rewind (.ready (if tracks t v then qTrue else qFalse))) (by simp [tcmMicroTrans])⟩
  obtain ⟨k, hk, hend, hseg⟩ := h4.trans fun _ hc ↦
    ⟨_, rewind_run M input (.ready (if tracks t v then qTrue else qFalse))
      (f + 1 + N * v + t.val) hc⟩
  exact ⟨k, hk, hend, hseg⟩

/-- Single-instruction theorem for `TCMInstr.writeBit`: when `tracks r = unaryTape v`, writes `b`
to `tracks t v` in finite positive steps, leaving `inputTape`, `outputTape`, and all scratch cells
other than `f + 1 + N * v + t.val` unchanged on `[α, α + k)`, keeping that cell in
`{tracks t v, b}`. -/
theorem step_writeBit (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q next : Q} {t r : Fin N} {v : ℕ} {b : Bool}
    {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .writeBit t r b next)
    (hr : tracks r = unaryTape v) :
    ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) next
        (Function.update tracks t (Function.update (tracks t) v b)) flags ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        ((M.toITTM3.evalConfig input β).scratchTape (f + 1 + N * v + t.val) = tracks t v ∨
          (M.toITTM3.evalConfig input β).scratchTape (f + 1 + N * v + t.val) = b) ∧
        ∀ p ≠ f + 1 + N * v + t.val,
          (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape tracks flags p) := by
  have hcell := tcmEncodedTape_track tracks flags t v
  have h3 := ready_scan_shift M input r t hM hr (.scanWrite r t b next) (.writeScr b next)
    (by simp [tcmMicroTrans, hprog]) (fun _ _ ↦ by simp [tcmMicroTrans])
    (fun _ _ ↦ by by_cases hrt : r.val ≤ t.val <;> simp [tcmMicroTrans, hrt])
  have h4 := (h3.mono (fun _ ↦ to_localVal hcell (newV := b))).trans fun _ hc ↦
    ⟨1, (step_scr M input hc (.rewind (.ready next)) b (by simp [tcmMicroTrans])).mono
      (fun _ ↦ to_localVal hcell)⟩
  obtain ⟨k, hk, hend, hseg⟩ := h4.trans fun _ hc ↦
    ⟨_, (rewind_run M input (.ready next) (f + 1 + N * v + t.val) hc).mono
      (fun _ ↦ upd_to_localVal)⟩
  rw [tcmEncodedTape_update_track] at hend; exact ⟨k, hk, hend, hseg⟩

/-- Single-instruction theorem for `TCMInstr.readFlag`: reads `flags j` and branches to `qTrue` or
`qFalse` in finite positive steps without modifying any cell of any tape. -/
theorem step_readFlag (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q qTrue qFalse : Q} {j : Fin f} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .readFlag j qTrue qFalse) :
    ∃ k : ℕ, 0 < k ∧
      M.Matches input (α + (k : Ordinal.{0})) (if flags j then qTrue else qFalse) tracks flags ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).scratchTape = tcmEncodedTape tracks flags ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0) := by
  have h1 := ready_walk M input hM (1 + j.val) (by omega) (.branchScr qTrue qFalse)
    (by simp [tcmMicroTrans, hprog])
  have h2 := h1.trans (step_stay M input h1.1
    (.rewind (.ready (if flags j then qTrue else qFalse))) (by simp [tcmMicroTrans]))
  have h3 := h2.trans
    (rewind_run M input (.ready (if flags j then qTrue else qFalse)) (1 + j.val) h2.1)
  exact ⟨_, by omega, h3.1, h3.2⟩

/-- Single-instruction theorem for `TCMInstr.setFlag`: writes `b` to `flags j` in finite positive
steps, leaving `inputTape`, `outputTape`, and all scratch cells other than `1 + j.val` unchanged
on `[α, α + k)`, keeping cell `1 + j.val` in `{flags j, b}`. -/
theorem step_setFlag (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q next : Q} {j : Fin f} {b : Bool} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .setFlag j b next) :
    ∃ k : ℕ, 0 < k ∧
      M.Matches input (α + (k : Ordinal.{0})) next tracks (Function.update flags j b) ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        ((M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = flags j ∨
          (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = b) ∧
        ∀ p ≠ 1 + j.val,
          (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape tracks flags p) := by
  have hcell := tcmEncodedTape_flag tracks flags j
  have h1 := ready_walk M input hM (1 + j.val) (by omega) (.writeScr b next)
    (by simp [tcmMicroTrans, hprog])
  have h2 := (h1.trans (step_scr M input h1.1 (.rewind (.ready next)) b
    (by simp [tcmMicroTrans]))).mono (fun _ ↦ to_localVal hcell (newV := b))
  have h3 := h2.trans ((rewind_run M input (.ready next) (1 + j.val) h2.1).mono
    (fun _ ↦ upd_to_localVal))
  rw [tcmEncodedTape_update_flag] at h3; exact ⟨_, by omega, h3.1, h3.2⟩

/-- Single-instruction theorem for `TCMInstr.flashFlag`: transiently writes `true` to flag cell
`1 + j.val` at some stage `β ∈ [α, α + k)` and resets it to `false` by `α + k`, leaving
`inputTape`, `outputTape`, and all scratch cells other than `1 + j.val` unchanged on `[α, α + k)`.
-/
theorem step_flashFlag (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q next : Q} {j : Fin f} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .flashFlag j next) :
    ∃ k : ℕ, 0 < k ∧
      M.Matches input (α + (k : Ordinal.{0})) next tracks (Function.update flags j false) ∧
      (∃ β, α ≤ β ∧ β < α + (k : Ordinal.{0}) ∧
        (M.toITTM3.evalConfig input β).scratchTape (1 + j.val) = true) ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        (M.toITTM3.evalConfig input β).state ≠ .halt ∧
        (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        ∀ p ≠ 1 + j.val,
          (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape tracks flags p) := by
  have h12 := ready_walk M input hM (1 + j.val) (by omega) (.flashSet next)
    (by simp [tcmMicroTrans, hprog])
  have h123 := (h12.trans (step_scr M input h12.1 (.act (.writeScr false next)) true
    (by simp [tcmMicroTrans]))).mono (fun _ ↦ to_local (cell := 1 + j.val))
  have h4 := step_scr M input h123.1 (.rewind (.ready next)) false (by simp [tcmMicroTrans])
  rw [Function.update_idem] at h4
  have htot := h123.trans ((h4.mono (fun _ ↦ upd_to_local)).trans
    ((rewind_run M input (.ready next) (1 + j.val) h4.1).mono (fun _ ↦ upd_to_local)))
  refine ⟨_, by omega, ?_, ?_, htot.2⟩
  · rw [matches_def]; rw [tcmEncodedTape_update_flag] at htot; exact htot.1
  · refine ⟨α + ((1 + (1 + j.val) + 1 : ℕ) : Ordinal.{0}), le_self_add,
      (add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr (by omega)), by rw [h123.1]; simp⟩

private abbrev HaltsWith (M : TCMMachine N f Q) (input : ℕ → Bool) (α : Ordinal.{0}) (v : ℕ) :
    Prop :=
  ∃ k : ℕ, 0 < k ∧
    (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) → (M.toITTM3.evalConfig input β).state ≠ .halt) ∧
    (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).state = .halt ∧
    (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).head = 0 ∧
    (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).outputTape = unaryTape v

private lemma halt_prepend {M : TCMMachine N f Q} {input : ℕ → Bool} {α : Ordinal.{0}}
    {k₁ v : ℕ} {c : TCMCfg N f Q} (h1 : Runs M input (fun x ↦ x.state ≠ .halt) α k₁ c)
    (h2 : HaltsWith M input (α + (k₁ : Ordinal.{0})) v) : HaltsWith M input α v := by
  obtain ⟨k₂, hk₂, hs2, hst, hhd, hout⟩ := h2
  refine ⟨k₁ + k₂, by omega, fun β hle hlt ↦ ?_,
    by rw [Nat.cast_add, ← add_assoc]; exact hst,
    by rw [Nat.cast_add, ← add_assoc]; exact hhd,
    by rw [Nat.cast_add, ← add_assoc]; exact hout⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · exact h1.2 β hle hl
  · exact hs2 β hg hlt

private lemma haltLoop_run (M : TCMMachine N f Q) (input : ℕ → Bool)
    (r : Fin N) (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) :
    ∀ (u m : ℕ) {α : Ordinal.{0}},
      M.toITTM3.evalConfig input α =
        ⟨tcmWork (tcmGotoWalkR (f + 1 + r.val) (by omega) (.haltCheck r)), 0, tcmWallTape,
          tcmEncodedTape (Function.update tracks r (unaryTape u)) flags, unaryTape m⟩ →
      HaltsWith M input α (u + m)
  | 0, m, α, hc => by
    have h1 := walkR_run M input (f + 1 + r.val) (by omega) (.haltCheck r) hc
    rw [Nat.zero_add] at h1
    have h12 := h1.trans (step_stay M input h1.1 (.rewind .doHalt)
      (by rw [track_at_zero, Function.update_self]; simp [tcmMicroTrans]))
    have h123 := h12.trans (rewind_run M input .doHalt (f + 1 + r.val) h12.1)
    have h4 : Runs M input (fun c ↦ c.state ≠ .halt)
        (α + ((f + 1 + r.val + 1 + (f + 1 + r.val + 1) : ℕ) : Ordinal.{0})) 1
        ⟨.halt, 0, tcmWallTape,
          tcmEncodedTape (Function.update tracks r (unaryTape 0)) flags, unaryTape m⟩ :=
      runs_one (by rw [h123.1]; exact tcmWork_ne_halt _) (by
        rw [step_micro_work M input h123.1]; simp [tcmMicroTrans, liftNextState, HeadDir.move_stay])
    have htot := (h123.mono (fun _ h ↦ h.1)).trans h4
    exact ⟨_, by omega, htot.2, by rw [htot.1], by rw [htot.1], by rw [htot.1, Nat.zero_add]⟩
  | u + 1, m, α, hc => by
    have hmul : N * (u + 1) = N * u + N := by rw [Nat.mul_succ]
    have h1 := walkR_run M input (f + 1 + r.val) (by omega) (.haltCheck r) hc
    rw [Nat.zero_add] at h1
    have hp : ReachesPos M input _ α _ := ⟨_, by omega, h1.trans (step_stay M input h1.1
      (tcmGotoWalkR N (by omega) (.haltScan r))
      (by rw [track_at_zero, Function.update_self]; simp [tcmMicroTrans]))⟩
    have hp4 := ((hp.trans fun _ h' ↦ scanTrackTail_run M input r u (.haltScan r)
      (fun _ _ ↦ by simp [tcmMicroTrans]) (Function.update_self r _ _) h').trans fun _ h' ↦
        ⟨1, step_stay M input h' (tcmGotoWalkL N (by omega) (.haltErase r))
          (by rw [track_at_false (Function.update_self r _ _)]; simp [tcmMicroTrans])⟩).trans
      fun _ h' ↦ ⟨_, walkL_run M input N (by omega) (.haltErase r) h' (by omega)⟩
    have hp6 := ((hp4.mono (fun _ h ↦ h.1)).trans fun _ h' ↦ by
      rw [show f + 1 + N * (u + 1) + r.val - N = f + 1 + N * u + r.val by omega] at h'
      exact ⟨1, (step_scr M input h' (.rewind (.haltAppend r)) false
        (by simp [tcmMicroTrans])).mono (fun _ h ↦ h.1)⟩).trans fun _ h' ↦ by
      rw [update_track_same, update_unaryTape_false_self] at h'
      exact ⟨_, (rewind_run M input (.haltAppend r) (f + 1 + N * u + r.val) h').mono
        (fun _ h ↦ h.1)⟩
    have hp8 := (hp6.trans fun _ h' ↦
      ⟨_, (walkWhile_run M input (.at0 (.haltAppend r)) m (fun j hj ↦ by
        have hu : unaryTape m (0 + j) = true := decide_eq_true (by omega)
        rw [hu]; simp [tcmMicroTrans]) h').mono (fun _ h ↦ h.1)⟩).trans fun _ h' ↦ by
      rw [Nat.zero_add] at h'
      refine ⟨1, runs_one (by rw [h']; exact tcmWork_ne_halt _)
        (c := ⟨tcmWork (.rewind (.haltLoop r)), m, tcmWallTape,
          tcmEncodedTape (Function.update tracks r (unaryTape u)) flags, unaryTape (m + 1)⟩) ?_⟩
      rw [step_micro_work M input h']
      simp [tcmMicroTrans, liftNextState, HeadDir.move_stay, update_unaryTape_self]
    obtain ⟨_, _, hr1⟩ := (hp8.trans fun _ h' ↦
      ⟨_, (rewind_run M input (.haltLoop r) m h').mono (fun _ h ↦ h.1)⟩).trans fun _ h' ↦
      ⟨1, (step_stay M input h' (tcmGotoWalkR (f + 1 + r.val) (by omega) (.haltCheck r))
        (by simp [tcmMicroTrans])).mono (fun _ h ↦ h.1)⟩
    have hrec := haltLoop_run M input r tracks flags u (m + 1) hr1.1
    rw [show u + (m + 1) = u + 1 + m by omega] at hrec; exact halt_prepend hr1 hrec

/-- Single-instruction theorem for `TCMInstr.halt`: when `tracks r = unaryTape v`, destructively
unpacks `v` ones onto `outputTape` in finite positive steps without halting earlier, terminating at
`α + k` in `ITTMState.halt` at head $0$ with `outputTape = unaryTape v`. -/
theorem step_halt (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q : Q} {r : Fin N} {v : ℕ} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .halt r)
    (hr : tracks r = unaryTape v) :
    ∃ k : ℕ, 0 < k ∧
      (∀ β, α ≤ β → β < α + (k : Ordinal.{0}) → (M.toITTM3.evalConfig input β).state ≠ .halt) ∧
      (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).state = .halt ∧
      (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).head = 0 ∧
      (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).outputTape = unaryTape v := by
  have ht : Function.update tracks r (unaryTape v) = tracks := by rw [← hr, Function.update_eq_self]
  have h1 := step_stay M input hM (tcmGotoWalkR (f + 1 + r.val) (by omega) (.haltCheck r))
    (by simp [tcmMicroTrans, hprog])
  have h1' := h1.1; rw [← ht] at h1'
  have hrec := haltLoop_run M input r tracks flags v 0 h1'; rw [Nat.add_zero] at hrec
  exact halt_prepend (h1.mono fun _ h ↦ h.1) hrec

private lemma sweepLoop_run (M : TCMMachine N f Q) (input : ℕ → Bool)
    {α : Ordinal.{0}} {q : Q} {mask : Fin N → Bool} (hprog : M.prog q = .sweepClear mask)
    {scr₀ : ℕ → Bool} (hc : M.toITTM3.evalConfig input α =
      ⟨tcmWork (.act (.sweepStep q ⟨0, NeZero.pos N⟩)),
        f + 1, tcmWallTape, scr₀, unaryTape 0⟩) :
    ∀ m : ℕ, M.toITTM3.evalConfig input (α + (m : Ordinal.{0})) =
      ⟨tcmWork (.act (.sweepStep q ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩)), f + 1 + m, tcmWallTape,
        (fun p ↦ if f + 1 ≤ p ∧ p < f + 1 + m then
          if mask ⟨(p - (f + 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ then false else scr₀ p
          else scr₀ p), unaryTape 0⟩ := by
  intro m; induction m with
  | zero =>
    rw [Nat.cast_zero, add_zero, hc]
    exact ITTM3Config.ext (by congr 1; congr 1; ext; simp) (by simp) rfl
      (funext fun p ↦ by simp) rfl
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, step_micro_work M input ih]
    simp only [tcmMicroTrans, hprog, liftNextState, HeadDir.move_right, Function.update_eq_self]
    refine ITTM3Config.ext (congrArg tcmWork (congrArg TCMMicroState.act
      (congrArg (TCMWalkTarget.sweepStep q) (tcmNextTrack_mod (N := N) k))))
      (by dsimp; omega) rfl (funext fun p ↦ ?_) rfl
    dsimp only; rcases eq_or_ne p (f + 1 + k) with rfl | hne
    · rw [Function.update_self]; have hsub : f + 1 + k - (f + 1) = k := by omega
      split_ifs <;> first | rfl | omega | (simp only [hsub] at *; contradiction)
    · rw [Function.update_of_ne hne]
      simp only [show (f + 1 ≤ p ∧ p < f + 1 + k) ↔ (f + 1 ≤ p ∧ p < f + 1 + (k + 1)) by omega]

/-- $\omega$-step theorem for `TCMInstr.sweepClear`: sweeping rightward indefinitely from cell
$f + 1$ never halts during `[α, α + ω)`, leaves `inputTape = tcmWallTape` and
`outputTape = unaryTape 0` throughout, and arrives at `α + ω` in `ITTMState.limit` at head $0$
with masked tracks cleared to `false` and unmasked tracks and flags unchanged. -/
theorem step_sweepClear (M : TCMMachine N f Q) (input : ℕ → Bool) {α : Ordinal.{0}}
    {q : Q} {mask : Fin N → Bool} {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hM : M.Matches input α q tracks flags) (hprog : M.prog q = .sweepClear mask) :
    (∀ β, α ≤ β → β < α + Ordinal.omega0 →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0) ∧
    (∀ k : ℕ, (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).state ≠ .halt) ∧
    M.toITTM3.evalConfig input (α + Ordinal.omega0) = ⟨.limit, 0, tcmWallTape,
      tcmEncodedTape (fun t i ↦ if mask t then false else tracks t i) flags, unaryTape 0⟩ := by
  have hpre := ready_walk M input hM (f + 1) (by have := NeZero.pos N; omega)
    (.sweepStep q ⟨0, NeZero.pos N⟩) (by simp [tcmMicroTrans, hprog])
  rw [show 1 + (f + 1) = f + 2 by omega] at hpre
  have hsweep := sweepLoop_run M input hprog hpre.1
  have hsplit : ∀ k, f + 2 ≤ k → α + (k : Ordinal.{0}) =
      α + ((f + 2 : ℕ) : Ordinal.{0}) + ((k - (f + 2) : ℕ) : Ordinal.{0}) := fun k hk ↦ by
    rw [add_assoc, ← Nat.cast_add, show f + 2 + (k - (f + 2)) = k by omega]
  have hnat : ∀ {β : Ordinal.{0}}, α ≤ β → β < α + Ordinal.omega0 →
      ∃ k : ℕ, β = α + (k : Ordinal.{0}) := fun hle hlt ↦
    let ⟨k, hk⟩ := Ordinal.lt_omega0.1 ((Ordinal.sub_lt_of_le hle).mpr hlt)
    ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le hle]⟩
  have hgood : ∀ k : ℕ,
      (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).state ≠ .halt ∧
      (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input (α + (k : Ordinal.{0}))).outputTape = unaryTape 0 := fun k ↦ by
    by_cases hk : k < f + 2
    · have h := hpre.2 (α + (k : Ordinal.{0})) le_self_add
        ((add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr hk)); exact ⟨h.1, h.2.1, h.2.2.2⟩
    · rw [hsplit k (by omega), hsweep (k - (f + 2))]; exact ⟨tcmWork_ne_halt _, rfl, rfl⟩
  have hL := Ordinal.isSuccLimit_add α Ordinal.isSuccLimit_omega0
  refine ⟨fun β hle hlt ↦ let ⟨k, hk⟩ := hnat hle hlt; hk ▸ hgood k, fun k ↦ (hgood k).1,
    M.toITTM3.evalConfig_isSuccLimit_of_eventually_eq input hL
      (fun p ↦ ⟨α, by simp [Ordinal.omega0_pos], fun β hle hlt ↦
        let ⟨k, hk⟩ := hnat hle hlt; hk ▸ congrFun (hgood k).2.1 p⟩)
      (fun p ↦ ⟨α + ((f + 2 + p + 1 : ℕ) : Ordinal.{0}),
        (add_lt_add_iff_left α).mpr (Ordinal.natCast_lt_omega0 _), fun β hle hlt ↦ ?_⟩)
      (fun p ↦ ⟨α, by simp [Ordinal.omega0_pos], fun β hle hlt ↦
        let ⟨k, hk⟩ := hnat hle hlt; hk ▸ congrFun (hgood k).2.2 p⟩)⟩
  obtain ⟨k, rfl⟩ := hnat (le_self_add.trans hle) hlt
  have hk : f + 2 + p + 1 ≤ k := Nat.cast_le.mp ((add_le_add_iff_left α).mp hle)
  rw [hsplit k (by omega), hsweep (k - (f + 2))]; dsimp only
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hpf : p - 1 < f
    · have hnot : ¬ (f + 1 ≤ p ∧ p < f + 1 + (k - (f + 2))) := by omega
      simp only [hnot, ↓reduceIte]; simp [tcmEncodedTape_def, hp0, hpf]
    · have hcond : f + 1 ≤ p ∧ p < f + 1 + (k - (f + 2)) := by omega
      have hN : 0 < N := NeZero.pos N; simp only [hcond]; simp [tcmEncodedTape_def, hp0, hpf, hN]

/-- Explicit finite step count taken by `TCMMachine.toITTM3` to dispatch flags from
`ITTMState.limit` at head position $0$: $1$ step when $f = 0$, and $2 f + 2$ steps when $f > 0$. -/
def limDispatchSteps (f : ℕ) : ℕ := if f = 0 then 1 else 2 * f + 2
lemma limDispatchSteps_def (f : ℕ) : limDispatchSteps f = if f = 0 then 1 else 2 * f + 2 := rfl
/-- `limDispatchSteps f` is always strictly positive. -/
lemma limDispatchSteps_pos (f : ℕ) : 0 < limDispatchSteps f := by
  rw [limDispatchSteps_def]; split_ifs <;> omega

private lemma limCollect_run (M : TCMMachine N f Q) (input : ℕ → Bool)
    (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) :
    ∀ (m k : ℕ) (hk : k < f), f - 1 - k = m → ∀ {α : Ordinal.{0}} (acc : Fin f → Bool),
      (∀ j : Fin f, j.val < k → acc j = flags j) →
      M.toITTM3.evalConfig input α = ⟨tcmWork (.limCollect ⟨k, hk⟩ acc), 1 + k, tcmWallTape,
        tcmEncodedTape tracks flags, unaryTape 0⟩ →
      Runs M input (ConstTapes tcmWallTape (tcmEncodedTape tracks flags) (unaryTape 0)) α (f - k)
        ⟨tcmWork (.rewind (.ready (M.limDispatch flags))), f, tcmWallTape,
          tcmEncodedTape tracks flags, unaryTape 0⟩ := by
  have hupd : ∀ (k : ℕ) (hk : k < f) (acc : Fin f → Bool),
      (∀ j : Fin f, j.val < k → acc j = flags j) → ∀ j : Fin f, j.val < k + 1 →
        Function.update acc ⟨k, hk⟩ (tcmEncodedTape tracks flags (1 + k)) j = flags j := by
    intro k hk acc hacc j hj; rcases eq_or_ne j ⟨k, hk⟩ with rfl | hne
    · rw [Function.update_self]; exact tcmEncodedTape_flag tracks flags ⟨k, hk⟩
    · rw [Function.update_of_ne hne]
      exact hacc j (by have : j.val ≠ k := fun heq ↦ hne (Fin.ext heq); omega)
  intro m; induction m with
  | zero =>
    intro k hk hm α acc hacc hc
    have hacc_eq : Function.update acc ⟨k, hk⟩ (tcmEncodedTape tracks flags (1 + k)) = flags :=
      funext fun j ↦ hupd k hk acc hacc j (by have := j.isLt; omega)
    have hnot : ¬ (k + 1 < f) := by omega
    have h1 := step_stay M input hc (.rewind (.ready (M.limDispatch flags)))
      (by simp only [tcmMicroTrans, hnot, ↓reduceDIte]; rw [hacc_eq])
    rw [show f - k = 1 by omega]; rwa [show 1 + k = f by omega] at h1
  | succ m' ih =>
    intro k hk hm α acc hacc hc
    have hlt : k + 1 < f := by omega
    let acc' := Function.update acc ⟨k, hk⟩ (tcmEncodedTape tracks flags (1 + k))
    have h1 := step_right M input hc (.limCollect ⟨k + 1, hlt⟩ acc')
      (by simp [tcmMicroTrans, hlt, acc'])
    have h1' := h1.1; rw [show 1 + k + 1 = 1 + (k + 1) by omega] at h1'
    have hr := h1.trans (ih (k + 1) hlt (by omega) acc' (hupd k hk acc hacc) h1')
    rwa [show 1 + (f - (k + 1)) = f - k by omega] at hr

/-- Limit-dispatch theorem: from any ordinal `L` where `M.toITTM3` is in `ITTMState.limit` at head
position $0$ with left-wall sentinel `tcmWallTape`, encoded scratch tape
`tcmEncodedTape tracks flags`, and blank output tape `unaryTape 0`, the machine reaches
`M.Matches input (L + limDispatchSteps f) (M.limDispatch flags) tracks flags` without modifying any
tape cell and without halting along `[L, L + limDispatchSteps f)`. -/
theorem step_limDispatch (M : TCMMachine N f Q) (input : ℕ → Bool) {L : Ordinal.{0}}
    {tracks : Fin N → ℕ → Bool} {flags : Fin f → Bool}
    (hL : M.toITTM3.evalConfig input L =
      ⟨.limit, 0, tcmWallTape, tcmEncodedTape tracks flags, unaryTape 0⟩) :
    M.Matches input (L + (limDispatchSteps f : Ordinal.{0})) (M.limDispatch flags) tracks flags ∧
    (∀ β, L ≤ β → β < L + (limDispatchSteps f : Ordinal.{0}) →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).scratchTape = tcmEncodedTape tracks flags ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0) := by
  by_cases hf : f = 0
  · subst hf
    have hfl : (fun _ : Fin 0 ↦ false) = flags := funext fun j ↦ j.elim0
    have h1 := step_limit_const M input hL (.at0 (.ready (M.limDispatch flags))) .stay
      (by simp [tcmMicroTrans, hfl])
    rw [HeadDir.move_stay] at h1; exact ⟨h1.1, h1.2⟩
  · have hpos : 0 < f := Nat.pos_of_ne_zero hf
    have h1 := step_limit_const M input hL (.limCollect ⟨0, hpos⟩ (fun _ ↦ false)) .right
      (by simp [tcmMicroTrans, hpos])
    have h1' := h1.1; rw [HeadDir.move_right] at h1'
    have h2 := limCollect_run M input tracks flags (f - 1) 0 hpos (by omega)
      (fun _ ↦ false) (fun j hj ↦ (Nat.not_lt_zero j.val hj).elim) h1'
    rw [Nat.sub_zero] at h2
    have h12 := h1.trans h2
    have htot := h12.trans (rewind_run M input (.ready (M.limDispatch flags)) f h12.1)
    have hsteps : 1 + f + (f + 1) = limDispatchSteps f := by
      rw [limDispatchSteps_def, ite_eq_right (fun h ↦ absurd h hf)]; omega
    rw [hsteps] at htot; exact ⟨htot.1, htot.2⟩
end TCMMachine
end InstructionSemantics

section Witnesses
namespace TCMMachine
/-- Non-vacuity witness: `TCMMachine 1 1 Bool` reaches a matching ready state on `unaryTape 0`. -/
theorem exists_matches :
    ∃ (M : TCMMachine 1 1 Bool) (α : Ordinal.{0}) (q : Bool)
      (tracks : Fin 1 → ℕ → Bool) (flags : Fin 1 → Bool),
      M.Matches (unaryTape 0) α q tracks flags := by
  let M : TCMMachine 1 1 Bool := ⟨false, fun _ ↦ .halt 0, fun _ ↦ false⟩
  obtain ⟨t₀, _, _, hM⟩ := M.exists_nat_startup 0; exact ⟨M, t₀, M.init, _, _, hM⟩
/-- Non-tautology witness: at stage $0$, `M.toITTM3` is in `.bootCheck0` rather than
`tcmReadyState q`, so `M.Matches` fails at stage $0$. -/
theorem not_matches_zero {N f : ℕ} [NeZero N] {Q : Type} [Fintype Q]
    (M : TCMMachine N f Q) (input : ℕ → Bool) (q : Q)
    (tracks : Fin N → ℕ → Bool) (flags : Fin f → Bool) :
    ¬ M.Matches input 0 q tracks flags := fun h ↦ by
  have hs := h.state_eq
  rw [ITTM3.evalConfig_zero, ITTM3.initConfig_state, toITTM3_initState, tcmReadyState_def,
    tcmWork_inj] at hs; cases hs
/-- Negative witness exhibiting a concrete stage on `TCMMachine 1 1 Bool` where `Matches` fails. -/
theorem exists_not_matches :
    ∃ (M : TCMMachine 1 1 Bool) (α : Ordinal.{0}) (q : Bool)
      (tracks : Fin 1 → ℕ → Bool) (flags : Fin 1 → Bool),
      ¬ M.Matches (unaryTape 0) α q tracks flags :=
  ⟨⟨false, fun _ ↦ .halt 0, fun _ ↦ false⟩, 0, false, fun _ _ ↦ false, fun _ ↦ false,
    not_matches_zero _ _ _ _ _⟩
end TCMMachine
end Witnesses
