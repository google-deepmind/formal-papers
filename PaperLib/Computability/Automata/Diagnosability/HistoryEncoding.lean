module

public import PaperLib.Computability.Automata.Diagnosability.Encoding
public import PaperLib.Computability.Complexity.CookLevin.SpaceSimulation

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computation-History Alphabet, Block Encoding, and Factored History DFAs

Defines the computation-history token alphabet (`HistoryDFA.HistToken`), fixed-width configuration
block encoding (`HistoryDFA.encodeCfgBlock`, `HistoryDFA.encodeTrace`), and the factored
computation-history DFA family (`HistoryDFA.buildHistoryDFAFamily`) for compiled finite multi-stack
Turing machines (`Computability.MicroCompiled`), together with single-block transition lemmas.

## Main declarations

- `HistoryDFA.HistToken`, `HistoryDFA.HistCfg`, `HistoryDFA.histSymCount`,
  `HistoryDFA.histBlockLen`, `HistoryDFA.histStateMod`, `HistoryDFA.decodeHistToken`,
  `HistoryDFA.encodeHistToken`, `HistoryDFA.histDelim`, `HistoryDFA.blockGet`,
  `HistoryDFA.cfgTokenAt`, `HistoryDFA.encodeCfgBlock`, `HistoryDFA.encodeTrace`,
  `HistoryDFA.initBlockTokenAt`, `HistoryDFA.HistCode1`, `HistoryDFA.HistCode2`,
  `HistoryDFA.histCodeCount`, `HistoryDFA.stepCode0`, `HistoryDFA.stepCode1`,
  `HistoryDFA.stepCode2`, `HistoryDFA.buildHistoryDFAFamily`.
- `HistoryDFA.runCode0_initBlock`, `HistoryDFA.runCode0_stepBlock`,
  `HistoryDFA.runCode1_stepBlock`, `HistoryDFA.runCode2_stepBlock`.
-/

@[expose] public section

namespace HistoryDFA

open Computability Turing Diagnosability

/-! ### Section 1: Computation-History Alphabet and Block Encoding -/

section Encoding

variable {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool)

/-- Finite token alphabet for framed micro-machine computation histories. -/
inductive HistToken (nPC nσ C : ℕ) where
  | delim
  | opcNone
  | opcSome (pc : Fin nPC)
  | state (v : Fin nσ)
  | cellNone
  | cellSome (c : Fin C)
deriving DecidableEq

/-- Micro-machine configuration carrier specialized to `MicroCompiled tm`. -/
abbrev HistCfg (M : MicroCompiled tm) := MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C)

/-- Cardinality of the history token alphabet `HistToken M.nPC M.nσ M.C`. -/
def histSymCount (M : MicroCompiled tm) : ℕ := 1 + (M.nPC + 1) + M.nσ + (M.C + 1)

/-- Definitional unfolding of `HistoryDFA.histSymCount`. -/
lemma histSymCount_def (M : MicroCompiled tm) :
    histSymCount M = 1 + (M.nPC + 1) + M.nσ + (M.C + 1) := rfl

/-- Fixed token width of a single configuration block under stack-depth bound `B`. -/
def histBlockLen (M : MicroCompiled tm) (B : ℕ) : ℕ := 2 + M.nK * (B + 1)

/-- Definitional unfolding of `HistoryDFA.histBlockLen`. -/
lemma histBlockLen_def (M : MicroCompiled tm) (B : ℕ) : histBlockLen M B = 2 + M.nK * (B + 1) := rfl

/-- Block-position modulus `histBlockLen M B + 1` separating within-block offsets from `#`. -/
def histStateMod (M : MicroCompiled tm) (B : ℕ) : ℕ := histBlockLen M B + 1

/-- Definitional unfolding of `HistoryDFA.histStateMod`. -/
lemma histStateMod_def (M : MicroCompiled tm) (B : ℕ) :
    histStateMod M B = histBlockLen M B + 1 := rfl

/-- Words over the history token alphabet `Fin (histSymCount M)`. -/
abbrev HistWord (M : MicroCompiled tm) := List (Fin (histSymCount M))

/-- Positivity of `histSymCount M`. -/
lemma histSymCount_pos (M : MicroCompiled tm) : 0 < histSymCount M := by simp [histSymCount]

lemma histBlockLen_pos (M : MicroCompiled tm) (B : ℕ) : 0 < histBlockLen M B := by
  simp [histBlockLen]

lemma histStateMod_pos (M : MicroCompiled tm) (B : ℕ) : 0 < histStateMod M B := by
  simp [histStateMod]

/-- Decode a numeric token index `a : Fin (histSymCount M)` into `HistToken`. -/
def decodeHistToken (M : MicroCompiled tm) (a : Fin (histSymCount M)) :
    HistToken M.nPC M.nσ M.C :=
  if h0 : a.val = 0 then .delim
  else if h1 : a.val = 1 then .opcNone
  else if h2 : a.val < 2 + M.nPC then .opcSome ⟨a.val - 2, by omega⟩
  else if h3 : a.val < 2 + M.nPC + M.nσ then .state ⟨a.val - (2 + M.nPC), by omega⟩
  else if h4 : a.val = 2 + M.nPC + M.nσ then .cellNone
  else .cellSome ⟨a.val - (2 + M.nPC + M.nσ + 1), by
    have ha := a.isLt; dsimp only [histSymCount] at ha; omega⟩

/-- Encode a `HistToken` into `Fin (histSymCount M)`. -/
def encodeHistToken (M : MicroCompiled tm) :
    HistToken M.nPC M.nσ M.C → Fin (histSymCount M)
  | .delim => ⟨0, histSymCount_pos M⟩
  | .opcNone => ⟨1, by dsimp only [histSymCount]; omega⟩
  | .opcSome pc => ⟨2 + pc.val, by dsimp only [histSymCount]; omega⟩
  | .state v => ⟨2 + M.nPC + v.val, by dsimp only [histSymCount]; omega⟩
  | .cellNone => ⟨2 + M.nPC + M.nσ, by dsimp only [histSymCount]; omega⟩
  | .cellSome c => ⟨2 + M.nPC + M.nσ + 1 + c.val, by dsimp only [histSymCount]; omega⟩

/-- The block delimiter symbol `#` in `Fin (histSymCount M)`. -/
def histDelim (M : MicroCompiled tm) : Fin (histSymCount M) := encodeHistToken M .delim

/-- Definitional unfolding of `HistoryDFA.histDelim`. -/
lemma histDelim_def (M : MicroCompiled tm) : histDelim M = encodeHistToken M .delim := rfl

/-- Read the token at offset `pos` of `blk` (defaulting out-of-range offsets to `.delim`). -/
def blockGet (M : MicroCompiled tm) (blk : HistWord M) (pos : ℕ) :
    HistToken M.nPC M.nσ M.C :=
  decodeHistToken M (blk.getD pos (histDelim M))

@[simp]
lemma decodeHistToken_encodeHistToken (M : MicroCompiled tm)
    (t : HistToken M.nPC M.nσ M.C) : decodeHistToken M (encodeHistToken M t) = t := by
  cases t with
  | delim | opcNone | cellNone =>
    dsimp only [decodeHistToken, encodeHistToken]; split_ifs <;> first | rfl | omega
  | opcSome x | state x | cellSome x =>
    have hx := x.isLt; dsimp only [decodeHistToken, encodeHistToken]
    split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp only; omega))

@[simp]
lemma encodeHistToken_decodeHistToken (M : MicroCompiled tm)
    (a : Fin (histSymCount M)) : encodeHistToken M (decodeHistToken M a) = a := by
  dsimp only [decodeHistToken]; split_ifs <;> ext <;> simp [encodeHistToken] <;> omega

@[simp]
lemma decodeHistToken_histDelim (M : MicroCompiled tm) :
    decodeHistToken M (histDelim M) = .delim :=
  decodeHistToken_encodeHistToken M .delim

@[simp]
lemma blockGet_eq (M : MicroCompiled tm) (blk : HistWord M) (pos : ℕ)
    (hp : pos < blk.length) : blockGet M blk pos = decodeHistToken M (blk[pos]'hp) := by
  simp [blockGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

/-- Token at offset `pos` of the fixed-width block encoding of `cfg`. -/
def cfgTokenAt (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (pos : ℕ) :
    HistToken M.nPC M.nσ M.C :=
  if pos = 0 then match cfg.1 with | none => .opcNone | some pc => .opcSome pc
  else if pos = 1 then .state cfg.2.1
  else
    let idx := pos - 2
    if hk : idx / (B + 1) < M.nK then
      match (cfg.2.2 ⟨idx / (B + 1), hk⟩).reverse[idx % (B + 1)]? with
      | none => .cellNone | some c => .cellSome c
    else .cellNone

/-- Definitional unfolding of `HistoryDFA.cfgTokenAt`. -/
lemma cfgTokenAt_def (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (pos : ℕ) :
    cfgTokenAt M B cfg pos =
      if pos = 0 then match cfg.1 with | none => .opcNone | some pc => .opcSome pc
      else if pos = 1 then .state cfg.2.1
      else
        let idx := pos - 2
        if hk : idx / (B + 1) < M.nK then
          match (cfg.2.2 ⟨idx / (B + 1), hk⟩).reverse[idx % (B + 1)]? with
          | none => .cellNone | some c => .cellSome c
        else .cellNone := rfl

/-- Encode a micro-configuration `cfg` as a fixed-width token block of length `histBlockLen M B`. -/
def encodeCfgBlock (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) : HistWord M :=
  (List.range (histBlockLen M B)).map fun pos ↦ encodeHistToken M (cfgTokenAt M B cfg pos)

/-- Definitional unfolding of `HistoryDFA.encodeCfgBlock`. -/
lemma encodeCfgBlock_def (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) :
    encodeCfgBlock M B cfg =
      (List.range (histBlockLen M B)).map fun pos ↦ encodeHistToken M (cfgTokenAt M B cfg pos) :=
  rfl

@[simp]
lemma length_encodeCfgBlock (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) :
    (encodeCfgBlock M B cfg).length = histBlockLen M B := by simp [encodeCfgBlock]

lemma encodeCfgBlock_getElem (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M)
    (pos : ℕ) (hpos : pos < histBlockLen M B) :
    blockGet M (encodeCfgBlock M B cfg) pos = cfgTokenAt M B cfg pos := by
  rw [blockGet_eq _ _ pos (by simp only [length_encodeCfgBlock]; exact hpos)]
  simp only [encodeCfgBlock, List.getElem_map, List.getElem_range, decodeHistToken_encodeHistToken]

/-- Framed computation-history word `# blk_0 # blk_1 # ... #` for a configuration trace `cfgs`. -/
def encodeTrace (M : MicroCompiled tm) (B : ℕ) (cfgs : List (HistCfg M)) : HistWord M :=
  [histDelim M] ++ cfgs.flatMap fun c ↦ encodeCfgBlock M B c ++ [histDelim M]

/-- Definitional unfolding of `HistoryDFA.encodeTrace`. -/
lemma encodeTrace_def (M : MicroCompiled tm) (B : ℕ) (cfgs : List (HistCfg M)) :
    encodeTrace M B cfgs =
      [histDelim M] ++ cfgs.flatMap fun c ↦ encodeCfgBlock M B c ++ [histDelim M] := rfl

/-- Expected token at offset `pos` of the initial block for binary input `x`. -/
def initBlockTokenAt (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) :
    HistToken M.nPC M.nσ M.C :=
  if pos = 0 then .opcSome M.pcMain
  else if pos = 1 then .state M.vInit
  else
    let idx := pos - 2
    if idx / (B + 1) = (M.eK tm.k₀).val ∧ idx % (B + 1) < x.length then
      .cellSome (M.inSym (e₁.invFun (x.getD (x.length - 1 - idx % (B + 1)) false)))
    else .cellNone

/-- Definitional unfolding of `HistoryDFA.initBlockTokenAt`. -/
lemma initBlockTokenAt_def (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) :
    initBlockTokenAt e₁ M x B pos =
      if pos = 0 then .opcSome M.pcMain
      else if pos = 1 then .state M.vInit
      else
        let idx := pos - 2
        if idx / (B + 1) = (M.eK tm.k₀).val ∧ idx % (B + 1) < x.length then
          .cellSome (M.inSym (e₁.invFun (x.getD (x.length - 1 - idx % (B + 1)) false)))
        else .cellNone := rfl

private lemma div_lt_of_lt_mul {r n m : ℕ} (hm : 0 < m) (h : r < n * m) : r / m < n :=
  (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith)

private lemma mul_add_lt_mul {a b c d : ℕ} (ha : a < b) (hc : c < d) : c + d * a < d * b := by
  nlinarith

/-- `cfgTokenAt` on `M.initMicro (x.map e₁.invFun)` matches `initBlockTokenAt`. -/
lemma cfgTokenAt_initMicro (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ)
    (hpos : pos < histBlockLen M B) :
    cfgTokenAt M B (M.initMicro (x.map e₁.invFun)) pos = initBlockTokenAt e₁ M x B pos := by
  dsimp only [cfgTokenAt, initBlockTokenAt]
  rw [MicroCompiled.initMicro_def]
  by_cases hp0 : pos = 0; · simp [hp0]
  simp only [hp0, ↓reduceIte]; by_cases hp1 : pos = 1; · simp [hp1]
  simp only [hp1, ↓reduceIte]; dsimp only [histBlockLen] at hpos
  have hk : (pos - 2) / (B + 1) < M.nK := div_lt_of_lt_mul (Nat.succ_pos B) (by omega)
  rw [dite_eq_left hk]
  by_cases hkeq : (pos - 2) / (B + 1) = (M.eK tm.k₀).val
  · have hfin : (⟨(pos - 2) / (B + 1), hk⟩ : Fin M.nK) = M.eK tm.k₀ := Fin.ext hkeq
    rw [hfin, ite_eq_left rfl]
    by_cases hj : (pos - 2) % (B + 1) < x.length
    · simp only [hkeq, hj, and_self, ↓reduceIte]
      have hrev_lt : (pos - 2) % (B + 1) < ((x.map e₁.invFun).map M.inSym).reverse.length := by
        simp [hj]
      rw [List.getElem?_eq_getElem hrev_lt, List.getElem_reverse,
        List.getElem_map, List.getElem_map]
      simp only [List.length_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : x.length - 1 - (pos - 2) % (B + 1) < x.length),
        Option.getD_some]
    · simp only [hkeq, hj, and_false, ↓reduceIte]
      rw [List.getElem?_eq_none (by simp; omega)]
  · have hfin : (⟨(pos - 2) / (B + 1), hk⟩ : Fin M.nK) ≠ M.eK tm.k₀ :=
      fun h ↦ hkeq (congrArg Fin.val h)
    rw [ite_eq_right hfin]; simp [hkeq]

private def scanStackPrefix {nC : ℕ} (L : List (Fin nC)) (len : ℕ) : Option (Fin nC) :=
  (List.range len).foldl
    (fun acc j ↦ match L.reverse[j]? with | none => acc | some c => some c) none

private lemma foldl_head_scan {nC : ℕ} (L : List (Fin nC)) (B : ℕ) (hL : L.length ≤ B) :
    scanStackPrefix L (B + 1) = L.head? := by
  dsimp only [scanStackPrefix]
  have hgo : ∀ k : ℕ, (List.range k).foldl
      (fun a j ↦ match L.reverse[j]? with | none => a | some c => some c) none =
      if k = 0 then none else if k ≤ L.length then L.reverse[k - 1]? else L.head? := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · cases L <;> simp
      · simp only [show k ≠ 0 by omega, ↓reduceIte]
        by_cases hkL : k + 1 ≤ L.length
        · simp only [show k ≤ L.length by omega, hkL, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getElem?_eq_getElem (by simp; omega)]
        · rw [ite_eq_right hkL, List.getElem?_eq_none (by simp; omega)]
          by_cases hkL' : k ≤ L.length
          · simp only [hkL', ↓reduceIte]; obtain rfl : k = L.length := by omega
            cases L with | nil => simp at hk0 | cons _ _ => simp
          · simp [hkL']
  rw [hgo]; simp [show ¬ (B + 1 ≤ L.length) by omega]

private lemma cell_push_formula {nC : ℕ} (L : List (Fin nC)) (c : Fin nC) (j : ℕ) :
    ((c :: L).reverse)[j]? =
      match L.reverse[j]? with
      | some x => some x
      | none => if j = 0 ∨ (L.reverse[j - 1]?).isSome then some c else none := by
  rw [List.reverse_cons]
  by_cases hj : j < L.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_reverse]
    by_cases hjeq : j = L.length
    · subst hjeq; simp only [Nat.sub_self, List.getElem?_singleton]
      rcases Nat.eq_zero_or_pos L.length with hL0 | hL0
      · simp [hL0]
      · have hprev : (L.reverse[L.length - 1]?).isSome = true := by
          rw [List.getElem?_eq_getElem (by simp; omega)]; rfl
        simp [hprev]
    · have hj_gt : L.length < j := by omega
      have hnone2 : L.reverse[j]? = none :=
        List.getElem?_eq_none (by simp; omega)
      have hnone3 : L.reverse[j - 1]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [List.getElem?_singleton, ite_eq_right (by omega), hnone2, hnone3]
      simp [show j ≠ 0 by omega]

private lemma cell_pop_formula {nC : ℕ} (L : List (Fin nC)) (B j : ℕ)
    (hL : L.length ≤ B) (hj : j ≤ B) :
    (L.tail.reverse)[j]? =
      if j < B ∧ (L.reverse[j + 1]?).isSome then L.reverse[j]? else none := by
  cases L with
  | nil => simp
  | cons x xs =>
    simp only [List.tail_cons, List.reverse_cons, List.length_cons] at hL ⊢
    by_cases hj_lt : j < xs.length
    · have hnext : ((xs.reverse ++ [x])[j + 1]?).isSome = true := by
        rw [List.getElem?_eq_getElem (by simp; omega)]; rfl
      simp only [show j < B by omega, hnext, and_self, ↓reduceIte]
      rw [List.getElem?_append_left (by simp; omega)]
    · rw [List.getElem?_eq_none (by simp; omega)]
      have hnext : ((xs.reverse ++ [x])[j + 1]?).isSome = false := by
        rw [List.getElem?_eq_none (by simp; omega)]; rfl
      simp [hnext]

end Encoding

/-! ### Section 2: Factored Computation-History DFA Family -/

section HistoryDFAs

variable {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool)

/-- Finite control-register type of Automaton 1 (checking `microStepCtrl` across blocks). -/
abbrev HistCode1 (M : MicroCompiled tm) :=
  Fin 4 × (Option (Fin M.nPC) × Fin M.nσ) × (Option (Fin M.nPC) × Fin M.nσ × Option (Fin M.C))

/-- Finite control-register type of Cell Automaton `2 + idx` (checking `microStepStk`). -/
abbrev HistCode2 (M : MicroCompiled tm) :=
  Fin 4 × Option (Fin M.C) ×
    (Option (Fin M.nPC) × Fin M.nσ × Option (Fin M.C) × Option (Fin M.C) × Option (Fin M.C))

/-- Uniform upper bound on the finite control-register cardinalities across all automata. -/
noncomputable def histCodeCount (M : MicroCompiled tm) : ℕ :=
  max 6 (max (Fintype.card (HistCode1 M)) (Fintype.card (HistCode2 M)))

/-- Definitional unfolding of `HistoryDFA.histCodeCount`. -/
lemma histCodeCount_def (M : MicroCompiled tm) :
    histCodeCount M =
      max 6 (max (Fintype.card (HistCode1 M)) (Fintype.card (HistCode2 M))) := rfl

lemma six_le_histCodeCount (M : MicroCompiled tm) : 6 ≤ histCodeCount M := le_max_left _ _

lemma card_histCode1_le (M : MicroCompiled tm) :
    Fintype.card (HistCode1 M) ≤ histCodeCount M := (le_max_left _ _).trans (le_max_right _ _)

lemma card_histCode2_le (M : MicroCompiled tm) :
    Fintype.card (HistCode2 M) ≤ histCodeCount M := (le_max_right _ _).trans (le_max_right _ _)

/-- Transition step of Automaton 0 (block framing, initial configuration, space, and halting). -/
def stepCode0 (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (c : Fin 6)
    (tok : HistToken M.nPC M.nσ M.C) : ℕ × Fin 6 :=
  if c = 5 then (0, 5)
  else if pos = histBlockLen M B then
    match tok with
    | .delim => if c = 0 then (0, 1) else if c = 3 then (0, 3) else (0, 2)
    | _ => (0, 5)
  else if pos < histBlockLen M B then
    if c = 0 then (0, 5)
    else if c = 1 then if tok = initBlockTokenAt e₁ M x B pos then (pos + 1, 1) else (0, 5)
    else if pos = 0 then
      match tok with | .opcSome _ => (1, 2) | .opcNone => (1, 3) | _ => (0, 5)
    else if pos = 1 then match tok with | .state _ => (2, c) | _ => (0, 5)
    else
      let idx := pos - 2
      if idx % (B + 1) = B then match tok with | .cellNone => (pos + 1, c) | _ => (0, 5)
      else match tok with
        | .cellNone => (pos + 1, c)
        | .cellSome sym =>
          if idx / (B + 1) = (M.eK tm.k₁).val ∧ (c = 3 ∨ c = 4) then
            (pos + 1, if ((M.ev tm.k₁ sym).map e₂ == some true) then 4 else 3)
          else (pos + 1, c)
        | _ => (0, 5)
  else (0, 5)

/-- Accepting register predicate for Automaton 0. -/
def acceptCode0 (c : Fin 6) : Bool := c == 3

/-- Rejecting sink register for Automaton 1. -/
def sinkCode1 (M : MicroCompiled tm) : HistCode1 M :=
  (3, (none, M.vInit), (none, M.vInit, none))

/-- Initial control register for Automaton 1. -/
def initCode1 (M : MicroCompiled tm) : HistCode1 M :=
  (0, (none, M.vInit), (none, M.vInit, none))

/-- Stack index read by instruction `opc` (`peek` or `pop`), if any. -/
def readTargetStack (M : MicroCompiled tm) : Option (Fin M.nPC) → Option ℕ
  | none => none
  | some pc => match M.prog pc with | .peek k _ _ | .pop k _ _ => some k.val | _ => none

/-- Transition step of Automaton 1 (verifying `microStepCtrl` across consecutive blocks). -/
def stepCode1 (M : MicroCompiled tm) (B pos : ℕ) (c : HistCode1 M)
    (tok : HistToken M.nPC M.nσ M.C) : ℕ × HistCode1 M :=
  let (phase, exp, curOpc, curV, curHead) := c
  if phase = 3 then (0, sinkCode1 M)
  else if pos = histBlockLen M B then
    match tok with
    | .delim =>
      if phase = 0 then (0, (1, exp, (none, M.vInit, none)))
      else (0, (2, microStepCtrl M.prog curOpc curV curHead, (none, M.vInit, none)))
    | _ => (0, sinkCode1 M)
  else if pos < histBlockLen M B then
    if phase = 0 then (0, sinkCode1 M)
    else if pos = 0 then
      match tok with
      | .opcNone =>
        if phase = 1 ∨ none = exp.1 then (1, (phase, exp, (none, curV, none))) else (0, sinkCode1 M)
      | .opcSome pc =>
        if phase = 1 ∨ some pc = exp.1 then (1, (phase, exp, (some pc, curV, none)))
        else (0, sinkCode1 M)
      | _ => (0, sinkCode1 M)
    else if pos = 1 then
      match tok with
      | .state v =>
        if phase = 1 ∨ v = exp.2 then (2, (phase, exp, (curOpc, v, none))) else (0, sinkCode1 M)
      | _ => (0, sinkCode1 M)
    else
      match tok with
      | .cellNone => (pos + 1, (phase, exp, (curOpc, curV, curHead)))
      | .cellSome sym =>
        let curHead' :=
          if readTargetStack M curOpc = some ((pos - 2) / (B + 1)) then some sym else curHead
        (pos + 1, (phase, exp, (curOpc, curV, curHead')))
      | _ => (0, sinkCode1 M)
  else (0, sinkCode1 M)

/-- Accepting register predicate for Automaton 1. -/
def acceptCode1 (M : MicroCompiled tm) (c : HistCode1 M) : Bool := c.1 == 2

/-- Rejecting sink register for Cell Automaton `2 + idx`. -/
def sinkCode2 (M : MicroCompiled tm) : HistCode2 M :=
  (3, none, (none, M.vInit, none, none, none))

/-- Initial control register for Cell Automaton `2 + idx`. -/
def initCode2 (M : MicroCompiled tm) : HistCode2 M :=
  (0, none, (none, M.vInit, none, none, none))

/-- Local stack-cell transition at flattened cell index `idx` from three neighboring cells. -/
def computeNextCell (M : MicroCompiled tm) (idx B : ℕ) (opc : Option (Fin M.nPC))
    (v : Fin M.nσ) (cPrev cCur cNext : Option (Fin M.C)) : Option (Fin M.C) :=
  let k := idx / (B + 1); let j := idx % (B + 1)
  match opc with
  | none => cCur
  | some pc =>
    match M.prog pc with
    | .push k' f _ =>
      if k'.val = k then
        match cCur with
        | some x => some x
        | none => if j = 0 ∨ cPrev.isSome then some (f v) else none
      else cCur
    | .pop k' _ _ => if k'.val = k then if j < B ∧ cNext.isSome then cCur else none else cCur
    | _ => cCur

/-- Transition step of Cell Automaton `2 + idx` (verifying stack cell `idx` across blocks). -/
def stepCode2 (M : MicroCompiled tm) (B idx pos : ℕ) (c : HistCode2 M)
    (tok : HistToken M.nPC M.nσ M.C) : ℕ × HistCode2 M :=
  let (phase, expCell, curOpc, curV, cPrev, cCur, cNext) := c
  if phase = 3 then (0, sinkCode2 M)
  else if pos = histBlockLen M B then
    match tok with
    | .delim =>
      if phase = 0 then (0, (1, none, (none, M.vInit, none, none, none)))
      else (0, (2, computeNextCell M idx B curOpc curV cPrev cCur cNext,
        (none, M.vInit, none, none, none)))
    | _ => (0, sinkCode2 M)
  else if pos < histBlockLen M B then
    if phase = 0 then (0, sinkCode2 M)
    else if pos = 0 then
      match tok with
      | .opcNone => (1, (phase, expCell, (none, curV, none, none, none)))
      | .opcSome pc => (1, (phase, expCell, (some pc, curV, none, none, none)))
      | _ => (0, sinkCode2 M)
    else if pos = 1 then
      match tok with
      | .state v => (2, (phase, expCell, (curOpc, v, none, none, none)))
      | _ => (0, sinkCode2 M)
    else
      let j := idx % (B + 1)
      let cellOpt : Option (Option (Fin M.C)) :=
        match tok with | .cellNone => some none | .cellSome sym => some (some sym) | _ => none
      match cellOpt with
      | none => (0, sinkCode2 M)
      | some cellVal =>
        if phase = 2 ∧ pos = 2 + idx ∧ cellVal ≠ expCell then (0, sinkCode2 M)
        else
          let cPrev' := if 0 < j ∧ pos + 1 = 2 + idx then cellVal else cPrev
          let cCur' := if pos = 2 + idx then cellVal else cCur
          let cNext' := if j < B ∧ pos = 2 + idx + 1 then cellVal else cNext
          (pos + 1, (phase, expCell, (curOpc, curV, cPrev', cCur', cNext')))
  else (0, sinkCode2 M)

/-- Accepting register predicate for Cell Automaton `2 + idx`. -/
def acceptCode2 (M : MicroCompiled tm) (c : HistCode2 M) : Bool := c.1 == 2

lemma stepCode0_lt_mod (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (c : Fin 6)
    (tok : HistToken M.nPC M.nσ M.C) : (stepCode0 e₁ e₂ M x B pos c tok).1 < histStateMod M B := by
  dsimp only [stepCode0, histStateMod]; split_ifs <;> cases tok <;> dsimp only <;> omega

lemma stepCode1_lt_mod (M : MicroCompiled tm) (B pos : ℕ) (c : HistCode1 M)
    (tok : HistToken M.nPC M.nσ M.C) : (stepCode1 M B pos c tok).1 < histStateMod M B := by
  dsimp only [stepCode1, histStateMod]; cases tok <;> dsimp only <;> split_ifs <;> omega

lemma stepCode2_lt_mod (M : MicroCompiled tm) (B idx pos : ℕ) (c : HistCode2 M)
    (tok : HistToken M.nPC M.nσ M.C) : (stepCode2 M B idx pos c tok).1 < histStateMod M B := by
  dsimp only [stepCode2, histStateMod]; cases tok <;> dsimp only <;> split_ifs <;> omega

/-- Decode a raw natural-number token index `a` (defaulting out-of-range values to `.delim`). -/
def decodeHistTokenNat (M : MicroCompiled tm) (a : ℕ) : HistToken M.nPC M.nσ M.C :=
  if h : a < histSymCount M then decodeHistToken M ⟨a, h⟩ else .delim

@[simp]
lemma decodeHistTokenNat_fin (M : MicroCompiled tm) (a : Fin (histSymCount M)) :
    decodeHistTokenNat M a.val = decodeHistToken M a := by
  simp [decodeHistTokenNat, a.isLt]

/-- Complete DFA family checking valid non-accepting computation histories of `M` on `x`
within stack-depth bound `B`. -/
noncomputable def buildHistoryDFAFamily
    (M : MicroCompiled tm) (x : List Bool) (B : ℕ) : FinDFAFamily where
  numAutomata := histBlockLen M B
  nSymPred := histSymCount M - 1
  stateCount _ := histStateMod M B * histCodeCount M
  step i q a :=
    let P := histStateMod M B; let pos := q.val % P; let code := q.val / P
    let tok := decodeHistTokenNat M a.val
    let res : ℕ × ℕ :=
      if i.val = 0 then
        if hc : code < 6 then let r := stepCode0 e₁ e₂ M x B pos ⟨code, hc⟩ tok; (r.1, r.2.val)
        else (0, 5)
      else if i.val = 1 then
        let eC := Fintype.equivFin (HistCode1 M)
        if hc : code < Fintype.card (HistCode1 M) then
          let r := stepCode1 M B pos (eC.symm ⟨code, hc⟩) tok; (r.1, (eC r.2).val)
        else (0, (eC (sinkCode1 M)).val)
      else
        let eC := Fintype.equivFin (HistCode2 M)
        if hc : code < Fintype.card (HistCode2 M) then
          let r := stepCode2 M B (i.val - 2) pos (eC.symm ⟨code, hc⟩) tok; (r.1, (eC r.2).val)
        else (0, (eC (sinkCode2 M)).val)
    ⟨res.1 + P * res.2, by
      have hpos : res.1 < P := by
        dsimp only [res]; split_ifs
        · exact stepCode0_lt_mod e₁ e₂ M x B pos _ tok
        · exact histStateMod_pos M B
        · exact stepCode1_lt_mod M B pos _ tok
        · exact histStateMod_pos M B
        · exact stepCode2_lt_mod M B (i.val - 2) pos _ tok
        · exact histStateMod_pos M B
      have hcode : res.2 < histCodeCount M := by
        dsimp only [res]; split_ifs
        · exact (stepCode0 e₁ e₂ M x B pos _ tok).2.isLt.trans_le (six_le_histCodeCount M)
        · exact (by omega : 5 < 6).trans_le (six_le_histCodeCount M)
        · exact ((Fintype.equivFin (HistCode1 M) _).isLt).trans_le (card_histCode1_le M)
        · exact ((Fintype.equivFin (HistCode1 M) _).isLt).trans_le (card_histCode1_le M)
        · exact ((Fintype.equivFin (HistCode2 M) _).isLt).trans_le (card_histCode2_le M)
        · exact ((Fintype.equivFin (HistCode2 M) _).isLt).trans_le (card_histCode2_le M)
      exact mul_add_lt_mul hcode hpos⟩
  init i :=
    let P := histStateMod M B
    let c₀ : ℕ :=
      if i.val = 0 then 0
      else if i.val = 1 then (Fintype.equivFin (HistCode1 M) (initCode1 M)).val
      else (Fintype.equivFin (HistCode2 M) (initCode2 M)).val
    ⟨histBlockLen M B + P * c₀, by
      have hpos : histBlockLen M B < P := by simp [P, histStateMod]
      have hc₀ : c₀ < histCodeCount M := by
        dsimp only [c₀]; split_ifs
        · exact (by omega : 0 < 6).trans_le (six_le_histCodeCount M)
        · exact ((Fintype.equivFin (HistCode1 M) _).isLt).trans_le (card_histCode1_le M)
        · exact ((Fintype.equivFin (HistCode2 M) _).isLt).trans_le (card_histCode2_le M)
      exact mul_add_lt_mul hc₀ hpos⟩
  accept i q :=
    let P := histStateMod M B
    decide (q.val % P = 0) &&
      if i.val = 0 then if hc : q.val / P < 6 then acceptCode0 ⟨q.val / P, hc⟩ else false
      else if i.val = 1 then
        let eC := Fintype.equivFin (HistCode1 M)
        if hc : q.val / P < Fintype.card (HistCode1 M) then acceptCode1 M (eC.symm ⟨q.val / P, hc⟩)
        else false
      else
        let eC := Fintype.equivFin (HistCode2 M)
        if hc : q.val / P < Fintype.card (HistCode2 M) then acceptCode2 M (eC.symm ⟨q.val / P, hc⟩)
        else false

@[simp]
lemma buildHistoryDFAFamily_numAutomata (M : MicroCompiled tm) (x : List Bool) (B : ℕ) :
    (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata = histBlockLen M B := rfl

@[simp]
lemma buildHistoryDFAFamily_nSymPred (M : MicroCompiled tm) (x : List Bool) (B : ℕ) :
    (buildHistoryDFAFamily e₁ e₂ M x B).nSymPred = histSymCount M - 1 := rfl

@[simp]
lemma buildHistoryDFAFamily_stateCount (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (i : Fin (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata) :
    (buildHistoryDFAFamily e₁ e₂ M x B).stateCount i = histStateMod M B * histCodeCount M := rfl

/-- Definitional unfolding of `(buildHistoryDFAFamily e₁ e₂ M x B).step`. -/
lemma buildHistoryDFAFamily_step_def (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (i : Fin (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata)
    (q : Fin ((buildHistoryDFAFamily e₁ e₂ M x B).stateCount i))
    (a : Fin ((buildHistoryDFAFamily e₁ e₂ M x B).nSymPred + 1)) :
    ((buildHistoryDFAFamily e₁ e₂ M x B).step i q a).val =
      let P := histStateMod M B; let pos := q.val % P; let code := q.val / P
      let tok := decodeHistTokenNat M a.val
      let res : ℕ × ℕ :=
        if i.val = 0 then
          if hc : code < 6 then let r := stepCode0 e₁ e₂ M x B pos ⟨code, hc⟩ tok; (r.1, r.2.val)
          else (0, 5)
        else if i.val = 1 then
          let eC := Fintype.equivFin (HistCode1 M)
          if hc : code < Fintype.card (HistCode1 M) then
            let r := stepCode1 M B pos (eC.symm ⟨code, hc⟩) tok; (r.1, (eC r.2).val)
          else (0, (eC (sinkCode1 M)).val)
        else
          let eC := Fintype.equivFin (HistCode2 M)
          if hc : code < Fintype.card (HistCode2 M) then
            let r := stepCode2 M B (i.val - 2) pos (eC.symm ⟨code, hc⟩) tok; (r.1, (eC r.2).val)
          else (0, (eC (sinkCode2 M)).val)
      res.1 + P * res.2 := rfl

/-- Definitional unfolding of `(buildHistoryDFAFamily e₁ e₂ M x B).init`. -/
lemma buildHistoryDFAFamily_init_def (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (i : Fin (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata) :
    ((buildHistoryDFAFamily e₁ e₂ M x B).init i).val =
      let P := histStateMod M B
      let c₀ : ℕ :=
        if i.val = 0 then 0
        else if i.val = 1 then (Fintype.equivFin (HistCode1 M) (initCode1 M)).val
        else (Fintype.equivFin (HistCode2 M) (initCode2 M)).val
      histBlockLen M B + P * c₀ := rfl

/-- Definitional unfolding of `(buildHistoryDFAFamily e₁ e₂ M x B).accept`. -/
lemma buildHistoryDFAFamily_accept_def (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (i : Fin (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata)
    (q : Fin ((buildHistoryDFAFamily e₁ e₂ M x B).stateCount i)) :
    (buildHistoryDFAFamily e₁ e₂ M x B).accept i q =
      let P := histStateMod M B
      decide (q.val % P = 0) &&
        if i.val = 0 then if hc : q.val / P < 6 then acceptCode0 ⟨q.val / P, hc⟩ else false
        else if i.val = 1 then
          let eC := Fintype.equivFin (HistCode1 M)
          if hc : q.val / P < Fintype.card (HistCode1 M) then acceptCode1 M (eC.symm ⟨q.val / P,
            hc⟩)
          else false
        else
          let eC := Fintype.equivFin (HistCode2 M)
          if hc : q.val / P < Fintype.card (HistCode2 M) then acceptCode2 M (eC.symm ⟨q.val / P,
            hc⟩)
          else false := rfl

end HistoryDFAs

/-! ### Section 3: Run Execution and Single-Block Semantics -/

section SingleBlockRuns

variable {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool)

/-- Pack `(pos, code)` into a state index `Fin (histStateMod M B * histCodeCount M)`. -/
def encodeHistState (M : MicroCompiled tm) (B pos code : ℕ)
    (hpos : pos < histStateMod M B) (hcode : code < histCodeCount M) :
    Fin (histStateMod M B * histCodeCount M) :=
  ⟨pos + histStateMod M B * code, by
    have : code + 1 ≤ histCodeCount M := hcode; nlinarith⟩

@[simp]
lemma encodeHistState_mod (M : MicroCompiled tm) (B pos code : ℕ)
    (hpos : pos < histStateMod M B) (hcode : code < histCodeCount M) :
    (encodeHistState M B pos code hpos hcode).val % histStateMod M B = pos := by
  dsimp only [encodeHistState]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos]

@[simp]
lemma encodeHistState_div (M : MicroCompiled tm) (B pos code : ℕ)
    (hpos : pos < histStateMod M B) (hcode : code < histCodeCount M) :
    (encodeHistState M B pos code hpos hcode).val / histStateMod M B = code := by
  dsimp only [encodeHistState]
  rw [Nat.add_mul_div_left _ _ (histStateMod_pos M B), Nat.div_eq_of_lt hpos, Nat.zero_add]

/-- Iterated transition of Automaton 0 over a token word `HistWord M`. -/
def runCode0 (M : MicroCompiled tm) (x : List Bool) (B : ℕ) :
    ℕ → Fin 6 → HistWord M → ℕ × Fin 6
  | pos, c, [] => (pos, c)
  | pos, c, a :: w =>
    let r := stepCode0 e₁ e₂ M x B pos c (decodeHistToken M a); runCode0 M x B r.1 r.2 w

/-- Iterated transition of Automaton 1 over a token word `HistWord M`. -/
def runCode1 (M : MicroCompiled tm) (B : ℕ) :
    ℕ → HistCode1 M → HistWord M → ℕ × HistCode1 M
  | pos, c, [] => (pos, c)
  | pos, c, a :: w =>
    let r := stepCode1 M B pos c (decodeHistToken M a); runCode1 M B r.1 r.2 w

/-- Iterated transition of Cell Automaton `2 + idx` over a token word `HistWord M`. -/
def runCode2 (M : MicroCompiled tm) (B idx : ℕ) :
    ℕ → HistCode2 M → HistWord M → ℕ × HistCode2 M
  | pos, c, [] => (pos, c)
  | pos, c, a :: w =>
    let r := stepCode2 M B idx pos c (decodeHistToken M a); runCode2 M B idx r.1 r.2 w

@[simp] lemma runCode0_nil (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (c : Fin 6) :
    runCode0 e₁ e₂ M x B pos c [] = (pos, c) := rfl

@[simp] lemma runCode0_cons (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (c : Fin 6)
    (a : Fin (histSymCount M)) (w : HistWord M) :
    runCode0 e₁ e₂ M x B pos c (a :: w) =
      let r := stepCode0 e₁ e₂ M x B pos c (decodeHistToken M a)
      runCode0 e₁ e₂ M x B r.1 r.2 w := rfl

@[simp] lemma runCode1_nil (M : MicroCompiled tm) (B pos : ℕ) (c : HistCode1 M) :
    runCode1 M B pos c [] = (pos, c) := rfl

@[simp] lemma runCode1_cons (M : MicroCompiled tm) (B pos : ℕ) (c : HistCode1 M)
    (a : Fin (histSymCount M)) (w : HistWord M) :
    runCode1 M B pos c (a :: w) =
      let r := stepCode1 M B pos c (decodeHistToken M a); runCode1 M B r.1 r.2 w := rfl

@[simp] lemma runCode2_nil (M : MicroCompiled tm) (B idx pos : ℕ) (c : HistCode2 M) :
    runCode2 M B idx pos c [] = (pos, c) := rfl

@[simp] lemma runCode2_cons (M : MicroCompiled tm) (B idx pos : ℕ) (c : HistCode2 M)
    (a : Fin (histSymCount M)) (w : HistWord M) :
    runCode2 M B idx pos c (a :: w) =
      let r := stepCode2 M B idx pos c (decodeHistToken M a); runCode2 M B idx r.1 r.2 w := rfl

@[simp] lemma runCode0_append (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (c : Fin 6)
    (w₁ w₂ : HistWord M) :
    runCode0 e₁ e₂ M x B pos c (w₁ ++ w₂) =
      let r := runCode0 e₁ e₂ M x B pos c w₁; runCode0 e₁ e₂ M x B r.1 r.2 w₂ := by
  induction w₁ generalizing pos c with | nil => rfl | cons _ _ ih => exact ih _ _

@[simp] lemma runCode1_append (M : MicroCompiled tm) (B pos : ℕ) (c : HistCode1 M)
    (w₁ w₂ : HistWord M) :
    runCode1 M B pos c (w₁ ++ w₂) =
      let r := runCode1 M B pos c w₁; runCode1 M B r.1 r.2 w₂ := by
  induction w₁ generalizing pos c with | nil => rfl | cons _ _ ih => exact ih _ _

@[simp] lemma runCode2_append (M : MicroCompiled tm) (B idx pos : ℕ) (c : HistCode2 M)
    (w₁ w₂ : HistWord M) :
    runCode2 M B idx pos c (w₁ ++ w₂) =
      let r := runCode2 M B idx pos c w₁; runCode2 M B idx r.1 r.2 w₂ := by
  induction w₁ generalizing pos c with | nil => rfl | cons _ _ ih => exact ih _ _

/-- Cast a `HistWord M` into the DFA family alphabet `Fin ((histSymCount M - 1) + 1)`. -/
def toDFAWord (M : MicroCompiled tm) (w : HistWord M) :
    List (Fin ((histSymCount M - 1) + 1)) :=
  w.map fun a ↦ ⟨a.val, by have ha := a.isLt; have := histSymCount_pos M; omega⟩

@[simp] lemma toDFAWord_nil (M : MicroCompiled tm) : toDFAWord M [] = [] := rfl

@[simp] lemma toDFAWord_cons (M : MicroCompiled tm) (a : Fin (histSymCount M)) (w : HistWord M) :
    toDFAWord M (a :: w) =
      ⟨a.val, by have ha := a.isLt; have := histSymCount_pos M; omega⟩ :: toDFAWord M w := rfl

lemma runCode0_lt_mod (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ)
    (hpos : pos < histStateMod M B) (c : Fin 6) (w : HistWord M) :
    (runCode0 e₁ e₂ M x B pos c w).1 < histStateMod M B := by
  induction w generalizing pos c with
  | nil => exact hpos | cons _ _ ih => exact ih _ (stepCode0_lt_mod e₁ e₂ M x B pos c _) _

lemma runCode1_lt_mod (M : MicroCompiled tm) (B pos : ℕ)
    (hpos : pos < histStateMod M B) (c : HistCode1 M) (w : HistWord M) :
    (runCode1 M B pos c w).1 < histStateMod M B := by
  induction w generalizing pos c with
  | nil => exact hpos | cons _ _ ih => exact ih _ (stepCode1_lt_mod M B pos c _) _

lemma runCode2_lt_mod (M : MicroCompiled tm) (B idx pos : ℕ)
    (hpos : pos < histStateMod M B) (c : HistCode2 M) (w : HistWord M) :
    (runCode2 M B idx pos c w).1 < histStateMod M B := by
  induction w generalizing pos c with
  | nil => exact hpos | cons _ _ ih => exact ih _ (stepCode2_lt_mod M B idx pos c _) _

/-- Execution of Automaton 0 in `buildHistoryDFAFamily` matches `runCode0`. -/
lemma historyDFA_run_zero (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (h0 : 0 < histBlockLen M B) (pos : ℕ) (hpos : pos < histStateMod M B)
    (c : Fin 6) (w : HistWord M) :
    (buildHistoryDFAFamily e₁ e₂ M x B).run ⟨0, h0⟩
      (encodeHistState M B pos c.val hpos (c.isLt.trans_le (six_le_histCodeCount M)))
      (toDFAWord M w) =
      encodeHistState M B (runCode0 e₁ e₂ M x B pos c w).1 (runCode0 e₁ e₂ M x B pos c w).2.val
        (runCode0_lt_mod e₁ e₂ M x B pos hpos c w)
        ((runCode0 e₁ e₂ M x B pos c w).2.isLt.trans_le (six_le_histCodeCount M)) := by
  induction w generalizing pos c with
  | nil => rfl
  | cons a w ih =>
    simp only [toDFAWord_cons]
    have ha_lt : a.val < histSymCount M := by
      have ha := a.isLt; have := histSymCount_pos M; omega
    have hstep : (buildHistoryDFAFamily e₁ e₂ M x B).step ⟨0, h0⟩
        (encodeHistState M B pos c.val hpos (c.isLt.trans_le (six_le_histCodeCount M)))
        ⟨a.val, ha_lt⟩ =
        encodeHistState M B (stepCode0 e₁ e₂ M x B pos c (decodeHistToken M a)).1
          (stepCode0 e₁ e₂ M x B pos c (decodeHistToken M a)).2.val
          (stepCode0_lt_mod e₁ e₂ M x B pos c _)
          ((stepCode0 e₁ e₂ M x B pos c _).2.isLt.trans_le (six_le_histCodeCount M)) := by
      ext; dsimp only [buildHistoryDFAFamily, encodeHistState]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos,
        Nat.add_mul_div_left _ _ (histStateMod_pos M B), Nat.div_eq_of_lt hpos, Nat.zero_add]
      simp [c.isLt]
    exact (congrArg (fun q ↦ (buildHistoryDFAFamily e₁ e₂ M x B).run ⟨0, h0⟩ q (toDFAWord M w))
      hstep).trans (ih _ _ _)

/-- Execution of Automaton 1 in `buildHistoryDFAFamily` matches `runCode1`. -/
lemma historyDFA_run_one (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (h1 : 1 < histBlockLen M B) (pos : ℕ) (hpos : pos < histStateMod M B)
    (c : HistCode1 M) (w : HistWord M) :
    let eC := Fintype.equivFin (HistCode1 M)
    (buildHistoryDFAFamily e₁ e₂ M x B).run ⟨1, h1⟩
      (encodeHistState M B pos (eC c).val hpos ((eC c).isLt.trans_le (card_histCode1_le M)))
      (toDFAWord M w) =
      encodeHistState M B (runCode1 M B pos c w).1 (eC (runCode1 M B pos c w).2).val
        (runCode1_lt_mod M B pos hpos c w)
        (((eC (runCode1 M B pos c w).2).isLt).trans_le (card_histCode1_le M)) := by
  dsimp only; let eC := Fintype.equivFin (HistCode1 M)
  induction w generalizing pos c with
  | nil => rfl
  | cons a w ih =>
    simp only [toDFAWord_cons]
    have ha_lt : a.val < histSymCount M := by
      have ha := a.isLt; have := histSymCount_pos M; omega
    have hstep : (buildHistoryDFAFamily e₁ e₂ M x B).step ⟨1, h1⟩
        (encodeHistState M B pos (eC c).val hpos ((eC c).isLt.trans_le (card_histCode1_le M)))
        ⟨a.val, ha_lt⟩ =
        encodeHistState M B (stepCode1 M B pos c (decodeHistToken M a)).1
          (eC (stepCode1 M B pos c (decodeHistToken M a)).2).val
          (stepCode1_lt_mod M B pos c _)
          (((eC (stepCode1 M B pos c _).2).isLt).trans_le (card_histCode1_le M)) := by
      ext; dsimp only [buildHistoryDFAFamily, encodeHistState]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos,
        Nat.add_mul_div_left _ _ (histStateMod_pos M B), Nat.div_eq_of_lt hpos, Nat.zero_add]
      simp only [one_ne_zero, ↓reduceIte, dite_eq_left (eC c).isLt, Fin.eta, eC,
        Equiv.symm_apply_apply, decodeHistTokenNat_fin]
    exact (congrArg (fun q ↦ (buildHistoryDFAFamily e₁ e₂ M x B).run ⟨1, h1⟩ q (toDFAWord M w))
      hstep).trans (ih _ _ _)

/-- Execution of Cell Automaton `2 + idx` in `buildHistoryDFAFamily` matches `runCode2`. -/
lemma historyDFA_run_cell (M : MicroCompiled tm) (x : List Bool) (B idx : ℕ)
    (hi : 2 + idx < histBlockLen M B) (pos : ℕ) (hpos : pos < histStateMod M B)
    (c : HistCode2 M) (w : HistWord M) :
    let eC := Fintype.equivFin (HistCode2 M)
    (buildHistoryDFAFamily e₁ e₂ M x B).run ⟨2 + idx, hi⟩
      (encodeHistState M B pos (eC c).val hpos ((eC c).isLt.trans_le (card_histCode2_le M)))
      (toDFAWord M w) =
      encodeHistState M B (runCode2 M B idx pos c w).1 (eC (runCode2 M B idx pos c w).2).val
        (runCode2_lt_mod M B idx pos hpos c w)
        (((eC (runCode2 M B idx pos c w).2).isLt).trans_le (card_histCode2_le M)) := by
  dsimp only; let eC := Fintype.equivFin (HistCode2 M)
  induction w generalizing pos c with
  | nil => rfl
  | cons a w ih =>
    simp only [toDFAWord_cons]
    have ha_lt : a.val < histSymCount M := by
      have ha := a.isLt; have := histSymCount_pos M; omega
    have hstep : (buildHistoryDFAFamily e₁ e₂ M x B).step ⟨2 + idx, hi⟩
        (encodeHistState M B pos (eC c).val hpos ((eC c).isLt.trans_le (card_histCode2_le M)))
        ⟨a.val, ha_lt⟩ =
        encodeHistState M B (stepCode2 M B idx pos c (decodeHistToken M a)).1
          (eC (stepCode2 M B idx pos c (decodeHistToken M a)).2).val
          (stepCode2_lt_mod M B idx pos c _)
          (((eC (stepCode2 M B idx pos c _).2).isLt).trans_le (card_histCode2_le M)) := by
      ext; dsimp only [buildHistoryDFAFamily, encodeHistState]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos,
        Nat.add_mul_div_left _ _ (histStateMod_pos M B), Nat.div_eq_of_lt hpos, Nat.zero_add]
      simp only [show 2 + idx ≠ 0 by omega, show 2 + idx ≠ 1 by omega, ↓reduceIte,
        dite_eq_left (eC c).isLt, Fin.eta, eC, Equiv.symm_apply_apply, decodeHistTokenNat_fin,
        Nat.add_sub_cancel_left]
    exact (congrArg (fun q ↦ (buildHistoryDFAFamily e₁ e₂ M x B).run ⟨2 + idx, hi⟩ q
      (toDFAWord M w)) hstep).trans (ih _ _ _)

lemma runCode0_sink_eq (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ)
    (w : HistWord M) (hw : w ≠ []) : runCode0 e₁ e₂ M x B pos 5 w = (0, 5) := by
  induction w generalizing pos with
  | nil => exact absurd rfl hw
  | cons _ w ih =>
    simp only [runCode0_cons, stepCode0, ↓reduceIte]
    cases w with | nil => rfl | cons _ _ => exact ih 0 (by simp)

lemma runCode0_sink_snd (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (w : HistWord M) :
    (runCode0 e₁ e₂ M x B pos 5 w).2 = 5 := by
  cases w with
  | nil => rfl | cons _ _ => exact congrArg Prod.snd (runCode0_sink_eq e₁ e₂ _ _ _ _ _ (by simp))

lemma runCode1_sink_eq (M : MicroCompiled tm) (B pos : ℕ) (c : HistCode1 M)
    (hc : c.1 = 3) (w : HistWord M) (hw : w ≠ []) : runCode1 M B pos c w = (0, sinkCode1 M) := by
  induction w generalizing pos c with
  | nil => exact absurd rfl hw
  | cons _ w ih =>
    simp only [runCode1_cons, stepCode1, hc, ↓reduceIte]
    cases w with | nil => rfl | cons _ _ => exact ih 0 (sinkCode1 M) rfl (by simp)

lemma runCode1_sink_phase (M : MicroCompiled tm) (B pos : ℕ) (c : HistCode1 M)
    (hc : c.1 = 3) (w : HistWord M) : (runCode1 M B pos c w).2.1 = 3 := by
  cases w with
  | nil => exact hc | cons _ _ => rw [runCode1_sink_eq M B pos c hc _ (by simp)]; rfl

lemma runCode2_sink_eq (M : MicroCompiled tm) (B idx pos : ℕ) (c : HistCode2 M)
    (hc : c.1 = 3) (w : HistWord M) (hw : w ≠ []) :
    runCode2 M B idx pos c w = (0, sinkCode2 M) := by
  induction w generalizing pos c with
  | nil => exact absurd rfl hw
  | cons _ w ih =>
    simp only [runCode2_cons, stepCode2, hc, ↓reduceIte]
    cases w with | nil => rfl | cons _ _ => exact ih 0 (sinkCode2 M) rfl (by simp)

lemma runCode2_sink_phase (M : MicroCompiled tm) (B idx pos : ℕ) (c : HistCode2 M)
    (hc : c.1 = 3) (w : HistWord M) : (runCode2 M B idx pos c w).2.1 = 3 := by
  cases w with
  | nil => exact hc | cons _ _ => rw [runCode2_sink_eq M B idx pos c hc _ (by simp)]; rfl

/-- Prefix of length `m` of the encoded configuration block for `cfg`. -/
def cfgPrefix (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (m : ℕ) : HistWord M :=
  (List.range m).map fun pos ↦ encodeHistToken M (cfgTokenAt M B cfg pos)

lemma cfgPrefix_succ (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (m : ℕ) :
    cfgPrefix M B cfg (m + 1) =
      cfgPrefix M B cfg m ++ [encodeHistToken M (cfgTokenAt M B cfg m)] := by
  simp [cfgPrefix, List.range_succ]

lemma cfgPrefix_two (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) :
    cfgPrefix M B cfg 2 =
      [encodeHistToken M (cfgTokenAt M B cfg 0), encodeHistToken M (cfgTokenAt M B cfg 1)] := by
  simp [cfgPrefix, List.range_succ]

lemma encodeCfgBlock_split (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M)
    (m : ℕ) (hm : m ≤ histBlockLen M B) :
    encodeCfgBlock M B cfg ++ [histDelim M] =
      cfgPrefix M B cfg m ++
        ((List.range (histBlockLen M B - m)).map
          (fun r ↦ encodeHistToken M (cfgTokenAt M B cfg (m + r))) ++ [histDelim M]) := by
  have hlen : histBlockLen M B = m + (histBlockLen M B - m) := by omega
  simp only [encodeCfgBlock, cfgPrefix, histDelim]
  rw [hlen, List.range_add]
  simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]

/-- Output register of Automaton 0 after scanning a single valid configuration block `cfg`. -/
def outAcceptCode (M : MicroCompiled tm) (cfg : HistCfg M) : Fin 6 :=
  if cfg.1.isSome then 2
  else if ((cfg.2.2 (M.eK tm.k₁)).head?.bind (M.ev tm.k₁)).map e₂ == some true then 4
  else 3

private lemma foldl_cell_scan_step {nC : ℕ} (L : List (Fin nC)) (B k r : ℕ) (hL : L.length ≤ B) :
    scanStackPrefix L (min (r + 1 + 2 - (2 + k * (B + 1))) (B + 1)) =
    let acc := scanStackPrefix L (min (r + 2 - (2 + k * (B + 1))) (B + 1))
    if r / (B + 1) = k ∧ r % (B + 1) ≠ B then
      match L.reverse[r % (B + 1)]? with | none => acc | some c => some c
    else acc := by
  dsimp only [scanStackPrefix]
  have hdm := Nat.div_add_mod r (B + 1); have hm := Nat.mul_comm (B + 1) (r / (B + 1))
  rw [hm] at hdm
  have hj_lt : r % (B + 1) < B + 1 := Nat.mod_lt _ (Nat.succ_pos B)
  by_cases hkeq : r / (B + 1) = k
  · by_cases hjB : r % (B + 1) = B
    · rw [hkeq, hjB] at hdm
      have h1 : min (r + 2 - (2 + k * (B + 1))) (B + 1) = B := by
        simp only [min_def]; split_ifs <;> omega
      have h2 : min (r + 1 + 2 - (2 + k * (B + 1))) (B + 1) = B + 1 := by
        simp only [min_def]; split_ifs <;> omega
      have hnone : L.reverse[B]? = none := List.getElem?_eq_none (by simp; omega)
      simp [hkeq, hjB, h1, h2, List.range_succ, List.foldl_append, hnone]
    · subst hkeq
      have h1 : min (r + 2 - (2 + (r / (B + 1)) * (B + 1))) (B + 1) = r % (B + 1) := by
        simp only [min_def]; split_ifs <;> omega
      have h2 : min (r + 1 + 2 - (2 + (r / (B + 1)) * (B + 1))) (B + 1) = r % (B + 1) + 1 := by
        simp only [min_def]; split_ifs <;> omega
      simp [hjB, h1, h2, List.range_succ, List.foldl_append]
  · have hmin : min (r + 1 + 2 - (2 + k * (B + 1))) (B + 1) =
        min (r + 2 - (2 + k * (B + 1))) (B + 1) := by
      rcases Nat.lt_or_gt_of_ne hkeq with hlt | hgt
      · have hle1 : (r / (B + 1) + 1) * (B + 1) ≤ k * (B + 1) := Nat.mul_le_mul_right _ hlt
        have hsucc : (r / (B + 1) + 1) * (B + 1) = r / (B + 1) * (B + 1) + (B + 1) := by ring
        simp only [min_def]; split_ifs <;> omega
      · have hle1 : (k + 1) * (B + 1) ≤ r / (B + 1) * (B + 1) := Nat.mul_le_mul_right _ hgt
        have hsucc : (k + 1) * (B + 1) = k * (B + 1) + (B + 1) := by ring
        simp only [min_def]; split_ifs <;> omega
    simp [hkeq, hmin]

/-- Automaton 0 accepts the initial configuration block from register `1` and advances to `2`. -/
theorem runCode0_initBlock (M : MicroCompiled tm) (x : List Bool) (B : ℕ) :
    runCode0 e₁ e₂ M x B 0 1
      (encodeCfgBlock M B (M.initMicro (x.map e₁.invFun)) ++ [histDelim M]) = (0, 2) := by
  have hpref : ∀ m ≤ histBlockLen M B,
      runCode0 e₁ e₂ M x B 0 1 (cfgPrefix M B (M.initMicro (x.map e₁.invFun)) m) = (m, 1) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; rw [cfgPrefix_succ, runCode0_append, ih (by omega)]
      simp only [runCode0_cons, runCode0_nil, decodeHistToken_encodeHistToken, stepCode0,
        show (1 : Fin 6) ≠ 5 by decide, show m ≠ histBlockLen M B by omega,
        show m < histBlockLen M B by omega, show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte,
        cfgTokenAt_initMicro e₁ M x B m (by omega)]
  rw [show encodeCfgBlock M B (M.initMicro (x.map e₁.invFun)) =
      cfgPrefix M B (M.initMicro (x.map e₁.invFun)) (histBlockLen M B) from rfl,
    runCode0_append, hpref _ le_rfl]
  simp [runCode0, stepCode0, histDelim]

private def step0PartialCode (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (r : ℕ) : Fin 6 :=
  if cfg.1.isSome then 2
  else
    let acc := scanStackPrefix (cfg.2.2 (M.eK tm.k₁))
      (min (r + 2 - (2 + (M.eK tm.k₁).val * (B + 1))) (B + 1))
    if (acc.bind (M.ev tm.k₁)).map e₂ == some true then 4 else 3

private lemma step0PartialCode_ne_five (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (r : ℕ) :
    step0PartialCode e₂ M B cfg r ≠ 5 := by dsimp only [step0PartialCode]; split_ifs <;> decide

private lemma step0PartialCode_ne_zero (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (r : ℕ) :
    step0PartialCode e₂ M B cfg r ≠ 0 := by dsimp only [step0PartialCode]; split_ifs <;> decide

private lemma step0PartialCode_ne_one (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (r : ℕ) :
    step0PartialCode e₂ M B cfg r ≠ 1 := by dsimp only [step0PartialCode]; split_ifs <;> decide

private lemma stepCode0_cell_step (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (cfg : HistCfg M) (hspace : ∀ k, (cfg.2.2 k).length ≤ B) (r : ℕ)
    (hr : r + 1 + 2 ≤ histBlockLen M B) :
    stepCode0 e₁ e₂ M x B (r + 2) (step0PartialCode e₂ M B cfg r) (cfgTokenAt M B cfg (r + 2)) =
      (r + 1 + 2, step0PartialCode e₂ M B cfg (r + 1)) := by
  have hk_lt : r / (B + 1) < M.nK :=
    div_lt_of_lt_mul (Nat.succ_pos B) (by dsimp only [histBlockLen] at hr; omega)
  simp only [stepCode0, step0PartialCode_ne_five, step0PartialCode_ne_zero, step0PartialCode_ne_one,
    show r + 2 ≠ histBlockLen M B by omega, show r + 2 < histBlockLen M B by omega,
    show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega, cfgTokenAt, Nat.add_sub_cancel_right,
    dite_eq_left hk_lt, ↓reduceIte]
  by_cases hjB : r % (B + 1) = B
  · have hnone : (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[B]? = none :=
      List.getElem?_eq_none (by simp; have := hspace ⟨r / (B + 1), hk_lt⟩; omega)
    simp only [hjB, ↓reduceIte, hnone]; dsimp only [step0PartialCode]
    rw [foldl_cell_scan_step (cfg.2.2 (M.eK tm.k₁)) B (M.eK tm.k₁).val r (hspace _)]
    simp [hjB]
  · simp only [hjB, ↓reduceIte]
    cases hcell : (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? with
    | none =>
      dsimp only [step0PartialCode]
      rw [foldl_cell_scan_step (cfg.2.2 (M.eK tm.k₁)) B (M.eK tm.k₁).val r (hspace _)]
      by_cases hopc : cfg.1.isSome
      · simp [hopc]
      · simp only [hopc]
        by_cases hkeq : r / (B + 1) = (M.eK tm.k₁).val
        · have hfin : (⟨r / (B + 1), hk_lt⟩ : Fin M.nK) = M.eK tm.k₁ := Fin.ext hkeq
          rw [hfin] at hcell; simp [hkeq, hcell, hjB]
        · simp [hkeq]
    | some sym =>
      dsimp only [step0PartialCode]
      rw [foldl_cell_scan_step (cfg.2.2 (M.eK tm.k₁)) B (M.eK tm.k₁).val r (hspace _)]
      by_cases hopc : cfg.1.isSome
      · simp [hopc]
      · simp only [hopc]
        by_cases hkeq : r / (B + 1) = (M.eK tm.k₁).val
        · have hfin : (⟨r / (B + 1), hk_lt⟩ : Fin M.nK) = M.eK tm.k₁ := Fin.ext hkeq
          rw [hfin] at hcell
          simp [hkeq, hcell, hjB]
        · simp [hkeq]

/-- Automaton 0 processes any space-valid configuration block into `3` iff `outAcceptCode = 3`
and into `2` otherwise. -/
theorem runCode0_stepBlock (M : MicroCompiled tm) (x : List Bool) (B : ℕ) (c : Fin 6)
    (hc : c = 2 ∨ c = 3 ∨ c = 4) (cfg : HistCfg M) (hspace : ∀ k, (cfg.2.2 k).length ≤ B) :
    runCode0 e₁ e₂ M x B 0 c (encodeCfgBlock M B cfg ++ [histDelim M]) =
      (0, if outAcceptCode e₂ M cfg = 3 then 3 else 2) := by
  have hc5 : c ≠ 5 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl | rfl <;> decide
  have hc1 : c ≠ 1 := by rcases hc with rfl | rfl | rfl <;> decide
  have h2 : runCode0 e₁ e₂ M x B 0 c (cfgPrefix M B cfg 2) =
      (2, step0PartialCode e₂ M B cfg 0) := by
    rw [cfgPrefix_two]; dsimp only [step0PartialCode]
    have hmin0 : min (2 - (2 + (M.eK tm.k₁).val * (B + 1))) (B + 1) = 0 := by omega
    have hL0 : (0 : ℕ) ≠ histBlockLen M B := by dsimp only [histBlockLen]; omega
    have hL0_lt : 0 < histBlockLen M B := by dsimp only [histBlockLen]; omega
    have hL1 : (1 : ℕ) ≠ histBlockLen M B := by dsimp only [histBlockLen]; omega
    have hL1_lt : 1 < histBlockLen M B := by dsimp only [histBlockLen]; omega
    rw [hmin0]
    rcases hopc : cfg.1 with _ | pc <;>
      simp [runCode0, stepCode0, cfgTokenAt, scanStackPrefix, hopc, hc5, hc0, hc1,
        hL0, hL0_lt, hL1, hL1_lt]
  have hpref : ∀ r, r + 2 ≤ histBlockLen M B →
      runCode0 e₁ e₂ M x B 0 c (cfgPrefix M B cfg (r + 2)) =
        (r + 2, step0PartialCode e₂ M B cfg r) := by
    intro r; induction r with
    | zero => intro _; exact h2
    | succ r ih =>
      intro hr
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, cfgPrefix_succ, runCode0_append, ih (by omega)]
      simp only [runCode0_cons, runCode0_nil, decodeHistToken_encodeHistToken]
      exact stepCode0_cell_step e₁ e₂ M x B cfg hspace r hr
  rw [show encodeCfgBlock M B cfg = cfgPrefix M B cfg (M.nK * (B + 1) + 2) by
        simp [encodeCfgBlock, cfgPrefix, histBlockLen, Nat.add_comm],
    runCode0_append, hpref _ (by dsimp only [histBlockLen]; omega)]
  have hfin_code : step0PartialCode e₂ M B cfg (M.nK * (B + 1)) = outAcceptCode e₂ M cfg := by
    dsimp only [step0PartialCode, outAcceptCode]
    by_cases hopc : cfg.1.isSome
    · simp only [hopc, ↓reduceIte]
    · simp only [hopc]
      have hk1 : (M.eK tm.k₁).val < M.nK := (M.eK tm.k₁).isLt
      have hmul : ((M.eK tm.k₁).val + 1) * (B + 1) ≤ M.nK * (B + 1) := Nat.mul_le_mul_right _ hk1
      have hsucc : ((M.eK tm.k₁).val + 1) * (B + 1) = (M.eK tm.k₁).val * (B + 1) + (B + 1) := by
        ring
      rw [min_eq_right (by omega), foldl_head_scan (cfg.2.2 (M.eK tm.k₁)) B (hspace _)]
  rw [hfin_code]
  have hne5 : outAcceptCode e₂ M cfg ≠ 5 := by dsimp only [outAcceptCode]; split_ifs <;> decide
  have hne0 : outAcceptCode e₂ M cfg ≠ 0 := by dsimp only [outAcceptCode]; split_ifs <;> decide
  simp only [runCode0, stepCode0, histDelim, decodeHistToken_encodeHistToken, hne5, hne0,
    show M.nK * (B + 1) + 2 = histBlockLen M B by dsimp only [histBlockLen]; omega, ↓reduceIte]
  split_ifs <;> rfl

private def step1HeadAt (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (r : ℕ) :
    Option (Fin M.C) :=
  match readTargetStack M cfg.1 with
  | none => none
  | some k => if hk : k < M.nK then
      scanStackPrefix (cfg.2.2 ⟨k, hk⟩) (min (r + 2 - (2 + k * (B + 1))) (B + 1))
    else none

private lemma stepCode1_cell_step (M : MicroCompiled tm) (B : ℕ) (phase : Fin 4)
    (hph : phase = 1 ∨ phase = 2) (exp : Option (Fin M.nPC) × Fin M.nσ)
    (cfg : HistCfg M) (hspace : ∀ k, (cfg.2.2 k).length ≤ B) (r : ℕ)
    (hr : r + 1 + 2 ≤ histBlockLen M B) :
    stepCode1 M B (r + 2) (phase, exp, (cfg.1, cfg.2.1, step1HeadAt M B cfg r))
      (cfgTokenAt M B cfg (r + 2)) =
      (r + 1 + 2, (phase, exp, (cfg.1, cfg.2.1, step1HeadAt M B cfg (r + 1)))) := by
  have hph3 : phase ≠ 3 := by rcases hph with rfl | rfl <;> decide
  have hph0 : phase ≠ 0 := by rcases hph with rfl | rfl <;> decide
  have hk_lt : r / (B + 1) < M.nK :=
    div_lt_of_lt_mul (Nat.succ_pos B) (by dsimp only [histBlockLen] at hr; omega)
  simp only [stepCode1, hph3, hph0, show r + 2 ≠ histBlockLen M B by omega,
    show r + 2 < histBlockLen M B by omega, show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega,
    cfgTokenAt, Nat.add_sub_cancel_right, dite_eq_left hk_lt, ↓reduceIte]
  have hstep_head : (match (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? with
      | none => (phase, exp, (cfg.1, cfg.2.1, step1HeadAt M B cfg r))
      | some sym => (phase, exp, (cfg.1, cfg.2.1,
          if readTargetStack M cfg.1 = some (r / (B + 1)) then some sym
          else step1HeadAt M B cfg r))) =
      (phase, exp, (cfg.1, cfg.2.1, step1HeadAt M B cfg (r + 1))) := by
    dsimp only [step1HeadAt]
    cases hrt : readTargetStack M cfg.1 with
    | none => cases (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? <;> rfl
    | some k =>
      by_cases hk : k < M.nK
      · simp only [hk, ↓reduceDIte]
        rw [foldl_cell_scan_step (cfg.2.2 ⟨k, hk⟩) B k r (hspace _)]
        by_cases hkeq : r / (B + 1) = k
        · subst hkeq
          by_cases hjB : r % (B + 1) = B
          · have hnone : (cfg.2.2 ⟨r / (B + 1), hk⟩).reverse[B]? = none :=
              List.getElem?_eq_none (by simp; have := hspace ⟨r / (B + 1), hk⟩; omega)
            simp [hjB, hnone]
          · simp only [hjB, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            cases (cfg.2.2 ⟨r / (B + 1), hk⟩).reverse[r % (B + 1)]? <;> simp
        · have hne : some k ≠ some (r / (B + 1)) := fun h ↦ hkeq (Option.some.inj h).symm
          simp only [hkeq, false_and, ↓reduceIte, ite_eq_right hne]
          cases (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? <;> rfl
      · simp only [hk, ↓reduceDIte]
        have hne : some k ≠ some (r / (B + 1)) := fun h ↦ hk (Option.some.inj h ▸ hk_lt)
        simp only [ite_eq_right hne]
        cases (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? <;> rfl
  cases hcell : (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? with
  | none => simpa [hcell] using hstep_head
  | some sym => simpa [hcell] using hstep_head

/-- Automaton 1 advances across a space-valid block `cfg` if `phase = 1` or
`(cfg.1, cfg.2.1) = exp`, computing the next expected `(opc, v)` via `microStepCtrl`. -/
theorem runCode1_stepBlock (M : MicroCompiled tm) (B : ℕ) (phase : Fin 4)
    (hph : phase = 1 ∨ phase = 2) (exp : Option (Fin M.nPC) × Fin M.nσ)
    (st : Option (Fin M.nPC) × Fin M.nσ × Option (Fin M.C))
    (cfg : HistCfg M) (hspace : ∀ k, (cfg.2.2 k).length ≤ B) :
    runCode1 M B 0 (phase, exp, st) (encodeCfgBlock M B cfg ++ [histDelim M]) =
      if phase = 1 ∨ (cfg.1, cfg.2.1) = exp then
        (0, (2, microStepCtrl M.prog cfg.1 cfg.2.1 (microReadHead M.prog cfg.1 cfg.2.2),
          (none, M.vInit, none)))
      else (0, sinkCode1 M) := by
  have hph3 : phase ≠ 3 := by rcases hph with rfl | rfl <;> decide
  have hph0 : phase ≠ 0 := by rcases hph with rfl | rfl <;> decide
  have hL0 : (0 : ℕ) ≠ histBlockLen M B := by dsimp only [histBlockLen]; omega
  have hL0_lt : 0 < histBlockLen M B := by dsimp only [histBlockLen]; omega
  have hL1 : (1 : ℕ) ≠ histBlockLen M B := by dsimp only [histBlockLen]; omega
  have hL1_lt : 1 < histBlockLen M B := by dsimp only [histBlockLen]; omega
  by_cases hok : phase = 1 ∨ (cfg.1, cfg.2.1) = exp
  · simp only [hok, ↓reduceIte]
    have h2 : runCode1 M B 0 (phase, exp, st) (cfgPrefix M B cfg 2) =
        (2, (phase, exp, (cfg.1, cfg.2.1, step1HeadAt M B cfg 0))) := by
      rw [cfgPrefix_two]
      have hopc_ok : phase = 1 ∨ cfg.1 = exp.1 := hok.imp id (congrArg Prod.fst)
      have hv_ok : phase = 1 ∨ cfg.2.1 = exp.2 := hok.imp id (congrArg Prod.snd)
      have h0 : step1HeadAt M B cfg 0 = none := by
        dsimp only [step1HeadAt]; cases readTargetStack M cfg.1 <;> simp [scanStackPrefix]
      rw [h0]; rcases hopc : cfg.1 with _ | pc <;> rw [hopc] at hopc_ok <;>
        simp [runCode1, stepCode1, cfgTokenAt, hopc, hopc_ok, hv_ok, hph3, hph0, hL0, hL0_lt,
          hL1, hL1_lt]
    have hpref : ∀ r, r + 2 ≤ histBlockLen M B →
        runCode1 M B 0 (phase, exp, st) (cfgPrefix M B cfg (r + 2)) =
          (r + 2, (phase, exp, (cfg.1, cfg.2.1, step1HeadAt M B cfg r))) := by
      intro r; induction r with
      | zero => intro _; exact h2
      | succ r ih =>
        intro hr
        rw [show r + 1 + 2 = (r + 2) + 1 by omega, cfgPrefix_succ, runCode1_append, ih (by omega)]
        simp only [runCode1_cons, runCode1_nil, decodeHistToken_encodeHistToken]
        exact stepCode1_cell_step M B phase hph exp cfg hspace r hr
    rw [show encodeCfgBlock M B cfg = cfgPrefix M B cfg (M.nK * (B + 1) + 2) by
          simp [encodeCfgBlock, cfgPrefix, histBlockLen, Nat.add_comm],
      runCode1_append, hpref _ (by dsimp only [histBlockLen]; omega)]
    simp only [show M.nK * (B + 1) + 2 = histBlockLen M B by dsimp only [histBlockLen]; omega,
      runCode1_cons, runCode1_nil, histDelim, decodeHistToken_encodeHistToken, stepCode1,
      hph3, hph0, ↓reduceIte]
    congr 3; dsimp only [step1HeadAt, readTargetStack]; rw [microReadHead_def]
    cases hopc : cfg.1 with
    | none => simp
    | some pc =>
      cases hprog : M.prog pc with
      | peek k f next | pop k f next =>
        simp only [hprog]
        have hmul : (k.val + 1) * (B + 1) ≤ M.nK * (B + 1) := Nat.mul_le_mul_right _ k.isLt
        have hsucc : (k.val + 1) * (B + 1) = k.val * (B + 1) + (B + 1) := by ring
        have hmin : min (M.nK * (B + 1) + 2 - (2 + k.val * (B + 1))) (B + 1) = B + 1 :=
          min_eq_right (by omega)
        rw [hmin]
        simp only [k.isLt, ↓reduceDIte]
        rw [foldl_head_scan (cfg.2.2 ⟨k.val, k.isLt⟩) B (hspace _)]
      | push _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp [hprog]
  · simp only [hok, ↓reduceIte]
    have hph2 : phase = 2 := by
      rcases hph with rfl | rfl
      · exact absurd (Or.inl rfl) hok
      · rfl
    subst hph2; have hne : (cfg.1, cfg.2.1) ≠ exp := fun h ↦ hok (Or.inr h)
    rw [encodeCfgBlock_split M B cfg 2 (by dsimp only [histBlockLen]; omega), runCode1_append,
      cfgPrefix_two]
    have h2 : runCode1 M B 0 (2, exp, st)
        [encodeHistToken M (cfgTokenAt M B cfg 0), encodeHistToken M (cfgTokenAt M B cfg 1)] =
        (0, sinkCode1 M) := by
      rcases exp with ⟨expOpc, expV⟩
      by_cases hopc_eq : cfg.1 = expOpc
      · have hv_ne : cfg.2.1 ≠ expV := fun hv ↦ hne (Prod.ext hopc_eq hv)
        rcases hopc : cfg.1 with _ | pc <;> rw [hopc] at hopc_eq <;> subst hopc_eq <;>
          simp [runCode1, stepCode1, cfgTokenAt, hopc, hv_ne, hL0, hL0_lt, hL1, hL1_lt]
      · rcases hopc : cfg.1 with _ | pc <;> rw [hopc] at hopc_eq <;>
          simp [runCode1, stepCode1, cfgTokenAt, hopc, hopc_eq, hL0, hL0_lt]
    rw [h2]; exact runCode1_sink_eq M B 0 (sinkCode1 M) rfl _ (by simp)

/-- Symbol stored at flattened stack-cell offset `idx` in `cfg` (`none` if blank or out of
range). -/
def cfgCellAt (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (idx : ℕ) : Option (Fin M.C) :=
  if hk : idx / (B + 1) < M.nK then (cfg.2.2 ⟨idx / (B + 1), hk⟩).reverse[idx % (B + 1)]?
  else none

private lemma div_sub_one_eq {idx B : ℕ} (h0 : 0 < idx % (B + 1)) :
    (idx - 1) / (B + 1) = idx / (B + 1) := by
  have hdm := Nat.div_add_mod idx (B + 1); have hm := Nat.mul_comm (B + 1) (idx / (B + 1))
  rw [hm] at hdm
  have hlt : idx % (B + 1) < B + 1 := Nat.mod_lt idx (by omega)
  have h1 : idx / (B + 1) * (B + 1) ≤ idx - 1 := by omega
  have h2 : idx - 1 ≤ idx / (B + 1) * (B + 1) + B := by omega
  exact (Nat.div_eq_iff (by omega : 0 < B + 1)).mpr ⟨h1, h2⟩

private lemma div_add_one_eq {idx B : ℕ} (hB : idx % (B + 1) < B) :
    (idx + 1) / (B + 1) = idx / (B + 1) := by
  have hdm := Nat.div_add_mod idx (B + 1); have hm := Nat.mul_comm (B + 1) (idx / (B + 1))
  rw [hm] at hdm
  exact (Nat.div_eq_iff (by omega : 0 < B + 1)).mpr ⟨by omega, by omega⟩

/-- `computeNextCell` on the neighbor cells of `cfg` at `idx` agrees with `cfgCellAt` after
`microStep M.prog cfg`. -/
lemma computeNextCell_eq_cfgCellAt (M : MicroCompiled tm) (B idx : ℕ)
    (hidx : idx < M.nK * (B + 1)) (cfg : HistCfg M) (hspace : ∀ k, (cfg.2.2 k).length ≤ B) :
    computeNextCell M idx B cfg.1 cfg.2.1
      (if 0 < idx % (B + 1) then cfgCellAt M B cfg (idx - 1) else none)
      (cfgCellAt M B cfg idx)
      (if idx % (B + 1) < B then cfgCellAt M B cfg (idx + 1) else none) =
      cfgCellAt M B (microStep M.prog cfg) idx := by
  have hk : idx / (B + 1) < M.nK := div_lt_of_lt_mul (Nat.succ_pos B) hidx
  have hmod_le : idx % (B + 1) ≤ B := Nat.le_of_lt_succ (Nat.mod_lt idx (by omega))
  have hdm := Nat.div_add_mod idx (B + 1); have hm := Nat.mul_comm (B + 1) (idx / (B + 1))
  rw [hm] at hdm
  have hprev : (if 0 < idx % (B + 1) then cfgCellAt M B cfg (idx - 1) else none) =
      if 0 < idx % (B + 1) then (cfg.2.2 ⟨idx / (B + 1), hk⟩).reverse[idx % (B + 1) - 1]?
      else none := by
    split_ifs with h0
    · have hd := div_sub_one_eq h0
      have hdm2 := Nat.div_add_mod (idx - 1) (B + 1); rw [hd, hm] at hdm2
      simp [cfgCellAt, hk, hd, show (idx - 1) % (B + 1) = idx % (B + 1) - 1 by omega]
    · rfl
  have hnext : (if idx % (B + 1) < B then cfgCellAt M B cfg (idx + 1) else none) =
      if idx % (B + 1) < B then (cfg.2.2 ⟨idx / (B + 1), hk⟩).reverse[idx % (B + 1) + 1]?
      else none := by
    split_ifs with hB
    · have hd := div_add_one_eq hB
      have hdm2 := Nat.div_add_mod (idx + 1) (B + 1); rw [hd, hm] at hdm2
      simp [cfgCellAt, hk, hd, show (idx + 1) % (B + 1) = idx % (B + 1) + 1 by omega]
    · rfl
  rw [hprev, hnext]; dsimp only [computeNextCell, cfgCellAt]
  simp only [microStep_def, microStepStk_def, hk, ↓reduceDIte]
  cases hopc : cfg.1 with
  | none => rfl
  | some pc =>
    cases hprog : M.prog pc with
    | push k' f next =>
      simp only [hprog]
      by_cases hkeq : k'.val = idx / (B + 1)
      · have hfin : k' = ⟨idx / (B + 1), hk⟩ := Fin.ext hkeq; subst hfin
        simp only [↓reduceIte, cell_push_formula]
        cases (cfg.2.2 _).reverse[idx % (B + 1)]? with
        | some _ => rfl
        | none =>
          by_cases hj0 : idx % (B + 1) = 0
          · simp [hj0]
          · simp [hj0, show 0 < idx % (B + 1) by omega]
      · have hne : (⟨idx / (B + 1), hk⟩ : Fin M.nK) ≠ k' := fun h ↦ hkeq (congrArg Fin.val h).symm
        rw [ite_eq_right hkeq, ite_eq_right hne.symm]
    | pop k' f next =>
      simp only [hprog]
      by_cases hkeq : k'.val = idx / (B + 1)
      · have hfin : k' = ⟨idx / (B + 1), hk⟩ := Fin.ext hkeq; subst hfin
        simp only [↓reduceIte, cell_pop_formula _ B (idx % (B + 1)) (hspace _) hmod_le]
        by_cases hjB : idx % (B + 1) < B <;> simp [hjB]
      · have hne : (⟨idx / (B + 1), hk⟩ : Fin M.nK) ≠ k' := fun h ↦ hkeq (congrArg Fin.val h).symm
        rw [ite_eq_right hkeq, ite_eq_right hne.symm]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp [hprog]

private def step2Window (M : MicroCompiled tm) (B idx : ℕ) (cfg : HistCfg M) (r : ℕ) :
    Option (Fin M.C) × Option (Fin M.C) × Option (Fin M.C) :=
  (if idx ≤ r ∧ 0 < idx % (B + 1) then cfgCellAt M B cfg (idx - 1) else none,
   if idx < r then cfgCellAt M B cfg idx else none,
   if idx + 1 < r ∧ idx % (B + 1) < B then cfgCellAt M B cfg (idx + 1) else none)

private lemma stepCode2_cell_step (M : MicroCompiled tm) (B idx : ℕ) (phase : Fin 4)
    (hph : phase = 1 ∨ phase = 2) (expCell : Option (Fin M.C)) (cfg : HistCfg M) (r : ℕ)
    (hr : r + 1 + 2 ≤ histBlockLen M B)
    (hsafe : phase = 1 ∨ cfgCellAt M B cfg idx = expCell ∨ r + 1 ≤ idx) :
    stepCode2 M B idx (r + 2) (phase, expCell, (cfg.1, cfg.2.1, step2Window M B idx cfg r))
      (cfgTokenAt M B cfg (r + 2)) =
      (r + 1 + 2, (phase, expCell, (cfg.1, cfg.2.1, step2Window M B idx cfg (r + 1)))) := by
  have hph3 : phase ≠ 3 := by rcases hph with rfl | rfl <;> decide
  have hph0 : phase ≠ 0 := by rcases hph with rfl | rfl <;> decide
  have hk_lt : r / (B + 1) < M.nK :=
    div_lt_of_lt_mul (Nat.succ_pos B) (by dsimp only [histBlockLen] at hr; omega)
  simp only [stepCode2, hph3, hph0, show r + 2 ≠ histBlockLen M B by omega,
    show r + 2 < histBlockLen M B by omega, show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega,
    cfgTokenAt, Nat.add_sub_cancel_right, dite_eq_left hk_lt, ↓reduceIte]
  have hcell_eq : (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? = cfgCellAt M B cfg r := by
    simp only [cfgCellAt, dite_eq_left hk_lt]
  rw [hcell_eq]; cases hcell : cfgCellAt M B cfg r <;> dsimp only <;>
  · rw [ite_eq_right (by
      rintro ⟨hph2, hreq, hne⟩; obtain rfl : r = idx := by omega
      rcases hsafe with h1 | h2' | h3
      · rw [h1] at hph2; cases hph2
      · rw [hcell] at h2'; exact hne h2'
      · omega)]
    congr 5; dsimp only [step2Window]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · by_cases h1 : idx ≤ r
      · simp [h1, show idx ≤ r + 1 by omega, show r + 2 + 1 ≠ 2 + idx by omega]
      · by_cases h2 : idx ≤ r + 1
        · obtain rfl : idx = r + 1 := by omega
          simp [h1, ← hcell, show r + 2 + 1 = 2 + (r + 1) by omega]
        · simp [h1, h2, show r + 2 + 1 ≠ 2 + idx by omega]
    · by_cases h1 : idx < r
      · simp [h1, show idx < r + 1 by omega, show r + 2 ≠ 2 + idx by omega]
      · by_cases h2 : idx < r + 1
        · obtain rfl : r = idx := by omega
          simp [h2, ← hcell, show r + 2 = 2 + r by omega]
        · simp [h1, h2, show r + 2 ≠ 2 + idx by omega]
    · by_cases h1 : idx + 1 < r
      · simp [h1, show idx + 1 < r + 1 by omega, show r + 2 ≠ 2 + idx + 1 by omega]
      · by_cases h2 : idx + 1 < r + 1
        · obtain rfl : r = idx + 1 := by omega
          simp [h2, ← hcell, show idx + 1 + 2 = 2 + idx + 1 by omega]
        · simp [h1, h2, show r + 2 ≠ 2 + idx + 1 by omega]

/-- Cell Automaton `2 + idx` advances across a space-valid block `cfg` if `phase = 1` or
`cfgCellAt M B cfg idx = expCell`, updating the expected cell via `microStep`. -/
theorem runCode2_stepBlock (M : MicroCompiled tm) (B idx : ℕ)
    (hidx : idx < M.nK * (B + 1)) (phase : Fin 4) (hph : phase = 1 ∨ phase = 2)
    (expCell : Option (Fin M.C))
    (st : Option (Fin M.nPC) × Fin M.nσ × Option (Fin M.C) × Option (Fin M.C) × Option (Fin M.C))
    (cfg : HistCfg M) (hspace : ∀ k, (cfg.2.2 k).length ≤ B) :
    runCode2 M B idx 0 (phase, expCell, st) (encodeCfgBlock M B cfg ++ [histDelim M]) =
      if phase = 1 ∨ cfgCellAt M B cfg idx = expCell then
        (0, (2, cfgCellAt M B (microStep M.prog cfg) idx, (none, M.vInit, none, none, none)))
      else (0, sinkCode2 M) := by
  have hph3 : phase ≠ 3 := by rcases hph with rfl | rfl <;> decide
  have hph0 : phase ≠ 0 := by rcases hph with rfl | rfl <;> decide
  have hL0 : (0 : ℕ) ≠ histBlockLen M B := by dsimp only [histBlockLen]; omega
  have hL0_lt : 0 < histBlockLen M B := by dsimp only [histBlockLen]; omega
  have hL1 : (1 : ℕ) ≠ histBlockLen M B := by dsimp only [histBlockLen]; omega
  have hL1_lt : 1 < histBlockLen M B := by dsimp only [histBlockLen]; omega
  have h2 : runCode2 M B idx 0 (phase, expCell, st) (cfgPrefix M B cfg 2) =
      (2, (phase, expCell, (cfg.1, cfg.2.1, step2Window M B idx cfg 0))) := by
    rw [cfgPrefix_two]; dsimp only [step2Window]
    have h00 : (idx = 0 ∧ 0 < idx % (B + 1)) = False :=
      propext ⟨(by rintro ⟨rfl, hm⟩; simp at hm), False.elim⟩
    cases hopc : cfg.1 <;>
      simp [runCode2, stepCode2, cfgTokenAt, hopc, hph3, hph0, hL0, hL0_lt, hL1, hL1_lt, h00]
  have hpref_gen : ∀ r, r + 2 ≤ histBlockLen M B →
      (phase = 1 ∨ cfgCellAt M B cfg idx = expCell ∨ r ≤ idx) →
      runCode2 M B idx 0 (phase, expCell, st) (cfgPrefix M B cfg (r + 2)) =
        (r + 2, (phase, expCell, (cfg.1, cfg.2.1, step2Window M B idx cfg r))) := by
    intro r; induction r with
    | zero => intro _ _; exact h2
    | succ r ih =>
      intro hr hsafe
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, cfgPrefix_succ, runCode2_append,
        ih (by omega) (hsafe.imp id fun h ↦ h.imp id fun hle ↦ by omega)]
      simp only [runCode2_cons, runCode2_nil, decodeHistToken_encodeHistToken]
      exact stepCode2_cell_step M B idx phase hph expCell cfg r hr hsafe
  by_cases hok : phase = 1 ∨ cfgCellAt M B cfg idx = expCell
  · simp only [hok, ↓reduceIte]
    rw [show encodeCfgBlock M B cfg = cfgPrefix M B cfg (M.nK * (B + 1) + 2) by
          simp [encodeCfgBlock, cfgPrefix, histBlockLen, Nat.add_comm],
      runCode2_append, hpref_gen _ (by dsimp only [histBlockLen]; omega) (by tauto)]
    simp only [show M.nK * (B + 1) + 2 = histBlockLen M B by dsimp only [histBlockLen]; omega,
      runCode2_cons, runCode2_nil, histDelim, decodeHistToken_encodeHistToken, stepCode2,
      hph3, hph0, ↓reduceIte, step2Window]
    have hc1 : (if idx ≤ M.nK * (B + 1) ∧ 0 < idx % (B + 1) then cfgCellAt M B cfg (idx - 1)
        else none) = if 0 < idx % (B + 1) then cfgCellAt M B cfg (idx - 1) else none := by
      simp [Nat.le_of_lt hidx]
    have hc2 : (if idx < M.nK * (B + 1) then cfgCellAt M B cfg idx else none) =
        cfgCellAt M B cfg idx := by simp [hidx]
    have hc3 : (if idx + 1 < M.nK * (B + 1) ∧ idx % (B + 1) < B then cfgCellAt M B cfg (idx + 1)
        else none) = if idx % (B + 1) < B then cfgCellAt M B cfg (idx + 1) else none := by
      by_cases hjB : idx % (B + 1) < B
      · have hk : idx / (B + 1) < M.nK := div_lt_of_lt_mul (Nat.succ_pos B) hidx
        have hdm := Nat.div_add_mod idx (B + 1); have hm := Nat.mul_comm (B + 1) (idx / (B + 1))
        rw [hm] at hdm
        have hmul : (idx / (B + 1) + 1) * (B + 1) ≤ M.nK * (B + 1) := Nat.mul_le_mul_right _ hk
        have hsucc : (idx / (B + 1) + 1) * (B + 1) = idx / (B + 1) * (B + 1) + (B + 1) := by ring
        simp [hjB, show idx + 1 < M.nK * (B + 1) by omega]
      · simp [hjB]
    rw [hc1, hc2, hc3, computeNextCell_eq_cfgCellAt M B idx hidx cfg hspace]
  · simp only [hok, ↓reduceIte]
    have hph2 : phase = 2 := by
      rcases hph with rfl | rfl
      · exact absurd (Or.inl rfl) hok
      · rfl
    subst hph2; have hne : cfgCellAt M B cfg idx ≠ expCell := fun h ↦ hok (Or.inr h)
    have hsplit := encodeCfgBlock_split M B cfg (idx + 2) (by dsimp only [histBlockLen]; omega)
    have hrem_succ : histBlockLen M B - (idx + 2) = (histBlockLen M B - (2 + idx + 1)) + 1 := by
      dsimp only [histBlockLen]; omega
    rw [hrem_succ, List.range_succ_eq_map, List.map_cons, Nat.add_zero] at hsplit
    rw [show 2 + idx = idx + 2 by omega] at hsplit
    rw [hsplit, runCode2_append,
      hpref_gen idx (by dsimp only [histBlockLen]; omega) (Or.inr (Or.inr le_rfl)),
      show ∀ (x : Fin (histSymCount M)) (ys zs : HistWord M), (x :: ys) ++ zs = [x] ++ (ys ++ zs)
        from fun _ _ _ ↦ rfl,
      runCode2_append]
    have hfail : runCode2 M B idx (idx + 2)
        (2, expCell, (cfg.1, cfg.2.1, step2Window M B idx cfg idx))
        [encodeHistToken M (cfgTokenAt M B cfg (idx + 2))] = (0, sinkCode2 M) := by
      have hk_lt : idx / (B + 1) < M.nK := div_lt_of_lt_mul (Nat.succ_pos B) hidx
      simp only [runCode2_cons, runCode2_nil, decodeHistToken_encodeHistToken, stepCode2,
        show (2 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show idx + 2 ≠ 0 by omega, show idx + 2 ≠ 1 by omega,
        show idx + 2 ≠ histBlockLen M B by dsimp only [histBlockLen]; omega,
        show idx + 2 < histBlockLen M B by dsimp only [histBlockLen]; omega,
        cfgTokenAt, Nat.add_sub_cancel_right, dite_eq_left hk_lt, ↓reduceIte]
      have hcell_eq : (match (cfg.2.2 ⟨idx / (B + 1), hk_lt⟩).reverse[idx % (B + 1)]? with
          | none => (HistToken.cellNone : HistToken M.nPC M.nσ M.C) | some c => .cellSome c) =
          match cfgCellAt M B cfg idx with
          | none => (HistToken.cellNone : HistToken M.nPC M.nσ M.C)
          | some c => .cellSome c := by simp [cfgCellAt, hk_lt]
      have hcond : (2 : Fin 4) = 2 ∧ idx + 2 = 2 + idx ∧ cfgCellAt M B cfg idx ≠ expCell :=
        ⟨rfl, by omega, hne⟩
      rw [hcell_eq]
      cases hcfg : cfgCellAt M B cfg idx with
      | none => rw [hcfg] at hcond; simp [hcond]
      | some sym => rw [hcfg] at hcond; simp [hcond]
    rw [hfail]; exact runCode2_sink_eq M B idx 0 (sinkCode2 M) rfl _ (by simp)

end SingleBlockRuns

end HistoryDFA
