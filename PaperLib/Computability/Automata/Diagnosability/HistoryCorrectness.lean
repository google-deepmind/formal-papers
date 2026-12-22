module

public import PaperLib.Computability.Automata.Diagnosability.HistoryEncoding
public import PaperLib.Computability.Complexity.PSPACEHardness.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness and Completeness of the Factored Computation-History DFA Family

Proves that the intersection of the languages accepted by `HistoryDFA.buildHistoryDFAFamily` on
input `x` within stack-depth bound `B` is empty if and only if the compiled finite multi-stack
Turing machine `compileFinTM2 tm` accepts `x` within space `S` (`d_out = true`).

## Main declarations

- `HistoryDFA.buildHistoryDFAFamily_isIntersectionEmpty_iff`: characterization of emptiness of the
  factored computation-history DFA family intersection on space-bounded computations.
-/

public section

namespace HistoryDFA

open Computability Turing Diagnosability

section HistoryCorrectness

variable {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool)

private lemma div_lt_of_lt_mul {r n m : ℕ} (hm : 0 < m) (h : r < n * m) : r / m < n :=
  (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith)

private lemma stepCode0_def (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (c : Fin 6)
    (tok : HistToken M.nPC M.nσ M.C) :
    stepCode0 e₁ e₂ M x B pos c tok =
      (if c = 5 then (0, 5)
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
      else (0, 5) : ℕ × Fin 6) := rfl

private lemma stepCode1_def (M : MicroCompiled tm) (B pos : ℕ) (c : HistCode1 M)
    (tok : HistToken M.nPC M.nσ M.C) :
    stepCode1 M B pos c tok =
      (let (phase, exp, curOpc, curV, curHead) := c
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
            if phase = 1 ∨ none = exp.1 then (1, (phase, exp, (none, curV, none)))
            else (0, sinkCode1 M)
          | .opcSome pc =>
            if phase = 1 ∨ some pc = exp.1 then (1, (phase, exp, (some pc, curV, none)))
            else (0, sinkCode1 M)
          | _ => (0, sinkCode1 M)
        else if pos = 1 then
          match tok with
          | .state v =>
            if phase = 1 ∨ v = exp.2 then (2, (phase, exp, (curOpc, v, none)))
            else (0, sinkCode1 M)
          | _ => (0, sinkCode1 M)
        else
          match tok with
          | .cellNone => (pos + 1, (phase, exp, (curOpc, curV, curHead)))
          | .cellSome sym =>
            let curHead' :=
              if readTargetStack M curOpc = some ((pos - 2) / (B + 1)) then some sym else curHead
            (pos + 1, (phase, exp, (curOpc, curV, curHead')))
          | _ => (0, sinkCode1 M)
      else (0, sinkCode1 M) : ℕ × HistCode1 M) := rfl

private lemma stepCode2_def (M : MicroCompiled tm) (B idx pos : ℕ) (c : HistCode2 M)
    (tok : HistToken M.nPC M.nσ M.C) :
    stepCode2 M B idx pos c tok =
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
          let cellOpt : Option (Option (Fin M.C)) :=
            match tok with | .cellNone => some none | .cellSome sym => some (some sym) | _ => none
          match cellOpt with
          | none => (0, sinkCode2 M)
          | some cellVal =>
            if phase = 2 ∧ pos = 2 + idx ∧ cellVal ≠ expCell then (0, sinkCode2 M)
            else
              let cPrev' := if 0 < idx % (B + 1) ∧ pos + 1 = 2 + idx then cellVal else cPrev
              let cCur' := if pos = 2 + idx then cellVal else cCur
              let cNext' := if idx % (B + 1) < B ∧ pos = 2 + idx + 1 then cellVal else cNext
              (pos + 1, (phase, expCell, (curOpc, curV, cPrev', cCur', cNext')))
      else (0, sinkCode2 M) := rfl

private lemma initCode1_def (M : MicroCompiled tm) :
    initCode1 M = (0, (none, M.vInit), (none, M.vInit, none)) := rfl

private lemma initCode2_def (M : MicroCompiled tm) :
    initCode2 M = (0, none, (none, M.vInit, none, none, none)) := rfl

private lemma acceptCode0_def (c : Fin 6) : acceptCode0 c = (c == 3) := rfl

private lemma acceptCode1_def (M : MicroCompiled tm) (c : HistCode1 M) :
    acceptCode1 M c = (c.1 == 2) := rfl

private lemma acceptCode2_def (M : MicroCompiled tm) (c : HistCode2 M) :
    acceptCode2 M c = (c.1 == 2) := rfl

private lemma encodeHistState_def (M : MicroCompiled tm) (B pos code : ℕ)
    (hpos : pos < histStateMod M B) (hcode : code < histCodeCount M) :
    (encodeHistState M B pos code hpos hcode).val = pos + histStateMod M B * code := rfl

private lemma cfgCellAt_def (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M) (idx : ℕ) :
    cfgCellAt M B cfg idx =
      if hk : idx / (B + 1) < M.nK then (cfg.2.2 ⟨idx / (B + 1), hk⟩).reverse[idx % (B + 1)]?
      else none := rfl

private lemma outAcceptCode_def (M : MicroCompiled tm) (cfg : HistCfg M) :
    outAcceptCode e₂ M cfg =
      if cfg.1.isSome then 2
      else if ((cfg.2.2 (M.eK tm.k₁)).head?.bind (M.ev tm.k₁)).map e₂ == some true then 4
      else 3 := rfl

/-- Syntactic validity predicate for a raw token block of width `histBlockLen M B`. -/
private def IsValidRawBlock (M : MicroCompiled tm) (B : ℕ) (blk : HistWord M) : Prop :=
  blk.length = histBlockLen M B ∧
  (∃ opc : Option (Fin M.nPC),
    blockGet M blk 0 = match opc with | none => .opcNone | some pc => .opcSome pc) ∧
  (∃ v : Fin M.nσ, blockGet M blk 1 = .state v) ∧
  ∀ r < M.nK * (B + 1),
    ∃ cell : Option (Fin M.C),
      (r % (B + 1) = B → cell = none) ∧
      blockGet M blk (2 + r) = match cell with | none => .cellNone | some c => .cellSome c

private lemma isValidRawBlock_encodeCfgBlock (M : MicroCompiled tm) (B : ℕ) (cfg : HistCfg M)
    (hspace : ∀ k, (cfg.2.2 k).length ≤ B) : IsValidRawBlock M B (encodeCfgBlock M B cfg) := by
  refine ⟨by simp, ⟨cfg.1, ?_⟩, ⟨cfg.2.1, ?_⟩, fun r hr ↦ ?_⟩
  · rw [encodeCfgBlock_getElem M B cfg 0 (by simp [histBlockLen_def])]; dsimp only [cfgTokenAt_def]
    cases cfg.1 <;> rfl
  · rw [encodeCfgBlock_getElem M B cfg 1 (by simp [histBlockLen_def]; omega)]; rfl
  · have hr_lt : 2 + r < histBlockLen M B := by dsimp only [histBlockLen_def]; omega
    have hk_lt : r / (B + 1) < M.nK := div_lt_of_lt_mul (Nat.succ_pos B) hr
    rw [encodeCfgBlock_getElem M B cfg (2 + r) hr_lt]
    simp only [cfgTokenAt_def, show 2 + r ≠ 0 by omega, show 2 + r ≠ 1 by omega,
      Nat.add_sub_cancel_left, ↓reduceIte, dite_eq_left hk_lt]
    cases hrev : (cfg.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? with
    | none => exact ⟨none, fun _ ↦ rfl, rfl⟩
    | some sym =>
      refine ⟨some sym, fun hB ↦ ?_, rfl⟩
      have hlenB := hspace ⟨r / (B + 1), hk_lt⟩
      rw [hB, List.getElem?_eq_none (by rw [List.length_reverse]; omega)] at hrev; cases hrev

private lemma stepCode0_pos_succ_of_ne5 (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ)
    (hlt : pos < histBlockLen M B) (v : Fin 6) (tok : HistToken M.nPC M.nσ M.C)
    (hne5 : (stepCode0 e₁ e₂ M x B pos v tok).2 ≠ 5) :
    (stepCode0 e₁ e₂ M x B pos v tok).1 = pos + 1 := by
  dsimp only [stepCode0_def] at hne5 ⊢
  simp only [show pos ≠ histBlockLen M B by omega, hlt, ↓reduceIte] at hne5 ⊢
  split_ifs at hne5 ⊢ <;> cases tok <;> simp at hne5 ⊢ <;> omega

private abbrev IsActiveCode0 (c : Fin 6) : Prop := c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4

private abbrev IsStepCode0 (c : Fin 6) : Prop := c = 2 ∨ c = 3 ∨ c = 4

private lemma stepCode0_active_of_ne5 (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ)
    (hlt : pos < histBlockLen M B) (v : Fin 6) (hv : IsActiveCode0 v)
    (tok : HistToken M.nPC M.nσ M.C) (hne5 : (stepCode0 e₁ e₂ M x B pos v tok).2 ≠ 5) :
    IsActiveCode0 (stepCode0 e₁ e₂ M x B pos v tok).2 := by
  have hv5 : v ≠ 5 := by rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hv0 : v ≠ 0 := by rcases hv with rfl | rfl | rfl | rfl <;> decide
  dsimp only [stepCode0_def] at hne5 ⊢
  simp only [hv5, show pos ≠ histBlockLen M B by omega, hlt, hv0, ↓reduceIte] at hne5 ⊢
  split_ifs at hne5 ⊢
  · exact Or.inl rfl
  · exact absurd rfl hne5
  · cases tok <;> simp only [ne_self_iff_false, Fin.isValue] at hne5 ⊢ <;> decide
  · cases tok <;> simp only [ne_self_iff_false, Fin.isValue] at hne5 ⊢
    exact hv
  · cases tok <;> simp only [ne_self_iff_false, Fin.isValue] at hne5 ⊢
    exact hv
  · cases tok <;> simp only [ne_self_iff_false, beq_iff_eq,
      Option.map_eq_some_iff, Fin.isValue] at hne5 ⊢ <;>
      first | exact hv | (split_ifs at hne5 ⊢ <;> decide)
  · cases tok <;> simp only [ne_self_iff_false, Fin.isValue] at hne5 ⊢ <;>
      exact hv

private lemma runCode0_prefix_pos (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (c : Fin 6) (hc : IsActiveCode0 c) (u : HistWord M) (hu : u.length ≤ histBlockLen M B)
    (hne5 : (runCode0 e₁ e₂ M x B 0 c u).2 ≠ 5) :
    (runCode0 e₁ e₂ M x B 0 c u).1 = u.length ∧
    IsActiveCode0 (runCode0 e₁ e₂ M x B 0 c u).2 := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨rfl, hc⟩
  | append_singleton u a ih =>
    rw [runCode0_append] at hne5 ⊢
    have hne5' : (runCode0 e₁ e₂ M x B 0 c u).2 ≠ 5 := fun h5 ↦ by
      dsimp only at hne5; rw [h5] at hne5; exact hne5 rfl
    obtain ⟨hpos, hc'⟩ := ih (by simp at hu; omega) hne5'
    simp only [List.length_append, List.length_singleton, runCode0_cons, runCode0_nil, hpos]
      at hu hne5 ⊢
    exact ⟨stepCode0_pos_succ_of_ne5 e₁ e₂ M x B u.length (by omega) _ _ hne5,
      stepCode0_active_of_ne5 e₁ e₂ M x B u.length (by omega) _ hc' _ hne5⟩

private lemma runCode0_step_ne_five (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (c : Fin 6) (hc : c = 1 ∨ c = 2) (u : HistWord M)
    (hu : u.length = histBlockLen M B) (hne5 : (runCode0 e₁ e₂ M x B 0 c u).2 ≠ 5)
    (pos : ℕ) (hpos : pos < histBlockLen M B) :
    let c_pos := (runCode0 e₁ e₂ M x B 0 c (u.take pos)).2
    IsActiveCode0 c_pos ∧
    (stepCode0 e₁ e₂ M x B pos c_pos (decodeHistToken M (u[pos]'(by omega)))).2 ≠ 5 := by
  have hpos_u : pos < u.length := by omega
  have htake : u = u.take (pos + 1) ++ u.drop (pos + 1) := (List.take_append_drop _ u).symm
  have htake1 : u.take (pos + 1) = u.take pos ++ [u[pos]'hpos_u] :=
    List.take_succ_eq_append_getElem hpos_u
  have hp_ne5 : (runCode0 e₁ e₂ M x B 0 c (u.take pos)).2 ≠ 5 := fun h5' ↦ by
    apply hne5; rw [htake, htake1, runCode0_append, runCode0_append]; dsimp only
    rw [h5', runCode0_sink_snd]; exact runCode0_sink_snd e₁ e₂ M x B _ _
  obtain ⟨hp_pos, hp_c⟩ := runCode0_prefix_pos e₁ e₂ M x B c
    (hc.elim Or.inl (Or.inr ∘ Or.inl)) (u.take pos) (by rw [List.length_take]; omega) hp_ne5
  refine ⟨hp_c, fun h5 ↦ by
    apply hne5; rw [htake, htake1, runCode0_append, runCode0_append]; dsimp only
    rw [hp_pos, List.length_take_of_le (by omega)]; simp only [runCode0_cons, runCode0_nil]; rw [h5]
    exact runCode0_sink_snd e₁ e₂ M x B _ _⟩

private lemma stepCode0_stay_ge2 (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (v : Fin 6)
    (hv : IsStepCode0 v) (tok : HistToken M.nPC M.nσ M.C) :
    IsStepCode0 (stepCode0 e₁ e₂ M x B pos v tok).2 ∨
    (stepCode0 e₁ e₂ M x B pos v tok).2 = 5 := by
  dsimp only [stepCode0_def]
  rcases hv with rfl | rfl | rfl <;> cases tok <;> simp only [Fin.reduceEq, ↓reduceIte] <;>
    split_ifs <;> dsimp only <;> decide

private lemma runCode0_stay_ge2 (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ) (v : Fin 6)
    (hv : IsStepCode0 v) (l : HistWord M) :
    IsStepCode0 (runCode0 e₁ e₂ M x B pos v l).2 ∨
    (runCode0 e₁ e₂ M x B pos v l).2 = 5 := by
  induction l generalizing pos v with
  | nil => exact Or.inl hv
  | cons a l ih =>
    simp only [runCode0_cons]
    rcases stepCode0_stay_ge2 e₁ e₂ M x B pos v hv (decodeHistToken M a) with hstep | h5
    · exact ih _ _ hstep
    · rw [h5, runCode0_sink_snd]; exact Or.inr rfl

private lemma stepCode0_pos_ne0_two (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ)
    (hpos : pos ≠ 0) (tok : HistToken M.nPC M.nσ M.C) :
    (stepCode0 e₁ e₂ M x B pos 2 tok).2 = 2 ∨
    (stepCode0 e₁ e₂ M x B pos 2 tok).2 = 5 := by
  rw [stepCode0_def]
  simp only [show (2 : Fin 6) ≠ 5 by decide, show (2 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide,
    show (2 : Fin 6) ≠ 4 by decide, hpos, false_or, and_false, ↓reduceIte]
  split_ifs <;> cases tok <;> simp

private lemma runCode0_block_stay_two (M : MicroCompiled tm) (x : List Bool) (B pos : ℕ)
    (hpos : 1 ≤ pos) (l : HistWord M) (hl : pos + l.length ≤ histBlockLen M B) :
    (runCode0 e₁ e₂ M x B pos 2 l).2 = 2 ∨ (runCode0 e₁ e₂ M x B pos 2 l).2 = 5 := by
  induction l generalizing pos with
  | nil => simp [runCode0_nil]
  | cons a l ih =>
    simp only [runCode0_cons, List.length_cons] at hl ⊢
    rcases stepCode0_pos_ne0_two e₁ e₂ M x B pos (by omega) (decodeHistToken M a) with hsame | h5
    · have hne5 : (stepCode0 e₁ e₂ M x B pos 2 (decodeHistToken M a)).2 ≠ 5 := by rw [hsame]; decide
      rw [hsame, stepCode0_pos_succ_of_ne5 e₁ e₂ M x B pos (by omega) 2 _ hne5]
      exact ih (pos + 1) (by omega) (by omega)
    · rw [h5, runCode0_sink_snd]; exact Or.inr rfl

private lemma runCode0_take1_cases (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (u : HistWord M) (hu0 : 0 < u.length) (hne5 : (runCode0 e₁ e₂ M x B 0 2 u).2 ≠ 5) :
    (runCode0 e₁ e₂ M x B 0 2 (u.take 1)).2 = 2 ∨
    (runCode0 e₁ e₂ M x B 0 2 (u.take 1)).2 = 3 := by
  have h1_ne5 : (runCode0 e₁ e₂ M x B 0 2 (u.take 1)).2 ≠ 5 := by
    intro h5; apply hne5
    rw [← List.take_append_drop 1 u, runCode0_append]; dsimp only
    rw [h5, runCode0_sink_snd]
  rw [List.take_succ_eq_append_getElem hu0, List.take_zero, List.nil_append] at h1_ne5 ⊢
  have hL0 : 0 < histBlockLen M B := histBlockLen_pos M B
  rw [runCode0_cons, runCode0_nil, stepCode0_def] at h1_ne5 ⊢
  cases htok : decodeHistToken M (u[0]'hu0) <;>
    simp [htok, show (0 : ℕ) ≠ histBlockLen M B by omega, hL0] at h1_ne5 ⊢

private lemma take_eq_take1_append {α : Type*} (u : List α) {m : ℕ} (hm : 1 ≤ m) :
    u.take m = u.take 1 ++ (u.drop 1).take (m - 1) := by
  rcases u with _ | ⟨a, u'⟩
  · simp
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    simp [Nat.add_comm 1 m']

private lemma runCode0_block2_valid (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (u : HistWord M) (hu_len : u.length = histBlockLen M B)
    (hne5 : (runCode0 e₁ e₂ M x B 0 2 u).2 ≠ 5) : IsValidRawBlock M B u := by
  have hu0 : 0 < u.length := by rw [hu_len]; exact histBlockLen_pos M B
  have h1_lt : 1 < histBlockLen M B := by rw [histBlockLen_def]; omega
  have hu1 : 1 < u.length := by omega
  have h1_cases := runCode0_take1_cases e₁ e₂ M x B u hu0 hne5
  refine ⟨hu_len, ?_, ?_, ?_⟩
  · have hsp := (runCode0_step_ne_five e₁ e₂ M x B 2 (Or.inr rfl) u hu_len hne5 0 (by omega)).2
    simp only [List.take_zero, runCode0_nil] at hsp
    rw [stepCode0_def] at hsp
    simp only [show (2 : Fin 6) ≠ 5 by decide,
      show (0 : ℕ) ≠ histBlockLen M B by omega, show (0 : ℕ) < histBlockLen M B by omega,
      show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide, ↓reduceIte] at hsp
    simp only [blockGet_eq _ _ 0 hu0]
    cases htok : decodeHistToken M (u[0]'hu0) <;> simp [htok] at hsp
    · exact ⟨none, rfl⟩
    · rename_i pc; exact ⟨some pc, rfl⟩
  · obtain ⟨_, hsp⟩ := runCode0_step_ne_five e₁ e₂ M x B 2 (Or.inr rfl) u hu_len hne5 1 h1_lt
    have hc1_ne5 : (runCode0 e₁ e₂ M x B 0 2 (u.take 1)).2 ≠ 5 := by
      rcases h1_cases with h | h <;> rw [h] <;> decide
    have hc1_ne0 : (runCode0 e₁ e₂ M x B 0 2 (u.take 1)).2 ≠ 0 := by
      rcases h1_cases with h | h <;> rw [h] <;> decide
    have hc1_ne1 : (runCode0 e₁ e₂ M x B 0 2 (u.take 1)).2 ≠ 1 := by
      rcases h1_cases with h | h <;> rw [h] <;> decide
    rw [stepCode0_def] at hsp
    simp only [hc1_ne5, show (1 : ℕ) ≠ histBlockLen M B by omega,
      h1_lt, hc1_ne0, hc1_ne1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hsp
    simp only [blockGet_eq _ _ 1 hu1]
    cases htok : decodeHistToken M (u[1]'hu1) <;> simp [htok] at hsp
    rename_i v; exact ⟨v, rfl⟩
  · intro r hr
    have hr_lt : 2 + r < histBlockLen M B := by rw [histBlockLen_def]; omega
    have hu2r : 2 + r < u.length := by omega
    obtain ⟨hcr, hsp⟩ := runCode0_step_ne_five e₁ e₂ M x B 2 (Or.inr rfl) u hu_len hne5
      (2 + r) hr_lt
    have hcr_ne5 : (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r))).2 ≠ 5 := by
      rcases hcr with h | h | h | h <;> rw [h] <;> decide
    have hcr_ne0 : (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r))).2 ≠ 0 := by
      rcases hcr with h | h | h | h <;> rw [h] <;> decide
    have hcr_ne1 : (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r))).2 ≠ 1 := by
      intro h1'; rw [take_eq_take1_append u (by omega), runCode0_append] at h1'; dsimp only at h1'
      rw [show 2 + r - 1 = r + 1 by omega] at h1'
      have hmem := runCode0_stay_ge2 e₁ e₂ M x B (runCode0 e₁ e₂ M x B 0 2 (u.take 1)).1 _
        (h1_cases.imp id Or.inl) ((u.drop 1).take (r + 1))
      rw [h1'] at hmem; rcases hmem with (h | h | h) | h <;> cases h
    rw [stepCode0_def] at hsp
    simp only [hcr_ne5, show 2 + r ≠ histBlockLen M B by omega,
      hr_lt, hcr_ne0, hcr_ne1, show 2 + r ≠ 0 by omega, show 2 + r ≠ 1 by omega,
      Nat.add_sub_cancel_left, ↓reduceIte] at hsp
    simp only [blockGet_eq _ _ (2 + r) hu2r]
    by_cases hjB : r % (B + 1) = B
    · simp only [hjB, ↓reduceIte] at hsp
      cases htok : decodeHistToken M (u[2 + r]'hu2r) <;> simp [htok] at hsp
      exact ⟨none, fun _ ↦ rfl, rfl⟩
    · simp only [hjB, ↓reduceIte] at hsp
      cases htok : decodeHistToken M (u[2 + r]'hu2r) <;> simp [htok] at hsp
      · exact ⟨none, fun hB ↦ absurd hB hjB, rfl⟩
      · rename_i sym; exact ⟨some sym, fun hB ↦ absurd hB hjB, rfl⟩

private lemma runCode0_last_block_halt (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (u : HistWord M) (hu_len : u.length = histBlockLen M B)
    (hc'3 : (runCode0 e₁ e₂ M x B 0 2 u).2 = 3) :
    blockGet M u 0 = .opcNone ∧
    ∀ r < M.nK * (B + 1), r / (B + 1) = (M.eK tm.k₁).val →
      (∀ r' < M.nK * (B + 1), r < r' → r' / (B + 1) = (M.eK tm.k₁).val →
        blockGet M u (2 + r') = .cellNone) →
      ∀ sym, blockGet M u (2 + r) = .cellSome sym →
        ((M.ev tm.k₁ sym).map e₂ == some true) = false := by
  have hu0 : 0 < u.length := by rw [hu_len]; exact histBlockLen_pos M B
  have hu_ne5 : (runCode0 e₁ e₂ M x B 0 2 u).2 ≠ 5 := by rw [hc'3]; decide
  have h1s := runCode0_take1_cases e₁ e₂ M x B u hu0
  have hprefix34 : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ histBlockLen M B),
      (runCode0 e₁ e₂ M x B 0 2 (u.take m)).1 = m ∧
      ((runCode0 e₁ e₂ M x B 0 2 (u.take m)).2 = 3 ∨
        (runCode0 e₁ e₂ M x B 0 2 (u.take m)).2 = 4) := by
    intro m hm1 hm2
    have hsub : u = u.take m ++ u.drop m := (List.take_append_drop m u).symm
    have hne5_m : (runCode0 e₁ e₂ M x B 0 2 (u.take m)).2 ≠ 5 := fun h5 ↦ by
      apply hu_ne5; rw [hsub, runCode0_append]; dsimp only; rw [h5]
      exact runCode0_sink_snd e₁ e₂ _ _ _ _ _
    have hpos_m : (runCode0 e₁ e₂ M x B 0 2 (u.take m)).1 = m :=
      (runCode0_prefix_pos e₁ e₂ M x B 2 (Or.inr (Or.inl rfl)) (u.take m)
        (by rw [List.length_take]; omega) hne5_m).1.trans
        (List.length_take_of_le (by omega))
    have hnot2 : (runCode0 e₁ e₂ M x B 0 2 (u.take m)).2 ≠ 2 := by
      intro heq
      have hbad := runCode0_block_stay_two e₁ e₂ M x B m hm1 (u.drop m) (by simp [hu_len]; omega)
      have hc'3' : (runCode0 e₁ e₂ M x B 0 2 (u.take m ++ u.drop m)).2 = 3 := by
        rw [← hsub]; exact hc'3
      rw [runCode0_append] at hc'3'; dsimp only at hc'3'
      rw [hpos_m, heq] at hc'3'; rw [hc'3'] at hbad; rcases hbad with h | h <;> cases h
    have hmem234 : IsStepCode0 (runCode0 e₁ e₂ M x B 0 2 (u.take m)).2 := by
      rw [take_eq_take1_append u hm1, runCode0_append] at hne5_m ⊢; dsimp only at hne5_m ⊢
      rcases runCode0_stay_ge2 e₁ e₂ M x B (runCode0 e₁ e₂ M x B 0 2 (u.take 1)).1 _
        ((h1s hu_ne5).imp id Or.inl) ((u.drop 1).take (m - 1)) with h | h5
      · exact h
      · exact absurd h5 hne5_m
    rcases hmem234 with h | h | h
    · exact absurd h hnot2
    · exact ⟨hpos_m, Or.inl h⟩
    · exact ⟨hpos_m, Or.inr h⟩
  constructor
  · have h1 := (hprefix34 1 le_rfl (by rw [histBlockLen_def]; omega)).2
    rw [List.take_succ_eq_append_getElem hu0, List.take_zero, List.nil_append,
      runCode0_cons, runCode0_nil, stepCode0_def] at h1
    simp only [show (2 : Fin 6) ≠ 5 by decide,
      show (0 : ℕ) ≠ histBlockLen M B by omega, show (0 : ℕ) < histBlockLen M B by omega,
      show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide, ↓reduceIte] at h1
    simp only [blockGet_eq _ _ 0 hu0]
    cases htok : decodeHistToken M (u[0]'hu0) <;> simp [htok] at h1 ⊢
  · intro r hr hkr hblank sym hsym
    by_contra hnot_false
    have htrue : ((M.ev tm.k₁ sym).map e₂ == some true) = true := by
      revert hnot_false; cases ((M.ev tm.k₁ sym).map e₂ == some true) <;> simp
    have hr_lt : 2 + r + 1 ≤ histBlockLen M B := by rw [histBlockLen_def]; omega
    have hu2r : 2 + r < u.length := by omega
    obtain ⟨hpos_r, hc_r⟩ := hprefix34 (2 + r) (by omega) (by omega)
    have hstep_r : (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r + 1))).2 = 4 := by
      have hr_next_ne5 : (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r + 1))).2 ≠ 5 := by
        have hsub : u = u.take (2 + r + 1) ++ u.drop (2 + r + 1) := (List.take_append_drop _ u).symm
        intro h5; apply hu_ne5; rw [hsub, runCode0_append]; dsimp only; rw [h5]
        exact runCode0_sink_snd e₁ e₂ _ _ _ _ _
      rw [List.take_succ_eq_append_getElem hu2r, runCode0_append] at hr_next_ne5 ⊢
      dsimp only at hr_next_ne5 ⊢
      rw [hpos_r] at hr_next_ne5 ⊢; simp only [blockGet_eq _ _ (2 + r) hu2r] at hsym
      have hr5 : (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r))).2 ≠ 5 := by
        rcases hc_r with h | h <;> rw [h] <;> decide
      have hr0 : (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r))).2 ≠ 0 := by
        rcases hc_r with h | h <;> rw [h] <;> decide
      have hr1 : (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r))).2 ≠ 1 := by
        rcases hc_r with h | h <;> rw [h] <;> decide
      rw [runCode0_cons, runCode0_nil, stepCode0_def] at hr_next_ne5 ⊢
      simp only [hr5, show 2 + r ≠ histBlockLen M B by omega,
        show 2 + r < histBlockLen M B by omega, hr0, hr1,
        show 2 + r ≠ 0 by omega, show 2 + r ≠ 1 by omega, Nat.add_sub_cancel_left,
        hsym, hkr, hc_r, true_and, htrue, ↓reduceIte] at hr_next_ne5 ⊢
      split_ifs at hr_next_ne5 ⊢
      · exact absurd rfl hr_next_ne5
      · rfl
    have hstay4 : ∀ j, 2 + r + 1 + j ≤ histBlockLen M B →
        (runCode0 e₁ e₂ M x B 0 2 (u.take (2 + r + 1 + j))).2 = 4 := by
      intro j; induction j with
      | zero => intro _; exact hstep_r
      | succ j ihj =>
        intro hj
        let p := 2 + r + 1 + j
        have hp_lt : p < u.length := by omega
        have hp_le : p ≤ histBlockLen M B := by omega
        have hp4 := ihj hp_le
        have hp_pos := (hprefix34 p (by omega) hp_le).1
        rw [← Nat.add_assoc, List.take_succ_eq_append_getElem hp_lt, runCode0_append]; dsimp only
        rw [hp_pos, hp4]
        have hp_ne5 : (runCode0 e₁ e₂ M x B 0 2 (u.take (p + 1))).2 ≠ 5 := by
          have hsub_p : u = u.take (p + 1) ++ u.drop (p + 1) := (List.take_append_drop _ u).symm
          intro h5; apply hu_ne5; rw [hsub_p, runCode0_append]; dsimp only; rw [h5]
          exact runCode0_sink_snd e₁ e₂ _ _ _ _ _
        rw [List.take_succ_eq_append_getElem hp_lt, runCode0_append] at hp_ne5; dsimp only at hp_ne5
        rw [hp_pos, hp4] at hp_ne5
        rw [runCode0_cons, runCode0_nil, stepCode0_def] at hp_ne5 ⊢
        simp only [show (4 : Fin 6) ≠ 5 by decide,
          show p ≠ histBlockLen M B by omega, show p < histBlockLen M B by omega,
          show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide,
          show p ≠ 0 by omega, show p ≠ 1 by omega, ↓reduceIte] at hp_ne5 ⊢
        by_cases hkr' : (p - 2) / (B + 1) = (M.eK tm.k₁).val
        · have hb' := hblank (p - 2) (by rw [histBlockLen_def] at hj; omega)
            (by omega) hkr'
          rw [show 2 + (p - 2) = p by omega, blockGet_eq _ _ p hp_lt] at hb'
          simp [hb']
        · by_cases hjB' : (p - 2) % (B + 1) = B
          · simp only [hjB', ↓reduceIte] at hp_ne5 ⊢
            cases htok : decodeHistToken M (u[p]'hp_lt) <;> simp [htok] at hp_ne5 ⊢
          · simp only [hjB', hkr', false_and, ↓reduceIte] at hp_ne5 ⊢
            cases htok : decodeHistToken M (u[p]'hp_lt) <;> simp [htok] at hp_ne5 ⊢
    have hfull4 := hstay4 (histBlockLen M B - (2 + r + 1)) (by rw [histBlockLen_def]; omega)
    rw [show 2 + r + 1 + (histBlockLen M B - (2 + r + 1)) = u.length by omega,
      List.take_length, hc'3] at hfull4
    cases hfull4

private lemma runCode0_extract_blocks (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (hxB : x.length ≤ B) :
    ∀ (n : ℕ) (w : HistWord M) (c : Fin 6),
      w.length = n → (c = 1 ∨ c = 2) → runCode0 e₁ e₂ M x B 0 c w = (0, 3) →
      ∃ blks : List (HistWord M),
        blks ≠ [] ∧
        (c = 1 → blks.head? = some (encodeCfgBlock M B (M.initMicro (x.map e₁.invFun)))) ∧
        (∀ blk ∈ blks, IsValidRawBlock M B blk) ∧
        (∀ blk, blks.getLast? = some blk →
          blockGet M blk 0 = .opcNone ∧
          ∀ r < M.nK * (B + 1), r / (B + 1) = (M.eK tm.k₁).val →
            (∀ r' < M.nK * (B + 1), r < r' → r' / (B + 1) = (M.eK tm.k₁).val →
              blockGet M blk (2 + r') = .cellNone) →
            ∀ sym, blockGet M blk (2 + r) = .cellSome sym →
              ((M.ev tm.k₁ sym).map e₂ == some true) = false) ∧
        w = blks.flatMap fun blk ↦ blk ++ [histDelim M] := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w c hlen hc hrun
    have hL_pos : 0 < histBlockLen M B := histBlockLen_pos M B
    have hlen_ge : histBlockLen M B + 1 ≤ w.length := by
      by_contra hlt; push Not at hlt
      by_cases h5 : (runCode0 e₁ e₂ M x B 0 c w).2 = 5
      · rw [hrun] at h5; cases h5
      · obtain ⟨hpos, _⟩ := runCode0_prefix_pos e₁ e₂ M x B c
          (hc.elim Or.inl (Or.inr ∘ Or.inl)) w (by omega) h5
        rw [hrun] at hpos; dsimp only at hpos
        cases w with
        | nil => simp only [runCode0_nil] at hrun; rcases hc with rfl | rfl <;> cases hrun
        | cons _ _ => simp at hpos
    let u := w.take (histBlockLen M B)
    have hu_len : u.length = histBlockLen M B := List.length_take_of_le (by omega)
    let d := w[histBlockLen M B]'(by omega); let w' := w.drop (histBlockLen M B + 1)
    have hw_split : w = u ++ ([d] ++ w') := by
      have h1 := List.take_append_drop (histBlockLen M B) w
      have h2 := List.drop_eq_getElem_cons (show histBlockLen M B < w.length by omega)
      rw [h2] at h1; exact h1.symm
    rw [hw_split, runCode0_append, runCode0_append] at hrun; dsimp only at hrun
    have hu_ne5 : (runCode0 e₁ e₂ M x B 0 c u).2 ≠ 5 := fun h5 ↦ by
      have hs := congrArg Prod.snd hrun
      simp only [runCode0_cons, runCode0_nil] at hs; rw [stepCode0_def] at hs
      simp only [h5, ↓reduceIte] at hs; rw [runCode0_sink_snd] at hs; cases hs
    obtain ⟨hu_pos, hact'⟩ := runCode0_prefix_pos e₁ e₂ M x B c
      (hc.elim Or.inl (Or.inr ∘ Or.inl)) u (by omega) hu_ne5
    set c' := (runCode0 e₁ e₂ M x B 0 c u).2
    have hc0 : c' ≠ 0 := by rcases hact' with h | h | h | h <;> rw [h] <;> decide
    have hd_step : stepCode0 e₁ e₂ M x B (histBlockLen M B) c' (decodeHistToken M d) =
        (0, if c' = 3 then 3 else 2) := by
      simp only [runCode0_cons, runCode0_nil, hu_pos, hu_len] at hrun
      rw [stepCode0_def] at hrun ⊢
      cases htok : decodeHistToken M d <;>
        simp only [htok, hu_ne5, hc0, eq_self, ↓reduceIte] at hrun ⊢
      · split_ifs <;> rfl
      all_goals (have hs := congrArg Prod.snd hrun; rw [runCode0_sink_snd] at hs; cases hs)
    have hd_eq : d = histDelim M := by
      have htok : decodeHistToken M d = .delim := by
        cases h : decodeHistToken M d
        · rfl
        all_goals {
          rw [stepCode0_def] at hd_step
          rcases hact' with hc' | hc' | hc' | hc' <;> simp [h, hc'] at hd_step }
      rw [← encodeHistToken_decodeHistToken M d, htok]; rfl
    simp only [runCode0_cons, runCode0_nil, hu_pos, hu_len] at hrun; rw [hd_step] at hrun
    have hc1_imp : c = 1 → u = encodeCfgBlock M B (M.initMicro (x.map e₁.invFun)) := by
      rintro rfl
      have hpref1 : ∀ m ≤ histBlockLen M B, (runCode0 e₁ e₂ M x B 0 1 (u.take m)).2 = 1 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm; rw [List.take_succ_eq_append_getElem (by omega), runCode0_append]; dsimp only
          have hm1 := ihm (by omega)
          have hpos_m : (runCode0 e₁ e₂ M x B 0 1 (u.take m)).1 = m :=
            (runCode0_prefix_pos e₁ e₂ M x B 1 (Or.inl rfl) (u.take m)
              (by rw [List.length_take]; omega) (by simp [hm1])).1.trans
              (List.length_take_of_le (by omega))
          have hsp := (runCode0_step_ne_five e₁ e₂ M x B 1 (Or.inl rfl)
            u hu_len hu_ne5 m (by omega)).2
          rw [runCode0_cons, runCode0_nil, hpos_m]
          rw [hm1, stepCode0_def] at hsp ⊢
          simp only [show (1 : Fin 6) ≠ 5 by decide,
            show m ≠ histBlockLen M B by omega, show m < histBlockLen M B by omega,
            show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte] at hsp ⊢
          split_ifs at hsp with htok
          · simp [htok]
          · exact absurd rfl hsp
      refine List.ext_getElem (by simp [encodeCfgBlock_def, hu_len]) fun pos h1 h2 ↦ ?_
      have hsp := (runCode0_step_ne_five e₁ e₂ M x B 1 (Or.inl rfl)
        u hu_len hu_ne5 pos (by omega)).2
      rw [hpref1 pos (by omega), stepCode0_def] at hsp
      simp only [show (1 : Fin 6) ≠ 5 by decide,
        show pos ≠ histBlockLen M B by omega, show pos < histBlockLen M B by omega,
        show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte] at hsp
      have htok : decodeHistToken M (u[pos]'h1) = initBlockTokenAt e₁ M x B pos := by
        by_contra hne; simp only [hne, ↓reduceIte] at hsp; exact hsp rfl
      simp only [encodeCfgBlock_def, List.getElem_map, List.getElem_range]
      rw [cfgTokenAt_initMicro e₁ M x B pos (by omega), ← htok, encodeHistToken_decodeHistToken]
    have hc1_ne3 : c = 1 → c' ≠ 3 := fun h1 ↦ by
      subst h1
      have h0 : runCode0 e₁ e₂ M x B 0 1 (u ++ [histDelim M]) = (0, 2) := by
        rw [hc1_imp rfl]; exact runCode0_initBlock e₁ e₂ M x B
      rw [runCode0_append] at h0; dsimp only at h0
      rw [show (runCode0 e₁ e₂ M x B 0 1 u).1 = histBlockLen M B from hu_pos.trans hu_len] at h0
      change stepCode0 e₁ e₂ M x B (histBlockLen M B) c' .delim = (0, 2) at h0
      rw [stepCode0_def] at h0; simp only [hu_ne5, ↓reduceIte] at h0
      intro hc3; rw [hc3] at h0; cases h0
    have hu_valid : IsValidRawBlock M B u := by
      by_cases h1 : c = 1
      · rw [hc1_imp h1]; exact isValidRawBlock_encodeCfgBlock M B _ fun k ↦ by
          simp only [MicroCompiled.initMicro_def]; split_ifs <;> simp [hxB]
      · have hc2 : c = 2 := Or.resolve_left hc h1; subst hc2
        exact runCode0_block2_valid e₁ e₂ M x B u hu_len hu_ne5
    cases hw' : w' with
    | nil =>
      rw [hw'] at hrun; simp only [runCode0_nil, Prod.mk.injEq] at hrun
      have hc'3 : c' = 3 := by
        split_ifs at hrun with h3
        · exact h3
        · exact absurd hrun.2 (by decide)
      have hc2 : c = 2 := by
        rcases hc with rfl | rfl
        · exact absurd hc'3 (hc1_ne3 rfl)
        · rfl
      refine ⟨[u], by simp, fun h1 ↦ absurd h1 (by rw [hc2]; decide),
        by simp [hu_valid], fun blk hblk ↦ ?_, by simp [hw_split, hd_eq, hw']⟩
      simp only [List.getLast?_singleton, Option.some.injEq] at hblk; subst hblk
      exact runCode0_last_block_halt e₁ e₂ M x B u hu_len (hc2 ▸ hc'3)
    | cons a_w w_rest =>
      have hrun2 : runCode0 e₁ e₂ M x B 0 2 w' = (0, 3) := by
        rw [hw'] at hrun ⊢
        have h23 : ∀ c₀ : Fin 6, (c₀ = 2 ∨ c₀ = 3) →
            runCode0 e₁ e₂ M x B 0 c₀ (a_w :: w_rest) =
            runCode0 e₁ e₂ M x B 0 2 (a_w :: w_rest) := fun c₀ hc₀ ↦ by
          rw [runCode0_cons, runCode0_cons, stepCode0_def, stepCode0_def]
          simp only [show c₀ ≠ 5 by rcases hc₀ with rfl | rfl <;> decide,
            show (2 : Fin 6) ≠ 5 by decide,
            show (0 : ℕ) ≠ histBlockLen M B by omega,
            show (0 : ℕ) < histBlockLen M B by omega,
            show c₀ ≠ 0 by rcases hc₀ with rfl | rfl <;> decide,
            show (2 : Fin 6) ≠ 0 by decide,
            show c₀ ≠ 1 by rcases hc₀ with rfl | rfl <;> decide,
            show (2 : Fin 6) ≠ 1 by decide, ↓reduceIte]
        split_ifs at hrun with h3
        · rw [h23 3 (Or.inr rfl)] at hrun; exact hrun
        · exact hrun
      have hw'_lt : w'.length < n := by
        have := congrArg List.length hw_split; simp [hu_len] at this; omega
      obtain ⟨blks', hblks'_ne, _, hblks'_valid, hblks'_last, hw'_eq⟩ :=
        ih w'.length hw'_lt w' 2 rfl (Or.inr rfl) hrun2
      refine ⟨u :: blks', by simp, fun h1 ↦ by simp [hc1_imp h1],
        fun blk hblk ↦ ?_, fun blk hblk ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hblk with rfl | hmem
        · exact hu_valid
        · exact hblks'_valid blk hmem
      · rw [List.getLast?_cons_of_ne_nil hblks'_ne] at hblk; exact hblks'_last blk hblk
      · simp [hw_split, hd_eq, hw'_eq]

private lemma div_block_eq (k j B : ℕ) (hj : j < B + 1) : (k * (B + 1) + j) / (B + 1) = k :=
  (Nat.div_eq_iff (Nat.succ_pos B)).mpr ⟨by nlinarith, by
    have h1 : k * B.succ + B.succ = k * (B + 1) + B + 1 := by simp [Nat.succ_eq_add_one]; ring
    omega⟩

private lemma mod_block_eq (k j B : ℕ) (hj : j < B + 1) : (k * (B + 1) + j) % (B + 1) = j := by
  have hdm := Nat.div_add_mod (k * (B + 1) + j) (B + 1)
  rw [div_block_eq k j B hj, Nat.mul_comm (B + 1) k] at hdm; omega

private lemma runCode0_cfgs (M : MicroCompiled tm) (x : List Bool) (B : ℕ) :
    ∀ (cs : List (HistCfg M)) (c : Fin 6),
      (c = 2 ∨ c = 3) → cs ≠ [] → (∀ cfg ∈ cs, ∀ k, (cfg.2.2 k).length ≤ B) →
      (∀ cfg, cs.getLast? = some cfg → outAcceptCode e₂ M cfg = 3) →
      runCode0 e₁ e₂ M x B 0 c (cs.flatMap fun cfg ↦ encodeCfgBlock M B cfg ++ [histDelim M]) =
        (0, 3) := by
  intro cs; induction cs with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons a cs ih =>
    intro c hc _ hsp hlast
    rw [List.flatMap_cons, runCode0_append]; dsimp only
    rw [runCode0_stepBlock e₁ e₂ M x B c (hc.elim Or.inl (Or.inr ∘ Or.inl)) a (hsp a (by simp))]
    cases cs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rw [hlast a rfl]; simp [List.flatMap_nil]
    | cons _ _ =>
      rw [List.getLast?_cons_cons] at hlast
      split_ifs
      · exact ih 3 (Or.inr rfl) (by simp) (fun z hz ↦ hsp z (by simp [hz])) hlast
      · exact ih 2 (Or.inl rfl) (by simp) (fun z hz ↦ hsp z (by simp [hz])) hlast

private lemma runCode1_cfgs (M : MicroCompiled tm) (B : ℕ) (cfg₀ : HistCfg M) (k : ℕ)
    (hsp : ∀ t ≤ k, ∀ j, (((microStep M.prog)^[t] cfg₀).2.2 j).length ≤ B) :
    runCode1 M B (histBlockLen M B) (initCode1 M)
      ([histDelim M] ++ ((List.range (k + 1)).map fun t ↦ (microStep M.prog)^[t] cfg₀).flatMap
        fun c ↦ encodeCfgBlock M B c ++ [histDelim M]) =
      (0, (2, microStepCtrl M.prog ((microStep M.prog)^[k] cfg₀).1
        ((microStep M.prog)^[k] cfg₀).2.1
        (microReadHead M.prog ((microStep M.prog)^[k] cfg₀).1
          ((microStep M.prog)^[k] cfg₀).2.2), (none, M.vInit, none))) := by
  induction k with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
      Function.iterate_zero_apply, List.flatMap_singleton]
    have hd1 : runCode1 M B (histBlockLen M B) (initCode1 M) [histDelim M] =
        (0, (1, (none, M.vInit), (none, M.vInit, none))) := by
      simp [runCode1_nil, runCode1_cons, stepCode1_def, initCode1_def, histDelim_def]
    rw [runCode1_append]; dsimp only
    rw [hd1, runCode1_stepBlock M B 1 (Or.inl rfl) _ _ cfg₀ (hsp 0 le_rfl)]; simp
  | succ k ihk =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
      List.flatMap_singleton, ← List.append_assoc, runCode1_append]; dsimp only
    rw [ihk (fun t ht j ↦ hsp t (by omega) j),
      runCode1_stepBlock M B 2 (Or.inr rfl) _ _ _ (hsp (k + 1) le_rfl)]
    simp [Function.iterate_succ_apply', microStep_def]

private lemma runCode2_cfgs (M : MicroCompiled tm) (B idx : ℕ) (hidx : idx < M.nK * (B + 1))
    (cfg₀ : HistCfg M) (k : ℕ)
    (hsp : ∀ t ≤ k, ∀ j, (((microStep M.prog)^[t] cfg₀).2.2 j).length ≤ B) :
    runCode2 M B idx (histBlockLen M B) (initCode2 M)
      ([histDelim M] ++ ((List.range (k + 1)).map fun t ↦ (microStep M.prog)^[t] cfg₀).flatMap
        fun c ↦ encodeCfgBlock M B c ++ [histDelim M]) =
      (0, (2, cfgCellAt M B ((microStep M.prog)^[k + 1] cfg₀) idx,
        (none, M.vInit, none, none, none))) := by
  induction k with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
      Function.iterate_zero_apply, List.flatMap_singleton]
    have hd2 : runCode2 M B idx (histBlockLen M B) (initCode2 M) [histDelim M] =
        (0, (1, none, (none, M.vInit, none, none, none))) := by
      simp [runCode2_nil, runCode2_cons, stepCode2_def, initCode2_def, histDelim_def]
    rw [runCode2_append]; dsimp only
    rw [hd2, runCode2_stepBlock M B idx hidx 1 (Or.inl rfl) _ _ cfg₀ (hsp 0 le_rfl)]; simp
  | succ k ihk =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
      List.flatMap_singleton, ← List.append_assoc, runCode2_append]; dsimp only
    rw [ihk (fun t ht j ↦ hsp t (by omega) j),
      runCode2_stepBlock M B idx hidx 2 (Or.inr rfl) _ _ _ (hsp (k + 1) le_rfl)]
    simp [Function.iterate_succ_apply']

private lemma accepts_dfa0_iff (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (i : Fin (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata) (hi : i.val = 0) (w : HistWord M) :
    (buildHistoryDFAFamily e₁ e₂ M x B).Accepts i (toDFAWord M w) ↔
      runCode0 e₁ e₂ M x B (histBlockLen M B) 0 w = (0, 3) := by
  rcases i with ⟨ival, hival⟩; dsimp only at hi; subst hi
  have hlt : histBlockLen M B < histStateMod M B := by simp [histStateMod_def]
  have hinit : (buildHistoryDFAFamily e₁ e₂ M x B).init ⟨0, hival⟩ =
      encodeHistState M B (histBlockLen M B) (0 : Fin 6).val hlt
        ((0 : Fin 6).isLt.trans_le (six_le_histCodeCount M)) := rfl
  have hev : (buildHistoryDFAFamily e₁ e₂ M x B).accept ⟨0, hival⟩
      ((buildHistoryDFAFamily e₁ e₂ M x B).run ⟨0, hival⟩
        ((buildHistoryDFAFamily e₁ e₂ M x B).init ⟨0, hival⟩) (toDFAWord M w)) = true ↔
      runCode0 e₁ e₂ M x B (histBlockLen M B) 0 w = (0, 3) := by
    rw [buildHistoryDFAFamily_accept_def]; dsimp only [acceptCode0_def]
    rw [hinit, historyDFA_run_zero e₁ e₂ M x B hival (histBlockLen M B) hlt 0 w]
    rw [encodeHistState_mod, encodeHistState_div]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte,
      dite_eq_left (runCode0 e₁ e₂ M x B (histBlockLen M B) 0 w).2.isLt, beq_iff_eq, Fin.ext_iff]
    exact ⟨fun h ↦ Prod.ext h.1 (Fin.ext h.2),
      fun h ↦ ⟨congrArg Prod.fst h, congrArg Fin.val (congrArg Prod.snd h)⟩⟩
  exact ⟨fun h ↦ hev.mp h, fun h ↦ hev.mpr h⟩

private lemma accepts_dfa1_iff (M : MicroCompiled tm) (x : List Bool) (B : ℕ)
    (i : Fin (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata) (hi : i.val = 1) (w : HistWord M) :
    (buildHistoryDFAFamily e₁ e₂ M x B).Accepts i (toDFAWord M w) ↔
      (runCode1 M B (histBlockLen M B) (initCode1 M) w).1 = 0 ∧
      (runCode1 M B (histBlockLen M B) (initCode1 M) w).2.1 = 2 := by
  rcases i with ⟨ival, hival⟩; dsimp only at hi; subst hi
  let eC := Fintype.equivFin (HistCode1 M)
  have hlt : histBlockLen M B < histStateMod M B := by simp [histStateMod_def]
  have hinit : (buildHistoryDFAFamily e₁ e₂ M x B).init ⟨1, hival⟩ =
      encodeHistState M B (histBlockLen M B) (eC (initCode1 M)).val hlt
        ((eC (initCode1 M)).isLt.trans_le (card_histCode1_le M)) := by
    ext; rw [buildHistoryDFAFamily_init_def, encodeHistState_def]; simp [eC]
  have hev : (buildHistoryDFAFamily e₁ e₂ M x B).accept ⟨1, hival⟩
      ((buildHistoryDFAFamily e₁ e₂ M x B).run ⟨1, hival⟩
        ((buildHistoryDFAFamily e₁ e₂ M x B).init ⟨1, hival⟩) (toDFAWord M w)) = true ↔
      (runCode1 M B (histBlockLen M B) (initCode1 M) w).1 = 0 ∧
      (runCode1 M B (histBlockLen M B) (initCode1 M) w).2.1 = 2 := by
    rw [buildHistoryDFAFamily_accept_def]; dsimp only [acceptCode1_def]
    rw [hinit, historyDFA_run_one e₁ e₂ M x B hival (histBlockLen M B) hlt (initCode1 M) w]
    rw [encodeHistState_mod, encodeHistState_div, ite_eq_right one_ne_zero,
      dite_eq_left (eC _).isLt]
    simp [eC]
  exact ⟨fun h ↦ hev.mp h, fun h ↦ hev.mpr h⟩

private lemma accepts_dfa2_iff (M : MicroCompiled tm) (x : List Bool) (B idx : ℕ)
    (i : Fin (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata) (hi : i.val = 2 + idx)
    (w : HistWord M) :
    (buildHistoryDFAFamily e₁ e₂ M x B).Accepts i (toDFAWord M w) ↔
      (runCode2 M B idx (histBlockLen M B) (initCode2 M) w).1 = 0 ∧
      (runCode2 M B idx (histBlockLen M B) (initCode2 M) w).2.1 = 2 := by
  rcases i with ⟨ival, hival⟩; dsimp only at hi; subst hi
  let eC := Fintype.equivFin (HistCode2 M)
  have hlt : histBlockLen M B < histStateMod M B := by simp [histStateMod_def]
  have hinit : (buildHistoryDFAFamily e₁ e₂ M x B).init ⟨2 + idx, hival⟩ =
      encodeHistState M B (histBlockLen M B) (eC (initCode2 M)).val hlt
        ((eC (initCode2 M)).isLt.trans_le (card_histCode2_le M)) := by
    ext; rw [buildHistoryDFAFamily_init_def, encodeHistState_def]
    rw [ite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega)]
  have hev : (buildHistoryDFAFamily e₁ e₂ M x B).accept ⟨2 + idx, hival⟩
      ((buildHistoryDFAFamily e₁ e₂ M x B).run ⟨2 + idx, hival⟩
        ((buildHistoryDFAFamily e₁ e₂ M x B).init ⟨2 + idx, hival⟩) (toDFAWord M w)) = true ↔
      (runCode2 M B idx (histBlockLen M B) (initCode2 M) w).1 = 0 ∧
      (runCode2 M B idx (histBlockLen M B) (initCode2 M) w).2.1 = 2 := by
    rw [buildHistoryDFAFamily_accept_def]; dsimp only [acceptCode2_def]
    rw [hinit, historyDFA_run_cell e₁ e₂ M x B idx hival (histBlockLen M B) hlt (initCode2 M) w]
    rw [encodeHistState_mod, encodeHistState_div, ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_left (eC _).isLt]
    simp [eC]
  exact ⟨fun h ↦ hev.mp h, fun h ↦ hev.mpr h⟩

private lemma runCode1_next_ctrl_eq (M : MicroCompiled tm) (B : ℕ) (cfg₀ cfg_next : HistCfg M)
    (t : ℕ) (blk suf : HistWord M) (hvalid : IsValidRawBlock M B blk)
    (hsp : ∀ s ≤ t, ∀ k, (((microStep M.prog)^[s] cfg₀).2.2 k).length ≤ B)
    (hnext : cfg_next = microStep M.prog ((microStep M.prog)^[t] cfg₀))
    (hacc1 : (runCode1 M B (histBlockLen M B) (initCode1 M)
      (([histDelim M] ++ ((List.range (t + 1)).map fun s ↦
        (microStep M.prog)^[s] cfg₀).flatMap fun c ↦ encodeCfgBlock M B c ++ [histDelim M]) ++
        (blk ++ suf))).2.1 = 2) :
    blockGet M blk 0 = cfgTokenAt M B cfg_next 0 ∧
    blockGet M blk 1 = cfgTokenAt M B cfg_next 1 := by
  have hnot3 : (runCode1 M B (histBlockLen M B) (initCode1 M)
      (([histDelim M] ++ ((List.range (t + 1)).map fun s ↦
        (microStep M.prog)^[s] cfg₀).flatMap fun c ↦ encodeCfgBlock M B c ++ [histDelim M]) ++
        (blk ++ suf))).2.1 ≠ 3 := by rw [hacc1]; decide
  rw [runCode1_append] at hnot3; dsimp only at hnot3
  rw [runCode1_cfgs M B cfg₀ t hsp] at hnot3
  have hcfg' : microStepCtrl M.prog ((microStep M.prog)^[t] cfg₀).1
      ((microStep M.prog)^[t] cfg₀).2.1
      (microReadHead M.prog ((microStep M.prog)^[t] cfg₀).1
        ((microStep M.prog)^[t] cfg₀).2.2) = (cfg_next.1, cfg_next.2.1) := by
    rw [hnext]; rfl
  rw [hcfg'] at hnot3
  rcases hvalid with ⟨hlen_n, ⟨opc_n, hopc_n⟩, ⟨v_n, hv_n⟩, _⟩
  have hL2 : 2 ≤ blk.length := by simp [hlen_n, histBlockLen_def]
  have hb_split : blk = [blk[0], blk[1]] ++ blk.drop 2 := by
    rcases blk with _ | ⟨b0, _ | ⟨b1, brest⟩⟩
    · simp at hL2
    · simp at hL2
    · rfl
  rw [blockGet_eq _ _ 0 (by omega)] at hopc_n; rw [blockGet_eq _ _ 1 (by omega)] at hv_n
  have hblk_suf : blk ++ suf = blk[0] :: (blk[1] :: (blk.drop 2 ++ suf)) := by
    conv_lhs => rw [hb_split]
    rfl
  rw [hblk_suf] at hnot3
  have hnK : 0 < M.nK := Fin.pos (M.eK tm.k₀)
  have hLgt0 : 0 < histBlockLen M B := histBlockLen_pos M B
  have hLgt1 : 1 < histBlockLen M B := by dsimp only [histBlockLen_def]; nlinarith
  have hopc_eq : opc_n = cfg_next.1 := by
    by_contra hne
    have hs0 : stepCode1 M B 0 (2, (cfg_next.1, cfg_next.2.1), (none, M.vInit, none))
        (decodeHistToken M blk[0]) = (0, sinkCode1 M) := by
      cases opc_n <;>
        simp [stepCode1_def, hopc_n, hne, show (0 : ℕ) ≠ histBlockLen M B by omega, hLgt0]
    rw [runCode1_cons, hs0, runCode1_sink_phase M B 0 (sinkCode1 M) rfl] at hnot3
    exact hnot3 rfl
  have hv_eq : v_n = cfg_next.2.1 := by
    by_contra hne
    have hs01 : runCode1 M B 0 (2, (cfg_next.1, cfg_next.2.1), (none, M.vInit, none))
        [blk[0], blk[1]] = (0, sinkCode1 M) := by
      have hs0 : stepCode1 M B 0 (2, (cfg_next.1, cfg_next.2.1), (none, M.vInit, none))
          (decodeHistToken M blk[0]) =
          (1, 2, (cfg_next.1, cfg_next.2.1), cfg_next.1, M.vInit, none) := by
        cases opc_n <;>
          simp [stepCode1_def, hopc_n, hopc_eq, show (0 : ℕ) ≠ histBlockLen M B by omega, hLgt0]
      have hs1 : stepCode1 M B 1 (2, (cfg_next.1, cfg_next.2.1), cfg_next.1, M.vInit, none)
          (decodeHistToken M blk[1]) = (0, sinkCode1 M) := by
        simp [stepCode1_def, hv_n, hne, show (1 : ℕ) ≠ histBlockLen M B by omega, hLgt1]
      rw [runCode1_cons, hs0, runCode1_cons, hs1, runCode1_nil]
    rw [show blk[0] :: (blk[1] :: (blk.drop 2 ++ suf)) = [blk[0], blk[1]] ++ (blk.drop 2 ++ suf)
          from rfl, runCode1_append] at hnot3; dsimp only at hnot3
    rw [hs01, runCode1_sink_phase M B 0 (sinkCode1 M) rfl] at hnot3
    exact hnot3 rfl
  refine ⟨?_, ?_⟩
  · rw [blockGet_eq _ _ 0 (by omega), hopc_n, hopc_eq]; dsimp only [cfgTokenAt_def]
    cases cfg_next.1 <;> rfl
  · rw [blockGet_eq _ _ 1 (by omega), hv_n, hv_eq]; rfl

private lemma runCode2_next_cell_eq (M : MicroCompiled tm) (B r : ℕ) (hr : r < M.nK * (B + 1))
    (cfg₀ cfg_next : HistCfg M) (t : ℕ) (blk suf : HistWord M)
    (hvalid : IsValidRawBlock M B blk)
    (hsp : ∀ s ≤ t, ∀ k, (((microStep M.prog)^[s] cfg₀).2.2 k).length ≤ B)
    (hnext : cfg_next = microStep M.prog ((microStep M.prog)^[t] cfg₀))
    (hacc2 : (runCode2 M B r (histBlockLen M B) (initCode2 M)
      (([histDelim M] ++ ((List.range (t + 1)).map fun s ↦
        (microStep M.prog)^[s] cfg₀).flatMap fun c ↦ encodeCfgBlock M B c ++ [histDelim M]) ++
        (blk ++ suf))).2.1 = 2) :
    blockGet M blk (2 + r) = cfgTokenAt M B cfg_next (2 + r) := by
  have hnot3 : (runCode2 M B r (histBlockLen M B) (initCode2 M)
      (([histDelim M] ++ ((List.range (t + 1)).map fun s ↦
        (microStep M.prog)^[s] cfg₀).flatMap fun c ↦ encodeCfgBlock M B c ++ [histDelim M]) ++
        (blk ++ suf))).2.1 ≠ 3 := by rw [hacc2]; decide
  rw [runCode2_append] at hnot3; dsimp only at hnot3
  rw [runCode2_cfgs M B r hr cfg₀ t hsp, Function.iterate_succ_apply', ← hnext] at hnot3
  rcases hvalid with ⟨hlen_n, ⟨opc_n, hopc_n⟩, ⟨v_n, hv_n⟩, hcells_n⟩
  obtain ⟨cell_r, _, hcell_r⟩ := hcells_n r hr
  have h2r_lt : 2 + r < blk.length := by simp [hlen_n, histBlockLen_def]; omega
  rw [blockGet_eq _ _ (2 + r) h2r_lt] at hcell_r ⊢
  have hcell_eq : cell_r = cfgCellAt M B cfg_next r := by
    by_contra hne
    have hwalk : ∀ j ≤ 2 + r,
        (runCode2 M B r 0 (2, cfgCellAt M B cfg_next r,
          (none, M.vInit, none, none, none)) (blk.take j)).1 = j ∧
        (runCode2 M B r 0 (2, cfgCellAt M B cfg_next r,
          (none, M.vInit, none, none, none)) (blk.take j)).2.1 = 2 ∧
        (runCode2 M B r 0 (2, cfgCellAt M B cfg_next r,
          (none, M.vInit, none, none, none)) (blk.take j)).2.2.1 = cfgCellAt M B cfg_next r := by
      intro j; induction j with
      | zero => intro _; exact ⟨rfl, rfl, rfl⟩
      | succ j ihj =>
        intro hj; rw [List.take_succ_eq_append_getElem (by omega), runCode2_append]; dsimp only
        obtain ⟨hpj, hphj, hexpj⟩ := ihj (by omega)
        have hj_lt : j < histBlockLen M B := by dsimp only [histBlockLen_def]; omega
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [blockGet_eq _ _ 0 (by omega)] at hopc_n
          cases opc_n <;> simp [runCode2_nil, runCode2_cons, stepCode2_def, hopc_n, hj_lt,
            show (0 : ℕ) ≠ histBlockLen M B by omega]
        · rcases eq_or_ne j 1 with rfl | hj1
          · rw [blockGet_eq _ _ 1 (by omega)] at hv_n
            simp [runCode2_nil, runCode2_cons, stepCode2_def, hpj, hphj, hexpj, hv_n, hj_lt,
              show (1 : ℕ) ≠ histBlockLen M B by omega]
          · obtain ⟨cj, _, hcj⟩ := hcells_n (j - 2) (by omega)
            rw [show 2 + (j - 2) = j by omega, blockGet_eq _ _ j (by omega)] at hcj
            cases cj <;>
              simp [runCode2_nil, runCode2_cons, stepCode2_def, hpj, hphj, hexpj, hcj, hj_lt,
                show j ≠ histBlockLen M B by omega, show j ≠ 0 by omega, hj1,
                show j ≠ 2 + r by omega]
    obtain ⟨hp2r, hph2r, hexp2r⟩ := hwalk (2 + r) le_rfl
    have hsplit_2r : blk ++ suf =
        blk.take (2 + r) ++ (blk[2 + r] :: (blk.drop (2 + r + 1) ++ suf)) := by
      have h1 := List.take_append_drop (2 + r) blk
      have h2 := List.drop_eq_getElem_cons h2r_lt
      rw [h2] at h1; conv_lhs => rw [← h1]
      simp only [List.append_assoc, List.cons_append]
    rw [hsplit_2r, runCode2_append] at hnot3; dsimp only at hnot3
    rw [hp2r] at hnot3
    rcases hst2r : (runCode2 M B r 0 (2, cfgCellAt M B cfg_next r,
        (none, M.vInit, none, none, none)) (blk.take (2 + r))).2 with ⟨ph, expC, restSt⟩
    rw [hst2r] at hph2r hexp2r; dsimp only at hph2r hexp2r; subst hph2r; subst hexp2r
    have hfail2r : stepCode2 M B r (2 + r) (2, cfgCellAt M B cfg_next r, restSt)
        (decodeHistToken M blk[2 + r]) = (0, sinkCode2 M) := by
      cases cell_r <;> simp [stepCode2_def, hcell_r, hne,
        show 2 + r ≠ histBlockLen M B by dsimp only [histBlockLen_def]; omega,
        show 2 + r < histBlockLen M B by dsimp only [histBlockLen_def]; omega,
        show 2 + r ≠ 1 by omega]
    rw [runCode2_cons, hst2r, hfail2r, runCode2_sink_phase M B r 0 (sinkCode2 M) rfl] at hnot3
    exact hnot3 rfl
  have hk_lt : r / (B + 1) < M.nK := div_lt_of_lt_mul (Nat.succ_pos B) hr
  rw [hcell_r, hcell_eq]
  simp only [cfgCellAt_def, cfgTokenAt_def, dite_eq_left hk_lt, show 2 + r ≠ 0 by omega,
    show 2 + r ≠ 1 by omega, Nat.add_sub_cancel_left, ↓reduceIte]
  cases (cfg_next.2.2 ⟨r / (B + 1), hk_lt⟩).reverse[r % (B + 1)]? <;> rfl

/-- The factored computation-history DFA family has empty intersection if and only if
`compileFinTM2 tm` accepts `x` within space `S` (`d_out = true`). -/
theorem buildHistoryDFAFamily_isIntersectionEmpty_iff
    (x : List Bool) (d_out : Bool) (S B : ℕ)
    (hxB : x.length ≤ B) (hSB : S + (compileFinTM2 tm).maxDepth ≤ B)
    (hout : TM2OutputsInSpace tm (x.map e₁.invFun) (some ([d_out].map e₂.invFun)) S) :
    (buildHistoryDFAFamily e₁ e₂ (compileFinTM2 tm) x B).IsIntersectionEmpty ↔ d_out = true := by
  let _ := tm.kFin; set M := compileFinTM2 tm; let F := buildHistoryDFAFamily e₁ e₂ M x B
  let cfg₀ : HistCfg M := M.initMicro (x.map e₁.invFun)
  obtain ⟨steps, heval, hspace⟩ := Turing.tm2OutputsInSpace_iff.mp hout
  obtain ⟨d_steps, hpc_none, hout_head, hlen_all⟩ := compileFinTM2_sim_space heval
    (fun t ht c hc ↦ (TM2.Cfg.totalSpace_def c) ▸ hspace t ht c hc)
  change ((microStep M.prog)^[d_steps] cfg₀).1 = none at hpc_none
  change (((microStep M.prog)^[d_steps] cfg₀).2.2 (M.eK tm.k₁)).head?.bind (M.ev tm.k₁) =
    ([d_out].map e₂.invFun).head? at hout_head
  change ∀ t ≤ d_steps, ∀ k : Fin M.nK,
    (((microStep M.prog)^[t] cfg₀).2.2 k).length ≤ S + M.maxDepth at hlen_all
  have hd_pos : 1 ≤ d_steps := by
    by_contra h0; push Not at h0; obtain rfl : d_steps = 0 := by omega
    simp [cfg₀, MicroCompiled.initMicro_def] at hpc_none
  have hL0 : 0 < histBlockLen M B := by simp [histBlockLen_def]
  have hL1 : 1 < histBlockLen M B := by simp [histBlockLen_def]; omega
  constructor
  · intro hemp; by_contra hd_false
    have hd_eq : d_out = false := Bool.eq_false_iff.mpr hd_false; subst hd_eq
    let cfgs := (List.range (d_steps + 1)).map fun t ↦ (microStep M.prog)^[t] cfg₀
    obtain ⟨i, hi_not⟩ := hemp (toDFAWord M (encodeTrace M B cfgs)); apply hi_not
    have hsp_t : ∀ t ≤ d_steps, ∀ k : Fin M.nK, (((microStep M.prog)^[t] cfg₀).2.2 k).length ≤ B :=
      fun t ht k ↦ (hlen_all t ht k).trans hSB
    by_cases hi0 : i.val = 0
    · rw [accepts_dfa0_iff e₁ e₂ M x B i hi0]
      have hsplit_cfgs : cfgs =
          cfg₀ :: (List.range d_steps).map (fun t ↦ (microStep M.prog)^[t + 1] cfg₀) := by
        dsimp only [cfgs]; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      have htrace_eq : encodeTrace M B cfgs =
          [histDelim M] ++ (encodeCfgBlock M B cfg₀ ++ [histDelim M]) ++
            (((List.range d_steps).map fun t ↦ (microStep M.prog)^[t + 1] cfg₀).flatMap
              fun c ↦ encodeCfgBlock M B c ++ [histDelim M]) := by
        rw [hsplit_cfgs]; simp [encodeTrace_def, histDelim_def, List.append_assoc]
      rw [htrace_eq, runCode0_append, runCode0_append]; dsimp only
      rw [show runCode0 e₁ e₂ M x B (histBlockLen M B) 0 [histDelim M] = (0, 1) by
          rw [runCode0_cons, runCode0_nil, stepCode0_def]; simp [histDelim_def], runCode0_initBlock]
      let tail := (List.range d_steps).map fun t ↦ (microStep M.prog)^[t + 1] cfg₀
      refine runCode0_cfgs e₁ e₂ M x B tail 2 (Or.inl rfl)
        (by dsimp only [tail]; intro h; have := congrArg List.length h; simp at this; omega)
        (fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
          exact hsp_t _ (by omega))
        (fun cfg hcfg ↦ ?_)
      have htail_eq : tail.getLast? = some ((microStep M.prog)^[d_steps] cfg₀) := by
        dsimp only [tail]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd_pos
        rw [Nat.add_comm 1 k, List.range_succ, List.map_append,
          List.getLast?_append_of_ne_nil _ (by simp)]; simp
      rw [htail_eq, Option.some.injEq] at hcfg; subst hcfg
      dsimp only [outAcceptCode_def]; rw [hpc_none, hout_head]; simp
    · by_cases hi1 : i.val = 1
      · rw [accepts_dfa1_iff e₁ e₂ M x B i hi1]; dsimp only [encodeTrace_def, cfgs]
        rw [runCode1_cfgs M B cfg₀ d_steps hsp_t]; exact ⟨rfl, rfl⟩
      · let idx := i.val - 2
        have hidx_lt : idx < M.nK * (B + 1) := by
          have hi := i.isLt
          have hnum : (buildHistoryDFAFamily e₁ e₂ M x B).numAutomata = 2 + M.nK * (B + 1) := by
            rw [buildHistoryDFAFamily_numAutomata, histBlockLen_def]
          omega
        rw [accepts_dfa2_iff e₁ e₂ M x B idx i (by omega)]; dsimp only [encodeTrace_def, cfgs]
        rw [runCode2_cfgs M B idx hidx_lt cfg₀ d_steps hsp_t]; exact ⟨rfl, rfl⟩
  · intro hd_true; by_contra hnot_emp
    simp only [FinDFAFamily.isIntersectionEmpty_iff] at hnot_emp
    push Not at hnot_emp; obtain ⟨w, hw_acc⟩ := hnot_emp
    let w' : HistWord M := w.map fun a ↦ ⟨a.val, by
      have ha := a.isLt
      have hsym : (buildHistoryDFAFamily e₁ e₂ M x B).nSymPred = histSymCount M - 1 :=
        buildHistoryDFAFamily_nSymPred e₁ e₂ M x B
      have := histSymCount_pos M; omega⟩
    have hw_eq : toDFAWord M w' = w := by
      clear hw_acc; induction w with
      | nil => rfl
      | cons a ws ih =>
        dsimp only [w']; rw [List.map_cons, toDFAWord_cons]
        exact congrArg₂ List.cons (Fin.ext rfl) ih
    have hacc0 := hw_acc ⟨0, hL0⟩; rw [← hw_eq, accepts_dfa0_iff e₁ e₂ M x B _ rfl] at hacc0
    rcases hw' : w' with _ | ⟨a₀, w₁⟩
    · rw [hw'] at hacc0; simp [runCode0_nil, histBlockLen_def] at hacc0
    · rw [hw'] at hacc0
      have ha₀ : a₀ = histDelim M := by
        rw [runCode0_cons, stepCode0_def] at hacc0
        simp only [show (0 : Fin 6) ≠ 5 by decide, ↓reduceIte] at hacc0
        cases htok : decodeHistToken M a₀ <;> simp only [htok] at hacc0
        · rw [← encodeHistToken_decodeHistToken M a₀, htok]; rfl
        all_goals (have hs := congrArg Prod.snd hacc0; rw [runCode0_sink_snd] at hs; cases hs)
      rw [ha₀] at hacc0
      rw [runCode0_cons, stepCode0_def] at hacc0
      simp only [histDelim_def, decodeHistToken_encodeHistToken,
        show (0 : Fin 6) ≠ 5 by decide, ↓reduceIte] at hacc0
      obtain ⟨blks, hblks_ne, hblks_head, hblks_valid, hblks_last, hw₁_eq⟩ :=
        runCode0_extract_blocks e₁ e₂ M x B hxB w₁.length w₁ 1 rfl (Or.inl rfl) hacc0
      have hw'_full : w' = [histDelim M] ++ blks.flatMap (fun blk ↦ blk ++ [histDelim M]) := by
        rw [hw', ha₀, hw₁_eq]; rfl
      have hblks_prefix : ∀ k ≤ blks.length,
          blks.take k =
            (List.range k).map (fun s ↦ encodeCfgBlock M B ((microStep M.prog)^[s] cfg₀)) ∧
          ∀ t < k, ∀ j : Fin M.nK, (((microStep M.prog)^[t] cfg₀).2.2 j).length ≤ B := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have hh := hblks_head rfl
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk, Option.some.injEq] at hh
            rw [List.take_succ_eq_append_getElem hk, List.take_zero, List.nil_append,
              List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
              Function.iterate_zero_apply]
            refine ⟨by simp only [List.singleton_inj]; exact hh, fun t ht j ↦ ?_⟩
            obtain rfl : t = 0 := by omega
            simp only [Function.iterate_zero_apply, cfg₀, MicroCompiled.initMicro_def]
            split_ifs with hk' <;> simp [hxB]
          · obtain ⟨htake_k, hsp_k⟩ := ihk (by omega)
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk_pos
            rw [Nat.add_comm 1 t] at hk htake_k hsp_k ⊢
            set cfg_next := microStep M.prog ((microStep M.prog)^[t] cfg₀)
            have hcfg_next : (microStep M.prog)^[t + 1] cfg₀ = cfg_next :=
              Function.iterate_succ_apply' _ _ _
            have hblk_next_valid := hblks_valid blks[t + 1] (List.getElem_mem hk)
            have hw'_decomp : w' =
                ([histDelim M] ++
                  ((List.range (t + 1)).map fun s ↦ (microStep M.prog)^[s] cfg₀).flatMap
                    (fun c ↦ encodeCfgBlock M B c ++ [histDelim M])) ++
                (blks[t + 1] ++ ([histDelim M] ++
                  (blks.drop (t + 1 + 1)).flatMap fun blk ↦ blk ++ [histDelim M])) := by
              have hblk_eq :
                  blks = blks.take (t + 1) ++ (blks[t + 1] :: blks.drop (t + 1 + 1)) := by
                have h1 := List.take_append_drop (t + 1) blks
                rw [List.drop_eq_getElem_cons hk] at h1; exact h1.symm
              conv_lhs => rw [hw'_full, hblk_eq]
              rw [List.flatMap_append, List.flatMap_cons, htake_k]
              simp only [List.flatMap_map, List.append_assoc]
            have hacc1 := hw_acc ⟨1, by
              rw [buildHistoryDFAFamily_numAutomata, histBlockLen_def]; omega⟩
            rw [← hw_eq, accepts_dfa1_iff e₁ e₂ M x B _ rfl, hw'_decomp] at hacc1
            have hctrl_match := runCode1_next_ctrl_eq M B cfg₀ cfg_next t blks[t + 1] _
              hblk_next_valid (fun s hs j ↦ hsp_k s (by omega) j) rfl hacc1.2
            have hcell_match : ∀ r (hr : r < M.nK * (B + 1)),
                blockGet M blks[t + 1] (2 + r) = cfgTokenAt M B cfg_next (2 + r) := fun r hr ↦ by
              have hacc_r := hw_acc ⟨2 + r, by
                rw [buildHistoryDFAFamily_numAutomata, histBlockLen_def]; omega⟩
              rw [← hw_eq, accepts_dfa2_iff e₁ e₂ M x B r _ rfl, hw'_decomp] at hacc_r
              exact runCode2_next_cell_eq M B r hr cfg₀ cfg_next t blks[t + 1] _
                hblk_next_valid (fun s hs j ↦ hsp_k s (by omega) j) rfl hacc_r.2
            have hblk_next_eq : blks[t + 1] = encodeCfgBlock M B cfg_next := by
              refine List.ext_getElem (by simp [encodeCfgBlock_def, hblk_next_valid.1]) ?_
              intro pos h1 h2
              simp only [encodeCfgBlock_def, List.getElem_map, List.getElem_range]
              rw [← encodeHistToken_decodeHistToken M (blks[t + 1][pos]'h1),
                ← blockGet_eq _ _ pos h1]
              refine congrArg (encodeHistToken M) ?_
              rcases Nat.eq_zero_or_pos pos with rfl | hpos
              · exact hctrl_match.1
              · rcases eq_or_ne pos 1 with rfl | hpos1
                · exact hctrl_match.2
                · have hr : pos - 2 < M.nK * (B + 1) := by
                    have := hblk_next_valid.1; dsimp only [histBlockLen_def] at this; omega
                  have hcm := hcell_match (pos - 2) hr
                  rwa [show 2 + (pos - 2) = pos by omega] at hcm
            have hsp_next : ∀ j : Fin M.nK, (cfg_next.2.2 j).length ≤ B := fun j ↦ by
              let r := j.val * (B + 1) + B
              have hr : r < M.nK * (B + 1) := by
                have hmul : (j.val + 1) * (B + 1) ≤ M.nK * (B + 1) := Nat.mul_le_mul_right _ j.isLt
                dsimp only [r]; nlinarith
              obtain ⟨cell, hcellB, htok⟩ := hblk_next_valid.2.2.2 r hr
              rw [hcellB (mod_block_eq j.val B B (Nat.lt_succ_self B)), hblk_next_eq,
                encodeCfgBlock_getElem M B cfg_next (2 + r)
                  (by dsimp only [histBlockLen_def]; omega)] at htok
              have hdiv_j : r / (B + 1) = j.val := div_block_eq j.val B B (Nat.lt_succ_self B)
              have hfin_j : (⟨r / (B + 1), by have := j.isLt; omega⟩ : Fin M.nK) = j :=
                Fin.ext hdiv_j
              simp only [cfgTokenAt_def, show 2 + r ≠ 0 by omega, show 2 + r ≠ 1 by omega,
                Nat.add_sub_cancel_left, ↓reduceIte,
                dite_eq_left (show r / (B + 1) < M.nK by omega), hfin_j] at htok
              rw [mod_block_eq j.val B B (Nat.lt_succ_self B)] at htok
              cases hrev : (cfg_next.2.2 j).reverse[B]? with
              | none =>
                have hlen_lt : (cfg_next.2.2 j).reverse.length < B + 1 := by
                  by_contra hge; push Not at hge
                  rw [List.getElem?_eq_getElem (by omega)] at hrev; cases hrev
                simp at hlen_lt; omega
              | some c => rw [hrev] at htok; cases htok
            refine ⟨?_, fun s hs j ↦ ?_⟩
            · conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton, hcfg_next]
              rw [List.take_succ_eq_append_getElem hk, htake_k, hblk_next_eq]
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
              · exact hsp_k s hlt j
              · rw [hcfg_next]; exact hsp_next j
      obtain ⟨hblks_all_take, hsp_all⟩ := hblks_prefix blks.length le_rfl
      rw [List.take_length] at hblks_all_take
      have hlen_pos : 1 ≤ blks.length := List.length_pos_of_ne_nil hblks_ne
      let tEnd := blks.length - 1; have htEnd_lt : tEnd < blks.length := by omega
      have hblk_end : blks[tEnd] = encodeCfgBlock M B ((microStep M.prog)^[tEnd] cfg₀) := by
        rw [List.getElem_of_eq hblks_all_take]; simp
      have hlast_eq : blks.getLast? = some blks[tEnd] := by
        rw [List.getLast?_eq_getElem?]; change blks[tEnd]? = some blks[tEnd]
        exact List.getElem?_eq_getElem htEnd_lt
      obtain ⟨hopc_end_tok, hout_end_tok⟩ := hblks_last blks[tEnd] hlast_eq
      rw [hblk_end, encodeCfgBlock_getElem M B _ 0 (by simp [histBlockLen_def])] at hopc_end_tok
      have hopc_end : ((microStep M.prog)^[tEnd] cfg₀).1 = none := by
        dsimp only [cfgTokenAt_def] at hopc_end_tok
        cases h : ((microStep M.prog)^[tEnd] cfg₀).1 <;> simp [h] at hopc_end_tok; rfl
      have hcfg_eq_res : (microStep M.prog)^[tEnd] cfg₀ = (microStep M.prog)^[d_steps] cfg₀ := by
        rcases le_or_gt tEnd d_steps with hle | hgt
        · obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hle
          rw [hrem, Nat.add_comm tEnd rem, Function.iterate_add_apply]
          rcases h : (microStep M.prog)^[tEnd] cfg₀ with ⟨opc, v, S⟩
          rw [h] at hopc_end; dsimp only at hopc_end; subst hopc_end
          exact (iterate_microStep_none M.prog v S rem).symm
        · obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
          rw [hrem, Nat.add_comm d_steps rem, Function.iterate_add_apply]
          rcases h : (microStep M.prog)^[d_steps] cfg₀ with ⟨opc, v, S⟩
          rw [h] at hpc_none; dsimp only at hpc_none; subst hpc_none
          exact iterate_microStep_none M.prog v S rem
      have hout_res :
          (((microStep M.prog)^[d_steps] cfg₀).2.2 (M.eK tm.k₁)).head?.bind (M.ev tm.k₁) =
            some (e₂.invFun true) := by rw [hout_head, hd_true]; simp
      rw [← hcfg_eq_res] at hout_res
      rcases hstk_k1 : ((microStep M.prog)^[tEnd] cfg₀).2.2 (M.eK tm.k₁) with _ | ⟨topSym, restStk⟩
      · rw [hstk_k1] at hout_res; simp at hout_res
      · rw [hstk_k1] at hout_res; simp only [List.head?_cons, Option.bind_some] at hout_res
        have hlen_k1 : (topSym :: restStk).length ≤ B :=
          hstk_k1 ▸ hsp_all tEnd htEnd_lt (M.eK tm.k₁)
        simp only [List.length_cons] at hlen_k1
        let r_top := (M.eK tm.k₁).val * (B + 1) + restStk.length
        have hr_top : r_top < M.nK * (B + 1) := by
          have hmul : ((M.eK tm.k₁).val + 1) * (B + 1) ≤ M.nK * (B + 1) :=
            Nat.mul_le_mul_right _ (M.eK tm.k₁).isLt
          dsimp only [r_top]; nlinarith
        have hdiv_top : r_top / (B + 1) = (M.eK tm.k₁).val :=
          div_block_eq (M.eK tm.k₁).val restStk.length B (by omega)
        have hmod_top : r_top % (B + 1) = restStk.length :=
          mod_block_eq (M.eK tm.k₁).val restStk.length B (by omega)
        have hblank_top : ∀ r' < M.nK * (B + 1), r_top < r' → r' / (B + 1) = (M.eK tm.k₁).val →
            blockGet M blks[tEnd] (2 + r') = .cellNone := by
          intro r' hr' hlt' hdiv'
          rw [hblk_end,
            encodeCfgBlock_getElem M B _ (2 + r') (by dsimp only [histBlockLen_def]; omega)]
          simp only [cfgTokenAt_def, show 2 + r' ≠ 0 by omega, show 2 + r' ≠ 1 by omega,
            Nat.add_sub_cancel_left, ↓reduceIte, dite_eq_left (M.eK tm.k₁).isLt, hdiv', hstk_k1]
          have hdm := Nat.div_add_mod r' (B + 1); have hm := Nat.mul_comm (B + 1) (r' / (B + 1))
          rw [hm, hdiv'] at hdm
          have hmod_gt : restStk.length < r' % (B + 1) := by dsimp only [r_top] at hlt'; omega
          rw [List.getElem?_eq_none (by simp; omega)]
        have htok_top := hout_end_tok r_top hr_top hdiv_top hblank_top topSym (by
          rw [hblk_end,
            encodeCfgBlock_getElem M B _ (2 + r_top) (by dsimp only [histBlockLen_def]; omega)]
          simp only [cfgTokenAt_def, show 2 + r_top ≠ 0 by omega, show 2 + r_top ≠ 1 by omega,
            Nat.add_sub_cancel_left, ↓reduceIte, dite_eq_left (M.eK tm.k₁).isLt, hdiv_top, hmod_top,
            hstk_k1, List.reverse_cons]
          rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self,
            List.getElem?_singleton]; simp)
        rw [hout_res] at htok_top; simp at htok_top

end HistoryCorrectness

end HistoryDFA
