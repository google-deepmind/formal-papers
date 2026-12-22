module

public import PaperLib.Computability.Automata.Diagnosability.Encoding
public import PaperLib.Computability.Automata.Diagnosability.HistoryEncoding
public import PaperLib.Computability.Automata.Diagnosability.Reduction
public import PaperLib.Computability.Complexity.PolynomialTime.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Encoding of the Computation-History DFA Family

Proves that the factored computation-history DFA family `HistoryDFA.buildHistoryDFAFamily` over
the polynomial space bound `HistoryDFA.histSpaceBound` translates to a finite co-diagnosability
instance `FinCoDiagInstance` whose canonical binary encoding is computable in deterministic
polynomial time.

## Main declarations

- `HistoryDFA.histSpaceBound`, `HistoryDFA.histSpaceBound_def`,
  `HistoryDFA.length_le_histSpaceBound`, `HistoryDFA.poly_add_maxDepth_le_histSpaceBound`,
  `HistoryDFA.computableInPolyTime_histSpaceBound`.
- `HistoryDFA.computableInPolyTime_encode_buildHistoryDFAFamily`: polynomial-time computability of
  `x ↦ (buildHistoryDFAFamily e₁ e₂ (compileFinTM2 tm) x (histSpaceBound _ p x)).toCoDiagInstance`.
-/

public section

namespace HistoryDFA

open Computability Turing Diagnosability

/-! ### Section 1: Polynomial-Time Combinators and Cross-Module Unfolding Bridges -/

section Helpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private theorem computableInPolyTime_fin_cases {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (K : ℕ) (idx : α → ℕ)
    (hidx : ComputableInPolyTime ea unaryUnit idx)
    (branch : Fin K → α → β) (hbranch : ∀ c : Fin K, ComputableInPolyTime ea eb (branch c))
    (dflt : α → β) (hdflt : ComputableInPolyTime ea eb dflt) :
    ComputableInPolyTime ea eb
      (fun x ↦ if h : idx x < K then branch ⟨idx x, h⟩ x else dflt x) := by
  induction K with
  | zero => exact hdflt.of_eq fun x ↦ by simp
  | succ K ih =>
    let branch' : Fin K → α → β := fun c x ↦ branch c.castSucc x
    have heq : (fun x ↦ if h : idx x < K + 1 then branch ⟨idx x, h⟩ x else dflt x) =
        (fun x ↦ if decide (idx x = K) then branch (Fin.last K) x
          else if h : idx x < K then branch' ⟨idx x, h⟩ x else dflt x) := by
      funext x; by_cases hK : idx x = K
      · simp only [hK, Nat.lt_succ_self, ↓reduceDIte, decide_true, ↓reduceIte]; rfl
      · simp only [decide_eq_false hK, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : idx x < K
        · rw [dite_eq_left (by omega), dite_eq_left hlt]; rfl
        · rw [dite_eq_right (by omega), dite_eq_right hlt]
    rw [heq]
    exact ComputableInPolyTime.ite ((hidx.prodMk (pconst K)).comp computableInPolyTime_eq_unary)
      (hbranch (Fin.last K)) (ih branch' fun c ↦ hbranch c.castSucc)

section PolyComb

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma pAdd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun u ↦ f u + g u) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pSub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun u ↦ f u - g u) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pMul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun u ↦ f u * g u) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pDiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun u ↦ f u / g u) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pMod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun u ↦ f u % g u) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma pEq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun u ↦ decide (f u = g u)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pLt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun u ↦ decide (f u < g u)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pLe {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun u ↦ decide (f u ≤ g u)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pSucc {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun u ↦ f u + 1) :=
  hf.comp computableInPolyTime_succ_unary

end PolyComb

section Bridges

variable {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool)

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

private lemma computeNextCell_def (M : MicroCompiled tm) (idx B : ℕ)
    (opc : Option (Fin M.nPC)) (v : Fin M.nσ) (cPrev cCur cNext : Option (Fin M.C)) :
    computeNextCell M idx B opc v cPrev cCur cNext =
      match opc with
      | none => cCur
      | some pc =>
        match M.prog pc with
        | .push k' f _ =>
          if k'.val = idx / (B + 1) then
            match cCur with
            | some x => some x
            | none => if idx % (B + 1) = 0 ∨ cPrev.isSome then some (f v) else none
          else cCur
        | .pop k' _ _ =>
          if k'.val = idx / (B + 1) then
            if idx % (B + 1) < B ∧ cNext.isSome then cCur else none
          else cCur
        | _ => cCur := rfl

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

end Bridges

end Helpers

/-! ### Section 2: Space Bound and Polynomial-Time Evaluators for `buildHistoryDFAFamily` -/

section PolyTimeHistoryDFA

/-- Stack-depth bound `max x.length (p.eval x.length + M.maxDepth)` accommodating both the input
encoding and any `p`-space-bounded simulation trace of `M` on `x`. -/
@[expose] def histSpaceBound {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (x : List Bool) : ℕ :=
  max x.length (p.eval x.length + M.maxDepth)

/-- Definitional unfolding of `HistoryDFA.histSpaceBound`. -/
lemma histSpaceBound_def {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (x : List Bool) :
    histSpaceBound M p x = max x.length (p.eval x.length + M.maxDepth) := rfl

lemma length_le_histSpaceBound {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (x : List Bool) : x.length ≤ histSpaceBound M p x := le_max_left _ _

lemma poly_add_maxDepth_le_histSpaceBound {tm : FinTM2} (M : MicroCompiled tm)
    (p : Polynomial ℕ) (x : List Bool) :
    p.eval x.length + M.maxDepth ≤ histSpaceBound M p x := le_max_right _ _

/-- `histSpaceBound M p` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_histSpaceBound {tm : FinTM2} (M : MicroCompiled tm)
    (p : Polynomial ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (histSpaceBound M p) := by
  let idB := (id : List Bool → List Bool)
  have h1 : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have h2 : ComputableInPolyTime idB unaryUnit (fun x ↦ p.eval x.length + M.maxDepth) :=
    pAdd (computableInPolyTime_evalPoly_unary idB p) (pconst M.maxDepth)
  exact (ComputableInPolyTime.ite (pLe h1 h2) h2 h1).of_eq fun x ↦ by
    simp [histSpaceBound, Nat.max_def, decide_eq_true_eq]

private abbrev HistStepArg := ((List Bool × ℕ) × ℕ) × ℕ

private def argB {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) (u : HistStepArg) : ℕ :=
  histSpaceBound M p u.1.1.1

private def argL {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) (u : HistStepArg) : ℕ :=
  histBlockLen M (argB M p u)

private def argP {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) (u : HistStepArg) : ℕ :=
  histStateMod M (argB M p u)

private def argPos {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) (u : HistStepArg) : ℕ :=
  u.1.2 % argP M p u

private abbrev histStepArgEnc :=
  encodeProdList (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
    unaryUnit

private lemma computableInPolyTime_argB {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) :
    ComputableInPolyTime histStepArgEnc unaryUnit (argB M p) :=
  ((pfst.comp pfst).comp pfst).comp (computableInPolyTime_histSpaceBound M p)

private lemma computableInPolyTime_argB1 {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) :
    ComputableInPolyTime histStepArgEnc unaryUnit (fun u ↦ argB M p u + 1) :=
  pSucc (computableInPolyTime_argB M p)

private lemma computableInPolyTime_argL {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) :
    ComputableInPolyTime histStepArgEnc unaryUnit (argL M p) :=
  pAdd (pconst 2) (pMul (pconst M.nK) (computableInPolyTime_argB1 M p))

private lemma computableInPolyTime_argP {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) :
    ComputableInPolyTime histStepArgEnc unaryUnit (argP M p) :=
  pSucc (computableInPolyTime_argL M p)

private lemma computableInPolyTime_argPos {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ) :
    ComputableInPolyTime histStepArgEnc unaryUnit (argPos M p) :=
  pMod (pfst.comp psnd) (computableInPolyTime_argP M p)

private lemma computableInPolyTime_ret0 {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (k : ℕ) : ComputableInPolyTime histStepArgEnc unaryUnit (fun u ↦ argP M p u * k) :=
  pMul (computableInPolyTime_argP M p) (pconst k)

private lemma computableInPolyTime_ret1 {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (k : ℕ) :
    ComputableInPolyTime histStepArgEnc unaryUnit (fun u ↦ (argPos M p u + 1) + argP M p u * k) :=
  pAdd (pSucc (computableInPolyTime_argPos M p)) (computableInPolyTime_ret0 M p k)

private def step0Leaf {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool)
    (M : MicroCompiled tm) (p : Polynomial ℕ) (c : Fin 6)
    (tok : HistToken M.nPC M.nσ M.C) (u : HistStepArg) : ℕ :=
  let B := argB M p u; let L := argL M p u; let P := argP M p u; let pos := argPos M p u
  let ret0 (c' : ℕ) : ℕ := P * c'
  let ret1 (c' : ℕ) : ℕ := (pos + 1) + P * c'
  if c = 5 then ret0 5
  else if pos = L then
    match tok with
    | .delim => ret0 (if c = 0 then 1 else if c = 3 then 3 else 2)
    | _ => ret0 5
  else if pos < L then
    if c = 0 then ret0 5
    else if c = 1 then
      if pos = 0 then
        match tok with
        | .opcSome pc => if pc = M.pcMain then ret1 1 else ret0 5
        | _ => ret0 5
      else if pos = 1 then
        match tok with
        | .state v => if v = M.vInit then ret1 1 else ret0 5
        | _ => ret0 5
      else
        let idx := pos - 2; let x := u.1.1.1
        let inRange :=
          decide (idx / (B + 1) = (M.eK tm.k₀).val) && decide (idx % (B + 1) < x.length)
        match tok with
        | .cellNone => if !inRange then ret1 1 else ret0 5
        | .cellSome sym =>
          let b := x.getD (x.length - 1 - idx % (B + 1)) false
          if inRange && decide (sym = M.inSym (e₁.invFun b)) then ret1 1 else ret0 5
        | _ => ret0 5
    else if pos = 0 then
      match tok with | .opcSome _ => ret1 2 | .opcNone => ret1 3 | _ => ret0 5
    else if pos = 1 then
      match tok with | .state _ => ret1 c.val | _ => ret0 5
    else
      let idx := pos - 2
      if idx % (B + 1) = B then
        match tok with | .cellNone => ret1 c.val | _ => ret0 5
      else
        match tok with
        | .cellNone => ret1 c.val
        | .cellSome sym =>
          if idx / (B + 1) = (M.eK tm.k₁).val ∧ (c = 3 ∨ c = 4) then
            ret1 (if ((M.ev tm.k₁ sym).map e₂ == some true) then 4 else 3)
          else ret1 c.val
        | _ => ret0 5
  else ret0 5

private lemma step0Leaf_eq {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool)
    (M : MicroCompiled tm) (p : Polynomial ℕ) (c : Fin 6)
    (tok : HistToken M.nPC M.nσ M.C) (u : HistStepArg) :
    step0Leaf e₁ e₂ M p c tok u =
      let r := stepCode0 e₁ e₂ M u.1.1.1 (argB M p u) (argPos M p u) c tok
      r.1 + argP M p u * r.2.val := by
  dsimp only [step0Leaf, argB, argL, argP, argPos]; rw [stepCode0_def]
  by_cases hc5 : c = 5
  · simp only [hc5, ↓reduceIte]; exact (Nat.zero_add _).symm
  simp only [hc5, ↓reduceIte]
  by_cases hposL : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) =
      histBlockLen M (histSpaceBound M p u.1.1.1)
  · simp only [hposL, ↓reduceIte]
    cases tok with
    | delim => split_ifs <;> exact (Nat.zero_add _).symm
    | _ => exact (Nat.zero_add _).symm
  simp only [hposL, ↓reduceIte]
  by_cases hposLt : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) <
      histBlockLen M (histSpaceBound M p u.1.1.1)
  · simp only [hposLt, ↓reduceIte]
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]; exact (Nat.zero_add _).symm
    simp only [hc0, ↓reduceIte]
    by_cases hc1 : c = 1
    · simp only [hc1, ↓reduceIte, initBlockTokenAt_def]
      by_cases hp0 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 0
      · simp only [hp0, ↓reduceIte]
        cases tok with
        | opcSome pc =>
          simp only [HistToken.opcSome.injEq]
          split_ifs <;> first | rfl | exact (Nat.zero_add _).symm
        | _ => simp only [reduceCtorEq, ↓reduceIte]; exact (Nat.zero_add _).symm
      simp only [hp0, ↓reduceIte]
      by_cases hp1 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 1
      · simp only [hp1, ↓reduceIte]
        cases tok with
        | state v =>
          simp only [HistToken.state.injEq]
          split_ifs <;> first | rfl | exact (Nat.zero_add _).symm
        | _ => simp only [reduceCtorEq, ↓reduceIte]; exact (Nat.zero_add _).symm
      simp only [hp1, ↓reduceIte]
      cases tok with
      | cellNone =>
        by_cases hK : (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) /
            (histSpaceBound M p u.1.1.1 + 1) = (M.eK tm.k₀).val
        · by_cases hL : (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) %
              (histSpaceBound M p u.1.1.1 + 1) < u.1.1.1.length
          · simp only [hK, hL, and_self, decide_true, Bool.and_self, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
            exact (Nat.zero_add _).symm
          · simp only [hK, hL, and_false, decide_true, decide_false, Bool.true_and,
              Bool.not_false, ↓reduceIte]; rfl
        · simp only [hK, false_and, decide_false, Bool.false_and, Bool.not_false, ↓reduceIte]; rfl
      | cellSome sym =>
        by_cases hK : (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) /
            (histSpaceBound M p u.1.1.1 + 1) = (M.eK tm.k₀).val
        · by_cases hL : (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) %
              (histSpaceBound M p u.1.1.1 + 1) < u.1.1.1.length
          · simp only [hK, hL, and_self, decide_true, Bool.true_and, decide_eq_true_eq,
              ↓reduceIte, HistToken.cellSome.injEq]
            split_ifs <;> first | rfl | exact (Nat.zero_add _).symm
          · simp only [hK, hL, and_false, decide_false, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
            exact (Nat.zero_add _).symm
        · simp only [hK, false_and, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            reduceCtorEq]
          exact (Nat.zero_add _).symm
      | _ =>
        dsimp only
        by_cases hK : (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) /
            (histSpaceBound M p u.1.1.1 + 1) = (M.eK tm.k₀).val ∧
            (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) %
              (histSpaceBound M p u.1.1.1 + 1) < u.1.1.1.length
        · simp only [hK]; exact (Nat.zero_add _).symm
        · simp only [hK]; exact (Nat.zero_add _).symm
    simp only [hc1, ↓reduceIte]
    by_cases hp0 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 0
    · simp only [hp0, ↓reduceIte]
      cases tok <;> first | rfl | exact (Nat.zero_add _).symm
    simp only [hp0, ↓reduceIte]
    by_cases hp1 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 1
    · simp only [hp1, ↓reduceIte]
      cases tok <;> first | rfl | exact (Nat.zero_add _).symm
    simp only [hp1, ↓reduceIte]
    by_cases hmod : (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) %
        (histSpaceBound M p u.1.1.1 + 1) = histSpaceBound M p u.1.1.1
    · simp only [hmod, ↓reduceIte]
      cases tok <;> first | rfl | exact (Nat.zero_add _).symm
    · simp only [hmod, ↓reduceIte]
      cases tok with
      | cellNone => rfl
      | cellSome sym =>
        dsimp only
        by_cases hK : (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) /
            (histSpaceBound M p u.1.1.1 + 1) = (M.eK tm.k₁).val ∧ (c = 3 ∨ c = 4)
        · simp only [hK]; split_ifs <;> rfl
        · simp only [hK, ↓reduceIte]
      | _ => exact (Nat.zero_add _).symm
  · simp only [hposLt, ↓reduceIte]; exact (Nat.zero_add _).symm

private theorem computableInPolyTime_step0Leaf {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool)
    (e₂ : tm.Γ tm.k₁ ≃ Bool) (M : MicroCompiled tm) (p : Polynomial ℕ) (c : Fin 6)
    (tok : HistToken M.nPC M.nσ M.C) :
    ComputableInPolyTime histStepArgEnc unaryUnit (step0Leaf e₁ e₂ M p c tok) := by
  let idB := (id : List Bool → List Bool)
  let hB := computableInPolyTime_argB M p; let hB1 := computableInPolyTime_argB1 M p
  let hL := computableInPolyTime_argL M p; let hpos := computableInPolyTime_argPos M p
  let ret0 := computableInPolyTime_ret0 M p; let ret1 := computableInPolyTime_ret1 M p
  have hx : ComputableInPolyTime histStepArgEnc idB (fun u : HistStepArg ↦ u.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hidx := pSub hpos (pconst 2); have hdiv := pDiv hidx hB1; have hmod := pMod hidx hB1
  have hxlen := hx.comp (computableInPolyTime_length idB)
  have hinRange := (pEq hdiv (pconst (M.eK tm.k₀).val)).and (pLt hmod hxlen)
  have hb : ComputableInPolyTime histStepArgEnc encodeBool
      (fun u : HistStepArg ↦
        u.1.1.1.getD (u.1.1.1.length - 1 - (argPos M p u - 2) % (argB M p u + 1)) false) :=
    (hx.prodMk (pSub (pSub hxlen (pconst 1)) hmod)).comp computableInPolyTime_list_getD
  refine (ComputableInPolyTime.ite (pconst (decide (c = 5))) (ret0 5) ?_).of_eq fun u ↦ by
    simp only [step0Leaf, decide_eq_true_eq]; rfl
  refine (ComputableInPolyTime.ite (pEq hpos hL) ?_ ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  · cases tok with
    | delim =>
      exact (ComputableInPolyTime.ite (pconst (decide (c = 0))) (ret0 1)
        (ComputableInPolyTime.ite (pconst (decide (c = 3))) (ret0 3) (ret0 2))).of_eq
        fun u ↦ by simp only [decide_eq_true_eq]; split_ifs <;> rfl
    | _ => exact ret0 5
  refine (ComputableInPolyTime.ite (pLt hpos hL) ?_ (ret0 5)).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  refine (ComputableInPolyTime.ite (pconst (decide (c = 0))) (ret0 5) ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  refine (ComputableInPolyTime.ite (pconst (decide (c = 1))) ?_ ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  · refine (ComputableInPolyTime.ite (pEq hpos (pconst 0)) ?_ ?_).of_eq
      fun u ↦ by simp only [decide_eq_true_eq]; rfl
    · cases tok with
      | opcSome pc =>
        exact (ComputableInPolyTime.ite (pconst (decide (pc = M.pcMain))) (ret1 1) (ret0 5)).of_eq
          fun u ↦ by simp only [decide_eq_true_eq]
      | _ => exact ret0 5
    refine (ComputableInPolyTime.ite (pEq hpos (pconst 1)) ?_ ?_).of_eq
      fun u ↦ by simp only [decide_eq_true_eq]; rfl
    · cases tok with
      | state v =>
        exact (ComputableInPolyTime.ite (pconst (decide (v = M.vInit))) (ret1 1) (ret0 5)).of_eq
          fun u ↦ by simp only [decide_eq_true_eq]
      | _ => exact ret0 5
    cases tok with
    | cellNone => exact ComputableInPolyTime.ite hinRange.not (ret1 1) (ret0 5)
    | cellSome sym =>
      have hsym : ComputableInPolyTime histStepArgEnc encodeBool
          (fun u ↦ decide (sym = M.inSym (e₁.invFun
            (u.1.1.1.getD
              (u.1.1.1.length - 1 - (argPos M p u - 2) % (argB M p u + 1)) false)))) :=
        (ComputableInPolyTime.ite hb
          (pconst (decide (sym = M.inSym (e₁.invFun true))))
          (pconst (decide (sym = M.inSym (e₁.invFun false))))).of_eq fun u ↦ by
            cases u.1.1.1.getD _ false <;> simp
      exact ComputableInPolyTime.ite (hinRange.and hsym) (ret1 1) (ret0 5)
    | _ => exact ret0 5
  · refine (ComputableInPolyTime.ite (pEq hpos (pconst 0)) ?_ ?_).of_eq
      fun u ↦ by simp only [decide_eq_true_eq]; rfl
    · cases tok <;> first | exact ret0 5 | exact ret1 _
    refine (ComputableInPolyTime.ite (pEq hpos (pconst 1)) ?_ ?_).of_eq
      fun u ↦ by simp only [decide_eq_true_eq]; rfl
    · cases tok <;> first | exact ret0 5 | exact ret1 _
    refine (ComputableInPolyTime.ite (pEq hmod hB) ?_ ?_).of_eq
      fun u ↦ by simp only [decide_eq_true_eq]; rfl
    · cases tok <;> first | exact ret0 5 | exact ret1 _
    · cases tok with
      | cellNone => exact ret1 c.val
      | cellSome sym =>
        exact (ComputableInPolyTime.ite
          ((pEq hdiv (pconst (M.eK tm.k₁).val)).and (pconst (decide (c = 3 ∨ c = 4))))
          (ret1 _) (ret1 c.val)).of_eq fun u ↦ by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
      | _ => exact ret0 5

private noncomputable def step1Leaf {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (c : HistCode1 M) (tok : HistToken M.nPC M.nσ M.C) (u : HistStepArg) : ℕ :=
  let B := argB M p u; let L := argL M p u; let P := argP M p u; let pos := argPos M p u
  let eC := Fintype.equivFin (HistCode1 M)
  let ret0 (c' : HistCode1 M) : ℕ := P * (eC c').val
  let ret1 (c' : HistCode1 M) : ℕ := (pos + 1) + P * (eC c').val
  let (phase, exp, curOpc, curV, curHead) := c
  if phase = 3 then ret0 (sinkCode1 M)
  else if pos = L then
    match tok with
    | .delim =>
      if phase = 0 then ret0 (1, exp, (none, M.vInit, none))
      else ret0 (2, microStepCtrl M.prog curOpc curV curHead, (none, M.vInit, none))
    | _ => ret0 (sinkCode1 M)
  else if pos < L then
    if phase = 0 then ret0 (sinkCode1 M)
    else if pos = 0 then
      match tok with
      | .opcNone =>
        if phase = 1 ∨ none = exp.1 then ret1 (phase, exp, (none, curV, none))
        else ret0 (sinkCode1 M)
      | .opcSome pc =>
        if phase = 1 ∨ some pc = exp.1 then ret1 (phase, exp, (some pc, curV, none))
        else ret0 (sinkCode1 M)
      | _ => ret0 (sinkCode1 M)
    else if pos = 1 then
      match tok with
      | .state v =>
        if phase = 1 ∨ v = exp.2 then ret1 (phase, exp, (curOpc, v, none))
        else ret0 (sinkCode1 M)
      | _ => ret0 (sinkCode1 M)
    else
      match tok with
      | .cellNone => ret1 (phase, exp, (curOpc, curV, curHead))
      | .cellSome sym =>
        match readTargetStack M curOpc with
        | none => ret1 (phase, exp, (curOpc, curV, curHead))
        | some k₀ =>
          if (pos - 2) / (B + 1) = k₀ then ret1 (phase, exp, (curOpc, curV, some sym))
          else ret1 (phase, exp, (curOpc, curV, curHead))
      | _ => ret0 (sinkCode1 M)
  else ret0 (sinkCode1 M)

private lemma step1Leaf_eq {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (c : HistCode1 M) (tok : HistToken M.nPC M.nσ M.C) (u : HistStepArg) :
    step1Leaf M p c tok u =
      let r := stepCode1 M (argB M p u) (argPos M p u) c tok
      r.1 + argP M p u * (Fintype.equivFin (HistCode1 M) r.2).val := by
  rcases c with ⟨phase, exp, curOpc, curV, curHead⟩
  dsimp only [step1Leaf, argB, argL, argP, argPos]; rw [stepCode1_def]
  by_cases hph3 : phase = 3
  · simp only [hph3, ↓reduceIte, Nat.zero_add]
  by_cases hposL : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) =
      histBlockLen M (histSpaceBound M p u.1.1.1)
  · cases tok with
    | delim =>
      simp only [hph3, hposL, ↓reduceIte]
      split_ifs <;> (change _ = 0 + _; rw [Nat.zero_add])
    | _ => simp only [hph3, hposL, ↓reduceIte, Nat.zero_add]
  by_cases hposLt : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) <
      histBlockLen M (histSpaceBound M p u.1.1.1)
  · by_cases hph0 : phase = 0
    · simp only [hposL, hposLt, hph0, ↓reduceIte]; split_ifs <;> simp only [Nat.zero_add]
    by_cases hp0 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 0
    · cases tok <;> simp only [hph3, hph0, hp0, ↓reduceIte] <;>
        split_ifs <;> simp only [Nat.zero_add]
    by_cases hp1 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 1
    · cases tok <;> simp only [hph3, hph0, hp1, ↓reduceIte] <;>
        split_ifs <;> simp_all
    cases tok with
    | cellSome sym =>
      cases hrt : readTargetStack M curOpc with
      | none =>
        simp only [hph3, hposL, hposLt, hph0, hp0, hp1, hrt, ↓reduceIte, reduceCtorEq]
      | some k₀ =>
        simp only [hph3, hposL, hposLt, hph0, hp0, hp1, hrt, Option.some.injEq, ↓reduceIte]
        by_cases h1 : (u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) - 2) /
            (histSpaceBound M p u.1.1.1 + 1) = k₀
        · simp only [h1, ↓reduceIte]
        · simp only [h1, Ne.symm h1, ↓reduceIte]
    | _ => simp only [hph3, hposL, hposLt, hph0, hp0, hp1, ↓reduceIte, Nat.zero_add]
  · simp only [hph3, hposL, hposLt, ↓reduceIte, Nat.zero_add]

private theorem computableInPolyTime_step1Leaf {tm : FinTM2} (M : MicroCompiled tm)
    (p : Polynomial ℕ) (c : HistCode1 M) (tok : HistToken M.nPC M.nσ M.C) :
    ComputableInPolyTime histStepArgEnc unaryUnit (step1Leaf M p c tok) := by
  let hB1 := computableInPolyTime_argB1 M p
  let hL := computableInPolyTime_argL M p; let hpos := computableInPolyTime_argPos M p
  let eC := Fintype.equivFin (HistCode1 M)
  let ret0 (c' : HistCode1 M) := computableInPolyTime_ret0 M p (eC c').val
  let ret1 (c' : HistCode1 M) := computableInPolyTime_ret1 M p (eC c').val
  rcases c with ⟨phase, exp, curOpc, curV, curHead⟩
  refine (ComputableInPolyTime.ite (pconst (decide (phase = 3))) (ret0 (sinkCode1 M)) ?_).of_eq
    fun u ↦ by simp only [step1Leaf, decide_eq_true_eq]; rfl
  refine (ComputableInPolyTime.ite (pEq hpos hL) ?_ ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  · cases tok with
    | delim =>
      exact (ComputableInPolyTime.ite (pconst (decide (phase = 0))) (ret0 _) (ret0 _)).of_eq
        fun u ↦ by simp only [decide_eq_true_eq]; rfl
    | _ => exact ret0 _
  refine (ComputableInPolyTime.ite (pLt hpos hL) ?_ (ret0 _)).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  refine (ComputableInPolyTime.ite (pconst (decide (phase = 0))) (ret0 _) ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  refine (ComputableInPolyTime.ite (pEq hpos (pconst 0)) ?_ ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  · cases tok with
    | opcNone =>
      exact (ComputableInPolyTime.ite (pconst (decide (phase = 1 ∨ none = exp.1)))
        (ret1 _) (ret0 _)).of_eq fun u ↦ by simp only [decide_eq_true_eq]; rfl
    | opcSome pc =>
      exact (ComputableInPolyTime.ite (pconst (decide (phase = 1 ∨ some pc = exp.1)))
        (ret1 _) (ret0 _)).of_eq fun u ↦ by simp only [decide_eq_true_eq]; rfl
    | _ => exact ret0 _
  refine (ComputableInPolyTime.ite (pEq hpos (pconst 1)) ?_ ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  · cases tok with
    | state v =>
      exact (ComputableInPolyTime.ite (pconst (decide (phase = 1 ∨ v = exp.2)))
        (ret1 _) (ret0 _)).of_eq fun u ↦ by simp only [decide_eq_true_eq]; rfl
    | _ => exact ret0 _
  cases tok with
  | cellNone => exact ret1 _
  | cellSome sym =>
    cases readTargetStack M curOpc with
    | none => exact ret1 _
    | some k₀ =>
      exact (ComputableInPolyTime.ite (pEq (pDiv (pSub hpos (pconst 2)) hB1) (pconst k₀))
        (ret1 _) (ret1 _)).of_eq fun u ↦ by simp only [decide_eq_true_eq]; rfl
  | _ => exact ret0 _

private noncomputable def nextCellCode2 {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (opc : Option (Fin M.nPC)) (v : Fin M.nσ) (cPrev cCur cNext : Option (Fin M.C))
    (u : HistStepArg) : ℕ :=
  let B := argB M p u; let idx := u.1.1.2 - 2
  let eC := Fintype.equivFin (HistCode2 M)
  let mk (cell : Option (Fin M.C)) : ℕ := (eC (2, cell, (none, M.vInit, none, none, none))).val
  match opc with
  | none => mk cCur
  | some pc =>
    match M.prog pc with
    | .push k' f _ =>
      if k'.val = idx / (B + 1) then
        match cCur with
        | some x => mk (some x)
        | none => if idx % (B + 1) = 0 ∨ cPrev.isSome then mk (some (f v)) else mk none
      else mk cCur
    | .pop k' _ _ =>
      if k'.val = idx / (B + 1) then
        if idx % (B + 1) < B ∧ cNext.isSome then mk cCur else mk none
      else mk cCur
    | _ => mk cCur

private def iteBool3Fn {α : Type*} (c1 c2 c3 : α → Bool)
    (f000 f001 f010 f011 f100 f101 f110 f111 : α → ℕ) (u : α) : ℕ :=
  if c1 u then
    if c2 u then if c3 u then f111 u else f110 u
    else if c3 u then f101 u else f100 u
  else
    if c2 u then if c3 u then f011 u else f010 u
    else if c3 u then f001 u else f000 u

private noncomputable def step2Leaf {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (c : HistCode2 M) (tok : HistToken M.nPC M.nσ M.C) (u : HistStepArg) : ℕ :=
  let L := argL M p u; let P := argP M p u
  let pos := argPos M p u; let idx := u.1.1.2 - 2
  let eC := Fintype.equivFin (HistCode2 M)
  let ret0 (c' : HistCode2 M) : ℕ := P * (eC c').val
  let ret1 (c' : HistCode2 M) : ℕ := (pos + 1) + P * (eC c').val
  let (phase, expCell, curOpc, curV, cPrev, cCur, cNext) := c
  let mkB (c' : HistCode2 M) (w : HistStepArg) : ℕ := (argPos M p w + 1) + argP M p w * (eC c').val
  if phase = 3 then ret0 (sinkCode2 M)
  else if pos = L then
    match tok with
    | .delim =>
      if phase = 0 then ret0 (1, none, (none, M.vInit, none, none, none))
      else P * nextCellCode2 M p curOpc curV cPrev cCur cNext u
    | _ => ret0 (sinkCode2 M)
  else if pos < L then
    if phase = 0 then ret0 (sinkCode2 M)
    else if pos = 0 then
      match tok with
      | .opcNone => ret1 (phase, expCell, (none, curV, none, none, none))
      | .opcSome pc => ret1 (phase, expCell, (some pc, curV, none, none, none))
      | _ => ret0 (sinkCode2 M)
    else if pos = 1 then
      match tok with
      | .state v => ret1 (phase, expCell, (curOpc, v, none, none, none))
      | _ => ret0 (sinkCode2 M)
    else
      let cellOpt : Option (Option (Fin M.C)) :=
        match tok with | .cellNone => some none | .cellSome sym => some (some sym) | _ => none
      match cellOpt with
      | none => ret0 (sinkCode2 M)
      | some cellVal =>
        if phase = 2 ∧ pos = 2 + idx ∧ cellVal ≠ expCell then ret0 (sinkCode2 M)
        else
          iteBool3Fn
            (fun w ↦ decide (0 < (w.1.1.2 - 2) % (argB M p w + 1)) &&
              decide (argPos M p w + 1 = 2 + (w.1.1.2 - 2)))
            (fun w ↦ decide (argPos M p w = 2 + (w.1.1.2 - 2)))
            (fun w ↦ decide ((w.1.1.2 - 2) % (argB M p w + 1) < argB M p w) &&
              decide (argPos M p w = 2 + (w.1.1.2 - 2) + 1))
            (mkB (phase, expCell, (curOpc, curV, cPrev, cCur, cNext)))
            (mkB (phase, expCell, (curOpc, curV, cPrev, cCur, cellVal)))
            (mkB (phase, expCell, (curOpc, curV, cPrev, cellVal, cNext)))
            (mkB (phase, expCell, (curOpc, curV, cPrev, cellVal, cellVal)))
            (mkB (phase, expCell, (curOpc, curV, cellVal, cCur, cNext)))
            (mkB (phase, expCell, (curOpc, curV, cellVal, cCur, cellVal)))
            (mkB (phase, expCell, (curOpc, curV, cellVal, cellVal, cNext)))
            (mkB (phase, expCell, (curOpc, curV, cellVal, cellVal, cellVal)))
            u
  else ret0 (sinkCode2 M)

private lemma step2Leaf_eq {tm : FinTM2} (M : MicroCompiled tm) (p : Polynomial ℕ)
    (c : HistCode2 M) (tok : HistToken M.nPC M.nσ M.C) (u : HistStepArg) :
    step2Leaf M p c tok u =
      let r := stepCode2 M (argB M p u) (u.1.1.2 - 2) (argPos M p u) c tok
      r.1 + argP M p u * (Fintype.equivFin (HistCode2 M) r.2).val := by
  rcases c with ⟨phase, expCell, curOpc, curV, cPrev, cCur, cNext⟩
  have hnc : nextCellCode2 M p curOpc curV cPrev cCur cNext u =
      (Fintype.equivFin (HistCode2 M)
        (2, computeNextCell M (u.1.1.2 - 2) (histSpaceBound M p u.1.1.1)
          curOpc curV cPrev cCur cNext,
          (none, M.vInit, none, none, none))).val := by
    dsimp only [nextCellCode2, argB]; rw [computeNextCell_def]
    cases curOpc with
    | none => rfl
    | some pc =>
      cases hprog : M.prog pc <;> simp only [hprog] <;>
        split_ifs with h1 <;> simp only [h1, ↓reduceIte] <;>
        cases cCur <;> split_ifs with h2 <;> simp only [h2, and_self, ↓reduceIte]
  simp only [step2Leaf, iteBool3Fn, decide_eq_true_eq, Bool.and_eq_true]
  dsimp only [argB, argL, argP, argPos]; rw [stepCode2_def]
  by_cases hph3 : phase = 3
  · simp only [hph3, ↓reduceIte, Nat.zero_add]
  by_cases hposL : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) =
      histBlockLen M (histSpaceBound M p u.1.1.1)
  · cases tok with
    | delim =>
      simp only [hph3, hposL, ↓reduceIte]
      split_ifs
      · change _ = 0 + _; rw [Nat.zero_add]
      · change _ = 0 + _; rw [Nat.zero_add, hnc]
    | _ => simp only [hph3, hposL, ↓reduceIte, Nat.zero_add]
  by_cases hposLt : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) <
      histBlockLen M (histSpaceBound M p u.1.1.1)
  · by_cases hph0 : phase = 0
    · simp only [hposL, hposLt, hph0, ↓reduceIte]; split_ifs <;> simp only [Nat.zero_add]
    by_cases hp0 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 0
    · cases tok <;> simp only [hph3, hph0, hp0, ↓reduceIte, Nat.zero_add] <;>
        split_ifs <;> simp only [hnc, Nat.zero_add]
    by_cases hp1 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 1
    · cases tok <;> simp only [hph3, hph0, hp1, ↓reduceIte] <;>
        split_ifs <;> simp_all
    cases tok with
    | cellNone | cellSome sym =>
      simp only [hph3, hposL, hposLt, hph0, hp0, hp1, ↓reduceIte]
      by_cases h1 :
          u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) + 1 = 2 + (u.1.1.2 - 2)
      · have h2 :
            u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) ≠ 2 + (u.1.1.2 - 2) := by omega
        have h3 :
            u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) ≠ 2 + (u.1.1.2 - 2) + 1 := by
          omega
        simp only [h1, h2, h3, ↓reduceIte]
        split_ifs <;> simp only [Nat.zero_add]
      · by_cases h2 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 2 + (u.1.1.2 - 2)
        · have h1' : 2 + (u.1.1.2 - 2) + 1 ≠ 2 + (u.1.1.2 - 2) := by omega
          simp only [h2, h1', and_false, ↓reduceIte]
          split_ifs <;> simp only [Nat.zero_add]
        · by_cases h3 : u.1.2 % histStateMod M (histSpaceBound M p u.1.1.1) = 2 + (u.1.1.2 - 2) + 1
          · have h2' : 2 + (u.1.1.2 - 2) + 1 ≠ 2 + (u.1.1.2 - 2) := by omega
            have hne : 2 + (u.1.1.2 - 2) + 1 + 1 ≠ 2 + (u.1.1.2 - 2) := by omega
            simp only [h3, h2', hne, and_false, ↓reduceIte]
            split_ifs <;> simp only [Nat.zero_add]
          · simp [h1, h2, h3]
    | _ => simp only [hph3, hposL, hposLt, hph0, hp0, hp1, ↓reduceIte, Nat.zero_add]
  · simp only [hph3, hposL, hposLt, ↓reduceIte, Nat.zero_add]

private lemma computableInPolyTime_iteBool3 {α αΓ : Type} {ea : α → List αΓ}
    {c1 c2 c3 : α → Bool}
    (hc1 : ComputableInPolyTime ea encodeBool c1)
    (hc2 : ComputableInPolyTime ea encodeBool c2)
    (hc3 : ComputableInPolyTime ea encodeBool c3)
    {f000 f001 f010 f011 f100 f101 f110 f111 : α → ℕ}
    (hf000 : ComputableInPolyTime ea unaryUnit f000)
    (hf001 : ComputableInPolyTime ea unaryUnit f001)
    (hf010 : ComputableInPolyTime ea unaryUnit f010)
    (hf011 : ComputableInPolyTime ea unaryUnit f011)
    (hf100 : ComputableInPolyTime ea unaryUnit f100)
    (hf101 : ComputableInPolyTime ea unaryUnit f101)
    (hf110 : ComputableInPolyTime ea unaryUnit f110)
    (hf111 : ComputableInPolyTime ea unaryUnit f111) :
    ComputableInPolyTime ea unaryUnit
      (iteBool3Fn c1 c2 c3 f000 f001 f010 f011 f100 f101 f110 f111) :=
  ComputableInPolyTime.ite hc1
    (ComputableInPolyTime.ite hc2
      (ComputableInPolyTime.ite hc3 hf111 hf110)
      (ComputableInPolyTime.ite hc3 hf101 hf100))
    (ComputableInPolyTime.ite hc2
      (ComputableInPolyTime.ite hc3 hf011 hf010)
      (ComputableInPolyTime.ite hc3 hf001 hf000))

private theorem computableInPolyTime_step2Leaf {tm : FinTM2} (M : MicroCompiled tm)
    (p : Polynomial ℕ) (c : HistCode2 M) (tok : HistToken M.nPC M.nσ M.C) :
    ComputableInPolyTime histStepArgEnc unaryUnit (step2Leaf M p c tok) := by
  have hi : ComputableInPolyTime histStepArgEnc unaryUnit (fun u : HistStepArg ↦ u.1.1.2) :=
    (pfst.comp pfst).comp psnd
  let hB := computableInPolyTime_argB M p; let hB1 := computableInPolyTime_argB1 M p
  let hL := computableInPolyTime_argL M p; let hP := computableInPolyTime_argP M p
  let hpos := computableInPolyTime_argPos M p
  have hidx := pSub hi (pconst 2)
  have hidiv := pDiv hidx hB1; have himod := pMod hidx hB1
  let eC := Fintype.equivFin (HistCode2 M)
  let ret0 (c' : HistCode2 M) := computableInPolyTime_ret0 M p (eC c').val
  let ret1 (c' : HistCode2 M) := computableInPolyTime_ret1 M p (eC c').val
  rcases c with ⟨phase, expCell, curOpc, curV, cPrev, cCur, cNext⟩
  have hnc_poly : ComputableInPolyTime histStepArgEnc unaryUnit
      (nextCellCode2 M p curOpc curV cPrev cCur cNext) := by
    cases curOpc with
    | none => exact pconst (ea := histStepArgEnc) (eb := unaryUnit) _
    | some pc =>
      cases hprog : M.prog pc with
      | push k' f _ =>
        refine (ComputableInPolyTime.ite (pEq (pconst k'.val) hidiv) ?_
          (pconst (ea := histStepArgEnc) (eb := unaryUnit) _)).of_eq fun u ↦ by
          simp only [nextCellCode2, hprog, decide_eq_true_eq]; rfl
        cases cCur with
        | some _ => exact pconst (ea := histStepArgEnc) (eb := unaryUnit) _
        | none =>
          exact (ComputableInPolyTime.ite
            ((pEq himod (pconst 0)).or (pconst cPrev.isSome))
            (pconst (ea := histStepArgEnc) (eb := unaryUnit) _)
            (pconst (ea := histStepArgEnc) (eb := unaryUnit) _)).of_eq fun u ↦ by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; rfl
      | pop k' _ _ =>
        refine (ComputableInPolyTime.ite (pEq (pconst k'.val) hidiv) ?_
          (pconst (ea := histStepArgEnc) (eb := unaryUnit) _)).of_eq fun u ↦ by
          simp only [nextCellCode2, hprog, decide_eq_true_eq]; rfl
        exact (ComputableInPolyTime.ite
          ((pLt himod hB).and (pconst cNext.isSome))
          (pconst (ea := histStepArgEnc) (eb := unaryUnit) _)
          (pconst (ea := histStepArgEnc) (eb := unaryUnit) _)).of_eq fun u ↦ by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
      | _ =>
        exact (pconst (ea := histStepArgEnc) (eb := unaryUnit)
          ((Fintype.equivFin (HistCode2 M) (2, cCur, (none, M.vInit, none, none, none))).val)).of_eq
          fun u ↦ by simp only [nextCellCode2, hprog]
  refine (ComputableInPolyTime.ite (pconst (decide (phase = 3))) (ret0 (sinkCode2 M)) ?_).of_eq
    fun u ↦ by simp only [step2Leaf, iteBool3Fn, decide_eq_true_eq, Bool.and_eq_true]; rfl
  refine (ComputableInPolyTime.ite (pEq hpos hL) ?_ ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  · cases tok with
    | delim =>
      exact (ComputableInPolyTime.ite (pconst (decide (phase = 0))) (ret0 _)
        (pMul hP hnc_poly)).of_eq fun u ↦ by simp only [decide_eq_true_eq]; rfl
    | _ => exact ret0 _
  refine (ComputableInPolyTime.ite (pLt hpos hL) ?_ (ret0 _)).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  refine (ComputableInPolyTime.ite (pconst (decide (phase = 0))) (ret0 _) ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  refine (ComputableInPolyTime.ite (pEq hpos (pconst 0)) ?_ ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  · cases tok <;> first | exact ret0 _ | exact ret1 _
  refine (ComputableInPolyTime.ite (pEq hpos (pconst 1)) ?_ ?_).of_eq
    fun u ↦ by simp only [decide_eq_true_eq]; rfl
  · cases tok <;> first | exact ret0 _ | exact ret1 _
  have h2idx := pAdd (pconst 2) hidx
  have hprev := (pLt (pconst 0) himod).and (pEq (pSucc hpos) h2idx)
  have hcur := pEq hpos h2idx
  have hnext := (pLt himod hB).and (pEq hpos (pSucc h2idx))
  cases tok with
  | cellNone =>
    refine (ComputableInPolyTime.ite ((pconst (decide (phase = 2))).and
      (hcur.and (pconst (decide ((none : Option (Fin M.C)) ≠ expCell)))))
      (ret0 _) ?_).of_eq fun u ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
    exact (computableInPolyTime_iteBool3 hprev hcur hnext
      (ret1 _) (ret1 _) (ret1 _) (ret1 _) (ret1 _) (ret1 _) (ret1 _) (ret1 _)).of_eq
      fun u ↦ by simp only [iteBool3Fn, Bool.and_eq_true, decide_eq_true_eq]; rfl
  | cellSome sym =>
    refine (ComputableInPolyTime.ite ((pconst (decide (phase = 2))).and
      (hcur.and (pconst (decide (some sym ≠ expCell)))))
      (ret0 _) ?_).of_eq fun u ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
    exact (computableInPolyTime_iteBool3 hprev hcur hnext
      (ret1 _) (ret1 _) (ret1 _) (ret1 _) (ret1 _) (ret1 _) (ret1 _) (ret1 _)).of_eq
      fun u ↦ by simp only [iteBool3Fn, Bool.and_eq_true, decide_eq_true_eq]; rfl
  | _ => exact ret0 _

/-- Polynomial-time computability of the canonical binary encoding of the co-diagnosability
instance `(buildHistoryDFAFamily e₁ e₂ (compileFinTM2 tm) x (histSpaceBound _ p x))`
`.toCoDiagInstance` as a function of `x : List Bool`. -/
theorem computableInPolyTime_encode_buildHistoryDFAFamily
    {tm : FinTM2} (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool) (p : Polynomial ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) FinCoDiagInstance.encode
      (fun x ↦ (buildHistoryDFAFamily e₁ e₂ (compileFinTM2 tm) x
        (histSpaceBound (compileFinTM2 tm) p x)).toCoDiagInstance) := by
  set M := compileFinTM2 tm; let idB := (id : List Bool → List Bool)
  let enc1 := encodeProdList idB unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let F : List Bool → FinDFAFamily :=
    fun x ↦ buildHistoryDFAFamily e₁ e₂ M x (histSpaceBound M p x)
  have hB0 : ComputableInPolyTime idB unaryUnit (histSpaceBound M p) :=
    computableInPolyTime_histSpaceBound M p
  have hna : ComputableInPolyTime idB unaryUnit (fun x ↦ (F x).numAutomata) :=
    pAdd (pconst 2) (pMul (pconst M.nK) (pSucc hB0))
  have hns : ComputableInPolyTime idB unaryUnit (fun x ↦ (F x).nSymPred) := pconst _
  let scFn : List Bool × ℕ → ℕ :=
    fun u ↦ histStateMod M (histSpaceBound M p u.1) * histCodeCount M
  have hsc : ComputableInPolyTime enc1 unaryUnit scFn :=
    pMul (pSucc (pfst.comp hna)) (pconst _)
  let eC1 := Fintype.equivFin (HistCode1 M); let eC2 := Fintype.equivFin (HistCode2 M)
  let initFn : List Bool × ℕ → ℕ := fun u ↦
    histBlockLen M (histSpaceBound M p u.1) +
      histStateMod M (histSpaceBound M p u.1) *
        (if u.2 = 0 then 0
          else if u.2 = 1 then (eC1 (initCode1 M)).val else (eC2 (initCode2 M)).val)
  have hinit : ComputableInPolyTime enc1 unaryUnit initFn :=
    pAdd (pfst.comp hna)
      (pMul (pSucc (pfst.comp hna))
        ((ComputableInPolyTime.ite (pEq psnd (pconst 0)) (pconst 0)
          (ComputableInPolyTime.ite (pEq psnd (pconst 1))
            (pconst (eC1 (initCode1 M)).val) (pconst (eC2 (initCode2 M)).val))).of_eq
          fun u ↦ by simp [decide_eq_true_eq]))
  let stepFn : HistStepArg → ℕ := fun u ↦
    let P := argP M p u; let code := u.1.2 / P; let a := u.2
    if u.1.1.2 = 0 then
      if hc : code < 6 then
        if ha : a < histSymCount M then
          step0Leaf e₁ e₂ M p ⟨code, hc⟩ (decodeHistToken M ⟨a, ha⟩) u
        else P * 5
      else P * 5
    else if u.1.1.2 = 1 then
      if hc : code < Fintype.card (HistCode1 M) then
        if ha : a < histSymCount M then
          step1Leaf M p (eC1.symm ⟨code, hc⟩) (decodeHistToken M ⟨a, ha⟩) u
        else P * (eC1 (sinkCode1 M)).val
      else P * (eC1 (sinkCode1 M)).val
    else
      if hc : code < Fintype.card (HistCode2 M) then
        if ha : a < histSymCount M then
          step2Leaf M p (eC2.symm ⟨code, hc⟩) (decodeHistToken M ⟨a, ha⟩) u
        else P * (eC2 (sinkCode2 M)).val
      else P * (eC2 (sinkCode2 M)).val
  have hx3 : ComputableInPolyTime enc3 idB (fun u : HistStepArg ↦ u.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hi3 : ComputableInPolyTime enc3 unaryUnit (fun u : HistStepArg ↦ u.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hq3 : ComputableInPolyTime enc3 unaryUnit (fun u : HistStepArg ↦ u.1.2) := pfst.comp psnd
  have ha3 : ComputableInPolyTime enc3 unaryUnit (fun u : HistStepArg ↦ u.2) := psnd
  have hP3 : ComputableInPolyTime enc3 unaryUnit (argP M p) := pSucc (hx3.comp hna)
  have hcode3 : ComputableInPolyTime enc3 unaryUnit (fun u : HistStepArg ↦ u.1.2 / argP M p u) :=
    pDiv hq3 hP3
  have hstep : ComputableInPolyTime enc3 unaryUnit stepFn := by
    dsimp only [stepFn]
    refine (ComputableInPolyTime.ite (αΓ := ((Bool ⊕ Unit) ⊕ Unit) ⊕ Unit) (βΓ := Unit)
      (pEq hi3 (pconst 0)) ?_
      (ComputableInPolyTime.ite (αΓ := ((Bool ⊕ Unit) ⊕ Unit) ⊕ Unit) (βΓ := Unit)
        (pEq hi3 (pconst 1)) ?_ ?_)).of_eq fun u ↦ by simp only [decide_eq_true_eq]; rfl
    · refine computableInPolyTime_fin_cases (αΓ := ((Bool ⊕ Unit) ⊕ Unit) ⊕ Unit) (βΓ := Unit)
        (ea := enc3) (eb := unaryUnit) 6 _ hcode3
        (fun (c : Fin 6) (u : HistStepArg) ↦
          if ha : u.2 < histSymCount M then step0Leaf e₁ e₂ M p c (decodeHistToken M ⟨u.2, ha⟩) u
          else argP M p u * 5)
        (fun c ↦ ?_) _ (pMul hP3 (pconst 5))
      exact computableInPolyTime_fin_cases (αΓ := ((Bool ⊕ Unit) ⊕ Unit) ⊕ Unit) (βΓ := Unit)
        (ea := enc3) (eb := unaryUnit) (histSymCount M) _ ha3
        (fun (a : Fin (histSymCount M)) (u : HistStepArg) ↦
          step0Leaf e₁ e₂ M p c (decodeHistToken M a) u)
        (fun a ↦ computableInPolyTime_step0Leaf e₁ e₂ M p c (decodeHistToken M a)) _
        (pMul hP3 (pconst 5))
    · refine computableInPolyTime_fin_cases (αΓ := ((Bool ⊕ Unit) ⊕ Unit) ⊕ Unit) (βΓ := Unit)
        (ea := enc3) (eb := unaryUnit) (Fintype.card (HistCode1 M)) _ hcode3
        (fun (ci : Fin (Fintype.card (HistCode1 M))) (u : HistStepArg) ↦
          if ha : u.2 < histSymCount M then
            step1Leaf M p (eC1.symm ci) (decodeHistToken M ⟨u.2, ha⟩) u
          else argP M p u * (eC1 (sinkCode1 M)).val)
        (fun ci ↦ ?_) _ (pMul hP3 (pconst (eC1 (sinkCode1 M)).val))
      exact computableInPolyTime_fin_cases (αΓ := ((Bool ⊕ Unit) ⊕ Unit) ⊕ Unit) (βΓ := Unit)
        (ea := enc3) (eb := unaryUnit) (histSymCount M) _ ha3
        (fun (a : Fin (histSymCount M)) (u : HistStepArg) ↦
          step1Leaf M p (eC1.symm ci) (decodeHistToken M a) u)
        (fun a ↦ computableInPolyTime_step1Leaf M p (eC1.symm ci) (decodeHistToken M a)) _
        (pMul hP3 (pconst (eC1 (sinkCode1 M)).val))
    · refine computableInPolyTime_fin_cases (αΓ := ((Bool ⊕ Unit) ⊕ Unit) ⊕ Unit) (βΓ := Unit)
        (ea := enc3) (eb := unaryUnit) (Fintype.card (HistCode2 M)) _ hcode3
        (fun (ci : Fin (Fintype.card (HistCode2 M))) (u : HistStepArg) ↦
          if ha : u.2 < histSymCount M then
            step2Leaf M p (eC2.symm ci) (decodeHistToken M ⟨u.2, ha⟩) u
          else argP M p u * (eC2 (sinkCode2 M)).val)
        (fun ci ↦ ?_) _ (pMul hP3 (pconst (eC2 (sinkCode2 M)).val))
      exact computableInPolyTime_fin_cases (αΓ := ((Bool ⊕ Unit) ⊕ Unit) ⊕ Unit) (βΓ := Unit)
        (ea := enc3) (eb := unaryUnit) (histSymCount M) _ ha3
        (fun (a : Fin (histSymCount M)) (u : HistStepArg) ↦
          step2Leaf M p (eC2.symm ci) (decodeHistToken M a) u)
        (fun a ↦ computableInPolyTime_step2Leaf M p (eC2.symm ci) (decodeHistToken M a)) _
        (pMul hP3 (pconst (eC2 (sinkCode2 M)).val))
  let accFn : (List Bool × ℕ) × ℕ → Bool := fun v ↦
    let P := histStateMod M (histSpaceBound M p v.1.1); let pos := v.2 % P; let code := v.2 / P
    decide (pos = 0) &&
      if v.1.2 = 0 then if hc : code < 6 then acceptCode0 ⟨code, hc⟩ else false
      else if v.1.2 = 1 then
        if hc : code < Fintype.card (HistCode1 M) then
          acceptCode1 M (eC1.symm ⟨code, hc⟩)
        else false
      else
        if hc : code < Fintype.card (HistCode2 M) then
          acceptCode2 M (eC2.symm ⟨code, hc⟩)
        else false
  have hx2 : ComputableInPolyTime enc2 idB (fun v : (List Bool × ℕ) × ℕ ↦ v.1.1) := pfst.comp pfst
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun v : (List Bool × ℕ) × ℕ ↦ v.1.2) :=
    pfst.comp psnd
  have hq2 : ComputableInPolyTime enc2 unaryUnit (fun v : (List Bool × ℕ) × ℕ ↦ v.2) := psnd
  have hP2 :
      ComputableInPolyTime enc2 unaryUnit (fun v ↦ histStateMod M (histSpaceBound M p v.1.1)) :=
    pSucc (hx2.comp hna)
  have hcode2 := pDiv hq2 hP2
  have hacc : ComputableInPolyTime enc2 encodeBool accFn := by
    dsimp only [accFn]
    refine (pEq (pMod hq2 hP2) (pconst 0)).and ?_
    refine (ComputableInPolyTime.ite (pEq hi2 (pconst 0))
      (hcode2.comp (computableInPolyTime_fin_bool 6 acceptCode0))
      (ComputableInPolyTime.ite (pEq hi2 (pconst 1))
        (hcode2.comp (computableInPolyTime_fin_bool (Fintype.card (HistCode1 M)) fun ci ↦
          acceptCode1 M (eC1.symm ci)))
        (hcode2.comp (computableInPolyTime_fin_bool (Fintype.card (HistCode2 M)) fun ci ↦
          acceptCode2 M (eC2.symm ci))))).of_eq fun v ↦ by simp [decide_eq_true_eq]
  refine computableInPolyTime_encode_toCoDiagInstance F hna hns scFn hsc
    (fun x i ↦ buildHistoryDFAFamily_stateCount e₁ e₂ M x (histSpaceBound M p x) i)
    initFn hinit (fun x i ↦ buildHistoryDFAFamily_init_def e₁ e₂ M x (histSpaceBound M p x) i)
    stepFn hstep (fun x i q a ↦ ?_) accFn hacc
    (fun x i q ↦ buildHistoryDFAFamily_accept_def e₁ e₂ M x (histSpaceBound M p x) i q)
  rw [buildHistoryDFAFamily_step_def]
  have ha_lt : a.val < histSymCount M := by
    have hns_eq : (F x).nSymPred = histSymCount M - 1 :=
      buildHistoryDFAFamily_nSymPred e₁ e₂ M x (histSpaceBound M p x)
    have ha : a.val < histSymCount M - 1 + 1 := hns_eq ▸ a.isLt
    have := histSymCount_pos M; omega
  have ha_tok : decodeHistTokenNat M a.val = decodeHistToken M ⟨a.val, ha_lt⟩ :=
    decodeHistTokenNat_fin M ⟨a.val, ha_lt⟩
  dsimp only [stepFn, argB, argPos, argP]
  rw [ha_tok]
  split_ifs with hi0 hc0 hi1 hc1 hc2
  · rw [step0Leaf_eq]; dsimp only [argB, argPos, argP]
  · simp
  · rw [step1Leaf_eq]; dsimp only [argB, argPos, argP, eC1]
  · simp [eC1]
  · rw [step2Leaf_eq]; dsimp only [argB, argPos, argP, eC2]
  · simp [eC2]

end PolyTimeHistoryDFA

end HistoryDFA
