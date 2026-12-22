module

public import PaperLib.Computability.Complexity.ConvexFrankWolfe

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Polynomial-Time Oracle Reduction from Weak Validity to Weak Membership
This module lifts the deterministic rational loops of
`PaperLib.Computability.Complexity.ConvexSupportLMO` and
`PaperLib.Computability.Complexity.ConvexFrankWolfe` to a certified deterministic word-query oracle
program `centeredWmemPolyPrecComp : CenteredWmemInput × ℕ → WordQueryComp Unit Bool` satisfying
`IsOraclePPTOn` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Single `WVAL` query** (`queryWvalWord`): issues `encWvalQuery w`, truncates the reply to
   length `1` (`List.take 1`), and extracts the head Boolean matching `convexLanguageOracle A`.
2. **Certified adaptive loops** (`approxSupComp`, `secantSearchComp`, `coordLmoComp`,
   `frankWolfeComp`): each loop is certified via `IsOraclePPTOn.iterateWith_spec` using arithmetic
   support invariants valid under arbitrary oracle replies.
3. **Unconditional weak-membership reduction** (`centeredWmem_polyPrecision_oraclePPT`,
   `exists_oraclePPT_centeredWmem_polyPrecision`): for well-bounded centered convex bodies with
   unary polynomial-time bound `invRelTol ≥ R / δ`, `WMEM` reduces to `WVAL` in deterministic
   oracle polynomial time under standard Lean axioms.
## Main definitions
- `PaperLib.Complexity.queryWvalWord`, `PaperLib.Complexity.approxSupComp`,
  `PaperLib.Complexity.secantSearchComp`, `PaperLib.Complexity.coordLmoComp`,
  `PaperLib.Complexity.frankWolfeComp`, `PaperLib.Complexity.centeredWmemPolyPrecComp`.
## Main results
- `PaperLib.Complexity.centeredWmem_polyPrecision_oraclePPT`,
  `PaperLib.Complexity.exists_oraclePPT_centeredWmem_polyPrecision`.
## References
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Springer-Verlag, Berlin, 1988 (2nd ed., 1993), Chs. 2 & 4. doi:10.1007/978-3-642-78240-4
* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Res. Logist. Quart. 3
  (1956), 95–110. doi:10.1002/nav.3800030109
-/
public section
namespace PaperLib.Complexity
open _root_.Computability PaperLib.Computability.PolyCombinators
open PaperLib.Computability (MultiTapePolyTime encUnary encBool encBits encUnary_apply
  computableInPolyTime_of_encode_eq polyTime_list_append polyTime_list_cons polyTime_list_drop
  polyTime_list_replicate)
private abbrev PT := @_root_.Computability.ComputableInPolyTime
private abbrev U1 := unaryUnit
private abbrev PL := @encodeProdList
private abbrev RawB : List Bool → List Bool := id
private abbrev ofEnc := @computableInPolyTime_of_encode_eq
private abbrev pite := @ComputableInPolyTime.ite
/-! ### Compositional Combinators for Deterministic Oracle-PPT Certificates -/
section OraclePPTCombinators
private lemma encOracleAction_map_halt (a : OracleAction) (fH : List Bool → List Bool) :
    encOracleAction (match a with
      | .halt w => .halt (fH w)
      | .internal s => .internal s
      | .query req cap => .query req cap) =
    if (encOracleAction a).headD false then encOracleAction a
    else false :: fH (encOracleAction a).tail := by cases a <;> rfl
private lemma encOracleAction_map_int (a : OracleAction) (fI : List Bool → List Bool) :
    encOracleAction (match a with
      | .halt w => .halt w
      | .internal s => .internal (fI s)
      | .query req cap => .query req cap) =
    if (encOracleAction a).headD false then
      if (encOracleAction a).tail.headD false then encOracleAction a
      else true :: false :: fI (encOracleAction a).tail.tail
    else encOracleAction a := by cases a <;> rfl
private lemma encOracleAction_map_both (a : OracleAction) (fH fI : List Bool → List Bool) :
    encOracleAction (match a with
      | .halt w => .internal (fH w)
      | .internal s => .internal (fI s)
      | .query req cap => .query req cap) =
    if (encOracleAction a).headD false then
      if (encOracleAction a).tail.headD false then encOracleAction a
      else true :: false :: fI (encOracleAction a).tail.tail
    else true :: false :: fH (encOracleAction a).tail := by cases a <;> rfl
private lemma OracleMachine.Execs.init_le {M : OracleMachine} {x s : List Bool} {B k : ℕ}
    {c : WordQueryComp Unit (List Bool)} (h : M.Execs x B k s c) : s.length ≤ B := by
  cases h <;> assumption
private lemma poly_eval_pt (p : Polynomial ℕ) : PT RawB U1 (fun w ↦ p.eval w.length) :=
  ((plen (computableInPolyTime_id RawB)).comp (computableInPolyTime_evalPoly_unary U1 p)).of_eq
    fun _ ↦ by simp
private lemma pt_raw_step_poly_bound {M : OracleMachine}
    (hstep : PT (PL RawB RawB) encOracleAction M.step) :
    ∃ P : Polynomial ℕ, ∀ x s out, M.step (x, s) = .halt out →
      out.length ≤ P.eval (x.length + s.length) := by
  obtain ⟨P, hP⟩ := hstep.exists_output_length_poly
  refine ⟨P, fun x s out h ↦ ?_⟩
  have h1 := hP (x, s)
  simp only [h, encOracleAction_halt, List.length_cons, length_encodeProdList, RawB, id_eq] at h1
  omega
private lemma isOraclePPTOn_pure {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : α → β} (hf : MultiTapePolyTime f eA eB) :
    IsOraclePPTOn eA eB (fun a ↦ .pure (f a)) := by
  obtain ⟨F, hF, hFeq⟩ := exists_total_raw_of_polyTime hf
  exact ⟨⟨fun _ ↦ 1, fun _ ↦ [], fun p ↦ .halt (F p.1), fun _ ↦ []⟩, 0,
    pconst 1, pconst [], ofEnc (polyTime_list_cons (pconst false) (pfst.comp hF)) fun _ ↦ rfl,
    pconst [], fun a ↦ .halt (by simp) (by simp [hFeq a])⟩
private lemma isOraclePPTOn_query_take {α : Type} {eA : α ↪ List Bool}
    {req : α → List Bool} {lim : α → ℕ}
    (hreq : MultiTapePolyTime req eA encBits) (hlim : MultiTapePolyTime lim eA encUnary) :
    IsOraclePPTOn eA encBits (fun a ↦ .query () (req a) fun r ↦ .pure (r.take (lim a))) := by
  obtain ⟨Freq, hFreq, hFreqEq⟩ := exists_total_raw_of_polyTime hreq
  obtain ⟨Flim, hFlim, hFlimEq⟩ := exists_total_raw_of_polyTime hlim
  obtain ⟨Blim, hBlim⟩ := hFlim.exists_output_length_poly
  let rawLim : List Bool → ℕ := fun w ↦ (Flim w).length
  let M : OracleMachine :=
    { budget := fun _ ↦ 2, init := fun _ ↦ [false],
      step := fun p ↦ if p.2.headD false then .halt p.2.tail else .query (Freq p.1) (rawLim p.1),
      onReply := fun p ↦ true :: p.2 }
  have hstep : PT (PL RawB RawB) encOracleAction M.step :=
    pite (psnd.comp computableInPolyTime_list_headD)
      (ofEnc (polyTime_list_cons (pconst false) (psnd.comp computableInPolyTime_list_tail))
        fun _ ↦ rfl)
      (ofEnc (polyTime_list_cons (pconst true) (polyTime_list_cons (pconst true)
        (ofEnc (ptPairMk (eB := encBits) (eC := encUnary) (pfst.comp hFreq)
          ((pfst.comp (plen hFlim)).comp ptU1ToUnary)) fun _ ↦ rfl))) fun _ ↦ rfl)
  refine ⟨M, Blim + Polynomial.C 1, pconst 2, pconst [false], hstep,
    polyTime_list_cons (pconst true) psnd, fun a ↦ ?_⟩
  have hl : rawLim (eA a) = lim a := by simp [rawLim, hFlimEq a, encUnary_apply]
  refine .query (cap := lim a) (by simp [M, Polynomial.eval_add])
    (by simp [M, hFreqEq a, hl, encBits]) fun r ↦ .halt ?_ (by simp [M, encBits])
  have h1 := hBlim (eA a); simp only [M, List.length_cons, List.length_take, Polynomial.eval_add,
    Polynomial.eval_C, id_eq] at h1 ⊢; rw [← hl]; simp only [rawLim]; omega
private lemma IsOraclePPTOn.preprocess {α β γ : Type}
    {eA : α ↪ List Bool} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}
    {prog : β → WordQueryComp Unit γ} {prep : α → β}
    (hprog : IsOraclePPTOn eB eC prog) (hprep : MultiTapePolyTime prep eA eB) :
    IsOraclePPTOn eA eC (fun a ↦ prog (prep a)) := by
  obtain ⟨M, S, hbud, hinit, hstep, hrep, hex⟩ := hprog
  obtain ⟨Fp, hFp, hFpEq⟩ := exists_total_raw_of_polyTime hprep
  obtain ⟨Bp, hBp⟩ := hFp.exists_output_length_poly
  let M' : OracleMachine :=
    { budget := fun w ↦ M.budget (Fp w), init := fun w ↦ M.init (Fp w),
      step := fun p ↦ M.step (Fp p.1, p.2), onReply := fun p ↦ M.onReply ((Fp p.1.1, p.1.2), p.2) }
  refine ⟨M', S.comp Bp, hFp.comp hbud, hFp.comp hinit, ((pfst.comp hFp).prodMk psnd).comp hstep,
    ((((pfst.comp pfst).comp hFp).prodMk (pfst.comp psnd)).prodMk psnd).comp hrep, fun a ↦ ?_⟩
  have hB : S.eval (eB (prep a)).length ≤ (S.comp Bp).eval (eA a).length := by
    rw [Polynomial.eval_comp]; exact S.monotone_eval_nat (by rw [← hFpEq a]; exact hBp (eA a))
  have htr : ∀ k s c, M.Execs (eB (prep a)) (S.eval (eB (prep a)).length) k s c →
      M'.Execs (eA a) ((S.comp Bp).eval (eA a).length) k s c := by
    intro k s c h; induction h with
    | halt hs hst => exact .halt (hs.trans hB) (by simpa [M', hFpEq a] using hst)
    | internal hs hst _ ih => exact .internal (hs.trans hB) (by simpa [M', hFpEq a] using hst) ih
    | query hs hst _ ih =>
        exact .query (hs.trans hB) (by simpa [M', hFpEq a] using hst) fun r ↦ by
          simpa [M', hFpEq a] using ih r
  simpa [M', hFpEq a] using htr _ _ _ (hex (prep a))
private lemma IsOraclePPTOn.map_with {α β γ : Type}
    {eA : α ↪ List Bool} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}
    {prog : α → WordQueryComp Unit β} {f : α → β → γ} (hprog : IsOraclePPTOn eA eB prog)
    (hf : MultiTapePolyTime (fun p : α × β ↦ f p.1 p.2) (encPair eA eB) eC) :
    IsOraclePPTOn eA eC (fun a ↦ (prog a).map (f a)) := by
  obtain ⟨M, S, hbud, hinit, hstep, hrep, hex⟩ := hprog
  obtain ⟨F, hF, hFeq⟩ := exists_total_raw_of_polyTime hf
  let M' : OracleMachine :=
    { budget := M.budget, init := M.init, onReply := M.onReply,
      step := fun p ↦ match M.step p with
        | .halt w => .halt (F (convexFrameBits p.1 ++ w))
        | .internal s' => .internal s'
        | .query req cap => .query req cap }
  have hstep' : PT (PL RawB RawB) encOracleAction M'.step := by
    have hraw : PT (PL RawB RawB) RawB (fun p ↦ encOracleAction (M.step p)) :=
      ofEnc hstep fun _ ↦ rfl
    exact ofEnc (pite (hraw.comp computableInPolyTime_list_headD) hraw (polyTime_list_cons
      (pconst false) ((polyTime_list_append (pfst.comp ptFrameBits)
        (hraw.comp computableInPolyTime_list_tail)).comp hF))) fun p ↦
      encOracleAction_map_halt (M.step p) (fun w ↦ F (convexFrameBits p.1 ++ w))
  refine ⟨M', S, hbud, hinit, hstep', hrep, fun a ↦ ?_⟩
  have htr : ∀ k s (c : WordQueryComp Unit β),
      M.Execs (eA a) (S.eval (eA a).length) k s (c.map eB) →
      M'.Execs (eA a) (S.eval (eA a).length) k s ((c.map (f a)).map eC) := by
    intro k s c h; generalize hc : c.map eB = c' at h
    induction h generalizing c with
    | halt hs hst =>
        cases c with
        | pure b =>
            simp only [WordQueryComp.map, WordQueryComp.pure.injEq] at hc; subst hc
            exact .halt hs (by have := hFeq (a, b); simpa [M', hst, encPair_apply] using this)
        | query _ _ _ => simp [WordQueryComp.map] at hc
    | internal hs hst _ ih => exact .internal hs (by simp [M', hst]) (ih c hc)
    | query hs hst _ ih =>
        cases c with
        | pure _ => simp [WordQueryComp.map] at hc
        | query op req' cont =>
            simp only [WordQueryComp.map, WordQueryComp.query.injEq] at hc
            obtain ⟨_, rfl, hcont⟩ := hc
            exact .query hs (by simp [M', hst]) fun r ↦ ih r (cont r) (congrFun hcont r)
  exact htr _ _ (prog a) (hex a)
private lemma IsOraclePPTOn.map {α β γ : Type}
    {eA : α ↪ List Bool} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}
    {prog : α → WordQueryComp Unit β} {f : β → γ} (hprog : IsOraclePPTOn eA eB prog)
    (hf : MultiTapePolyTime f eB eC) : IsOraclePPTOn eA eC (fun a ↦ (prog a).map f) :=
  hprog.map_with ((ptPairSnd eA eB).comp hf)
private lemma IsOraclePPTOn.cond {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {c : α → Bool} {p₁ p₂ : α → WordQueryComp Unit β} (hc : MultiTapePolyTime c eA encBool)
    (h₁ : IsOraclePPTOn eA eB p₁) (h₂ : IsOraclePPTOn eA eB p₂) :
    IsOraclePPTOn eA eB (fun a ↦ if c a then p₁ a else p₂ a) := by
  obtain ⟨Fc, hFc, hFcEq⟩ := exists_total_raw_of_polyTime hc
  let rawC : List Bool → Bool := fun w ↦ (Fc w).headD false
  have hrawC : PT RawB encodeBool rawC := hFc.comp computableInPolyTime_list_headD
  have hrawC_eq : ∀ a, rawC (eA a) = c a := fun a ↦ by dsimp only [rawC]; rw [hFcEq a]; rfl
  obtain ⟨M₁, S₁, hb₁, hi₁, hs₁, hr₁, hex₁⟩ := h₁; obtain ⟨M₂, S₂, hb₂, hi₂, hs₂, hr₂, hex₂⟩ := h₂
  let M : OracleMachine :=
    { budget := fun w ↦ if rawC w then M₁.budget w else M₂.budget w,
      init := fun w ↦ if rawC w then M₁.init w else M₂.init w,
      step := fun p ↦ if rawC p.1 then M₁.step p else M₂.step p,
      onReply := fun p ↦ if rawC p.1.1 then M₁.onReply p else M₂.onReply p }
  refine ⟨M, S₁ + S₂, pite hrawC hb₁ hb₂, pite hrawC hi₁ hi₂,
    pite (pfst.comp hrawC) hs₁ hs₂, pite ((pfst.comp pfst).comp hrawC) hr₁ hr₂, fun a ↦ ?_⟩
  have htr : ∀ (Mi : OracleMachine) (Si : Polynomial ℕ),
      (∀ s, M.step (eA a, s) = Mi.step (eA a, s)) →
      (∀ s r, M.onReply ((eA a, s), r) = Mi.onReply ((eA a, s), r)) →
      Si.eval (eA a).length ≤ (S₁ + S₂).eval (eA a).length →
      ∀ k s t, Mi.Execs (eA a) (Si.eval (eA a).length) k s t →
        M.Execs (eA a) ((S₁ + S₂).eval (eA a).length) k s t := by
    intro Mi Si hstEq hrepEq hSle k s t h; induction h with
    | halt hs hst => exact .halt (hs.trans hSle) (by rw [hstEq, hst])
    | internal hs hst _ ih => exact .internal (hs.trans hSle) (by rw [hstEq, hst]) ih
    | query hs hst _ ih =>
        exact .query (hs.trans hSle) (by rw [hstEq, hst]) fun r ↦ by rw [hrepEq]; exact ih r
  cases hca : c a
  · simpa [M, hrawC_eq a, hca] using htr M₂ S₂ (fun _ ↦ by simp [M, hrawC_eq a, hca])
      (fun _ _ ↦ by simp [M, hrawC_eq a, hca]) (by simp only [Polynomial.eval_add]; omega)
      _ _ _ (hex₂ a)
  · simpa [M, hrawC_eq a, hca] using htr M₁ S₁ (fun _ ↦ by simp [M, hrawC_eq a, hca])
      (fun _ _ ↦ by simp [M, hrawC_eq a, hca]) (by simp only [Polynomial.eval_add]; omega)
      _ _ _ (hex₁ a)
private lemma IsOraclePPTOn.bind_with {α β γ : Type}
    {eA : α ↪ List Bool} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}
    {first : α → WordQueryComp Unit β} {second : α → β → WordQueryComp Unit γ}
    (h1 : IsOraclePPTOn eA eB first)
    (h2 : IsOraclePPTOn (encPair eA eB) eC (fun p ↦ second p.1 p.2)) :
    IsOraclePPTOn eA eC (fun a ↦ (first a).bind (second a)) := by
  obtain ⟨M₁, S₁, hb₁, hi₁, hs₁, hr₁, hex₁⟩ := h1; obtain ⟨M₂, S₂, hb₂, hi₂, hs₂, hr₂, hex₂⟩ := h2
  obtain ⟨Pstep1, hPstep1⟩ := pt_raw_step_poly_bound hs₁
  obtain ⟨Pbud2, hPbud2⟩ := hb₂.exists_output_length_poly
  let Bx2 : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + Pstep1.comp (Polynomial.X + S₁)
  let Bbud2 : Polynomial ℕ := Pbud2.comp Bx2
  let M : OracleMachine :=
    { budget := fun x ↦ M₁.budget x + 1 + Bbud2.eval x.length
      init := fun x ↦ false :: M₁.init x
      step := fun p ↦
        if p.2.headD false then
          let x2 := rawExtractBits p.2.tail 0; let s2 := p.2.tail.drop (2 * x2.length + 2)
          match M₂.step (x2, s2) with
          | .halt wc => .halt wc
          | .internal s2' => .internal (true :: convexFrameBits x2 ++ s2')
          | .query req cap => .query req cap
        else
          match M₁.step (p.1, p.2.tail) with
          | .halt wb => .internal (true :: convexFrameBits (convexFrameBits p.1 ++ wb) ++
              M₂.init (convexFrameBits p.1 ++ wb))
          | .internal s1' => .internal (false :: s1')
          | .query req cap => .query req cap
      onReply := fun p ↦
        if p.1.2.headD false then
          let x2 := rawExtractBits p.1.2.tail 0; let s2 := p.1.2.tail.drop (2 * x2.length + 2)
          true :: convexFrameBits x2 ++ M₂.onReply ((x2, s2), p.2)
        else false :: M₁.onReply ((p.1.1, p.1.2.tail), p.2) }
  have hMstep : PT (PL RawB RawB) encOracleAction M.step := by
    have htl : PT (PL RawB RawB) RawB (fun p ↦ p.2.tail) := psnd.comp computableInPolyTime_list_tail
    have hx2 := htl.comp ptRawPairFst; have hs2 := htl.comp ptRawPairSnd
    have hact2 : PT (PL RawB RawB) RawB (fun p ↦ encOracleAction (M₂.step
        (rawExtractBits p.2.tail 0, p.2.tail.drop (2 * (rawExtractBits p.2.tail 0).length + 2)))) :=
      ofEnc ((hx2.prodMk hs2).comp hs₂) fun _ ↦ rfl
    have hact2tl := hact2.comp computableInPolyTime_list_tail
    have hphase2 : PT (PL RawB RawB) encOracleAction _ :=
      ofEnc (pite (hact2.comp computableInPolyTime_list_headD)
        (pite (hact2tl.comp computableInPolyTime_list_headD) hact2
          (polyTime_list_cons (pconst true) (polyTime_list_cons (pconst false)
            (polyTime_list_cons (pconst true) (polyTime_list_append (hx2.comp ptFrameBits)
              (hact2tl.comp computableInPolyTime_list_tail)))))) hact2) fun p ↦
        encOracleAction_map_int (M₂.step (rawExtractBits p.2.tail 0,
          p.2.tail.drop (2 * (rawExtractBits p.2.tail 0).length + 2)))
          (fun s ↦ true :: convexFrameBits (rawExtractBits p.2.tail 0) ++ s)
    have hact1 : PT (PL RawB RawB) RawB (fun p ↦ encOracleAction (M₁.step (p.1, p.2.tail))) :=
      ofEnc ((pfst.prodMk htl).comp hs₁) fun _ ↦ rfl
    have hwb := hact1.comp computableInPolyTime_list_tail
    have hx2New := polyTime_list_append (pfst.comp ptFrameBits) hwb
    have hphase1 : PT (PL RawB RawB) encOracleAction _ :=
      ofEnc (pite (hact1.comp computableInPolyTime_list_headD)
        (pite (hwb.comp computableInPolyTime_list_headD) hact1
          (polyTime_list_cons (pconst true) (polyTime_list_cons (pconst false)
            (polyTime_list_cons (pconst false) (hwb.comp computableInPolyTime_list_tail)))))
        (polyTime_list_cons (pconst true) (polyTime_list_cons (pconst false)
          (polyTime_list_cons (pconst true)
            (polyTime_list_append (hx2New.comp ptFrameBits) (hx2New.comp hi₂)))))) fun p ↦
        encOracleAction_map_both (M₁.step (p.1, p.2.tail))
          (fun w ↦ true :: convexFrameBits (convexFrameBits p.1 ++ w) ++ M₂.init (convexFrameBits
            p.1 ++ w))
          (fun s ↦ false :: s)
    exact pite (psnd.comp computableInPolyTime_list_headD) hphase2 hphase1
  have hMrep : PT (PL (PL RawB RawB) RawB) RawB M.onReply := by
    have h12 : PT (PL (PL RawB RawB) RawB) RawB (fun p ↦ p.1.2) := pfst.comp psnd
    have htl := h12.comp computableInPolyTime_list_tail
    have hx2 := htl.comp ptRawPairFst; have hs2 := htl.comp ptRawPairSnd
    exact pite (h12.comp computableInPolyTime_list_headD)
      (polyTime_list_cons (pconst true)
        (polyTime_list_append (hx2.comp ptFrameBits) (((hx2.prodMk hs2).prodMk psnd).comp hr₂)))
      (polyTime_list_cons (pconst false) ((((pfst.comp pfst).prodMk htl).prodMk psnd).comp hr₁))
  let Scomb : Polynomial ℕ :=
    (S₁ + Polynomial.C 1) + (Polynomial.C 2 * Bx2 + Polynomial.C 3 + S₂.comp Bx2)
  refine ⟨M, Scomb, padd (padd hb₁ (pconst 1)) (poly_eval_pt Bbud2),
    polyTime_list_cons (pconst false) hi₁, hMstep, hMrep, fun a ↦ ?_⟩
  have hphase2 : ∀ (b : β) (B₂ k : ℕ) (s2 : List Bool) (t : WordQueryComp Unit (List Bool)),
      M₂.Execs (encPair eA eB (a, b)) B₂ k s2 t →
      M.Execs (eA a) (2 * (encPair eA eB (a, b)).length + 3 + B₂) k
        (true :: convexFrameBits (encPair eA eB (a, b)) ++ s2) t := by
    intro b B₂ k s2 t h
    have hu : ∀ s, rawExtractBits (convexFrameBits (encPair eA eB (a, b)) ++ s) 0 = encPair eA eB
      (a, b) ∧
        (convexFrameBits (encPair eA eB (a, b)) ++ s).drop (2 * (encPair eA eB (a, b)).length + 2)
          = s :=
      fun s ↦ ⟨rawExtractBits_frameBits_zero _ _, by rw [← length_convexFrameBits, List.drop_left]⟩
    induction h with
    | halt hs hst =>
        exact .halt (by simp [length_convexFrameBits]; omega) (by simp [M, (hu _).1, (hu _).2, hst])
    | internal hs hst _ ih =>
        exact .internal (by simp [length_convexFrameBits]; omega)
          (by simp [M, (hu _).1, (hu _).2, hst]) ih
    | @query _ _ _ cap _ hs hst _ ih =>
        exact .query (cap := cap) (by simp [length_convexFrameBits]; omega)
          (by simp [M, (hu _).1, (hu _).2, hst]) fun r ↦ by
            simpa [M, List.cons_append, List.headD_cons, List.tail_cons, ↓reduceIte,
              (hu _).1, (hu _).2] using ih r
  have hlen1 : ∀ s : List Bool, s.length ≤ S₁.eval (eA a).length →
      (false :: s).length ≤ Scomb.eval (eA a).length := fun s hs ↦ by
    simp only [List.length_cons, Scomb, Polynomial.eval_add, Polynomial.eval_C]; omega
  have hphase1 : ∀ k s1 (c1 : WordQueryComp Unit β),
      M₁.Execs (eA a) (S₁.eval (eA a).length) k s1 (c1.map eB) →
      M.Execs (eA a) (Scomb.eval (eA a).length) (k + 1 + Bbud2.eval (eA a).length) (false :: s1)
        ((c1.bind (second a)).map eC) := by
    intro k s1 c1 h; generalize hc : c1.map eB = c' at h
    induction h generalizing c1 with
    | @halt k0 s1h _ hs hst =>
        cases c1 with
        | pure b =>
            simp only [WordQueryComp.map, WordQueryComp.pure.injEq] at hc; subst hc
            have hx2 : (encPair eA eB (a, b)).length ≤ Bx2.eval (eA a).length := by
              have hwb := hPstep1 (eA a) s1h (eB b) hst
              have hm : Pstep1.eval ((eA a).length + s1h.length) ≤
                  Pstep1.eval ((eA a).length + S₁.eval (eA a).length) :=
                Pstep1.monotone_eval_nat (by omega)
              simp only [Bx2, length_encPair, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]; omega
            have hbud2 : M₂.budget (encPair eA eB (a, b)) ≤ Bbud2.eval (eA a).length :=
              le_trans (by simpa [length_unaryUnit, RawB] using hPbud2 (encPair eA eB (a, b)))
                (by rw [Polynomial.eval_comp]; exact Pbud2.monotone_eval_nat hx2)
            have hB2 : 2 * (encPair eA eB (a, b)).length + 3 +
                S₂.eval (encPair eA eB (a, b)).length ≤ Scomb.eval (eA a).length := by
              have hS2m : S₂.eval (encPair eA eB (a, b)).length ≤
                  (S₂.comp Bx2).eval (eA a).length := by
                rw [Polynomial.eval_comp]; exact S₂.monotone_eval_nat hx2
              simp only [Scomb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
            have hnext := (hphase2 b _ _ _ _ (hex₂ (a, b))).mono hB2 (by omega :
              M₂.budget (encPair eA eB (a, b)) ≤ k0 + 1 + Bbud2.eval (eA a).length)
            rw [show k0 + 1 + 1 + Bbud2.eval (eA a).length =
              (k0 + 1 + Bbud2.eval (eA a).length) + 1 by omega]
            exact .internal (hlen1 _ hs) (by simp [M, hst, encPair_apply]) hnext
        | query _ _ _ => simp [WordQueryComp.map] at hc
    | @internal k0 _ _ _ hs hst _ ih =>
        rw [show k0 + 1 + 1 + Bbud2.eval (eA a).length =
          (k0 + 1 + Bbud2.eval (eA a).length) + 1 by omega]
        exact .internal (hlen1 _ hs) (by simp [M, hst]) (ih c1 hc)
    | @query k0 _ _ cap _ hs hst _ ih =>
        cases c1 with
        | pure _ => simp [WordQueryComp.map] at hc
        | query op req' cont =>
            simp only [WordQueryComp.map, WordQueryComp.query.injEq] at hc
            obtain ⟨_, rfl, hcont⟩ := hc
            rw [show k0 + 1 + 1 + Bbud2.eval (eA a).length =
              (k0 + 1 + Bbud2.eval (eA a).length) + 1 by omega]
            exact .query (cap := cap) (hlen1 _ hs) (by simp [M, hst]) fun r ↦ by
              simpa [M, List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte] using
                ih r (cont r) (congrFun hcont r)
  exact hphase1 (M₁.budget (eA a)) (M₁.init (eA a)) (first a) (hex₁ a)
private def packLoopState (i : ℕ) (wSt wSub : List Bool) : List Bool :=
  convexFrameBits (List.replicate i true) ++ (convexFrameBits wSt ++ wSub)
private lemma unpackLoopState (i : ℕ) (wSt wSub : List Bool) :
    (rawExtractBits (packLoopState i wSt wSub) 0).length = i ∧
    rawExtractBits ((packLoopState i wSt wSub).drop (2 * i + 2)) 0 = wSt ∧
    ((packLoopState i wSt wSub).drop (2 * i + 2)).drop (2 * wSt.length + 2) = wSub := by
  have h1 : rawExtractBits (packLoopState i wSt wSub) 0 = List.replicate i true :=
    rawExtractBits_frameBits_zero _ _
  have h2 : (packLoopState i wSt wSub).drop (2 * i + 2) = convexFrameBits wSt ++ wSub := by
    dsimp only [packLoopState]
    rw [show 2 * i + 2 = (convexFrameBits (List.replicate i true)).length by simp
      [length_convexFrameBits],
      List.drop_left]
  refine ⟨by simp [h1], by rw [h2]; exact rawExtractBits_frameBits_zero _ _, by
    rw [h2, ← length_convexFrameBits wSt, List.drop_left]⟩

private lemma length_packLoopState (i : ℕ) (wSt wSub : List Bool) :
    (packLoopState i wSt wSub).length = 2 * i + 2 + (2 * wSt.length + 2 + wSub.length) := by
  simp [packLoopState, length_convexFrameBits]

private lemma IsOraclePPTOn.iterateWith_spec {α σ : Type}
    {input : α ↪ List Bool} {stateEncoding : σ ↪ List Bool}
    {count : α → ℕ} {initial : α → σ} {step : α → σ → WordQueryComp Unit σ}
    (hcount : MultiTapePolyTime count input encUnary)
    (hinitial : MultiTapePolyTime initial input stateEncoding)
    (hstep : IsOraclePPTOn (encPair input stateEncoding) stateEncoding (fun p ↦ step p.1 p.2))
    (invariant : α → ℕ → σ → Prop)
    (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i st, i < count a → invariant a i st →
      ∀ next ∈ (step a st).support, invariant a (i + 1) next)
    (sizePoly : Polynomial ℕ)
    (hbound : ∀ a i st, i ≤ count a → invariant a i st →
      (stateEncoding st).length ≤ sizePoly.eval (input a).length) :
    IsOraclePPTOn input stateEncoding
      (fun a ↦ WordQueryComp.iterate (count a) (step a) (initial a)) ∧
    ∀ a, ∀ res ∈ (WordQueryComp.iterate (count a) (step a) (initial a)).support,
      invariant a (count a) res := by
  have hinv_fin : ∀ a n st, (∀ i st', i < n → invariant a i st' →
      ∀ next ∈ (step a st').support, invariant a (i + 1) next) → invariant a 0 st →
      ∀ res ∈ (WordQueryComp.iterate n (step a) st).support, invariant a n res := by
    intro a n; induction n with
    | zero => intro st _ h0 res hres; exact (show res = st from hres) ▸ h0
    | succ n ih =>
        intro st hpr h0 res hres
        rw [WordQueryComp.iterate, WordQueryComp.mem_support_bind] at hres
        obtain ⟨mid, hmid, hnext⟩ := hres
        exact hpr n mid (Nat.lt_succ_self n)
          (ih st (fun i s' hi ↦ hpr i s' (Nat.lt_succ_of_lt hi)) h0 mid hmid) res hnext
  refine ⟨?_, fun a res hres ↦ hinv_fin a (count a) (initial a) (hpreserve a) (hbase a) res hres⟩
  obtain ⟨Fc, hFc, hFcEq⟩ := exists_total_raw_of_polyTime hcount
  let rawCount : List Bool → ℕ := fun w ↦ (Fc w).length
  have hrawCount : PT RawB U1 rawCount := plen hFc
  have hrawCount_eq : ∀ a, rawCount (input a) = count a := fun a ↦ by
    simp [rawCount, hFcEq a, encUnary_apply]
  obtain ⟨Bcnt, hBcnt⟩ := hFc.exists_output_length_poly
  obtain ⟨Finit, hFinit, hFinitEq⟩ := exists_total_raw_of_polyTime hinitial
  obtain ⟨Ms, Ss, hbs, his, hss, hrs, hexs⟩ := hstep
  obtain ⟨Pbs, hPbs⟩ := hbs.exists_output_length_poly
  let BxSt : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + sizePoly
  let Bsub : Polynomial ℕ := Pbs.comp BxSt
  let M : OracleMachine :=
    { budget := fun x ↦ 1 + rawCount x * (1 + Bsub.eval x.length)
      init := fun x ↦ packLoopState 0 (Finit x) (Ms.init (convexFrameBits x ++ Finit x))
      step := fun p ↦
        let i := (rawExtractBits p.2 0).length; let rest := p.2.drop (2 * i + 2)
        let wSt := rawExtractBits rest 0; let wSub := rest.drop (2 * wSt.length + 2)
        if decide (rawCount p.1 ≤ i) then .halt wSt
        else match Ms.step (convexFrameBits p.1 ++ wSt, wSub) with
          | .halt wNext =>
              .internal (packLoopState (i + 1) wNext (Ms.init (convexFrameBits p.1 ++ wNext)))
          | .internal wSub' => .internal (packLoopState i wSt wSub')
          | .query req cap => .query req cap
      onReply := fun p ↦
        let i := (rawExtractBits p.1.2 0).length; let rest := p.1.2.drop (2 * i + 2)
        let wSt := rawExtractBits rest 0; let wSub := rest.drop (2 * wSt.length + 2)
        packLoopState i wSt (Ms.onReply ((convexFrameBits p.1.1 ++ wSt, wSub), p.2)) }
  have hMinit : PT RawB RawB M.init :=
    polyTime_list_append (pconst (convexFrameBits []))
      (polyTime_list_append (hFinit.comp ptFrameBits)
        ((polyTime_list_append ptFrameBits hFinit).comp his))
  have hMstep : PT (PL RawB RawB) encOracleAction M.step := by
    have hi : PT (PL RawB RawB) U1 (fun p ↦ (rawExtractBits p.2 0).length) :=
      plen (psnd.comp ptRawPairFst)
    have hrest : PT (PL RawB RawB) RawB
        (fun p ↦ p.2.drop (2 * (rawExtractBits p.2 0).length + 2)) := psnd.comp ptRawPairSnd
    have hwSt := hrest.comp ptRawPairFst; have hwSub := hrest.comp ptRawPairSnd
    have hxSt := polyTime_list_append (pfst.comp ptFrameBits) hwSt
    have hact : PT (PL RawB RawB) RawB (fun p ↦ encOracleAction (Ms.step
        (convexFrameBits p.1 ++ rawExtractBits (p.2.drop (2 * (rawExtractBits p.2 0).length + 2)) 0,
          (p.2.drop (2 * (rawExtractBits p.2 0).length + 2)).drop
            (2 * (rawExtractBits (p.2.drop (2 * (rawExtractBits p.2 0).length + 2)) 0).length +
              2)))) := ofEnc ((hxSt.prodMk hwSub).comp hss) fun _ ↦ rfl
    have hactTl := hact.comp computableInPolyTime_list_tail
    have hxNext := polyTime_list_append (pfst.comp ptFrameBits) hactTl
    have hPackNext := polyTime_list_cons (pconst true) (polyTime_list_cons (pconst false)
      (polyTime_list_append ((polyTime_list_replicate (padd hi (pconst 1)) (pconst true)).comp
        ptFrameBits) (polyTime_list_append (hactTl.comp ptFrameBits) (hxNext.comp his))))
    have hPackInt := polyTime_list_cons (pconst true) (polyTime_list_cons (pconst false)
      (polyTime_list_append ((polyTime_list_replicate hi (pconst true)).comp ptFrameBits)
        (polyTime_list_append (hwSt.comp ptFrameBits)
          (hactTl.comp computableInPolyTime_list_tail))))
    have hloopBr : PT (PL RawB RawB) encOracleAction _ :=
      ofEnc (pite (hact.comp computableInPolyTime_list_headD)
        (pite (hactTl.comp computableInPolyTime_list_headD) hact hPackInt) hPackNext) fun p ↦
        encOracleAction_map_both (Ms.step (convexFrameBits p.1 ++ rawExtractBits (p.2.drop
            (2 * (rawExtractBits p.2 0).length + 2)) 0,
            (p.2.drop (2 * (rawExtractBits p.2 0).length + 2)).drop
              (2 * (rawExtractBits (p.2.drop (2 * (rawExtractBits p.2 0).length + 2)) 0).length +
                2)))
          (fun w ↦ packLoopState ((rawExtractBits p.2 0).length + 1) w
            (Ms.init (convexFrameBits p.1 ++ w)))
          (fun s ↦ packLoopState (rawExtractBits p.2 0).length
            (rawExtractBits (p.2.drop (2 * (rawExtractBits p.2 0).length + 2)) 0) s)
    exact pite (ple (pfst.comp hrawCount) hi)
      (ofEnc (polyTime_list_cons (pconst false) hwSt) fun _ ↦ rfl) hloopBr
  have hMrep : PT (PL (PL RawB RawB) RawB) RawB M.onReply := by
    have h12 : PT (PL (PL RawB RawB) RawB) RawB (fun p ↦ p.1.2) := pfst.comp psnd
    have hi := plen (h12.comp ptRawPairFst); have hrest := h12.comp ptRawPairSnd
    have hwSt := hrest.comp ptRawPairFst; have hwSub := hrest.comp ptRawPairSnd
    have hxSt := polyTime_list_append ((pfst.comp pfst).comp ptFrameBits) hwSt
    exact polyTime_list_append ((polyTime_list_replicate hi (pconst true)).comp ptFrameBits)
      (polyTime_list_append (hwSt.comp ptFrameBits) (((hxSt.prodMk hwSub).prodMk psnd).comp hrs))
  let Sloop : Polynomial ℕ :=
    Polynomial.C 2 * Bcnt + Polynomial.C 4 + Polynomial.C 2 * sizePoly + Ss.comp BxSt
  refine ⟨M, Sloop, padd (pconst 1) (pmul hrawCount (padd (pconst 1) (poly_eval_pt Bsub))),
    hMinit, hMstep, hMrep, fun a ↦ ?_⟩
  have hI_le : ∀ i ≤ count a, i ≤ Bcnt.eval (input a).length := fun i hi ↦ by
    have := hBcnt (input a); rw [← hrawCount_eq a] at hi; simpa [rawCount, RawB] using hi.trans this
  have hxSt_bd : ∀ i st, i ≤ count a → invariant a i st →
      (encPair input stateEncoding (a, st)).length ≤ BxSt.eval (input a).length := fun i st hi h ↦
    by have := hbound a i st hi h
       simp only [BxSt, length_encPair, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
         Polynomial.eval_X]; omega
  have hrem : ∀ rem i st m, i + rem = count a → invariant a i st →
      1 + rem * (1 + Bsub.eval (input a).length) ≤ m →
      M.Execs (input a) (Sloop.eval (input a).length) m
        (packLoopState i (stateEncoding st) (Ms.init (encPair input stateEncoding (a, st))))
        ((WordQueryComp.iterate rem (step a) st).map stateEncoding) := by
    intro rem; induction rem with
    | zero =>
        intro i st m hi hinv hm
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
        obtain ⟨hu1, hu2, _⟩ := unpackLoopState i (stateEncoding st)
          (Ms.init (encPair input stateEncoding (a, st)))
        have hSub0 : (Ms.init (encPair input stateEncoding (a, st))).length ≤
            (Ss.comp BxSt).eval (input a).length :=
          (hexs (a, st)).init_le.trans (by
            rw [Polynomial.eval_comp]; exact Ss.monotone_eval_nat (hxSt_bd i st (by omega) hinv))
        have hI := hI_le i (by omega); have hSt := hbound a i st (by omega) hinv
        exact .halt (by rw [length_packLoopState]; simp only [Sloop, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C]; omega)
          (by dsimp only [M]; rw [hu1, hu2, hrawCount_eq a]; simp [show count a ≤ i by omega])
    | succ rem ihRem =>
        intro i st m hi hinv hm
        have hlt : i < count a := by omega
        have hnotLe : ¬(count a ≤ i) := by omega
        have hI := hI_le i hlt.le; have hSt := hbound a i st hlt.le hinv
        have hBsub : Ms.budget (encPair input stateEncoding (a, st)) ≤
            Bsub.eval (input a).length :=
          le_trans
            (by simpa [length_unaryUnit, RawB] using hPbs (encPair input stateEncoding (a, st)))
            (by rw [Polynomial.eval_comp]; exact Pbs.monotone_eval_nat (hxSt_bd i st hlt.le hinv))
        have hSsub_le : Ss.eval (encPair input stateEncoding (a, st)).length ≤
            (Ss.comp BxSt).eval (input a).length := by
          rw [Polynomial.eval_comp]; exact Ss.monotone_eval_nat (hxSt_bd i st hlt.le hinv)
        have hlenS : ∀ sSub : List Bool,
            sSub.length ≤ Ss.eval (encPair input stateEncoding (a, st)).length →
            (packLoopState i (stateEncoding st) sSub).length ≤ Sloop.eval (input a).length :=
          fun sSub hs ↦ by
            rw [length_packLoopState]; simp only [Sloop, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C]; omega
        have hxEq : convexFrameBits (input a) ++ stateEncoding st =
            encPair input stateEncoding (a, st) := rfl
        have hsub : ∀ kR wSub (cSub : WordQueryComp Unit σ),
            Ms.Execs (encPair input stateEncoding (a, st))
              (Ss.eval (encPair input stateEncoding (a, st)).length) kR wSub
              (cSub.map stateEncoding) →
            (∀ st' ∈ cSub.support, invariant a (i + 1) st') →
            ∀ mCur, kR + 1 + (1 + rem * (1 + Bsub.eval (input a).length)) ≤ mCur →
            M.Execs (input a) (Sloop.eval (input a).length) mCur
              (packLoopState i (stateEncoding st) wSub)
              ((cSub.bind (WordQueryComp.iterate rem (step a))).map stateEncoding) := by
          intro kR wSub cSub h; generalize hc : cSub.map stateEncoding = c' at h
          induction h generalizing cSub with
          | @halt _ sSub _ hs hst =>
              intro hsup mCur hmCur
              cases cSub with
              | pure st' =>
                  simp only [WordQueryComp.map, WordQueryComp.pure.injEq] at hc; subst hc
                  obtain ⟨mCur', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ mCur)
                  obtain ⟨hu1, hu2, hu3⟩ := unpackLoopState i (stateEncoding st) sSub
                  exact .internal (hlenS sSub hs)
                    (by dsimp only [M]; rw [hu1, hu2, hu3, hrawCount_eq a, hxEq, hst]
                        simp [hnotLe, encPair_apply])
                    (ihRem (i + 1) st' mCur' (by omega)
                      (hsup st' (by simp [WordQueryComp.support])) (by omega))
              | query _ _ _ => simp [WordQueryComp.map] at hc
          | @internal _ sSub _ _ hs hst _ ih =>
              intro hsup mCur hmCur
              obtain ⟨mCur', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ mCur)
              obtain ⟨hu1, hu2, hu3⟩ := unpackLoopState i (stateEncoding st) sSub
              exact .internal (hlenS sSub hs)
                (by dsimp only [M]; rw [hu1, hu2, hu3, hrawCount_eq a, hxEq, hst]; simp [hnotLe])
                (ih cSub hc hsup mCur' (by omega))
          | @query _ sSub _ cap _ hs hst _ ih =>
              intro hsup mCur hmCur
              cases cSub with
              | pure _ => simp [WordQueryComp.map] at hc
              | query op req' cont =>
                  simp only [WordQueryComp.map, WordQueryComp.query.injEq] at hc
                  obtain ⟨_, rfl, hcont⟩ := hc
                  obtain ⟨mCur', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ mCur)
                  obtain ⟨hu1, hu2, hu3⟩ := unpackLoopState i (stateEncoding st) sSub
                  exact .query (cap := cap) (hlenS sSub hs)
                    (by dsimp only [M]; rw [hu1, hu2, hu3, hrawCount_eq a, hxEq, hst]
                        simp [hnotLe]) fun r ↦ by
                      have hrepM : M.onReply ((input a, packLoopState i (stateEncoding st) sSub),
                          r.take cap) = packLoopState i (stateEncoding st)
                          (Ms.onReply ((encPair input stateEncoding (a, st), sSub), r.take cap)) :=
                        by dsimp only [M]; rw [hu1, hu2, hu3, hxEq]
                      rw [hrepM]
                      exact ih r (cont r) (congrFun hcont r)
                        (fun s' hs' ↦ hsup s' (Set.mem_iUnion.mpr ⟨r, hs'⟩)) mCur' (by omega)
        rw [WordQueryComp.iterate_succ_bind]
        exact hsub _ _ (step a st) (hexs (a, st)) (hpreserve a i st hlt hinv) m (by nlinarith)
  simpa [M, hFinitEq a, encPair_apply] using hrem (count a) 0 (initial a)
    (M.budget (input a)) (Nat.zero_add _) (hbase a) (by simp [M, hrawCount_eq a])

end OraclePPTCombinators

/-! ### Deterministic Polynomial-Time Helpers for Pure Subroutines -/

private lemma pt_prodDenRatList : PT (encList convexEncRat) encInt prodDenRatList :=
  (ptListMap (0 : ℚ) (computableInPolyTime_id (encList convexEncRat))
    ((psnd.comp ptRatDen).comp ptIntNatCast)).comp ptIntListProd
private lemma pt_sumRatList : PT (encList convexEncRat) convexEncRat sumRatList := by
  have hD : PT (encList convexEncRat) convexEncNat (fun l : List ℚ ↦ (prodDenRatList l).toNat) :=
    pt_prodDenRatList.comp ptIntToNat
  have hterms : PT (encList convexEncRat) (encList encInt)
      (fun l : List ℚ ↦ l.map fun q ↦ q.num * ((((prodDenRatList l).toNat) / q.den : ℕ) : ℤ)) :=
    ptListMap (0 : ℚ) (computableInPolyTime_id (encList convexEncRat))
      (ptIntMul (psnd.comp ptRatNum)
        ((ptBinDiv (pfst.comp hD) (psnd.comp ptRatDen)).comp ptIntNatCast))
  exact ptRatDivInt (hterms.comp ptIntListSum) (hD.comp ptIntNatCast)
private lemma pt_dotRatList : PT (encPair (encList convexEncRat) (encList convexEncRat))
  convexEncRat
    (fun p : List ℚ × List ℚ ↦ dotRatList p.1 p.2) :=
  ((ptListZip convexEncRat convexEncRat 0 0).comp
    (ptListMap (0, 0) (computableInPolyTime_id (encList (encPair convexEncRat convexEncRat)))
      (ptRatMul (psnd.comp (ptPairFst convexEncRat convexEncRat)) (psnd.comp (ptPairSnd
        convexEncRat convexEncRat))))).comp
    pt_sumRatList
private lemma pt_sumNumAbs : PT (encList convexEncRat) convexEncNat sumNumAbs :=
  (ptListMap (0 : ℚ) (computableInPolyTime_id (encList convexEncRat))
    ((psnd.comp ptRatNum).comp ptIntNatAbs)).comp ptBinListSum
private lemma pt_approxSupBoundExp : PT (encList convexEncRat) encUnary approxSupBoundExp :=
  (ptBinAdd pt_sumNumAbs (pconst 1)).comp ptBinSize
private lemma pt_approxSupQueryExp :
    PT (encPair (encPair encCenteredWmemInput (encList convexEncRat)) encUnary) encUnary
      (fun p : (CenteredWmemInput × List ℚ) × ℕ ↦ approxSupQueryExp p.1.1 p.1.2 p.2) := by
  have hp1 := ptPairFst (encPair encCenteredWmemInput (encList convexEncRat)) encUnary
  have hinp := hp1.comp (ptPairFst encCenteredWmemInput (encList convexEncRat))
  have hc := hp1.comp (ptPairSnd encCenteredWmemInput (encList convexEncRat))
  have hE := ptPairSnd (encPair encCenteredWmemInput (encList convexEncRat)) encUnary
  have hrSz := ((hinp.comp encCenteredWmemInput_r_polyTime).comp ptRatDen).comp ptBinSize
  exact ptUnaryAdd (ptUnaryAdd (ptUnaryAdd hE (hc.comp pt_approxSupBoundExp)) hrSz) (pconst 4)
private lemma pt_approxSupSteps :
    PT (encPair (encList convexEncRat) encUnary) encUnary (fun p : List ℚ × ℕ ↦ approxSupSteps p.1
      p.2) :=
  ptUnaryAdd (ptUnaryAdd ((ptPairFst (encList convexEncRat) encUnary).comp pt_approxSupBoundExp)
    (ptPairSnd (encList convexEncRat) encUnary)) (pconst 2)
private lemma pt_addAt :
    PT (encPair (encPair (encList convexEncRat) encUnary) convexEncRat) (encList convexEncRat)
      (fun p : (List ℚ × ℕ) × ℚ ↦ addAt p.1.1 p.1.2 p.2) := by
  let eIn := encPair (encPair (encList convexEncRat) encUnary) convexEncRat
  have hzip : PT eIn (encList (encPair convexEncRat encUnary)) (fun p ↦ p.1.1.zipIdx) :=
    ((ptPairFst _ convexEncRat).comp (ptPairFst (encList convexEncRat) encUnary)).comp
      (ptListZipIdx convexEncRat 0)
  have hhr : PT (PL eIn (encPair convexEncRat encUnary)) encUnary (fun q ↦ q.1.1.2) :=
    pfst.comp ((ptPairFst _ convexEncRat).comp (ptPairSnd (encList convexEncRat) encUnary))
  have hval : PT (PL eIn (encPair convexEncRat encUnary)) convexEncRat (fun q ↦ q.2.1) :=
    psnd.comp (ptPairFst convexEncRat encUnary)
  exact (ptListMap (0, 0) hzip (pite (ofEnc (ptUnaryEq (psnd.comp (ptPairSnd convexEncRat
    encUnary)) hhr)
    fun _ ↦ rfl) (ptRatAdd hval (pfst.comp (ptPairSnd _ convexEncRat))) hval)).of_eq fun _ ↦ rfl
private lemma pt_coordExp :
    PT (encPair encUnary encUnary) encUnary (fun p : ℕ × ℕ ↦ coordExp p.1 p.2) := by
  have hp1 := ptPairFst encUnary encUnary; have hp2 := ptPairSnd encUnary encUnary
  exact (ptUnaryAdd (ptUnaryAdd hp1 (pconst 2))
    (ptUnaryMul hp2 (ptUnaryAdd (ptUnaryMul (pconst 3) hp1) (pconst 16)))).of_eq
    fun p ↦ (coordExp_eq_formula p.1 p.2).symm
private lemma pt_normalizedPoint : PT encCenteredWmemInput (encList convexEncRat) normalizedPoint :=
  ptListMap (0, 0) ((ptPairMk encCenteredWmemInput_point_polyTime
    encCenteredWmemInput_center_polyTime).comp (ptListZip convexEncRat convexEncRat 0 0))
    (ptRatDiv (ptRatSub (psnd.comp (ptPairFst convexEncRat convexEncRat)) (psnd.comp (ptPairSnd
      convexEncRat convexEncRat)))
      (pfst.comp encCenteredWmemInput_R_polyTime))
private lemma pt_fwPrecExp :
    PT (encPair encUnary encUnary) encUnary (fun p : ℕ × ℕ ↦ fwPrecExp p.1 p.2) := by
  have hp1 := ptPairFst encUnary encUnary; have hp2 := ptPairSnd encUnary encUnary
  have harg := ptUnaryMul (ptUnaryMul (ptUnaryMul (pconst 64) (ptUnaryAdd hp1 (pconst 1))) hp2) hp2
  exact (ptUnaryAdd (harg.comp ptUnaryLog2) (pconst 1)).of_eq
    fun p ↦ (fwPrecExp_eq_log p.1 p.2).symm
private lemma pt_fwSteps : PT encUnary encUnary fwSteps :=
  (ptUnaryMul (ptUnaryMul (pconst 128) (computableInPolyTime_id encUnary))
    (computableInPolyTime_id encUnary)).of_eq fun D ↦ (fwSteps_eq_mul D).symm
private lemma pt_fwIterateList :
    PT (encPair (encPair encUnary encUnary) (encList encInt)) (encList convexEncRat)
      (fun p : (ℕ × ℕ) × List ℤ ↦ fwIterateList p.1.1 p.1.2 p.2) := by
  let eIn := encPair (encPair encUnary encUnary) (encList encInt)
  have hp1 := ptPairFst (encPair encUnary encUnary) (encList encInt)
  have hg := hp1.comp (ptPairFst encUnary encUnary)
  have ht := hp1.comp (ptPairSnd encUnary encUnary)
  have hS := ptPairSnd (encPair encUnary encUnary) (encList encInt)
  have hnonzero : PT eIn (encList convexEncRat) (fun p ↦ p.2.map fun z ↦
      Rat.divInt (2 * z) (((p.1.2 * (p.1.2 + 1) : ℕ) : ℤ) * (2 : ℤ) ^ (p.1.1 + 5))) := by
    have ht' : PT (PL eIn encInt) encUnary (fun q ↦ q.1.1.2) := pfst.comp ht
    have hden := ptIntMul ((ptUnaryMul ht' (ptUnaryAdd ht' (pconst 1))).comp ptIntUnaryCast)
      ((ptUnaryAdd (pfst.comp hg) (pconst 5)).comp ptIntTwoPow)
    exact (ptListMap (0 : ℤ) hS (ptRatDivInt (ptIntMul (pconst (2 : ℤ)) psnd) hden)).of_eq
      fun _ ↦ rfl
  exact pite (ofEnc (ptUnaryEq ht (pconst 0)) fun _ ↦ rfl)
    (ptListMap (0 : ℤ) hS (pconst (0 : ℚ))) hnonzero
private lemma nat_size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
private lemma nat_size_le_of_le_two_pow {n k : ℕ} (h : n ≤ 2 ^ k) : n.size ≤ k + 1 :=
  Nat.size_le.mpr (by rw [pow_succ]; have := Nat.two_pow_pos k; omega)
private lemma approxSupBoundExp_le (c : List ℚ) :
    approxSupBoundExp c ≤ 2 * (encList convexEncRat c).length + 3 := by
  rw [approxSupBoundExp_eq_size]
  have hmem : ∀ n ∈ c.map (fun q : ℚ ↦ q.num.natAbs), n ≤ 2 ^ (encList convexEncRat c).length := by
    intro n hn; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega)
      (((size_natAbs_le_length_encInt q.num).trans (length_encRat_num_le q)).trans
        (length_encList_elem_le convexEncRat c hq)))
  have hsum : sumNumAbs c ≤ c.length * 2 ^ (encList convexEncRat c).length := by
    simpa [sumNumAbs, smul_eq_mul] using
      List.sum_le_length_nsmul (c.map fun q : ℚ ↦ q.num.natAbs) (2 ^ (encList convexEncRat
        c).length) hmem
  have hlen := length_le_encList convexEncRat c; have hsz_len := nat_size_le_self c.length
  have h1 := (Nat.size_le_size hsum).trans
    (size_mul_le_add c.length (2 ^ (encList convexEncRat c).length))
  have h2 : (2 ^ (encList convexEncRat c).length).size = (encList convexEncRat c).length + 1 :=
    Nat.size_pow
  have hadd : (sumNumAbs c + 1).size ≤ (sumNumAbs c).size + 1 :=
    Nat.size_le.mpr (by rw [pow_succ]; have := Nat.lt_size_self (sumNumAbs c); omega)
  omega
private lemma interpret_id_iterate_eq {State : Type} (A : Set (List Bool))
    (stepC : State → WordQueryComp Unit State) (stepD : State → State)
    (hstep : ∀ st, WordQueryComp.interpret (convexLanguageOracle A) (stepC st) = stepD st)
    (n : ℕ) (init : State) :
    WordQueryComp.interpret (convexLanguageOracle A) (WordQueryComp.iterate n stepC init) =
      stepD^[n] init := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [WordQueryComp.iterate, WordQueryComp.interpret_bind, Function.iterate_succ_apply',
        ih, hstep]

/-! ### Single `WVAL` Word Query -/

/-- Issue one `WVAL` word query on channel `()`, reading only the first bit of the reply. -/
@[expose] def queryWvalWord (w : WvalQuery) : WordQueryComp Unit Bool :=
  WordQueryComp.map (fun reply ↦ reply.headD false)
    (.query () (encWvalQuery w) fun r ↦ .pure (r.take 1))
@[simp] theorem interpret_id_queryWvalWord (A : Set (List Bool)) (w : WvalQuery) :
    WordQueryComp.interpret (convexLanguageOracle A) (queryWvalWord w) =
      @decide (encWvalQuery w ∈ A) (Classical.propDecidable _) := by
  simp [queryWvalWord, WordQueryComp.interpret, convexLanguageOracle]
private lemma isOraclePPTOn_queryWvalWord : IsOraclePPTOn encWvalQuery encBool queryWvalWord :=
  (isOraclePPTOn_query_take (ofEnc (computableInPolyTime_id encWvalQuery) fun _ ↦ rfl)
    (pconst 1)).map (ofEnc computableInPolyTime_list_headD fun _ ↦ rfl)
/-! ### Stage 1 Oracle Program: Dyadic Support-Function Bisection (`approxSupComp`) -/
private abbrev ApproxSupIn : Type := ((CenteredWmemInput × List ℚ) × ℕ) × ℚ
private abbrev encApproxSupIn : ApproxSupIn ↪ List Bool :=
  encPair (encPair (encPair encCenteredWmemInput (encList convexEncRat)) encUnary) convexEncRat
private abbrev encApproxSupState : ℕ × ℤ ↪ List Bool := encPair encUnary encInt
/-- One oracle step of support-function bisection. -/
@[expose] def approxSupStepComp (inp : CenteredWmemInput) (c : List ℚ) (E : ℕ) (cDotA0 : ℚ)
    (st : ℕ × ℤ) : WordQueryComp Unit (ℕ × ℤ) :=
  let midInt : ℤ := st.2 + (2 : ℤ) ^ (approxSupSteps c E - 1 - st.1)
  let γ_K : ℚ := inp.R * Rat.divInt midInt ((2 : ℤ) ^ (E + 1)) + cDotA0
  let ε_K : ℚ := Rat.divInt 1 ((2 : ℤ) ^ (approxSupQueryExp inp c E))
  (queryWvalWord ⟨c, γ_K, ε_K⟩).map fun b ↦ (st.1 + 1, if b then midInt else st.2)
/-- Oracle program computing `approxSupLoop` against a `WVAL` language oracle. -/
@[expose] def approxSupComp (inp : CenteredWmemInput) (c : List ℚ) (E : ℕ) :
    WordQueryComp Unit ℤ :=
  (WordQueryComp.iterate (approxSupSteps c E) (approxSupStepComp inp c E (dotRatList c inp.center))
    (0, -((2 : ℤ) ^ (approxSupBoundExp c + E + 1)))).map Prod.snd
@[simp] theorem interpret_id_approxSupComp (A : Set (List Bool))
    (inp : CenteredWmemInput) (c : List ℚ) (E : ℕ) :
    WordQueryComp.interpret (convexLanguageOracle A) (approxSupComp inp c E) =
      approxSupLoop (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _)) inp c E := by
  rw [approxSupLoop_eq_iterate]; dsimp only [approxSupComp]
  have hstep : ∀ st : ℕ × ℤ, WordQueryComp.interpret (convexLanguageOracle A)
      (approxSupStepComp inp c E (dotRatList c inp.center) st) =
      approxSupStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
        inp c E (dotRatList c inp.center) st := fun st ↦ by
    rw [approxSupStep_eq_pair]; dsimp only [approxSupStepComp]
    rw [WordQueryComp.interpret_map, interpret_id_queryWvalWord]
  rw [WordQueryComp.interpret_map]
  exact congrArg Prod.snd (interpret_id_iterate_eq A _ _ hstep _ _)
private def approxSupQueryOf (q : ApproxSupIn × (ℕ × ℤ)) : WvalQuery :=
  let midInt : ℤ := q.2.2 + (2 : ℤ) ^ (approxSupSteps q.1.1.1.2 q.1.1.2 - 1 - q.2.1)
  ⟨q.1.1.1.2, q.1.1.1.1.R * Rat.divInt midInt ((2 : ℤ) ^ (q.1.1.2 + 1)) + q.1.2,
    Rat.divInt 1 ((2 : ℤ) ^ (approxSupQueryExp q.1.1.1.1 q.1.1.1.2 q.1.1.2))⟩
private def approxSupUpdateOf (q : ApproxSupIn × (ℕ × ℤ)) (b : Bool) : ℕ × ℤ :=
  (q.2.1 + 1,
    if b then q.2.2 + (2 : ℤ) ^ (approxSupSteps q.1.1.1.2 q.1.1.2 - 1 - q.2.1) else q.2.2)

private lemma isOraclePPTOn_approxSupStepComp :
    IsOraclePPTOn (encPair encApproxSupIn encApproxSupState) encApproxSupState
      (fun q ↦ approxSupStepComp q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  have hpa := ptPairFst encApproxSupIn encApproxSupState
  have hst := ptPairSnd encApproxSupIn encApproxSupState
  have hpa1 := hpa.comp (ptPairFst _ convexEncRat); have hpa11 := hpa1.comp (ptPairFst _ encUnary)
  have hinp := hpa11.comp (ptPairFst encCenteredWmemInput (encList convexEncRat))
  have hc := hpa11.comp (ptPairSnd encCenteredWmemInput (encList convexEncRat))
  have hE := hpa1.comp (ptPairSnd _ encUnary); have hdot := hpa.comp (ptPairSnd _ convexEncRat)
  have hst1 := hst.comp (ptPairFst encUnary encInt)
  have hst2 := hst.comp (ptPairSnd encUnary encInt)
  have hmid := ptIntAdd hst2
    ((ptUnarySub (ptUnarySub ((ptPairMk hc hE).comp pt_approxSupSteps) (pconst 1)) hst1).comp
      ptIntTwoPow)
  have hγK := ptRatAdd (ptRatMul (hinp.comp encCenteredWmemInput_R_polyTime)
    (ptRatDivInt hmid ((ptUnaryAdd hE (pconst 1)).comp ptIntTwoPow))) hdot
  have hεK := ptRatDivInt (pconst (1 : ℤ)) ((hpa1.comp pt_approxSupQueryExp).comp ptIntTwoPow)
  have hmkQ : PT (encPair encApproxSupIn encApproxSupState) encWvalQuery approxSupQueryOf :=
    (encWvalQuery_mk_polyTime hc hγK hεK).of_eq fun _ ↦ rfl
  have hpost : PT (encPair (encPair encApproxSupIn encApproxSupState) encBool) encApproxSupState
      (fun p ↦ approxSupUpdateOf p.1 p.2) := by
    have hp1 := ptPairFst (encPair encApproxSupIn encApproxSupState) encBool
    exact (ptPairMk (ptUnaryAdd (hp1.comp hst1) (pconst 1))
      (pite (ofEnc (ptPairSnd _ encBool) fun _ ↦ rfl) (hp1.comp hmid) (hp1.comp hst2))).of_eq
      fun _ ↦ rfl
  exact (isOraclePPTOn_queryWvalWord.preprocess hmkQ).map_with hpost
private lemma isOraclePPTOn_approxSupComp :
    IsOraclePPTOn (encPair (encPair encCenteredWmemInput (encList convexEncRat)) encUnary) encInt
      (fun p ↦ approxSupComp p.1.1 p.1.2 p.2) := by
  let eIn := encPair (encPair encCenteredWmemInput (encList convexEncRat)) encUnary
  let prep : ((CenteredWmemInput × List ℚ) × ℕ) → ApproxSupIn :=
    fun p ↦ (p, dotRatList p.1.2 p.1.1.center)
  have hprep : PT eIn encApproxSupIn prep := by
    have hp1 := ptPairFst (encPair encCenteredWmemInput (encList convexEncRat)) encUnary
    have ha0 := (hp1.comp (ptPairFst encCenteredWmemInput (encList convexEncRat))).comp
      encCenteredWmemInput_center_polyTime
    exact (ptPairMk (computableInPolyTime_id eIn)
      ((ptPairMk (hp1.comp (ptPairSnd encCenteredWmemInput (encList convexEncRat))) ha0).comp
        pt_dotRatList)).of_eq fun _ ↦ rfl
  have ha1 := ptPairFst (encPair (encPair encCenteredWmemInput (encList convexEncRat)) encUnary)
    convexEncRat
  have hc := (ha1.comp (ptPairFst _ encUnary)).comp (ptPairSnd _ (encList convexEncRat))
  have hE := ha1.comp (ptPairSnd _ encUnary)
  have hcount : PT encApproxSupIn encUnary (fun a : ApproxSupIn ↦ approxSupSteps a.1.1.2 a.1.2) :=
    ((ptPairMk hc hE).comp pt_approxSupSteps).of_eq fun _ ↦ rfl
  have hinit : PT encApproxSupIn encApproxSupState
      (fun a : ApproxSupIn ↦ (0, -((2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1)))) :=
    (ptPairMk (pconst 0) (((ptUnaryAdd (ptUnaryAdd (hc.comp pt_approxSupBoundExp) hE)
      (pconst 1)).comp ptIntTwoPow).comp ptIntNeg)).of_eq fun _ ↦ rfl
  have hloop := IsOraclePPTOn.iterateWith_spec
    (input := encApproxSupIn) (stateEncoding := encApproxSupState)
    (step := fun a st ↦ approxSupStepComp a.1.1.1 a.1.1.2 a.1.2 a.2 st)
    hcount hinit isOraclePPTOn_approxSupStepComp
    (invariant := fun a i st ↦
      st.1 = i ∧ -((2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1)) ≤ st.2 ∧
        st.2 + (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - i) ≤
          (2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1))
    (hbase := fun a ↦ ⟨rfl, le_rfl, by
      have hK : (2 : ℤ) ^ approxSupSteps a.1.1.2 a.1.2 =
          2 * (2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1) := by
        rw [approxSupSteps_eq_add, pow_succ, mul_comm]
      rw [Nat.sub_zero, hK]; omega⟩)
    (hpreserve := fun a i st hi ⟨h1, hlo, hhi⟩ next hnext ↦ by
      simp only [approxSupStepComp, WordQueryComp.mem_support_map] at hnext
      obtain ⟨b, _, rfl⟩ := hnext; rw [h1]
      set half : ℤ := (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - 1 - i)
      have hsplit : (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - i) = 2 * half := by
        rw [show approxSupSteps a.1.1.2 a.1.2 - i = (approxSupSteps a.1.1.2 a.1.2 - 1 - i) + 1 by
          omega, pow_succ, mul_comm]
      have hnextPow : (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - (i + 1)) = half := by
        congr 1; omega
      have hhalf_nn : (0 : ℤ) ≤ half := by positivity
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨trivial, hlo, by rw [hnextPow]; omega⟩
      · exact ⟨trivial, by omega, by rw [hnextPow]; omega⟩)
    (sizePoly := Polynomial.C 9 * Polynomial.X + Polynomial.C 25)
    (hbound := fun a i st hi ⟨h1, hlo, hhi⟩ ↦ by
      have hhalf_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - i) := by positivity
      have hsz : st.2.natAbs.size ≤ approxSupBoundExp a.1.1.2 + a.1.2 + 2 :=
        nat_size_le_of_le_two_pow (by zify; rw [abs_le]; exact ⟨hlo, by omega⟩)
      have hBc := approxSupBoundExp_le a.1.1.2; have hintL := length_encInt_le st.2
      have hcL : (encList convexEncRat a.1.1.2).length ≤ (encApproxSupIn a).length :=
        (length_le_encPair_right _ _ _).trans
          ((length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _))
      have hEL : a.1.2 ≤ (encApproxSupIn a).length := by
        have h1' : (encUnary a.1.2).length ≤ (encApproxSupIn a).length :=
          (length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _)
        simpa only [encUnary_apply, List.length_replicate] using h1'
      rw [approxSupSteps_eq_add] at hi
      rw [length_encPair, encUnary_apply, List.length_replicate, h1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hfinal := (hloop.1.map (ptPairSnd encUnary encInt)).preprocess hprep
  have heq : (fun p : (CenteredWmemInput × List ℚ) × ℕ ↦
      (WordQueryComp.iterate (approxSupSteps (prep p).1.1.2 (prep p).1.2)
        (approxSupStepComp (prep p).1.1.1 (prep p).1.1.2 (prep p).1.2 (prep p).2)
        (0, -((2 : ℤ) ^ (approxSupBoundExp (prep p).1.1.2 + (prep p).1.2 + 1)))).map Prod.snd) =
      fun p ↦ approxSupComp p.1.1 p.1.2 p.2 := funext fun _ ↦ rfl
  exact heq ▸ hfinal

/-! ### Stage 2 Oracle Program: 1D Convex Secant Binary Search (`secantSearchComp`) -/
private abbrev SecantIn : Type := ((CenteredWmemInput × List ℚ) × (ℕ × ℕ)) × ℕ
private abbrev encSecantIn : SecantIn ↪ List Bool :=
  encPair (encPair (encPair encCenteredWmemInput (encList convexEncRat)) (encPair encUnary
    encUnary))
    encUnary
private abbrev encSecantState : SecantState ↪ List Bool :=
  encPair (encPair encUnary convexEncNat) (encPair encInt encInt)
/-- Deterministic update of `SecantState` given the two bisection answers `h1Int, h2Int`. -/
@[expose] def secantSearchUpdate (g : ℕ) (st : SecantState) (h1Int h2Int : ℤ) : SecantState :=
  let K_bs := g + 6; let j := st.1.1; let aInt := st.1.2
  let sLInt := st.2.1; let sRInt := st.2.2
  let qStep : ℕ := 4 ^ (K_bs - 1 - j); let shift : ℕ := 2 * (K_bs - j) - 1
  let sRoundInt : ℤ := (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ shift)).floor
  let sClamped : ℤ := max sLInt (min sRInt sRoundInt)
  if decide (sClamped - sLInt ≤ sRInt - sClamped) then ((j + 1, aInt), (sLInt, sClamped))
  else ((j + 1, aInt + 3 * qStep), (sClamped, sRInt))
/-- One oracle step of 1D quarter-split convex secant binary search. -/
@[expose] def secantSearchStepComp (inp : CenteredWmemInput) (c : List ℚ) (r P g : ℕ)
    (st : SecantState) : WordQueryComp Unit SecantState :=
  let K_bs := g + 6; let qStep : ℕ := 4 ^ (K_bs - 1 - st.1.1)
  let denT : ℤ := (2 : ℤ) ^ (P + 2 * K_bs); let E_r := P + 2 * K_bs + g + 4
  (approxSupComp inp (addAt c r (Rat.divInt ((st.1.2 + qStep : ℕ) : ℤ) denT)) E_r).bind
    fun h1Int ↦
      (approxSupComp inp (addAt c r (Rat.divInt ((st.1.2 + 3 * qStep : ℕ) : ℤ) denT)) E_r).map
        fun h2Int ↦ secantSearchUpdate g st h1Int h2Int
/-- Oracle program computing `secantSearchLoop` against a `WVAL` language oracle. -/
@[expose] def secantSearchComp (inp : CenteredWmemInput) (c : List ℚ) (r P g : ℕ) :
    WordQueryComp Unit (ℕ × ℤ) :=
  let S_unit : ℤ := (2 : ℤ) ^ (g + 5)
  (WordQueryComp.iterate (g + 6) (secantSearchStepComp inp c r P g)
    ((0, 0), (-S_unit, S_unit))).map fun fin : SecantState ↦ (fin.1.2, fin.2.1)
@[simp] theorem interpret_id_secantSearchComp (A : Set (List Bool))
    (inp : CenteredWmemInput) (c : List ℚ) (r P g : ℕ) :
    WordQueryComp.interpret (convexLanguageOracle A) (secantSearchComp inp c r P g) =
      secantSearchLoop (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
        inp c r P g := by
  rw [secantSearchLoop_eq_iterate]; dsimp only [secantSearchComp]
  have hstep : ∀ st : SecantState, WordQueryComp.interpret (convexLanguageOracle A)
      (secantSearchStepComp inp c r P g st) =
      secantSearchStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
        inp c r P g st := fun st ↦ by
    rw [secantSearchStep_eq_ite]; dsimp only [secantSearchStepComp, secantSearchUpdate]
    simp only [WordQueryComp.interpret_bind, WordQueryComp.interpret_map,
      interpret_id_approxSupComp]
  rw [WordQueryComp.interpret_map]
  exact congrArg (fun fin : SecantState ↦ (fin.1.2, fin.2.1))
    (interpret_id_iterate_eq A _ _ hstep _ _)
private def secantArg1 (q : SecantIn × SecantState) : (CenteredWmemInput × List ℚ) × ℕ :=
  let K_bs := q.1.2 + 6; let qStep : ℕ := 4 ^ (K_bs - 1 - q.2.1.1)
  ((q.1.1.1.1, addAt q.1.1.1.2 q.1.1.2.1
    (Rat.divInt ((q.2.1.2 + qStep : ℕ) : ℤ) ((2 : ℤ) ^ (q.1.1.2.2 + 2 * K_bs)))),
    q.1.1.2.2 + 2 * K_bs + q.1.2 + 4)
private def secantArg2 (q : SecantIn × SecantState) : (CenteredWmemInput × List ℚ) × ℕ :=
  let K_bs := q.1.2 + 6; let qStep : ℕ := 4 ^ (K_bs - 1 - q.2.1.1)
  ((q.1.1.1.1, addAt q.1.1.1.2 q.1.1.2.1
    (Rat.divInt ((q.2.1.2 + 3 * qStep : ℕ) : ℤ) ((2 : ℤ) ^ (q.1.1.2.2 + 2 * K_bs)))),
    q.1.1.2.2 + 2 * K_bs + q.1.2 + 4)
private lemma pt_secantArgs :
    PT (encPair encSecantIn encSecantState)
      (encPair (encPair encCenteredWmemInput (encList convexEncRat)) encUnary) secantArg1 ∧
    PT (encPair encSecantIn encSecantState)
      (encPair (encPair encCenteredWmemInput (encList convexEncRat)) encUnary) secantArg2 := by
  have hpa := ptPairFst encSecantIn encSecantState; have hst := ptPairSnd encSecantIn encSecantState
  have hpa1 := hpa.comp (ptPairFst _ encUnary); have hg := hpa.comp (ptPairSnd _ encUnary)
  have hpa11 := hpa1.comp (ptPairFst _ (encPair encUnary encUnary))
  have hpa12 := hpa1.comp (ptPairSnd _ (encPair encUnary encUnary))
  have hinp := hpa11.comp (ptPairFst encCenteredWmemInput (encList convexEncRat))
  have hc := hpa11.comp (ptPairSnd encCenteredWmemInput (encList convexEncRat))
  have hr := hpa12.comp (ptPairFst encUnary encUnary); have hP := hpa12.comp (ptPairSnd _ encUnary)
  have hst1 := hst.comp (ptPairFst (encPair encUnary convexEncNat) (encPair encInt encInt))
  have hj := hst1.comp (ptPairFst encUnary convexEncNat); have ha := hst1.comp (ptPairSnd encUnary
    convexEncNat)
  have hKbs := ptUnaryAdd hg (pconst 6)
  have hqStep := (ptUnarySub (ptUnarySub hKbs (pconst 1)) hj).comp ptPow4Nat
  have hP2K := ptUnaryAdd hP (ptUnaryMul (pconst 2) hKbs); have hdenT := hP2K.comp ptIntTwoPow
  have hm1 := ptRatDivInt ((ptBinAdd ha hqStep).comp ptIntNatCast) hdenT
  have hm2 := ptRatDivInt ((ptBinAdd ha (ptBinMul (pconst 3) hqStep)).comp ptIntNatCast) hdenT
  have hEr := ptUnaryAdd (ptUnaryAdd hP2K hg) (pconst 4)
  exact ⟨(ptPairMk (ptPairMk hinp ((ptPairMk (ptPairMk hc hr) hm1).comp pt_addAt)) hEr).of_eq
      fun _ ↦ by dsimp only [Function.comp_apply, secantArg1],
    (ptPairMk (ptPairMk hinp ((ptPairMk (ptPairMk hc hr) hm2).comp pt_addAt)) hEr).of_eq
      fun _ ↦ by dsimp only [Function.comp_apply, secantArg2]⟩
private def secantUpdateOf (p : (SecantIn × SecantState) × ℤ) (h2Int : ℤ) : SecantState :=
  secantSearchUpdate p.1.1.2 p.1.2 p.2 h2Int
private lemma pt_secantSearchUpdate :
    PT (encPair (encPair (encPair encSecantIn encSecantState) encInt) encInt) encSecantState
      (fun p ↦ secantUpdateOf p.1 p.2) := by
  let eMid := encPair (encPair encSecantIn encSecantState) encInt
  have hp0 := (ptPairFst eMid encInt).comp (ptPairFst (encPair encSecantIn encSecantState) encInt)
  have hh1 := (ptPairFst eMid encInt).comp (ptPairSnd (encPair encSecantIn encSecantState) encInt)
  have hst := hp0.comp (ptPairSnd encSecantIn encSecantState)
  have hKbs := ptUnaryAdd ((hp0.comp (ptPairFst _ encSecantState)).comp (ptPairSnd _ encUnary))
    (pconst 6)
  have hst1 := hst.comp (ptPairFst (encPair encUnary convexEncNat) (encPair encInt encInt))
  have hst2 := hst.comp (ptPairSnd (encPair encUnary convexEncNat) (encPair encInt encInt))
  have hj := hst1.comp (ptPairFst encUnary convexEncNat); have ha := hst1.comp (ptPairSnd encUnary
    convexEncNat)
  have hsL := hst2.comp (ptPairFst encInt encInt); have hsR := hst2.comp (ptPairSnd encInt encInt)
  have hqStep := (ptUnarySub (ptUnarySub hKbs (pconst 1)) hj).comp ptPow4Nat
  have hshift := ptUnarySub (ptUnaryMul (pconst 2) (ptUnarySub hKbs hj)) (pconst 1)
  have hsRound := (ptRatDivInt (ptIntSub (ptPairSnd eMid encInt) hh1)
    (hshift.comp ptIntTwoPow)).comp ptRatFloor
  have hsClamped := ptIntMax hsL (ptIntMin hsR hsRound); have hj1 := ptUnaryAdd hj (pconst 1)
  exact (pite (ofEnc (ptIntLe (ptIntSub hsClamped hsL) (ptIntSub hsR hsClamped)) fun _ ↦ rfl)
    (ptPairMk (ptPairMk hj1 ha) (ptPairMk hsL hsClamped))
    (ptPairMk (ptPairMk hj1 (ptBinAdd ha (ptBinMul (pconst 3) hqStep)))
      (ptPairMk hsClamped hsR))).of_eq fun _ ↦ rfl
private lemma isOraclePPTOn_secantSearchStepComp :
    IsOraclePPTOn (encPair encSecantIn encSecantState) encSecantState
      (fun q ↦ secantSearchStepComp q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) :=
  (isOraclePPTOn_approxSupComp.preprocess pt_secantArgs.1).bind_with
    ((isOraclePPTOn_approxSupComp.preprocess ((ptPairFst (encPair encSecantIn encSecantState)
      encInt).comp pt_secantArgs.2)).map_with pt_secantSearchUpdate)
private lemma isOraclePPTOn_secantSearchComp_and_support :
    IsOraclePPTOn encSecantIn (encPair convexEncNat encInt)
      (fun a ↦ secantSearchComp a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) ∧
    ∀ a : SecantIn, ∀ res ∈ (secantSearchComp a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2).support,
      res.1 < 4 ^ (a.2 + 6) ∧ res.2.natAbs ≤ 2 ^ (a.2 + 5) := by
  have hg := ptPairSnd (encPair (encPair encCenteredWmemInput (encList convexEncRat))
    (encPair encUnary encUnary)) encUnary
  have hcount : PT encSecantIn encUnary (fun a : SecantIn ↦ a.2 + 6) := ptUnaryAdd hg (pconst 6)
  have hS := (ptUnaryAdd hg (pconst 5)).comp ptIntTwoPow
  have hinit : PT encSecantIn encSecantState
      (fun a : SecantIn ↦ (((0, 0), (-((2 : ℤ) ^ (a.2 + 5)), (2 : ℤ) ^ (a.2 + 5))) :
        SecantState)) :=
    (ptPairMk (ptPairMk (pconst 0) (pconst 0)) (ptPairMk (hS.comp ptIntNeg) hS)).of_eq fun _ ↦ rfl
  have hloop := IsOraclePPTOn.iterateWith_spec
    (input := encSecantIn) (stateEncoding := encSecantState)
    (step := fun a st ↦ secantSearchStepComp a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2 st)
    hcount hinit isOraclePPTOn_secantSearchStepComp
    (invariant := fun a i st ↦
      st.1.1 = i ∧ st.1.2 + 4 ^ (a.2 + 6 - i) ≤ 4 ^ (a.2 + 6) ∧
        -((2 : ℤ) ^ (a.2 + 5)) ≤ st.2.1 ∧ st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ (2 : ℤ) ^ (a.2 + 5))
    (hbase := fun a ↦ ⟨rfl, by simp, le_rfl, (by
      have : (0 : ℤ) ≤ (2 : ℤ) ^ (a.2 + 5) := by positivity
      dsimp only; omega), le_rfl⟩)
    (hpreserve := fun a i st hi ⟨h1, ha, hL, hLR, hR⟩ next hnext ↦ by
      simp only [secantSearchStepComp, WordQueryComp.mem_support_bind,
        WordQueryComp.mem_support_map] at hnext
      obtain ⟨h1Int, _, h2Int, _, rfl⟩ := hnext; dsimp only [secantSearchUpdate]; rw [h1]
      set qStep := 4 ^ (a.2 + 6 - 1 - i)
      have hq4 : 4 ^ (a.2 + 6 - i) = 4 * qStep := by
        rw [show a.2 + 6 - i = (a.2 + 6 - 1 - i) + 1 by omega, pow_succ, mul_comm]
      have hqNext : 4 ^ (a.2 + 6 - (i + 1)) = qStep := by congr 1; omega
      set sRound := (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ (2 * (a.2 + 6 - i) - 1))).floor
      set sClamped := max st.2.1 (min st.2.2 sRound)
      have hcl_lo : st.2.1 ≤ sClamped := le_max_left _ _
      have hcl_hi : sClamped ≤ st.2.2 := max_le hLR (min_le_left _ _)
      split_ifs
      · exact ⟨rfl, by dsimp only; rw [hqNext]; rw [hq4] at ha; omega, hL, hcl_lo, hcl_hi.trans hR⟩
      · exact ⟨rfl, by dsimp only; rw [hqNext]; rw [hq4] at ha; omega, hL.trans hcl_lo, hcl_hi, hR⟩)
    (sizePoly := Polynomial.C 12 * Polynomial.X + Polynomial.C 90)
    (hbound := fun a i st hi ⟨h1, ha, hL, hLR, hR⟩ ↦ by
      have ha_sz : st.1.2.size ≤ 2 * (a.2 + 6) + 1 := nat_size_le_of_le_two_pow
        ((Nat.le_add_right _ _).trans
          ((show 4 ^ (a.2 + 6) = 2 ^ (2 * (a.2 + 6)) by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]) ▸ ha))
      have hL_sz : st.2.1.natAbs.size ≤ a.2 + 6 :=
        nat_size_le_of_le_two_pow (by zify; rw [abs_le]; exact ⟨hL, hLR.trans hR⟩)
      have hR_sz : st.2.2.natAbs.size ≤ a.2 + 6 :=
        nat_size_le_of_le_two_pow (by zify; rw [abs_le]; exact ⟨hL.trans hLR, hR⟩)
      have hgL : a.2 ≤ (encSecantIn a).length := by
        have hle := length_le_encPair_right
          (encPair (encPair encCenteredWmemInput (encList convexEncRat)) (encPair encUnary
            encUnary))
          encUnary a
        dsimp only [encSecantIn]; simpa only [encUnary_apply, List.length_replicate] using hle
      have hLlen := length_encInt_le st.2.1; have hRlen := length_encInt_le st.2.2
      dsimp only [encSecantState]
      simp only [length_encPair, encUnary_apply, List.length_replicate, length_encNat, h1,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega)
  refine ⟨hloop.1.map ((ptPairMk ((ptPairFst _ _).comp (ptPairSnd encUnary convexEncNat))
      ((ptPairSnd _ _).comp (ptPairFst encInt encInt))).of_eq fun _ ↦ rfl), fun a res hres ↦ ?_⟩
  rw [secantSearchComp, WordQueryComp.mem_support_map] at hres
  obtain ⟨fin, hfin, rfl⟩ := hres; obtain ⟨_, ha, hL, hLR, hR⟩ := hloop.2 a fin hfin
  rw [Nat.sub_self, pow_zero] at ha
  exact ⟨by omega, by zify; rw [abs_le]; exact ⟨hL, hLR.trans hR⟩⟩

/-! ### Stage 3 Oracle Program: Coordinate-by-Coordinate Inexact LMO (`coordLmoComp`) -/
private abbrev CoordLmoIn : Type := (CenteredWmemInput × List ℚ) × ℕ
private abbrev encCoordLmoIn : CoordLmoIn ↪ List Bool :=
  encPair (encPair encCenteredWmemInput (encList convexEncRat)) encUnary
private abbrev encCoordLmoState : CoordLmoState ↪ List Bool :=
  encPair (encPair encUnary (encList convexEncRat)) (encList encInt)
/-- One oracle step of coordinate-by-coordinate LMO. -/
@[expose] def coordLmoStepComp (inp : CenteredWmemInput) (g : ℕ) (st : CoordLmoState) :
    WordQueryComp Unit CoordLmoState :=
  let r := st.1.1; let cCur := st.1.2; let P_r := coordExp g r; let K_bs := g + 6
  (secantSearchComp inp cCur r P_r g).map fun res ↦
    ((r + 1, addAt cCur r (Rat.divInt ((2 * res.1 + 1 : ℕ) : ℤ) ((2 : ℤ) ^ (P_r + 2 * K_bs + 1)))),
      res.2 :: st.2)
/-- Oracle program computing `coordLmoLoop` against a `WVAL` language oracle. -/
@[expose] def coordLmoComp (inp : CenteredWmemInput) (c : List ℚ) (g : ℕ) :
    WordQueryComp Unit (List ℤ) :=
  (WordQueryComp.iterate c.length (coordLmoStepComp inp g) ((0, c), [])).map
    fun st : CoordLmoState ↦ st.2.reverse
@[simp] theorem interpret_id_coordLmoComp (A : Set (List Bool))
    (inp : CenteredWmemInput) (c : List ℚ) (g : ℕ) :
    WordQueryComp.interpret (convexLanguageOracle A) (coordLmoComp inp c g) =
      coordLmoLoop (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _)) inp c g := by
  rw [coordLmoLoop_eq_iterate]; dsimp only [coordLmoComp]
  have hstep : ∀ st : CoordLmoState, WordQueryComp.interpret (convexLanguageOracle A)
      (coordLmoStepComp inp g st) =
      coordLmoStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _)) inp g st :=
    fun st ↦ by
      rw [coordLmoStep_eq_cons]; dsimp only [coordLmoStepComp]
      rw [WordQueryComp.interpret_map, interpret_id_secantSearchComp]
  rw [WordQueryComp.interpret_map]
  exact congrArg (fun st : CoordLmoState ↦ st.2.reverse) (interpret_id_iterate_eq A _ _ hstep _ _)
private def coordLmoUpdateOf (q : CoordLmoIn × CoordLmoState) (res : ℕ × ℤ) : CoordLmoState :=
  let r := q.2.1.1; let P_r := coordExp q.1.2 r; let K_bs := q.1.2 + 6
  ((r + 1, addAt q.2.1.2 r (Rat.divInt ((2 * res.1 + 1 : ℕ) : ℤ) ((2 : ℤ) ^ (P_r + 2 * K_bs + 1)))),
    res.2 :: q.2.2)
private lemma isOraclePPTOn_coordLmoStepComp :
    IsOraclePPTOn (encPair encCoordLmoIn encCoordLmoState) encCoordLmoState
      (fun q ↦ coordLmoStepComp q.1.1.1 q.1.2 q.2) := by
  have hpa := ptPairFst encCoordLmoIn encCoordLmoState
  have hst := ptPairSnd encCoordLmoIn encCoordLmoState
  have hinp := (hpa.comp (ptPairFst _ encUnary)).comp (ptPairFst encCenteredWmemInput _)
  have hg := hpa.comp (ptPairSnd _ encUnary)
  have hst1 := hst.comp (ptPairFst (encPair encUnary (encList convexEncRat)) (encList encInt))
  have hr := hst1.comp (ptPairFst encUnary (encList convexEncRat))
  have hcCur := hst1.comp (ptPairSnd encUnary (encList convexEncRat))
  have hPr := (ptPairMk hg hr).comp pt_coordExp
  have harg : PT (encPair encCoordLmoIn encCoordLmoState) encSecantIn
      (fun q ↦ (((q.1.1.1, q.2.1.2), (q.2.1.1, coordExp q.1.2 q.2.1.1)), q.1.2)) :=
    (ptPairMk (ptPairMk (ptPairMk hinp hcCur) (ptPairMk hr hPr)) hg).of_eq fun _ ↦ rfl
  have hpost : PT (encPair (encPair encCoordLmoIn encCoordLmoState) (encPair convexEncNat encInt))
      encCoordLmoState (fun p ↦ coordLmoUpdateOf p.1 p.2) := by
    have hp0 := ptPairFst (encPair encCoordLmoIn encCoordLmoState) (encPair convexEncNat encInt)
    have hres := ptPairSnd (encPair encCoordLmoIn encCoordLmoState) (encPair convexEncNat encInt)
    have hg' := hp0.comp hg; have hr' := hp0.comp hr; have hcCur' := hp0.comp hcCur
    have hsRev' := (hp0.comp hst).comp (ptPairSnd _ (encList encInt)); have hPr' := hp0.comp hPr
    have hexp := ptUnaryAdd (ptUnaryAdd hPr' (ptUnaryMul (pconst 2) (ptUnaryAdd hg' (pconst 6))))
      (pconst 1)
    have hnum := (ptBinAdd (ptBinMul (pconst 2) (hres.comp (ptPairFst convexEncNat encInt)))
      (pconst 1)).comp ptIntNatCast
    exact (ptPairMk (ptPairMk (ptUnaryAdd hr' (pconst 1))
      ((ptPairMk (ptPairMk hcCur' hr') (ptRatDivInt hnum (hexp.comp ptIntTwoPow))).comp pt_addAt))
      ((ptPairMk (hres.comp (ptPairSnd convexEncNat encInt)) hsRev').comp (ptListCons
        encInt))).of_eq
      fun _ ↦ by dsimp only [Function.comp_apply, coordLmoUpdateOf]
  exact (isOraclePPTOn_secantSearchComp_and_support.1.preprocess harg).map_with hpost
private lemma isOraclePPTOn_coordLmoComp_and_support :
    IsOraclePPTOn encCoordLmoIn (encList encInt)
      (fun a ↦ coordLmoComp a.1.1 a.1.2 a.2) ∧
    ∀ a : CoordLmoIn, ∀ sInt ∈ (coordLmoComp a.1.1 a.1.2 a.2).support,
      sInt.length = a.1.2.length ∧ ∀ z ∈ sInt, z.natAbs ≤ 2 ^ (a.2 + 5) := by
  have hc := (ptPairFst _ encUnary).comp (ptPairSnd encCenteredWmemInput (encList convexEncRat))
  have hcount : PT encCoordLmoIn encUnary (fun a : CoordLmoIn ↦ a.1.2.length) :=
    (hc.comp (ptListLength convexEncRat)).of_eq fun _ ↦ rfl
  have hinit : PT encCoordLmoIn encCoordLmoState (fun a : CoordLmoIn ↦ ((0, a.1.2), [])) :=
    (ptPairMk (ptPairMk (pconst 0) hc) (pconst [])).of_eq fun _ ↦ rfl
  let coordRatCap (a : CoordLmoIn) : ℕ :=
    3 * (encList convexEncRat a.1.2).length + 3 * coordExp a.2 a.1.2.length + 18 * (a.2 + 6) + 40
  have hloop := IsOraclePPTOn.iterateWith_spec
    (input := encCoordLmoIn) (stateEncoding := encCoordLmoState)
    (step := fun a st ↦ coordLmoStepComp a.1.1 a.2 st)
    hcount hinit isOraclePPTOn_coordLmoStepComp
    (invariant := fun a i st ↦
      st.1.1 = i ∧ st.1.2.length = a.1.2.length ∧ st.2.length = i ∧
        (∀ z ∈ st.2, z.natAbs ≤ 2 ^ (a.2 + 5)) ∧
        (∀ k (hk : k < st.1.2.length),
          if k < i then (convexEncRat (st.1.2[k]'hk)).length ≤ coordRatCap a
          else st.1.2[k]'hk = a.1.2.getD k 0))
    (hbase := fun a ↦ ⟨rfl, rfl, rfl, (fun _ h ↦ nomatch h), fun k hk ↦ (by
      simp only [Nat.not_lt_zero, ↓reduceIte, List.getD_eq_getElem _ _ hk])⟩)
    (hpreserve := fun a i st hi ⟨h1, hlen, hsLen, hsAbs, hcoords⟩ next hnext ↦ by
      simp only [coordLmoStepComp, WordQueryComp.mem_support_map] at hnext
      obtain ⟨res, hres, rfl⟩ := hnext; rw [h1] at hres ⊢
      have hres_bd := isOraclePPTOn_secantSearchComp_and_support.2
        (((a.1.1, st.1.2), (i, coordExp a.2 i)), a.2) res hres
      set K_bs := a.2 + 6
      set t_r : ℚ := Rat.divInt ((2 * res.1 + 1 : ℕ) : ℤ)
        ((2 : ℤ) ^ (coordExp a.2 i + 2 * K_bs + 1))
      refine ⟨rfl, by rw [length_addAt, hlen], by simp [hsLen], fun z hz ↦ ?_, fun k hk ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact hres_bd.2
        · exact hsAbs z hmem
      · have hk_old : k < st.1.2.length := by simpa [length_addAt] using hk
        have hget : (addAt st.1.2 i t_r)[k]'hk =
            if k = i then st.1.2[k]'hk_old + t_r else st.1.2[k]'hk_old := by
          have := getD_addAt hk_old (r := i) t_r
          rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk_old] at this
        rw [hget]; by_cases hki : k = i
        · subst hki; simp only [Nat.lt_succ_self, ↓reduceIte]
          rw [show st.1.2[k]'hk_old = a.1.2.getD k 0 by simpa using hcoords k hk_old]
          have hq_len := length_encList_elem_le convexEncRat a.1.2 (x := a.1.2.getD k 0) (by
            rw [List.getD_eq_getElem _ _ (hlen ▸ hk_old)]; exact List.getElem_mem _)
          have hnum_sz := nat_size_le_of_le_two_pow (by
            have h4 : 4 ^ K_bs = 2 ^ (2 * K_bs) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            have := hres_bd.1; rw [h4] at this; rw [pow_succ]; omega :
            2 * res.1 + 1 ≤ 2 ^ (2 * K_bs + 1))
          have hden_sz : ((2 : ℤ) ^ (coordExp a.2 k + 2 * K_bs + 1)).natAbs.size ≤
              coordExp a.2 a.1.2.length + 2 * K_bs + 2 := by
            rw [Int.natAbs_pow]; refine nat_size_le_of_le_two_pow ?_
            have := coordExp_mono (g₁ := a.2) le_rfl (by omega : k ≤ a.1.2.length)
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have hdiv := length_encRat_divInt_le ((2 * res.1 + 1 : ℕ) : ℤ)
            ((2 : ℤ) ^ (coordExp a.2 k + 2 * K_bs + 1))
          rw [Int.natAbs_natCast] at hdiv
          have hadd := length_encRat_add_le (a.1.2.getD k 0) t_r
          dsimp only [coordRatCap, t_r, K_bs] at hden_sz hdiv hadd ⊢; omega
        · simp only [hki, ↓reduceIte]; have hiff : k < i + 1 ↔ k < i := by omega
          by_cases hlt : k < i
          · simpa [hiff.mpr hlt, hlt] using hcoords k hk_old
          · simpa [mt hiff.mp hlt, hlt] using hcoords k hk_old)
    (sizePoly := Polynomial.C 1000 * (Polynomial.X + 1) ^ 3)
    (hbound := fun a i st hi ⟨h1, hlen, hsLen, hsAbs, hcoords⟩ ↦ by
      set L := (encCoordLmoIn a).length
      have hcL : (encList convexEncRat a.1.2).length ≤ L :=
        (length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _)
      have hmL : a.1.2.length ≤ L := (length_le_encList convexEncRat a.1.2).trans hcL
      have hgL : a.2 ≤ L := by
        have hle := length_le_encPair_right (encPair encCenteredWmemInput (encList convexEncRat))
          encUnary a
        dsimp only [L, encCoordLmoIn]; simpa only [encUnary_apply, List.length_replicate] using hle
      have hcoord_all : ∀ q ∈ st.1.2, (convexEncRat q).length ≤ coordRatCap a := fun q hq ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq; have hc' := hcoords k hk
        by_cases hlt : k < i
        · simpa [hlt] using hc'
        · simp only [hlt, ↓reduceIte] at hc'; rw [hc', List.getD_eq_getElem _ _ (hlen ▸ hk)]
          have := length_encList_elem_le convexEncRat a.1.2 (List.getElem_mem (hlen ▸ hk))
          dsimp only [coordRatCap]; omega
      have hlistRat : (encList convexEncRat st.1.2).length ≤ a.1.2.length * (2 * coordRatCap a + 3)
        + 1 :=
        by have := length_encList_le convexEncRat st.1.2 hcoord_all; rwa [hlen] at this
      have hlistInt : (encList encInt st.2).length ≤ a.1.2.length * (2 * (a.2 + 7) + 3) + 1 :=
        (length_encList_le encInt st.2 (b := a.2 + 7) fun z hz ↦ by
          have := length_encInt_le z; have := nat_size_le_of_le_two_pow (hsAbs z hz); omega).trans
          (by nlinarith)
      have hcoordExp_le : coordExp a.2 a.1.2.length ≤ L + 2 + L * (3 * L + 16) := by
        rw [coordExp_eq_formula]
        have := Nat.mul_le_mul hmL (by omega : 3 * a.2 + 16 ≤ 3 * L + 16); omega
      have hcap_le : coordRatCap a ≤ 9 * L * L + 72 * L + 160 := by
        dsimp only [coordRatCap]; nlinarith
      have hlistRat_L : (encList convexEncRat st.1.2).length ≤
          L * (2 * (9 * L * L + 72 * L + 160) + 3) + 1 :=
        hlistRat.trans (Nat.add_le_add_right (Nat.mul_le_mul hmL (by omega)) 1)
      have hlistInt_L : (encList encInt st.2).length ≤ L * (2 * (L + 7) + 3) + 1 :=
        hlistInt.trans (Nat.add_le_add_right (Nat.mul_le_mul hmL (by omega)) 1)
      dsimp only [encCoordLmoState]
      simp only [length_encPair, encUnary_apply, List.length_replicate, h1, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]; nlinarith)
  refine ⟨hloop.1.map (((ptPairSnd (encPair encUnary (encList convexEncRat)) (encList encInt)).comp
      (ptListReverse encInt 0)).of_eq fun _ ↦ rfl), fun a sInt hs ↦ ?_⟩
  rw [coordLmoComp, WordQueryComp.mem_support_map] at hs
  obtain ⟨fin, hfin, rfl⟩ := hs; obtain ⟨_, _, hsLen, hsAbs, _⟩ := hloop.2 a fin hfin
  exact ⟨by rw [List.length_reverse, hsLen], fun z hz ↦ hsAbs z (List.mem_reverse.mp hz)⟩

/-! ### Stage 4 Oracle Program: Inexact Frank–Wolfe Weak Membership (`centeredWmemPolyPrecComp`) -/
private abbrev FwIn : Type := (CenteredWmemInput × List ℚ) × (ℕ × ℕ)
private abbrev encFwIn : FwIn ↪ List Bool :=
  encPair (encPair encCenteredWmemInput (encList convexEncRat)) (encPair encUnary encUnary)
private abbrev encFwState : ℕ × List ℤ ↪ List Bool := encPair encUnary (encList encInt)
/-- One oracle step of inexact Frank–Wolfe. -/
@[expose] def frankWolfeStepComp (inp : CenteredWmemInput) (y1 : List ℚ) (g : ℕ)
    (st : ℕ × List ℤ) : WordQueryComp Unit (ℕ × List ℤ) :=
  (coordLmoComp inp ((y1.zip (fwIterateList g st.1 st.2)).map fun p ↦ p.1 - p.2) g).map
    fun sInt ↦ (st.1 + 1, (st.2.zip sInt).map fun p ↦ p.1 + ((st.1 + 1 : ℕ) : ℤ) * p.2)
/-- Oracle program executing `T` iterations of inexact Frank–Wolfe. -/
@[expose] def frankWolfeComp (inp : CenteredWmemInput) (y1 : List ℚ) (g T : ℕ) :
    WordQueryComp Unit (ℕ × List ℤ) :=
  WordQueryComp.iterate T (frankWolfeStepComp inp y1 g) (0, List.replicate inp.center.length 0)
/-- Full polynomial-precision oracle program deciding centered weak membership (`WMEM`) from a
weak-validity (`WVAL`) language oracle given `(inp, invRelTol)`. -/
@[expose] def centeredWmemPolyPrecComp (p : CenteredWmemInput × ℕ) : WordQueryComp Unit Bool :=
  let inp := p.1; let invRelTol := p.2
  if inp.center.isEmpty then .pure true
  else
    let D := if decide (invRelTol = 0) then 1 else invRelTol
    let g := fwPrecExp inp.center.length D; let T := fwSteps D; let y1 := normalizedPoint inp
    (frankWolfeComp inp y1 g T).map fun fin : ℕ × List ℤ ↦
      let diff := ((fwIterateList g T fin.2).zip y1).map fun q ↦ q.1 - q.2
      decide (sumRatList (diff.map fun q ↦ q * q) ≤ (inp.tol / inp.R) * (inp.tol / inp.R) / 2)
@[simp] theorem centeredWmemPolyPrecComp_empty (inp : CenteredWmemInput) (invRelTol : ℕ)
    (h : inp.center.isEmpty = true) : centeredWmemPolyPrecComp (inp, invRelTol) = .pure true := by
  simp [centeredWmemPolyPrecComp, h]
@[simp] theorem interpret_id_centeredWmemPolyPrecComp (A : Set (List Bool))
    (inp : CenteredWmemInput) (invRelTol : ℕ) :
    WordQueryComp.interpret (convexLanguageOracle A) (centeredWmemPolyPrecComp (inp, invRelTol)) =
      frankWolfeWmem (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
        inp invRelTol := by
  by_cases hemp : inp.center.isEmpty = true
  · rw [centeredWmemPolyPrecComp_empty _ _ hemp, frankWolfeWmem_empty _ _ _ hemp]; rfl
  · have hemp_f : inp.center.isEmpty = false := Bool.eq_false_iff.mpr hemp
    rw [frankWolfeWmem_nonempty _ _ _ hemp_f]; dsimp only [centeredWmemPolyPrecComp]
    simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
    set D := if decide (invRelTol = 0) then 1 else invRelTol
    set g := fwPrecExp inp.center.length D; set T := fwSteps D; set y1 := normalizedPoint inp
    have hstep : ∀ st : ℕ × List ℤ, WordQueryComp.interpret (convexLanguageOracle A)
        (frankWolfeStepComp inp y1 g st) =
        frankWolfeStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
          inp y1 g st := fun st ↦ by
      rw [frankWolfeStep_eq_pair]; dsimp only [frankWolfeStepComp]
      rw [WordQueryComp.interpret_map, interpret_id_coordLmoComp]
    rw [WordQueryComp.interpret_map]
    have hiter : WordQueryComp.interpret (convexLanguageOracle A) (frankWolfeComp inp y1 g T) =
        (frankWolfeStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
          inp y1 g)^[T] (0, List.replicate inp.center.length 0) :=
      interpret_id_iterate_eq A _ _ hstep T _
    simp only [hiter]
private def frankWolfeUpdateOf (q : FwIn × (ℕ × List ℤ)) (sInt : List ℤ) : ℕ × List ℤ :=
  (q.2.1 + 1, (q.2.2.zip sInt).map fun r ↦ r.1 + ((q.2.1 + 1 : ℕ) : ℤ) * r.2)
private def frankWolfeArgOf (q : FwIn × (ℕ × List ℤ)) : CoordLmoIn :=
  ((q.1.1.1, (q.1.1.2.zip (fwIterateList q.1.2.1 q.2.1 q.2.2)).map fun p ↦ p.1 - p.2), q.1.2.1)
private lemma isOraclePPTOn_frankWolfeStepComp :
    IsOraclePPTOn (encPair encFwIn encFwState) encFwState
      (fun q ↦ frankWolfeStepComp q.1.1.1 q.1.1.2 q.1.2.1 q.2) := by
  have hpa := ptPairFst encFwIn encFwState; have hst := ptPairSnd encFwIn encFwState
  have hpa1 := hpa.comp (ptPairFst _ (encPair encUnary encUnary))
  have hinp := hpa1.comp (ptPairFst encCenteredWmemInput (encList convexEncRat))
  have hy1 := hpa1.comp (ptPairSnd encCenteredWmemInput (encList convexEncRat))
  have hg := (hpa.comp (ptPairSnd _ (encPair encUnary encUnary))).comp (ptPairFst encUnary encUnary)
  have ht := hst.comp (ptPairFst encUnary (encList encInt))
  have hS := hst.comp (ptPairSnd encUnary (encList encInt))
  have hsubMap : PT (encList (encPair convexEncRat convexEncRat)) (encList convexEncRat)
      (fun l : List (ℚ × ℚ) ↦ l.map fun p ↦ p.1 - p.2) :=
    ptListMap (0, 0) (computableInPolyTime_id _)
      (ptRatSub (psnd.comp (ptPairFst convexEncRat convexEncRat)) (psnd.comp (ptPairSnd
        convexEncRat convexEncRat)))
  have hcList := ((ptPairMk hy1 ((ptPairMk (ptPairMk hg ht) hS).comp pt_fwIterateList)).comp
    (ptListZip convexEncRat convexEncRat 0 0)).comp hsubMap
  have harg : PT (encPair encFwIn encFwState) encCoordLmoIn frankWolfeArgOf :=
    (ptPairMk (ptPairMk hinp hcList) hg).of_eq fun _ ↦ rfl
  have hpost : PT (encPair (encPair encFwIn encFwState) (encList encInt)) encFwState
      (fun p ↦ frankWolfeUpdateOf p.1 p.2) := by
    have hp0 := ptPairFst (encPair encFwIn encFwState) (encList encInt)
    have ht1 := ptUnaryAdd (hp0.comp ht) (pconst 1)
    have hzip := (ptPairMk (hp0.comp hS) (ptPairSnd _ (encList encInt))).comp
      (ptListZip encInt encInt 0 0)
    have hSnext := ptListMap (0, 0) hzip
      (ptIntAdd (psnd.comp (ptPairFst encInt encInt))
        (ptIntMul ((pfst.comp ht1).comp ptIntUnaryCast) (psnd.comp (ptPairSnd encInt encInt))))
    exact (ptPairMk ht1 hSnext).of_eq fun _ ↦ rfl
  exact (isOraclePPTOn_coordLmoComp_and_support.1.preprocess harg).map_with hpost
private lemma isOraclePPTOn_frankWolfeComp :
    IsOraclePPTOn encFwIn encFwState (fun a ↦ frankWolfeComp a.1.1 a.1.2 a.2.1 a.2.2) := by
  have ha1 := ptPairFst (encPair encCenteredWmemInput (encList convexEncRat)) (encPair encUnary
    encUnary)
  have ha2 := ptPairSnd (encPair encCenteredWmemInput (encList convexEncRat)) (encPair encUnary
    encUnary)
  have hcount : PT encFwIn encUnary (fun a : FwIn ↦ a.2.2) :=
    (ha2.comp (ptPairSnd encUnary encUnary)).of_eq fun _ ↦ rfl
  have hm := ((ha1.comp (ptPairFst encCenteredWmemInput (encList convexEncRat))).comp
    encCenteredWmemInput_center_polyTime).comp (ptListLength convexEncRat)
  have hinit : PT encFwIn encFwState
      (fun a : FwIn ↦ (0, List.replicate a.1.1.center.length (0 : ℤ))) :=
    (ptPairMk (pconst 0) (ptListReplicate hm (pconst (0 : ℤ)))).of_eq fun _ ↦ rfl
  exact (IsOraclePPTOn.iterateWith_spec
    (input := encFwIn) (stateEncoding := encFwState)
    (step := fun a st ↦ frankWolfeStepComp a.1.1 a.1.2 a.2.1 st)
    hcount hinit isOraclePPTOn_frankWolfeStepComp
    (invariant := fun a i st ↦
      st.1 = i ∧ st.2.length ≤ a.1.1.center.length ∧
        ∀ z ∈ st.2, z.natAbs ≤ i * (i + 1) * 2 ^ (a.2.1 + 4))
    (hbase := fun a ↦ ⟨rfl, by simp, fun z hz ↦ by simp [List.eq_of_mem_replicate hz]⟩)
    (hpreserve := fun a i st hi ⟨h1, hlen, habs⟩ next hnext ↦ by
      simp only [frankWolfeStepComp, WordQueryComp.mem_support_map] at hnext
      obtain ⟨sInt, hsInt, rfl⟩ := hnext; rw [h1] at hsInt ⊢
      let cList := (a.1.2.zip (fwIterateList a.2.1 i st.2)).map fun p ↦ p.1 - p.2
      have hs_bd := (isOraclePPTOn_coordLmoComp_and_support.2 ((a.1.1, cList), a.2.1) sInt hsInt).2
      refine ⟨rfl, by simp; omega, fun z hz ↦ ?_⟩
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hz
      have hu := habs u (List.of_mem_zip huv).1; have hv := hs_bd v (List.of_mem_zip huv).2
      have htri : (u + ((i + 1 : ℕ) : ℤ) * v).natAbs ≤ u.natAbs + (i + 1) * v.natAbs :=
        (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul, Int.natAbs_natCast])
      have hmul_v : (i + 1) * v.natAbs ≤ (i + 1) * (2 * 2 ^ (a.2.1 + 4)) :=
        Nat.mul_le_mul_left _ ((show 2 ^ (a.2.1 + 5) = 2 * 2 ^ (a.2.1 + 4) by
          rw [pow_succ, mul_comm]) ▸ hv)
      have hsum_eq : i * (i + 1) * 2 ^ (a.2.1 + 4) + (i + 1) * (2 * 2 ^ (a.2.1 + 4)) =
          (i + 1) * (i + 2) * 2 ^ (a.2.1 + 4) := by ring
      exact htri.trans ((Nat.add_le_add hu hmul_v).trans hsum_eq.le))
    (sizePoly := Polynomial.C 30 * (Polynomial.X + 1) ^ 2)
    (hbound := fun a i st hi ⟨h1, hlen, habs⟩ ↦ by
      set L := (encFwIn a).length
      have hmL : a.1.1.center.length ≤ L :=
        (length_le_encList convexEncRat a.1.1.center).trans
          ((encCenteredWmemInput_center_length_le a.1.1).trans
            ((length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)))
      have hgL : a.2.1 ≤ L := by
        have hle := (length_le_encPair_left encUnary encUnary a.2).trans
          (length_le_encPair_right (encPair encCenteredWmemInput (encList convexEncRat))
            (encPair encUnary encUnary) a)
        dsimp only [L, encFwIn]; simpa only [encUnary_apply, List.length_replicate] using hle
      have hTL : a.2.2 ≤ L := by
        have hle := (length_le_encPair_right encUnary encUnary a.2).trans
          (length_le_encPair_right (encPair encCenteredWmemInput (encList convexEncRat))
            (encPair encUnary encUnary) a)
        dsimp only [L, encFwIn]; simpa only [encUnary_apply, List.length_replicate] using hle
      have hlist := length_encList_le encInt st.2 (b := 2 * a.2.2 + a.2.1 + 8) fun z hz ↦ by
        have hsz1 := size_mul_le_add (i * (i + 1)) (2 ^ (a.2.1 + 4))
        have hsz2 := size_mul_le_add i (i + 1); have hsz3 := nat_size_le_self i
        have hsz4 := nat_size_le_self (i + 1)
        have hsz5 : (2 ^ (a.2.1 + 4)).size ≤ a.2.1 + 5 := nat_size_le_of_le_two_pow le_rfl
        have hsz_z := Nat.size_le_size (habs z hz); have hlen_z := length_encInt_le z; omega
      dsimp only [encFwState]
      simp only [length_encPair, encUnary_apply, List.length_replicate, h1, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      have hmul : st.2.length * (2 * (2 * a.2.2 + a.2.1 + 8) + 3) ≤ L * (6 * L + 19) :=
        Nat.mul_le_mul (hlen.trans hmL) (by omega)
      nlinarith)).1

private def fwFinalDecide (p : CenteredWmemInput × ℕ) (fin : ℕ × List ℤ) : Bool :=
  let D := if decide (p.2 = 0) then 1 else p.2
  let xFin := fwIterateList (fwPrecExp p.1.center.length D) (fwSteps D) fin.2
  let diff := (xFin.zip (normalizedPoint p.1)).map fun r ↦ r.1 - r.2
  let normSq := sumRatList (diff.map fun r ↦ r * r)
  let δ1 := p.1.tol / p.1.R
  decide (normSq ≤ δ1 * δ1 / 2)

/-- **Unconditional polynomial-precision `WVAL` → `WMEM` reduction**: `centeredWmemPolyPrecComp`
is a certified strict oracle-PPT word-query program (`IsOraclePPTOn`) that returns a valid
weak-membership reply `ValidWmemReply K inp.point inp.tol` against every valid `WVAL` oracle
whenever `R / δ ≤ invRelTol`. -/
theorem centeredWmem_polyPrecision_oraclePPT :
    IsOraclePPTOn (encPair encCenteredWmemInput encUnary) encBool centeredWmemPolyPrecComp ∧
    ∀ (inp : CenteredWmemInput) (invRelTol : ℕ)
      (K : Set (EuclideanSpace ℝ (Fin inp.center.length))) (A : Set (List Bool)),
      inp.point.length = inp.center.length →
      0 < inp.tol →
      (inp.R : ℝ) / (inp.tol : ℝ) ≤ (invRelTol : ℝ) →
      IsWellBoundedCenteredBody K (ratListToEuclid inp.center.length inp.center)
        (inp.r : ℝ) (inp.R : ℝ) →
      IsWvalOracleFor inp.center.length K A →
      ValidWmemReply K inp.point inp.tol
        (WordQueryComp.interpret (convexLanguageOracle A)
          (centeredWmemPolyPrecComp (inp, invRelTol))) := by
  constructor
  · have hinp := ptPairFst encCenteredWmemInput encUnary
    have hinv := ptPairSnd encCenteredWmemInput encUnary
    have hcenter := hinp.comp encCenteredWmemInput_center_polyTime
    have hcond : PT (encPair encCenteredWmemInput encUnary) encBool
        (fun p : CenteredWmemInput × ℕ ↦ p.1.center.isEmpty) :=
      (hcenter.comp (ptListIsEmpty convexEncRat)).of_eq fun _ ↦ rfl
    have hD : PT (encPair encCenteredWmemInput encUnary) encUnary
        (fun p : CenteredWmemInput × ℕ ↦ if decide (p.2 = 0) then 1 else p.2) :=
      pite (ofEnc (ptUnaryEq hinv (pconst 0)) fun _ ↦ rfl) (pconst 1) hinv
    have hg := (ptPairMk (hcenter.comp (ptListLength convexEncRat)) hD).comp pt_fwPrecExp
    have hT := hD.comp pt_fwSteps; have hy1 := hinp.comp pt_normalizedPoint
    have hfwArg : PT (encPair encCenteredWmemInput encUnary) encFwIn
        (fun p ↦ let D := if decide (p.2 = 0) then 1 else p.2
          ((p.1, normalizedPoint p.1), (fwPrecExp p.1.center.length D, fwSteps D))) :=
      (ptPairMk (ptPairMk hinp hy1) (ptPairMk hg hT)).of_eq fun _ ↦ rfl
    have hpost : PT (encPair (encPair encCenteredWmemInput encUnary) encFwState) encBool
        (fun q ↦ fwFinalDecide q.1 q.2) := by
      have hp0 := ptPairFst (encPair encCenteredWmemInput encUnary) encFwState
      have hxFin := (ptPairMk (ptPairMk (hp0.comp hg) (hp0.comp hT))
        ((ptPairSnd _ encFwState).comp (ptPairSnd encUnary (encList encInt)))).comp pt_fwIterateList
      have hsubMap : PT (encList (encPair convexEncRat convexEncRat)) (encList convexEncRat)
          (fun l : List (ℚ × ℚ) ↦ l.map fun r ↦ r.1 - r.2) :=
        ptListMap (0, 0) (computableInPolyTime_id _)
          (ptRatSub (psnd.comp (ptPairFst convexEncRat convexEncRat)) (psnd.comp (ptPairSnd
            convexEncRat convexEncRat)))
      have hdiff := ((ptPairMk hxFin (hp0.comp hy1)).comp
        (ptListZip convexEncRat convexEncRat 0 0)).comp hsubMap
      have hnormSq := (hdiff.comp (ptListMap (0 : ℚ) (computableInPolyTime_id _)
        (ptRatMul psnd psnd))).comp pt_sumRatList
      have hδ1 := ptRatDiv ((hp0.comp hinp).comp encCenteredWmemInput_tol_polyTime)
        ((hp0.comp hinp).comp encCenteredWmemInput_R_polyTime)
      exact (ptRatLe hnormSq (ptRatDiv (ptRatMul hδ1 hδ1) (pconst (2 : ℚ)))).of_eq fun _ ↦ rfl
    exact IsOraclePPTOn.cond hcond (isOraclePPTOn_pure (pconst true))
      ((isOraclePPTOn_frankWolfeComp.preprocess hfwArg).map_with hpost)
  · intro inp invRelTol K A hlen htol hinv hbody hA
    rw [interpret_id_centeredWmemPolyPrecComp]
    exact frankWolfeWmem_valid hlen htol hinv hbody hA

/-- **Family-level polynomial-precision `WVAL` → `WMEM` reduction**: given any polynomial-time
construction `toInput : α → CenteredWmemInput` and unary polynomial-time bound
`invRelTol : α → ℕ` with `R / δ ≤ invRelTol`, there exists a single deterministic word-query
oracle program `prog : α → WordQueryComp Unit Bool` certified `IsOraclePPTOn encA encBool` that
returns a valid weak-membership reply against every valid `WVAL` oracle. -/
theorem exists_oraclePPT_centeredWmem_polyPrecision {α : Type} (encA : α ↪ List Bool)
    (toInput : α → CenteredWmemInput) (invRelTol : α → ℕ)
    (hto : MultiTapePolyTime toInput encA encCenteredWmemInput)
    (hinv : MultiTapePolyTime invRelTol encA encUnary) :
    ∃ prog : α → WordQueryComp Unit Bool,
      IsOraclePPTOn encA encBool prog ∧
      ∀ (x : α) (K : Set (EuclideanSpace ℝ (Fin (toInput x).center.length)))
        (A : Set (List Bool)),
        (toInput x).point.length = (toInput x).center.length →
        0 < (toInput x).tol →
        ((toInput x).R : ℝ) / ((toInput x).tol : ℝ) ≤ (invRelTol x : ℝ) →
        IsWellBoundedCenteredBody K
          (ratListToEuclid (toInput x).center.length (toInput x).center)
          ((toInput x).r : ℝ) ((toInput x).R : ℝ) →
        IsWvalOracleFor (toInput x).center.length K A →
        ValidWmemReply K (toInput x).point (toInput x).tol
          (WordQueryComp.interpret (convexLanguageOracle A) (prog x)) :=
  ⟨fun x ↦ centeredWmemPolyPrecComp (toInput x, invRelTol x),
    centeredWmem_polyPrecision_oraclePPT.1.preprocess (ptPairMk hto hinv),
    fun x K A hlen htol hinvR hbody hA ↦
      centeredWmem_polyPrecision_oraclePPT.2 (toInput x) (invRelTol x) K A
        hlen htol hinvR hbody hA⟩

end PaperLib.Complexity
