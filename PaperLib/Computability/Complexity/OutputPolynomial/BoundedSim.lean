module

public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.CookLevin.MicroMachine
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import all PaperLib.Computability.Complexity.CookLevin.MicroMachine

/-!
# Finite-Domain Dispatch and Bounded `FinTM2` Simulation

Develops a finite-domain polynomial-time dispatch combinator together with a full-output
uniform micro-machine compiler and polynomial-time bounded step simulator for arbitrary
`Turing.FinTM2` machines.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Finite-domain dispatch**: `Computability.computableInPolyTime_fintype_elim`,
  `Computability.computableInPolyTime_fintype_fun`.
- **Full-output micro-machine compilation & bounded simulation**:
  `Computability.iterate_microStep_eq_of_halted`, `Computability.FullMicroCompiled`,
  `Computability.FullMicroCompiled.initMicro`, `Computability.FullMicroCompiled.initMicro_def`,
  `Computability.FullMicroCompiled.initMicro_fst`,
  `Computability.FullMicroCompiled.initMicro_snd_fst`,
  `Computability.FullMicroCompiled.initMicro_snd_snd`,
  `Computability.FullMicroCompiled.halted_of_le`,
  `Computability.FullMicroCompiled.output_valid_of_halted`,
  `Computability.FullMicroCompiled.output_eq_of_halted`, `Computability.compileFinTM2Full`,
  `Computability.exists_polyTime_bounded_sim_finTM2`.

## References

* Caroline Brosse, Oscar Defrain, Kazuhiro Kurita, Vincent Limouzy, Takeaki Uno, et al., *On the
  hardness of inclusion-wise minimal separators enumeration*, arXiv:2308.15444 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Computability

open Turing StateTransition

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool} {i : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {L : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: L x) :=
  (hb.prodMk hL).comp computableInPolyTime_list_cons

private lemma ppost_reencode {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ} (hf : ComputableInPolyTime ea eb f)
    (heq : ∀ x, ec (g x) = eb (f x)) : ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by rw [heq a]; exact M.outputsFun a }⟩

private lemma list_sum_le_length_mul {l : List ℕ} {m : ℕ} (h : ∀ a ∈ l, a ≤ m) :
    l.sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)
    simp only [List.sum_cons, List.length_cons, Nat.add_one_mul]; omega

/-! ### Section 1: Finite-Domain Polynomial-Time Dispatch -/

/-- Finite-domain polynomial-time case dispatch: if `f (y, ·)` is computable in polynomial time
for every `y` in a finite type `F` (with fallback value `d : β`), then `f : F × α → β` is
computable in polynomial time under `encodeProdList encodeFiniteSymbolBits ea`. -/
theorem computableInPolyTime_fintype_elim {F α β αΓ βΓ : Type}
    [Finite F] [Finite αΓ] [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : F × α → β} (d : β) (hf : ∀ y : F, ComputableInPolyTime ea eb (fun x ↦ f (y, x))) :
    ComputableInPolyTime (encodeProdList encodeFiniteSymbolBits ea) eb f := by
  classical
  let _ := Fintype.ofFinite F
  let dispatch : List F → F × α → β := fun L p ↦
    L.foldr (fun y acc ↦ if decide (p.1 = y) then f (y, p.2) else acc) d
  have hdisp : ∀ L : List F,
      ComputableInPolyTime (encodeProdList encodeFiniteSymbolBits ea) eb (dispatch L) := fun L ↦ by
    induction L with
    | nil => exact pconst d
    | cons y ys ih =>
      have hcond : ComputableInPolyTime (encodeProdList encodeFiniteSymbolBits ea) encodeBool
          (fun p : F × α ↦ decide (p.1 = y)) :=
        (pfst.prodMk (pconst y)).comp
          (computableInPolyTime_eq_of_injective (encodeFiniteSymbolBits_injective (Γ := F)))
      exact ComputableInPolyTime.ite hcond (psnd.comp (hf y)) ih
  have hmem : ∀ (L : List F) (p : F × α), p.1 ∈ L → dispatch L p = f p := fun L p hp ↦ by
    induction L with
    | nil => cases hp
    | cons y ys ih =>
      dsimp only [dispatch, List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hpys
      · simp
      · by_cases hpy : p.1 = y
        · subst hpy; simp
        · simp only [decide_eq_false hpy, Bool.false_eq_true, ↓reduceIte]; exact ih hpys
  exact (hdisp (Finset.univ : Finset F).toList).of_eq fun p ↦
    hmem _ p (Finset.mem_toList.mpr (Finset.mem_univ p.1))

/-- Every function `f : F → β` on a finite domain `F` is computable in polynomial time under
`encodeFiniteSymbolBits`. -/
theorem computableInPolyTime_fintype_fun {F β βΓ : Type}
    [Finite F] [Finite βΓ] {eb : β → List βΓ} (f : F → β) :
    ComputableInPolyTime encodeFiniteSymbolBits eb f := by
  classical
  by_cases hF : Nonempty F
  · obtain ⟨y₀⟩ := hF
    have helim := computableInPolyTime_fintype_elim (F := F) (α := Unit) (β := β)
      (ea := fun _ ↦ ([] : List Unit)) (eb := eb) (f := fun p : F × Unit ↦ f p.1)
      (f y₀) (fun y ↦ pconst (f y))
    have hpair : ComputableInPolyTime encodeFiniteSymbolBits
        (encodeProdList encodeFiniteSymbolBits (fun _ : Unit ↦ ([] : List Unit)))
        (fun y : F ↦ (y, ())) :=
      (computableInPolyTime_id encodeFiniteSymbolBits).prodMk (pconst ())
    exact (hpair.comp helim).of_eq fun _ ↦ rfl
  · let _ := Fintype.ofFinite βΓ
    refine computableInPolyTime_iff.mpr ⟨{
      tm := {
        K := Fin 2, k₀ := 0, k₁ := 1, Γ := fun | 0 => Bool | 1 => βΓ,
        Λ := Unit, main := (), σ := Unit, initialState := (),
        Γk₀Fin := inferInstanceAs (Fintype Bool), m := fun _ ↦ .halt }
      inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl βΓ, time := 0,
      outputsFun := fun y ↦ (hF ⟨y⟩).elim }⟩

/-! ### Private Raw Bit-Chunk Accessors -/

private def rawPairStep (f : Bool → Bool → List Bool → List Bool)
    (q : (List Bool × ℕ) × List Bool) : List Bool :=
  f (q.1.1.getD (2 * q.1.2) false) (q.1.1.getD (2 * q.1.2 + 1) false) q.2

private lemma iterUnary_raw_shift (f : Bool → Bool → List Bool → List Bool) (s₀ : List Bool)
    (b0 b1 : Bool) (rest : List Bool) (n : ℕ) :
    iterUnary (rawPairStep f) (fun _ ↦ s₀) (b0 :: b1 :: rest) (n + 1) =
    iterUnary (rawPairStep f) (fun _ ↦ f b0 b1 s₀) rest n := by
  induction n with
  | zero => simp [iterUnary_succ, iterUnary_zero, rawPairStep]
  | succ n ih =>
    rw [iterUnary_succ, ih, iterUnary_succ]; dsimp only [rawPairStep]
    have h1 : (b0 :: b1 :: rest).getD (2 * (n + 1)) false = rest.getD (2 * n) false := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]; rfl
    have h2 : (b0 :: b1 :: rest).getD (2 * (n + 1) + 1) false = rest.getD (2 * n + 1) false := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]; rfl
    rw [h1, h2]

private def rawGetHeadF (b0 b1 : Bool) (s : List Bool) : List Bool :=
  if s.headD false then s else if b0 then false :: b1 :: s.tail else true :: s.tail

private def rawDropHeadF (b0 b1 : Bool) (s : List Bool) : List Bool :=
  if s.headD false then true :: b1 :: b0 :: s.tail
  else if b0 then false :: s.tail else true :: s.tail

private def rawGetHead (raw : List Bool) : List Bool :=
  (iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ [false]) raw (raw.length / 2)).tail.reverse

private def rawDropHead (raw : List Bool) : List Bool :=
  (iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ [false]) raw (raw.length / 2)).tail.reverse

private def rawGetChunk (idx : ℕ) (raw : List Bool) : List Bool :=
  rawGetHead (rawDropHead^[idx] raw)

private lemma rawGetHead_encodeBitChunks_cons (bs : List Bool) (xss : List (List Bool)) :
    rawGetHead (encodeBitChunks (bs :: xss)) = bs := by
  have htrue : ∀ (raw acc : List Bool) (n : ℕ),
      iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ true :: acc) raw n = true :: acc := by
    intro raw acc n
    induction n with
    | zero => exact iterUnary_zero _ _ _
    | succ n ih => rw [iterUnary_succ, ih]; rfl
  have hdbl : ∀ (ys rest acc : List Bool) (n : ℕ),
      iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ false :: acc)
        (ys.flatMap (fun b ↦ [true, b]) ++ rest) (ys.length + n) =
      iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ false :: (ys.reverse ++ acc)) rest n := by
    intro ys
    induction ys with
    | nil => intro _ _ _; simp
    | cons b ys ih =>
      intro rest acc n
      rw [List.length_cons, show ys.length + 1 + n = (ys.length + n) + 1 by omega,
        List.flatMap_cons, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
        iterUnary_raw_shift]
      change iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ false :: b :: acc)
        (ys.flatMap (fun b ↦ [true, b]) ++ rest) (ys.length + n) = _
      rw [ih rest (b :: acc) n, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hlen : (encodeBitChunks (bs :: xss)).length / 2 =
      bs.length + ((encodeBitChunks xss).length / 2 + 1) := by
    rw [length_encodeBitChunks_cons]; omega
  dsimp only [rawGetHead]
  rw [hlen, encodeBitChunks_cons, List.append_assoc, hdbl,
    List.cons_append, List.cons_append, List.nil_append, iterUnary_raw_shift]
  change (iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ true :: (bs.reverse ++ []))
    (encodeBitChunks xss) ((encodeBitChunks xss).length / 2)).tail.reverse = bs
  rw [htrue]; simp

private lemma rawDropHead_encodeBitChunks_cons (bs : List Bool) (xss : List (List Bool)) :
    rawDropHead (encodeBitChunks (bs :: xss)) = encodeBitChunks xss := by
  have hcopy : ∀ (n : ℕ) (raw acc : List Bool), raw.length = 2 * n →
      iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ true :: acc) raw n =
        true :: (raw.reverse ++ acc) := fun n ↦ by
    induction n with
    | zero =>
      intro raw _ hlen; cases raw with | nil => simp [iterUnary_zero] | cons _ _ => simp at hlen
    | succ n ih =>
      intro raw acc hlen
      rcases raw with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · have hrest : rest.length = 2 * n := by simp at hlen; omega
        rw [iterUnary_raw_shift]
        change iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ true :: b1 :: b0 :: acc) rest n = _
        rw [ih rest (b1 :: b0 :: acc) hrest]; simp [List.reverse_cons, List.append_assoc]
  have hdbl : ∀ (ys rest acc : List Bool) (n : ℕ),
      iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ false :: acc)
        (ys.flatMap (fun b ↦ [true, b]) ++ rest) (ys.length + n) =
      iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ false :: acc) rest n := fun ys ↦ by
    induction ys with
    | nil => intro _ _ _; simp
    | cons b ys ih =>
      intro rest acc n
      rw [List.length_cons, show ys.length + 1 + n = (ys.length + n) + 1 by omega,
        List.flatMap_cons, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
        iterUnary_raw_shift]
      exact ih rest acc n
  have hlen : (encodeBitChunks (bs :: xss)).length / 2 =
      bs.length + ((encodeBitChunks xss).length / 2 + 1) := by
    rw [length_encodeBitChunks_cons]; omega
  dsimp only [rawDropHead]
  rw [hlen, encodeBitChunks_cons, List.append_assoc, hdbl,
    List.cons_append, List.cons_append, List.nil_append, iterUnary_raw_shift]
  change (iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ true :: [])
    (encodeBitChunks xss) ((encodeBitChunks xss).length / 2)).tail.reverse = encodeBitChunks xss
  have heven : (encodeBitChunks xss).length = 2 * ((encodeBitChunks xss).length / 2) := by
    obtain ⟨m, hm⟩ := length_encodeBitChunks_even xss; omega
  rw [hcopy ((encodeBitChunks xss).length / 2) (encodeBitChunks xss) [] heven]; simp

private lemma rawGetChunk_encodeBitChunks (idx : ℕ) (xss : List (List Bool)) :
    rawGetChunk idx (encodeBitChunks xss) = xss.getD idx [] := by
  have hnilH : rawGetHead [] = [] := by simp [rawGetHead, iterUnary_zero]
  have hnilD : rawDropHead [] = [] := by simp [rawDropHead, iterUnary_zero]
  have hdrop : ∀ (i : ℕ) (l : List (List Bool)),
      rawDropHead^[i] (encodeBitChunks l) = encodeBitChunks (l.drop i) := fun i ↦ by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro l; rw [Function.iterate_succ_apply]
      cases l with
      | nil =>
        have h0 := ih []
        simp only [encodeBitChunks_nil, List.drop_nil] at h0 ⊢; rw [hnilD, h0]
      | cons bs rest => rw [rawDropHead_encodeBitChunks_cons, ih rest]; rfl
  dsimp only [rawGetChunk]; rw [hdrop]
  cases h : xss.drop idx with
  | nil =>
    rw [encodeBitChunks_nil, hnilH]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (List.drop_eq_nil_iff.mp h)]
  | cons bs rest =>
    rw [rawGetHead_encodeBitChunks_cons]
    have hlt : idx < xss.length := by
      by_contra hge; rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at h; cases h
    have hhead := congrArg List.head? h
    rw [List.head?_drop, List.getElem?_eq_getElem hlt] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, hhead]

private lemma computableInPolyTime_rawGetChunk (idx : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (rawGetChunk idx) := by
  let encQ := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  have hbound : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun raw : List Bool ↦ raw.length / 2) :=
    ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (pconst 2)).comp
      computableInPolyTime_div_unary
  have hdone : ComputableInPolyTime encQ encodeBool
      (fun q : (List Bool × ℕ) × List Bool ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hraw : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × List Bool ↦ q.1.1) := pfst.comp pfst
  have hk : ComputableInPolyTime encQ unaryUnit
      (fun q : (List Bool × ℕ) × List Bool ↦ q.1.2) := pfst.comp psnd
  have hb0 := pgetD hraw (pmul (pconst 2) hk)
  have hb1 := pgetD hraw (padd (pmul (pconst 2) hk) (pconst 1))
  have htail : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × List Bool ↦ q.2.tail) :=
    psnd.comp computableInPolyTime_list_tail
  have hGetHead : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      rawGetHead := by
    have hstep : ComputableInPolyTime encQ (id : List Bool → List Bool)
        (rawPairStep rawGetHeadF) :=
      ComputableInPolyTime.ite hdone psnd
        (ComputableInPolyTime.ite hb0 (pcons (pconst false) (pcons hb1 htail))
          (pcons (pconst true) htail))
    have hlen : ∀ (raw : List Bool) (j : ℕ), j ≤ raw.length / 2 →
        (iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ [false]) raw j).length ≤
          (Polynomial.X + Polynomial.C 1).eval raw.length := by
      have hinv : ∀ (raw : List Bool) (j : ℕ),
          1 ≤ (iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ [false]) raw j).length ∧
          (iterUnary (rawPairStep rawGetHeadF) (fun _ ↦ [false]) raw j).length ≤ j + 1 := by
        intro raw j
        induction j with
        | zero => simp [iterUnary_zero]
        | succ j ih =>
          rw [iterUnary_succ]; dsimp only [rawPairStep, rawGetHeadF]
          split_ifs
          · omega
          · simp only [List.length_cons, List.length_tail]; omega
          · simp only [List.length_cons, List.length_tail]; omega
      intro raw j hj; have h := (hinv raw j).2; simp; omega
    exact ((hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1) hlen).comp
      computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse
  have hDropHead : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      rawDropHead := by
    have hstep : ComputableInPolyTime encQ (id : List Bool → List Bool)
        (rawPairStep rawDropHeadF) :=
      ComputableInPolyTime.ite hdone (pcons (pconst true) (pcons hb1 (pcons hb0 htail)))
        (ComputableInPolyTime.ite hb0 (pcons (pconst false) htail) (pcons (pconst true) htail))
    have hlen : ∀ (raw : List Bool) (j : ℕ), j ≤ raw.length / 2 →
        (iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ [false]) raw j).length ≤
          (Polynomial.X + Polynomial.C 1).eval raw.length := by
      have hinv : ∀ (raw : List Bool) (j : ℕ),
          1 ≤ (iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ [false]) raw j).length ∧
          (iterUnary (rawPairStep rawDropHeadF) (fun _ ↦ [false]) raw j).length ≤ 2 * j + 1 := by
        intro raw j
        induction j with
        | zero => simp [iterUnary_zero]
        | succ j ih =>
          rw [iterUnary_succ]; dsimp only [rawPairStep, rawDropHeadF]
          split_ifs <;> simp only [List.length_cons, List.length_tail] <;> omega
      intro raw j hj; have h := (hinv raw j).2; simp; omega
    exact ((hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1) hlen).comp
      computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse
  have hdrop : ∀ i : ℕ,
      ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (rawDropHead^[i]) := fun i ↦ by
    induction i with
    | zero => exact computableInPolyTime_id id
    | succ i ih =>
      exact (ih.comp hDropHead).of_eq fun raw ↦
        (Function.iterate_succ_apply' rawDropHead i raw).symm
  exact (hdrop idx).comp hGetHead

/-! ### Section 2: Full-Output Micro-Machine Compilation and Bounded Simulation -/

/-- Halted configurations of a micro-machine are unique along any run: if both `d` and `N` steps
from `cfg` land in a halted control state `none`, the resulting configurations are equal. -/
theorem iterate_microStep_eq_of_halted {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (cfg : MicroCfg K PC σ Sym) {d N : ℕ}
    (hd : ((microStep prog)^[d] cfg).1 = none) (hN : ((microStep prog)^[N] cfg).1 = none) :
    (microStep prog)^[N] cfg = (microStep prog)^[d] cfg := by
  rcases le_total d N with hle | hle
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm d r, Function.iterate_add_apply]
    rcases hr : (microStep prog)^[d] cfg with ⟨opc, v, S⟩
    rw [hr] at hd; dsimp only at hd; subst hd; exact iterate_microStep_none prog v S r
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm N r, Function.iterate_add_apply]
    rcases hr : (microStep prog)^[N] cfg with ⟨opc, v, S⟩
    rw [hr] at hN; dsimp only at hN; subst hN; exact (iterate_microStep_none prog v S r).symm

/-- Bundled uniform finite-stack micro-machine compiled from a `Turing.FinTM2` with full output
stack simulation soundness. -/
structure FullMicroCompiled (tm : Turing.FinTM2) where
  /-- Number of stacks (`Fin nK`). -/
  nK : ℕ
  /-- Number of active micro-PCs (`Fin nPC`). -/
  nPC : ℕ
  /-- Number of internal states (`Fin nσ`). -/
  nσ : ℕ
  /-- Size of the uniform symbol alphabet (`Fin C`). -/
  C : ℕ
  /-- Stack index equivalence `tm.K ≃ Fin nK`. -/
  eK : tm.K ≃ Fin nK
  /-- Evaluation of uniform symbols into each stack's original alphabet. -/
  ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)
  /-- Injection of input-stack symbols `tm.Γ tm.k₀` into `Fin C`. -/
  inSym : tm.Γ tm.k₀ → Fin C
  /-- `ev tm.k₀` inverts `inSym`. -/
  inSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a
  /-- `inSym` is injective. -/
  inSym_injective : Function.Injective inSym
  /-- Initial active micro-PC corresponding to `tm.main`. -/
  pcMain : Fin nPC
  /-- Initial internal state corresponding to `tm.initialState`. -/
  vInit : Fin nσ
  /-- Micro-instruction table. -/
  prog : Fin nPC → MicroOp (Fin nK) (Fin nPC) (Fin nσ) (Fin C)
  /-- Upper bound on the number of micro-steps per macro-step of `tm`. -/
  maxDepth : ℕ
  /-- `maxDepth` is strictly positive. -/
  maxDepth_pos : 0 < maxDepth
  /-- Full-output simulation soundness: if `tm` outputs `L'` from `L` in at most `T` macro-steps,
  then within `d ≤ maxDepth * T` micro-steps from `initMicro L`, the micro-machine halts with
  valid stack symbols and decoded output stack equal to `L'`. -/
  simulate_outputsInTime_full :
    ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
      Turing.TM2OutputsInTime tm L (some L') T →
        ∃ d ≤ maxDepth * T,
          let initCfg : MicroCfg (Fin nK) (Fin nPC) (Fin nσ) (Fin C) :=
            (some pcMain, vInit, fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
          let res := (microStep prog)^[d] initCfg
          res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
            (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L'

/-- Initial micro-machine configuration for `FullMicroCompiled tm` on input list `L`. -/
def FullMicroCompiled.initMicro {tm : Turing.FinTM2} (M : FullMicroCompiled tm)
    (L : List (tm.Γ tm.k₀)) : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
  (some M.pcMain, M.vInit, fun k ↦ if k = M.eK tm.k₀ then L.map M.inSym else [])

/-- Definitional unfolding of `Computability.FullMicroCompiled.initMicro`. -/
lemma FullMicroCompiled.initMicro_def {tm : Turing.FinTM2} (M : FullMicroCompiled tm)
    (L : List (tm.Γ tm.k₀)) :
    M.initMicro L =
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK tm.k₀ then L.map M.inSym else []) := by
  rfl

/-- Control component of `FullMicroCompiled.initMicro`. -/
@[simp]
lemma FullMicroCompiled.initMicro_fst {tm : Turing.FinTM2} (M : FullMicroCompiled tm)
    (L : List (tm.Γ tm.k₀)) : (M.initMicro L).1 = some M.pcMain := by rfl

/-- Internal state component of `FullMicroCompiled.initMicro`. -/
@[simp]
lemma FullMicroCompiled.initMicro_snd_fst {tm : Turing.FinTM2} (M : FullMicroCompiled tm)
    (L : List (tm.Γ tm.k₀)) : (M.initMicro L).2.1 = M.vInit := by rfl

/-- Stack component of `FullMicroCompiled.initMicro`. -/
@[simp]
lemma FullMicroCompiled.initMicro_snd_snd {tm : Turing.FinTM2} (M : FullMicroCompiled tm)
    (L : List (tm.Γ tm.k₀)) (k : Fin M.nK) :
    (M.initMicro L).2.2 k = if k = M.eK tm.k₀ then L.map M.inSym else [] := by rfl

/-- If `tm` outputs `L'` in `t` macro-steps and `M.maxDepth * t ≤ N`, then `M` is halted after
`N` micro-steps. -/
theorem FullMicroCompiled.halted_of_le {tm : Turing.FinTM2} (M : FullMicroCompiled tm)
    {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {t N : ℕ}
    (hout : Turing.TM2OutputsInTime tm L (some L') t) (hN : M.maxDepth * t ≤ N) :
    ((microStep M.prog)^[N] (M.initMicro L)).1 = none := by
  obtain ⟨d, hd, hpc, _, _⟩ := M.simulate_outputsInTime_full hout
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (hd.trans hN)
  rw [Nat.add_comm d r, Function.iterate_add_apply]
  rcases hr : (microStep M.prog)^[d] (M.initMicro L) with ⟨opc, v, S⟩
  rw [FullMicroCompiled.initMicro_def] at hr
  rw [hr] at hpc; dsimp only at hpc; subst hpc; rw [iterate_microStep_none]

/-- If `tm` outputs `L'` in `t` macro-steps and `M` has halted after `N` micro-steps, then every
symbol remaining on stack `M.eK k` decodes via `M.ev k`. -/
theorem FullMicroCompiled.output_valid_of_halted {tm : Turing.FinTM2} (M : FullMicroCompiled tm)
    {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {t N : ℕ}
    (hout : Turing.TM2OutputsInTime tm L (some L') t)
    (hN : ((microStep M.prog)^[N] (M.initMicro L)).1 = none) :
    ∀ k c, c ∈ ((microStep M.prog)^[N] (M.initMicro L)).2.2 (M.eK k) → (M.ev k c).isSome := by
  obtain ⟨d, _, hpc, hval, _⟩ := M.simulate_outputsInTime_full hout
  rw [FullMicroCompiled.initMicro_def] at hN ⊢
  rw [iterate_microStep_eq_of_halted M.prog _ hpc hN]; exact hval

/-- If `tm` outputs `L'` in `t` macro-steps and `M` has halted after `N` micro-steps (regardless
of whether `M.maxDepth * t ≤ N`), the decoded output stack equals `L'`. -/
theorem FullMicroCompiled.output_eq_of_halted {tm : Turing.FinTM2} (M : FullMicroCompiled tm)
    {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {t N : ℕ}
    (hout : Turing.TM2OutputsInTime tm L (some L') t)
    (hN : ((microStep M.prog)^[N] (M.initMicro L)).1 = none) :
    (((microStep M.prog)^[N] (M.initMicro L)).2.2 (M.eK tm.k₁)).filterMap (M.ev tm.k₁) = L' := by
  obtain ⟨d, _, hpc, _, hflt⟩ := M.simulate_outputsInTime_full hout
  rw [FullMicroCompiled.initMicro_def] at hN ⊢
  rw [iterate_microStep_eq_of_halted M.prog _ hpc hN]; exact hflt

private lemma cfg_ext_local {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_none_local {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step_local {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

/-- Compiles any `tm : Turing.FinTM2` into a `FullMicroCompiled tm` preserving the entire output
stack upon halting. -/
noncomputable def compileFinTM2Full (tm : Turing.FinTM2) : FullMicroCompiled tm :=
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK := Fintype.equivFin tm.K; let eΛ := Fintype.equivFin tm.Λ
  let eσ := Fintype.equivFin tm.σ; let eC := Fintype.equivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) := fun l ↦
    compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l)) (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦ let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (Finset.mem_univ l)
  have hDepth_pos : 0 < maxDepth := by
    have h1 := one_le_stmtDepth (mUni (eΛ tm.main)); have h2 := hDepth_ge (eΛ tm.main); omega
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a := fun a ↦ by
    dsimp only [ev, inSym]; rw [Equiv.symm_apply_apply]
    change (if h : tm.k₀ = tm.k₀ then some (h ▸ a) else none) = some a; simp
  { nK := nK, nPC := Fintype.card PC, nσ := nσ, C := C, eK := eK, ev := ev,
    inSym := inSym, inSym_ev := hinSym_ev,
    inSym_injective := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
    pcMain := entry (eΛ tm.main), vInit := eσ tm.initialState, prog := prog,
    maxDepth := maxDepth, maxDepth_pos := hDepth_pos,
    simulate_outputsInTime_full := fun {L L' T} hout ↦ by
      have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S : Fin nK → List (Fin C)),
          (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
          (flip bind tm.step)^[s] (some (decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩)) =
            some (haltList tm L') →
          ∃ d ≤ maxDepth * s,
            let res := (microStep prog)^[d] (ol.map entry, v, S)
            res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
              (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := fun s ↦ by
        induction s with
        | zero =>
          intro ol v S hS h0
          have hcfg : decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := Option.some.inj h0
          cases ol with
          | none =>
            refine ⟨0, Nat.zero_le _, rfl, hS, ?_⟩
            have hstk := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
            change (S (eK tm.k₁)).filterMap (ev tm.k₁) = _ at hstk; simpa [haltList] using hstk
          | some l =>
            have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
            change some (eΛ.symm l) = none at hl; cases hl
        | succ s ih =>
          intro ol v S hS hst
          cases ol with
          | none =>
            rw [Function.iterate_succ_apply] at hst
            have hs0 : flip bind tm.step (some (decodeUniCfg eK eΛ eσ ev ⟨none, v, S⟩)) = none :=
              rfl
            rw [hs0, iterate_bind_none_local] at hst; cases hst
          | some l =>
            have hmk : ∀ (i : Fin (stmtPushCount (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
                ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = stmtPushLookup k (tm.m (eΛ.symm l)) i st :=
              fun _ _ _ ↦ by dsimp only [ev]; rw [Equiv.symm_apply_apply]; rfl
            have ⟨hinv, hdec⟩ := stepAux_compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
              (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
            have hs1 : tm.step (decodeUniCfg eK eΛ eσ ev ⟨some l, v, S⟩) =
                some (decodeUniCfg eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
              change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
                (fun k ↦ (S (eK k)).filterMap (ev k))) = _
              exact congrArg some hdec.symm
            rw [iterate_bind_some_step_local tm.step s hs1] at hst
            have hprog_l : ∀ p : StmtPos (mUni l),
                prog (ePC ⟨l, p⟩) = compilePos entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
              dsimp only [prog]; rw [Equiv.symm_apply_apply]
            obtain ⟨d₁, _, hd₁, hmicro₁⟩ := microStep_compilePos entry prog (mUni l)
              (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
            set nxt := TM2.stepAux (mUni l) v S
            obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
            refine ⟨d₁ + d₂, ?_, ?_⟩
            · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l); rw [Nat.mul_succ]; omega
            · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
              have hmicro₁' : (microStep prog)^[d₁] (Option.map entry (some l), v, S) =
                  (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
              dsimp only; rw [hmicro₁']; exact hres
      let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map inSym else []
      have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
        dsimp only [initS] at hc; split_ifs at hc with hk
        · have hk0 : k = tm.k₀ := eK.injective hk
          subst hk0; rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
        · cases hc
      have hflt : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ inSym) = xs := fun xs ↦ by
        induction xs with
        | nil => rfl
        | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
      have hinit_dec : decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
          initList tm L := by
        refine cfg_ext_local
          (by change some (eΛ.symm (eΛ tm.main)) = some tm.main; rw [Equiv.symm_apply_apply])
          (by change eσ.symm (eσ tm.initialState) = tm.initialState; rw [Equiv.symm_apply_apply])
          fun k ↦ ?_
        change (initS (eK k)).filterMap (ev k) = (initList tm L).stk k; dsimp only [initS]
        by_cases hk : k = tm.k₀
        · subst hk; simp only [↓reduceIte, List.filterMap_map, hflt L]; simp [initList]
        · simp [eK.injective.ne hk, initList, hk]
      have hout_eq : (flip bind tm.step)^[hout.steps]
          (some (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
          some (haltList tm L') := by rw [hinit_dec]; exact hout.evals_in_steps
      obtain ⟨d, hd, hres⟩ :=
        hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
      exact ⟨d, hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m), hres⟩ }

/-! #### Private Bit-Level Micro-Machine Encoding and Single-Step Simulation -/

private noncomputable def encodeMicroCfg {nK nPC nσ C : ℕ}
    (cfg : MicroCfg (Fin nK) (Fin nPC) (Fin nσ) (Fin C)) : List Bool :=
  encodeBitChunks
    ([encodeFiniteSymbolBits cfg.1, encodeFiniteSymbolBits cfg.2.1] ++
      (List.finRange nK).map fun k ↦ encodeListToBits (cfg.2.2 k))

private noncomputable def rawLookup {F β : Type} [Fintype F] (g : F → β) (d : β)
    (bs : List Bool) : β :=
  ((Finset.univ : Finset F).toList).foldr
    (fun y acc ↦ if decide (bs = encodeFiniteSymbolBits y) then g y else acc) d

private lemma rawLookup_encodeFiniteSymbolBits {F β : Type} [Fintype F] (g : F → β) (d : β)
    (y : F) : rawLookup g d (encodeFiniteSymbolBits y) = g y := by
  have hgo : ∀ L : List F, y ∈ L →
      L.foldr (fun z acc ↦
        if decide (encodeFiniteSymbolBits y = encodeFiniteSymbolBits z) then g z else acc)
        d = g y := fun L hy ↦ by
    induction L with
    | nil => cases hy
    | cons z zs ih =>
      dsimp only [List.foldr_cons]
      rcases List.mem_cons.mp hy with rfl | hys
      · simp
      · by_cases hyz : y = z
        · subst hyz; simp
        · have hne : encodeFiniteSymbolBits y ≠ encodeFiniteSymbolBits z :=
            fun h ↦ hyz (encodeFiniteSymbolBits_injective h)
          simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]; exact ih hys
  exact hgo _ (Finset.mem_toList.mpr (Finset.mem_univ y))

private lemma computableInPolyTime_rawLookup {F β βΓ : Type} [Fintype F] [Finite βΓ]
    {eb : β → List βΓ} (g : F → β) (d : β) :
    ComputableInPolyTime (id : List Bool → List Bool) eb (rawLookup g d) := by
  have hgo : ∀ L : List F, ComputableInPolyTime (id : List Bool → List Bool) eb
      (fun bs ↦ L.foldr (fun y acc ↦
        if decide (bs = encodeFiniteSymbolBits y) then g y else acc) d) := fun L ↦ by
    induction L with
    | nil => exact pconst d
    | cons y ys ih =>
      have hcond := ((computableInPolyTime_id (id : List Bool → List Bool)).prodMk
        (pconst (encodeFiniteSymbolBits y))).comp computableInPolyTime_list_eq_bool
      exact ComputableInPolyTime.ite hcond (pconst (g y)) ih
  exact hgo _

private noncomputable def rawDecodeHeadSym {C : ℕ} (bs : List Bool) : Option (Fin C) :=
  if decide (bs.length = 0) then none
  else rawLookup some none
    ((List.range (finiteSymbolBitWidth (Fin C))).map fun j ↦ bs.getD j false)

private lemma rawSlice_encodeListToBits {C : ℕ} (L : List (Fin C)) (i : ℕ) (hi : i < L.length) :
    let w := finiteSymbolBitWidth (Fin C)
    (List.range w).map (fun j ↦ (encodeListToBits L).getD (i * w + j) false) =
      encodeFiniteSymbolBits L[i] := by
  dsimp only; let w := finiteSymbolBitWidth (Fin C)
  induction L generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero =>
      refine List.ext_getElem (by simp [length_encodeFiniteSymbolBits]) fun j hj _ ↦ ?_
      have hjw : j < (encodeFiniteSymbolBits c).length := by
        simpa [length_encodeFiniteSymbolBits] using hj
      rw [List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add,
        encodeListToBits_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hjw, List.getElem?_eq_getElem hjw]; rfl
    | succ i =>
      have hi' : i < cs.length := by simpa using hi
      rw [List.getElem_cons_succ, ← ih i hi']
      refine List.map_congr_left fun j _ ↦ ?_
      rw [encodeListToBits_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have hge : (encodeFiniteSymbolBits c).length ≤ (i + 1) * w + j := by
        rw [length_encodeFiniteSymbolBits]; nlinarith
      rw [List.getElem?_append_right hge, length_encodeFiniteSymbolBits,
        show (i + 1) * w + j - w = i * w + j by rw [Nat.add_one_mul]; omega]

private lemma rawDecodeHeadSym_encodeListToBits {C : ℕ} (L : List (Fin C)) :
    rawDecodeHeadSym (encodeListToBits L) = L.head? := by
  cases L with
  | nil => simp [rawDecodeHeadSym]
  | cons c cs =>
    have hlen : (encodeListToBits (c :: cs)).length ≠ 0 := by
      rw [length_encodeListToBits, List.length_cons]
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (pos_finiteSymbolBitWidth (Fin C)))
    have hpref := rawSlice_encodeListToBits (c :: cs) 0 (Nat.succ_pos _)
    simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] at hpref
    simp only [rawDecodeHeadSym, decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte, hpref,
      rawLookup_encodeFiniteSymbolBits, List.head?_cons]

private lemma rawPopSym_encodeListToBits {C : ℕ} (L : List (Fin C)) :
    List.tail^[finiteSymbolBitWidth (Fin C)] (encodeListToBits L) = encodeListToBits L.tail := by
  have hnil : ∀ n : ℕ, List.tail^[n] ([] : List Bool) = [] := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, List.tail_nil, ih]
  have happ : ∀ xs ys : List Bool, List.tail^[xs.length] (xs ++ ys) = ys := fun xs ys ↦ by
    induction xs with
    | nil => rfl
    | cons _ xs ih => rw [List.length_cons, Function.iterate_succ_apply, List.cons_append,
        List.tail_cons, ih]
  cases L with
  | nil => rw [encodeListToBits_nil, List.tail_nil, encodeListToBits_nil]; exact hnil _
  | cons c cs => rw [encodeListToBits_cons, ← length_encodeFiniteSymbolBits c, happ]; rfl

private lemma computableInPolyTime_tail_iterate (n : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (List.tail^[n]) := by
  induction n with
  | zero => exact computableInPolyTime_id id
  | succ n ih =>
    exact (ih.comp computableInPolyTime_list_tail).of_eq fun xs ↦
      (Function.iterate_succ_apply' List.tail n xs).symm

private lemma encodeMicroCfg_getChunk {nK nPC nσ C : ℕ}
    (cfg : MicroCfg (Fin nK) (Fin nPC) (Fin nσ) (Fin C)) :
    rawGetChunk 0 (encodeMicroCfg cfg) = encodeFiniteSymbolBits cfg.1 ∧
    rawGetChunk 1 (encodeMicroCfg cfg) = encodeFiniteSymbolBits cfg.2.1 ∧
    ∀ k : Fin nK, rawGetChunk (2 + k.val) (encodeMicroCfg cfg) = encodeListToBits (cfg.2.2 k) := by
  dsimp only [encodeMicroCfg]
  refine ⟨by rw [rawGetChunk_encodeBitChunks]; rfl, by rw [rawGetChunk_encodeBitChunks]; rfl,
    fun k ↦ ?_⟩
  rw [rawGetChunk_encodeBitChunks, show 2 + k.val = (k.val + 1) + 1 by omega]
  simp [List.getD_eq_getElem?_getD]

/-- Bounded step simulator for arbitrary `Turing.FinTM2` machines: given any machine `tm` with
input/output alphabet equivalences `eIn`, `eOut` and a polynomial-time computable unary step bound
`B : α → ℕ`, there exists a polynomial-time computable simulator `sim : α → Bool × List Bool`
which indicates whether `tm` halts within `B x` macro-steps and, whenever it halts, returns the
exact decoded output string. -/
theorem exists_polyTime_bounded_sim_finTM2 {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (tm : Turing.FinTM2)
    (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
    {B : α → ℕ} (hB : ComputableInPolyTime ea unaryUnit B) :
    ∃ sim : α → Bool × List Bool,
      ComputableInPolyTime ea (encodeProdList encodeBool (id : List Bool → List Bool)) sim ∧
      ∀ (x : α) (L' : List Bool) (t : ℕ),
        Turing.TM2OutputsInTime tm ((ea x).map eIn.symm) (some (L'.map eOut.symm)) t →
        (t ≤ B x → (sim x).1 = true) ∧ ((sim x).1 = true → (sim x).2 = L') := by
  let M := compileFinTM2Full tm
  let wC := finiteSymbolBitWidth (Fin M.C)
  let opcOf : List Bool → Option (Fin M.nPC) := fun raw ↦ rawLookup id none (rawGetChunk 0 raw)
  let vOf : List Bool → Fin M.nσ := fun raw ↦ rawLookup id M.vInit (rawGetChunk 1 raw)
  let stkOf : Fin M.nK → List Bool → List Bool := fun k raw ↦ rawGetChunk (2 + k.val) raw
  let hSymOf : List Bool → Option (Fin M.C) := fun raw ↦
    match opcOf raw with
    | none => none
    | some pc => match M.prog pc with
      | .peek k _ _ | .pop k _ _ => rawDecodeHeadSym (stkOf k raw)
      | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none
  let ctrl1Of : List Bool → Option (Fin M.nPC) := fun raw ↦
    (microStepCtrl M.prog (opcOf raw) (vOf raw) (hSymOf raw)).1
  let ctrl2Of : List Bool → Fin M.nσ := fun raw ↦
    (microStepCtrl M.prog (opcOf raw) (vOf raw) (hSymOf raw)).2
  let stkNextOf : Fin M.nK → List Bool → List Bool := fun k raw ↦
    match opcOf raw with
    | none => stkOf k raw
    | some pc => match M.prog pc with
      | .push k' f _ =>
        if k' = k then encodeFiniteSymbolBits (f (vOf raw)) ++ stkOf k raw else stkOf k raw
      | .pop k' _ _ => if k' = k then List.tail^[wC] (stkOf k raw) else stkOf k raw
      | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => stkOf k raw
  let stepRaw : List Bool → List Bool := fun raw ↦
    encodeBitChunks ([encodeFiniteSymbolBits (ctrl1Of raw), encodeFiniteSymbolBits (ctrl2Of raw)] ++
      (List.finRange M.nK).map fun k ↦ stkNextOf k raw)
  have hstepRaw_cfg : ∀ cfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C),
      stepRaw (encodeMicroCfg cfg) = encodeMicroCfg (microStep M.prog cfg) := fun cfg ↦ by
    obtain ⟨h0, h1, hstks⟩ := encodeMicroCfg_getChunk cfg
    have hopc : opcOf (encodeMicroCfg cfg) = cfg.1 := by
      dsimp only [opcOf]; rw [h0, rawLookup_encodeFiniteSymbolBits]; rfl
    have hv : vOf (encodeMicroCfg cfg) = cfg.2.1 := by
      dsimp only [vOf]; rw [h1, rawLookup_encodeFiniteSymbolBits]; rfl
    have hhSym : hSymOf (encodeMicroCfg cfg) = microReadHead M.prog cfg.1 cfg.2.2 := by
      rw [microReadHead_def]; dsimp only [hSymOf, stkOf]; rw [hopc]
      cases cfg.1 with
      | none => rfl
      | some pc =>
        dsimp only
        cases M.prog pc with
        | peek k _ _ | pop k _ _ => dsimp only; rw [hstks k, rawDecodeHeadSym_encodeListToBits]
        | push _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl
    have hstkNext : ∀ k, stkNextOf k (encodeMicroCfg cfg) =
        encodeListToBits (microStepStk M.prog k cfg.1 cfg.2.1 (cfg.2.2 k)) := fun k ↦ by
      rw [microStepStk_def]; dsimp only [stkNextOf, stkOf]; rw [hopc, hv, hstks k]
      cases cfg.1 with
      | none => rfl
      | some pc =>
        dsimp only
        cases M.prog pc with
        | push k' f _ => dsimp only; split_ifs <;> [rw [encodeListToBits_cons]; rfl]
        | pop k' _ _ =>
          dsimp only; split_ifs <;> [exact rawPopSym_encodeListToBits (cfg.2.2 k); rfl]
        | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl
    dsimp only [stepRaw, ctrl1Of, ctrl2Of]; rw [hopc, hv, hhSym, microStep_def]
    dsimp only [encodeMicroCfg]; congr 2; exact List.map_congr_left fun k _ ↦ hstkNext k
  have hopcP : ComputableInPolyTime (id : List Bool → List Bool) encodeFiniteSymbolBits opcOf :=
    (computableInPolyTime_rawGetChunk 0).comp (computableInPolyTime_rawLookup id none)
  have hvP : ComputableInPolyTime (id : List Bool → List Bool) encodeFiniteSymbolBits vOf :=
    (computableInPolyTime_rawGetChunk 1).comp (computableInPolyTime_rawLookup id M.vInit)
  have hstkP : ∀ k : Fin M.nK,
      ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (stkOf k) :=
    fun k ↦ computableInPolyTime_rawGetChunk (2 + k.val)
  have hheadP : ComputableInPolyTime (id : List Bool → List Bool) encodeFiniteSymbolBits
      (rawDecodeHeadSym (C := M.C)) :=
    ComputableInPolyTime.ite
      (((computableInPolyTime_length id).prodMk (pconst 0)).comp computableInPolyTime_eq_unary)
      (pconst none)
      (((pconst wC).build_bool_list computableInPolyTime_list_getD).comp
        (computableInPolyTime_rawLookup some none))
  have hhSymP : ComputableInPolyTime (id : List Bool → List Bool) encodeFiniteSymbolBits hSymOf :=
    (hopcP.prodMk (computableInPolyTime_id id)).comp
      (computableInPolyTime_fintype_elim (F := Option (Fin M.nPC)) (α := List Bool) (ea := id)
        (eb := encodeFiniteSymbolBits)
        (f := fun p ↦ match p.1 with
          | none => none
          | some pc => match M.prog pc with
            | .peek k _ _ | .pop k _ _ => rawDecodeHeadSym (stkOf k p.2)
            | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none)
        none fun opc ↦ by
          cases opc with
          | none => exact pconst none
          | some pc =>
            cases hpc : M.prog pc with
            | peek k _ _ | pop k _ _ => exact ((hstkP k).comp hheadP).of_eq fun _ ↦ by simp [hpc]
            | push _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
              exact (pconst none).of_eq fun _ ↦ by simp [hpc])
  have hctrl1P : ComputableInPolyTime (id : List Bool → List Bool) encodeFiniteSymbolBits ctrl1Of :=
    ((hopcP.prodMk (hvP.prodMk hhSymP)).comp
      (computableInPolyTime_fintype_elim
        (f := fun p : Option (Fin M.nPC) × (Fin M.nσ × Option (Fin M.C)) ↦
          (microStepCtrl M.prog p.1 p.2.1 p.2.2).1) none fun opc ↦
        computableInPolyTime_fintype_elim
          (f := fun q : Fin M.nσ × Option (Fin M.C) ↦ (microStepCtrl M.prog opc q.1 q.2).1)
          none fun v ↦ computableInPolyTime_fintype_fun fun hs ↦
            (microStepCtrl M.prog opc v hs).1)).of_eq fun _ ↦ rfl
  have hctrl2P : ComputableInPolyTime (id : List Bool → List Bool) encodeFiniteSymbolBits ctrl2Of :=
    ((hopcP.prodMk (hvP.prodMk hhSymP)).comp
      (computableInPolyTime_fintype_elim
        (f := fun p : Option (Fin M.nPC) × (Fin M.nσ × Option (Fin M.C)) ↦
          (microStepCtrl M.prog p.1 p.2.1 p.2.2).2) M.vInit fun opc ↦
        computableInPolyTime_fintype_elim
          (f := fun q : Fin M.nσ × Option (Fin M.C) ↦ (microStepCtrl M.prog opc q.1 q.2).2)
          M.vInit fun v ↦ computableInPolyTime_fintype_fun fun hs ↦
            (microStepCtrl M.prog opc v hs).2)).of_eq fun _ ↦ rfl
  have hstkNextP : ∀ k : Fin M.nK,
      ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (stkNextOf k) := fun k ↦
    (hopcP.prodMk (computableInPolyTime_id id)).comp
      (computableInPolyTime_fintype_elim (F := Option (Fin M.nPC)) (α := List Bool) (ea := id)
        (eb := id)
        (f := fun p ↦ match p.1 with
          | none => stkOf k p.2
          | some pc => match M.prog pc with
            | .push k' f _ =>
              if k' = k then encodeFiniteSymbolBits (f (vOf p.2)) ++ stkOf k p.2 else stkOf k p.2
            | .pop k' _ _ => if k' = k then List.tail^[wC] (stkOf k p.2) else stkOf k p.2
            | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => stkOf k p.2)
        [] fun opc ↦ by
          cases opc with
          | none => exact hstkP k
          | some pc =>
            cases hpc : M.prog pc with
            | push k' f _ =>
              by_cases hk : k' = k
              · have hsym : ComputableInPolyTime (id : List Bool → List Bool)
                    (id : List Bool → List Bool) (fun raw ↦ encodeFiniteSymbolBits (f (vOf raw))) :=
                  ppost_reencode (hvP.comp (computableInPolyTime_fintype_fun f)) fun _ ↦ rfl
                exact ((hsym.prodMk (hstkP k)).comp computableInPolyTime_list_append).of_eq
                  fun _ ↦ by simp [hpc, hk]
              · exact (hstkP k).of_eq fun _ ↦ by simp [hpc, hk]
            | pop k' _ _ =>
              by_cases hk : k' = k
              · exact ((hstkP k).comp (computableInPolyTime_tail_iterate wC)).of_eq
                  fun _ ↦ by simp [hpc, hk]
              · exact (hstkP k).of_eq fun _ ↦ by simp [hpc, hk]
            | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
              exact (hstkP k).of_eq fun _ ↦ by simp [hpc])
  have hstepRawP : ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) stepRaw := by
    have hc1 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun raw ↦ encodeFiniteSymbolBits (ctrl1Of raw)) := ppost_reencode hctrl1P fun _ ↦ rfl
    have hc2 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun raw ↦ encodeFiniteSymbolBits (ctrl2Of raw)) := ppost_reencode hctrl2P fun _ ↦ rfl
    have hks : ∀ ks : List (Fin M.nK),
        ComputableInPolyTime (id : List Bool → List Bool) encodeBitChunks
          (fun raw ↦ ks.map fun k ↦ stkNextOf k raw) := fun ks ↦ by
      induction ks with
      | nil => exact pconst []
      | cons k ks ih => exact ((hstkNextP k).prodMk ih).comp computableInPolyTime_bitChunks_cons
    exact ppost_reencode
      ((hc1.prodMk ((hc2.prodMk (hks (List.finRange M.nK))).comp
        computableInPolyTime_bitChunks_cons)).comp computableInPolyTime_bitChunks_cons)
      fun _ ↦ rfl
  let initRaw : α → List Bool := fun x ↦ encodeMicroCfg (M.initMicro ((ea x).map eIn.symm))
  have hinitP : ComputableInPolyTime ea (id : List Bool → List Bool) initRaw := by
    have hstkInit : ∀ k : Fin M.nK, ComputableInPolyTime ea (id : List Bool → List Bool)
          (fun x ↦ encodeListToBits ((M.initMicro ((ea x).map eIn.symm)).2.2 k)) := fun k ↦ by
      by_cases hk : k = M.eK tm.k₀
      · exact ((((computableInPolyTime_id (id : List αΓ → List αΓ)).reencode fun _ ↦ rfl).comp
          (computableInPolyTime_map (M.inSym ∘ eIn.symm))).comp
          computableInPolyTime_encodeListToBits).of_eq fun x ↦ by simp [hk, List.map_map]
      · exact (pconst ([] : List Bool)).of_eq fun x ↦ by simp [hk]
    have hks : ∀ ks : List (Fin M.nK), ComputableInPolyTime ea encodeBitChunks
          (fun x ↦ ks.map fun k ↦ encodeListToBits ((M.initMicro ((ea x).map eIn.symm)).2.2 k)) :=
      fun ks ↦ by
        induction ks with
        | nil => exact pconst []
        | cons k ks ih => exact ((hstkInit k).prodMk ih).comp computableInPolyTime_bitChunks_cons
    exact ppost_reencode
      (((pconst (encodeFiniteSymbolBits (some M.pcMain))).prodMk
        (((pconst (encodeFiniteSymbolBits M.vInit)).prodMk (hks (List.finRange M.nK))).comp
          computableInPolyTime_bitChunks_cons)).comp computableInPolyTime_bitChunks_cons)
      fun x ↦ by simp [initRaw, encodeMicroCfg]
  let boundMicro : α → ℕ := fun x ↦ M.maxDepth * B x
  let iterStep : (α × ℕ) × List Bool → List Bool := fun q ↦ stepRaw q.2
  have hiter_eq : ∀ (x : α) (j : ℕ), iterUnary iterStep initRaw x j =
      encodeMicroCfg ((microStep M.prog)^[j] (M.initMicro ((ea x).map eIn.symm))) := fun x j ↦ by
    induction j with
    | zero => exact iterUnary_zero _ _ _
    | succ j ih =>
      rw [iterUnary_succ, Function.iterate_succ_apply']
      dsimp only [iterStep]; rw [ih, hstepRaw_cfg]
  obtain ⟨PB, hPB⟩ := hB.exists_output_length_poly
  let wPC := finiteSymbolBitWidth (Option (Fin M.nPC))
  let wσ := finiteSymbolBitWidth (Fin M.nσ)
  let S : Polynomial ℕ :=
    Polynomial.C (2 * (wPC + wσ) + 2 * (2 + M.nK)) +
      Polynomial.C (2 * M.nK * wC) * (Polynomial.X + Polynomial.C M.maxDepth * PB)
  have hS : ∀ x j, j ≤ boundMicro x →
      (iterUnary iterStep initRaw x j).length ≤ S.eval (ea x).length := fun x j hj ↦ by
    rw [hiter_eq x j]
    set cfg := (microStep M.prog)^[j] (M.initMicro ((ea x).map eIn.symm))
    have hBx : B x ≤ PB.eval (ea x).length := by simpa [length_unaryUnit] using hPB x
    have hstack_le : ∀ k : Fin M.nK,
        (cfg.2.2 k).length ≤ (ea x).length + M.maxDepth * PB.eval (ea x).length := fun k ↦ by
      have h1 : (cfg.2.2 k).length ≤ ((M.initMicro ((ea x).map eIn.symm)).2.2 k).length + j :=
        length_iterate_microStep_le M.prog (M.initMicro ((ea x).map eIn.symm)) j k
      have hinit_le : ((M.initMicro ((ea x).map eIn.symm)).2.2 k).length ≤ (ea x).length := by
        simp only [FullMicroCompiled.initMicro_snd_snd]; split_ifs <;> simp
      have hjB : j ≤ M.maxDepth * PB.eval (ea x).length :=
        hj.trans (Nat.mul_le_mul_left M.maxDepth hBx)
      omega
    have hsum_le : (((List.finRange M.nK).map fun k ↦
        (encodeListToBits (cfg.2.2 k)).length)).sum ≤
        M.nK * ((ea x).length + M.maxDepth * PB.eval (ea x).length) * wC := by
      have hle := list_sum_le_length_mul (l := (List.finRange M.nK).map fun k ↦
          (encodeListToBits (cfg.2.2 k)).length)
          (m := ((ea x).length + M.maxDepth * PB.eval (ea x).length) * wC) fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨k, _, rfl⟩
        rw [length_encodeListToBits]; exact Nat.mul_le_mul_right wC (hstack_le k)
      simp only [List.length_map, List.length_finRange] at hle; linarith
    have hlen_cfg : (encodeMicroCfg cfg).length =
        2 * (wPC + wσ + (((List.finRange M.nK).map fun k ↦
          (encodeListToBits (cfg.2.2 k)).length)).sum) + 2 * (2 + M.nK) := by
      dsimp only [encodeMicroCfg]; rw [length_encodeBitChunks]
      simp [List.map_map, Function.comp_def, length_encodeFiniteSymbolBits, wPC, wσ, Nat.add_assoc]
      omega
    rw [hlen_cfg]
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linarith
  have hrunP : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary iterStep initRaw x (boundMicro x)) :=
    (pmul (pconst M.maxDepth) hB).iterate_unary hinitP (psnd.comp hstepRawP) S hS
  let outBit : Fin M.C → Bool := fun c ↦ ((M.ev tm.k₁ c).map eOut).getD false
  let decodeOut : List Bool → List Bool := fun bs ↦
    (List.range (bs.length / wC)).map fun i ↦
      rawLookup outBit false ((List.range wC).map fun j ↦ bs.getD (i * wC + j) false)
  have hdecodeOutP : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      decodeOut :=
    (((computableInPolyTime_length id).prodMk (pconst wC)).comp
      computableInPolyTime_div_unary).build_bool_list
      (((pconst wC).build_bool_list
        (pgetD (pfst.comp pfst) (padd (pmul (pfst.comp psnd) (pconst wC)) psnd))).comp
        (computableInPolyTime_rawLookup outBit false))
  let sim : α → Bool × List Bool := fun x ↦
    let raw := iterUnary iterStep initRaw x (boundMicro x)
    ((opcOf raw).isNone, decodeOut (stkOf (M.eK tm.k₁) raw))
  refine ⟨sim,
    hrunP.comp ((hopcP.comp (computableInPolyTime_fintype_fun Option.isNone)).prodMk
      ((hstkP (M.eK tm.k₁)).comp hdecodeOutP)), fun x L' t hout ↦ ?_⟩
  set cfgN := (microStep M.prog)^[boundMicro x] (M.initMicro ((ea x).map eIn.symm))
  have hsim1 : (sim x).1 = cfgN.1.isNone := by
    dsimp only [sim]; rw [hiter_eq x (boundMicro x)]
    dsimp only [opcOf]; rw [(encodeMicroCfg_getChunk cfgN).1, rawLookup_encodeFiniteSymbolBits]; rfl
  have hsim2 : (sim x).2 = (cfgN.2.2 (M.eK tm.k₁)).map outBit := by
    dsimp only [sim]; rw [hiter_eq x (boundMicro x)]
    dsimp only [stkOf]; rw [(encodeMicroCfg_getChunk cfgN).2.2 (M.eK tm.k₁)]
    have hdiv : (encodeListToBits (cfgN.2.2 (M.eK tm.k₁))).length / wC =
        (cfgN.2.2 (M.eK tm.k₁)).length := by
      rw [length_encodeListToBits, Nat.mul_div_cancel _ (pos_finiteSymbolBitWidth (Fin M.C))]
    dsimp only [decodeOut]; rw [hdiv]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hiL : i < (cfgN.2.2 (M.eK tm.k₁)).length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map,
      rawSlice_encodeListToBits _ i hiL, rawLookup_encodeFiniteSymbolBits]
  refine ⟨fun ht ↦ ?_, fun hhalted ↦ ?_⟩
  · rw [hsim1, M.halted_of_le hout (Nat.mul_le_mul_left M.maxDepth ht)]; rfl
  · rw [hsim1] at hhalted
    have hnone : cfgN.1 = none := Option.isNone_iff_eq_none.mp hhalted
    have hval := M.output_valid_of_halted hout hnone tm.k₁
    have hflt := M.output_eq_of_halted hout hnone
    have hmap_eq : ∀ xs : List (Fin M.C), (∀ c ∈ xs, (M.ev tm.k₁ c).isSome) →
        xs.map outBit = (xs.filterMap (M.ev tm.k₁)).map eOut := fun xs hxs ↦ by
      induction xs with
      | nil => rfl
      | cons c cs ih =>
        have hc : (M.ev tm.k₁ c).isSome := hxs c (List.mem_cons_self ..)
        rcases hev : M.ev tm.k₁ c with _ | a
        · rw [hev] at hc; cases hc
        · simp [outBit, hev, ih fun c' hc' ↦ hxs c' (List.mem_cons_of_mem _ hc')]
    rw [hsim2, hmap_eq _ hval, hflt, List.map_map]; simp

end Computability
