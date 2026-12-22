module

public import PaperLib.Computability.Complexity.ApproximateCounting.Basic

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Clocked
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

/-! # Transitivity of Approximation-Preserving (`AP`) Reductions
Proves `PromiseAPReducible.trans` and `APReducible.trans` via median amplification and deterministic
replay memoization (Dyer–Goldberg–Greenhill–Jerrum 2004, doi:10.1007/s00453-003-1073-y, Lemma 1). -/

namespace PaperLib.Computability
open _root_.Computability ApproximateCounting PolyCombinators
open List (ofFn finRange length_append length_cons length_take length_take_le length_take_le'
  length_ofFn headD_cons tail_cons getElem_append_left getElem_append_right getD_eq_getElem
  map_append map_cons map_nil mem_append mem_singleton getElem_map)
open Nat (mul_le_mul_right mul_le_mul_left succ_mul le_succ)
open ENNReal (ofReal toReal ofReal_toReal ofReal_le_ofReal toReal_ofReal toReal_pow toReal_mono)
open Polynomial (eval_add eval_mul eval_comp eval_C eval_X)
open PMF (map_comp mem_support_iff mem_support_map_iff mem_support_pure_iff tsum_coe)
open scoped ENNReal
abbrev PTime := @ComputableInPolyTime
abbrev eP := @encodeProdList
abbrev idB : List Bool → List Bool := id
abbrev uU : ℕ → List Unit := unaryUnit
abbrev cIte := @ComputableInPolyTime.ite
abbrev eLen := @ComputableInPolyTime.exists_output_length_poly
abbrev fB := frameBits
abbrev len_fB := len_frameBits
abbrev rdc := rawDelimCount
abbrev pTake := @computableInPolyTime_list_take_bits
abbrev pFB := computableInPolyTime_frameBits_raw
abbrev pF1 := computableInPolyTime_frame1_raw
abbrev ffLt := findFirstLt
abbrev aRM := approxRatMedian
abbrev eP2 : ℕ × ℕ ↪ List Bool := encPair encNat encNat
abbrev eLB : List (List Bool) ↪ List Bool := encList encBits
noncomputable abbrev oEval := @OracleProbComp.eval
noncomputable abbrev pC (n : ℕ) : Polynomial ℕ := Polynomial.C n
noncomputable abbrev pX : Polynomial ℕ := Polynomial.X
abbrev OPC := OracleProbComp (ℕ × ℕ)
abbrev pEm := poly_eval_mono
abbrev pmfMOM := @PMF.toOuterMeasure_map_apply
abbrev itSucc := @Function.iterate_succ_apply
abbrev itSucc' := @Function.iterate_succ_apply'
section Proj
variable {α β γ δ αΓ βΓ γΓ δΓ : Type} [Finite αΓ] [Finite βΓ] [Finite γΓ] [Finite δΓ]
  {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {ed : δ → List δΓ}
abbrev pcU (n : ℕ) : PTime ea uU (fun _ ↦ n) := pconst (eb := uU) n
abbrev pcB (w : List Bool) : PTime ea idB (fun _ ↦ w) := pconst (eb := idB) w
abbrev p11 : PTime (eP (eP ea eb) ec) ea (fun x ↦ x.1.1) := pfst.comp pfst
abbrev p12 : PTime (eP (eP ea eb) ec) eb (fun x ↦ x.1.2) := pfst.comp psnd
abbrev p21 : PTime (eP ea (eP eb ec)) eb (fun x ↦ x.2.1) := psnd.comp pfst
abbrev p111 : PTime (eP (eP (eP ea eb) ec) ed) ea (fun x ↦ x.1.1.1) := p11.comp pfst
abbrev p112 : PTime (eP (eP (eP ea eb) ec) ed) eb (fun x ↦ x.1.1.2) := p11.comp psnd
end Proj
lemma eLenU {f : List Bool → ℕ} (h : PTime idB uU f) :
    ∃ P : Polynomial ℕ, ∀ w, f w ≤ P.eval w.length := by
  obtain ⟨P, hP⟩ := eLen h; exact ⟨P, by simpa [uU, idB] using hP⟩
lemma pEmC (P Q : Polynomial ℕ) {a b : ℕ} (h : a ≤ Q.eval b) : P.eval a ≤ (P.comp Q).eval b := by
  rw [eval_comp]; exact pEm P h
lemma mul_two_pow_le_eighth (n : ℕ) : (n : ℝ) * (1 / 2 : ℝ) ^ (n + 4) ≤ 1 / 8 := by
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have hp : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 4) = 1 / 16 := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 4)); linarith
lemma rawNat {α : Type} {e : α ↪ List Bool} {f : α → ℕ} (hf : MultiTapePolyTime f e encUnary) :
    ∃ (F : List Bool → ℕ) (P : Polynomial ℕ), PTime idB uU F ∧ (∀ w, F w ≤ P.eval w.length) ∧
      ∀ a, F (e a) = f a := by
  obtain ⟨R, hR, hE⟩ := exists_total_raw hf; obtain ⟨P, hP⟩ := eLen hR
  exact ⟨fun w ↦ (R w).length, P, plen hR, hP, fun a ↦ by simp [hE, encUnary_apply]⟩
def stepIn (a b : List Bool) (c : List (List Bool)) : List Bool := fB (fB a ++ b) ++ eLB c
lemma stepIn_eq (a b : List Bool) (c : List (List Bool)) :
    fB (fB a ++ b) ++ eLB c = stepIn a b c := rfl
lemma rawStep {α : Type} {e : α ↪ List Bool}
    {f : (α × List Bool) × List (List Bool) → List Bool ⊕ (ℕ × ℕ)}
    (hf : MultiTapePolyTime f (encPair (encPair e encBits) (encList encBits))
      (encSum encBits (encPair encNat encNat))) : ∃ (F : List Bool → List Bool) (P : Polynomial ℕ),
      PTime idB idB F ∧ (∀ w, (F w).length ≤ P.eval w.length) ∧
      ∀ a b c, F (stepIn (e a) b c) = encSum encBits eP2 (f ((a, b), c)) := by
  obtain ⟨F, hF, hE⟩ := exists_total_raw hf; obtain ⟨P, hP⟩ := eLen hF
  exact ⟨F, P, hF, hP, fun a b c ↦ by
    simpa [stepIn, fB, eLB, eP2, encPair_apply, encBits] using hE ((a, b), c)⟩
lemma rawCap {α : Type} {e : α ↪ List Bool} {f : (α × List Bool) × List (List Bool) → ℕ}
    (hf : MultiTapePolyTime f (encPair (encPair e encBits) (encList encBits)) encUnary) :
    ∃ F : List Bool → List Bool, PTime idB idB F ∧
      ∀ a b c, (F (stepIn (e a) b c)).length = f ((a, b), c) := by
  obtain ⟨F, hF, hE⟩ := exists_total_raw hf; exact ⟨F, hF, fun a b c ↦ by
    simpa [stepIn, fB, eLB, encPair_apply, encBits, encUnary_apply] using
      congrArg List.length (hE ((a, b), c))⟩
def encKV (c : CacheB) : List Bool × List Bool := (encF (c.map Prod.fst), encF (c.map Prod.snd))
lemma pExt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fL : α → List Bool} {fk : α → ℕ}
    (hfL : PTime ea idB fL) (hfk : PTime ea uU fk) : PTime ea idB (fun x ↦ extF (fL x) (fk x)) :=
  pTake ((hfL.prodMk hfk).comp computableInPolyTime_rawExtractBits)
    (psub (plen ((hfL.prodMk hfk).comp computableInPolyTime_rawExtractBits)) (pconst 1))
lemma pt_bits_beq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : PTime ea idB f) (hg : PTime ea idB g) : PTime ea encodeBool (fun x ↦ f x == g x) :=
  ((peq (plen hf) (plen hg)).and ((plen hf).forall_lt
    ((pget_d (pfst.comp hf) psnd).beq_bool (pget_d (pfst.comp hg) psnd)))).of_eq fun x ↦ by
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, beq_iff_eq, Function.comp_apply]
    refine ⟨fun ⟨hl, hg⟩ ↦ List.ext_getElem hl fun i hi1 hi2 ↦ ?_, fun h ↦ by simp [h]⟩
    have hi := hg i hi1; rwa [getD_eq_getElem _ _ hi1, getD_eq_getElem _ _ hi2] at hi
noncomputable def decodePairRaw (w : List Bool) : ℕ × ℕ := by
  classical exact if h : ∃ p : ℕ × ℕ, eP2 p = w then Classical.choose h else (0, 1)
lemma decodePairRaw_enc (p : ℕ × ℕ) : decodePairRaw (eP2 p) = p := by
  classical have h : ∃ q, eP2 q = eP2 p := ⟨p, rfl⟩
  simp only [decodePairRaw, h, ↓reduceDIte]; exact eP2.injective (Classical.choose_spec h)
lemma encList_app1 {α : Type} (e : α ↪ List Bool) : ∀ (xs : List α) (x : α),
    encList e (xs ++ [x]) = encList e xs ++ fB (e x)
  | [], _ => by simp [encList_nil, encList_cons, fB]
  | _ :: as, x => by simp [encList_cons, encList_app1 e as x, List.append_assoc]
lemma eLB_app1 (xs : List (List Bool)) (w : List Bool) : eLB (xs ++ [w]) = eLB xs ++ fB w :=
  encList_app1 encBits xs w
lemma len_encList_bd {α : Type} (e : α ↪ List Bool) : ∀ (xs : List α) {B : ℕ},
    (∀ x ∈ xs, (e x).length ≤ B) → (encList e xs).length ≤ xs.length * (2 * B + 1)
  | [], _, _ => by simp [encList_nil]
  | a :: as, _, hB => by
    rw [encList_cons, length_append, show (frameBits (e a)).length = 2 * (e a).length + 1 from
      len_fB _, length_cons, Nat.add_mul, one_mul]
    have := hB a (by simp); have := len_encList_bd e as fun x hx ↦ hB x (List.mem_cons_of_mem a hx)
    omega
lemma ffLt_encF_lookup (c : CacheB) (req : List Bool) :
    let idx := ffLt c.length fun i ↦ extF (encF (c.map Prod.fst)) i == req
    (idx < c.length → aLk c req = some (extF (encF (c.map Prod.snd)) idx)) ∧
    (¬ idx < c.length → aLk c req = none) := by
  dsimp only [ffLt]; set idx := findFirstLt c.length fun i ↦ extF (encF (c.map Prod.fst)) i == req
  have hsp := findFirstLt_spec c.length fun i ↦ extF (encF (c.map Prod.fst)) i == req
  have hg1 : ∀ i (hi : i < c.length), extF (encF (c.map Prod.fst)) i = (c[i]'hi).1 := fun i hi ↦ by
    rw [extF_encF, getD_eq_getElem _ _ (by simpa using hi), getElem_map]
  have hg2 : ∀ i (hi : i < c.length), extF (encF (c.map Prod.snd)) i = (c[i]'hi).2 := fun i hi ↦ by
    rw [extF_encF, getD_eq_getElem _ _ (by simpa using hi), getElem_map]
  refine ⟨fun hlt ↦ ?_, fun hnot ↦ ?_⟩
  · have hex : ∃ k < c.length, (extF (encF (c.map Prod.fst)) k == req) = true := by
      by_contra hno; push Not at hno; have := hsp.2 fun k hk ↦ Bool.eq_false_iff.2 (hno k hk); omega
    obtain ⟨hlt', hhit, hmin⟩ := hsp.1 hex; rw [hg2 idx hlt', aLk]
    have hf : c.find? (fun kv ↦ kv.1 == req) = some (c[idx]'hlt') :=
      List.find?_eq_some_iff_getElem.2 ⟨by rwa [hg1 idx hlt'] at hhit, idx, hlt', rfl,
        fun j hj ↦ by have := hmin j hj; rw [hg1 j (lt_trans hj hlt')] at this; simp [this]⟩
    simp [hf]
  · have hall : ∀ k < c.length, (extF (encF (c.map Prod.fst)) k == req) = false := fun k hk ↦ by
      by_contra hne; exact hnot (hsp.1 ⟨k, hk, Bool.eq_true_of_not_eq_false hne⟩).1
    have hf : c.find? (fun kv ↦ kv.1 == req) = none := List.find?_eq_none.2 fun kv hkv ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hkv; have := hall k hk; rw [hg1 k hk] at this
      simp [this]
    simp [aLk, hf]
lemma pMin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → ℕ} (hf : PTime ea uU f)
    (hg : PTime ea uU g) : PTime ea uU (fun a ↦ min (f a) (g a)) :=
  (cIte (ple hf hg) hf hg).of_eq fun a ↦ by by_cases h : f a ≤ g a <;> simp [h, min_def]
lemma pEval {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ} (hf : PTime ea uU f)
    (P : Polynomial ℕ) : PTime ea uU (fun a ↦ P.eval (f a)) :=
  hf.comp ((computableInPolyTime_evalPoly_unary uU P).of_eq (g := fun n ↦ P.eval n)
    fun n ↦ by simp [uU])
lemma pRdc {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool} (hf : PTime ea idB f) :
    PTime ea uU (fun a ↦ rdc (f a) ((f a).length / 2)) :=
  (hf.prodMk (pdiv (plen hf) (pconst 2))).comp computableInPolyTime_rawDelimCount
lemma pRepT : PTime uU idB (fun n ↦ List.replicate n true) :=
  (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun n ↦ by simp [uU, unaryUnit_def]
def itS {α σ : Type} (step : (α × ℕ) × σ → σ) (init : α → σ) (x : α) : ℕ → σ
  | 0 => init x | j + 1 => step ((x, j), itS step init x j)
lemma pt_iterEnc {α αΓ σ σΓ : Type} [Finite αΓ] [Finite σΓ] {ea : α → List αΓ} {es : σ → List σΓ}
    {enc : σ → List Bool} {dec : List Bool → σ} (hinv : ∀ s, dec (enc s) = s)
    (henc : PTime es idB enc) (hdec : PTime idB es dec) {bd : α → ℕ} {init : α → σ}
    {step : (α × ℕ) × σ → σ} (hbd : PTime ea uU bd) (hinit : PTime ea es init)
    (hstep : PTime (eP (eP ea uU) es) es step) (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bd x → (enc (itS step init x j)).length ≤ S.eval (ea x).length) :
    PTime ea es (fun x ↦ itS step init x (bd x)) := by
  let sR : (α × ℕ) × List Bool → List Bool := fun q ↦ enc (step (q.1, dec q.2))
  have hsR : PTime (eP (eP ea uU) idB) idB sR :=
    ((pfst.prodMk (psnd.comp hdec)).comp hstep).comp henc
  have heq : ∀ x j, iterUnary sR (enc ∘ init) x j = enc (itS step init x j) := fun x j ↦ by
    induction j with
    | zero => simp [iterUnary_zero, itS]
    | succ j ih => simp [iterUnary_succ, itS, ih, sR, hinv]
  exact ((hbd.iterate_unary (hinit.comp henc) hsR S fun x j hj ↦ by rw [heq]; exact hS x j hj).comp
    hdec).of_eq fun x ↦ by simp [heq, hinv]
lemma itS_const {α σ : Type} (f : α → σ → σ) (init : α → σ) (a : α) : ∀ k,
    itS (fun q : (α × ℕ) × σ ↦ f q.1.1 q.2) init a k = (f a)^[k] (init a)
  | 0 => rfl | k + 1 => by rw [itS, itS_const f init a k, itSucc']
abbrev OutRes := (ℕ × List Bool) × ℕ
abbrev eOR : OutRes → List ((Unit ⊕ Bool) ⊕ Unit) := eP (eP uU idB) uU
abbrev S1 := OutRes × List Bool
abbrev eS1 := eP eOR idB
abbrev S3 := S1 × (List Bool × List Bool)
abbrev eS3 := eP eS1 (eP idB idB)
def encS1 (s : S1) : List Bool :=
  encF [List.replicate s.1.1.1 true, s.1.1.2, List.replicate s.1.2 true, s.2]
def decS1 (w : List Bool) : S1 := ((((extF w 0).length, extF w 1), (extF w 2).length), extF w 3)
lemma decS1_encS1 (s : S1) : decS1 (encS1 s) = s := by simp [decS1, encS1, extF_encF]
lemma len_encS1 (s : S1) :
    (encS1 s).length = 2 * (s.1.1.1 + s.1.1.2.length + s.1.2 + s.2.length) + 16 := by
  simp [encS1, encF_cons, encF_nil, len_frame1]; omega
lemma pt_encS1 : PTime eS1 idB encS1 :=
  (papp ((p111.comp pRepT).comp pF1) (papp (p112.comp pF1) (papp ((p12.comp pRepT).comp pF1)
    (psnd.comp pF1)))).of_eq fun _ ↦ by simp [encS1, encF_cons, encF_nil]
lemma pt_sl (k : ℕ) : PTime idB idB (fun w ↦ extF w k) :=
  pExt (computableInPolyTime_id idB) (pconst k)
lemma pt_decS1 : PTime idB eS1 decS1 :=
  (((plen (pt_sl 0)).prodMk (pt_sl 1)).prodMk (plen (pt_sl 2))).prodMk (pt_sl 3)
def encS3 (s : S3) : List Bool :=
  encF [List.replicate s.1.1.1.1 true, s.1.1.1.2, List.replicate s.1.1.2 true, s.1.2, s.2.1, s.2.2]
def decS3 (w : List Bool) : S3 :=
  (((((extF w 0).length, extF w 1), (extF w 2).length), extF w 3), (extF w 4, extF w 5))
lemma decS3_encS3 (s : S3) : decS3 (encS3 s) = s := by simp [decS3, encS3, extF_encF]
lemma len_encS3 (s : S3) : (encS3 s).length = 2 * (s.1.1.1.1 + s.1.1.1.2.length + s.1.1.2 +
    s.1.2.length + s.2.1.length + s.2.2.length) + 24 := by
  simp [encS3, encF_cons, encF_nil, len_frame1]; omega
lemma pt_encS3 : PTime eS3 idB encS3 :=
  (papp (((p111.comp pfst).comp pRepT).comp pF1) (papp ((p111.comp psnd).comp pF1)
    (papp ((p112.comp pRepT).comp pF1) (papp (p12.comp pF1) (papp (p21.comp pF1)
      ((psnd.comp psnd).comp pF1)))))).of_eq fun _ ↦ by simp [encS3, encF_cons, encF_nil]
lemma pt_decS3 : PTime idB eS3 decS3 :=
  ((((plen (pt_sl 0)).prodMk (pt_sl 1)).prodMk (plen (pt_sl 2))).prodMk (pt_sl 3)).prodMk
    ((pt_sl 4).prodMk (pt_sl 5))
inductive ReplayRes (α : Type) where | ask (q : List Bool) (cap : ℕ) | done (val : α) (cur : ℕ)
def ReplayRes.map {α β : Type} (g : α → β) : ReplayRes α → ReplayRes β
  | .ask q c => .ask q c | .done a cur => .done (g a) cur
def toRes (r : OutRes) : ReplayRes (List Bool) :=
  if r.1.1 = 1 then .ask r.1.2 r.2 else .done r.1.2 r.2
def Replays {α : Type} (OC : List Bool → List Bool) (f : List (List Bool) → ℕ → ReplayRes α)
    (cur0 : ℕ) (val : α) (log : List (List Bool × ℕ)) : Prop :=
  (∀ (k : ℕ) (hk : k < log.length) (hist : List (List Bool)), hist.length = cur0 + k →
    (∀ (j : ℕ) (hj : j < k), hist[cur0 + j]? = some ((OC (log[j]'(lt_trans hj hk)).1).take
      (log[j]'(lt_trans hj hk)).2)) → f hist cur0 = .ask (log[k]'hk).1 (log[k]'hk).2) ∧
  (∀ (hist : List (List Bool)), cur0 + log.length ≤ hist.length →
    (∀ (j : ℕ) (hj : j < log.length), hist[cur0 + j]? =
      some ((OC (log[j]'hj).1).take (log[j]'hj).2)) →
    f hist cur0 = .done val (cur0 + log.length))
lemma Replays.pure {α : Type} (OC : List Bool → List Bool) (val : α) (cur0 : ℕ) :
    Replays OC (fun _ cur ↦ .done val cur) cur0 val [] :=
  ⟨fun _ hk ↦ by simp at hk, fun _ _ _ ↦ by simp⟩
lemma Replays.ask (OC : List Bool → List Bool) (q : List Bool) (cap cur0 : ℕ) :
    Replays OC (fun hist cur ↦ if cur < hist.length then .done ((hist.getD cur []).take cap)
      (cur + 1) else .ask q cap) cur0 ((OC q).take cap) [(q, cap)] := by
  refine ⟨fun k hk hist hl _ ↦ ?_, fun hist hl hm ↦ ?_⟩
  · have : k = 0 := by simp at hk; omega
    subst this; simp [hl]
  · have hlt : cur0 < hist.length := by simp at hl; omega
    have hm0 := hm 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at hm0
    rw [List.getElem?_eq_getElem hlt] at hm0; simp [hlt, Option.some.inj hm0]
lemma Replays.bind {α β : Type} {OC : List Bool → List Bool}
    {frame1 : List (List Bool) → ℕ → ReplayRes α} {f2 : α → List (List Bool) → ℕ → ReplayRes β}
    {cur0 : ℕ} {a : α} {b : β} {log1 log2 : List (List Bool × ℕ)}
    (h1 : Replays OC frame1 cur0 a log1) (h2 : Replays OC (f2 a) (cur0 + log1.length) b log2) :
    Replays OC (fun hist cur ↦ match frame1 hist cur with
      | .ask q c => .ask q c | .done x cur' => f2 x hist cur') cur0 b (log1 ++ log2) := by
  refine ⟨fun k hk hist hl hm ↦ ?_, fun hist hl hm ↦ ?_⟩
  · dsimp only; by_cases hlt : k < log1.length
    · rw [h1.1 k hlt hist hl fun j hj ↦ by
        simpa [getElem_append_left (lt_trans hj hlt)] using hm j hj, getElem_append_left hlt]
    · rw [h1.2 hist (by omega) fun j hj ↦ by
        simpa [getElem_append_left hj] using hm j (lt_of_lt_of_le hj (not_lt.mp hlt))]
      have := h2.1 (k - log1.length) (by simp at hk; omega) hist (by omega) fun j hj ↦ by
        simpa [← Nat.add_assoc, getElem_append_right (show log1.length ≤ log1.length + j by omega)]
          using hm (log1.length + j) (by omega)
      rwa [getElem_append_right (not_lt.mp hlt)]
  · dsimp only
    rw [h1.2 hist (by simp at hl; omega) fun j hj ↦ by
      have m := hm j (by simp; omega); rwa [getElem_append_left hj] at m]
    have hf2 := h2.2 hist (by simp at hl; omega) fun j hj ↦ by
      have m := hm (log1.length + j) (by simp; omega)
      simpa [← Nat.add_assoc, getElem_append_right (show log1.length ≤ log1.length + j by omega)]
        using m
    simpa [length_append, Nat.add_assoc] using hf2
lemma Replays.congr {α : Type} {OC : List Bool → List Bool} {f g : List (List Bool) → ℕ →
    ReplayRes α} {cur0 : ℕ} {val : α} {log : List (List Bool × ℕ)} (hf : Replays OC f cur0 val log)
    (heq : ∀ hist, f hist cur0 = g hist cur0) : Replays OC g cur0 val log :=
  ⟨fun k hk hist hl hm ↦ (heq hist).symm.trans (hf.1 k hk hist hl hm),
    fun hist hl hm ↦ (heq hist).symm.trans (hf.2 hist hl hm)⟩
lemma Replays.map {α β : Type} {OC : List Bool → List Bool} {f : List (List Bool) → ℕ → ReplayRes α}
    {g : α → β} {cur0 : ℕ} {a : α} {log : List (List Bool × ℕ)} (hf : Replays OC f cur0 a log) :
    Replays OC (fun hist cur ↦ (f hist cur).map g) cur0 (g a) log := by
  have h := hf.bind (f2 := fun x _ cur' ↦ .done (g x) cur') (Replays.pure OC (g a)
    (cur0 + log.length))
  rw [List.append_nil] at h; exact Replays.congr h fun hist ↦ by cases f hist cur0 <;> rfl
lemma Replays.runAux_eq {β : Type} (OC : List Bool → List Bool) (M : OracleProbComp β)
    (bs : List Bool) (default : β) (f : List (List Bool) → ℕ → ReplayRes β) (val : β)
    (log : List (List Bool × ℕ))
    (hs : ∀ hist, M.step bs hist = match f hist 0 with | .ask q _ => .inl q | .done b _ => .inr b)
    (hc : ∀ hist, M.replyCap bs hist = match f hist 0 with | .ask _ c => c | .done _ _ => 0)
    (hrep : Replays OC f 0 val log) (hlog : log.length < M.maxQueries) :
    M.runAux OC bs default M.maxQueries [] = val := by
  have hgo : ∀ rem i, i ≤ log.length → rem + i = M.maxQueries →
      M.runAux OC bs default rem ((log.take i).map fun p ↦ (OC p.1).take p.2) = val := by
    intro rem; induction rem with
    | zero => intro _ _ _; omega
    | succ rem ih =>
      intro i hi hsum; set hist := (log.take i).map fun p ↦ (OC p.1).take p.2
      have hlen : hist.length = i := by simp [hist, hi]
      have hmat : ∀ j (hj : j < i), hist[0 + j]? = some ((OC (log[j]'(lt_of_lt_of_le hj hi)).1).take
          (log[j]'(lt_of_lt_of_le hj hi)).2) := fun j hj ↦ by
        rw [Nat.zero_add, List.getElem?_eq_getElem (by omega)]; simp [hist]
      change (match M.step bs hist with
        | .inr b => b
        | .inl q => M.runAux OC bs default rem (hist ++ [(OC q).take (M.replyCap bs hist)])) = val
      by_cases hlt : i < log.length
      · rw [hs hist, hc hist, hrep.1 i hlt hist (by omega) hmat]; dsimp only
        rw [show hist ++ [(OC (log[i]'hlt).1).take (log[i]'hlt).2] = (log.take (i + 1)).map fun p ↦
          (OC p.1).take p.2 by rw [List.take_succ_eq_append_getElem hlt, map_append,
            List.map_singleton]]; exact ih (i + 1) hlt (by omega)
      · have heq : i = log.length := by omega
        subst heq; rw [hs hist, hrep.2 hist (by omega) hmat]
  simpa using hgo M.maxQueries 0 (Nat.zero_le _) (by omega)
structure RawOps where
  (mC mQ mL nC nQ nL : List Bool → ℕ)
  (mS mK nS nK md : List Bool → List Bool)
  (pNC pNQ pNL pIn pB : Polynomial ℕ)
abbrev OpsPT (o : RawOps) : Prop :=
  (PTime idB uU o.mC ∧ PTime idB uU o.mQ ∧ PTime idB uU o.mL) ∧ (PTime idB idB o.mS ∧
  PTime idB idB o.mK) ∧ (PTime idB uU o.nC ∧ PTime idB uU o.nQ ∧ PTime idB uU o.nL) ∧
  (PTime idB idB o.nS ∧ PTime idB idB o.nK ∧ PTime idB idB o.md)
lemma encSum_inlB {β : Type} (eB : β ↪ List Bool) (a : List Bool) :
    encSum encBits eB (.inl a) = false :: a := rfl
lemma encSum_inr {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool) (b : β) :
    encSum eA eB (.inr b) = true :: eB b := rfl
def defP : List Bool := eP2 (0, 1)
lemma len_defP : defP.length = 2 := by
  unfold defP; rw [encPair_apply]; change (fB (encodeBinaryNat 0) ++ encodeBinaryNat 1).length = 2
  simp [fB, frameBits, encodeBinaryNat_def]
def idxEquiv (mC Tamp kSub maxNC : ℕ) : (Fin 18 × Fin mC) ⊕ (Fin Tamp × Fin kSub × Fin maxNC) ≃
    Fin (18 * mC + Tamp * (kSub * maxNC)) :=
  (Equiv.sumCongr finProdFinEquiv ((((Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))).trans finProdFinEquiv).trans
      (finCongr (Nat.mul_assoc _ _ _)))).trans finSumFinEquiv
def spC (mC Tamp kSub maxNC : ℕ) : (Fin (18 * mC + Tamp * (kSub * maxNC)) → Bool) ≃
    (Fin 18 → Fin mC → Bool) × (Fin Tamp → Fin kSub → Fin maxNC → Bool) :=
  ((Equiv.arrowCongr (idxEquiv mC Tamp kSub maxNC).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodCongr (Equiv.curry _ _ _)
      ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) (Equiv.curry _ _ _))))
lemma spC_outer (mC Tamp kSub maxNC : ℕ) (r : Fin (18 * mC + Tamp * (kSub * maxNC)) → Bool)
    (i : Fin 18) : ((ofFn r).drop (i.val * mC)).take mC =
      ofFn ((spC mC Tamp kSub maxNC r).1 i) := by
  have hle : mC ≤ (ofFn r).length - i.val * mC := by
    rw [length_ofFn]; have := mul_le_mul_right mC i.isLt; rw [succ_mul] at this; omega
  refine List.ext_getElem (by simpa using hle) fun j _ hj2 ↦ ?_
  have hj : j < mC := by simpa using hj2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, spC, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Equiv.curry_apply, idxEquiv]
  congr 1; apply Fin.ext; simp [finSumFinEquiv, finProdFinEquiv, Fin.castAdd]; ring
lemma spC_inner (mC Tamp kSub maxNC : ℕ) (r : Fin (18 * mC + Tamp * (kSub * maxNC)) → Bool)
    (s : Fin Tamp) (j : Fin kSub) : ((ofFn r).drop (18 * mC + (s.val * kSub + j.val) * maxNC)).take
      maxNC = ofFn ((spC mC Tamp kSub maxNC r).2 s j) := by
  have hle : maxNC ≤ (ofFn r).length - (18 * mC + (s.val * kSub + j.val) * maxNC) := by
    rw [length_ofFn]; have h1 : s.val * kSub + j.val + 1 ≤ Tamp * kSub := by
      have := mul_le_mul_right kSub s.isLt; rw [succ_mul] at this; omega
    have h2 := mul_le_mul_right maxNC h1; rw [succ_mul, Nat.mul_assoc] at h2; omega
  refine List.ext_getElem (by simpa using hle) fun u _ hu2 ↦ ?_
  have hu : u < maxNC := by simpa using hu2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, spC, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_snd, Equiv.curry_apply, idxEquiv]
  congr 1; apply Fin.ext; simp [finSumFinEquiv, finProdFinEquiv, Fin.natAdd]; ring
lemma list_finRange_succ_last {α : Type*} (k : ℕ) (f : Fin (k + 1) → α) :
    (finRange (k + 1)).map f = (finRange k).map (fun j ↦ f j.castSucc) ++ [f (Fin.last k)] := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_; have hi : i < k + 1 := by simpa using hi1
  by_cases hlt : i < k
  · simp [getElem_append_left (show i < ((finRange k).map fun j ↦ f j.castSucc).length by
      simpa using hlt)]
  · have : i = k := by omega
    subst this; simp [getElem_append_right, Fin.last]
noncomputable def iAns {β : Type} (encB1 : β × ℕ ↪ List Bool) (OC : List Bool → List Bool)
    (N : β × ℕ → OPC) (kSub maxNC : ℕ) (req : List Bool) (rb : Fin kSub → Fin maxNC → Bool) :
    List Bool := by
  classical exact if hreq : ∃ yq : β × ℕ, encB1 yq = req then (let yq := Classical.choose hreq
    eP2 (aRM ((finRange kSub).map fun j ↦
      (N yq).runAux OC ((ofFn (rb j)).take (N yq).coins) (0, 1) (N yq).maxQueries []))) else defP
lemma iAns_enc {β : Type} (encB1 : β × ℕ ↪ List Bool) (OC : List Bool → List Bool)
    (N : β × ℕ → OPC) (kSub maxNC : ℕ) (yq : β × ℕ) (rb : Fin kSub → Fin maxNC → Bool) :
    iAns encB1 OC N kSub maxNC (encB1 yq) rb = eP2 (aRM ((finRange kSub).map fun j ↦
      (N yq).runAux OC ((ofFn (rb j)).take (N yq).coins) (0, 1) (N yq).maxQueries [])) := by
  classical have hex : ∃ yq', encB1 yq' = encB1 yq := ⟨yq, rfl⟩
  simp only [iAns, hex, ↓reduceDIte]; rw [encB1.injective (Classical.choose_spec hex)]
abbrev In1 := ((List Bool × List Bool) × (List Bool × List Bool)) × ℕ
abbrev eIn1 := eP (eP (eP idB idB) (eP idB idB)) uU
abbrev In2 := ((List Bool × List Bool) × (List Bool × List Bool)) × (ℕ × ℕ)
abbrev eIn2 := eP (eP (eP idB idB) (eP idB idB)) (eP uU uU)
abbrev In3 := ((List Bool × List Bool) × List Bool) × ((ℕ × ℕ) × (List Bool × List Bool))
abbrev eIn3 := eP (eP (eP idB idB) idB) (eP (eP uU uU) (eP idB idB))
abbrev In4 := (List Bool × List Bool) × List Bool
abbrev eIn4 := eP (eP idB idB) idB
def i1Init (u : In1) : S1 := (((0, []), u.2), [])
def iAInit (u : In2) : S1 := (((0, []), u.2.2), [])
def o1Init (u : In3) : S3 := ((((0, []), u.2.1.2), []), u.2.2)
def i1Step (o : RawOps) (xp req ib hr : List Bool) (s : S1) : S1 :=
  if s.1.1.1 ≠ 0 then s else let nIn := fB (fB req ++ ib) ++ s.2; let res := o.nS nIn
    if res.headD false then
      (((2, if res.tail.length ≤ o.pIn.eval req.length then res.tail else defP), s.1.2), s.2)
    else let cap := (o.nK nIn).length
      if s.1.2 < rdc hr (hr.length / 2) then
        (((0, []), s.1.2 + 1), s.2 ++ fB ((extF hr s.1.2).take cap))
      else (((1, res.tail.take (min (o.nL req) (o.pNL.eval (o.mL xp)))), cap), s.2)
def i1Fin (s : S1) : OutRes := if s.1.1.1 = 0 then ((2, defP), s.1.2) else s.1
def i1 (o : RawOps) (u : In1) : OutRes :=
  i1Fin (itS (fun q ↦ i1Step o q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.2)
    i1Init u (min (o.nQ u.1.1.2) (o.pNQ.eval (o.mL u.1.1.1))))
lemma i1_eq (o : RawOps) (u : In1) : i1 o u = i1Fin ((i1Step o u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2)^[
    min (o.nQ u.1.1.2) (o.pNQ.eval (o.mL u.1.1.1))] (((0, []), u.2), [])) :=
  congrArg i1Fin (itS_const
    (fun (u : In1) s ↦ i1Step o u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2 s) i1Init u _)
lemma i1Step_frz (o : RawOps) (xp req ib hr : List Bool) {s : S1} (hs : s.1.1.1 ≠ 0) :
    ∀ m, (i1Step o xp req ib hr)^[m] s = s
  | 0 => rfl | m + 1 => by rw [itSucc', i1Step_frz o xp req ib hr hs m, i1Step]; split_ifs; rfl
lemma i1Step_bd (o : RawOps) {PnK : Polynomial ℕ} (hPnK : ∀ w, (o.nK w).length ≤ PnK.eval w.length)
    (xp req ib hr : List Bool) (cur0 j : ℕ) :
    let s := (i1Step o xp req ib hr)^[j] (((0, []), cur0), [])
    s.1.1.1 ≤ 2 ∧ s.2.length ≤ j * (2 * hr.length + 1) ∧
    (s.1.1.1 ≠ 1 → s.1.2 ≤ max cur0 hr.length ∧ s.1.1.2.length ≤ max (o.pIn.eval req.length) 2) ∧
    (s.1.1.1 = 1 → s.1.1.2.length ≤ o.pNL.eval (o.mL xp) ∧
      s.1.2 ≤ PnK.eval (2 * (2 * req.length + 1 + ib.length) + 1 + j * (2 * hr.length + 1))) := by
  dsimp only; induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨ht, hih, hne1, heq1⟩ := ih; rw [itSucc']
    generalize ((i1Step o xp req ib hr)^[j] (((0, []), cur0), [])) = s at ht hih hne1 heq1 ⊢
    have hih' := hih.trans (mul_le_mul_right _ (le_succ j))
    simp only [i1Step]; split_ifs with ht0 hres hle hcur
    · exact ⟨ht, hih', hne1, fun h1 ↦ ⟨(heq1 h1).1,
        (heq1 h1).2.trans (pEm PnK (Nat.add_le_add_left (mul_le_mul_right _ (le_succ j)) _))⟩⟩
    · exact ⟨by dsimp; omega, hih', fun _ ↦ ⟨(hne1 (by omega)).1, hle.trans (le_max_left _ _)⟩,
        fun h ↦ by cases h⟩
    · exact ⟨by dsimp; omega, hih', fun _ ↦ ⟨(hne1 (by omega)).1, by
        dsimp; rw [len_defP]; exact le_max_right _ _⟩, fun h ↦ by cases h⟩
    · have hdc : rdc hr (hr.length / 2) ≤ hr.length :=
        (rawDelimCount_le hr (hr.length / 2)).trans (Nat.div_le_self _ _)
      have hla : (s.2 ++ fB ((extF hr s.1.2).take (o.nK (fB (fB req ++ ib) ++ s.2)).length)).length
          ≤ (j + 1) * (2 * hr.length + 1) := by
        rw [length_append, len_fB, Nat.add_mul, one_mul]
        have := (length_take_le' (o.nK (fB (fB req ++ ib) ++ s.2)).length (extF hr s.1.2)).trans
          (len_extF_le hr s.1.2); omega
      exact ⟨by dsimp; omega, hla, fun _ ↦ ⟨by dsimp; omega, by simp⟩, fun h ↦ by cases h⟩
    · have hnl : (fB (fB req ++ ib) ++ s.2).length ≤ 2 * (2 * req.length + 1 + ib.length) + 1 +
          (j + 1) * (2 * hr.length + 1) := by
        rw [length_append, len_fB, length_append, len_fB, Nat.add_mul, one_mul]; omega
      exact ⟨by dsimp; omega, hih', fun h ↦ absurd rfl h,
        fun _ ↦ ⟨(length_take_le _ _).trans (min_le_right _ _), (hPnK _).trans (pEm PnK hnl)⟩⟩
lemma i1_bd (o : RawOps) (ho : OpsPT o) (u : In1) :
    ((i1 o u).1.1 ≠ 1 → (i1 o u).2 ≤ max u.2 u.1.2.2.length ∧
      (i1 o u).1.2.length ≤ max (o.pIn.eval u.1.1.2.length) 2) ∧
    ((i1 o u).1.1 = 1 → (i1 o u).1.2.length ≤ o.pNL.eval (o.mL u.1.1.1)) := by
  obtain ⟨PnK, hPnK⟩ := eLen ho.2.2.2.2.1; simp only [idB, id_eq] at hPnK
  have hb := i1Step_bd o hPnK u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2 u.2
    (min (o.nQ u.1.1.2) (o.pNQ.eval (o.mL u.1.1.1)))
  rw [i1_eq]; dsimp only [i1Fin]; split_ifs with h0
  · exact ⟨fun _ ↦ ⟨(hb.2.2.1 (by rw [h0]; decide)).1, by
      dsimp; rw [len_defP]; exact le_max_right _ _⟩, fun h ↦ by cases h⟩
  · exact ⟨hb.2.2.1, fun h1 ↦ (hb.2.2.2 h1).1⟩
lemma pt_i1 (o : RawOps) (ho : OpsPT o) : PTime eIn1 eOR (i1 o) := by
  obtain ⟨PmL, hPmL⟩ := eLenU ho.1.2.2
  obtain ⟨PnK, hPnK⟩ := eLen ho.2.2.2.2.1; simp only [idB, id_eq] at hPnK
  have hxp : PTime eIn1 idB (fun u : In1 ↦ u.1.1.1) := p111
  have hreq : PTime eIn1 idB (fun u : In1 ↦ u.1.1.2) := p112
  have hstep : PTime (eP (eP eIn1 uU) eS1) eS1
      (fun q ↦ i1Step o q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.2) := by
    have hu : PTime (eP (eP eIn1 uU) eS1) eIn1 (fun q ↦ q.1.1) := p11
    have hs : PTime (eP (eP eIn1 uU) eS1) eS1 (fun q ↦ q.2) := psnd
    have hxp' := hu.comp hxp; have hreq' := hu.comp hreq; have hhr' := hu.comp (p12.comp psnd)
    have hcur := hs.comp p12; have hih := hs.comp psnd
    have hnIn := papp ((papp (hreq'.comp pFB) (hu.comp (p12.comp pfst))).comp pFB) hih
    have hres := hnIn.comp ho.2.2.2.1; have htl := hres.comp computableInPolyTime_list_tail
    have hcap := plen (hnIn.comp ho.2.2.2.2.1)
    exact (cIte (peq (hs.comp p111) (pconst 0)) (cIte (hres.comp computableInPolyTime_list_headD)
      ((((pcU 2).prodMk (cIte (ple (plen htl) (pEval (plen hreq') o.pIn)) htl
        (pconst defP))).prodMk hcur).prodMk hih)
      (cIte (plt hcur (pRdc hhr')) ((((pcU 0).prodMk (pcB [])).prodMk (padd hcur (pconst 1))).prodMk
        (papp hih ((pTake (pExt hhr' hcur) hcap).comp pFB)))
        ((((pcU 1).prodMk (pTake htl (pMin (hreq'.comp ho.2.2.1.2.2)
          (pEval (hxp'.comp ho.1.2.2) o.pNL)))).prodMk hcap).prodMk hih))) hs).of_eq
      fun ⟨⟨_, _⟩, s⟩ ↦ by
        rw [i1Step]; dsimp only [Function.comp_apply, id_eq]; simp only [decide_eq_true_eq]
        by_cases h0 : s.1.1.1 = 0 <;> simp [h0]
  let Pmq := o.pNQ.comp PmL; let Pnl := o.pNL.comp PmL
  let PnIn := pC 6 * pX + pC 3 + Pmq * (pC 2 * pX + pC 1)
  let B1 := pC 2 * (pC 4 + o.pIn + Pnl + pX + PnK.comp PnIn + Pmq * (pC 2 * pX + pC 1)) + pC 16
  have hiter := pt_iterEnc decS1_encS1 pt_encS1 pt_decS1 (pMin (hreq.comp ho.2.2.1.2.1)
      (pEval (hxp.comp ho.1.2.2) o.pNQ)) (show PTime eIn1 eS1 i1Init from
        (((pcU 0).prodMk (pcB [])).prodMk psnd).prodMk (pcB [])) hstep B1 fun u j hj ↦ by
    rw [itS_const (f := fun (u : In1) s ↦ i1Step o u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2 s), len_encS1]
    rcases u with ⟨⟨⟨xp, req⟩, ⟨ib, hr⟩⟩, cur0⟩; dsimp only [i1Init]
    have hb := i1Step_bd o hPnK xp req ib hr cur0 j
    set s := (i1Step o xp req ib hr)^[j] (((0, []), cur0), [])
    set L := (eIn1 (((xp, req), (ib, hr)), cur0)).length
    have hL : L = xp.length + req.length + ib.length + hr.length + cur0 := by
      simp [L, idB, uU, length_encodeProdList, id_eq]; omega
    have hj_le : j ≤ Pmq.eval L :=
      hj.trans ((min_le_right _ _).trans (pEmC o.pNQ PmL ((hPmL xp).trans (pEm PmL (by omega)))))
    have hih_le : s.2.length ≤ Pmq.eval L * (2 * L + 1) :=
      hb.2.1.trans (Nat.mul_le_mul hj_le (by omega))
    have hnl_le : o.pNL.eval (o.mL xp) ≤ Pnl.eval L :=
      pEmC o.pNL PmL ((hPmL xp).trans (pEm PmL (by omega)))
    have hpinn_le : o.pIn.eval req.length ≤ o.pIn.eval L := pEm o.pIn (by omega)
    have hpc_le : PnK.eval (2 * (2 * req.length + 1 + ib.length) + 1 + j * (2 * hr.length + 1)) ≤
        (PnK.comp PnIn).eval L := pEmC PnK PnIn (by
      have := Nat.mul_le_mul hj_le (show 2 * hr.length + 1 ≤ 2 * L + 1 by omega)
      simp [PnIn, pC, pX]; omega)
    have hpc : s.1.1.2.length + s.1.2 ≤ o.pIn.eval L + Pnl.eval L + 2 + L +
        (PnK.comp PnIn).eval L := by
      by_cases h1 : s.1.1.1 = 1 <;> [have := hb.2.2.2 h1; have := hb.2.2.1 h1] <;> omega
    have := hb.1; simp [B1, pC, pX, eval_comp] at hpc ⊢; omega
  exact (cIte (peq (hiter.comp p111) (pconst 0))
    (((pcU 2).prodMk (pconst defP)).prodMk (hiter.comp p12)) (hiter.comp pfst)).of_eq fun u ↦ by
      dsimp only [i1, i1Fin]; split_ifs <;> simp_all
def sliceIn (o : RawOps) (xp req bs : List Bool) (cL j : ℕ) : List Bool :=
  (bs.drop (18 * o.mC xp + (cL * (6 * (18 * o.mQ xp + 4)) + j) * o.pNC.eval (o.mL xp))).take
    (min (o.nC req) (o.pNC.eval (o.mL xp)))
def iAStep (o : RawOps) (q : (In2 × ℕ) × S1) : S1 :=
  if q.2.1.1.1 ≠ 0 then q.2 else
    let r := i1 o (((q.1.1.1.1.1, q.1.1.1.1.2),
      (sliceIn o q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.2.1 q.1.2, q.1.1.1.2.2)), q.2.1.2)
    if r.1.1 = 1 then (r, q.2.2) else (((0, []), r.2), q.2.2 ++ fB r.1.2)
def iAFin (o : RawOps) (req : List Bool) (s : S1) : OutRes :=
  if s.1.1.1 = 1 then s.1 else let ans := o.md s.2
  ((2, if ans.length ≤ o.pB.eval req.length then ans else defP), s.1.2)
def iA (o : RawOps) (u : In2) : OutRes :=
  iAFin o u.1.1.2 (itS (iAStep o) iAInit u (6 * (18 * o.mQ u.1.1.1 + 4)))
lemma iAStep_tag (o : RawOps) (u : In2) : ∀ m, (itS (iAStep o) iAInit u m).1.1.1 ≤ 1
  | 0 => Nat.zero_le _ | m + 1 => by
      rw [itS]; have ihm := iAStep_tag o u m; generalize itS (iAStep o) iAInit u m = s' at ihm ⊢
      rw [iAStep]; by_cases hz : s'.1.1.1 = 0
      · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]; split_ifs with hr1 <;> dsimp <;> omega
      · simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]; exact ihm
lemma iAStep_bd (o : RawOps) (ho : OpsPT o) {Pi1 : Polynomial ℕ}
    (hPi1 : ∀ u, (eOR (i1 o u)).length ≤ Pi1.eval (eIn1 u).length) (u : In2) (rem : ℕ) :
    let (((xp, req), (bs, hr)), (_, cur0)) := u; let s := itS (iAStep o) iAInit u rem
    s.1.1.1 ≤ 1 ∧ s.2.length ≤ rem * (2 * (o.pIn.eval req.length + 2) + 1) ∧
    (s.1.1.1 = 0 → s.1.2 ≤ max cur0 hr.length) ∧
    (s.1.1.1 = 1 → s.1.1.2.length ≤ o.pNL.eval (o.mL xp)) ∧ s.1.1.2.length + s.1.2 ≤
      max cur0 hr.length + Pi1.eval (xp.length + req.length + bs.length + hr.length +
        max cur0 hr.length) := by
  rcases u with ⟨⟨⟨xp, req⟩, ⟨bs, hr⟩⟩, ⟨cL, cur0⟩⟩; dsimp only; induction rem with
  | zero => simp [itS, iAInit]; omega
  | succ rem ih =>
    obtain ⟨ht, ha, h0, h1, hp⟩ := ih; rw [itS]
    generalize itS (iAStep o) iAInit (((xp, req), (bs, hr)), (cL, cur0)) rem = s at ht ha h0 h1 hp ⊢
    simp only [iAStep]; split_ifs with ht0 hr1
    · exact ⟨ht, ha.trans (mul_le_mul_right _ (le_succ rem)), fun h ↦ absurd h ht0, h1, hp⟩
    · have hin : (eIn1 (((xp, req), (sliceIn o xp req bs cL rem, hr)), s.1.2)).length ≤
          xp.length + req.length + bs.length + hr.length + max cur0 hr.length := by
        have : (sliceIn o xp req bs cL rem).length ≤ bs.length :=
          (length_take_le' _ _).trans (by simp)
        have := h0 (not_not.mp ht0)
        simp only [eIn1, idB, uU, length_encodeProdList, length_unaryUnit, id_eq]; omega
      have hpi := (hPi1 _).trans (pEm Pi1 hin)
      simp only [eOR, idB, uU, length_encodeProdList, length_unaryUnit, id_eq] at hpi
      exact ⟨by dsimp; omega, ha.trans (mul_le_mul_right _ (le_succ rem)),
        (fun h ↦ by dsimp at h; omega), fun _ ↦ (i1_bd o ho _).2 hr1, by dsimp; omega⟩
    · have hdb := (i1_bd o ho _).1 hr1; dsimp only at hdb; have hc0 := h0 (not_not.mp ht0)
      have ha' : (s.2 ++ fB (i1 o (((xp, req), (sliceIn o xp req bs cL rem, hr)),
          s.1.2)).1.2).length ≤ (rem + 1) * (2 * (o.pIn.eval req.length + 2) + 1) := by
        rw [length_append, len_fB, Nat.add_mul, one_mul]; have := hdb.2; omega
      exact ⟨Nat.zero_le _, ha', fun _ ↦ by dsimp; have := hdb.1; omega, (fun h ↦ by cases h),
        by dsimp; have := hdb.1; omega⟩
lemma iA_bd (o : RawOps) (ho : OpsPT o) (u : In2) :
    ((iA o u).1.1 ≠ 1 → (iA o u).2 ≤ max u.2.2 u.1.2.2.length ∧
      (iA o u).1.2.length ≤ max (o.pB.eval u.1.1.2.length) 2) ∧
    ((iA o u).1.1 = 1 → (iA o u).1.2.length ≤ o.pNL.eval (o.mL u.1.1.1)) := by
  obtain ⟨Pi1, hPi1⟩ := eLen (pt_i1 o ho)
  have hb := iAStep_bd o ho hPi1 u (6 * (18 * o.mQ u.1.1.1 + 4)); simp only [iA, iAFin]
  generalize itS (iAStep o) iAInit u (6 * (18 * o.mQ u.1.1.1 + 4)) = s at hb ⊢
  by_cases h1 : s.1.1.1 = 1
  · simp only [h1, ↓reduceIte]; exact ⟨fun h ↦ absurd rfl h, fun _ ↦ hb.2.2.2.1 h1⟩
  · simp only [h1, ↓reduceIte]; refine ⟨fun _ ↦ ⟨hb.2.2.1 (by have := hb.1; omega), ?_⟩,
      fun h ↦ by cases h⟩
    split_ifs with hle; · exact hle.trans (le_max_left _ _)
    · rw [len_defP]; exact le_max_right _ _
lemma pt_iA (o : RawOps) (ho : OpsPT o) : PTime eIn2 eOR (iA o) := by
  have hi1 := pt_i1 o ho; obtain ⟨Pi1, hPi1⟩ := eLen hi1; obtain ⟨PmQ, hPmQ⟩ := eLenU ho.1.2.1
  have hxp : PTime eIn2 idB (fun u : In2 ↦ u.1.1.1) := p111
  have hreq : PTime eIn2 idB (fun u : In2 ↦ u.1.1.2) := p112
  have hkS : PTime eIn2 uU (fun u : In2 ↦ 6 * (18 * o.mQ u.1.1.1 + 4)) :=
    pmul (pconst 6) (padd (pmul (pconst 18) (hxp.comp ho.1.2.1)) (pconst 4))
  have hstep : PTime (eP (eP eIn2 uU) eS1) eS1 (iAStep o) := by
    have hu : PTime (eP (eP eIn2 uU) eS1) eIn2 (fun q ↦ q.1.1) := p11
    have hs : PTime (eP (eP eIn2 uU) eS1) eS1 (fun q ↦ q.2) := psnd
    have hxp' := hu.comp hxp; have hreq' := hu.comp hreq; have hacc := hs.comp psnd
    have hmNC := pEval (hxp'.comp ho.1.2.2) o.pNC
    have hib := pTake (polyTime_list_drop (hu.comp (p12.comp pfst))
      (padd (pmul (pconst 18) (hxp'.comp ho.1.1)) (pmul (padd (pmul (hu.comp p21) (hu.comp hkS))
        p12) hmNC))) (pMin (hreq'.comp ho.2.2.1.1) hmNC)
    have hr := (((hxp'.prodMk hreq').prodMk (hib.prodMk (hu.comp (p12.comp psnd)))).prodMk
      (hs.comp p12)).comp hi1
    exact (cIte (peq (hs.comp p111) (pconst 0)) (cIte (peq (hr.comp p11) (pconst 1))
      (hr.prodMk hacc) ((((pcU 0).prodMk (pcB [])).prodMk (hr.comp psnd)).prodMk
        (papp hacc ((hr.comp p12).comp pFB)))) hs).of_eq fun ⟨⟨u, j⟩, s⟩ ↦ by
      dsimp only [iAStep, sliceIn]; split_ifs <;> simp_all
  let PkS := pC 6 * (pC 18 * PmQ + pC 4)
  let B2 := pC 2 * (pC 1 + Pi1.comp (pC 2 * pX) + pX + PkS * (pC 2 * (o.pIn + pC 2) + pC 1)) + pC 16
  have hiter := pt_iterEnc decS1_encS1 pt_encS1 pt_decS1 hkS (show PTime eIn2 eS1 iAInit from
      (((pcU 0).prodMk (pcB [])).prodMk (psnd.comp psnd)).prodMk (pcB [])) hstep B2
      fun u rem hrem ↦ by
    rw [len_encS1]; rcases u with ⟨⟨⟨xp, req⟩, ⟨bs, hr⟩⟩, ⟨cL, cur0⟩⟩
    have hb := iAStep_bd o ho hPi1 (((xp, req), (bs, hr)), (cL, cur0)) rem
    set s := itS (iAStep o) iAInit (((xp, req), (bs, hr)), (cL, cur0)) rem
    set L := (eIn2 (((xp, req), (bs, hr)), (cL, cur0))).length
    have hL : L = xp.length + req.length + bs.length + hr.length + cL + cur0 := by
      simp [L, idB, uU, length_encodeProdList, id_eq]; omega
    have hrl : rem ≤ PkS.eval L := hrem.trans (by
      have := (hPmQ xp).trans (pEm PmQ (by omega : xp.length ≤ L)); simp [PkS, pC]; omega)
    have ha_le : s.2.length ≤ PkS.eval L * (2 * (o.pIn.eval L + 2) + 1) :=
      hb.2.1.trans (Nat.mul_le_mul hrl (by have := pEm o.pIn (by omega : req.length ≤ L); omega))
    have hpi := pEmC Pi1 (pC 2 * pX) (show xp.length + req.length + bs.length + hr.length +
      max cur0 hr.length ≤ (pC 2 * pX).eval L by simp [pC, pX]; omega)
    have := hb.1; have := hb.2.2.2.2; simp [B2, pC, pX, eval_comp] at hpi ⊢; omega
  have hans := (hiter.comp psnd).comp ho.2.2.2.2.2
  exact (cIte (peq (hiter.comp p111) (pconst 1)) (hiter.comp pfst) (((pcU 2).prodMk
    (cIte (ple (plen hans) (pEval (plen hreq) o.pB)) hans (pconst defP))).prodMk
    (hiter.comp p12))).of_eq fun u ↦ by dsimp only [iA, iAFin]; split_ifs <;> simp_all
def o1Step (o : RawOps) (xp bs hr : List Bool) (i : ℕ) (s : S3) : S3 :=
  if s.1.1.1.1 ≠ 0 then s else let ob := (bs.drop (i * o.mC xp)).take (o.mC xp)
    let mIn := fB (fB xp ++ ob) ++ s.1.2; let res := o.mS mIn
    if res.headD false then ((((2, res.tail), s.1.1.2), s.1.2), s.2) else
      let req := res.tail.take (o.mL xp); let capM := (o.mK mIn).length
      let cL := rdc s.2.1 (s.2.1.length / 2); let idx := ffLt cL fun t ↦ extF s.2.1 t == req
      if idx < cL then ((((0, []), s.1.1.2), s.1.2 ++ fB ((extF s.2.2 idx).take capM)), s.2)
      else if cL < 18 * o.mQ xp then let r := iA o (((xp, req), (bs, hr)), (cL, s.1.1.2))
        if r.1.1 = 1 then ((r, s.1.2), s.2) else ((((0, []), r.2),
          s.1.2 ++ fB (r.1.2.take capM)), (s.2.1 ++ frame1 req, s.2.2 ++ frame1 r.1.2))
      else ((((2, defP), s.1.1.2), s.1.2), s.2)
def o1Fin (s : S3) : OutRes × (List Bool × List Bool) :=
  (if s.1.1.1.1 = 0 then ((2, defP), s.1.1.2) else s.1.1, s.2)
def o1 (o : RawOps) (u : In3) : OutRes × (List Bool × List Bool) := o1Fin (itS
  (fun q ↦ o1Step o q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2.1.1 q.2) o1Init u (o.mQ u.1.1.1))
lemma o1_eq (o : RawOps) (u : In3) : o1 o u = o1Fin ((o1Step o u.1.1.1 u.1.1.2 u.1.2
    u.2.1.1)^[o.mQ u.1.1.1] ((((0, []), u.2.1.2), []), u.2.2)) :=
  congrArg o1Fin (itS_const (fun (u : In3) s ↦ o1Step o u.1.1.1 u.1.1.2 u.1.2 u.2.1.1 s) o1Init u _)
lemma o1Step_frz (o : RawOps) (xp bs hr : List Bool) (i : ℕ) {s : S3} (hs : s.1.1.1.1 ≠ 0) :
    ∀ m, (o1Step o xp bs hr i)^[m] s = s
  | 0 => rfl | m + 1 => by rw [itSucc', o1Step_frz o xp bs hr i hs m, o1Step]; split_ifs; rfl
def oM (vL Bv k : ℕ) : ℕ := vL + k * (2 * Bv + 4)
def oH (vL Bv k : ℕ) : ℕ := k * (2 * (oM vL Bv k + Bv) + 1)
lemma o1Step_bd (o : RawOps) (ho : OpsPT o) {PiA PmS : Polynomial ℕ}
    (hPiA : ∀ u, (eOR (iA o u)).length ≤ PiA.eval (eIn2 u).length)
    (hPmS : ∀ w, (o.mS w).length ≤ PmS.eval w.length) (xp bs hr : List Bool) (i cur0 : ℕ)
    (cK0 cV0 : List Bool) (j : ℕ) :
    let mL := o.mL xp; let Bv := o.pB.eval mL + 2
    let s := (o1Step o xp bs hr i)^[j] ((((0, []), cur0), []), (cK0, cV0))
    s.1.1.1.1 ≤ 2 ∧ s.2.1.length ≤ cK0.length + j * (2 * mL + 4) ∧ s.2.2.length ≤ oM cV0.length Bv j
    ∧ s.1.2.length ≤ oH cV0.length Bv j ∧ (s.1.1.1.1 = 0 → s.1.1.2 ≤ max cur0 hr.length) ∧
    s.1.1.1.2.length + s.1.1.2 ≤ max cur0 hr.length +
      PiA.eval (xp.length + mL + bs.length + hr.length + 18 * o.mQ xp + max cur0 hr.length) +
      PmS.eval (2 * (2 * xp.length + 1 + bs.length) + 1 + oH cV0.length Bv j) + 2 := by
  dsimp only; set mL := o.mL xp; set Bv := o.pB.eval mL + 2; induction j with
  | zero => simp [oM, oH]; omega
  | succ j ih =>
    obtain ⟨ht, hcK, hcV, hoh, hcur, hp⟩ := ih; rw [itSucc']
    generalize ((o1Step o xp bs hr i)^[j] ((((0, []), cur0), []), (cK0, cV0))) = s
      at ht hcK hcV hoh hcur hp ⊢
    have hMj : oM cV0.length Bv j ≤ oM cV0.length Bv (j + 1) := by
      simp only [oM, Nat.add_mul, one_mul]; omega
    have hohm : oH cV0.length Bv j ≤ oH cV0.length Bv (j + 1) :=
      Nat.mul_le_mul (le_succ j) (by omega)
    have hPmM := pEm PmS (show 2 * (2 * xp.length + 1 + bs.length) + 1 + oH cV0.length Bv j ≤
      2 * (2 * xp.length + 1 + bs.length) + 1 + oH cV0.length Bv (j + 1) by omega)
    have hK : s.2.1.length ≤ cK0.length + (j + 1) * (2 * mL + 4) :=
      hcK.trans (by rw [Nat.add_mul, one_mul]; omega)
    have hV : s.2.2.length ≤ oM cV0.length Bv (j + 1) := hcV.trans hMj
    have hmul : oH cV0.length Bv j ≤ j * (2 * (oM cV0.length Bv (j + 1) + Bv) + 1) :=
      mul_le_mul_left j (by omega)
    set ob := (bs.drop (i * o.mC xp)).take (o.mC xp); set mIn := fB (fB xp ++ ob) ++ s.1.2
    set req := (o.mS mIn).tail.take mL; set cL := rdc s.2.1 (s.2.1.length / 2)
    simp only [o1Step]; split_ifs with ht0 hres hidx hcl hr1
    · exact ⟨ht, hK, hV, hoh.trans hohm, fun h ↦ absurd h ht0, by omega⟩
    · have hmIn : mIn.length ≤ 2 * (2 * xp.length + 1 + bs.length) + 1 +
          oH cV0.length Bv (j + 1) := by
        have : ob.length ≤ bs.length := (length_take_le' _ _).trans (by simp)
        rw [length_append, len_fB, length_append, len_fB]; omega
      have hms := (show (o.mS mIn).tail.length ≤ (o.mS mIn).length by simp).trans
        ((hPmS mIn).trans (pEm PmS hmIn))
      dsimp only [mIn, ob] at hms; have := hcur (not_not.mp ht0)
      exact ⟨by dsimp; omega, hK, hV, hoh.trans hohm, (fun h ↦ by cases h), by dsimp; omega⟩
    · set ans := extF s.2.2 (ffLt cL fun t ↦ extF s.2.1 t == req)
      have hoh' : (s.1.2 ++ fB (ans.take (o.mK mIn).length)).length ≤ oH cV0.length Bv (j + 1) := by
        rw [oH, length_append, len_fB, Nat.add_mul, one_mul]
        have := (length_take_le' (o.mK mIn).length ans).trans ((len_extF_le _ _).trans hcV); omega
      exact ⟨Nat.zero_le _, hK, hV, hoh', fun _ ↦ hcur (not_not.mp ht0),
        by dsimp; have := hcur (not_not.mp ht0); omega⟩
    · have hin : (eIn2 (((xp, req), (bs, hr)), (cL, s.1.1.2))).length ≤
          xp.length + mL + bs.length + hr.length + 18 * o.mQ xp + max cur0 hr.length := by
        have : req.length ≤ mL := length_take_le _ _; have := hcur (not_not.mp ht0)
        simp only [eIn2, idB, uU, length_encodeProdList, length_unaryUnit, id_eq]; omega
      have hpi := (hPiA (((xp, req), (bs, hr)), (cL, s.1.1.2))).trans (pEm PiA hin)
      generalize iA o (((xp, req), (bs, hr)), (cL, s.1.1.2)) = rA at hr1 hpi ⊢
      simp only [eOR, idB, uU, length_encodeProdList, length_unaryUnit, id_eq] at hpi
      exact ⟨by dsimp; omega, hK, hV, hoh.trans hohm, (fun h ↦ by dsimp at h; omega), by
        dsimp; omega⟩
    · have hdb := (iA_bd o ho _).1 hr1
      generalize iA o (((xp, req), (bs, hr)), (cL, s.1.1.2)) = r at hdb ⊢
      have hdb1 : r.2 ≤ max s.1.1.2 hr.length := hdb.1
      have hdb2 : r.1.2.length ≤ max (o.pB.eval req.length) 2 := hdb.2
      have hrq : req.length ≤ mL := length_take_le _ _
      have hrl : r.1.2.length ≤ Bv := hdb2.trans (by have := pEm o.pB hrq; omega)
      have hcK' : (s.2.1 ++ frame1 req).length ≤ cK0.length + (j + 1) * (2 * mL + 4) := by
        rw [length_append, len_frame1, Nat.add_mul, one_mul]; omega
      have hcV' : (s.2.2 ++ frame1 r.1.2).length ≤ oM cV0.length Bv (j + 1) := by
        simp only [oM] at hcV ⊢; rw [length_append, len_frame1, Nat.add_mul, one_mul]; omega
      have hoh' : (s.1.2 ++ fB (r.1.2.take (o.mK mIn).length)).length ≤
          oH cV0.length Bv (j + 1) := by
        rw [oH, length_append, len_fB, Nat.add_mul, one_mul]
        have := (length_take_le' (o.mK mIn).length r.1.2).trans hrl; omega
      have := hcur (not_not.mp ht0)
      exact ⟨Nat.zero_le _, hcK', hcV', hoh', fun _ ↦ by dsimp; omega, by dsimp; omega⟩
    · exact ⟨by dsimp; omega, hK, hV, hoh.trans hohm, (fun h ↦ by cases h),
        by dsimp; rw [len_defP]; have := hcur (not_not.mp ht0); omega⟩
lemma pt_o1 (o : RawOps) (ho : OpsPT o) : PTime eIn3 (eP eOR (eP idB idB)) (o1 o) := by
  have hiA := pt_iA o ho; obtain ⟨PiA, hPiA⟩ := eLen hiA
  obtain ⟨PmS, hPmS⟩ := eLen ho.2.1.1; simp only [idB, id_eq] at hPmS
  obtain ⟨PmQ, hPmQ⟩ := eLenU ho.1.2.1; obtain ⟨PmL, hPmL⟩ := eLenU ho.1.2.2
  have hxp : PTime eIn3 idB (fun u : In3 ↦ u.1.1.1) := p111
  have hstep : PTime (eP (eP eIn3 uU) eS3) eS3
      (fun q ↦ o1Step o q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2.1.1 q.2) := by
    have hu : PTime (eP (eP eIn3 uU) eS3) eIn3 (fun q ↦ q.1.1) := p11
    have hs : PTime (eP (eP eIn3 uU) eS3) eS3 (fun q ↦ q.2) := psnd
    have hxp' := hu.comp hxp; have hbs' := hu.comp p112; have hcur := hs.comp p112
    have hoh := hs.comp p12; have hcK := hs.comp p21; have hcV := hs.comp (psnd.comp psnd)
    have hcKV := hs.comp psnd; have hmC' := hxp'.comp ho.1.1
    have hmIn := papp ((papp (hxp'.comp pFB)
      (pTake (polyTime_list_drop hbs' (pmul (hu.comp (p21.comp pfst)) hmC')) hmC')).comp pFB) hoh
    have hres := hmIn.comp ho.2.1.1; have htl := hres.comp computableInPolyTime_list_tail
    have hreq := pTake htl (hxp'.comp ho.1.2.2); have hcapM := plen (hmIn.comp ho.2.1.2)
    have hcL := pRdc hcK
    have hidx := computableInPolyTime_findFirst_lt hcL
      (pt_bits_beq (pExt (pfst.comp hcK) psnd) (pfst.comp hreq))
    have hr := (((hxp'.prodMk hreq).prodMk (hbs'.prodMk (hu.comp p12))).prodMk
      (hcL.prodMk hcur)).comp hiA
    exact (cIte (peq (hs.comp (p111.comp pfst)) (pconst 0))
      (cIte (hres.comp computableInPolyTime_list_headD)
        (((((pcU 2).prodMk htl).prodMk hcur).prodMk hoh).prodMk hcKV)
      (cIte (plt hidx hcL) (((((pcU 0).prodMk (pcB [])).prodMk hcur).prodMk
        (papp hoh ((pTake (pExt hcV hidx) hcapM).comp pFB))).prodMk hcKV)
      (cIte (plt hcL (pmul (pconst 18) (hxp'.comp ho.1.2.1)))
        (cIte (peq (hr.comp p11) (pconst 1)) ((hr.prodMk hoh).prodMk hcKV)
          (((((pcU 0).prodMk (pcB [])).prodMk (hr.comp psnd)).prodMk
            (papp hoh ((pTake (hr.comp p12) hcapM).comp pFB))).prodMk
            ((papp hcK (hreq.comp pF1)).prodMk (papp hcV ((hr.comp p12).comp pF1)))))
        (((((pcU 2).prodMk (pcB defP)).prodMk hcur).prodMk hoh).prodMk hcKV)))) hs).of_eq
      fun ⟨⟨_, _⟩, s⟩ ↦ by
        rw [o1Step]; dsimp only [Function.comp_apply, id_eq]; simp only [decide_eq_true_eq]
        by_cases h0 : s.1.1.1.1 = 0 <;> simp [h0]
  let PBv := o.pB.comp PmL + pC 2; let PcK := pX + PmQ * (pC 2 * PmL + pC 4)
  let PcV := pX + PmQ * (pC 2 * PBv + pC 4); let Poh := PmQ * (pC 2 * (PcV + PBv) + pC 1)
  let PiA' := PiA.comp (pC 4 * pX + PmL + pC 18 * PmQ)
  let PmS' := PmS.comp (pC 6 * pX + pC 3 + Poh) + pC 2
  let B3 := pC 2 * (pC 2 + PiA' + PmS' + pX + Poh + PcK + PcV) + pC 24
  have hiter := pt_iterEnc decS3_encS3 pt_encS3 pt_decS3 (hxp.comp ho.1.2.1)
      (show PTime eIn3 eS3 o1Init from ((((pcU 0).prodMk (pcB [])).prodMk (p21.comp psnd)).prodMk
        (pcB [])).prodMk (psnd.comp psnd)) hstep B3 fun u j hj ↦ by
    rw [itS_const (f := fun (u : In3) s ↦ o1Step o u.1.1.1 u.1.1.2 u.1.2 u.2.1.1 s), len_encS3]
    rcases u with ⟨⟨⟨xp, bs⟩, hr⟩, ⟨⟨i, cur0⟩, ⟨cK0, cV0⟩⟩⟩; dsimp only [o1Init]
    have hb := o1Step_bd o ho hPiA hPmS xp bs hr i cur0 cK0 cV0 j
    set s := (o1Step o xp bs hr i)^[j] ((((0, []), cur0), []), (cK0, cV0))
    set L := (eIn3 (((xp, bs), hr), ((i, cur0), (cK0, cV0)))).length
    have hL : L = xp.length + bs.length + hr.length + i + cur0 + cK0.length + cV0.length := by
      simp [L, idB, uU, length_encodeProdList, id_eq]; omega
    have hmQ : o.mQ xp ≤ PmQ.eval L := (hPmQ xp).trans (pEm PmQ (by omega))
    have hj_le : j ≤ PmQ.eval L := hj.trans hmQ
    have hmL : o.mL xp ≤ PmL.eval L := (hPmL xp).trans (pEm PmL (by omega))
    have hBv : o.pB.eval (o.mL xp) + 2 ≤ PBv.eval L := by
      have := pEm o.pB hmL; simp [PBv, pC]; omega
    have hmulV := Nat.mul_le_mul hj_le (show 2 * (o.pB.eval (o.mL xp) + 2) + 4 ≤
      2 * PBv.eval L + 4 by omega)
    have hcK : s.2.1.length ≤ PcK.eval L := hb.2.1.trans (by
      have := Nat.mul_le_mul hj_le (show 2 * o.mL xp + 4 ≤ 2 * PmL.eval L + 4 by omega)
      simp [PcK, pC, pX]; omega)
    have hcV : s.2.2.length ≤ PcV.eval L := hb.2.2.1.trans (by simp [oM, PcV, pC, pX]; omega)
    have hohB : oH cV0.length (o.pB.eval (o.mL xp) + 2) j ≤ Poh.eval L := by
      have : oM cV0.length (o.pB.eval (o.mL xp) + 2) j ≤ PcV.eval L := by
        simp [oM, PcV, pC, pX]; omega
      rw [oH]; simp only [Poh, pC, eval_add, eval_mul, eval_C]
      exact Nat.mul_le_mul hj_le (by omega)
    have hoh := hb.2.2.2.1.trans hohB; have htag := hb.1
    have hpiA := pEmC PiA (pC 4 * pX + PmL + pC 18 * PmQ) (show xp.length + o.mL xp + bs.length +
      hr.length + 18 * o.mQ xp + max cur0 hr.length ≤ (pC 4 * pX + PmL + pC 18 * PmQ).eval L by
      simp [pC, pX]; omega)
    have hpmS := pEm PmS (show 2 * (2 * xp.length + 1 + bs.length) + 1 +
      oH cV0.length (o.pB.eval (o.mL xp) + 2) j ≤ 6 * L + 3 + Poh.eval L by omega)
    have hp := hb.2.2.2.2.2; simp [B3, PiA', PmS', pC, pX, eval_comp] at hpiA ⊢; omega
  exact ((cIte (peq (hiter.comp (p111.comp pfst)) (pconst 0))
    (((pcU 2).prodMk (pcB defP)).prodMk (hiter.comp p112)) (hiter.comp p11)).prodMk
    (hiter.comp psnd)).of_eq fun u ↦ by dsimp only [o1, o1Fin]; split_ifs <;> simp_all
def oAllAux (o : RawOps) (u : In4) : ℕ → ℕ → (List Bool × List Bool) → ℕ → OutRes
  | 0, _, _, cur => ((2, []), cur)
  | rem + 1, i, c, cur => let res := o1 o (u, ((i, cur), c))
    if res.1.1.1 = 1 then res.1 else let rest := oAllAux o u rem (i + 1) res.2 res.1.2
      if rest.1.1 = 1 then rest else ((2, fB res.1.1.2 ++ rest.1.2), rest.2)
def oAll (o : RawOps) (u : In4) : OutRes :=
  let r := oAllAux o u 18 0 ([], []) 0; if r.1.1 = 1 then r else ((2, o.md r.1.2), r.2)
lemma pt_oAllAux (o : RawOps) (ho : OpsPT o) :
    ∀ rem, PTime eIn3 eOR (fun q : In3 ↦ oAllAux o q.1 rem q.2.1.1 q.2.2 q.2.1.2)
  | 0 => (((pcU 2).prodMk (pcB [])).prodMk (p21.comp psnd)).of_eq fun _ ↦ rfl
  | rem + 1 => by
    have ho1 := pt_o1 o ho; have hr := (pfst.prodMk (((padd (p21.comp pfst) (pconst 1)).prodMk
      (ho1.comp p12)).prodMk (ho1.comp psnd))).comp (pt_oAllAux o ho rem)
    exact (cIte (peq (ho1.comp p111) (pconst 1)) (ho1.comp pfst) (cIte (peq (hr.comp p11)
      (pconst 1)) hr (((pcU 2).prodMk (papp ((ho1.comp p112).comp pFB) (hr.comp p12))).prodMk
        (hr.comp psnd)))).of_eq fun q ↦ by dsimp only [oAllAux]; split_ifs <;> simp_all
lemma pt_oAll (o : RawOps) (ho : OpsPT o) : PTime eIn4 eOR (oAll o) := by
  have ha := ((computableInPolyTime_id eIn4).prodMk (((pcU 0).prodMk (pcU 0)).prodMk
    ((pcB []).prodMk (pcB [])))).comp (pt_oAllAux o ho 18)
  exact (cIte (peq (ha.comp p11) (pconst 1)) ha (((pcU 2).prodMk
    ((ha.comp p12).comp ho.2.2.2.2.2)).prodMk (ha.comp psnd))).of_eq fun u ↦ by
      dsimp only [oAll]; split_ifs <;> simp_all
noncomputable def mkComp {α : Type} (o : RawOps) (eA : α × ℕ ↪ List Bool) (xp : α × ℕ) : OPC where
  coins := 18 * o.mC (eA xp) +
    (18 * o.mQ (eA xp)) * (6 * (18 * o.mQ (eA xp) + 4) * o.pNC.eval (o.mL (eA xp)))
  maxQueries := 18 * o.mQ (eA xp) * (6 * (18 * o.mQ (eA xp) + 4) * o.pNQ.eval (o.mL (eA xp))) + 1
  step bs hist := let r := oAll o ((eA xp, bs), encF hist)
    if r.1.1 = 1 then .inl r.1.2 else .inr (decodePairRaw r.1.2)
  replyCap bs hist := let r := oAll o ((eA xp, bs), encF hist); if r.1.1 = 1 then r.2 else 0
lemma iA_valid {β : Type} (o : RawOps) (eB : β × ℕ ↪ List Bool) (PB : Set β) (N : β × ℕ → OPC)
    (VC : List Bool → Prop) (xp : List Bool) (hnQ : ∀ yq, o.nQ (eB yq) = (N yq).maxQueries)
    (hnL : ∀ yq, o.nL (eB yq) ≤ o.pNL.eval (eB yq).length)
    (hnS : ∀ yq ib ih, o.nS (stepIn (eB yq) ib ih) = encSum encBits eP2 ((N yq).step ib ih))
    (hNv : ∀ y ∈ PB, ∀ q > 0, (N (y, q)).QueriesSatisfy VC)
    (hNq : ∀ yq ib ih qC, ih.length < (N yq).maxQueries → (N yq).step ib ih = .inl qC →
      qC.length ≤ o.nL (eB yq)) {y : β} (hy : y ∈ PB) {q : ℕ} (hq : 0 < q)
    (hlr : (eB (y, q)).length ≤ o.mL xp) (bs : List Bool) (hist : List (List Bool)) (cL cur0 : ℕ) :
    (iA o (((xp, eB (y, q)), (bs, encF hist)), (cL, cur0))).1.1 = 1 →
    VC (iA o (((xp, eB (y, q)), (bs, encF hist)), (cL, cur0))).1.2 := by
  have hi1 : ∀ ib k ih cur, ih.length + k ≤ (N (y, q)).maxQueries →
      (i1Fin ((i1Step o xp (eB (y, q)) ib (encF hist))^[k] (((0, []), cur), eLB ih))).1.1 = 1 →
      VC (i1Fin ((i1Step o xp (eB (y, q)) ib (encF hist))^[k] (((0, []), cur), eLB ih))).1.2 := by
    intro ib k; induction k with
    | zero => intro _ _ _ h1; simp [i1Fin] at h1
    | succ k ihk =>
      intro ih cur hk; have hnl := (hnL (y, q)).trans (pEm o.pNL hlr)
      rw [itSucc]; cases hns : (N (y, q)).step ib ih with
      | inr ab =>
        rw [i1Step]; dsimp only; rw [stepIn_eq, hnS (y, q) ib ih, hns, encSum_inr]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, headD_cons, tail_cons]
        rw [i1Step_frz o xp (eB (y, q)) ib (encF hist) (by simp) k]; simp [i1Fin]
      | inl qC =>
        have hqC := hNq (y, q) ib ih qC (by omega) hns
        have ht : qC.take (min (o.nL (eB (y, q))) (o.pNL.eval (o.mL xp))) = qC :=
          List.take_of_length_le (by omega)
        rw [i1Step]; dsimp only; rw [stepIn_eq, hnS (y, q) ib ih, hns, encSum_inlB]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, headD_cons, Bool.false_eq_true, tail_cons,
          ht, rawDelimCount_encF, extF_encF, ← eLB_app1]
        by_cases hlt : cur < hist.length
        · simp only [hlt, ↓reduceIte]; exact ihk _ (cur + 1) (by simp; omega)
        · simp only [hlt, ↓reduceIte]; rw [i1Step_frz o xp (eB (y, q)) ib (encF hist) (by simp) k]
          intro _; simp only [i1Fin, one_ne_zero, ↓reduceIte]
          exact hNv y hy q hq ib ih (by omega) qC hns
  have hl : ∀ rem, (itS (iAStep o) iAInit (((xp, eB (y, q)), (bs, encF hist)),
      (cL, cur0)) rem).1.1.1 = 1 → VC (itS (iAStep o) iAInit (((xp, eB (y, q)), (bs, encF hist)),
      (cL, cur0)) rem).1.1.2 := by
    intro rem; induction rem with
    | zero => intro h; simp [itS, iAInit] at h
    | succ rem ih =>
      rw [itS]
      generalize itS (iAStep o) iAInit (((xp, eB (y, q)), (bs, encF hist)), (cL, cur0)) rem = s
        at ih ⊢
      simp only [iAStep]; split_ifs with ht0 hr1; · exact ih
      · intro _; have h1 := hi1 (sliceIn o xp (eB (y, q)) bs cL rem) (min (o.nQ (eB (y, q)))
          (o.pNQ.eval (o.mL xp))) [] s.1.2
          (by rw [List.length_nil, Nat.zero_add, ← hnQ (y, q)]; exact min_le_left _ _)
        rw [encList_nil] at h1; rw [i1_eq] at hr1 ⊢; exact h1 hr1
      · intro h; exact h.elim
  dsimp only [iA, iAFin]
  by_cases h1 : (itS (iAStep o) iAInit (((xp, eB (y, q)), (bs, encF hist)), (cL, cur0))
      (6 * (18 * o.mQ xp + 4))).1.1.1 = 1
  · simp only [h1, ↓reduceIte]; intro _; exact hl _ h1
  · simp only [h1, ↓reduceIte]; intro h; cases h
lemma oAll_inv (o : RawOps) (M : OPC) (xp : List Bool) (hmQ : o.mQ xp = M.maxQueries)
    (hmS : ∀ ob oh, o.mS (stepIn xp ob oh) = encSum encBits eP2 (M.step ob oh))
    (hmd : ∀ xs : List (ℕ × ℕ), o.md (encList eP2 xs) = eP2 (aRM xs)) (P : List Bool → Prop)
    (bs : List Bool) (hist : List (List Bool))
    (hA : ∀ ob oh req cL cur0, oh.length < M.maxQueries → M.step ob oh = .inl req →
      (iA o (((xp, req.take (o.mL xp)), (bs, encF hist)), (cL, cur0))).1.1 = 1 →
      P (iA o (((xp, req.take (o.mL xp)), (bs, encF hist)), (cL, cur0))).1.2) :
    let r := oAll o ((xp, bs), encF hist)
    (r.1.1 = 1 → P r.1.2) ∧ (r.1.1 ≠ 1 → ∃ ab, r.1.2 = eP2 ab) := by
  have ho1 : ∀ i k oh cur0 cK cV, oh.length + k ≤ M.maxQueries →
      let r := (o1Fin ((o1Step o xp bs (encF hist) i)^[k] ((((0, []), cur0), eLB oh), (cK, cV)))).1
      (r.1.1 = 1 → P r.1.2) ∧ (r.1.1 ≠ 1 → ∃ ab, r.1.2 = eP2 ab) := by
    intro i k; induction k with
    | zero => intro _ _ _ _ _; exact ⟨fun h ↦ by simp [o1Fin] at h,
        fun _ ↦ ⟨(0, 1), by simp [o1Fin, defP]⟩⟩
    | succ k ihk =>
      intro oh cur0 cK cV hk; dsimp only; rw [itSucc]
      set ob := (bs.drop (i * o.mC xp)).take (o.mC xp); cases hms : M.step ob oh with
      | inr ab =>
        rw [o1Step]; dsimp only; rw [stepIn_eq, hmS ob oh, hms, encSum_inr]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, headD_cons, tail_cons]
        rw [o1Step_frz o xp bs (encF hist) i (by simp) k]
        exact ⟨fun h ↦ by simp [o1Fin] at h, fun _ ↦ ⟨ab, by simp [o1Fin]⟩⟩
      | inl req =>
        let req' := req.take (o.mL xp); let cL := rdc cK (cK.length / 2)
        let idx := ffLt cL fun t ↦ extF cK t == req'
        rw [o1Step]; dsimp only; rw [stepIn_eq, hmS ob oh, hms, encSum_inlB]
        simp only [ne_eq, not_true_eq_false, headD_cons, Bool.false_eq_true, ↓reduceIte,
          tail_cons, ← eLB_app1]
        by_cases hidx : idx < cL
        · simp only [idx, cL, req'] at hidx; simp only [hidx, ↓reduceIte]; exact ihk _ cur0 cK cV
            (by simp; omega)
        · simp only [idx, cL, req'] at hidx; simp only [hidx, ↓reduceIte]
          by_cases hcl : cL < 18 * o.mQ xp
          · simp only [cL] at hcl; simp only [hcl, ↓reduceIte]
            have hPA := hA ob oh req cL cur0 (by omega) hms
            generalize iA o (((xp, req'), (bs, encF hist)), (cL, cur0)) = rA at hPA ⊢
            by_cases hr1 : rA.1.1 = 1
            · simp only [hr1, ↓reduceIte]; rw [o1Step_frz o xp bs (encF hist) i
                (s := ((rA, eLB oh), (cK, cV))) (by dsimp; omega) k]
              simp only [o1Fin, hr1, one_ne_zero, ↓reduceIte]
              exact ⟨fun _ ↦ hPA hr1, fun h ↦ absurd trivial h⟩
            · simp only [hr1, ↓reduceIte]; exact ihk _ rA.2 (cK ++ frame1 req')
                (cV ++ frame1 rA.1.2) (by simp; omega)
          · simp only [cL] at hcl; simp only [hcl, ↓reduceIte]
            rw [o1Step_frz o xp bs (encF hist) i (by simp) k]
            exact ⟨fun h ↦ by simp [o1Fin] at h, fun _ ↦ ⟨(0, 1), by simp [o1Fin, defP]⟩⟩
  have haux : ∀ rem i cKV cur, let r := oAllAux o ((xp, bs), encF hist) rem i cKV cur
      (r.1.1 = 1 → P r.1.2) ∧ (r.1.1 ≠ 1 → ∃ xs : List (ℕ × ℕ), r.1.2 = encList eP2 xs) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _; exact ⟨fun h ↦ by simp [oAllAux] at h, fun _ ↦ ⟨[], (encList_nil _).symm⟩⟩
    | succ rem ih =>
      intro i ⟨cK, cV⟩ cur; have h1 := ho1 i M.maxQueries [] cur cK cV (by simp)
      dsimp only [oAllAux]
      rw [← show (o1 o (((xp, bs), encF hist), ((i, cur), (cK, cV)))).1 = (o1Fin ((o1Step o xp bs
        (encF hist) i)^[M.maxQueries] ((((0, []), cur), eLB []), (cK, cV)))).1 by
        rw [o1_eq, hmQ, encList_nil]] at h1; split_ifs with ha hb
      · exact ⟨fun _ ↦ h1.1 ha, fun h ↦ absurd ha h⟩
      · exact ⟨fun _ ↦ (ih _ _ _).1 hb, fun h ↦ absurd hb h⟩
      · obtain ⟨ab, hab⟩ := h1.2 ha; obtain ⟨xs, hxs⟩ := (ih _ _ _).2 hb
        exact ⟨(fun h ↦ by cases h), fun _ ↦ ⟨ab :: xs, by rw [hab, hxs, encList_cons]⟩⟩
  have h18 := haux 18 0 ([], []) 0; dsimp only [oAll]; split_ifs with h1
  · exact ⟨fun _ ↦ h18.1 h1, fun h ↦ absurd h1 h⟩
  · obtain ⟨xs, hxs⟩ := h18.2 h1; exact ⟨(fun h ↦ by cases h), fun _ ↦ ⟨aRM xs, by rw [hxs, hmd]⟩⟩
structure OpsSpec {β γ : Type} (o : RawOps) (eB : β × ℕ ↪ List Bool) (eC : γ ↪ List Bool)
    (PB : Set β) (PC : Set γ) (h : γ → ℕ) (BC : Polynomial ℕ) (OC : List Bool → List Bool)
    (M : OPC) (N : β × ℕ → OPC) (xp : List Bool) : Prop where
  hOC : IsBoundedValidOracle eC PC h BC OC
  hmC : o.mC xp = M.coins
  hmQ : o.mQ xp = M.maxQueries
  hmS : ∀ ob oh, o.mS (stepIn xp ob oh) = encSum encBits eP2 (M.step ob oh)
  hmK : ∀ ob oh, (o.mK (stepIn xp ob oh)).length = M.replyCap ob oh
  hMv : M.QueriesSatisfy fun req ↦ ∃ y ∈ PB, ∃ q > 0, req = eB (y, q)
  hMq : ∀ ob oh q, oh.length < M.maxQueries → M.step ob oh = .inl q → q.length ≤ o.mL xp
  hnC : ∀ yq, o.nC (eB yq) = (N yq).coins ∧ (N yq).coins ≤ o.pNC.eval (eB yq).length
  hnQ : ∀ yq, o.nQ (eB yq) = (N yq).maxQueries ∧ (N yq).maxQueries ≤ o.pNQ.eval (eB yq).length
  hnL : ∀ yq, o.nL (eB yq) ≤ o.pNL.eval (eB yq).length
  hnS : ∀ yq ib ih, o.nS (stepIn (eB yq) ib ih) = encSum encBits eP2 ((N yq).step ib ih)
  hnK : ∀ yq ib ih, (o.nK (stepIn (eB yq) ib ih)).length = (N yq).replyCap ib ih
  hNv : ∀ y ∈ PB, ∀ q > 0, (N (y, q)).QueriesSatisfy fun qC ↦
    ∃ z ∈ PC, ∃ r > 0, qC = encPair eC encUnary (z, r)
  hNq : ∀ yq ib ih qC, ih.length < (N yq).maxQueries → (N yq).step ib ih = .inl qC →
    qC.length ≤ o.nL (eB yq)
  hNo : ∀ y ∈ PB, ∀ q > 0, ∀ ib ih ab, ib.length = (N (y, q)).coins →
    ih.length < (N (y, q)).maxQueries →
    (∀ w ∈ ih, w.length ≤ BC.eval (o.pNL.eval (eB (y, q)).length)) →
    (N (y, q)).step ib ih = .inr ab → (eP2 ab).length ≤ o.pIn.eval (eB (y, q)).length
  hmd : ∀ xs : List (ℕ × ℕ), o.md (encList eP2 xs) = eP2 (aRM xs)
  hP2 : ∀ n, 2 ≤ o.pIn.eval n
  hBB : ∀ n, o.pIn.eval n + 3 ≤ o.pB.eval n
section ReplaySpec
variable {β γ : Type} {o : RawOps} {eB : β × ℕ ↪ List Bool} {eC : γ ↪ List Bool} {PB : Set β}
  {PC : Set γ} {h : γ → ℕ} {BC : Polynomial ℕ} {OC : List Bool → List Bool} {M : OPC}
  {N : β × ℕ → OPC} {xp : List Bool}
lemma hihW_step (S : OpsSpec o eB eC PB PC h BC OC M N xp) {y : β} (hy : y ∈ PB) {q : ℕ}
    (hq : 0 < q) {ib : List Bool} {ih : List (List Bool)} {qC : List Bool} {cap : ℕ}
    (hlt : ih.length < (N (y, q)).maxQueries) (hst : (N (y, q)).step ib ih = .inl qC)
    (hihW : ∀ w ∈ ih, w.length ≤ BC.eval (o.pNL.eval (eB (y, q)).length)) :
    ∀ w ∈ ih ++ [(OC qC).take cap], w.length ≤ BC.eval (o.pNL.eval (eB (y, q)).length) := by
  have hqC := S.hNq (y, q) ib ih qC hlt hst
  obtain ⟨z, hz, rC, hrC, hqE⟩ := S.hNv y hy q hq ib ih hlt qC hst
  obtain ⟨_, _, hOCe, _, hOCl⟩ := S.hOC z hz rC hrC
  intro w hw; rcases mem_append.1 hw with hw | hw; · exact hihW w hw
  · rw [mem_singleton.1 hw]; refine (length_take_le' _ _).trans ?_; rw [hqE, hOCe]
    exact hOCl.trans (pEm BC (hqE ▸ hqC.trans (S.hnL (y, q))))
lemma nRun_len_le (S : OpsSpec o eB eC PB PC h BC OC M N xp) {y : β} (hy : y ∈ PB) {q : ℕ}
    (hq : 0 < q) {ib : List Bool} (hib : ib.length = (N (y, q)).coins) :
    (eP2 ((N (y, q)).runAux OC ib (0, 1) (N (y, q)).maxQueries [])).length ≤
      o.pIn.eval (eB (y, q)).length := by
  have hgo : ∀ k ih, ih.length + k = (N (y, q)).maxQueries → (∀ w ∈ ih, w.length ≤
      BC.eval (o.pNL.eval (eB (y, q)).length)) → (eP2 ((N (y, q)).runAux OC ib (0, 1) k ih)).length
      ≤ o.pIn.eval (eB (y, q)).length := by
    intro k; induction k with
    | zero => intro _ _ _; change defP.length ≤ _; rw [len_defP]; exact S.hP2 _
    | succ k ihk =>
      intro ih hk hihW; rw [OracleProbComp.runAux]; cases hst : (N (y, q)).step ib ih with
      | inr ab => exact S.hNo y hy q hq ib ih ab hib (by omega) hihW hst
      | inl qC => exact ihk _ (by simp; omega) (hihW_step S hy hq (by omega) hst hihW)
  exact hgo _ [] (by simp) (fun _ h ↦ by cases h)
lemma i1_replays (S : OpsSpec o eB eC PB PC h BC OC M N xp) {y : β} (hy : y ∈ PB) {q : ℕ}
    (hq : 0 < q) (hlr : (eB (y, q)).length ≤ o.mL xp) {ib : List Bool}
    (hib : ib.length = (N (y, q)).coins) : ∀ k ih cur0, ih.length + k = (N (y, q)).maxQueries →
      (∀ w ∈ ih, w.length ≤ BC.eval (o.pNL.eval (eB (y, q)).length)) → ∃ log, log.length ≤ k ∧
        Replays OC (fun hist cur ↦ toRes (i1Fin ((i1Step o xp (eB (y, q)) ib (encF hist))^[k]
          (((0, []), cur), eLB ih)))) cur0 (eP2 ((N (y, q)).runAux OC ib (0, 1) k ih)) log := by
  intro k; induction k with
  | zero => intro _ _ _ _; exact ⟨[], le_rfl, (Replays.pure OC _ _).congr fun _ ↦ by
      simp [OracleProbComp.runAux, i1Fin, toRes, defP]⟩
  | succ k ihk =>
    intro ih cur0 hk hihW; have hnl := (S.hnL (y, q)).trans (pEm o.pNL hlr)
    cases hns : (N (y, q)).step ib ih with
    | inr ab =>
      have hab := S.hNo y hy q hq ib ih ab hib (by omega) hihW hns
      refine ⟨[], Nat.zero_le _, (Replays.pure OC _ cur0).congr fun hist ↦ ?_⟩
      rw [itSucc, i1Step]; dsimp only; rw [stepIn_eq, S.hnS, hns, encSum_inr]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, headD_cons, tail_cons, hab]
      rw [i1Step_frz o xp (eB (y, q)) ib (encF hist) (by simp) k]
      simp [OracleProbComp.runAux, hns, i1Fin, toRes]
    | inl qC =>
      have hqC := S.hNq (y, q) ib ih qC (by omega) hns
      have ht : qC.take (min (o.nL (eB (y, q))) (o.pNL.eval (o.mL xp))) = qC :=
        List.take_of_length_le (by omega)
      set cap := (N (y, q)).replyCap ib ih
      obtain ⟨log', hlog', hrep'⟩ :=
        ihk _ (cur0 + 1) (by simp; omega) (hihW_step S hy hq (by omega) hns hihW)
      refine ⟨(qC, cap) :: log', by simp; omega, ?_⟩; simp only [OracleProbComp.runAux, hns, cap]
      have hbd := (Replays.ask OC qC cap cur0).bind (f2 := fun rep hist cur ↦ toRes (i1Fin
        ((i1Step o xp (eB (y, q)) ib (encF hist))^[k] (((0, []), cur), eLB (ih ++ [rep]))))) hrep'
      rw [List.singleton_append] at hbd; refine hbd.congr fun hist ↦ ?_; rw [itSucc, i1Step]
      dsimp only; rw [stepIn_eq, S.hnS, hns, encSum_inlB, S.hnK (y, q) ib ih]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, headD_cons, Bool.false_eq_true, tail_cons,
        ht, rawDelimCount_encF, extF_encF, ← eLB_app1, cap]
      by_cases hlt : cur0 < hist.length; · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]; rw [i1Step_frz o xp (eB (y, q)) ib (encF hist) (by simp) k]
        simp [i1Fin, toRes]
lemma iA_replays (S : OpsSpec o eB eC PB PC h BC OC M N xp) (r : Fin (18 * M.coins +
    (18 * M.maxQueries) * (6 * (18 * M.maxQueries + 4) * o.pNC.eval (o.mL xp))) → Bool) {y : β}
    (hy : y ∈ PB) {q : ℕ} (hq : 0 < q) (hlr : (eB (y, q)).length ≤ o.mL xp) {cL : ℕ}
    (hc : cL < 18 * M.maxQueries) (cur0 : ℕ) : let kSub := 6 * (18 * M.maxQueries + 4)
    let maxNC := o.pNC.eval (o.mL xp); let maxNQ := o.pNQ.eval (o.mL xp)
    let rb := (spC M.coins (18 * M.maxQueries) kSub maxNC r).2 ⟨cL, hc⟩
    ∃ log, log.length ≤ kSub * maxNQ ∧ Replays OC (fun hist cur ↦ toRes (iA o (((xp, eB (y, q)),
      (ofFn r, encF hist)), (cL, cur)))) cur0 (iAns eB OC N kSub maxNC (eB (y, q)) rb) log := by
  intro kSub maxNC maxNQ rb; rw [iAns_enc]; have hnc := (S.hnC (y, q)).2.trans (pEm o.pNC hlr)
  have hnq := (S.hnQ (y, q)).2.trans (pEm o.pNQ hlr)
  let run1 (j : Fin kSub) :=
    (N (y, q)).runAux OC ((ofFn (rb j)).take (N (y, q)).coins) (0, 1) (N (y, q)).maxQueries []
  have hloop : ∀ rem (hrem : rem ≤ kSub),
      let xs := (finRange rem).map fun j ↦ run1 ⟨j.val, lt_of_lt_of_le j.isLt hrem⟩
      ∃ log, log.length ≤ rem * maxNQ ∧ Replays OC (fun hist cur ↦
        let s := itS (iAStep o) iAInit (((xp, eB (y, q)), (ofFn r, encF hist)), (cL, cur)) rem
        if s.1.1.1 = 1 then .ask s.1.1.2 s.1.2 else .done s.2 s.1.2) cur0 (encList eP2 xs) log := by
    intro rem; induction rem with
    | zero => intro _; exact ⟨[], Nat.zero_le _, (Replays.pure OC _ _).congr fun _ ↦ by
        simp [itS, iAInit, encList_nil]⟩
    | succ rem ih =>
      intro hrem; obtain ⟨log1, hlog1, hrep1⟩ := ih (Nat.le_of_succ_le hrem)
      have hjm : rem < kSub := hrem; let ib := (ofFn (rb ⟨rem, hjm⟩)).take (N (y, q)).coins
      have hsl : sliceIn o xp (eB (y, q)) (ofFn r) cL rem = ib := by
        simp only [sliceIn, ib, S.hmC, S.hmQ, (S.hnC (y, q)).1, Nat.min_eq_left hnc]
        rw [← spC_inner M.coins (18 * M.maxQueries) kSub maxNC r ⟨cL, hc⟩ ⟨rem, hjm⟩,
          List.take_take, Nat.min_eq_left hnc]
      have hib : ib.length = (N (y, q)).coins := by
        simp only [ib, length_take, length_ofFn]; exact Nat.min_eq_left hnc
      obtain ⟨log2, hlog2, hrep2⟩ := i1_replays S hy hq hlr hib (N (y, q)).maxQueries []
        (cur0 + log1.length) (by simp) (fun _ h ↦ by cases h)
      have hxs : (finRange (rem + 1)).map (fun j ↦ run1 ⟨j.val, lt_of_lt_of_le j.isLt hrem⟩) =
          (finRange rem).map (fun j ↦ run1 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hrem)⟩)
          ++ [run1 ⟨rem, hjm⟩] := list_finRange_succ_last rem _
      refine ⟨log1 ++ log2, by rw [length_append, Nat.add_mul, one_mul]; omega, ?_⟩
      have hbd := hrep1.bind (f2 := fun acc hist cur ↦ (toRes (i1Fin
        ((i1Step o xp (eB (y, q)) ib (encF hist))^[(N (y, q)).maxQueries]
          (((0, []), cur), eLB [])))).map (acc ++ fB ·))
        (hrep2.map (g := fun abRaw ↦ encList eP2 ((finRange rem).map fun j ↦
          run1 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hrem)⟩) ++ fB abRaw))
      rw [hxs, encList_app1]; refine hbd.congr fun hist ↦ ?_; rw [itS]
      generalize hsE :
        itS (iAStep o) iAInit (((xp, eB (y, q)), (ofFn r, encF hist)), (cL, cur0)) rem = s
      have hs01 : s.1.1.1 ≤ 1 := hsE ▸ iAStep_tag o _ rem; rw [iAStep]
      by_cases h1 : s.1.1.1 = 1
      · dsimp only; simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      · have h0 : s.1.1.1 = 0 := by omega
        have hi1E : i1 o (((xp, eB (y, q)), (sliceIn o xp (eB (y, q)) (ofFn r) cL rem, encF hist)),
              s.1.2) = i1Fin ((i1Step o xp (eB (y, q)) ib (encF hist))^[(N (y, q)).maxQueries]
                (((0, []), s.1.2), eLB [])) := by
          rw [encList_nil, i1_eq]; simp only [hsl, (S.hnQ (y, q)).1, Nat.min_eq_left hnq]
        dsimp only; simp only [h0, zero_ne_one, ne_eq, not_true_eq_false, ↓reduceIte, hi1E]
        generalize i1Fin ((i1Step o xp (eB (y, q)) ib (encF hist))^[(N (y, q)).maxQueries]
          (((0, []), s.1.2), eLB [])) = r1
        by_cases hr1 : r1.1.1 = 1 <;> simp only [toRes, ReplayRes.map, hr1, ↓reduceIte, zero_ne_one]
  obtain ⟨log, hlog, hrep⟩ := hloop kSub le_rfl
  rw [show (finRange kSub).map (fun j ↦ run1 ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩) =
    (finRange kSub).map run1 from List.map_congr_left fun _ _ ↦ rfl] at hrep
  have hml : (eP2 (aRM ((finRange kSub).map run1))).length ≤ o.pB.eval (eB (y, q)).length :=
    (length_enc_approxRatMedian_le fun ab hab ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hab
      exact nRun_len_le S hy hq (by simp only [length_take, length_ofFn]; exact Nat.min_eq_left hnc)
    ).trans (S.hBB _)
  have hfin := hrep.map (g := fun acc ↦
    if (o.md acc).length ≤ o.pB.eval (eB (y, q)).length then o.md acc else defP)
  rw [S.hmd] at hfin; simp only [hml, ↓reduceIte] at hfin
  refine ⟨log, hlog, hfin.congr fun hist ↦ ?_⟩; dsimp only [iA, iAFin, toRes]; rw [S.hmQ]
  generalize itS (iAStep o) iAInit (((xp, eB (y, q)), (ofFn r, encF hist)), (cL, cur0)) kSub = s
  by_cases h1 : s.1.1.1 = 1 <;> simp [h1, ReplayRes.map]
lemma o1_replays (S : OpsSpec o eB eC PB PC h BC OC M N xp) (r : Fin (18 * M.coins +
    (18 * M.maxQueries) * (6 * (18 * M.maxQueries + 4) * o.pNC.eval (o.mL xp))) → Bool)
    (i : Fin 18) : let Tamp := 18 * M.maxQueries; let kSub := 6 * (Tamp + 4)
    let maxNC := o.pNC.eval (o.mL xp); let maxNQ := o.pNQ.eval (o.mL xp)
    let rOut := (spC M.coins Tamp kSub maxNC r).1; let rIn := (spC M.coins Tamp kSub maxNC r).2
    let d : Fin kSub → Fin maxNC → Bool := fun _ _ ↦ false
    ∀ k oh c cur0, oh.length + k = M.maxQueries → c.length + k ≤ Tamp →
      let tr := rTC M (iAns eB OC N kSub maxNC) (pCoins d 0 Tamp rIn) (ofFn (rOut i)) k oh c
      ∃ log, log.length ≤ k * (kSub * maxNQ) ∧ tr.2.length ≤ c.length + k ∧ Replays OC (fun hist
        cur ↦ let (res, cKV) := o1Fin ((o1Step o xp (ofFn r) (encF hist) i.val)^[k]
          ((((0, []), cur), eLB oh), encKV c))
        if res.1.1 = 1 then .ask res.1.2 res.2 else .done (res.1.2, cKV) res.2)
        cur0 (eP2 tr.1, encKV tr.2) log := by
  intro Tamp kSub maxNC maxNQ rOut rIn d; set ob := ofFn (rOut i)
  have hob : ((ofFn r).drop (i.val * o.mC xp)).take (o.mC xp) = ob :=
    S.hmC.symm ▸ spC_outer M.coins Tamp kSub maxNC r i
  intro k; induction k with
  | zero => intro _ _ _ _ _; exact ⟨[], Nat.zero_le _, le_rfl, (Replays.pure OC _ _).congr fun _ ↦
      by simp [rTC, o1Fin, defP]⟩
  | succ k ihk =>
    intro oh c cur0 hoh hc; cases hms : M.step ob oh with
    | inr ab =>
      refine ⟨[], Nat.zero_le _, by simp [rTC, hms], (Replays.pure OC _ cur0).congr fun hist ↦ ?_⟩
      rw [itSucc, o1Step]; dsimp only; rw [hob, stepIn_eq, S.hmS, hms, encSum_inr]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, headD_cons, tail_cons]
      rw [o1Step_frz o xp (ofFn r) (encF hist) i.val (by simp) k]; simp [rTC, hms, o1Fin]
    | inl req =>
      have hq := S.hMq _ _ _ (by omega) hms
      have htq : req.take (o.mL xp) = req := List.take_of_length_le hq
      obtain ⟨hl_lt, hl_ge⟩ := ffLt_encF_lookup c req
      by_cases hidx : ffLt c.length (fun t ↦ extF (encF (c.map Prod.fst)) t == req) < c.length
      · have hlu := hl_lt hidx
        set ans := extF (encF (c.map Prod.snd)) (ffLt c.length fun t ↦
          extF (encF (c.map Prod.fst)) t == req)
        obtain ⟨log', hlog', hcl', hrep'⟩ := ihk (oh ++ [ans.take (M.replyCap ob oh)]) c cur0
          (by simp; omega) (by omega)
        refine ⟨log', hlog'.trans (mul_le_mul_right _ (le_succ k)),
          by simp only [rTC, hms, hlu]; exact hcl'.trans (le_succ _), ?_⟩
        simp only [rTC, hms, hlu]; refine hrep'.congr fun hist ↦ ?_; rw [itSucc, o1Step]
        dsimp only [encKV]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rw [hob, stepIn_eq, S.hmS, hms, encSum_inlB, S.hmK _ oh]
        simp only [headD_cons, Bool.false_eq_true, ↓reduceIte, tail_cons, htq, rawDelimCount_encF,
          List.length_map, hidx, ans, ← eLB_app1]
      · have hlu := hl_ge hidx; have hc_lt : c.length < 18 * M.maxQueries := by omega
        obtain ⟨y, hy, q, hqE, rfl⟩ := S.hMv _ _ (by omega) req hms
        obtain ⟨log1, hlog1, hrep1⟩ := iA_replays S r hy hqE hq hc_lt cur0
        set ans := iAns eB OC N kSub maxNC (eB (y, q)) (rIn ⟨c.length, hc_lt⟩)
        have hIA : iAns eB OC N kSub maxNC (eB (y, q)) (pCoins d 0 Tamp rIn c.length) = ans := by
          have hlt' : c.length < Tamp := hc_lt; simp [ans, pCoins, hlt']
        set c' := c ++ [(eB (y, q), ans)]
        obtain ⟨log2, hlog2, hcl2, hrep2⟩ := ihk (oh ++ [ans.take (M.replyCap ob oh)]) c'
          (cur0 + log1.length) (by simp; omega) (by simp [c']; omega)
        refine ⟨log1 ++ log2, (length_append ..).trans_le ((Nat.add_le_add hlog1 hlog2).trans_eq
          (by rw [Nat.add_mul, one_mul, Nat.add_comm])),
          by simp only [rTC, hms, hlu, hIA]; exact hcl2.trans (by simp [c']; omega), ?_⟩
        simp only [rTC, hms, hlu, hIA]
        have hbd := hrep1.bind (f2 := fun a hist cur ↦
          let (res, cKV) := o1Fin ((o1Step o xp (ofFn r) (encF hist) i.val)^[k] ((((0, []), cur),
            eLB (oh ++ [a.take (M.replyCap ob oh)])), encKV (c ++ [(eB (y, q), a)])))
          if res.1.1 = 1 then .ask res.1.2 res.2 else .done (res.1.2, cKV) res.2) hrep2
        refine hbd.congr fun hist ↦ ?_; rw [itSucc, o1Step]
        dsimp only [encKV]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rw [hob, stepIn_eq, S.hmS, hms, encSum_inlB, S.hmK _ oh]
        simp only [headD_cons, Bool.false_eq_true, ↓reduceIte, tail_cons, htq, rawDelimCount_encF,
          List.length_map, hidx, S.hmQ, hc_lt, ← eLB_app1]
        generalize iA o (((xp, eB (y, q)), (ofFn r, encF hist)), (c.length, cur0)) = rA
        by_cases hr1 : rA.1.1 = 1
        · simp only [toRes, hr1, ↓reduceIte]; rw [o1Step_frz o xp (ofFn r) (encF hist) i.val
            (s := ((rA, eLB oh), (encF (c.map Prod.fst), encF (c.map Prod.snd))))
            (by dsimp; omega) k]; simp only [o1Fin, hr1, one_ne_zero, ↓reduceIte]
        · simp only [toRes, hr1, ↓reduceIte, map_append, map_cons, map_nil, encF_app1]
end ReplaySpec
lemma mkComp_runAux_eq {α β γ : Type} {o : RawOps} {eA : α × ℕ ↪ List Bool} {eB : β × ℕ ↪ List Bool}
    {eC : γ ↪ List Bool} {PB : Set β} {PC : Set γ} {h : γ → ℕ} {BC : Polynomial ℕ}
    {OC : List Bool → List Bool} {xp : α × ℕ} {M : OPC} {N : β × ℕ → OPC}
    (S : OpsSpec o eB eC PB PC h BC OC M N (eA xp)) (r : Fin (18 * M.coins +
      (18 * M.maxQueries) * (6 * (18 * M.maxQueries + 4) * o.pNC.eval (o.mL (eA xp)))) → Bool) :
    let Tamp := 18 * M.maxQueries; let kSub := 6 * (Tamp + 4)
    let maxNC := o.pNC.eval (o.mL (eA xp))
    let rOut := (spC M.coins Tamp kSub maxNC r).1; let rIn := (spC M.coins Tamp kSub maxNC r).2
    let d : Fin kSub → Fin maxNC → Bool := fun _ _ ↦ false
    (mkComp o eA xp).runAux OC (ofFn r) (0, 1) (mkComp o eA xp).maxQueries [] = aRM (rAC M
      (iAns eB OC N kSub maxNC) (pCoins d 0 Tamp rIn) 18 (fun i ↦ ofFn (rOut i)) []) := by
  intro Tamp kSub maxNC rOut rIn d; set maxNQ := o.pNQ.eval (o.mL (eA xp))
  let rB := ofFn r; let af := iAns eB OC N kSub maxNC; let pc := pCoins d 0 Tamp rIn
  have haux : ∀ rem i (_ : i + rem = 18) (c : CacheB) cur0, c.length ≤ i * M.maxQueries →
      ∃ log, log.length ≤ rem * (M.maxQueries * (kSub * maxNQ)) ∧
      Replays OC (fun hist cur ↦ toRes (oAllAux o ((eA xp, rB), encF hist) rem i (encKV c) cur))
        cur0 (encList eP2 (rAC M af pc rem (fun j ↦ ofFn (rOut ⟨i + j.val, by omega⟩)) c)) log := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _; exact ⟨[], Nat.zero_le _, (Replays.pure OC _ _).congr fun _ ↦ by
        simp [rAC, oAllAux, toRes, encList_nil]⟩
    | succ rem ih =>
      intro i hsum c cur0 hcl; have hi18 : i < 18 := by omega
      have hcl' : c.length + M.maxQueries ≤ Tamp := by
        have := mul_le_mul_right M.maxQueries hi18; rw [succ_mul] at this; omega
      obtain ⟨log1, hlog1, hcl1, hrep1⟩ :=
        o1_replays S r ⟨i, hi18⟩ M.maxQueries [] c cur0 (by simp) hcl'
      set tr := rTC M af pc (ofFn (rOut ⟨i, hi18⟩)) M.maxQueries [] c
      obtain ⟨log2, hlog2, hrep2⟩ := ih (i + 1) (by omega) tr.2 (cur0 + log1.length)
        (by rw [Nat.add_mul, one_mul]; have : tr.2.length ≤ c.length + M.maxQueries := hcl1; omega)
      refine ⟨log1 ++ log2, (length_append ..).trans_le ((Nat.add_le_add hlog1 hlog2).trans_eq
        (by rw [Nat.add_mul, one_mul, Nat.add_comm])), ?_⟩
      have hrac : rAC M af pc (rem + 1) (fun j ↦ ofFn (rOut ⟨i + j.val, by omega⟩)) c =
          tr.1 :: rAC M af pc rem (fun j ↦ ofFn (rOut ⟨i + 1 + j.val, by omega⟩)) tr.2 := by
        simp only [rAC, tr, Fin.val_zero, Nat.add_zero, Fin.val_succ]; congr 2; funext j; congr 2
        apply Fin.ext; simp; omega
      have hbd := hrep1.bind (f2 := fun p hist cur ↦
        (toRes (oAllAux o ((eA xp, rB), encF hist) rem (i + 1) p.2 cur)).map (fB p.1 ++ ·))
        (hrep2.map (g := fun restRaw ↦ fB (eP2 tr.1) ++ restRaw))
      rw [hrac, encList_cons]; refine hbd.congr fun hist ↦ ?_; dsimp only [oAllAux, toRes]
      rw [show o1 o (((eA xp, rB), encF hist), ((i, cur0), encKV c)) = o1Fin ((o1Step o (eA xp) rB
        (encF hist) i)^[M.maxQueries] ((((0, []), cur0), eLB []), encKV c)) by
        rw [o1_eq, S.hmQ, encList_nil]]
      generalize o1Fin ((o1Step o (eA xp) rB (encF hist) i)^[M.maxQueries]
        ((((0, []), cur0), eLB []), encKV c)) = x1
      by_cases h1 : x1.1.1.1 = 1; · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        generalize oAllAux o ((eA xp, rB), encF hist) rem (i + 1) x1.2 x1.1.2 = x2
        by_cases h2 : x2.1.1 = 1 <;> simp [h2, ReplayRes.map]
  obtain ⟨log, hlog, hrep⟩ := haux 18 0 rfl [] 0 (by simp)
  have hrf : Replays OC (fun hist _ ↦ let res := oAll o ((eA xp, rB), encF hist)
      if res.1.1 = 1 then .ask res.1.2 res.2 else .done (decodePairRaw res.1.2) res.2) 0
      (aRM (rAC M af pc 18 (fun i ↦ ofFn (rOut i)) [])) log := by
    have hf := hrep.bind (f2 := fun acc _ cur ↦ .done (decodePairRaw (o.md acc)) cur)
      (Replays.pure OC _ _)
    rw [List.append_nil, S.hmd, decodePairRaw_enc, show (fun j : Fin 18 ↦
      ofFn (rOut ⟨0 + j.val, by omega⟩)) = fun i ↦ ofFn (rOut i) from funext fun j ↦ by simp] at hf
    refine hf.congr fun hist ↦ ?_; simp only [encKV, map_nil, encF_nil]; dsimp only [oAll, toRes]
    split_ifs <;> simp_all
  exact Replays.runAux_eq OC (mkComp o eA xp) rB (0, 1) _ _ log
    (fun _ ↦ by dsimp only [mkComp]; split_ifs <;> rfl)
    (fun _ ↦ by dsimp only [mkComp]; split_ifs <;> rfl) hrf
    (by dsimp only [mkComp]; rw [S.hmQ]; change log.length < 18 * M.maxQueries * (kSub * maxNQ) + 1
        have := Nat.mul_assoc 18 M.maxQueries (kSub * maxNQ); omega)
public section
/-- **Transitivity of promise `AP`-reductions** (Dyer, Goldberg, Greenhill, and Jerrum 2004,
Lemma 1): if `(PA, f) ≤_AP (PB, g)` and `(PB, g) ≤_AP (PC, h)`, then `(PA, f) ≤_AP (PC, h)`. -/
@[trans] theorem PromiseAPReducible.trans {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {PA : Set α} {PB : Set β} {PC : Set γ}
    {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ} (hfg : PromiseAPReducible encA encB PA PB f g)
    (hgh : PromiseAPReducible encB encC PB PC g h) : PromiseAPReducible encA encC PA PC f h := by
  intro BC; let encA1 := encPair encA encUnary; let encB1 := encPair encB encUnary
  obtain ⟨N, ⟨hNc, hNq, hNs, hNk, qCapN, hNqpt, hNqbd⟩, hN_spec⟩ := hgh BC
  obtain ⟨nC, PnC, hnC, hPnC, hnCe⟩ := rawNat hNc; obtain ⟨nQ, PnQ, hnQ, hPnQ, hnQe⟩ := rawNat hNq
  obtain ⟨nL, PnL, hnL, hPnL, hnLe⟩ := rawNat hNqpt
  obtain ⟨nS, PnS, hnS, hPnS, hnSe⟩ := rawStep hNs; obtain ⟨nK, hnK, hnKe⟩ := rawCap hNk
  obtain ⟨medR, hmedR, hmedE⟩ := exists_total_raw computableInPolyTime_approxRatMedian
  let PnIn := pC 4 * pX + pC 3 + pC 2 * PnC + PnQ * (pC 2 * (BC.comp PnL) + pC 1)
  let Pinn := PnS.comp PnIn + pC 2; let BB := Pinn + pC 3
  obtain ⟨M, ⟨hMc, hMq, hMs, hMk, qCapM, hMqpt, hMqbd⟩, hM_spec⟩ := hfg BB
  obtain ⟨mC, _, hmC, _, hmCe⟩ := rawNat hMc; obtain ⟨mQ, _, hmQ, _, hmQe⟩ := rawNat hMq
  obtain ⟨mL, _, hmL, _, hmLe⟩ := rawNat hMqpt; obtain ⟨mS, _, hmS, _, hmSe⟩ := rawStep hMs
  obtain ⟨mK, hmK, hmKe⟩ := rawCap hMk
  let o : RawOps := ⟨mC, mQ, mL, nC, nQ, nL, mS, mK, nS, nK, medR, PnC, PnQ, PnL, Pinn, BB⟩
  have ho : OpsPT o := ⟨⟨hmC, hmQ, hmL⟩, ⟨hmS, hmK⟩, ⟨hnC, hnQ, hnL⟩, ⟨hnS, hnK, hmedR⟩⟩
  let Mcomp := mkComp o encA1
  have hsh : ∀ xp bs hist, let r := oAll o ((encA1 xp, bs), encF hist)
      (r.1.1 = 1 → r.1.2.length ≤ o.pNL.eval (o.mL (encA1 xp))) ∧
      (r.1.1 ≠ 1 → ∃ ab, r.1.2 = eP2 ab) := fun xp bs hist ↦
    oAll_inv o (M xp) (encA1 xp) (hmQe xp) (hmSe xp) hmedE
      (fun w ↦ w.length ≤ o.pNL.eval (o.mL (encA1 xp))) bs hist fun _ _ _ _ _ _ _ ↦ (iA_bd o ho _).2
  have hMcomp_ppt : IsOraclePPTOn encA1 eP2 Mcomp := by
    have hU : HasCslibEncoding uU encUnary := inferInstance
    let eR := computableInPolyTime_encode_raw encA1
    have hmC' := eR.comp ho.1.1; have hmQ' := eR.comp ho.1.2.1; have hmL' := eR.comp ho.1.2.2
    have hTamp := pmul (pconst 18) hmQ'; have hkSub := pmul (pconst 6) (padd hTamp (pconst 4))
    have heF : PTime encF0 idB encF := ((computableInPolyTime_reencode_along
      (computableInPolyTime_id idB) encF0 (fun _ ↦ rfl) (fun _ ↦ rfl)).comp
      computableInPolyTime_addSent).of_eq addSent_encF0
    have htoIn4 : PTime (encPair (encPair encA1 encBits) eLB) eIn4 (fun p : ((α × ℕ) × List Bool)
        × List (List Bool) ↦ ((encA1 p.1.1, p.1.2), encF p.2)) :=
      (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _
        _ (instHasCslibEncodingEmb encA1) instHasCslibEncodingBits)
        ((HasCslibEncoding.of_framedList fun _ ↦ rfl : HasCslibEncoding encF0 eLB))).of_cslib.comp
        ((pfst.comp ((pfst.comp eR).prodMk psnd)).prodMk (psnd.comp heF))
    have hres := htoIn4.comp (pt_oAll o ho); have htag := hres.comp p11; have hpay := hres.comp p12
    refine ⟨(padd (pmul (pconst 18) hmC') (pmul hTamp (pmul hkSub (pEval hmL' o.pNC)))).comp
      hU.to_cslib, (padd (pmul hTamp (pmul hkSub (pEval hmL' o.pNQ))) (pconst 1)).comp hU.to_cslib,
      ?_, ?_, fun xp ↦ o.pNL.eval (o.mL (encA1 xp)), (pEval hmL' o.pNL).comp hU.to_cslib, ?_⟩
    · refine computableInPolyTime_of_raw (cIte (peq htag (pconst 1))
        (polyTime_list_cons (pconst false) hpay) (polyTime_list_cons (pconst true) hpay)) fun p ↦ ?_
      dsimp only [Mcomp, mkComp, Function.comp_apply, id_eq]
      by_cases h1 : (oAll o ((encA1 p.1.1, p.1.2), encF p.2)).1.1 = 1
      · simp [h1, encSum, encBits]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, encSum]
        obtain ⟨ab, hab⟩ := (hsh p.1.1 p.1.2 p.2).2 h1; rw [hab, decodePairRaw_enc]; rfl
    · exact (cIte (peq htag (pconst 1)) (hres.comp psnd) (pconst 0)).comp hU.to_cslib |>.of_eq
        fun p ↦ by dsimp only [Mcomp, mkComp, Function.comp_apply, id_eq]; split_ifs <;> simp_all
    · intro xp bs hist q _ hq; dsimp only [Mcomp, mkComp] at hq
      by_cases h1 : (oAll o ((encA1 xp, bs), encF hist)).1.1 = 1
      · simp only [h1, ↓reduceIte, Sum.inl.injEq] at hq; subst hq; exact (hsh xp bs hist).1 h1
      · simp [h1] at hq
  refine ⟨Mcomp, hMcomp_ppt, fun x hx p hp ↦ ⟨?_, fun OC hOC ↦ ?_⟩⟩
  · intro bs hist _ qC hqC
    have hval := (oAll_inv o (M (x, p)) (encA1 (x, p)) (hmQe (x, p)) (hmSe (x, p)) hmedE
      (fun req ↦ ∃ z ∈ PC, ∃ r > 0, req = encPair encC encUnary (z, r)) bs hist
      fun ob oh req cL cur0 hlt hms ↦ by
        obtain ⟨y, hy, q, hq, rfl⟩ := (hM_spec x hx p hp).1 ob oh hlt req hms
        have hql : (encB1 (y, q)).length ≤ o.mL (encA1 (x, p)) := by
          have := hMqbd (x, p) ob oh _ hlt hms; rwa [← hmLe (x, p)] at this
        rw [List.take_of_length_le hql]
        exact iA_valid o encB1 PB N _ (encA1 (x, p)) hnQe (fun yq ↦ hPnL (encB1 yq)) hnSe
          (fun y hy q hq ↦ (hN_spec y hy q hq).1)
          (fun yq ib ih qC hlt hst ↦ by
            change qC.length ≤ nL _; rw [hnLe yq]; exact hNqbd yq ib ih qC hlt hst)
          hy hq hql bs hist cL cur0).1
    dsimp only [Mcomp, mkComp] at hqC
    by_cases h1 : (oAll o ((encA1 (x, p), bs), encF hist)).1.1 = 1
    · simp only [h1, ↓reduceIte, Sum.inl.injEq] at hqC; subst hqC; exact hval h1
    · simp [h1] at hqC
  · classical
    set xp := (x, p); set xpR := encA1 xp; set mC' := (M xp).coins; set mQ' := (M xp).maxQueries
    set mL' := o.mL xpR; set Tamp := 18 * mQ'; set kSub := 6 * (Tamp + 4)
    set maxNC := o.pNC.eval mL'
    let VB : List Bool → Prop := fun req ↦ ∃ y ∈ PB, ∃ q > 0, req = encB1 (y, q)
    let GV (req : List Bool) : Set (List Bool) := {v | ∀ y ∈ PB, ∀ q > 0, req = encB1 (y, q) →
      ∃ num den, v = eP2 (num, den) ∧ ApproxWithin (g y) q num den ∧ v.length ≤ BB.eval req.length}
    let af := iAns encB1 OC N kSub maxNC
    let D (req : List Bool) := (uniformPMF (Fin kSub → Fin maxNC → Bool)).map (af req)
    let Target : Set (ℕ × ℕ) := {out | ApproxWithin (f x) p out.1 out.2}
    have hN_out : ∀ y ∈ PB, ∀ q > 0, ∀ ib ih ab, ib.length = (N (y, q)).coins →
        ih.length < (N (y, q)).maxQueries → (∀ w ∈ ih, w.length ≤ BC.eval (o.pNL.eval
        (encB1 (y, q)).length)) → (N (y, q)).step ib ih = .inr ab →
        (eP2 ab).length ≤ o.pIn.eval (encB1 (y, q)).length := by
      intro y _ q _ ib ih ab hib hih hihW hst; set eq := encB1 (y, q)
      have hin : (stepIn eq ib ih).length ≤ PnIn.eval eq.length := by
        have h1 : (eLB ih).length ≤ ih.length * (2 * BC.eval (PnL.eval eq.length) + 1) :=
          len_encList_bd encBits ih hihW
        have h2 := Nat.mul_le_mul (hih.le.trans (hnQe (y, q) ▸ hPnQ eq))
          (le_refl (2 * BC.eval (PnL.eval eq.length) + 1))
        have h3 : ib.length ≤ PnC.eval eq.length := hib ▸ hnCe (y, q) ▸ hPnC eq
        dsimp only [stepIn]; rw [length_append, len_fB, length_append, len_fB]
        simp [PnIn, pC, pX]; omega
      have hs := (hPnS _).trans (pEm PnS hin); rw [hnSe (y, q) ib ih, hst] at hs
      simp only [encSum_inr, length_cons, o, Pinn, pC, eval_add, eval_comp, eval_C] at hs ⊢; omega
    have hSpec : OpsSpec o encB1 encC PB PC h BC OC (M xp) N xpR :=
      ⟨hOC, hmCe xp, hmQe xp, hmSe xp, hmKe xp, (hM_spec x hx p hp).1,
        fun ob oh q hlt hst ↦ by dsimp only [o, xpR]; rw [hmLe xp]; exact hMqbd xp ob oh q hlt hst,
        fun yq ↦ ⟨hnCe yq, hnCe yq ▸ hPnC (encB1 yq)⟩,
        fun yq ↦ ⟨hnQe yq, hnQe yq ▸ hPnQ (encB1 yq)⟩, fun yq ↦ hPnL (encB1 yq),
        hnSe, hnKe, fun y hy q hq ↦ (hN_spec y hy q hq).1,
        fun yq ib ih qC hlt hst ↦ by dsimp only [o]; rw [hnLe yq]; exact hNqbd yq ib ih qC hlt hst,
        hN_out, hmedE, fun _ ↦ by simp [o, Pinn, pC], fun _ ↦ by simp [o, BB, pC]⟩
    let VBL : List Bool → Prop := fun req ↦ VB req ∧ req.length ≤ mL'
    have hD_err : ∀ req, VBL req →
        (D req).toOuterMeasure (GV req)ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ (Tamp + 4) := by
      rintro req ⟨⟨y, hy, q, hq, rfl⟩, hlr⟩
      set μN := (iterCollect (oEval OC (N (y, q)) (0, 1)) kSub).map aRM
      have hnc := (hnCe (y, q) ▸ hPnC (encB1 (y, q))).trans (pEm o.pNC hlr)
      let rN1 (b : Fin maxNC → Bool) :=
        (N (y, q)).runAux OC ((ofFn b).take (N (y, q)).coins) (0, 1) (N (y, q)).maxQueries []
      have hDl : D (encB1 (y, q)) = μN.map eP2 := by
        dsimp only [D, μN, af]
        have hf : iAns encB1 OC N kSub maxNC (encB1 (y, q)) = eP2 ∘ aRM ∘
            fun rb : Fin kSub → Fin maxNC → Bool ↦ (finRange kSub).map fun j ↦ rN1 (rb j) :=
          funext fun rb ↦ iAns_enc encB1 OC N kSub maxNC (y, q) rb
        rw [hf, ← map_comp, ← map_comp, uniformPMF_fin_map_eq_iterCollect rN1, show
          (uniformPMF (Fin maxNC → Bool)).map rN1 = oEval OC (N (y, q)) (0, 1) from by
            change (uniformPMF (Fin maxNC → Bool)).map ((fun bs ↦ (N (y, q)).runAux OC bs (0, 1)
              (N (y, q)).maxQueries []) ∘ fun b ↦ (ofFn b).take (N (y, q)).coins) = _
            rw [← map_comp, uniformPMF_fin_take hnc, map_comp]; rfl]
      rw [hDl, pmfMOM]; refine (pmf_om_le_of_supp μN ?_).trans
        (iterCollect_approxRatMedian_failure_le hq (oEval OC (N (y, q)) (0, 1))
          ((hN_spec y hy q hq).2 OC hOC) (Tamp + 4))
      intro out ⟨hout, hsupp⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, GV, Set.mem_ofPred_eq, not_forall] at hout
      obtain ⟨y', _, q', _, heq, hbad⟩ := hout
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (encB1.injective heq)
      have hol : (eP2 out).length ≤ BB.eval (encB1 (y, q)).length := by
        obtain ⟨samples, hsamp, rfl⟩ := (mem_support_map_iff ..).1 hsupp
        refine (length_enc_approxRatMedian_le (M := o.pIn.eval (encB1 (y, q)).length) fun ab hab ↦
          ?_).trans (by simp [o, BB, pC])
        obtain ⟨rN, _, rfl⟩ := (mem_support_map_iff ..).1 (mem_support_iterCollect hsamp ab hab)
        exact nRun_len_le hSpec hy hq (by simp)
      exact fun happ ↦ hbad ⟨out.1, out.2, rfl, happ, hol⟩
    have hD_pos : ∀ req, VBL req → ∃ v ∈ GV req, v ∈ (D req).support := fun req hvk ↦ by
      have hlt1 : (1 / 2 : ℝ≥0∞) ^ (Tamp + 4) < 1 := by
        rw [← ennreal_half]
        exact pow_lt_one₀ (by positivity) (by rw [ENNReal.ofReal_lt_one]; norm_num) (by omega)
      have hs1 := pmf_add_compl (D req) (GV req)
      obtain ⟨v, hs, hg⟩ := pmf_exists_supp (D req) (s := GV req) fun h0 ↦ by
        rw [h0, zero_add] at hs1; exact not_lt_of_ge (hs1 ▸ hD_err req hvk) hlt1
      exact ⟨v, hg, hs⟩
    let Dg (req : List Bool) :=
      if hq : VBL req then (D req).filter (GV req) (hD_pos req hq) else PMF.pure defP
    have hM_vbl : (M xp).QueriesSatisfy fun q ↦ VBL q ∧ q.length ≤ mL' := fun ob oh hlt req hst ↦
      have hl : req.length ≤ mL' := by have := hMqbd xp ob oh req hlt hst; rwa [← hmLe xp] at this
      ⟨⟨(hM_spec x hx p hp).1 ob oh hlt req hst, hl⟩, hl⟩
    have hDgs : ∀ q : WordUp mL', ∀ v ∈ (Dg q.val).support, v.length ≤ BB.eval mL' := by
      intro q v hv; dsimp only [Dg] at hv; split_ifs at hv with hvk
      · obtain ⟨⟨y, hy, qn, hqn, hreq⟩, hlen⟩ := hvk
        obtain ⟨_, _, _, _, hvl⟩ := ((PMF.mem_support_filter_iff _).1 hv).1 y hy qn hqn hreq
        exact hvl.trans (pEm BB hlen)
      · rw [mem_support_pure_iff] at hv; subst hv; rw [len_defP]; simp [BB, Pinn, pC]
    have hGall : ∀ req, VB req → ∃ v, v ∈ GV req := fun req ⟨y, hy, qn, hqn, hreq⟩ ↦ by
      subst hreq; have hacc := (hN_spec y hy qn hqn).2 OC hOC
      obtain ⟨ab, hab_s, hab_a⟩ := pmf_exists_supp (oEval OC (N (y, qn)) (0, 1))
        (s := {out | ApproxWithin (g y) qn out.1 out.2}) fun h0 ↦ by
          rw [h0, ENNReal.toReal_zero] at hacc; linarith
      obtain ⟨rN, _, rfl⟩ := (mem_support_map_iff ..).1 hab_s
      refine ⟨eP2 ((N (y, qn)).runAux OC (ofFn rN) (0, 1) (N (y, qn)).maxQueries []),
        fun y' _ q' _ heq ↦ ?_⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (encB1.injective heq)
      exact ⟨_, _, rfl, hab_a, (nRun_len_le hSpec hy hqn (by simp)).trans (by simp [o, BB, pC])⟩
    let fbOB (req : List Bool) := if h : VB req then (hGall req h).choose else defP
    let μOut := uniformPMF (Fin 18 → Fin mC' → Bool)
    let μIn := uniformPMF (Fin Tamp → Fin kSub → Fin maxNC → Bool); let P0 := pTab Dg hDgs ∅
    let runM (f : {q : WordUp mL' // q ∉ (∅ : Finset (WordUp mL'))} → WordUp (BB.eval mL'))
        (b : Fin mC' → Bool) := (M xp).runAux (tOr [] ∅ f fbOB) (ofFn b) (0, 1) mQ' []
    let runI (rOut : Fin 18 → Fin mC' → Bool) (rIn : Fin Tamp → Fin kSub → Fin maxNC → Bool) :=
      rAC (M xp) af (pCoins (fun _ _ ↦ false) 0 Tamp rIn) 18 (fun i ↦ ofFn (rOut i)) []
    let μf (f : {q : WordUp mL' // q ∉ (∅ : Finset (WordUp mL'))} → WordUp (BB.eval mL')) :=
      (iterCollect (oEval (tOr [] ∅ f fbOB) (M xp) (0, 1)) 18).map aRM
    have heval_eq : (oEval OC (Mcomp xp) (0, 1)).toOuterMeasure Target =
        ∑' rOut, μOut rOut * (μIn.map (runI rOut)).toOuterMeasure (aRM ⁻¹' Target) := by
      have hce : (Mcomp xp).coins = 18 * mC' + Tamp * (kSub * maxNC) := by
        simp only [Mcomp, mkComp, mC', mQ', mL', Tamp, kSub, maxNC, xpR, o]; rw [hmCe, hmQe]
      let eC := (Equiv.arrowCongr (finCongr hce) (Equiv.refl Bool)).trans (spC mC' Tamp kSub maxNC)
      have hreq : (fun r : Fin (Mcomp xp).coins → Bool ↦
            (Mcomp xp).runAux OC (ofFn r) (0, 1) (Mcomp xp).maxQueries []) =
          (fun p : (Fin 18 → Fin mC' → Bool) × (Fin Tamp → Fin kSub → Fin maxNC → Bool) ↦
            aRM (runI p.1 p.2)) ∘ eC := funext fun r ↦ by
        let r' := r ∘ (finCongr hce).symm
        rw [show ofFn r = ofFn r' from List.ext_getElem (by simp [hce]) fun _ _ _ ↦ by
          simp [r', List.getElem_ofFn]]; exact mkComp_runAux_eq hSpec r'
      dsimp only [oEval, OracleProbComp.eval]
      rw [hreq, ← map_comp, uniformPMF_map_equiv eC, uniformPMF_prod, PMF.map_bind, pmf_bind_om]
      refine tsum_congr fun rOut ↦ ?_; congr 1; rw [map_comp, ← pmfMOM]
      change (PMF.map (aRM ∘ runI rOut) μIn).toOuterMeasure Target = _; rw [← map_comp]
    have hhyb : (∑' f, P0 f * (μf f).toOuterMeasure Target) ≤
        (oEval OC (Mcomp xp) (0, 1)).toOuterMeasure Target +
          (Tamp : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (Tamp + 4) := by
      have hswap : (∑' f, P0 f * (μf f).toOuterMeasure Target) = ∑' rOut, μOut rOut *
          (P0.map fun f ↦ (finRange 18).map fun i ↦ runM f (rOut i)).toOuterMeasure
            (aRM ⁻¹' Target) := by
        have h1 : ∀ f, P0 f * (μf f).toOuterMeasure Target = ∑' rOut, μOut rOut * (P0 f *
            Target.indicator (fun _ ↦ 1) (aRM ((finRange 18).map fun i ↦ runM f (rOut i)))) :=
          fun f ↦ by
          have hc : μf f = μOut.map fun rOut ↦ aRM ((finRange 18).map fun i ↦ runM f (rOut i)) := by
            dsimp only [μf, μOut, oEval, OracleProbComp.eval, runM, mC', mQ']
            rw [← uniformPMF_fin_map_eq_iterCollect (fun b : Fin (M xp).coins → Bool ↦
              (M xp).runAux (tOr [] ∅ f fbOB) (ofFn b) (0, 1) (M xp).maxQueries []), map_comp]; rfl
          rw [hc, pmfMOM, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun rOut ↦ ?_
          by_cases hm : aRM ((finRange 18).map fun i ↦ runM f (rOut i)) ∈ Target
          · rw [Set.indicator_of_mem (show rOut ∈ _ from hm), Set.indicator_of_mem hm, mul_one,
              mul_comm]
          · rw [Set.indicator_of_notMem (show rOut ∉ _ from hm), Set.indicator_of_notMem hm,
              mul_zero, mul_zero]
        rw [tsum_congr h1, tsum_comm]; refine tsum_congr fun rOut ↦ ?_
        rw [ENNReal.tsum_mul_left]; congr 1
        rw [pmfMOM, PMF.toOuterMeasure_apply]; refine tsum_congr fun f ↦ ?_
        by_cases hm : aRM ((finRange 18).map fun i ↦ runM f (rOut i)) ∈ Target
        · rw [Set.indicator_of_mem (show f ∈ _ from hm), Set.indicator_of_mem hm, mul_one]
        · rw [Set.indicator_of_notMem (show f ∉ _ from hm), Set.indicator_of_notMem hm, mul_zero]
      rw [hswap, heval_eq, show (Tamp : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (Tamp + 4) = ∑' rOut, μOut rOut *
        ((Tamp : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (Tamp + 4)) by rw [ENNReal.tsum_mul_right, tsum_coe,
          one_mul], ← tsum_add]
      refine tsum_le_tsum fun rOut ↦ ?_
      rw [← mul_add]; refine mul_le_mul' le_rfl ?_
      exact rAC_hybrid_le (M xp) (fun _ _ ↦ false) af Dg VBL GV hD_pos
        (fun q hq ↦ by simp only [Dg, hq, ↓reduceDIte]; rfl) hDgs hD_err hM_vbl fbOB 18
        (fun i ↦ ofFn (rOut i)) [] ∅ (fun _ ↦ by simp [aLk]) Tamp le_rfl _
    have h78 : ofReal (7 / 8 : ℝ) ≤ ∑' f, P0 f * (μf f).toOuterMeasure Target := by
      rw [← one_mul (ofReal (7 / 8 : ℝ)), ← tsum_coe P0, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun f ↦ ?_
      by_cases h0 : P0 f = 0; · simp [h0]
      · refine mul_le_mul' le_rfl ?_
        have hOB : IsBoundedValidOracle encB PB g BB (tOr [] ∅ f fbOB) := fun y hy qn hqn ↦ by
          set req := encB1 (y, qn); have hvb : VB req := ⟨y, hy, qn, hqn, rfl⟩
          have hgv : tOr [] ∅ f fbOB req ∈ GV req := by
            dsimp only [tOr]; simp only [aLk, List.find?_nil, Option.map_none]
            by_cases hl : req.length ≤ mL'
            · simp only [hl, ↓reduceDIte, Finset.notMem_empty]
              set q' : {q : WordUp mL' // q ∉ (∅ : Finset (WordUp mL'))} :=
                ⟨⟨req, hl⟩, Finset.notMem_empty _⟩
              have hs := (mem_support_iff _ _).2 fun hz ↦ h0 (by
                rw [show P0 f = ∏ q, Dg q.val.val (f q).val from pTab_apply _ _ _ _]
                exact Finset.prod_eq_zero (Finset.mem_univ q') hz)
              simp only [Dg, q', show VBL req from ⟨hvb, hl⟩, ↓reduceDIte] at hs
              exact ((PMF.mem_support_filter_iff _).1 hs).1
            · simp only [hl, ↓reduceDIte, fbOB, hvb]; exact (hGall req hvb).choose_spec
          obtain ⟨num, den, heq, happ, hlen⟩ := hgv y hy qn hqn rfl
          exact ⟨num, den, heq, happ, heq ▸ hlen⟩
        have hL := pmf_toReal_add_compl (μf f) Target
        have := (toReal_mono (ENNReal.pow_ne_top (by norm_num))
          (iterCollect_approxRatMedian_failure_le hp _ ((hM_spec x hx p hp).2 _ hOB) 3)).trans_eq
          (by rw [toReal_pow, ← ennreal_half, toReal_ofReal (by norm_num)])
        exact (ofReal_le_ofReal (by linarith)).trans_eq
          (ofReal_toReal (pmf_toOuterMeasure_ne_top _ _))
    have hfin : ((Tamp : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (Tamp + 4)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (by norm_num))
    have hto := toReal_mono (ENNReal.add_ne_top.2 ⟨pmf_toOuterMeasure_ne_top _ _, hfin⟩)
      (h78.trans hhyb)
    rw [toReal_ofReal (by norm_num), ENNReal.toReal_add (pmf_toOuterMeasure_ne_top _ _) hfin,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_pow, ← ennreal_half,
      toReal_ofReal (by norm_num)] at hto; have := mul_two_pow_le_eighth Tamp; linarith
/-- Total `APReducible` is transitive. -/
@[trans] theorem APReducible.trans {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ} (hfg : APReducible encA encB f g)
    (hgh : APReducible encB encC g h) : APReducible encA encC f h :=
  PromiseAPReducible.trans hfg hgh
example : APReducible encBool encBool (fun _ ↦ 0) (fun _ ↦ 0) :=
  (PromiseAPReducible.refl encBool Set.univ _).trans (PromiseAPReducible.refl encBool Set.univ _)
end
end PaperLib.Computability
