/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.CountingComplexity.Basic
public import PaperLib.Computability.CountingComplexity.Oracle
public import PaperLib.Computability.CountingComplexity.OracleClasses
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
/-!
# Amplified Probabilistic Polynomial Time (`APP`), `PP`-Lowness, and Counting Hierarchy Collapse
Fenner's gap-ratio characterization of `APP` (Li 1993; Fenner 2003, doi:10.1007/s00224-002-1089-8),
`AWPP ⊆ APP ⊆ PP`, `PP^A = PP`, `PP^APP = PP`, and Counting Hierarchy collapse (Arora & Barak 2009)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
public section
namespace PaperLib.Computability
open _root_.Computability Finset Turing StateTransition

/-! ### 0. Base Counting & Oracle Classes over Binary Embeddings -/
/-- Deterministic polynomial time `P` for an injective binary encoding `enc`. -/
@[expose] def P {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {L | InP enc L}
/-- The gap-counting function class `GapP` for an injective binary encoding `enc`. -/
@[expose] def GapP {α : Type} (enc : α ↪ List Bool) : Set (α → ℤ) := {f | InExactGapP enc f}
/-- Probabilistic polynomial time `PP` for an injective binary encoding `enc`. -/
@[expose] def PP {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {L | InPP enc L}
/-- Almost Wide Probabilistic Polynomial Time (`AWPP`) with dyadic denominator `2 ^ p(|x|)`. -/
@[expose] def AWPP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (f : α → ℤ) (p : Polynomial ℕ), f ∈ GapP enc ∧ ∀ a,
    (0 ≤ f a ∧ f a ≤ (2 : ℤ) ^ p.eval (enc a).length) ∧
      (a ∈ L → 2 * (2 : ℤ) ^ p.eval (enc a).length ≤ 3 * f a) ∧
      (a ∉ L → 3 * f a ≤ (2 : ℤ) ^ p.eval (enc a).length)}
/-- Deterministic polynomial time `P^A` relative to an oracle language `A : Set (List Bool)`. -/
@[expose] def PWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | InPOracle enc (setOracle A) L}
/-- Strict-majority probabilistic polynomial time `PP^A` relative to `A : Set (List Bool)`. -/
@[expose] def PPWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    OracleComputableInPolyTime (setOracle A) (encodeProdList enc id) encodeBool V ∧
    ∀ a, a ∈ L ↔ 2 ^ p.eval (enc a).length < 2 *
      (univ.filter fun w : Fin (p.eval (enc a).length) → Bool ↦ V (a, List.ofFn w) = true).card}
/-- Majority amplification polynomial of degree `2 * R`. -/
@[expose] def majorityPolynomial (g D : ℤ) (R : ℕ) : ℤ :=
  ∑ w : Fin (2 * R) → Bool,
    if R < (univ.filter fun i : Fin (2 * R) ↦ w i = true).card then
      ∏ i : Fin (2 * R), if w i then g else D - g else 0
/-! ### 0b. Internal Polynomial-Time and `GapP` Closure Helpers -/
section GapPHelpers
private abbrev idB : List Bool → List Bool := id
private lemma pUBd {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) : ∃ q : Polynomial ℕ, ∀ a, f a ≤ q.eval (ea a).length
    := let ⟨M⟩ := computableInPolyTime_iff.mp hf
  ⟨M.outputBoundPoly, fun a ↦ by simpa [unaryUnit_def] using M.length_output_le a⟩
private lemma pRepT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encBits (fun a ↦ List.replicate (f a) true) :=
  computableInPolyTime_of_encode_eq (polyTime_list_replicate hf
    (computableInPolyTime_const ea encodeBool true)) fun _ ↦ rfl
private lemma pCntT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ (f a).countP id) :=
  ((hf.comp (computableInPolyTime_filterMap fun b : Bool ↦ if b then some () else none)) |>.comp
    (computableInPolyTime_length (id : List Unit → List Unit))).of_eq fun a ↦ by
  change ((f a).filterMap fun b ↦ if b then some () else none).length = (f a).countP id
  induction f a with | nil => simp | cons b bs ih => cases b <;> simp [ih]
private lemma pTake {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fL : α → List Bool}
    {fk : α → ℕ} (hfL : ComputableInPolyTime ea idB fL)
    (hfk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea idB (fun a ↦ (fL a).take (fk a)) := by
  have hL := hfL.comp (computableInPolyTime_length idB)
  have hmin : ComputableInPolyTime ea unaryUnit (fun a ↦ min (fL a).length (fk a)) :=
    ((polyTime_le hL hfk).ite hL hfk).of_eq fun a ↦ by
      by_cases h : (fL a).length ≤ fk a <;> [simp [h]; simp [h, min_eq_right (Nat.le_of_not_le h)]]
  refine (hmin.build_bool_list (polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp
    hfL) (computableInPolyTime_snd ea unaryUnit))).of_eq fun a ↦
    List.ext_getElem (by simp [min_comm]) fun i hi₁ _ ↦ by
      simp only [List.length_map, List.length_range] at hi₁
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (lt_of_lt_of_le hi₁ (min_le_left _ _))]
private lemma gIte {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {c : α → Bool} {f g : α → ℤ}
    (hc : ComputableInPolyTime ea encodeBool c) (hf : InExactGapP ea f) (hg : InExactGapP ea g) :
    InExactGapP ea (fun a ↦ if c a then f a else g a) :=
  let h := (inSharpP_indicator hc).inGapP
  ((h.mul hf).add (((InExactGapP.const ea 1).sub h).mul hg)).of_eq fun a ↦ by cases c a <;> simp
private lemma gProd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {T : α → ℕ} {f : α × ℕ → ℤ}
    (hT : ComputableInPolyTime ea unaryUnit T) (hf : InExactGapP (encodeProdList ea unaryUnit) f) :
    InExactGapP ea (fun a ↦ ∏ i ∈ range (T a), f (a, i)) := by
  obtain ⟨q, hq⟩ := pUBd hT
  refine ((gIte (polyTime_lt (computableInPolyTime_snd ea unaryUnit)
    ((computableInPolyTime_fst ea unaryUnit).comp hT)) hf (InExactGapP.const _ 1)).prod_range
    q).of_eq fun a ↦ ?_
  rw [← prod_subset (range_mono (hq a)) fun i _ hi ↦ by simp [mem_range.not.mp hi]]
  exact prod_congr rfl fun i hi ↦ by simp [mem_range.mp hi]
private lemma gPow {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℤ} {k : α → ℕ}
    (hf : InExactGapP ea f) (hk : ComputableInPolyTime ea unaryUnit k) :
    InExactGapP ea (fun a ↦ f a ^ k a) :=
  (gProd hk (hf.comp (computableInPolyTime_fst ea unaryUnit))).of_eq fun _ ↦ by simp
private lemma gTwoPow {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (p : Polynomial ℕ) :
    InExactGapP ea (fun a ↦ (2 : ℤ) ^ p.eval (ea a).length) :=
  ((InExactGapP.const (encodeProdList ea unaryUnit) 2).prod_range p).of_eq fun _ ↦ by simp
private lemma gSumF {α αΓ ι : Type} [Finite αΓ] {ea : α → List αΓ} (s : Finset ι) (g : ι → α → ℤ)
    (hg : ∀ i ∈ s, InExactGapP ea (g i)) : InExactGapP ea (fun a ↦ ∑ i ∈ s, g i a) := by
  classical induction s using Finset.induction_on with
  | empty => exact (InExactGapP.const ea 0).of_eq fun _ ↦ by simp
  | insert i s hi ih => exact ((hg i (mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (mem_insert_of_mem hj))).of_eq fun _ ↦ by rw [sum_insert hi]
private lemma gProdF {α αΓ ι : Type} [Finite αΓ] {ea : α → List αΓ} (s : Finset ι) (g : ι → α → ℤ)
    (hg : ∀ i ∈ s, InExactGapP ea (g i)) : InExactGapP ea (fun a ↦ ∏ i ∈ s, g i a) := by
  classical induction s using Finset.induction_on with
  | empty => exact (InExactGapP.const ea 1).of_eq fun _ ↦ by simp
  | insert i s hi ih => exact ((hg i (mem_insert_self i s)).mul
      (ih fun j hj ↦ hg j (mem_insert_of_mem hj))).of_eq fun _ ↦ by rw [prod_insert hi]
private lemma drop_cnt_zero_iff {m k : ℕ} (v : Fin m → Bool) :
    ((List.ofFn v).drop k).countP id = 0 ↔ ∀ i : Fin m, k ≤ i.val → v i = false := by
  rw [List.countP_eq_zero]; refine ⟨fun h i hi ↦ ?_, fun h b hb ↦ ?_⟩
  · have hlt : i.val - k < ((List.ofFn v).drop k).length := by simp; omega
    have hv := h (v i) ((show ((List.ofFn v).drop k)[i.val - k]'hlt = v i by
      simp [List.getElem_drop, show k + (i.val - k) = i.val by omega]) ▸ List.getElem_mem hlt)
    cases hb : v i <;> simp [hb] at hv ⊢
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb; simp only [List.length_drop,
      List.length_ofFn] at hj; simp only [List.getElem_drop, List.getElem_ofFn, id_eq]
    rw [h ⟨k + j, by omega⟩ (by simp)]; decide
private lemma gMajPoly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → ℤ} {R : α → ℕ}
    (hf : InExactGapP ea f) (hg : InExactGapP ea g) (hR : ComputableInPolyTime ea unaryUnit R) :
    InExactGapP ea (fun a ↦ majorityPolynomial (f a) (g a) (R a)) := by
  obtain ⟨q, hq⟩ := pUBd hR; let m : Polynomial ℕ := Polynomial.C 2 * q
  let eW := encodeProdList ea idB; have h1 := computableInPolyTime_fst ea idB
  have h2 := computableInPolyTime_snd ea idB; have hR1 := h1.comp hR
  have h2R := polyTime_mul (computableInPolyTime_const eW unaryUnit 2) hR1
  have hgd := (polyTime_eq (pCntT (polyTime_list_drop h2 h2R))
    (computableInPolyTime_const eW unaryUnit 0)).and (polyTime_lt hR1 (pCntT (pTake h2 h2R)))
  have hfc := gIte (polyTime_list_getD ((computableInPolyTime_fst eW unaryUnit).comp h2)
    (computableInPolyTime_snd eW unaryUnit)) (hf.comp ((computableInPolyTime_fst eW unaryUnit).comp
    h1)) ((hg.sub hf).comp ((computableInPolyTime_fst eW unaryUnit).comp h1))
  refine ((gIte hgd (gProd h2R hfc) (InExactGapP.const eW 0)).sum_bits m).of_eq fun a ↦ ?_
  have hle : 2 * R a ≤ m.eval (ea a).length := by simp [m]; have := hq a; omega
  let emb (w : Fin (2 * R a) → Bool) : Fin (m.eval (ea a).length) → Bool :=
    fun i ↦ if hi : i.val < 2 * R a then w ⟨i.val, hi⟩ else false
  have hinj : Function.Injective emb := fun _ _ h ↦ funext fun i ↦ by
    simpa [emb, i.isLt] using congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  dsimp only [majorityPolynomial]; symm
  refine Finset.sum_of_injOn emb hinj.injOn (fun _ _ ↦ mem_univ _) (fun v _ hv ↦ ?_) fun w _ ↦ ?_
  · have hnot : ¬ ((List.ofFn v).drop (2 * R a)).countP id = 0 := fun h0 ↦ hv <|
      ⟨fun i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hle⟩, mem_univ _, funext fun i ↦ by
        dsimp only [emb]; split_ifs with hi
        · rfl
        · exact ((drop_cnt_zero_iff v).mp h0 i (Nat.le_of_not_lt hi)).symm⟩
    simp [hnot]
  · have hd0 : ((List.ofFn (emb w)).drop (2 * R a)).countP id = 0 :=
      (drop_cnt_zero_iff (emb w)).mpr fun i hi ↦ by simp [emb, Nat.not_lt_of_le hi]
    have htk : (List.ofFn (emb w)).take (2 * R a) = List.ofFn w := List.ext_getElem (by simp [hle])
      fun i _ hi₂ ↦ by simp only [List.length_ofFn] at hi₂; simp [emb, hi₂]
    have hcn : (List.ofFn w).countP id = (univ.filter fun i : Fin (2 * R a) ↦ w i = true).card :=
      by rw [List.countP_ofFn]; rfl
    have hpe : (∏ i ∈ range (2 * R a), if (List.ofFn (emb w)).getD i false then f a else g a - f a)
        = ∏ i : Fin (2 * R a), if w i then f a else g a - f a := by
      rw [← Fin.prod_univ_eq_prod_range _ (2 * R a)]; exact prod_congr rfl fun i _ ↦ by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega : i.val < (List.ofFn (emb w)).length),
          emb, i.isLt]
    simp only [Function.comp_apply, hd0, htk, hcn, decide_true, Bool.true_and, hpe]
    by_cases hRlt : R a < (univ.filter fun i : Fin (2 * R a) ↦ w i = true).card <;> simp [hRlt]
end GapPHelpers
/-! ### 1. Definition of `APP`, basic inclusions, and constant-gap normalization -/
/-- Fenner's characterization of **Amplified Probabilistic Polynomial Time (`APP`)**. -/
@[expose] def APP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (f : α → ℤ) (g : List Bool → ℤ) (lam ups : ℝ),
    f ∈ GapP enc ∧ g ∈ GapP encBits ∧ 0 ≤ lam ∧ lam < ups ∧ ups ≤ 1 ∧
    (∀ n, 0 < g (List.replicate n true)) ∧ ∀ a,
      (a ∈ L → ups * (g (List.replicate (enc a).length true) : ℝ) ≤ (f a : ℝ) ∧
        (f a : ℝ) ≤ (g (List.replicate (enc a).length true) : ℝ)) ∧
      (a ∉ L → 0 ≤ (f a : ℝ) ∧ (f a : ℝ) ≤ lam * (g (List.replicate (enc a).length true) : ℝ))}
/-- Every `P` language belongs to `AWPP`. -/
theorem P_subset_AWPP {α : Type} {enc : α ↪ List Bool} : P enc ⊆ AWPP enc := by
  intro L hL; obtain ⟨d, hdL, hdP⟩ := inP_iff.mp hL
  refine ⟨fun a ↦ ((if d a then 1 else 0 : ℕ) : ℤ), 0, (inSharpP_indicator hdP).inGapP, fun a ↦ ?_⟩
  simp only [Polynomial.eval_zero, pow_zero, mul_one, hdL a]; cases d a <;> simp
/-- Every `AWPP` language belongs to `APP`. -/
theorem AWPP_subset_APP {α : Type} {enc : α ↪ List Bool} : AWPP enc ⊆ APP enc := by
  rintro L ⟨f, p, hf, hL⟩
  refine ⟨f, fun y ↦ (2 : ℤ) ^ p.eval y.length, 1 / 3, 2 / 3, hf, gTwoPow encBits p,
    by norm_num, by norm_num, by norm_num, fun n ↦ by positivity, fun a ↦ ?_⟩
  obtain ⟨⟨h0, h1⟩, hy, hn⟩ := hL a; simp only [List.length_replicate, Int.cast_pow, Int.cast_ofNat]
  refine ⟨fun ha ↦ ⟨by linarith [(show (2 : ℝ) * (2 : ℝ) ^ p.eval (enc a).length ≤ 3 * (f a : ℝ)
      from by exact_mod_cast hy ha)], by exact_mod_cast h1⟩,
    fun ha ↦ ⟨by exact_mod_cast h0, by linarith [(show (3 : ℝ) * (f a : ℝ) ≤
      (2 : ℝ) ^ p.eval (enc a).length from by exact_mod_cast hn ha)]⟩⟩
/-- `APP` is closed under complementation. -/
theorem compl_mem_APP {α : Type} {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ APP enc) :
    Lᶜ ∈ APP enc := by
  obtain ⟨f, g, lam, ups, hf, hg, hlam0, hlt, hups1, hgpos, hbounds⟩ := hL
  refine ⟨fun a ↦ g (List.replicate (enc a).length true) - f a, g, 1 - ups, 1 - lam,
    InExactGapP.sub (InExactGapP.comp (pRepT (computableInPolyTime_length enc)) hg) hf, hg,
    by linarith, by linarith, by linarith, hgpos, fun a ↦ ?_⟩
  obtain ⟨hy, hn⟩ := hbounds a; simp only [Set.mem_compl_iff, not_not, Int.cast_sub]
  exact ⟨fun ha ↦ by obtain ⟨h0, hle⟩ := hn ha; exact ⟨by linarith, by linarith⟩,
    fun ha ↦ by obtain ⟨hge, h1⟩ := hy ha; exact ⟨by linarith, by linarith⟩⟩
private def bw (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
private lemma bw_nn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bw p b := by
  cases b <;> dsimp [bw] <;> linarith
private lemma sum_bw (p : ℝ) : ∑ b : Bool, bw p b = 1 := by simp [bw]
private lemma sum_prod_bw (p : ℝ) (K : ℕ) : ∑ ω : Fin K → Bool, ∏ i : Fin K, bw p (ω i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin K) (b : Bool) ↦ bw p b)]; simp only [sum_bw, prod_const_one]
private lemma sum_var_bw (p : ℝ) (K : ℕ) :
    ∑ ω : Fin K → Bool, (((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p) ^ 2 *
      ∏ k : Fin K, bw p (ω k) ≤ (K : ℝ) / 4 := by
  let X : Fin K → (Fin K → Bool) → ℝ := fun i ω ↦ (if ω i then (1 : ℝ) else 0) - p
  have hX (ω : Fin K → Bool) : (∑ i : Fin K, X i ω) =
      ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p := by
    simp only [X, sum_sub_distrib, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hterm (i j : Fin K) : ∑ ω : Fin K → Bool, X i ω * X j ω * ∏ k : Fin K, bw p (ω k) =
      if i = j then p * (1 - p) else 0 := by
    by_cases hij : i = j
    · subst hij
      let fac : Fin K → Bool → ℝ := fun k b ↦
        if k = i then ((if b then (1 : ℝ) else 0) - p) ^ 2 * bw p b else bw p b
      have hrew (ω : Fin K → Bool) :
          X i ω * X i ω * ∏ k : Fin K, bw p (ω k) = ∏ k : Fin K, fac k (ω k) := by
        rw [← prod_erase_mul univ _ (mem_univ i), ← prod_erase_mul univ _ (mem_univ i),
          prod_congr (s₁ := univ.erase i) (f := fun k ↦ bw p (ω k)) (g := fun k ↦ fac k (ω k)) rfl
            fun k hk ↦ by simp only [fac, ne_of_mem_erase hk, ↓reduceIte]]
        simp only [fac, ↓reduceIte, X]; ring
      simp_rw [hrew]; rw [← Fintype.prod_sum fac, ← prod_erase_mul univ _ (mem_univ i),
        prod_eq_one fun k hk ↦ by simp only [fac, ne_of_mem_erase hk, ↓reduceIte, sum_bw], one_mul]
      simp [fac, bw]; ring
    · let fac : Fin K → Bool → ℝ := fun k b ↦
        if k = i ∨ k = j then ((if b then (1 : ℝ) else 0) - p) * bw p b else bw p b
      have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
      have hrew (ω : Fin K → Bool) :
          X i ω * X j ω * ∏ k : Fin K, bw p (ω k) = ∏ k : Fin K, fac k (ω k) := by
        have heq : ∏ k ∈ (univ.erase i).erase j, bw p (ω k) =
            ∏ k ∈ (univ.erase i).erase j, fac k (ω k) := prod_congr rfl fun k hk ↦ by
          simp only [fac, (mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp hk).1, or_self,
            ↓reduceIte]
        rw [← prod_erase_mul univ _ (mem_univ i), ← prod_erase_mul (univ.erase i) _ hj,
          ← prod_erase_mul univ (fun k ↦ fac k (ω k)) (mem_univ i),
          ← prod_erase_mul (univ.erase i) (fun k ↦ fac k (ω k)) hj, heq]
        simp only [fac, true_or, or_true, ↓reduceIte, X]; ring
      simp_rw [hrew]; rw [← Fintype.prod_sum fac]; simp only [hij, ↓reduceIte]
      exact prod_eq_zero (mem_univ i) (by simp [fac, bw]; ring)
  have hex : ∑ ω : Fin K → Bool,
      (((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p) ^ 2 *
        ∏ k : Fin K, bw p (ω k) = (K : ℝ) * (p * (1 - p)) := by
    simp_rw [← hX, sq, sum_mul, mul_sum]; rw [sum_comm]; simp_rw [sum_mul]
    rw [sum_congr rfl fun _ _ ↦ sum_comm,
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hterm i j]; simp
  rw [hex]; nlinarith [sq_nonneg (p - 1 / 2), Nat.cast_nonneg (α := ℝ) K]
private def thrPoly (K t : ℕ) (g D : ℤ) : ℤ :=
  ∑ ω : Fin K → Bool with t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card,
    ∏ i : Fin K, if ω i then g else D - g
private lemma thrPoly_cast (K t : ℕ) (g D : ℤ) (hD : 0 < D) :
    (thrPoly K t g D : ℝ) = (D : ℝ) ^ K * ∑ ω : Fin K → Bool with
      t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card, ∏ i : Fin K, bw ((g : ℝ) / (D : ℝ)) (ω i)
    := by
  have hne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [thrPoly, Int.cast_sum, mul_sum]; refine sum_congr rfl fun ω _ ↦ ?_
  rw [Int.cast_prod, ← Fin.prod_const K (D : ℝ), ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by cases ω i <;> simp [bw] <;> field_simp [hne]
/-- **Constant-gap threshold amplification for `APP`**: normalizes `(lam, ups)` to `(1/3, 2/3)`. -/
theorem exists_APP_gap_two_thirds {α : Type} {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ APP enc) :
    ∃ (f₁ : α → ℤ) (g₁ : List Bool → ℤ),
      f₁ ∈ GapP enc ∧ g₁ ∈ GapP encBits ∧ (∀ n, 0 < g₁ (List.replicate n true)) ∧
      ∀ a, let D := g₁ (List.replicate (enc a).length true)
        (0 ≤ f₁ a ∧ f₁ a ≤ D) ∧ (a ∈ L → 2 * D ≤ 3 * f₁ a) ∧ (a ∉ L → 3 * f₁ a ≤ D) := by
  obtain ⟨f, g, lam, ups, hf, hg, hlam0, hlt, hups1, hgpos, hbounds⟩ := hL
  let δ : ℝ := (ups - lam) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  let μ : ℝ := (ups + lam) / 2; have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith
  let M : ℕ := max 4 ⌈3 / δ⌉₊; let K : ℕ := M ^ 2; let t : ℕ := ⌊(K : ℝ) * μ⌋₊ + 1
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast le_max_left 4 ⌈3 / δ⌉₊
  have hMδ : 3 ≤ (M : ℝ) * δ := (div_le_iff₀ hδ).mp <|
    (Nat.le_ceil (3 / δ)).trans (by exact_mod_cast le_max_right 4 ⌈3 / δ⌉₊)
  have hKe : (K : ℝ) = (M : ℝ) ^ 2 := by dsimp [K]; push_cast; rfl
  have hKδ : 2 * (M : ℝ) ≤ (K : ℝ) * δ - 1 := by rw [hKe]; nlinarith
  have hsq : 4 * (K : ℝ) ≤ ((K : ℝ) * δ - 1) ^ 2 := by
    have hm := mul_nonneg (show 0 ≤ (K : ℝ) * δ - 1 - 2 * (M : ℝ) by linarith)
      (show 0 ≤ (K : ℝ) * δ - 1 + 2 * (M : ℝ) by linarith); rw [hKe] at hm ⊢; linarith
  have ht_gt : (K : ℝ) * μ < t := by dsimp [t]; exact_mod_cast Nat.lt_floor_add_one ((K : ℝ) * μ)
  have ht_le : (t : ℝ) ≤ (K : ℝ) * μ + 1 := by
    dsimp [t]; push_cast; linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) hμ0)]
  have hd := InExactGapP.comp (pRepT (computableInPolyTime_length enc)) hg
  refine ⟨fun a ↦ thrPoly K t (f a) (g (List.replicate (enc a).length true)), fun y ↦ g y ^ K,
    gSumF _ _ fun ω _ ↦ gProdF univ (fun i a ↦ if ω i then f a else
      g (List.replicate (enc a).length true) - f a) fun i _ ↦ by
        cases hω : ω i <;> [exact InExactGapP.sub hd hf; exact hf],
    gPow hg (computableInPolyTime_const encBits unaryUnit K), fun n ↦ pow_pos (hgpos n) K,
    fun a ↦ ?_⟩
  set D₀ : ℤ := g (List.replicate (enc a).length true)
  have hD₀ : 0 < D₀ := hgpos (enc a).length; have hDr : (0 : ℝ) < D₀ := Int.cast_pos.mpr hD₀
  obtain ⟨hy_a, hn_a⟩ := hbounds a
  have hfb : (0 : ℝ) ≤ (f a : ℝ) ∧ (f a : ℝ) ≤ (D₀ : ℝ) := by
    by_cases ha : a ∈ L
    · obtain ⟨hge, hle⟩ := hy_a ha; exact ⟨le_trans (mul_nonneg (by linarith) hDr.le) hge, hle⟩
    · obtain ⟨hge, hle⟩ := hn_a ha; exact ⟨hge, le_trans hle (by nlinarith)⟩
  let p : ℝ := (f a : ℝ) / (D₀ : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hfb.1 hDr.le; have hp1 : p ≤ 1 := (div_le_one hDr).mpr hfb.2
  let gd := univ.filter fun ω : Fin K → Bool ↦ t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card
  let bd := univ.filter fun ω : Fin K → Bool ↦ ¬ t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card
  have hsp : (∑ ω ∈ gd, ∏ k : Fin K, bw p (ω k)) + (∑ ω ∈ bd, ∏ k : Fin K, bw p (ω k)) = 1 := by
    simpa only [gd, bd] using (sum_filter_add_sum_filter_not (univ : Finset (Fin K → Bool))
      (fun ω : Fin K → Bool ↦ t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card)
      (fun ω ↦ ∏ k : Fin K, bw p (ω k))).trans (sum_prod_bw p K)
  have hPnn (ω : Fin K → Bool) : 0 ≤ ∏ k : Fin K, bw p (ω k) :=
    prod_nonneg fun _ _ ↦ bw_nn hp0 hp1 _
  have hgnn : 0 ≤ ∑ ω ∈ gd, ∏ k : Fin K, bw p (ω k) := sum_nonneg fun _ _ ↦ hPnn _
  have hbnn : 0 ≤ ∑ ω ∈ bd, ∏ k : Fin K, bw p (ω k) := sum_nonneg fun _ _ ↦ hPnn _
  have hca := thrPoly_cast K t (f a) D₀ hD₀; have hD1 : (0 : ℝ) < (D₀ : ℝ) ^ K := pow_pos hDr K
  have hKp : (0 : ℝ) < K := by dsimp [K]; positivity
  have hch (S : Finset (Fin K → Bool)) (hS : ∀ ω ∈ S, ((K : ℝ) * δ - 1) ^ 2 ≤
      (((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p) ^ 2) :
      ∑ ω ∈ S, ∏ k : Fin K, bw p (ω k) ≤ 1 / 3 := by
    have h4 : 4 * (K : ℝ) * ∑ ω ∈ S, ∏ k : Fin K, bw p (ω k) ≤ (K : ℝ) / 4 := by
      rw [mul_sum]
      exact (sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_right (hsq.trans (hS ω hω))
        (hPnn ω)).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ ↦
          mul_nonneg (sq_nonneg _) (hPnn _)).trans (sum_var_bw p K))
    nlinarith
  refine ⟨⟨by exact_mod_cast (show (0 : ℝ) ≤ (thrPoly K t (f a) D₀ : ℝ) by
      rw [hca]; exact mul_nonneg hD1.le hgnn),
    by exact_mod_cast (show (thrPoly K t (f a) D₀ : ℝ) ≤ ((D₀ ^ K : ℤ) : ℝ) by
      rw [hca, Int.cast_pow]; nlinarith)⟩, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hp_ge : ups ≤ p := (le_div_iff₀ hDr).mpr (hy_a ha).1
    have hbl := hch bd fun ω hω ↦ by
      have : ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) + 1 ≤ t := by
        exact_mod_cast not_le.mp (mem_filter.mp hω).2
      have : ups = μ + δ := by dsimp [μ, δ]; ring
      have : (K : ℝ) * δ - 1 ≤ (K : ℝ) * p - ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ)
        := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast (show (2 : ℝ) * ((D₀ ^ K : ℤ) : ℝ) ≤ 3 * (thrPoly K t (f a) D₀ : ℝ) by
      rw [hca, Int.cast_pow]; nlinarith)
  · have hp_le : p ≤ lam := (div_le_iff₀ hDr).mpr (hn_a ha).2
    have hgl := hch gd fun ω hω ↦ by
      have : (t : ℝ) ≤ ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) := by
        exact_mod_cast (mem_filter.mp hω).2
      have : lam = μ - δ := by dsimp [μ, δ]; ring
      have : (K : ℝ) * δ - 1 ≤ ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p
        := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast (show 3 * (thrPoly K t (f a) D₀ : ℝ) ≤ ((D₀ ^ K : ℤ) : ℝ) by
      rw [hca, Int.cast_pow]; nlinarith)
/-- Every `APP` language belongs to `PP`. -/
theorem APP_subset_PP {α : Type} {enc : α ↪ List Bool} : APP enc ⊆ PP enc := by
  intro L hL; obtain ⟨f₁, g₁, hf₁, hg₁, hg₁_pos, hbounds⟩ := exists_APP_gap_two_thirds hL
  refine inPP_iff_exists_inGapP_pos.mpr ⟨fun a ↦ (f₁ a + f₁ a) - g₁ (List.replicate (enc a).length
    true), InExactGapP.sub (InExactGapP.add hf₁ hf₁) (InExactGapP.comp (pRepT
    (computableInPolyTime_length enc)) hg₁), fun a ↦ ?_⟩
  have hpos := hg₁_pos (enc a).length; obtain ⟨_, hy, hn⟩ := hbounds a
  by_cases ha : a ∈ L <;> [exact iff_of_true ha (by linarith [hy ha]);
    exact iff_of_false ha (by linarith [hn ha])]
/-! ### 2. Arbitrary-denominator majority amplification and Fenner's query weights -/
private lemma chernoff_six (e : ℕ) : ((1089 : ℝ) / 1225) ^ (6 * e) ≤ ((2 : ℝ) ^ e)⁻¹ := by
  rw [pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num : ((1089 : ℝ) / 1225) ^ 6 ≤ 2⁻¹) e
private lemma chernoff_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp23 : 2 / 3 ≤ p) (R : ℕ) :
    ∑ w : Fin (2 * R) → Bool with (univ.filter fun i : Fin (2 * R) ↦ w i = true).card ≤ R,
      ∏ i : Fin (2 * R), bw p (w i) ≤ ((1089 : ℝ) / 1225) ^ R := by
  let u : ℝ := 7 / 5; let tilt : Bool → ℝ := fun b ↦ if b then u⁻¹ else u
  have hup : 0 < u := by dsimp [u]; norm_num
  have h1 : ∑ w : Fin (2 * R) → Bool with (univ.filter fun i : Fin (2 * R) ↦ w i = true).card ≤ R,
      ∏ i : Fin (2 * R), bw p (w i) ≤
      ∑ w : Fin (2 * R) → Bool, ∏ i : Fin (2 * R), (tilt (w i) * bw p (w i)) := by
    refine (sum_le_sum fun w hw ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ prod_nonneg fun _ _ ↦
        mul_nonneg (by cases ‹Fin (2 * R) → Bool› _ <;> dsimp [tilt] <;> positivity)
          (bw_nn hp0 hp1 _))
    rw [prod_mul_distrib]; refine le_mul_of_one_le_left (prod_nonneg fun _ _ ↦ bw_nn hp0 hp1 _) ?_
    set k := (univ.filter fun i : Fin (2 * R) ↦ w i = true).card; have hk := (mem_filter.mp hw).2
    have hrew : (∏ i : Fin (2 * R), tilt (w i)) = ∏ i : Fin (2 * R), if w i = true then u⁻¹ else u
      := prod_congr rfl fun i _ ↦ by cases w i <;> simp [tilt]
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
      (fun i ↦ w i = true); simp only [card_univ, Fintype.card_fin] at hc
    rw [hrew, prod_ite, prod_const, prod_const, show (univ.filter fun i : Fin (2 * R) ↦
      ¬ w i = true).card = k + (2 * R - 2 * k) by omega, pow_add, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hup.ne', one_pow, one_mul]; exact one_le_pow₀ (by dsimp [u]; norm_num)
  have h2 : (∑ w : Fin (2 * R) → Bool, ∏ i : Fin (2 * R), (tilt (w i) * bw p (w i))) =
      ((p * u⁻¹ + (1 - p) * u) ^ 2) ^ R := by
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * R)) (b : Bool) ↦ tilt b * bw p b),
      prod_const, card_univ, Fintype.card_fin, pow_mul]; congr 2; simp [tilt, bw]; ring
  have hsq : (p * u⁻¹ + (1 - p) * u) ^ 2 ≤ 1089 / 1225 := by
    rw [show (1089 / 1225 : ℝ) = ((2 / 3 : ℝ) * u⁻¹ + (1 / 3 : ℝ) * u) ^ 2 by dsimp [u]; norm_num]
    exact pow_le_pow_left₀ (by dsimp [u]; linarith) (by dsimp [u]; linarith) 2
  exact h1.trans (h2.le.trans (pow_le_pow_left₀ (sq_nonneg _) hsq R))
private lemma majPoly_cast {g D : ℤ} (hD : 0 < D) (R : ℕ) :
    (majorityPolynomial g D R : ℝ) = (D : ℝ) ^ (2 * R) *
      ∑ w : Fin (2 * R) → Bool with R < (univ.filter fun i : Fin (2 * R) ↦ w i = true).card,
        ∏ i : Fin (2 * R), bw ((g : ℝ) / (D : ℝ)) (w i) := by
  have hne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [majorityPolynomial, Int.cast_sum, sum_filter, mul_sum]; refine sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rw [Int.cast_prod, ← Fin.prod_const (2 * R) (D : ℝ), ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by cases w i <;> simp [bw] <;> field_simp [hne]
  · simp
/-- **Majority-polynomial bounds for arbitrary positive integer denominators**. -/
theorem majorityPolynomial_bounds_of_pos {g D : ℤ} {e : ℕ}
    (hD : 0 < D) (h0 : 0 ≤ g) (h1 : g ≤ D) :
    let H := majorityPolynomial g D (6 * e); let M := D ^ (12 * e)
    (0 ≤ H ∧ H ≤ M) ∧ (2 * D ≤ 3 * g → (2 : ℤ) ^ e * (M - H) ≤ M) ∧
      (3 * g ≤ D → (2 : ℤ) ^ e * H ≤ M) := by
  have hDr : (0 : ℝ) < D := Int.cast_pos.mpr hD; let p : ℝ := (g : ℝ) / (D : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (by exact_mod_cast h0) hDr.le
  have hp1 : p ≤ 1 := (div_le_one hDr).mpr (by exact_mod_cast h1)
  set R := 6 * e; have h12 : 2 * R = 12 * e := by dsimp [R]; ring
  have hMp : (0 : ℝ) < (D : ℝ) ^ (2 * R) := pow_pos hDr (2 * R)
  have hca := majPoly_cast (g := g) hD R; have h2ep : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  let mS := univ.filter fun w : Fin (2 * R) → Bool ↦ R < (univ.filter fun i ↦ w i = true).card
  let nS := univ.filter fun w : Fin (2 * R) → Bool ↦ ¬ R < (univ.filter fun i ↦ w i = true).card
  have hsp : (∑ w ∈ mS, ∏ i, bw p (w i)) + (∑ w ∈ nS, ∏ i, bw p (w i)) = 1 := by
    simpa only [mS, nS] using (sum_filter_add_sum_filter_not (univ : Finset (Fin (2 * R) → Bool))
      (fun w : Fin (2 * R) → Bool ↦ R < (univ.filter fun i ↦ w i = true).card)
      (fun w ↦ ∏ i, bw p (w i))).trans (sum_prod_bw p (2 * R))
  have hnnn : 0 ≤ ∑ w ∈ nS, ∏ i, bw p (w i) :=
    sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ bw_nn hp0 hp1 _
  dsimp only; rw [← h12]
  refine ⟨⟨by exact_mod_cast (show (0 : ℝ) ≤ (majorityPolynomial g D R : ℝ) by
      rw [hca]; exact mul_nonneg hMp.le (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦
        bw_nn hp0 hp1 _)),
    by exact_mod_cast (show (majorityPolynomial g D R : ℝ) ≤ ((D ^ (2 * R) : ℤ) : ℝ) by
      rw [hca, Int.cast_pow]; nlinarith)⟩, fun hy ↦ ?_, fun hn ↦ ?_⟩
  · have hp23 : 2 / 3 ≤ p := by
      have : (2 : ℝ) * D ≤ 3 * g := by exact_mod_cast hy
      rw [show p = (g : ℝ) / D from rfl, div_le_div_iff₀ (by norm_num) hDr]; linarith
    have ht2 : ∑ w ∈ nS, ∏ i, bw p (w i) ≤ ((2 : ℝ) ^ e)⁻¹ := by
      rw [show nS = univ.filter fun w : Fin (2 * R) → Bool ↦
          (univ.filter fun i : Fin (2 * R) ↦ w i = true).card ≤ R by ext w; simp [nS]]
      exact (chernoff_le hp0 hp1 hp23 R).trans (chernoff_six e)
    have hmul : (2 : ℝ) ^ e * ∑ w ∈ nS, ∏ i, bw p (w i) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ht2 h2ep.le).trans_eq (mul_inv_cancel₀ h2ep.ne')
    exact_mod_cast (show (2 : ℝ) ^ e * (((D ^ (2 * R) : ℤ) : ℝ) - (majorityPolynomial g D R : ℝ)) ≤
        ((D ^ (2 * R) : ℤ) : ℝ) by
      rw [hca, Int.cast_pow, show (D : ℝ) ^ (2 * R) - (D : ℝ) ^ (2 * R) * ∑ w ∈ mS, ∏ i, bw p (w i)
        = (D : ℝ) ^ (2 * R) * ∑ w ∈ nS, ∏ i, bw p (w i) by nlinarith]; nlinarith)
  · have hq23 : 2 / 3 ≤ 1 - p := by
      have : (3 : ℝ) * g ≤ D := by exact_mod_cast hn
      have : p ≤ 1 / 3 := by
        rw [show p = (g : ℝ) / D from rfl, div_le_div_iff₀ hDr (by norm_num)]; linarith
      linarith
    let fl (w : Fin (2 * R) → Bool) (i : Fin (2 * R)) : Bool := !(w i)
    have hfl : Function.Injective fl := fun _ _ h ↦ funext fun i ↦ Bool.not_inj (congrFun h i)
    have hmf : (∑ w ∈ mS, ∏ i, bw p (w i)) ≤ ∑ w : Fin (2 * R) → Bool with
        (univ.filter fun i : Fin (2 * R) ↦ w i = true).card ≤ R, ∏ i, bw (1 - p) (w i) := by
      rw [show (∑ w ∈ mS, ∏ i, bw p (w i)) = ∑ w ∈ mS.image fl, ∏ i, bw (1 - p) (w i) by
        rw [sum_image fun _ _ _ _ h ↦ hfl h]
        exact sum_congr rfl fun w _ ↦ prod_congr rfl fun i _ ↦ by
          cases hw : w i <;> simp [fl, bw, hw]]
      refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦
        prod_nonneg fun _ _ ↦ bw_nn (by linarith) (by linarith) _
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hw; simp only [mS, mem_filter, mem_univ, true_and] at hu ⊢
      have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
        (fun i ↦ u i = true); simp only [card_univ, Fintype.card_fin] at hc
      rw [show (univ.filter fun i : Fin (2 * R) ↦ fl u i = true) =
        univ.filter fun i : Fin (2 * R) ↦ ¬ u i = true by ext i; simp [fl]]; omega
    have hmul : (2 : ℝ) ^ e * ∑ w ∈ mS, ∏ i, bw p (w i) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((hmf.trans (chernoff_le (by linarith) (by linarith) hq23 R)).trans
        (chernoff_six e)) h2ep.le).trans_eq (mul_inv_cancel₀ h2ep.ne')
    exact_mod_cast (show (2 : ℝ) ^ e * (majorityPolynomial g D R : ℝ) ≤ ((D ^ (2 * R) : ℤ) : ℝ) by
      rw [hca, Int.cast_pow]; nlinarith)
/-- **Fenner's product-denominator `GapP` query weights for `APP` (Fenner 2003, Theorem 4.2)**. -/
theorem exists_APP_queryWeights {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    (hA : A ∈ APP encBits) {T e : α → ℕ}
    (hT : ComputableInPolyTime enc encUnary T) (he : ComputableInPolyTime enc encUnary e) :
    ∃ D ∈ GapP enc, ∃ H ∈ GapP (encPair enc encBits), (∀ a, 0 < D a) ∧ ∀ a w,
        (0 ≤ H (a, w) ∧ H (a, w) ≤ D a) ∧
          (w.take (T a) ∈ A → (2 : ℤ) ^ e a * (D a - H (a, w)) ≤ D a) ∧
          (w.take (T a) ∉ A → (2 : ℤ) ^ e a * H (a, w) ≤ D a) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hg₁_pos, hbounds⟩ := exists_APP_gap_two_thirds hA
  have hOf := HasCslibEncoding.of_cslib (ea := unaryUnit) (enc := encUnary)
  have hTu := hT.comp hOf; have heu := he.comp hOf; let encP := encPair enc encBits
  have hPp := HasCslibEncoding.of_cslib (ea := encodeProdList enc idB) (enc := encP)
  have hp1 := hPp.comp (computableInPolyTime_fst enc idB)
  have hp2 := hPp.comp (computableInPolyTime_snd enc idB)
  let query (x : α × List Bool) : List Bool := x.2.take (T x.1)
  have hq : ComputableInPolyTime encP encBits query :=
    computableInPolyTime_of_encode_eq (pTake hp2 (hp1.comp hTu)) fun _ ↦ rfl
  let H₀ (x : α × List Bool) : ℤ :=
    majorityPolynomial (f₁ (query x)) (g₁ (List.replicate (query x).length true)) (6 * e x.1)
  have hH₀ : H₀ ∈ GapP encP := gMajPoly (InExactGapP.comp hq hf₁)
    (InExactGapP.comp (pRepT (hq.comp (computableInPolyTime_length encBits))) hg₁)
    (polyTime_mul (computableInPolyTime_const encP unaryUnit 6) (hp1.comp heu))
  let fac (p : α × ℕ) : ℤ := (g₁ (List.replicate p.2 true)) ^ (12 * e p.1)
  have hfac : InExactGapP (encodeProdList enc unaryUnit) fac := gPow
    (InExactGapP.comp (pRepT (computableInPolyTime_snd enc unaryUnit)) hg₁)
    (polyTime_mul (computableInPolyTime_const _ unaryUnit 12)
      ((computableInPolyTime_fst enc unaryUnit).comp heu))
  let pFac (p : (α × List Bool) × ℕ) : ℤ :=
    if p.2 = (query p.1).length then 1 else fac (p.1.1, p.2)
  have hpFac : InExactGapP (encodeProdList encP unaryUnit) pFac :=
    (gIte (polyTime_eq (computableInPolyTime_snd encP unaryUnit)
        (((computableInPolyTime_fst encP unaryUnit).comp hq).comp
          (computableInPolyTime_length encBits)))
      (InExactGapP.const _ 1) (InExactGapP.comp (((computableInPolyTime_fst encP unaryUnit).comp
        hp1).prodMk (computableInPolyTime_snd encP unaryUnit)) hfac)).of_eq fun p ↦ by
      simp [pFac, encBits]
  let D (a : α) : ℤ := ∏ i ∈ range (T a + 1), fac (a, i)
  let Pad (x : α × List Bool) : ℤ := ∏ i ∈ range (T x.1 + 1), pFac (x, i)
  refine ⟨D, gProd (hTu.comp computableInPolyTime_succ_unary) hfac, fun x ↦ H₀ x * Pad x,
    InExactGapP.mul hH₀ (gProd ((hp1.comp hTu).comp computableInPolyTime_succ_unary) hpFac),
    fun a ↦ prod_pos fun i _ ↦ pow_pos (hg₁_pos i) _, fun a w ↦ ?_⟩
  let q := query (a, w)
  have hq_lt : q.length < T a + 1 := Nat.lt_succ_of_le (List.length_take_le ..)
  have hPp : 0 < Pad (a, w) := prod_pos fun i _ ↦ by
    dsimp [pFac, fac]; split_ifs <;> first | exact zero_lt_one | exact pow_pos (hg₁_pos i) _
  have hDs : D a = fac (a, q.length) * Pad (a, w) := by
    dsimp [D, Pad]
    rw [← mul_prod_erase (range (T a + 1)) (fun i ↦ fac (a, i)) (mem_range.mpr hq_lt),
      ← mul_prod_erase (range (T a + 1)) (fun i ↦ pFac ((a, w), i)) (mem_range.mpr hq_lt),
      show pFac ((a, w), q.length) = 1 by simp [pFac, q], one_mul]
    congr 1; exact prod_congr rfl fun i hi ↦ by simp [pFac, q, ne_of_mem_erase hi]
  obtain ⟨hb_q, hy_q, hn_q⟩ := hbounds q
  obtain ⟨hb_m, hy_m, hn_m⟩ :=
    majorityPolynomial_bounds_of_pos (e := e a) (hg₁_pos q.length) hb_q.1 hb_q.2
  rw [hDs]
  refine ⟨⟨mul_nonneg hb_m.1 hPp.le, mul_le_mul_of_nonneg_right hb_m.2 hPp.le⟩,
    fun ha ↦ by nlinarith [hy_m (hy_q ha)], fun ha ↦ by nlinarith [hn_m (hn_q ha)]⟩
/-! ### 3. Deterministic Oracle-Tree Replay on `BoolOracleFinTM2` and `PP`-Lowness of `APP` -/
section OracleReplay
attribute [local instance] BoolOracleFinTM2.KDecidableEq BoolOracleFinTM2.KFin
  BoolOracleFinTM2.ΛFin BoolOracleFinTM2.σFin BoolOracleFinTM2.Γk₀Fin
private def qDep {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} : OracleTM2.Stmt Γ Λ σ kq → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => qDep q
  | .branch _ q₁ q₂ => max (qDep q₁) (qDep q₂) | .goto _ | .halt => 0 | .query _ q => qDep q + 1
private def qMax (tm : BoolOracleFinTM2) : ℕ := univ.sup fun l ↦ qDep (tm.m l)
private def eStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (qA : Γ kq ≃ Bool) : OracleTM2.Stmt Γ Λ σ kq → σ → (∀ k, List (Γ k)) →
    List Bool → ℕ → (Bool × List Bool) ⊕ (TM2.Cfg Γ Λ σ × List Bool × ℕ)
  | .push k f q, v, S, ans, cnt => eStmt qA q v (Function.update S k (f v :: S k)) ans cnt
  | .peek k f q, v, S, ans, cnt => eStmt qA q (f v (S k).head?) S ans cnt
  | .pop k f q, v, S, ans, cnt =>
    eStmt qA q (f v (S k).head?) (Function.update S k (S k).tail) ans cnt
  | .load a q, v, S, ans, cnt => eStmt qA q (a v) S ans cnt
  | .branch c q₁ q₂, v, S, ans, cnt =>
    cond (c v) (eStmt qA q₁ v S ans cnt) (eStmt qA q₂ v S ans cnt)
  | .goto l, v, S, ans, cnt => .inr (⟨some (l v), v, S⟩, ans, cnt)
  | .halt, v, S, ans, cnt => .inr (⟨none, v, S⟩, ans, cnt)
  | .query f q, v, S, ans, cnt => match cnt with
    | 0 => .inl (ans.headD false, (S kq).map qA)
    | cnt' + 1 => eStmt qA q (f v (ans.headD false)) S ans.tail cnt'
private def eRun (tm : BoolOracleFinTM2) (outA : tm.Γ tm.k₁ ≃ Bool) :
    ℕ → tm.Cfg → List Bool → ℕ → List Bool
  | _, ⟨none, _, S⟩, _, _ => [false, decide ((S tm.k₁).map outA = [true])]
  | 0, ⟨some _, _, _⟩, _, _ => [false, false]
  | clk + 1, ⟨some l, v, S⟩, ans, cnt => match eStmt tm.queryAlpha (tm.m l) v S ans cnt with
    | .inl (b, q) => true :: b :: q.reverse | .inr (c', ans', cnt') => eRun tm outA clk c' ans' cnt'
private def tAcc (O : List Bool → Bool) (tm : BoolOracleFinTM2) (outA : tm.Γ tm.k₁ ≃ Bool) :
    ℕ → tm.Cfg → Bool
  | _, ⟨none, _, S⟩ => decide ((S tm.k₁).map outA = [true])
  | 0, ⟨some _, _, _⟩ => false
  | clk + 1, ⟨some l, v, S⟩ => tAcc O tm outA clk (OracleTM2.stepAux O tm.queryAlpha (tm.m l) v S)
private lemma tAcc_evals (O : List Bool → Bool) (tm : BoolOracleFinTM2) (outA : tm.Γ tm.k₁ ≃ Bool) :
    ∀ (s clk : ℕ) (c : tm.Cfg) (v' : tm.σ) (S' : ∀ k, List (tm.Γ k)),
      s ≤ clk → (flip bind (tm.step O))^[s] (some c) = some ⟨none, v', S'⟩ →
      tAcc O tm outA clk c = decide ((S' tm.k₁).map outA = [true])
  | 0, clk, _, _, _, _, h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; cases clk <;> rfl
  | s + 1, clk, ⟨none, v, S⟩, _, _, _, h => by
      rw [Function.iterate_succ_apply] at h
      let rec hnone : ∀ n, (flip bind (tm.step O))^[n] none = none
        | 0 => rfl | n + 1 => by rw [Function.iterate_succ_apply]; exact hnone n
      change (flip bind (tm.step O))^[s] (tm.step O ⟨none, v, S⟩) = _ at h
      rw [show tm.step O ⟨none, v, S⟩ = none by simp [BoolOracleFinTM2.step_def], hnone] at h
      cases h
  | s + 1, clk, ⟨some l, v, S⟩, v', S', hle, h => by
      obtain ⟨clk', rfl⟩ : ∃ clk', clk = clk' + 1 := ⟨clk - 1, by omega⟩
      rw [Function.iterate_succ_apply] at h
      change (flip bind (tm.step O))^[s] (tm.step O ⟨some l, v, S⟩) = _ at h
      rw [show tm.step O ⟨some l, v, S⟩ = some (OracleTM2.stepAux O tm.queryAlpha (tm.m l) v S) by
        simp [BoolOracleFinTM2.step_def]] at h
      exact tAcc_evals O tm outA s clk' _ v' S' (by omega) h
private def twS (tm : BoolOracleFinTM2) (D : ℤ) (H : List Bool → ℤ) (cont : tm.Cfg → ℕ → ℤ) :
    OracleTM2.Stmt tm.Γ tm.Λ tm.σ tm.kq → tm.σ → (∀ k, List (tm.Γ k)) → ℕ → ℤ
  | .push k f q, v, S, rem => twS tm D H cont q v (Function.update S k (f v :: S k)) rem
  | .peek k f q, v, S, rem => twS tm D H cont q (f v (S k).head?) S rem
  | .pop k f q, v, S, rem =>
    twS tm D H cont q (f v (S k).head?) (Function.update S k (S k).tail) rem
  | .load a q, v, S, rem => twS tm D H cont q (a v) S rem
  | .branch c q₁ q₂, v, S, rem =>
    cond (c v) (twS tm D H cont q₁ v S rem) (twS tm D H cont q₂ v S rem)
  | .goto l, v, S, rem => cont ⟨some (l v), v, S⟩ rem
  | .halt, v, S, rem => cont ⟨none, v, S⟩ rem
  | .query _ _, _, _, 0 => 0
  | .query f q, v, S, rem + 1 =>
    let qw := (S tm.kq).map tm.queryAlpha
    H qw * twS tm D H cont q (f v true) S rem + (D - H qw) * twS tm D H cont q (f v false) S rem
private def tw (tm : BoolOracleFinTM2) (outA : tm.Γ tm.k₁ ≃ Bool) (D : ℤ) (H : List Bool → ℤ) :
    ℕ → tm.Cfg → ℕ → ℤ
  | _, ⟨none, _, S⟩, rem => if (S tm.k₁).map outA = [true] then D ^ rem else 0
  | 0, ⟨some _, _, _⟩, _ => 0
  | clk + 1, ⟨some l, v, S⟩, rem => twS tm D H (tw tm outA D H clk) (tm.m l) v S rem
private def stFac (D : ℤ) (H : List Bool → ℤ) (out : List Bool) (b : Bool) : ℤ :=
  if out.getD 0 false then
    if out.getD 1 false then H (out.drop 2).reverse else D - H (out.drop 2).reverse
  else if b then 0 else D
private lemma sum_prod_inact (D : ℤ) (rem : ℕ) :
    ∑ ans : Fin rem → Bool, ∏ j : Fin rem, (if ans j then (0 : ℤ) else D) = D ^ rem := by
  rw [← Fintype.prod_sum (fun (_ : Fin rem) (b : Bool) ↦ if b then (0 : ℤ) else D)]; simp
private lemma tw_eq_sum (tm : BoolOracleFinTM2) (outA : tm.Γ tm.k₁ ≃ Bool)
    (D : ℤ) (H : List Bool → ℤ) :
    ∀ (clk : ℕ) (c : tm.Cfg) (rem : ℕ), clk * qMax tm ≤ rem →
      tw tm outA D H clk c rem = ∑ ans : Fin rem → Bool,
        (if (eRun tm outA clk c (List.ofFn ans) rem).getD 1 false then (1 : ℤ) else 0) *
          ∏ j : Fin rem, stFac D H (eRun tm outA clk c (List.ofFn ans) j.val) (ans j)
  | _, ⟨none, _, S⟩, rem, _ => by
      simp only [tw, eRun, List.getD_cons_succ, List.getD_cons_zero, stFac, Bool.false_eq_true,
        ↓reduceIte]; by_cases hS : (S tm.k₁).map outA = [true] <;> simp [hS, sum_prod_inact]
  | 0, ⟨some _, _, _⟩, _, _ => by simp [tw, eRun]
  | clk + 1, ⟨some l, v, S⟩, rem, hrem => by
      let ev := fun (r : (Bool × List Bool) ⊕ (tm.Cfg × List Bool × ℕ)) ↦ match r with
        | .inl (b, q) => true :: b :: q.reverse | .inr (c', a', k') => eRun tm outA clk c' a' k'
      let rec hstmt : ∀ (s : OracleTM2.Stmt tm.Γ tm.Λ tm.σ tm.kq) (v : tm.σ)
          (S : ∀ k, List (tm.Γ k)) (rem : ℕ), clk * qMax tm + qDep s ≤ rem →
          twS tm D H (tw tm outA D H clk) s v S rem = ∑ ans : Fin rem → Bool,
            (if (ev (eStmt tm.queryAlpha s v S (List.ofFn ans) rem)).getD 1 false then (1 : ℤ)
              else 0) * ∏ j : Fin rem,
                stFac D H (ev (eStmt tm.queryAlpha s v S (List.ofFn ans) j.val)) (ans j)
        | .push _ _ q, _, _, _, hr | .peek _ _ q, _, _, _, hr
        | .pop _ _ q, _, _, _, hr | .load _ q, _, _, _, hr => hstmt q _ _ _ hr
        | .branch condf q₁ q₂, v, S, rem, hr => by
            simp only [qDep] at hr; cases hc : condf v
            · simpa only [twS, eStmt, hc, Bool.cond_false] using hstmt q₂ v S rem (by omega)
            · simpa only [twS, eStmt, hc, Bool.cond_true] using hstmt q₁ v S rem (by omega)
        | .goto g, v, S, rem, hr =>
            tw_eq_sum tm outA D H clk ⟨some (g v), v, S⟩ rem (by simp [qDep] at hr; omega)
        | .halt, v, S, rem, hr =>
            tw_eq_sum tm outA D H clk ⟨none, v, S⟩ rem (by simp [qDep] at hr; omega)
        | .query f q, v, S, rem, hr => by
            simp only [qDep] at hr; obtain ⟨rem', rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
            simp only [twS]
            rw [hstmt q (f v true) S rem' (by omega), hstmt q (f v false) S rem' (by omega)]
            let gS (ans : Fin (rem' + 1) → Bool) : ℤ :=
              (if (ev (eStmt tm.queryAlpha (.query f q) v S (List.ofFn ans) (rem' + 1))).getD 1
                false then (1 : ℤ) else 0) * ∏ j : Fin (rem' + 1), stFac D H
                  (ev (eStmt tm.queryAlpha (.query f q) v S (List.ofFn ans) j.val)) (ans j)
            rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (rem' + 1) ↦ Bool)
              (fun pr ↦ gS (Fin.cons pr.1 pr.2)) gS (fun _ ↦ rfl),
              Fintype.sum_prod_type, Fintype.sum_bool, mul_sum, mul_sum]
            have hbr (b : Bool) (ans' : Fin rem' → Bool) :
                (if b then H ((S tm.kq).map tm.queryAlpha)
                  else D - H ((S tm.kq).map tm.queryAlpha)) *
                ((if (ev (eStmt tm.queryAlpha q (f v b) S (List.ofFn ans') rem')).getD 1 false
                  then (1 : ℤ) else 0) * ∏ j : Fin rem', stFac D H
                    (ev (eStmt tm.queryAlpha q (f v b) S (List.ofFn ans') j.val)) (ans' j))
                = gS (Fin.cons b ans') := by
              have hof : List.ofFn (Fin.cons b ans') = b :: List.ofFn ans' := by
                rw [List.ofFn_succ]; rfl
              cases b <;> simp only [gS, hof, eStmt, ev, List.headD_cons, List.tail_cons,
                Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, stFac, List.getD_cons_zero,
                List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, List.reverse_reverse,
                Bool.false_eq_true, ↓reduceIte, Fin.cons_succ] <;> ring
            exact congrArg₂ (· + ·) (sum_congr rfl fun a' _ ↦ by simpa using hbr true a')
              (sum_congr rfl fun a' _ ↦ by simpa using hbr false a')
      have hdm : qDep (tm.m l) ≤ qMax tm := le_sup (f := fun l' ↦ qDep (tm.m l')) (mem_univ l)
      exact hstmt (tm.m l) v S rem (by nlinarith)
private lemma brErr {D wG wB TG TB : ℤ} {e rem' : ℕ} {acc : Bool} (hD : 0 ≤ D)
    (hwg0 : 0 ≤ wG) (hwg1 : wG ≤ D) (hwb0 : 0 ≤ wB) (hsum : wG + wB = D)
    (hwbE : (2 : ℤ) ^ e * wB ≤ D) (hTb0 : 0 ≤ TB) (hTb1 : TB ≤ D ^ rem')
    (hTgE : (2 : ℤ) ^ e * |TG - D ^ rem' * (if acc then 1 else 0)| ≤ (rem' : ℤ) * D ^ rem') :
    (2 : ℤ) ^ e * |wG * TG + wB * TB - D ^ (rem' + 1) * (if acc then 1 else 0)| ≤
      ((rem' + 1 : ℕ) : ℤ) * D ^ (rem' + 1) := by
  have h2e : (0 : ℤ) ≤ (2 : ℤ) ^ e := by positivity
  set ind : ℤ := if acc then 1 else 0
  have hind : |TB - D ^ rem' * ind| ≤ D ^ rem' := by
    dsimp only [ind]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [pow_nonneg hD rem']
  have htri : |wG * TG + wB * TB - D ^ (rem' + 1) * ind| ≤
      wG * |TG - D ^ rem' * ind| + wB * |TB - D ^ rem' * ind| := by
    rw [show wG * TG + wB * TB - D ^ (rem' + 1) * ind =
      wG * (TG - D ^ rem' * ind) + wB * (TB - D ^ rem' * ind) by rw [pow_succ, ← hsum]; ring]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hwg0, abs_of_nonneg hwb0])
  have hm1 : (2 : ℤ) ^ e * (wG * |TG - D ^ rem' * ind|) ≤ (rem' : ℤ) * D ^ (rem' + 1) := by
    rw [show (2 : ℤ) ^ e * (wG * |TG - D ^ rem' * ind|) =
      wG * ((2 : ℤ) ^ e * |TG - D ^ rem' * ind|) by ring, pow_succ]
    exact (mul_le_mul hwg1 hTgE (mul_nonneg h2e (abs_nonneg _)) hD).trans_eq (by ring)
  have hm2 : (2 : ℤ) ^ e * (wB * |TB - D ^ rem' * ind|) ≤ D ^ (rem' + 1) := by
    rw [show (2 : ℤ) ^ e * (wB * |TB - D ^ rem' * ind|) =
      ((2 : ℤ) ^ e * wB) * |TB - D ^ rem' * ind| by ring, pow_succ]
    exact (mul_le_mul hwbE hind (abs_nonneg _) hD).trans_eq (by ring)
  have hfin := mul_le_mul_of_nonneg_left htri h2e; rw [mul_add] at hfin; push_cast; linarith
private lemma tw_err (O : List Bool → Bool) (tm : BoolOracleFinTM2) (outA : tm.Γ tm.k₁ ≃ Bool)
    (D : ℤ) (H : List Bool → ℤ) (e B : ℕ) (hD : 0 ≤ D)
    (hH : ∀ q : List Bool, q.length ≤ B → (0 ≤ H q ∧ H q ≤ D) ∧
      (O q = true → (2 : ℤ) ^ e * (D - H q) ≤ D) ∧ (O q = false → (2 : ℤ) ^ e * H q ≤ D)) :
    ∀ (clk : ℕ) (c : tm.Cfg) (rem : ℕ), clk * qMax tm ≤ rem →
      (∀ k, (c.stk k).length + clk * tm.stepPushBound ≤ B) →
      (0 ≤ tw tm outA D H clk c rem ∧ tw tm outA D H clk c rem ≤ D ^ rem) ∧
      (2 : ℤ) ^ e * |tw tm outA D H clk c rem - D ^ rem * (if tAcc O tm outA clk c then 1 else 0)|
        ≤ (rem : ℤ) * D ^ rem
  | _, ⟨none, _, S⟩, rem, _, _ => by
      simp only [tw, tAcc]; by_cases hS : (S tm.k₁).map outA = [true] <;>
        simp [hS, pow_nonneg hD, mul_nonneg (Nat.cast_nonneg rem) (pow_nonneg hD rem)]
  | 0, ⟨some _, _, _⟩, rem, _, _ => by
      simp only [tw, tAcc, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, abs_zero]
      exact ⟨⟨le_rfl, pow_nonneg hD rem⟩, mul_nonneg (Nat.cast_nonneg rem) (pow_nonneg hD rem)⟩
  | clk + 1, ⟨some l, v, S⟩, rem, hrem, hB => by
      let rec hstmt : ∀ (s : OracleTM2.Stmt tm.Γ tm.Λ tm.σ tm.kq) (v : tm.σ)
          (S : ∀ k, List (tm.Γ k)) (rem : ℕ), clk * qMax tm + qDep s ≤ rem →
          (∀ k, (S k).length + s.pushBound + clk * tm.stepPushBound ≤ B) →
          (0 ≤ twS tm D H (tw tm outA D H clk) s v S rem ∧
            twS tm D H (tw tm outA D H clk) s v S rem ≤ D ^ rem) ∧
          (2 : ℤ) ^ e * |twS tm D H (tw tm outA D H clk) s v S rem -
            D ^ rem * (if tAcc O tm outA clk (OracleTM2.stepAux O tm.queryAlpha s v S)
              then 1 else 0)| ≤ (rem : ℤ) * D ^ rem
        | .push k _ q, v, S, rem, hr, hS => by
            simp only [twS, OracleTM2.stepAux_push]
            exact hstmt q v _ rem hr fun j ↦ by
              have hj := hS j; simp only [OracleTM2.Stmt.pushBound_push] at hj
              by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*] <;> omega
        | .peek _ _ q, _, _, _, hr, hS => by
            simpa only [twS, OracleTM2.stepAux_peek] using hstmt q _ _ _ hr fun j ↦ by
              simpa using hS j
        | .load _ q, _, _, _, hr, hS => by
            simpa only [twS, OracleTM2.stepAux_load] using hstmt q _ _ _ hr fun j ↦ by
              simpa using hS j
        | .pop k _ q, v, S, rem, hr, hS => by
            simp only [twS, OracleTM2.stepAux_pop]
            exact hstmt q _ _ rem hr fun j ↦ by
              have hj := hS j; simp only [OracleTM2.Stmt.pushBound_pop] at hj
              by_cases hjk : j = k <;>
                [(subst hjk; simp only [Function.update_self, List.length_tail]; omega);
                 simp [hjk, hj]]
        | .branch condf q₁ q₂, v, S, rem, hr, hS => by
            simp only [qDep] at hr; cases hc : condf v
            · simpa only [twS, OracleTM2.stepAux_branch, hc, Bool.cond_false] using hstmt q₂ v S rem
                (by omega) fun j ↦ by have := hS j; simp at this; omega
            · simpa only [twS, OracleTM2.stepAux_branch, hc, Bool.cond_true] using hstmt q₁ v S rem
                (by omega) fun j ↦ by have := hS j; simp at this; omega
        | .goto g, v, S, rem, hr, hS => by
            simpa only [twS, OracleTM2.stepAux_goto] using tw_err O tm outA D H e B hD hH clk
              ⟨some (g v), v, S⟩ rem (by simp [qDep] at hr; omega) fun j ↦ by simpa using hS j
        | .halt, v, S, rem, hr, hS => by
            simpa only [twS, OracleTM2.stepAux_halt] using tw_err O tm outA D H e B hD hH clk
              ⟨none, v, S⟩ rem (by simp [qDep] at hr; omega) fun j ↦ by simpa using hS j
        | .query f q, v, S, rem, hr, hS => by
            simp only [qDep] at hr; obtain ⟨rem', rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
            have hS' (k) : (S k).length + q.pushBound + clk * tm.stepPushBound ≤ B := by
              simpa using hS k
            obtain ⟨⟨hT0, hT1⟩, hTerr⟩ := hstmt q (f v true) S rem' (by omega) hS'
            obtain ⟨⟨hF0, hF1⟩, hFerr⟩ := hstmt q (f v false) S rem' (by omega) hS'
            set qw := (S tm.kq).map tm.queryAlpha
            obtain ⟨⟨hH0, hH1⟩, hHt, hHf⟩ := hH qw (by have := hS tm.kq; simp [qw]; omega)
            have hwf0 : 0 ≤ D - H qw := sub_nonneg.mpr hH1
            have hwf1 : D - H qw ≤ D := sub_le_self D hH0
            simp only [twS, OracleTM2.stepAux_query]
            refine ⟨⟨add_nonneg (mul_nonneg hH0 hT0) (mul_nonneg hwf0 hF0), ?_⟩, ?_⟩
            · have := add_le_add (mul_le_mul_of_nonneg_left hT1 hH0)
                (mul_le_mul_of_nonneg_left hF1 hwf0)
              rw [pow_succ]; nlinarith
            · cases hO : O qw
              · rw [add_comm]; exact brErr hD hwf0 hwf1 hH0 (by ring) (hHf hO) hT0 hT1 hFerr
              · exact brErr hD hH0 hH1 hwf0 (by ring) (hHt hO) hF0 hF1 hTerr
      have hdm : qDep (tm.m l) ≤ qMax tm := le_sup (f := fun l' ↦ qDep (tm.m l')) (mem_univ l)
      exact hstmt (tm.m l) v S rem (by nlinarith) fun j ↦ by
        have := hB j; have := tm.pushBound_le_stepPushBound l; nlinarith
/-! #### Linear-time `FinTM2` implementing `eRun` -/
section SimUnifiedTM
private inductive AuxK | kIn | kAns | kClk | kCnt deriving DecidableEq
private instance : Fintype AuxK where
  elems := {.kIn, .kAns, .kClk, .kCnt}; complete x := by cases x <;> simp
private abbrev SIn := (Bool ⊕ Bool) ⊕ (Bool ⊕ (Unit ⊕ Unit))
private abbrev SOK (K : Type) := K ⊕ AuxK
private abbrev SK (K : Type) := Option (SOK K)
private abbrev SΓ {K : Type} (Γ : K → Type) : SK K → Type
  | none => Bool | some (.inl k) => Γ k | some (.inr .kIn) => SIn
  | some (.inr .kAns) => Bool | some (.inr .kClk) => Unit | some (.inr .kCnt) => Unit
private abbrev SΛ (Λ : Type) (cK : ℕ) := Λ ⊕ (Fin 4 ⊕ Fin cK)
private abbrev Sσ (σ : Type) := σ × Bool × Bool × Option SIn
private lemma cfgExt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩
private lemma itS {τ : Type*} {f : τ → Option τ} {a b : τ} {c : Option τ} {m : ℕ}
    (hst : f a = some b) (h : ∃ s ≤ m, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some a) = c := let ⟨s, hs, hv⟩ := h
  ⟨s + 1, Nat.succ_le_succ hs, by
    rw [Function.iterate_succ_apply]; change (flip bind f)^[s] (f a) = c; rw [hst, hv]⟩
private lemma itT {τ : Type*} {f : τ → Option τ} {a b : τ} {c : Option τ} {m₁ m₂ : ℕ}
    (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := let ⟨x, hx, u⟩ := h₁; let ⟨y, hy, v⟩ := h₂
  ⟨x + y, Nat.add_le_add hx hy, by rw [Nat.add_comm, Function.iterate_add_apply, u, v]⟩
private def sStk {K : Type} {Γ : K → Type} (SA : ∀ k, List (Γ k))
    (s0 : List SIn) (sA : List Bool) (sC sN : List Unit) (so : List Bool) :
    ∀ k : SK K, List (SΓ Γ k)
  | none => so | some (.inl k) => SA k | some (.inr .kIn) => s0
  | some (.inr .kAns) => sA | some (.inr .kClk) => sC | some (.inr .kCnt) => sN
section SStkUpd
variable {K : Type} [DecidableEq K] {Γ : K → Type} (S : ∀ k, List (Γ k))
  (i : List ((Bool ⊕ Bool) ⊕ (Bool ⊕ (Unit ⊕ Unit)))) (a : List Bool) (c n : List Unit)
  (o : List Bool)
private lemma uA (k : K) (u : List (Γ k)) :
    Function.update (sStk S i a c n o) (some (.inl k)) u =
      sStk (Function.update S k u) i a c n o := funext fun
  | none => by simp [sStk]
  | some (.inl k') => by by_cases hk : k' = k <;> [subst hk; skip] <;> simp [sStk, *]
  | some (.inr j) => by cases j <;> simp [sStk]
private lemma uIn (u) : Function.update (sStk S i a c n o) (some (.inr .kIn)) u =
    sStk S u a c n o := funext fun k ↦ by rcases k with _ | _ | j <;> (try cases j) <;> simp [sStk]
private lemma uAns (u) : Function.update (sStk S i a c n o) (some (.inr .kAns)) u =
    sStk S i u c n o := funext fun k ↦ by rcases k with _ | _ | j <;> (try cases j) <;> simp [sStk]
private lemma uClk (u) : Function.update (sStk S i a c n o) (some (.inr .kClk)) u =
    sStk S i a u n o := funext fun k ↦ by rcases k with _ | _ | j <;> (try cases j) <;> simp [sStk]
private lemma uCnt (u) : Function.update (sStk S i a c n o) (some (.inr .kCnt)) u =
    sStk S i a c u o := funext fun k ↦ by rcases k with _ | _ | j <;> (try cases j) <;> simp [sStk]
private lemma uOut (u) : Function.update (sStk S i a c n o) none u =
    sStk S i a c n u := funext fun k ↦ by rcases k with _ | _ | j <;> (try cases j) <;> simp [sStk]
end SStkUpd
private def lStmt {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} {cK : ℕ} :
    OracleTM2.Stmt Γ Λ σ kq → TM2.Stmt (SΓ Γ) (SΛ Λ cK) (Sσ σ)
  | .push k f q => .push (some (.inl k)) (fun v ↦ f v.1) (lStmt q)
  | .peek k f q => .peek (some (.inl k)) (fun v o ↦ (f v.1 o, v.2)) (lStmt q)
  | .pop k f q => .pop (some (.inl k)) (fun v o ↦ (f v.1 o, v.2)) (lStmt q)
  | .load a q => .load (fun v ↦ (a v.1, v.2)) (lStmt q)
  | .branch c q₁ q₂ => .branch (fun v ↦ c v.1) (lStmt q₁) (lStmt q₂)
  | .goto l => .goto (fun v ↦ .inl (l v.1))
  | .halt => .goto (fun _ ↦ .inr (.inl 1))
  | .query f q => .pop (some (.inr .kAns)) (fun v o ↦ (v.1, o.getD false, v.2.2))
      (.pop (some (.inr .kCnt)) (fun v o ↦ (v.1, v.2.1, o.isSome, v.2.2.2))
        (.branch (fun v ↦ v.2.2.1)
          (.load (fun v ↦ (f v.1 v.2.1, false, false, none)) (lStmt q))
          (.load (fun v ↦ (v.1, v.2.1, false, none)) (.goto (fun _ ↦ .inr (.inl 2))))))
private def sSum (tm : BoolOracleFinTM2) (SA : ∀ k, List (tm.Γ k)) : ℕ := ∑ k : tm.K, (SA k).length
private lemma sSum_push (tm : BoolOracleFinTM2) (SA : ∀ k, List (tm.Γ k)) (k : tm.K) (x : tm.Γ k) :
    sSum tm (Function.update SA k (x :: SA k)) = sSum tm SA + 1 := by
  have h : ∀ j : tm.K, (Function.update SA k (x :: SA k) j).length =
      (SA j).length + if j = k then 1 else 0 := fun j ↦ by
    by_cases hj : j = k <;> [subst hj; skip] <;> simp [*]
  simp only [sSum, h, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
private lemma sSum_pop (tm : BoolOracleFinTM2) (SA : ∀ k, List (tm.Γ k)) (k : tm.K) :
    sSum tm (Function.update SA k (SA k).tail) ≤ sSum tm SA :=
  sum_le_sum fun j _ ↦ by by_cases hj : j = k <;> [subst hj; skip] <;> simp [*]
private def SRel (tm : BoolOracleFinTM2) {cK : ℕ} (clk : List Unit) (sB aB cB : ℕ)
    (res : (Bool × List Bool) ⊕ (tm.Cfg × List Bool × ℕ))
    (cfg : TM2.Cfg (SΓ tm.Γ) (SΛ tm.Λ cK) (Sσ tm.σ)) : Prop :=
  match res with
  | .inl (b, q) => ∃ SA' ans' cnt' v', sSum tm SA' ≤ sB ∧ ans'.length ≤ aB ∧ cnt' ≤ cB ∧
      (SA' tm.kq).map tm.queryAlpha = q ∧ cfg = ⟨some (.inr (.inl 2)), (v', b, false, none),
        sStk SA' [] ans' clk (List.replicate cnt' ()) []⟩
  | .inr (c', ans', cnt') => sSum tm c'.stk ≤ sB ∧ ans'.length ≤ aB ∧ cnt' ≤ cB ∧ ∃ b₁' b₂' o',
      cfg = ⟨match c'.l with | some l' => some (.inl l') | none => some (.inr (.inl 1)),
        (c'.var, b₁', b₂', o'), sStk c'.stk [] ans' clk (List.replicate cnt' ()) []⟩
private lemma SRel.mono {tm : BoolOracleFinTM2} {cK : ℕ} {clk : List Unit}
    {s₁ s₂ a₁ a₂ c₁ c₂ : ℕ} {res cfg} (hs : s₁ ≤ s₂) (ha : a₁ ≤ a₂) (hc : c₁ ≤ c₂)
    (h : SRel tm (cK := cK) clk s₁ a₁ c₁ res cfg) : SRel tm (cK := cK) clk s₂ a₂ c₂ res cfg := by
  cases res with
  | inl _ => rcases h with ⟨SA', a', c', v', h1, h2, h3, h4, h5⟩
             exact ⟨SA', a', c', v', h1.trans hs, h2.trans ha, h3.trans hc, h4, h5⟩
  | inr _ => rcases h with ⟨h1, h2, h3, h4⟩; exact ⟨h1.trans hs, h2.trans ha, h3.trans hc, h4⟩
private lemma stepAux_lStmt (tm : BoolOracleFinTM2) {cK : ℕ}
    (s : OracleTM2.Stmt tm.Γ tm.Λ tm.σ tm.kq) (v : tm.σ) (b₁ b₂ : Bool) (opt : Option SIn)
    (SA : ∀ k, List (tm.Γ k)) (ans : List Bool) (clk : List Unit) (cnt : ℕ) :
    SRel tm (cK := cK) clk (sSum tm SA + s.pushBound) ans.length cnt
      (eStmt tm.queryAlpha s v SA ans cnt)
      (TM2.stepAux (lStmt (cK := cK) s) (v, b₁, b₂, opt)
        (sStk SA [] ans clk (List.replicate cnt ()) [])) := by
  induction s generalizing v b₁ b₂ opt SA ans cnt with
  | push k f q ih =>
    simpa [eStmt, lStmt, TM2.stepAux, sStk, uA, OracleTM2.Stmt.pushBound_push] using
      (ih v b₁ b₂ opt (Function.update SA k (f v :: SA k)) ans cnt).mono
        (by rw [sSum_push]; omega) le_rfl le_rfl
  | peek k f q ih =>
    simpa [eStmt, lStmt, TM2.stepAux, sStk] using ih (f v (SA k).head?) b₁ b₂ opt SA ans cnt
  | pop k f q ih =>
    simpa [eStmt, lStmt, TM2.stepAux, sStk, uA] using
      (ih (f v (SA k).head?) b₁ b₂ opt (Function.update SA k (SA k).tail) ans cnt).mono
        (Nat.add_le_add_right (sSum_pop tm SA k) _) le_rfl le_rfl
  | load a q ih => simpa [eStmt, lStmt, TM2.stepAux] using ih (a v) b₁ b₂ opt SA ans cnt
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [eStmt, lStmt, TM2.stepAux, OracleTM2.Stmt.pushBound_branch]
    cases c v <;> [exact (ih₂ v b₁ b₂ opt SA ans cnt).mono (by omega) le_rfl le_rfl;
      exact (ih₁ v b₁ b₂ opt SA ans cnt).mono (by omega) le_rfl le_rfl]
  | goto _ | halt => exact ⟨Nat.le_add_right _ _, le_rfl, le_rfl, b₁, b₂, opt, rfl⟩
  | query f q ih =>
    cases cnt with
    | zero =>
      exact ⟨SA, ans.tail, 0, v, Nat.le_add_right _ _, by simp, le_rfl, rfl, by
        simp [lStmt, TM2.stepAux, sStk, uAns, uCnt, List.headD_eq_head?_getD]⟩
    | succ cnt' =>
      simpa [eStmt, lStmt, TM2.stepAux, sStk, uAns, uCnt, List.replicate_succ,
        List.headD_eq_head?_getD] using (ih (f v (ans.headD false)) false false none SA ans.tail
          cnt').mono le_rfl (by simp : ans.tail.length ≤ ans.length) (Nat.le_succ cnt')
private noncomputable def sProg (tm : BoolOracleFinTM2) (inA : tm.Γ tm.k₀ ≃ Bool ⊕ Bool)
    (outA : tm.Γ tm.k₁ ≃ Bool) (cK : ℕ) (hcK : 0 < cK) (eK : Fin cK ≃ SOK tm.K) :
    SΛ tm.Λ cK → TM2.Stmt (SΓ tm.Γ) (SΛ tm.Λ cK) (Sσ tm.σ)
  | .inl l => .pop (some (.inr .kClk)) (fun v o ↦ (v.1, v.2.1, o.isSome, v.2.2.2))
      (.branch (fun v ↦ v.2.2.1) (lStmt (tm.m l)) (.load (fun _ ↦ (tm.initialState, false, false,
        none)) (.goto fun _ ↦ .inr (.inr ⟨0, hcK⟩))))
  | .inr (.inl 0) =>
    let g0 : TM2.Stmt (SΓ tm.Γ) (SΛ tm.Λ cK) (Sσ tm.σ) :=
      .load (fun _ ↦ (tm.initialState, false, false, none)) (.goto fun _ ↦ .inr (.inl 0))
    .pop (some (.inr .kIn)) (fun v o ↦ (v.1, false, false, o)) (.branch (fun v ↦ v.2.2.2.isSome)
      (.branch (fun v ↦ match v.2.2.2 with | some (.inl _) => true | _ => false)
        (.push (some (.inl tm.k₀)) (fun v ↦ inA.symm (match v.2.2.2 with
          | some (.inl (.inl b)) => .inr b | some (.inl (.inr b)) => .inl b | _ => .inl false)) g0)
        (.branch (fun v ↦ match v.2.2.2 with | some (.inr (.inl _)) => true | _ => false)
          (.push (some (.inr .kAns)) (fun v ↦ match v.2.2.2 with
            | some (.inr (.inl b)) => b | _ => false) g0)
          (.branch (fun v ↦ match v.2.2.2 with | some (.inr (.inr (.inl _))) => true | _ => false)
            (.push (some (.inr .kClk)) (fun _ ↦ ()) g0)
            (.push (some (.inr .kCnt)) (fun _ ↦ ()) g0))))
      (.load (fun _ ↦ (tm.initialState, false, false, none)) (.goto fun _ ↦ .inl tm.main)))
  | .inr (.inl 1) => .pop (some (.inl tm.k₁)) (fun v o ↦ (v.1, o.map outA == some true, false,
      none)) (.peek (some (.inl tm.k₁)) (fun v o ↦ (tm.initialState, v.2.1 && o.isNone, false,
        none)) (.goto fun _ ↦ .inr (.inr ⟨0, hcK⟩)))
  | .inr (.inl 2) => .pop (some (.inl tm.kq)) (fun v o ↦ (v.1, v.2.1, o.isSome, o.map fun c ↦
      .inr (.inl (tm.queryAlpha c)))) (.branch (fun v ↦ v.2.2.1)
      (.push none (fun v ↦ match v.2.2.2 with | some (.inr (.inl b)) => b | _ => false)
        (.load (fun v ↦ (v.1, v.2.1, false, none)) (.goto fun _ ↦ .inr (.inl 2))))
      (.push none (fun v ↦ v.2.1) (.push none (fun _ ↦ true) (.load (fun _ ↦ (tm.initialState,
        false, true, none)) (.goto fun _ ↦ .inr (.inr ⟨0, hcK⟩))))))
  | .inr (.inl 3) => .branch (fun v ↦ v.2.2.1)
      (.load (fun _ ↦ (tm.initialState, false, false, none)) .halt)
      (.push none (fun v ↦ v.2.1) (.push none (fun _ ↦ false)
        (.load (fun _ ↦ (tm.initialState, false, false, none)) .halt)))
  | .inr (.inr i) =>
    let nx : SΛ tm.Λ cK := if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 3)
    .pop (some (eK i)) (fun v o ↦ (v.1, v.2.1, v.2.2.1, if o.isSome then
        some (.inr (.inr (.inl ()))) else none)) (.branch (fun v ↦ v.2.2.2.isSome)
      (.load (fun v ↦ (tm.initialState, v.2.1, v.2.2.1, none)) (.goto fun _ ↦ .inr (.inr i)))
      (.load (fun v ↦ (tm.initialState, v.2.1, v.2.2.1, none)) (.goto fun _ ↦ nx)))
private theorem poly_eRun (tm : BoolOracleFinTM2) (inA : tm.Γ tm.k₀ ≃ Bool ⊕ Bool)
    (outA : tm.Γ tm.k₁ ≃ Bool) :
    ComputableInPolyTime (encodeProdList (encodeProdList idB idB)
        (encodeProdList idB (encodeProdList unaryUnit unaryUnit))) idB
      (fun p : (List Bool × List Bool) × (List Bool × (ℕ × ℕ)) ↦ eRun tm outA p.2.2.1
        (tm.initList ((p.1.2.reverse.map Sum.inl ++ p.1.1.reverse.map Sum.inr).map inA.invFun))
        p.2.1.reverse p.2.2.2) := by
  set cK := Fintype.card (SOK tm.K); have hcK : 0 < cK := Fintype.card_pos_iff.mpr ⟨.inr .kIn⟩
  set eK : Fin cK ≃ SOK tm.K := (Fintype.equivFin (SOK tm.K)).symm
  set p := sProg tm inA outA cK hcK eK; let v₀ : Sσ tm.σ := (tm.initialState, false, false, none)
  let tm' : FinTM2 :=
    { K := SK tm.K, k₀ := some (.inr .kIn), k₁ := none, Γ := SΓ tm.Γ,
      Λ := SΛ tm.Λ cK, main := .inr (.inl 0), σ := Sσ tm.σ, initialState := v₀, m := p }
  have hst : ∀ l v S c', TM2.stepAux (p l) v S = c' → TM2.step p ⟨some l, v, S⟩ = some c' :=
    fun _ _ _ _ h ↦ congrArg some h
  have hdrain (acc keep : Bool) (SA : ∀ k, List (tm.Γ k)) (s0 sA sC sN so)
      (hso : keep = false → so = []) :
      ∃ s ≤ sSum tm SA + s0.length + sA.length + sC.length + sN.length + cK + 2,
        (flip bind (TM2.step p))^[s] (some ⟨some (.inr (.inr ⟨0, hcK⟩)),
          (tm.initialState, acc, keep, none), sStk SA s0 sA sC sN so⟩) =
        some ⟨none, v₀, sStk (fun _ ↦ []) [] [] [] [] (if keep then so else [false, acc])⟩ := by
    let mkV : Sσ tm.σ := (tm.initialState, acc, keep, none)
    have hone (i : Fin cK) (S : ∀ k, List (SΓ tm.Γ k)) : ∃ s ≤ (S (some (eK i))).length + 1,
        (flip bind (TM2.step p))^[s] (some ⟨some (.inr (.inr i)), mkV, S⟩) =
        some ⟨some (if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 3)),
          mkV, Function.update S (some (eK i)) []⟩ := by
      let rec hlp : ∀ u : List (SΓ tm.Γ (some (eK i))), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step p))^[s]
            (some ⟨some (.inr (.inr i)), mkV, Function.update S (some (eK i)) u⟩) =
          some ⟨some (if h : i.val + 1 < cK then .inr (.inr ⟨i.val + 1, h⟩) else .inr (.inl 3)),
            mkV, Function.update S (some (eK i)) []⟩
        | [] => itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, mkV, Function.update_idem]))
            ⟨0, Nat.zero_le _, rfl⟩
        | _ :: u => by
            rw [List.length_cons, Nat.add_right_comm]
            exact itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, mkV, Function.update_idem]))
              (hlp u)
      simpa [Function.update_eq_self] using hlp (S (some (eK i)))
    let rec hall : ∀ (d k : ℕ), cK - k = d → k ≤ cK → ∀ (S : ∀ j, List (SΓ tm.Γ j)), S none = so →
        (∀ j : Fin cK, j.val < k → S (some (eK j)) = []) →
        ∃ s ≤ (∑ j : Fin cK, (S (some (eK j))).length) + d,
          (flip bind (TM2.step p))^[s]
            (some ⟨some (if h : k < cK then .inr (.inr ⟨k, h⟩) else .inr (.inl 3)), mkV, S⟩) =
          some ⟨some (.inr (.inl 3)), mkV, sStk (fun _ ↦ []) [] [] [] [] so⟩
      | 0, k, hrem, hk, S, hno, hzero => by
          have hkeq : k = cK := by omega
          have hSe : S = sStk (fun _ ↦ []) [] [] [] [] so := funext fun
            | none => hno
            | some a => by
              have ha' : S (some a) = [] := Eq.mp (congrArg (fun x ↦ S (some x) = [])
                (eK.apply_symm_apply a)) (hzero (eK.symm a) (by rw [hkeq]; exact (eK.symm a).isLt))
              rcases a with _ | j <;> [simpa [sStk] using ha'; cases j <;> simpa [sStk] using ha']
          exact ⟨0, Nat.zero_le _, by simp [hkeq, hSe]⟩
      | d + 1, k, hrem, hk, S, hno, hzero => by
          have hklt : k < cK := by omega
          let i : Fin cK := ⟨k, hklt⟩
          have hih := hall d (k + 1) (by omega) (by omega) (Function.update S (some (eK i)) [])
            (by rw [Function.update_of_ne (by simp)]; exact hno) fun j hj ↦ by
              by_cases hji : j = i
              · subst hji; simp
              · rw [Function.update_of_ne (fun h ↦ hji (eK.injective (Option.some.inj h)))]
                exact hzero j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun h ↦ hji (Fin.ext h)))
          have hsq : (S (some (eK i))).length + ∑ j : Fin cK,
              (Function.update S (some (eK i)) [] (some (eK j))).length =
              ∑ j : Fin cK, (S (some (eK j))).length := by
            have htm (j : Fin cK) : (if j = i then (S (some (eK i))).length else 0) +
                (Function.update S (some (eK i)) [] (some (eK j))).length =
                (S (some (eK j))).length := by
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji]
            simpa [sum_add_distrib, sum_ite_eq'] using sum_congr (s₁ := univ) rfl fun j _ ↦ htm j
          rcases itT (hone i S) hih with ⟨s, hs, hev⟩
          exact ⟨s, by omega, by simpa [hklt, i] using hev⟩
    have hsumA : (∑ j : Fin cK, (sStk SA s0 sA sC sN so (some (eK j))).length) =
        sSum tm SA + s0.length + sA.length + sC.length + sN.length := by
      have hu : (univ : Finset AuxK) = {.kIn, .kAns, .kClk, .kCnt} := by ext j; cases j <;> simp
      rw [Equiv.sum_comp eK (fun x ↦ (sStk SA s0 sA sC sN so (some x)).length),
        Fintype.sum_sum_type, hu]; simp [sStk, sSum]; omega
    have hfin : ∃ s ≤ 1, (flip bind (TM2.step p))^[s]
        (some ⟨some (.inr (.inl 3)), mkV, sStk (fun _ ↦ []) [] [] [] [] so⟩) =
        some ⟨none, v₀, sStk (fun _ ↦ []) [] [] [] [] (if keep then so else [false, acc])⟩ := by
      cases keep <;> exact itS (hst _ _ _ _ (by
        simp [p, sProg, TM2.stepAux, mkV, v₀, sStk, uOut, hso])) ⟨0, Nat.zero_le _, rfl⟩
    rcases itT (hall cK 0 (Nat.sub_zero _) (Nat.zero_le _) (sStk SA s0 sA sC sN so) rfl
      fun _ h ↦ absurd h (Nat.not_lt_zero _)) hfin with ⟨s, hs, hev⟩
    exact ⟨s, by omega, by simpa [hcK] using hev⟩
  have hcopyQ (v : tm.σ) (b : Bool) (SA : ∀ k, List (tm.Γ k)) (ans : List Bool) (clk cnt) :
      ∃ s ≤ 2 * sSum tm SA + ans.length + clk.length + cnt.length + cK + 4,
        (flip bind (TM2.step p))^[s]
          (some ⟨some (.inr (.inl 2)), (v, b, false, none), sStk SA [] ans clk cnt []⟩) =
        some ⟨none, v₀, sStk (fun _ ↦ []) [] [] [] []
          (true :: b :: ((SA tm.kq).map tm.queryAlpha).reverse)⟩ := by
    have hql : (SA tm.kq).length ≤ sSum tm SA :=
      single_le_sum (f := fun k : tm.K ↦ (SA k).length) (fun _ _ ↦ Nat.zero_le _) (mem_univ tm.kq)
    let rec hpop : ∀ (u : List (tm.Γ tm.kq)) (out : List Bool), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step p))^[s] (some ⟨some (.inr (.inl 2)), (v, b, false, none),
          sStk (Function.update SA tm.kq u) [] ans clk cnt out⟩) =
        some ⟨some (.inr (.inr ⟨0, hcK⟩)), (tm.initialState, false, true, none),
          sStk (Function.update SA tm.kq []) [] ans clk cnt
            (true :: b :: ((u.map tm.queryAlpha).reverse ++ out))⟩
      | [], out => itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, sStk, uA, uOut,
          Function.update_idem])) ⟨0, Nat.zero_le _, rfl⟩
      | c :: cs, out => by
          rw [List.length_cons, Nat.add_right_comm]
          refine itS (hst _ _ _ _ (by
            simp [p, sProg, TM2.stepAux, sStk, uA, uOut, Function.update_idem]; rfl)) ?_
          simpa [List.map_cons, List.reverse_cons, List.append_assoc] using
            hpop cs (tm.queryAlpha c :: out)
    have h1 := hpop (SA tm.kq) []; rw [Function.update_eq_self, List.append_nil] at h1
    have hsu : sSum tm (Function.update SA tm.kq []) ≤ sSum tm SA :=
      sum_le_sum fun j _ ↦ by by_cases h : j = tm.kq <;> [subst h; skip] <;> simp [*]
    rcases itT h1 (hdrain false true (Function.update SA tm.kq []) [] ans clk cnt
      (true :: b :: ((SA tm.kq).map tm.queryAlpha).reverse) (by simp)) with ⟨s, hs, hev⟩
    simp only [List.length_nil] at hs; exact ⟨s, by omega, by simpa using hev⟩
  have hchk (v : tm.σ) (b₁ b₂ : Bool) (opt : Option SIn) (SA : ∀ k, List (tm.Γ k))
      (ans : List Bool) (clk cnt : List Unit) :
      ∃ s ≤ sSum tm SA + ans.length + clk.length + cnt.length + cK + 3,
        (flip bind (TM2.step p))^[s]
          (some ⟨some (.inr (.inl 1)), (v, b₁, b₂, opt), sStk SA [] ans clk cnt []⟩) =
        some ⟨none, v₀, sStk (fun _ ↦ []) [] [] [] []
          [false, decide ((SA tm.k₁).map outA = [true])]⟩ := by
    have hb : (((SA tm.k₁).head?.map outA == some true) && (SA tm.k₁)[1]?.isNone) =
        decide ((SA tm.k₁).map outA = [true]) := by
      rcases SA tm.k₁ with _ | ⟨c, _ | ⟨d, ds⟩⟩ <;> simp
    have hpop := sSum_pop tm SA tm.k₁
    rcases itS (hst (.inr (.inl 1)) (v, b₁, b₂, opt) (sStk SA [] ans clk cnt []) _
        (by simp [p, sProg, TM2.stepAux, sStk, uA, hb]))
      (hdrain (decide ((SA tm.k₁).map outA = [true])) false
        (Function.update SA tm.k₁ (SA tm.k₁).tail) [] ans clk cnt [] fun _ ↦ rfl) with ⟨s, hs, hev⟩
    exact ⟨s, by simp only [List.length_nil] at hs; omega, by simpa using hev⟩
  let rec hsim : ∀ (clk : ℕ) (l : tm.Λ) (v : tm.σ) (b₁ b₂ : Bool) (opt : Option SIn)
      (SA : ∀ k, List (tm.Γ k)) (ans : List Bool) (cnt : ℕ),
      ∃ s ≤ 2 * (sSum tm SA + clk * tm.stepPushBound) + ans.length + 2 * clk + cnt + cK + 5,
        (flip bind (TM2.step p))^[s] (some ⟨some (.inl l), (v, b₁, b₂, opt),
          sStk SA [] ans (List.replicate clk ()) (List.replicate cnt ()) []⟩) =
        some ⟨none, v₀,
          sStk (fun _ ↦ []) [] [] [] [] (eRun tm outA clk ⟨some l, v, SA⟩ ans cnt)⟩
    | 0, l, v, b₁, b₂, opt, SA, ans, cnt => by
        rcases itS (hst (.inl l) (v, b₁, b₂, opt) (sStk SA [] ans [] (List.replicate cnt ()) []) _
            (by simp [p, sProg, TM2.stepAux, sStk, uClk]))
          (hdrain false false SA [] ans [] (List.replicate cnt ()) [] fun _ ↦ rfl) with ⟨s, hs, hev⟩
        simp only [List.length_nil, List.length_replicate] at hs
        exact ⟨s, by omega, by simpa [eRun] using hev⟩
    | clk + 1, l, v, b₁, b₂, opt, SA, ans, cnt => by
        have hpb := tm.pushBound_le_stepPushBound l
        have haux := stepAux_lStmt tm (cK := cK) (tm.m l) v b₁ true opt SA ans
          (List.replicate clk ()) cnt
        have hsb := hst (.inl l) (v, b₁, b₂, opt)
          (sStk SA [] ans (List.replicate (clk + 1) ()) (List.replicate cnt ()) []) _ (by
            simp [p, sProg, TM2.stepAux, sStk, uClk, List.replicate_succ]; rfl)
        simp only [eRun]; cases hres : eStmt tm.queryAlpha (tm.m l) v SA ans cnt with
        | inl bq =>
          rcases bq with ⟨b, q⟩; rw [hres] at haux
          rcases haux with ⟨SA', ans', cnt', v', hsum', hans', hcnt', hqeq, hstep'⟩
          rcases itS (hsb.trans (congrArg some hstep')) (hcopyQ v' b SA' ans'
            (List.replicate clk ()) (List.replicate cnt' ())) with ⟨s, hs, hev⟩
          simp only [List.length_replicate] at hs; exact ⟨s, by nlinarith, by rwa [hqeq] at hev⟩
        | inr r =>
          rcases r with ⟨⟨l', v', SA'⟩, ans', cnt'⟩; rw [hres] at haux
          rcases haux with ⟨hsum', hans', hcnt', b₁', b₂', o', hstep'⟩
          have hst' := hsb.trans (congrArg some hstep')
          cases l' with
          | none =>
            rcases itS hst' (hchk v' b₁' b₂' o' SA' ans' (List.replicate clk ())
              (List.replicate cnt' ())) with ⟨s, hs, hev⟩
            simp only [List.length_replicate] at hs
            exact ⟨s, by nlinarith, by simpa [eRun] using hev⟩
          | some l' =>
            rcases itS hst' (hsim clk l' v' b₁' b₂' o' SA' ans' cnt') with ⟨s, hs, hev⟩
            exact ⟨s, by nlinarith, hev⟩
  have hrep : ∀ n (r : List Unit), List.replicate n () ++ () :: r = () :: (List.replicate n () ++ r)
      := fun n r ↦ by induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
  let decIn : SIn → Option (Bool ⊕ Bool) := fun
    | .inl (.inl b) => some (.inr b) | .inl (.inr b) => some (.inl b) | _ => none
  let decA : SIn → Option Bool := fun | .inr (.inl b) => some b | _ => none
  let isClk : SIn → Bool := fun | .inr (.inr (.inl ())) => true | _ => false
  let isCnt : SIn → Bool := fun | .inr (.inr (.inr ())) => true | _ => false
  let rec hunp : ∀ (u : List SIn) (acc : List (tm.Γ tm.k₀)) (rA : List Bool) (r4 r5 : List Unit),
      ∃ s ≤ u.length + 1, (flip bind (TM2.step p))^[s]
          (some ⟨some (.inr (.inl 0)), v₀,
            sStk (Function.update (fun k ↦ []) tm.k₀ acc) u rA r4 r5 []⟩) =
        some ⟨some (.inl tm.main), v₀, sStk (Function.update (fun k ↦ []) tm.k₀
          (((u.filterMap decIn).map inA.symm).reverse ++ acc)) []
          ((u.filterMap decA).reverse ++ rA) (List.replicate (u.countP isClk) () ++ r4)
          (List.replicate (u.countP isCnt) () ++ r5) []⟩
    | [], acc, rA, r4, r5 => itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, sStk, uIn, v₀]))
        ⟨0, Nat.zero_le _, rfl⟩
    | x :: xs, acc, rA, r4, r5 => by
        rw [List.length_cons, Nat.add_right_comm]; rcases x with (b | b) | (b | (⟨⟩ | ⟨⟩))
        · exact itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, sStk, uIn, uA,
            Function.update_idem, v₀]; rfl)) (by simpa [decIn, decA, isClk, isCnt,
            List.reverse_cons, List.append_assoc] using hunp xs (inA.symm (.inr b) :: acc) rA r4 r5)
        · exact itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, sStk, uIn, uA,
            Function.update_idem, v₀]; rfl)) (by simpa [decIn, decA, isClk, isCnt,
            List.reverse_cons, List.append_assoc] using hunp xs (inA.symm (.inl b) :: acc) rA r4 r5)
        · exact itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, sStk, uIn, uAns, v₀]; rfl))
            (by simpa [decIn, decA, isClk, isCnt, List.reverse_cons, List.append_assoc] using
              hunp xs acc (b :: rA) r4 r5)
        · exact itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, sStk, uIn, uClk, v₀]; rfl))
            (by simpa [decIn, decA, isClk, isCnt, List.replicate_succ, hrep] using
              hunp xs acc rA (() :: r4) r5)
        · exact itS (hst _ _ _ _ (by simp [p, sProg, TM2.stepAux, sStk, uIn, uCnt, v₀]; rfl))
            (by simpa [decIn, decA, isClk, isCnt, List.replicate_succ, hrep] using
              hunp xs acc rA r4 (() :: r5))
  let poly : Polynomial ℕ :=
    Polynomial.C (2 * tm.stepPushBound + 5) * Polynomial.X + Polynomial.C (cK + 8)
  refine computableInPolyTime_iff.mpr ⟨{
    tm := tm', inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _, time := poly
    outputsFun := fun ⟨⟨wR, aR⟩, ⟨ansR, ⟨clk, cnt⟩⟩⟩ ↦ by
      let L0 : List SIn := encodeProdList (encodeProdList idB idB)
        (encodeProdList idB (encodeProdList unaryUnit unaryUnit)) ((wR, aR), (ansR, (clk, cnt)))
      have hfm0 : L0.filterMap decIn = wR.map Sum.inr ++ aR.map Sum.inl := by
        simp [L0, decIn, Function.comp_def]
      have hfmA : L0.filterMap decA = ansR := by simp [L0, decA, Function.comp_def]
      have hc4 : L0.countP isClk = clk := by
        simp [L0, isClk, unaryUnit_def, Function.comp_def, List.countP_replicate]
      have hc5 : L0.countP isCnt = cnt := by
        simp [L0, isCnt, unaryUnit_def, Function.comp_def, List.countP_replicate]
      have hL0 : L0.length = wR.length + aR.length + ansR.length + clk + cnt := by
        simp [L0, unaryUnit_def]; omega
      let inW := aR.reverse.map Sum.inl ++ wR.reverse.map Sum.inr
      have hrevIn : ((wR.map Sum.inr ++ aR.map Sum.inl).map inA.symm).reverse = inW.map inA.invFun
        := by simp [inW, List.map_reverse, Equiv.invFun_as_coe]
      have hSA : Function.update (fun k : tm.K ↦ ([] : List (tm.Γ k))) tm.k₀ (inW.map inA.invFun) =
          (tm.initList (inW.map inA.invFun)).stk := funext fun k ↦ by
        simp only [BoolOracleFinTM2.initList_def]
        by_cases hk : k = tm.k₀ <;> [subst hk; skip] <;> simp [*]
      have h1 := hunp L0 [] [] [] []
      rw [Function.update_eq_self, hfm0, hfmA, hc4, hc5, hrevIn, List.append_nil, List.append_nil,
        List.append_nil, List.append_nil, hSA] at h1
      have hsi : sSum tm (tm.initList (inW.map inA.invFun)).stk = wR.length + aR.length := by
        rw [← hSA]
        have hsp (k : tm.K) : (Function.update (fun k : tm.K ↦ ([] : List (tm.Γ k))) tm.k₀
            (inW.map inA.invFun) k).length = if k = tm.k₀ then wR.length + aR.length else 0 := by
          by_cases hk : k = tm.k₀ <;> [subst hk; skip] <;> simp [inW, *]; omega
        simp only [sSum, hsp, sum_ite_eq', mem_univ, ↓reduceIte]
      have hall := itT h1 (hsim clk tm.main tm.initialState false false none
        (tm.initList (inW.map inA.invFun)).stk ansR.reverse cnt)
      have hiE : initList tm' (L0.map (Equiv.refl _).invFun) =
          ⟨some (.inr (.inl 0)), v₀, sStk (fun _ ↦ []) L0 [] [] [] []⟩ := cfgExt rfl rfl fun k ↦ by
        rcases k with _ | _ | j <;> (try cases j) <;> simp [initList, tm', sStk]
      have hhE : haltList tm' ((eRun tm outA clk (tm.initList (inW.map inA.invFun))
          ansR.reverse cnt).map (Equiv.refl _).invFun) = ⟨none, v₀, sStk (fun _ ↦ []) [] [] [] []
            (eRun tm outA clk (tm.initList (inW.map inA.invFun)) ansR.reverse cnt)⟩ :=
        cfgExt rfl rfl fun k ↦ by
          rcases k with _ | _ | j <;> (try cases j) <;> simp [haltList, tm', sStk]
      refine ⟨⟨Classical.choose hall, by
        change (flip bind (TM2.step p))^[Classical.choose hall] (some (initList tm' _)) =
          some (haltList tm' _)
        dsimp only [id_eq]; rw [hiE, hhE]; exact (Classical.choose_spec hall).2⟩, ?_⟩
      have hs := (Classical.choose_spec hall).1; have hrevA := List.length_reverse (as := ansR)
      have hclk : clk * tm.stepPushBound ≤ L0.length * tm.stepPushBound :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      change Classical.choose hall ≤ (2 * tm.stepPushBound + 5) * L0.length + (cK + 8)
      have : (2 * tm.stepPushBound + 5) * L0.length =
          2 * (L0.length * tm.stepPushBound) + 5 * L0.length := by ring
      omega }⟩
end SimUnifiedTM
private lemma pos_gap_iff {S C B E : ℤ} (hE : 0 < E) (herr : 16 * |S - C * E| ≤ E) :
    0 < 4 * S - (2 * B + 1) * E ↔ B < 2 * C := by
  have h1 := le_abs_self (S - C * E); have h2 := neg_le_abs (S - C * E)
  refine ⟨fun _ ↦ by_contra fun hn ↦ ?_, fun _ ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_right (show 2 * C ≤ B by omega) hE.le; nlinarith
  · have := mul_le_mul_of_nonneg_right (show B + 1 ≤ 2 * C by omega) hE.le; nlinarith
private lemma sum_err {r Q : ℕ} {E : ℤ} (hE : 0 ≤ E) (f : (Fin r → Bool) → ℤ)
    (v : (Fin r → Bool) → Bool)
    (h : ∀ w, (2 : ℤ) ^ (r + Q + 4) * |f w - E * (if v w then 1 else 0)| ≤ (Q : ℤ) * E) :
    16 * |(∑ w : Fin r → Bool, f w) - (∑ w : Fin r → Bool, if v w then (1 : ℤ) else 0) * E| ≤ E
    := by
  have hQl : (Q : ℤ) ≤ (2 : ℤ) ^ Q := by exact_mod_cast (Nat.lt_two_pow_self (n := Q)).le
  have htr : |(∑ w : Fin r → Bool, f w) - (∑ w : Fin r → Bool, if v w then (1 : ℤ) else 0) * E| ≤
      ∑ w : Fin r → Bool, |f w - E * (if v w then 1 else 0)| := by
    rw [sum_mul, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ by rw [mul_comm])
  refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < (2 : ℤ) ^ (r + Q) by positivity)
  calc (2 : ℤ) ^ (r + Q) * (16 * |(∑ w, f w) - (∑ w, if v w then (1 : ℤ) else 0) * E|)
      = (2 : ℤ) ^ (r + Q + 4) * |(∑ w, f w) - (∑ w, if v w then (1 : ℤ) else 0) * E| := by
          rw [pow_add]; norm_num; ring
    _ ≤ ∑ w : Fin r → Bool, (2 : ℤ) ^ (r + Q + 4) * |f w - E * (if v w then 1 else 0)| := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left htr (by positivity)
    _ ≤ ∑ _w : Fin r → Bool, (Q : ℤ) * E := sum_le_sum fun w _ ↦ h w
    _ = (2 : ℤ) ^ r * ((Q : ℤ) * E) := by simp [sum_const, Fintype.card_pi, Fintype.card_bool]
    _ ≤ (2 : ℤ) ^ r * ((2 : ℤ) ^ Q * E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQl hE) (by positivity)
    _ = (2 : ℤ) ^ (r + Q) * E := by rw [pow_add]; ring
/-- Every `PP` language belongs to `PPWithOracle A enc` for any oracle `A`. -/
theorem PP_subset_PPWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PP enc ⊆ PPWithOracle A enc := by
  intro L hL; obtain ⟨g, hgGap, hLg⟩ := inPP_iff_exists_inGapP_pos.mp hL
  obtain ⟨f₁, f₂, hf₁, hf₂, hg⟩ := inExactGapP_iff.mp hgGap
  obtain ⟨q₁, V₁, hV₁, hf₁_eq⟩ := inSharpP_iff_fin.mp hf₁
  obtain ⟨q₂, V₂, hV₂, hf₂_eq⟩ := inSharpP_iff_fin.mp hf₂
  let encP := encodeProdList enc idB; have hfst := computableInPolyTime_fst enc idB
  have hsnd := computableInPolyTime_snd enc idB
  have htl := hsnd.comp computableInPolyTime_list_tail
  have hok (qk : Polynomial ℕ) (Vk : α × List Bool → Bool)
      (hVk : ComputableInPolyTime encP encodeBool Vk) :
      ComputableInPolyTime encP encodeBool (fun x ↦
        decide ((x.2.tail.drop (qk.eval (enc x.1).length)).countP id = 0) &&
          Vk (x.1, x.2.tail.take (qk.eval (enc x.1).length))) :=
    let hqk := hfst.comp (computableInPolyTime_evalPoly_unary enc qk)
    (polyTime_eq (pCntT (polyTime_list_drop htl hqk))
      (computableInPolyTime_const encP unaryUnit 0)).and ((hfst.prodMk (pTake htl hqk)).comp hVk)
  let V : α × List Bool → Bool := fun x ↦
    if x.2.headD false then decide ((x.2.tail.drop (q₁.eval (enc x.1).length)).countP id = 0) &&
      V₁ (x.1, x.2.tail.take (q₁.eval (enc x.1).length))
    else !(decide ((x.2.tail.drop (q₂.eval (enc x.1).length)).countP id = 0) &&
      V₂ (x.1, x.2.tail.take (q₂.eval (enc x.1).length)))
  refine ⟨q₁ + q₂ + 1, V, ((hsnd.comp computableInPolyTime_list_headD).ite (hok q₁ V₁ hV₁)
    (hok q₂ V₂ hV₂).not).toOracle (setOracle A), fun a ↦ ?_⟩
  set m₁ := q₁.eval (enc a).length; set m₂ := q₂.eval (enc a).length
  have hpad (k : ℕ) (hk : k ≤ m₁ + m₂) (Vf : α × List Bool → Bool) :
      (univ.filter fun u : Fin (m₁ + m₂) → Bool ↦
        (decide (((List.ofFn u).drop k).countP id = 0) && Vf (a, (List.ofFn u).take k)) = true).card
        = (univ.filter fun w : Fin k → Bool ↦ Vf (a, List.ofFn w) = true).card := by
    let emb (w : Fin k → Bool) : Fin (m₁ + m₂) → Bool :=
      fun i ↦ if hi : i.val < k then w ⟨i.val, hi⟩ else false
    have htk (w : Fin k → Bool) : (List.ofFn (emb w)).take k = List.ofFn w := List.ext_getElem
      (by simp [hk]) fun i _ hi₂ ↦ by simp only [List.length_ofFn] at hi₂; simp [emb, hi₂]
    symm; refine card_bij (fun w _ ↦ emb w) (fun w hw ↦ by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have hd0 : ((List.ofFn (emb w)).drop k).countP id = 0 :=
        (drop_cnt_zero_iff (emb w)).mpr fun i hi ↦ by simp [emb, Nat.not_lt_of_le hi]
      simp [hd0, htk w, hw]) (fun _ _ _ _ h ↦ funext fun i ↦ by
      simpa [emb, i.isLt] using congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) fun u hu ↦ by
      simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq] at hu
      let w : Fin k → Bool := fun i ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
      have heq : emb w = u := funext fun i ↦ by
        dsimp only [emb, w]; split_ifs with hi
        · rfl
        · exact ((drop_cnt_zero_iff u).mp hu.1 i (Nat.le_of_not_lt hi)).symm
      rw [← heq, htk w] at hu; exact ⟨w, by simp [hu.2], heq⟩
  have hpe : (q₁ + q₂ + 1).eval (enc a).length = (m₁ + m₂) + 1 := by simp [m₁, m₂]
  have hf2 := hpad m₂ (Nat.le_add_left _ _) V₂; rw [← hf₂_eq a] at hf2
  have hcu : (univ : Finset (Fin (m₁ + m₂) → Bool)).card = 2 ^ (m₁ + m₂) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hf2_le : f₂ a ≤ 2 ^ (m₁ + m₂) := hcu ▸ hf2 ▸ card_le_univ _
  have hcs : (univ.filter fun w : Fin ((q₁ + q₂ + 1).eval (enc a).length) → Bool ↦
      V (a, List.ofFn w) = true).card = f₁ a + (2 ^ (m₁ + m₂) - f₂ a) := by
    rw [show (univ.filter fun w : Fin ((q₁ + q₂ + 1).eval (enc a).length) → Bool ↦
        V (a, List.ofFn w) = true).card = (univ.filter fun w : Fin ((m₁ + m₂) + 1) → Bool ↦
        V (a, List.ofFn w) = true).card by
      generalize (q₁ + q₂ + 1).eval (enc a).length = n at hpe ⊢; subst hpe; rfl,
      card_filter, (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin ((m₁ + m₂) + 1) ↦ Bool)
      (fun pr ↦ if V (a, pr.1 :: List.ofFn pr.2) = true then 1 else 0)
      (fun w ↦ if V (a, List.ofFn w) = true then 1 else 0)
      fun pr ↦ by simp [List.ofFn_succ]).symm, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only; rw [← card_filter, ← card_filter]
    have ht := hpad m₁ (Nat.le_add_right _ _) V₁; rw [← hf₁_eq a] at ht
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin (m₁ + m₂) → Bool)))
      (fun u ↦ (decide (((List.ofFn u).drop m₂).countP id = 0) &&
        V₂ (a, (List.ofFn u).take m₂)) = true)
    rw [show (univ.filter fun u : Fin (m₁ + m₂) → Bool ↦ V (a, true :: List.ofFn u) = true) =
        univ.filter fun u : Fin (m₁ + m₂) → Bool ↦ (decide (((List.ofFn u).drop m₁).countP id = 0)
          && V₁ (a, (List.ofFn u).take m₁)) = true by ext u; simp [V, m₁], ht,
      show (univ.filter fun u : Fin (m₁ + m₂) → Bool ↦ V (a, false :: List.ofFn u) = true) =
        univ.filter fun u : Fin (m₁ + m₂) → Bool ↦ ¬ ((decide (((List.ofFn u).drop m₂).countP id
          = 0) && V₂ (a, (List.ofFn u).take m₂)) = true) by
        ext u; simp only [mem_filter, mem_univ, true_and, V, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff, m₂]; rfl]; omega
  rw [hLg a, hg a, hcs, hpe, pow_succ]; omega
/-- **`APP` is low for `PP` (Li 1993; Fenner 2003)**: `A ∈ APP encBits → PP^A = PP`. -/
theorem PPWithOracle_eq_PP_of_mem_APP {α : Type} {A : Set (List Bool)}
    (hA : A ∈ APP encBits) (enc : α ↪ List Bool) : PPWithOracle A enc = PP enc := by
  classical
  refine Set.Subset.antisymm ?_ (PP_subset_PPWithOracle A enc)
  rintro L ⟨p, V, hVo, hL⟩; obtain ⟨M⟩ := oracleComputableInPolyTime_iff.mp hVo
  let r (a : α) : ℕ := p.eval (enc a).length
  let T_p : Polynomial ℕ := M.time.comp (Polynomial.X + p)
  let Q_p : Polynomial ℕ := Polynomial.C (qMax M.tm) * T_p
  let L_p : Polynomial ℕ := (Polynomial.X + p) + Polynomial.C M.tm.stepPushBound * T_p
  let T (a : α) : ℕ := T_p.eval (enc a).length; let Q (a : α) : ℕ := Q_p.eval (enc a).length
  let B (a : α) : ℕ := L_p.eval (enc a).length; let e (a : α) : ℕ := r a + Q a + 4
  have hTo := HasCslibEncoding.to_cslib (ea := unaryUnit) (enc := encUnary)
  obtain ⟨D, hD, H, hH, hDp, hW⟩ := exists_APP_queryWeights hA
    ((computableInPolyTime_evalPoly_unary enc L_p).comp hTo)
    (((computableInPolyTime_evalPoly_unary enc (p + Q_p + Polynomial.C 4)).of_eq (g := e)
      fun a ↦ by simp [e, r, Q]).comp hTo)
  let zP : Polynomial ℕ := p + Q_p; let eZ := encodeProdList enc idB
  let eZJ := encodeProdList eZ unaryUnit
  have hfZ := computableInPolyTime_fst enc idB; have hsZ := computableInPolyTime_snd enc idB
  have hrZ := hfZ.comp (computableInPolyTime_evalPoly_unary enc p)
  have hQZ := hfZ.comp (computableInPolyTime_evalPoly_unary enc Q_p)
  have haZ := polyTime_list_drop hsZ hrZ; have hfJ := computableInPolyTime_fst eZ unaryUnit
  have hsJ := computableInPolyTime_snd eZ unaryUnit
  let runAt : (α × List Bool) × ℕ → List Bool := fun q ↦ eRun M.tm M.outputAlphabet (T q.1.1)
    (M.tm.initList ((encodeProdList enc id (q.1.1, q.1.2.take (r q.1.1))).map
      M.inputAlphabet.invFun)) (q.1.2.drop (r q.1.1)) q.2
  have hrunAt : ComputableInPolyTime eZJ idB runAt := by
    have haR : ComputableInPolyTime eZJ idB (fun q ↦ (enc q.1.1).reverse) :=
      (computableInPolyTime_of_encode_eq (ec := idB) (g := fun q : (α × List Bool) × ℕ ↦ enc q.1.1)
        (hfJ.comp hfZ) fun _ ↦ rfl).comp computableInPolyTime_list_reverse
    exact ((((hfJ.comp (pTake hsZ hrZ)).comp computableInPolyTime_list_reverse).prodMk haR |>.prodMk
      (((hfJ.comp haZ).comp computableInPolyTime_list_reverse).prodMk
        ((hfJ.comp (hfZ.comp (computableInPolyTime_evalPoly_unary enc T_p))).prodMk hsJ))).comp
      (poly_eRun M.tm M.inputAlphabet M.outputAlphabet)).of_eq fun q ↦ by
        simp only [runAt, T, r, Function.comp_apply, List.reverse_reverse, encodeProdList_apply,
          id_eq]
  have hacc := polyTime_list_getD (((computableInPolyTime_id eZ).prodMk hQZ).comp hrunAt)
    (computableInPolyTime_const eZ unaryUnit 1)
  have hDJ : InExactGapP eZJ (fun q ↦ D q.1.1) := InExactGapP.comp (hfJ.comp hfZ) hD
  have hHJ : InExactGapP eZJ (fun q ↦ H (q.1.1, ((runAt q).drop 2).reverse)) := InExactGapP.comp
    (((hfJ.comp hfZ).prodMk ((polyTime_list_drop hrunAt (computableInPolyTime_const eZJ unaryUnit
      2)).comp computableInPolyTime_list_reverse)).comp
      (HasCslibEncoding.to_cslib (ea := encodeProdList enc idB) (enc := encPair enc encBits))) hH
  have hfJ' : InExactGapP eZJ (fun q ↦ stFac (D q.1.1) (fun u ↦ H (q.1.1, u)) (runAt q)
      ((q.1.2.drop (r q.1.1)).getD q.2 false)) :=
    gIte (polyTime_list_getD hrunAt (computableInPolyTime_const eZJ unaryUnit 0))
      (gIte (polyTime_list_getD hrunAt (computableInPolyTime_const eZJ unaryUnit 1)) hHJ
        (hDJ.sub hHJ))
      (gIte (polyTime_list_getD (hfJ.comp haZ) hsJ) (InExactGapP.const eZJ 0) hDJ)
  let S (a : α) : ℤ := ∑ z : Fin (zP.eval (enc a).length) → Bool,
    (if (runAt ((a, List.ofFn z), Q a)).getD 1 false then (1 : ℤ) else 0) * ∏ j ∈ range (Q a),
      stFac (D a) (fun u ↦ H (a, u)) (runAt ((a, List.ofFn z), j))
        (((List.ofFn z).drop (r a)).getD j false)
  have haccZ : InExactGapP eZ (fun x ↦ if (runAt (x, Q x.1)).getD 1 false then (1 : ℤ) else 0) :=
    (inSharpP_indicator hacc).inGapP.of_eq fun x ↦ by
      change ((if (runAt (x, Q x.1)).getD 1 false then 1 else 0 : ℕ) : ℤ) = _
      cases (runAt (x, Q x.1)).getD 1 false <;> simp
  have hS : InExactGapP enc S := (InExactGapP.mul haccZ (gProd hQZ hfJ')).sum_bits zP
  let E (a : α) : ℤ := D a ^ Q a
  have hE : InExactGapP enc E := gPow hD (computableInPolyTime_evalPoly_unary enc Q_p)
  refine inPP_iff_exists_inGapP_pos.mpr ⟨fun a ↦ 4 * S a - (2 * (2 : ℤ) ^ r a + 1) * E a,
    InExactGapP.sub (InExactGapP.mul (InExactGapP.const enc 4) hS) (InExactGapP.mul
      (InExactGapP.add (InExactGapP.mul (InExactGapP.const enc 2) (gTwoPow enc p))
        (InExactGapP.const enc 1)) hE), fun a ↦ ?_⟩
  have hEp : 0 < E a := pow_pos (hDp a) (Q a)
  let F (w : Fin (r a) → Bool) : ℤ := tw M.tm M.outputAlphabet (D a) (fun u ↦ H (a, u)) (T a)
    (M.tm.initList ((encodeProdList enc id (a, List.ofFn w)).map M.inputAlphabet.invFun)) (Q a)
  have hQge : T a * qMax M.tm ≤ Q a := by simp [Q, Q_p, T, mul_comm]
  have hSeq : S a = ∑ w : Fin (r a) → Bool, F w := by
    have hzl : zP.eval (enc a).length = r a + Q a := by simp [zP, r, Q]
    let eSp : (Fin (r a) → Bool) × (Fin (Q a) → Bool) ≃ (Fin (zP.eval (enc a).length) → Bool) :=
      { toFun := fun ⟨w, ans⟩ i ↦
          if hi : i.val < r a then w ⟨i.val, hi⟩ else ans ⟨i.val - r a, by omega⟩
        invFun := fun z ↦ (fun i ↦ z ⟨i.val, by omega⟩, fun j ↦ z ⟨r a + j.val, by omega⟩)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
          (funext fun j ↦ by simp [show ¬ r a + j.val < r a by omega])
        right_inv := fun z ↦ funext fun i ↦ by
          by_cases hi : i.val < r a <;>
            [simp [hi]; simp [hi, show r a + (i.val - r a) = i.val by omega]] }
    dsimp only [S]; rw [← Fintype.sum_equiv eSp _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ ↦ ?_; dsimp only [F]
    rw [tw_eq_sum M.tm M.outputAlphabet (D a) (fun u ↦ H (a, u)) (T a) _ (Q a) hQge]
    refine sum_congr rfl fun ans _ ↦ ?_
    have htk : (List.ofFn (eSp (w, ans))).take (r a) = List.ofFn w := List.ext_getElem
      (by simp [hzl]) fun i _ hi₂ ↦ by simp only [List.length_ofFn] at hi₂; simp [eSp, hi₂]
    have hdr : (List.ofFn (eSp (w, ans))).drop (r a) = List.ofFn ans := List.ext_getElem
      (by simp [hzl]) fun i _ hi₂ ↦ by
        simp only [List.length_ofFn] at hi₂; simp [eSp, show ¬ r a + i < r a by omega]
    have hrE (cnt : ℕ) : runAt ((a, List.ofFn (eSp (w, ans))), cnt) = eRun M.tm M.outputAlphabet
        (T a) (M.tm.initList ((encodeProdList enc id (a, List.ofFn w)).map M.inputAlphabet.invFun))
        (List.ofFn ans) cnt := by simp only [runAt, htk, hdr]
    rw [hrE (Q a), ← Fin.prod_univ_eq_prod_range _ (Q a)]; congr 1
    exact prod_congr rfl fun j _ ↦ by rw [hrE j.val, hdr]; simp [List.getD_eq_getElem?_getD]
  have hbat := sum_err hEp.le F (fun w ↦ V (a, List.ofFn w)) fun w ↦ by
    have hBi (k) : ((M.tm.initList ((encodeProdList enc id (a, List.ofFn w)).map
        M.inputAlphabet.invFun)).stk k).length + T a * M.tm.stepPushBound ≤ B a := by
      have hlc (k : M.tm.K) (h : k = M.tm.k₀) :
          (h ▸ ((encodeProdList enc id (a, List.ofFn w)).map M.inputAlphabet.invFun) :
            List (M.tm.Γ k)).length = (enc a).length + r a := by subst h; simp
      simp only [BoolOracleFinTM2.initList_def, B, L_p, T, r, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      split_ifs with hk <;> [rw [hlc k hk]; simp] <;> nlinarith
    have hHw (q : List Bool) (hq : q.length ≤ B a) : (0 ≤ H (a, q) ∧ H (a, q) ≤ D a) ∧
        (setOracle A q = true → (2 : ℤ) ^ e a * (D a - H (a, q)) ≤ D a) ∧
        (setOracle A q = false → (2 : ℤ) ^ e a * H (a, q) ≤ D a) := by
      obtain ⟨hb, hy, hn⟩ := hW a q; simp only [Function.comp_apply, id_eq] at hy hn
      rw [List.take_of_length_le hq] at hy hn
      exact ⟨hb, fun h ↦ hy (setOracle_eq_true_iff.mp h), fun h ↦ hn (setOracle_eq_false_iff.mp h)⟩
    have hr := (tw_err (setOracle A) M.tm M.outputAlphabet (D a) (fun u ↦ H (a, u)) (e a) (B a)
      (hDp a).le hHw (T a) _ (Q a) hQge hBi).2
    have hout := M.outputsFun (a, List.ofFn w)
    have htr : tAcc (setOracle A) M.tm M.outputAlphabet (T a)
        (M.tm.initList ((encodeProdList enc id (a, List.ofFn w)).map M.inputAlphabet.invFun)) =
        V (a, List.ofFn w) := by
      rw [tAcc_evals (setOracle A) M.tm M.outputAlphabet hout.steps (T a) _ M.tm.initialState _
        ((show M.time.eval (encodeProdList enc id (a, List.ofFn w)).length = T a by
          simp [T, T_p, r, Polynomial.eval_comp]) ▸ hout.steps_le_m) hout.evals_in_steps]
      simp [encodeBool, Equiv.invFun_as_coe]
    rwa [htr] at hr
  have hcnt : (∑ w : Fin (r a) → Bool, if V (a, List.ofFn w) then (1 : ℤ) else 0) =
      ((univ.filter fun w : Fin (r a) → Bool ↦ V (a, List.ofFn w) = true).card : ℤ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← hSeq, hcnt] at hbat; rw [hL a]
  exact_mod_cast (pos_gap_iff (B := (2 : ℤ) ^ r a) hEp hbat).symm
end OracleReplay
/-! ### 4. Relativized class operators and Counting Hierarchy collapse -/
/-- Every `P^A` language belongs to `PP^A`. -/
theorem PWithOracle_subset_PPWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ PPWithOracle A enc := by
  intro L hL; obtain ⟨d, hdL, hdO⟩ := inPOracle_iff.mp hL
  refine ⟨0, fun p ↦ d p.1,
    ((computableInPolyTime_fst enc idB).toOracle (setOracle A)).comp hdO, fun a ↦ ?_⟩
  simp only [Polynomial.eval_zero, pow_zero, hdL a]; cases d a <;> simp
/-- Deterministic polynomial-time languages relative to an oracle language chosen from `C`. -/
@[expose] def PWithClassOracle (C : Set (Set (List Bool))) {α : Type} (enc : α ↪ List Bool) :
    Set (Set α) := {L | ∃ A ∈ C, L ∈ PWithOracle A enc}
/-- Strict-majority `PP` languages relative to an oracle language chosen from `C`. -/
@[expose] def PPWithClassOracle (C : Set (Set (List Bool))) {α : Type} (enc : α ↪ List Bool) :
    Set (Set α) := {L | ∃ A ∈ C, L ∈ PPWithOracle A enc}
/-- Finite levels of the Counting Hierarchy (`CountingLevel 0 = P`, `a + 1 = PP^(level a)`). -/
@[expose] def CountingLevel : ℕ → {α : Type} → (α ↪ List Bool) → Set (Set α)
  | 0, _, enc => P enc
  | a + 1, _, enc => PPWithClassOracle (CountingLevel a encBits) enc
/-- If `C` is nonempty and every oracle in `C` is `PP`-low at `enc`, then `PP^C = PP`. -/
theorem PPWithClassOracle_eq_PP_of_forall_low {α : Type} {enc : α ↪ List Bool}
    {C : Set (Set (List Bool))} (hne : C.Nonempty) (hlow : ∀ A ∈ C, PPWithOracle A enc = PP enc) :
    PPWithClassOracle C enc = PP enc := by
  obtain ⟨A₀, hA₀⟩ := hne
  exact Set.Subset.antisymm (fun L ⟨A, hA, hL⟩ ↦ by rwa [hlow A hA] at hL)
    fun L hL ↦ ⟨A₀, hA₀, PP_subset_PPWithOracle A₀ enc hL⟩
/-- Level `1` of the Counting Hierarchy coincides with `PP` (`PP^P = PP`). -/
theorem CountingLevel_one {α : Type} (enc : α ↪ List Bool) : CountingLevel 1 enc = PP enc :=
  PPWithClassOracle_eq_PP_of_forall_low ⟨∅, InP.empty encBits⟩
    fun _ hA ↦ PPWithOracle_eq_PP_of_mem_APP (AWPP_subset_APP (P_subset_AWPP hA)) enc
/-- The union **Counting Hierarchy (`CH`)**: `⋃ a : ℕ, CountingLevel a enc`. -/
@[expose] def CountingHierarchy {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ a : ℕ, CountingLevel a enc
/-- Every finite level `CountingLevel a enc` is contained in `CountingHierarchy enc`. -/
theorem CountingLevel_subset_CountingHierarchy {α : Type} (a : ℕ) (enc : α ↪ List Bool) :
    CountingLevel a enc ⊆ CountingHierarchy enc := Set.subset_iUnion (fun k ↦ CountingLevel k enc) a
/-- `PP` is contained in `CountingHierarchy` (as level `1`). -/
theorem PP_subset_CountingHierarchy {α : Type} (enc : α ↪ List Bool) :
    PP enc ⊆ CountingHierarchy enc :=
  CountingLevel_one enc ▸ CountingLevel_subset_CountingHierarchy 1 enc
/-- `P^PP` is contained in `CountingHierarchy` (inside level `2 = PP^PP`). -/
theorem PWithClassOracle_PP_subset_CountingHierarchy {α : Type} (enc : α ↪ List Bool) :
    PWithClassOracle (PP encBits) enc ⊆ CountingHierarchy enc := fun _ ⟨A, hA, hL⟩ ↦
  CountingLevel_subset_CountingHierarchy 2 enc
    ⟨A, by simpa [CountingLevel_one] using hA, PWithOracle_subset_PPWithOracle A enc hL⟩
/-- **`PP^APP = PP`**. -/
theorem PPWithClassOracle_APP_eq_PP {α : Type} (enc : α ↪ List Bool) :
    PPWithClassOracle (APP encBits) enc = PP enc :=
  PPWithClassOracle_eq_PP_of_forall_low ⟨∅, AWPP_subset_APP (P_subset_AWPP (InP.empty encBits))⟩
    fun _ hA ↦ PPWithOracle_eq_PP_of_mem_APP hA enc
/-- **Counting Hierarchy collapse from `PP`-lowness**. -/
theorem CountingHierarchy_eq_PP_of_PP_low {α : Type} {C : Set (Set (List Bool))}
    (enc : α ↪ List Bool) (hPP : PP encBits ⊆ C)
    (hlow_bits : ∀ A ∈ C, PPWithOracle A encBits = PP encBits)
    (hlow : ∀ A ∈ C, PPWithOracle A enc = PP enc) : CountingHierarchy enc = PP enc := by
  let rec hlb : ∀ a : ℕ, CountingLevel a encBits ⊆ PP encBits
    | 0 => fun _ h ↦ APP_subset_PP (AWPP_subset_APP (P_subset_AWPP h))
    | a + 1 => fun _ ⟨A, hA, hL⟩ ↦ by rwa [hlow_bits A (hPP (hlb a hA))] at hL
  refine Set.Subset.antisymm (Set.iUnion_subset fun a ↦ by
    cases a <;> [exact fun _ h ↦ APP_subset_PP (AWPP_subset_APP (P_subset_AWPP h));
      exact fun _ ⟨A, hA, hL⟩ ↦ by rwa [hlow A (hPP (hlb _ hA))] at hL])
    (PP_subset_CountingHierarchy enc)
example : ∃ L : Set (List Bool), L.Nonempty ∧ Lᶜ.Nonempty ∧ L ∈ APP encBits ∧
    PPWithOracle L encBits = PP encBits ∧ L ∈ CountingHierarchy encBits :=
  let L : Set (List Bool) := {x | x.headD false = true}
  let hA : L ∈ APP encBits := AWPP_subset_APP (P_subset_AWPP
    (inP_iff.mpr ⟨fun x ↦ x.headD false, fun _ ↦ Iff.rfl, computableInPolyTime_list_headD⟩))
  ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, hA, PPWithOracle_eq_PP_of_mem_APP hA encBits,
    PP_subset_CountingHierarchy encBits (APP_subset_PP hA)⟩
end PaperLib.Computability
