module

public import PaperLib.Computability.Complexity.EdmondsMatching.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

/-!
# Edmonds' Maximum Weight Matching Algorithm: Single-Step Polynomial-Time Bounds
Every subroutine of Edmonds' primal-dual maximum-weight perfect matching algorithm (`edmondsInit`,
`expandStep`, `growStep`, `shrinkStep`, `armAugmentData`, `rebaseOneBlossom`, `augmentStep`,
`dualStep`, `edmondsStep`, `matchingTotalWeight`) is uniformly computable in polynomial time under
the encodings in `PaperLib.Computability.Complexity.EdmondsMatching.Defs`.
## Main results
* `PaperLib.Complexity.Edmonds.computableInPolyTime_matchingTotalWeight`: matching total weight.
* `PaperLib.Complexity.Edmonds.computableInPolyTime_edmondsInit`: `edmondsInit` in poly time.
* `PaperLib.Complexity.Edmonds.computableInPolyTime_edmondsStep`: `edmondsStep` in poly time.
## References
* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, J. Res. NBS **69B** (1965).
* B. Korte and J. Vygen, *Combinatorial Optimization*, Springer, Chapter 11.
-/
public section
namespace PaperLib.Complexity.Edmonds
open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators
/-! ### Part 0: Self-contained polynomial-time bridges for `Edmonds.enc*` -/
private abbrev encU : ℕ ↪ List Bool := PaperLib.Computability.encUnary
private abbrev PTime {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ
private abbrev eP {α β αΓ βΓ : Type} := @encodeProdList α β αΓ βΓ
private abbrev cId {α αΓ : Type} := @computableInPolyTime_id α αΓ
private abbrev cRaw {α αΓ : Type} [Finite αΓ] := @computableInPolyTime_encode_raw α αΓ _
private lemma cEnc {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List βΓ}
    {f : α → β} {g : α → γ} (hg : PTime ea ec g) (h : ∀ x, eb (f x) = ec (g x)) : PTime ea eb f :=
  computableInPolyTime_of_encode_eq hg h
private abbrev cIte {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {c : α → Bool} {f g : α → β} := @ComputableInPolyTime.ite α β αΓ βΓ _ ea eb c f g
private abbrev pcons {α αΓ : Type} {ea : α → List αΓ} {fb : α → Bool} {fL : α → List Bool} :=
  @polyTime_list_cons α αΓ ea fb fL
private abbrev lRev := computableInPolyTime_list_reverse
private abbrev lTail := computableInPolyTime_list_tail
private abbrev lHead := computableInPolyTime_list_headD
private abbrev idB : List Bool → List Bool := id
private abbrev eN := encNat
private abbrev eNP := encNatPair
private abbrev eNL := encNatList
private abbrev eNPL := encNatPairList
private abbrev eB := encBlossom
private abbrev eBL := encBlossomList
private abbrev eTN := encTreeNode
private abbrev eTNL := encTreeNodeList
private abbrev eIB := encIntBin
private abbrev eIL := encIntList
private abbrev eSt := encEdmondsState
private abbrev uU := unaryUnit
private abbrev eBool := encodeBool
private local instance : Inhabited Blossom := ⟨⟨0, [], [], [], 0⟩⟩
private local instance : Inhabited TreeNode := ⟨⟨0, false, none, (0, 0), 0⟩⟩
private def frame2 (w : List Bool) : List Bool := w.flatMap (fun b => [true, b]) ++ [false, false]
private lemma length_frame2 (w : List Bool) : (frame2 w).length = 2 * w.length + 2 := by
  have h : (w.flatMap (fun b => [true, b])).length = 2 * w.length := by
    induction w with | nil => simp | cons _ _ _ => simp; omega
  simp [frame2, h]
private lemma encNat_eq_bin (n : ℕ) : eN n = encodeBinaryNat n := (encodeBinaryNat_def n).symm
private lemma encIntBin_nat (n : ℕ) : eIB (n : ℤ) = false :: encodeBinaryNat n := by
  rw [encodeBinaryNat_def]; rfl
private lemma encIntBin_ofNat (n : ℕ) : eIB (Int.ofNat n) = false :: encodeBinaryNat n := by
  rw [encodeBinaryNat_def]; rfl
private lemma encIntBin_negSucc (n : ℕ) :
    eIB (Int.negSucc n) = true :: encodeBinaryNat n := by rw [encodeBinaryNat_def]; rfl
private lemma encOption_none {α : Type} (e : α ↪ List Bool) : encOption e none = [false] := rfl
private lemma encOption_some {α : Type} (e : α ↪ List Bool) (a : α) :
    encOption e (some a) = true :: e a := rfl
private lemma encPair_eq {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β) :
    encPair e₁ e₂ p = frame2 (e₁ p.1) ++ e₂ p.2 := rfl
private lemma encList_eq {α : Type} (e : α ↪ List Bool) (l : List α) :
    encList e l = l.flatMap (fun a => true :: frame2 (e a)) ++ [false] := rfl
private lemma encList_nil {α : Type} (e : α ↪ List Bool) : encList e [] = [false] := rfl
private lemma encList_cons {α : Type} (e : α ↪ List Bool) (a : α) (l : List α) :
    encList e (a :: l) = true :: (frame2 (e a) ++ encList e l) := by
  simp [encList_eq, List.flatMap_cons, List.append_assoc]
private lemma pt_n2b : PTime eN encodeBinaryNat id :=
  (cId _).reencode fun n => (encNat_eq_bin n).symm
private lemma pt_b2n : PTime encodeBinaryNat eN id := (cId _).reencode fun n => encNat_eq_bin n
private lemma pt_u2b : PTime uU eN id := computableInPolyTime_unary_to_binary.comp pt_b2n
private lemma pt_eb2b : PTime encBool eBool id := (cId _).reencode fun _ => rfl
private lemma pt_nat_le : PTime (eP eN eN) eBool (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
  ((pfst.comp pt_n2b).prodMk (psnd.comp pt_n2b)).comp computableInPolyTime_le_nat_binary
private lemma pt_nat_lt : PTime (eP eN eN) eBool (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  ((pfst.comp pt_n2b).prodMk (psnd.comp pt_n2b)).comp computableInPolyTime_lt_nat_binary
private lemma pt_nat_add : PTime (eP eN eN) eN (fun p : ℕ × ℕ => p.1 + p.2) :=
  (((pfst.comp pt_n2b).prodMk (psnd.comp pt_n2b)).comp computableInPolyTime_add_nat_binary).comp
    pt_b2n
private lemma pt_nat_mul : PTime (eP eN eN) eN (fun p : ℕ × ℕ => p.1 * p.2) :=
  (((pfst.comp pt_n2b).prodMk (psnd.comp pt_n2b)).comp computableInPolyTime_mul_nat_binary).comp
    pt_b2n
private lemma pt_nat_succ : PTime eN eN Nat.succ :=
  (pt_n2b.comp computableInPolyTime_succ_nat_binary).comp pt_b2n
private lemma pt_frame2 : PTime idB idB frame2 := by
  have hblk : PTime (eP idB uU) idB (fun p : List Bool × ℕ => [true, p.1.getD p.2 false]) :=
    pcons (pconst true) (pcons (pget_d pfst psnd) (pconst []))
  exact (papp ((plen (cId _)).build_flatMap_bool hblk) (pconst [false, false])).of_eq fun w => by
    simp only [frame2, id_eq]; congr 1
    induction w with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]; simpa using ih
private def rawFst (bs : List Bool) : List Bool := rawExtractBits bs 0
private def rawSnd (bs : List Bool) : List Bool := bs.drop (2 * (rawFst bs).length + 2)
private lemma rawFst_frame2 (u v : List Bool) : rawFst (frame2 u ++ v) = u := by
  have hget : (∀ q (hq : q < u.length), (frame2 u ++ v).getD (2 * q) false = true ∧
      (frame2 u ++ v).getD (2 * q + 1) false = u[q]'hq) ∧
      (frame2 u ++ v).getD (2 * u.length) false = false := by
    induction u with
    | nil => exact ⟨fun _ h => by simp at h, rfl⟩
    | cons b bs ih =>
      refine ⟨fun q hq => ?_, by
        rw [show 2 * (b :: bs).length = 2 * bs.length + 2 by simp; omega]; exact ih.2⟩
      cases q with
      | zero => exact ⟨rfl, rfl⟩
      | succ q' =>
        rw [show 2 * (q' + 1) = 2 * q' + 2 by omega,
          show 2 * q' + 2 + 1 = (2 * q' + 1) + 2 by omega]
        exact ih.1 q' (by simpa using hq)
  have hdc0 : ∀ p ≤ u.length, rawDelimCount (frame2 u ++ v) p = 0 := fun p hp => by
    rw [rawDelimCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq; rw [List.mem_range] at hq; rw [(hget.1 q (by omega)).1]; decide
  have hdc_pos : ∀ p, u.length < p → rawDelimCount (frame2 u ++ v) p ≠ 0 := fun p hp => by
    rw [rawDelimCount_def, ne_eq, List.length_eq_zero_iff]
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hp, by rw [hget.2]; decide⟩)
  have hlen : (frame2 u ++ v).length / 2 = u.length + ((frame2 u ++ v).length / 2 - u.length) := by
    rw [List.length_append, length_frame2]; omega
  rw [rawFst, rawExtractBits_def, hlen, List.range_add, List.flatMap_append]
  have hleft : (List.range u.length).flatMap (fun p =>
      if (frame2 u ++ v).getD (2 * p) false && decide (rawDelimCount (frame2 u ++ v) p = 0)
      then [(frame2 u ++ v).getD (2 * p + 1) false] else []) = u := by
    rw [show _ = (List.range u.length).flatMap (fun p => [u.getD p false]) from
      List.flatMap_congr fun p hp => by
        rw [List.mem_range] at hp
        rw [(hget.1 p hp).1, (hget.1 p hp).2, hdc0 p hp.le, List.getD_eq_getElem _ _ hp]; simp]
    have hmap : ∀ l : List Bool, (List.range l.length).flatMap (fun p => [l.getD p false]) = l :=
      fun l => by induction l with
        | nil => simp
        | cons b bs ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simpa using ih
    exact hmap u
  have hright : ((List.range ((frame2 u ++ v).length / 2 - u.length)).map (u.length + ·)).flatMap
      (fun p => if (frame2 u ++ v).getD (2 * p) false &&
        decide (rawDelimCount (frame2 u ++ v) p = 0)
        then [(frame2 u ++ v).getD (2 * p + 1) false] else []) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro p hp; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    cases k with
    | zero => rw [Nat.add_zero, hget.2]; simp
    | succ k => simp [hdc_pos (u.length + (k + 1)) (by omega)]
  rw [hleft, hright, List.append_nil]
private lemma rawSnd_frame2 (u v : List Bool) : rawSnd (frame2 u ++ v) = v := by
  simp only [rawSnd, rawFst_frame2, ← length_frame2, List.drop_left]
private lemma pt_rawFst : PTime idB idB rawFst := ((cId idB).prodMk (pconst 0)).comp
    computableInPolyTime_rawExtractBits
private lemma pt_rawSnd : PTime idB idB rawSnd := polyTime_list_drop (cId _)
    (padd (pmul (pconst 2) (plen pt_rawFst)) (pconst 2))
private lemma ep_fst {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    PTime (encPair e₁ e₂) e₁ Prod.fst :=
  pt_rawFst.reencode fun p => (rawFst_frame2 (e₁ p.1) (e₂ p.2)).symm
private lemma ep_snd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    PTime (encPair e₁ e₂) e₂ Prod.snd :=
  pt_rawSnd.reencode fun p => (rawSnd_frame2 (e₁ p.1) (e₂ p.2)).symm
private lemma pt_raw_succ : PTime idB idB
      (fun bs : List Bool => encodeBinaryNat (evalBits bs + 1)) :=
  ((computableInPolyTime_of_raw computableInPolyTime_normBits
      fun bs => normBits_eq_encodeBinaryNat bs).comp
    computableInPolyTime_succ_nat_binary).comp (cRaw encodeBinaryNat)
private lemma pt_to_intBin : PTime encodeSignedBinaryInt eIB id := by
  have hsub1 : PTime idB idB (fun bs : List Bool => encodeBinaryNat (evalBits bs - 1)) :=
    (((computableInPolyTime_of_raw computableInPolyTime_normBits
        normBits_eq_encodeBinaryNat).prodMk (pconst 1)).comp
      computableInPolyTime_sub_nat_binary).comp (cRaw encodeBinaryNat)
  have hraw := cIte (peq (plen (cId idB)) (pconst 0)) (pconst [false])
    (cIte lHead (pcons (pconst true) (lTail.comp hsub1)) (cId _))
  exact hraw.reencode fun z => by
    cases z with
    | ofNat n => cases n with
      | zero => change eIB ((0 : ℕ) : ℤ) = _; rw [encIntBin_nat]; simp [encodeSignedBinaryInt]
      | succ n =>
        have hne : (n : ℤ) + 1 ≠ 0 := by omega
        have hlt : ¬ ((n : ℤ) + 1 < 0) := by omega
        have habs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
        change eIB ((n + 1 : ℕ) : ℤ) = _
        rw [encIntBin_nat]; simp [encodeSignedBinaryInt, hne, hlt, habs]
    | negSucc n =>
      have hne : Int.negSucc n ≠ 0 := by omega
      have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      change eIB (Int.negSucc n) = _; rw [encIntBin_negSucc]
      simp [encodeSignedBinaryInt, hne, hlt, Int.natAbs_negSucc, evalBits_encodeBinaryNat]
private lemma pt_of_intBin : PTime eIB encodeSignedBinaryInt id := by
  have hraw := cIte lHead (pcons (pconst true) (lTail.comp pt_raw_succ))
    (cIte (peq (plen lTail) (pconst 0)) (pconst []) (cId _))
  exact hraw.reencode fun z => by
    cases z with
    | ofNat n => cases n with
      | zero => simp only [id_eq, Function.comp_apply, encIntBin_ofNat, encodeSignedBinaryInt]; simp
      | succ n =>
        have hne : Int.ofNat (n + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)
        have hlt : ¬ (Int.ofNat (n + 1) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
        have habs : (Int.ofNat (n + 1)).natAbs = n + 1 := rfl
        have hlen : (encodeBinaryNat (n + 1)).length ≠ 0 := fun h => by
          have := congrArg evalBits (List.eq_nil_of_length_eq_zero h)
          rw [evalBits_encodeBinaryNat] at this; simp at this
        simp only [id_eq, encIntBin_ofNat, encodeSignedBinaryInt, hne, ↓reduceIte, hlt,
          decide_false, Bool.false_eq_true, habs, List.headD_cons, List.tail_cons, hlen]
    | negSucc n =>
      have hne : Int.negSucc n ≠ 0 := by omega
      have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      change encodeSignedBinaryInt (Int.negSucc n) = _; rw [encIntBin_negSucc]
      simp [encodeSignedBinaryInt, hne, hlt, Int.natAbs_negSucc, evalBits_encodeBinaryNat]
private def rawDropStep (p : ((List Bool × ℕ) × ℕ) × List Bool) : List Bool :=
  if p.2.headD false then rawSnd p.2.tail else [false]
private def rawDrop (bs : List Bool) (k : ℕ) : List Bool := iterUnary rawDropStep Prod.fst (bs, k) k
private lemma rawDrop_encList {α : Type} (e : α ↪ List Bool) (l : List α) (k : ℕ) :
    rawDrop (encList e l) k = encList e (l.drop k) := by
  have hind : ∀ j, iterUnary rawDropStep Prod.fst (encList e l, k) j = encList e (l.drop j) := by
    intro j; induction j with
    | zero => simp [iterUnary_zero]
    | succ j ih =>
      rw [iterUnary_succ, ih, List.drop_add_one_eq_tail_drop]
      cases l.drop j with
      | nil => simp [rawDropStep, encList_nil]
      | cons a as => simp [rawDropStep, encList_cons, rawSnd_frame2]
  exact hind k
private lemma pt_rawDrop : PTime (eP idB uU) idB (fun p : List Bool × ℕ => rawDrop p.1 p.2) := by
  have hstep : PTime (eP (eP (eP idB uU) uU) idB) idB rawDropStep :=
    cIte (psnd.comp lHead) ((psnd.comp lTail).comp pt_rawSnd) (pconst [false])
  have hlen : ∀ (p : List Bool × ℕ) (j : ℕ),
      (iterUnary rawDropStep Prod.fst p j).length ≤ p.1.length + 1 := fun p j => by
    induction j with
    | zero => simp [iterUnary_zero]
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [rawDropStep]; split_ifs
      · rw [rawSnd, List.length_drop, List.length_tail]; omega
      · simp
  exact psnd.iterate_unary pfst hstep (Polynomial.X + 1) fun p j _ => by
    have := hlen p j
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      length_encodeProdList, id_eq]; omega
private def rawLen (bs : List Bool) : ℕ :=
  findFirstLt bs.length fun k => !(rawDrop bs k).headD false
private lemma length_encList_le_sum {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun x => 2 * (e x).length + 3).sum + 1 := by
  induction l with | nil => rfl | cons x xs ih =>
    rw [encList_cons, List.length_cons, List.length_append, length_frame2, ih]; simp; omega
private lemma length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [length_encList_le_sum]
  have : ∀ xs : List α, xs.length ≤ (xs.map fun x => 2 * (e x).length + 3).sum := fun xs => by
    induction xs with | nil => simp | cons _ _ ih => simp; omega
  have := this l; omega
private lemma rawLen_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    rawLen (encList e l) = l.length := by
  have hlt : l.length < (encList e l).length := by
    rw [length_encList_le_sum]
    have : ∀ xs : List α, xs.length ≤ (xs.map fun x => 2 * (e x).length + 3).sum := fun xs => by
      induction xs with | nil => simp | cons _ _ ih => simp; omega
    have := this l; omega
  have hhit : (!(rawDrop (encList e l) l.length).headD false) = true := by
    rw [rawDrop_encList, List.drop_length]; rfl
  obtain ⟨_, h1, hmin⟩ := (findFirstLt_spec (encList e l).length
    (fun k => !(rawDrop (encList e l) k).headD false)).1 ⟨l.length, hlt, hhit⟩
  dsimp only [rawLen]; refine le_antisymm ?_ ?_
  · by_contra h; have hm := hmin l.length (by omega); rw [hhit] at hm; exact Bool.noConfusion hm
  · by_contra h
    have hne : l.drop (findFirstLt (encList e l).length
        fun k => !(rawDrop (encList e l) k).headD false) ≠ [] := by
      rw [ne_eq, List.drop_eq_nil_iff]; omega
    rcases List.exists_cons_of_ne_nil hne with ⟨a, as, heq⟩
    rw [rawDrop_encList, heq, encList_cons] at h1; simp at h1
private lemma pt_rawLen : PTime idB uU rawLen := computableInPolyTime_findFirst_lt (plen (cId _))
    (pt_rawDrop.comp lHead).not
private lemma el_len {α : Type} (e : α ↪ List Bool) : PTime (encList e) uU List.length :=
  ((cRaw (encList e)).comp pt_rawLen).of_eq fun l => rawLen_encList e l
private lemma el_getD {α : Type} (e : α ↪ List Bool) (d : α) : PTime (eP (encList e) uU) e
      (fun p : List α × ℕ => p.1.getD p.2 d) := by
  have hd := ((pfst.comp (cRaw (encList e))).prodMk psnd).comp pt_rawDrop
  exact cEnc (cIte (hd.comp lHead) ((hd.comp lTail).comp pt_rawFst) (pconst (e d))) fun p => by
      simp only [Function.comp_apply, id_eq, rawDrop_encList]
      cases h : p.1.drop p.2 with
      | nil => rw [List.getD_eq_default _ _ (List.drop_eq_nil_iff.mp h)]; simp [encList_nil]
      | cons a as =>
        have hlt : p.2 < p.1.length := by
          by_contra h'; have h0 := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt h')
          rw [h] at h0; cases h0
        have ha : p.1[p.2]'hlt = a := by
          have := congrArg List.head? h
          rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
        rw [List.getD_eq_getElem _ _ hlt, ha]; simp [encList_cons, rawFst_frame2]

section Combinators
variable {α β γ αΓ : Type} {ea : α → List αΓ}
private lemma ep_prod {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : PTime ea e₁ f) (hg : PTime ea e₂ g) : PTime ea (encPair e₁ e₂) (fun x => (f x, g x)) :=
  cEnc (papp ((hf.comp (cRaw e₁)).comp pt_frame2) (hg.comp (cRaw e₂))) fun _ => rfl
private lemma el_build [Finite αΓ] {e : β ↪ List Bool} {N : α → ℕ} {elem : α × ℕ → β}
    (hN : PTime ea uU N)
    (helem : PTime (eP ea uU) e elem) :
    PTime ea (encList e) (fun x => (List.range (N x)).map fun i => elem (x, i)) :=
  cEnc (papp (hN.build_flatMap_bool (pcons (pconst true)
        ((helem.comp (cRaw e)).comp pt_frame2))) (pconst [false]))
    fun x => by simp [encList_eq, List.flatMap_map]
private lemma el_flatMapRange [Finite αΓ] {e : β ↪ List Bool} {N : α → ℕ} {F : α × ℕ → List β}
    (hN : PTime ea uU N)
    (hF : PTime (eP ea uU) (encList e) F) :
    PTime ea (encList e) (fun x => (List.range (N x)).flatMap fun i => F (x, i)) :=
  cEnc (papp (hN.build_flatMap_bool ((((hF.comp (cRaw (encList e))).comp lRev).comp lTail).comp
        lRev)) (pconst [false]))
    fun x => by simp [encList_eq, List.flatMap_assoc]
private lemma el_map [Finite αΓ] {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool} [Inhabited β]
    {L : α → List β} {f : α × β → γ} (hL : PTime ea (encList e₁) L)
    (hf : PTime (eP ea e₁) e₂ f) : PTime ea (encList e₂) (fun x => (L x).map fun b => f (x, b)) :=
  (el_build (hL.comp (el_len e₁))
    ((pfst.prodMk (((pfst.comp hL).prodMk psnd).comp (el_getD e₁ default))).comp hf)).of_eq
    fun x => List.ext_getElem (by simp) fun i hi _ => by
      have hi' : i < (L x).length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
        List.getD_eq_getElem _ _ hi']
private lemma el_filter [Finite αΓ] {e : β ↪ List Bool} [Inhabited β] {L : α → List β}
    {P : α × β → Bool} (hL : PTime ea (encList e) L) (hP : PTime (eP ea e) eBool P) :
    PTime ea (encList e) (fun x => (L x).filter fun b => P (x, b)) := by
  have he := ((pfst.comp hL).prodMk psnd).comp (el_getD e default)
  exact (el_flatMapRange (hL.comp (el_len e)) (cIte ((pfst.prodMk he).comp hP)
    (el_build (pconst 1) (pfst.comp he)) (pconst []))).of_eq fun x => by
    have hrec : ∀ (l : List β) (g : β → Bool), (List.range l.length).flatMap (fun i =>
        if g (l.getD i default) then [l.getD i default] else []) = l.filter g := fun l g => by
      induction l with | nil => simp | cons a as ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.filter_cons]
        change (if g a then [a] else []) ++ (List.range as.length).flatMap (fun i =>
          if g (as.getD i default) then [as.getD i default] else []) = _
        rw [ih]; cases g a <;> simp
    simpa [List.range_one] using hrec (L x) (fun b => P (x, b))
private lemma el_flatMap [Finite αΓ] {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool} [Inhabited β]
    {L : α → List β} {F : α × β → List γ} (hL : PTime ea (encList e₁) L)
    (hF : PTime (eP ea e₁) (encList e₂) F) :
    PTime ea (encList e₂) (fun x => (L x).flatMap fun b => F (x, b)) :=
  (el_flatMapRange (hL.comp (el_len e₁))
    ((pfst.prodMk (((pfst.comp hL).prodMk psnd).comp (el_getD e₁ default))).comp hF)).of_eq fun x =>
    by have hrec : ∀ (l : List β) (G : β → List γ), (List.range l.length).flatMap
        (fun i => G (l.getD i default)) = l.flatMap G := fun l G => by
        induction l with | nil => simp | cons a as ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
            List.flatMap_cons, ← ih]; rfl
       exact hrec (L x) (fun b => F (x, b))
private lemma el_append {e : β ↪ List Bool} {L₁ L₂ : α → List β} (h₁ : PTime ea (encList e) L₁)
    (h₂ : PTime ea (encList e) L₂) : PTime ea (encList e) (fun x => L₁ x ++ L₂ x) :=
  cEnc (papp ((((h₁.comp (cRaw (encList e))).comp lRev).comp lTail).comp lRev)
    (h₂.comp (cRaw (encList e)))) fun x => by simp [encList_eq]
private lemma el_cons [Finite αΓ] {e : β ↪ List Bool} {fa : α → β} {fL : α → List β}
    (ha : PTime ea e fa) (hL : PTime ea (encList e) fL) :
    PTime ea (encList e) (fun x => fa x :: fL x) :=
  cEnc (pcons (pconst true) (papp ((ha.comp (cRaw e)).comp pt_frame2)
    (hL.comp (cRaw (encList e))))) fun x => by simp [encList_cons]
private lemma el_reverse [Finite αΓ] {e : β ↪ List Bool} [Inhabited β] {L : α → List β}
    (hL : PTime ea (encList e) L) : PTime ea (encList e) (fun x => (L x).reverse) :=
  (el_build (hL.comp (el_len e))
    (((pfst.comp hL).prodMk (psub (psub (pfst.comp (hL.comp (el_len e))) (pconst 1)) psnd)).comp
      (el_getD e default))).of_eq fun x => List.ext_getElem (by simp) fun i hi _ => by
    have hi' : i < (L x).length := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, Function.comp_apply]
    rw [List.getD_eq_getElem _ _ (by omega)]
private lemma el_take [Finite αΓ] {e : β ↪ List Bool} [Inhabited β] {L : α → List β} {fk : α → ℕ}
    (hL : PTime ea (encList e) L) (hk : PTime ea uU fk) :
    PTime ea (encList e) (fun x => (L x).take (fk x)) := by
  have hlen := hL.comp (el_len e)
  have hmin : PTime ea uU (fun x => min (fk x) (L x).length) := (cIte (ple hk hlen) hk hlen).of_eq
    fun x => by by_cases h : fk x ≤ (L x).length <;> simp [h, Nat.min_def]
  exact (el_build hmin (((pfst.comp hL).prodMk psnd).comp (el_getD e default))).of_eq fun x =>
    List.ext_getElem (by simp) fun i hi _ => by
      have hi' : i < min (fk x) (L x).length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, Function.comp_apply]
      exact List.getD_eq_getElem _ _ (lt_of_lt_of_le hi' (Nat.min_le_right _ _))
private lemma el_drop {e : β ↪ List Bool} {L : α → List β} {fk : α → ℕ}
    (hL : PTime ea (encList e) L) (hk : PTime ea uU fk) :
    PTime ea (encList e) (fun x => (L x).drop (fk x)) :=
  cEnc (((hL.comp (cRaw (encList e))).prodMk hk).comp pt_rawDrop)
    fun x => (rawDrop_encList e (L x) (fk x)).symm
private lemma pt_beq [Finite αΓ] {e : β ↪ List Bool} [DecidableEq β] {f g : α → β}
    (hf : PTime ea e f) (hg : PTime ea e g) : PTime ea eBool (fun x => f x == g x) := by
  have hf' := hf.comp (cRaw e); have hg' := hg.comp (cRaw e)
  exact ((peq (plen hf') (plen hg')).and ((plen hf').forall_lt
    ((pget_d (pfst.comp hf') psnd).beq_bool (pget_d (pfst.comp hg') psnd)))).of_eq fun x =>
    Bool.eq_iff_iff.mpr <| by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
        Function.comp_apply]
      exact ⟨fun ⟨hl, hget⟩ => e.injective (List.ext_getElem hl fun i h1 h2 => by
        have := hget i h1; rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this),
        fun h => by rw [h]; exact ⟨rfl, fun _ _ => rfl⟩⟩
private lemma pt_bne [Finite αΓ] {e : β ↪ List Bool} [DecidableEq β] {f g : α → β}
    (hf : PTime ea e f) (hg : PTime ea e g) : PTime ea eBool (fun x => f x != g x) :=
  (pt_beq hf hg).not.of_eq fun _ => by simp [bne]
private lemma el_mem [Finite αΓ] {e : β ↪ List Bool} [DecidableEq β] [Inhabited β]
    {L : α → List β} {fx : α → β} (hL : PTime ea (encList e) L) (hx : PTime ea e fx) :
    PTime ea eBool (fun a => decide (fx a ∈ L a)) :=
  ((hL.comp (el_len e)).exists_lt
    (pt_beq (((pfst.comp hL).prodMk psnd).comp (el_getD e default)) (pfst.comp hx))).of_eq fun a =>
    Bool.eq_iff_iff.mpr <| by
      simp only [decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq,
        Function.comp_apply]
      constructor
      · rintro ⟨i, hi, heq⟩; rw [List.getD_eq_getElem _ _ hi] at heq; rw [← heq]
        exact List.getElem_mem hi
      · intro hm; obtain ⟨i, hi, h⟩ := List.getElem_of_mem hm
        exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, h]⟩
private lemma el_all [Finite αΓ] {e : β ↪ List Bool} [Inhabited β] {L : α → List β}
    {P : α × β → Bool} (hL : PTime ea (encList e) L) (hP : PTime (eP ea e) eBool P) :
    PTime ea eBool (fun a => (L a).all fun b => P (a, b)) :=
  ((hL.comp (el_len e)).forall_lt
    ((pfst.prodMk (((pfst.comp hL).prodMk psnd).comp (el_getD e default))).comp hP)).of_eq fun a =>
    Bool.eq_iff_iff.mpr <| by
      simp only [List.all_eq_true, List.mem_range, Function.comp_apply]
      exact ⟨fun h b hb => let ⟨i, hi, heq⟩ := List.getElem_of_mem hb
        by have := h i hi; rw [List.getD_eq_getElem _ _ hi, heq] at this; exact this,
        fun h i hi => by rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)⟩
private lemma opt_isSome {e : β ↪ List Bool} {f : α → Option β} (hf : PTime ea (encOption e) f) :
    PTime ea eBool (fun x => (f x).isSome) :=
  ((hf.comp (cRaw _)).comp lHead).of_eq fun x => by
    cases h : f x <;> simp [Function.comp_apply, h, encOption_none, encOption_some]
private lemma opt_some [Finite αΓ] {e : β ↪ List Bool} {f : α → β} (hf : PTime ea e f) :
    PTime ea (encOption e) (fun x => some (f x)) :=
  cEnc (pcons (pconst true) (hf.comp (cRaw e))) fun _ => rfl
private lemma opt_elim [Finite αΓ] {eB : β ↪ List Bool} {eC : γ → List Bool} [Inhabited β]
    {v : α → Option β} {fb : α → γ} {body : α × β → γ} (hv : PTime ea (encOption eB) v)
    (hfb : PTime ea eC fb) (hbody : PTime (eP ea eB) eC body) :
    PTime ea eC (fun x => (v x).elim (fb x) fun b => body (x, b)) := by
  have hval : PTime ea eB (fun x => (v x).getD default) := cEnc (cIte (opt_isSome hv)
    ((hv.comp (cRaw _)).comp lTail) (pconst (eB default))) fun x => by
      cases h : v x <;> simp [Function.comp_apply, id_eq, h, encOption_some]
  exact (cIte (opt_isSome hv) (((cId ea).prodMk hval).comp hbody) hfb).of_eq fun x => by
    cases h : v x <;> simp [Function.comp_apply, id_eq, h]
private lemma opt_getD [Finite αΓ] {eB : β ↪ List Bool} [Inhabited β] {v : α → Option β}
    {fb : α → β} (hv : PTime ea (encOption eB) v) (hfb : PTime ea eB fb) :
    PTime ea eB (fun x => (v x).getD (fb x)) :=
  (opt_elim hv hfb psnd).of_eq fun x => by cases v x <;> rfl
private lemma el_find? [Finite αΓ] {e : β ↪ List Bool} [Inhabited β] {L : α → List β}
    {P : α × β → Bool} (hL : PTime ea (encList e) L) (hP : PTime (eP ea e) eBool P) :
    PTime ea (encOption e) (fun a => (L a).find? fun b => P (a, b)) := by
  have hlen := hL.comp (el_len e)
  have hidx := computableInPolyTime_findFirst_lt hlen
    ((pfst.prodMk (((pfst.comp hL).prodMk psnd).comp (el_getD e default))).comp hP)
  exact (cIte (plt hidx hlen) (opt_some ((hL.prodMk hidx).comp (el_getD e default)))
    (pconst none)).of_eq fun a => by
    set k0 := findFirstLt (L a).length (fun i => P (a, (L a).getD i default))
    change (if decide (k0 < (L a).length) = true then some ((L a).getD k0 default) else none) = _
    have hsp := findFirstLt_spec (L a).length (fun i => P (a, (L a).getD i default))
    by_cases hex : ∃ k < (L a).length, P (a, (L a).getD k default) = true
    · obtain ⟨hlt, hhit, hmin⟩ := hsp.1 hex; have hlt' : k0 < (L a).length := hlt
      simp only [hlt', decide_true, ↓reduceIte]; rw [List.getD_eq_getElem _ _ hlt']; symm
      rw [List.find?_eq_some_iff_getElem]
      have hhit' : P (a, (L a)[k0]'hlt') = true := by rwa [← List.getD_eq_getElem _ _ hlt']
      exact ⟨hhit', k0, hlt', rfl, fun j hj => by
        have := hmin j hj; rw [List.getD_eq_getElem _ _ (lt_trans hj hlt')] at this; simp [this]⟩
    · push Not at hex
      have hall : ∀ k < (L a).length, P (a, (L a).getD k default) = false := fun k hk =>
        Bool.eq_false_iff.mpr (hex k hk)
      simp only [show k0 = (L a).length from hsp.2 hall, lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte]; symm; rw [List.find?_eq_none]
      intro b hb; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      have := hall k hk; rw [List.getD_eq_getElem _ _ hk] at this; simp [this]
private lemma el_findRange [Finite αΓ] {N : α → ℕ} {P : α × ℕ → Bool} (hN : PTime ea uU N)
    (hP : PTime (eP ea uU) eBool P) :
    PTime ea uU (fun a => ((List.range (N a)).find? fun i => P (a, i)).getD 0) := by
  have hidx := computableInPolyTime_findFirst_lt hN hP
  exact (cIte (plt hidx hN) hidx (pconst 0)).of_eq fun a => by
    set k0 := findFirstLt (N a) (fun i => P (a, i))
    have hsp := findFirstLt_spec (N a) (fun i => P (a, i))
    by_cases hex : ∃ k < N a, P (a, k) = true
    · obtain ⟨hlt, hhit, hmin⟩ := hsp.1 hex; have hlt' : k0 < N a := hlt
      have hf : (List.range (N a)).find? (fun i => P (a, i)) = some k0 := by
        rw [List.find?_eq_some_iff_getElem]
        exact ⟨hhit, k0, by simp [hlt'], by simp, fun j hj => by simpa using hmin j hj⟩
      simp only [hlt', decide_true, ↓reduceIte, hf, Option.getD_some]
    · push Not at hex
      have hall : ∀ k < N a, P (a, k) = false := fun k hk => Bool.eq_false_iff.mpr (hex k hk)
      have hf : (List.range (N a)).find? (fun i => P (a, i)) = none :=
        List.find?_eq_none.mpr fun k hk => by simp [hall k (List.mem_range.mp hk)]
      simp only [show k0 = N a from hsp.2 hall, lt_irrefl, decide_false, Bool.false_eq_true,
        ↓reduceIte, hf, Option.getD_none]
private lemma el_getD_bin [Finite αΓ] {e : β ↪ List Bool} (d : β) {L : α → List β} {fi : α → ℕ}
    (hL : PTime ea (encList e) L) (hi : PTime ea eN fi) :
    PTime ea e (fun x => (L x).getD (fi x) d) :=
  ((hL.prodMk (computableInPolyTime_clampBinToUnary (hL.comp (el_len e)) (hi.comp pt_n2b))).comp
    (el_getD e d)).of_eq fun x => by
    simp only [Function.comp_apply, id_eq, clampBinToUnary_eq_min]
    by_cases h : fi x < (L x).length
    · rw [Nat.min_eq_left h.le]
    · rw [Nat.min_eq_right (Nat.le_of_not_lt h), List.getD_eq_default _ _ le_rfl,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
private lemma pt_iter_dec [Finite αΓ] {eB : β ↪ List Bool} {dec : List Bool → β}
    (hdec : PTime idB eB dec) (hdec_e : ∀ b, dec (eB b) = b) {N : α → ℕ} {init : α → β}
    {step : (α × ℕ) × β → β} (hN : PTime ea uU N) (hinit : PTime ea eB init)
    (hstep : PTime (eP (eP ea uU) eB) eB step) (B : Polynomial ℕ)
    (hB : ∀ x j, j ≤ N x →
      (eB (Nat.rec (init x) (fun k acc => step ((x, k), acc)) j)).length ≤ B.eval (ea x).length) :
    PTime ea eB (fun x => Nat.rec (init x) (fun k acc => step ((x, k), acc)) (N x)) := by
  let stepRaw (p : (α × ℕ) × List Bool) : List Bool := eB (step (p.1, dec p.2))
  have hsr : PTime (eP (eP ea uU) idB) idB stepRaw :=
    ((pfst.prodMk (psnd.comp hdec)).comp hstep).comp (cRaw eB)
  have heq : ∀ x j, iterUnary stepRaw (⇑eB ∘ init) x j =
      eB (Nat.rec (init x) (fun k acc => step ((x, k), acc)) j) := fun x j => by
    induction j with
    | zero => simp [iterUnary_zero]
    | succ j ih => simp [iterUnary_succ, ih, stepRaw, hdec_e]
  exact cEnc (hN.iterate_unary (hinit.comp (cRaw eB)) hsr B
    fun x j hj => by rw [heq x j]; exact hB x j hj) fun x => (heq x (N x)).symm
private lemma pt_int_add {f g : α → ℤ} (hf : PTime ea eIB f) (hg : PTime ea eIB g) :
    PTime ea eIB (fun x => f x + g x) := (((hf.comp pt_of_intBin).prodMk
  (hg.comp pt_of_intBin)).comp computableInPolyTime_add_int).comp pt_to_intBin
private lemma pt_int_sub {f g : α → ℤ} (hf : PTime ea eIB f) (hg : PTime ea eIB g) :
    PTime ea eIB (fun x => f x - g x) := (((hf.comp pt_of_intBin).prodMk
  (hg.comp pt_of_intBin)).comp computableInPolyTime_sub_int).comp pt_to_intBin
private lemma pt_int_mul {f g : α → ℤ} (hf : PTime ea eIB f) (hg : PTime ea eIB g) :
    PTime ea eIB (fun x => f x * g x) := (((hf.comp pt_of_intBin).prodMk
  (hg.comp pt_of_intBin)).comp computableInPolyTime_mul_int).comp pt_to_intBin
private lemma pt_int_le {f g : α → ℤ} (hf : PTime ea eIB f) (hg : PTime ea eIB g) :
    PTime ea eBool (fun x => decide (f x ≤ g x)) :=
  ((hf.comp pt_of_intBin).prodMk (hg.comp pt_of_intBin)).comp computableInPolyTime_le_int
private lemma pt_blossom_mk {h1 : α → ℕ} {h2 h3 : α → List ℕ} {h4 : α → List (ℕ × ℕ)} {h5 : α → ℤ}
    (p1 : PTime ea eN h1) (p2 : PTime ea eNL h2) (p3 : PTime ea eNL h3)
    (p4 : PTime ea eNPL h4) (p5 : PTime ea eIB h5) :
    PTime ea eB (fun x => ⟨h1 x, h2 x, h3 x, h4 x, h5 x⟩) :=
  cEnc (ep_prod p1 (ep_prod p2 (ep_prod p3 (ep_prod p4 p5)))) fun _ => rfl
private lemma pt_treeNode_mk {h1 : α → ℕ} {h2 : α → Bool} {h3 : α → Option ℕ}
    {h4 : α → ℕ × ℕ} {h5 : α → ℕ} (p1 : PTime ea eN h1) (p2 : PTime ea encBool h2)
    (p3 : PTime ea encOptNat h3) (p4 : PTime ea eNP h4) (p5 : PTime ea eN h5) :
    PTime ea eTN (fun x => ⟨h1 x, h2 x, h3 x, h4 x, h5 x⟩) :=
  cEnc (ep_prod p1 (ep_prod p2 (ep_prod p3 (ep_prod p4 p5)))) fun _ => rfl
private lemma pt_state_mk {h1 : α → List (ℕ × ℕ)} {h2 : α → List ℤ} {h3 : α → List Blossom}
    {h4 : α → List TreeNode} {h5 : α → ℕ} (p1 : PTime ea eNPL h1) (p2 : PTime ea eIL h2)
    (p3 : PTime ea eBL h3) (p4 : PTime ea eTNL h4) (p5 : PTime ea eN h5) :
    PTime ea eSt (fun x => ⟨h1 x, h2 x, h3 x, h4 x, h5 x⟩) :=
  cEnc (ep_prod p1 (ep_prod p2 (ep_prod p3 (ep_prod p4 p5)))) fun _ => rfl
end Combinators
private def decNat (bs : List Bool) : ℕ := evalBits bs
private lemma decNat_enc (n : ℕ) : decNat (eN n) = n := by
  rw [decNat, encNat_eq_bin, evalBits_encodeBinaryNat]
private lemma pt_decNat : PTime idB eN decNat :=
  (computableInPolyTime_of_raw computableInPolyTime_normBits
    normBits_eq_encodeBinaryNat).comp pt_b2n
private def decInt (bs : List Bool) : ℤ :=
  if bs.headD false then Int.negSucc (evalBits bs.tail) else Int.ofNat (evalBits bs.tail)
private lemma decInt_enc (z : ℤ) : decInt (eIB z) = z := by
  cases z with
  | ofNat n =>
    change decInt (eIB (n : ℕ)) = _; rw [encIntBin_nat]; simp [decInt, evalBits_encodeBinaryNat]
  | negSucc n => rw [encIntBin_negSucc]; simp [decInt, evalBits_encodeBinaryNat]
private lemma pt_decInt : PTime idB eIB decInt := cEnc (cIte lHead (pcons (pconst true)
    (lTail.comp computableInPolyTime_normBits)) (pcons (pconst false)
    (lTail.comp computableInPolyTime_normBits))) fun bs => by
  dsimp only [decInt, Function.comp_apply, id_eq]
  cases h : bs.headD false with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show Int.ofNat (evalBits bs.tail) = ((evalBits bs.tail : ℕ) : ℤ) from rfl,
      encIntBin_nat, normBits_eq_encodeBinaryNat]
  | true => simp only [↓reduceIte, encIntBin_negSucc, normBits_eq_encodeBinaryNat]
private def decPair {α β : Type} (d₁ : List Bool → α) (d₂ : List Bool → β) (bs : List Bool) :
    α × β := (d₁ (rawFst bs), d₂ (rawSnd bs))
private lemma decPair_enc {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    {d₁ : List Bool → α} {d₂ : List Bool → β} (h₁ : ∀ a, d₁ (e₁ a) = a)
    (h₂ : ∀ b, d₂ (e₂ b) = b) (p : α × β) : decPair d₁ d₂ (encPair e₁ e₂ p) = p := by
  simp only [decPair, encPair_eq, rawFst_frame2, rawSnd_frame2, h₁, h₂]
private lemma pt_decPair {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    {d₁ : List Bool → α} {d₂ : List Bool → β} (h₁ : PTime idB e₁ d₁) (h₂ : PTime idB e₂ d₂) :
    PTime idB (encPair e₁ e₂) (decPair d₁ d₂) := ep_prod (pt_rawFst.comp h₁) (pt_rawSnd.comp h₂)
private def decList {α : Type} (d : List Bool → α) (bs : List Bool) : List α :=
  (List.range (rawLen bs)).map fun k => d (rawFst (rawDrop bs k).tail)
private lemma decList_enc {α : Type} {e : α ↪ List Bool} {d : List Bool → α}
    (hd : ∀ a, d (e a) = a) (l : List α) : decList d (encList e l) = l := by
  refine List.ext_getElem (by simp [decList, rawLen_encList]) fun i hi _ => ?_
  have hi' : i < l.length := by simpa [decList, rawLen_encList] using hi
  simp only [decList, List.getElem_map, List.getElem_range, rawDrop_encList]
  rw [List.drop_eq_getElem_cons hi', encList_cons, List.tail_cons, rawFst_frame2, hd]
private lemma pt_decList {α : Type} {e : α ↪ List Bool} {d : List Bool → α} (hd : PTime idB e d) :
    PTime idB (encList e) (decList d) :=
  el_build pt_rawLen (((pt_rawDrop.comp lTail).comp pt_rawFst).comp hd)
section Proj
variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
private lemma pt_p1 (h : ∀ x, ∃ r, ea x = frame2 (eb (f x)) ++ r) : PTime ea eb f :=
  pt_rawFst.reencode fun x => let ⟨_, hx⟩ := h x; by rw [hx, rawFst_frame2]
private lemma pt_p2 (h : ∀ x, ∃ a r, ea x = frame2 a ++ (frame2 (eb (f x)) ++ r)) : PTime ea eb f :=
  (pt_rawSnd.comp pt_rawFst).reencode fun x =>
    let ⟨_, _, hx⟩ := h x; by simp [hx, rawSnd_frame2, rawFst_frame2]
private lemma pt_p3 (h : ∀ x, ∃ a b r, ea x = frame2 a ++ (frame2 b ++ (frame2 (eb (f x)) ++ r))) :
    PTime ea eb f := ((pt_rawSnd.comp pt_rawSnd).comp pt_rawFst).reencode fun x =>
  let ⟨_, _, _, hx⟩ := h x; by simp [hx, rawSnd_frame2, rawFst_frame2]
private lemma pt_p4 (h : ∀ x, ∃ a b c r,
    ea x = frame2 a ++ (frame2 b ++ (frame2 c ++ (frame2 (eb (f x)) ++ r)))) : PTime ea eb f :=
  (((pt_rawSnd.comp pt_rawSnd).comp pt_rawSnd).comp pt_rawFst).reencode fun x =>
    let ⟨_, _, _, _, hx⟩ := h x; by simp [hx, rawSnd_frame2, rawFst_frame2]
private lemma pt_p5 (h : ∀ x, ∃ a b c d,
    ea x = frame2 a ++ (frame2 b ++ (frame2 c ++ (frame2 d ++ eb (f x))))) : PTime ea eb f :=
  (((pt_rawSnd.comp pt_rawSnd).comp pt_rawSnd).comp pt_rawSnd).reencode fun x =>
    let ⟨_, _, _, _, hx⟩ := h x; by simp [hx, rawSnd_frame2]
end Proj
private lemma pt_blossom_bid : PTime eB eN Blossom.bid := pt_p1 fun _ => ⟨_, rfl⟩
private lemma pt_blossom_members : PTime eB eNL Blossom.members := pt_p2 fun _ => ⟨_, _, rfl⟩
private lemma pt_blossom_cycle : PTime eB eNL Blossom.cycle := pt_p3 fun _ => ⟨_, _, _, rfl⟩
private lemma pt_blossom_cycleEdges : PTime eB eNPL Blossom.cycleEdges :=
  pt_p4 fun _ => ⟨_, _, _, _, rfl⟩
private lemma pt_blossom_z : PTime eB eIB Blossom.z := pt_p5 fun _ => ⟨_, _, _, _, rfl⟩
private lemma pt_treeNode_pid : PTime eTN eN TreeNode.pid := pt_p1 fun _ => ⟨_, rfl⟩
private lemma pt_treeNode_isOdd : PTime eTN encBool TreeNode.isOdd := pt_p2 fun _ => ⟨_, _, rfl⟩
private lemma pt_treeNode_parent : PTime eTN encOptNat TreeNode.parent :=
  pt_p3 fun _ => ⟨_, _, _, rfl⟩
private lemma pt_treeNode_parentEdge : PTime eTN eNP TreeNode.parentEdge :=
  pt_p4 fun _ => ⟨_, _, _, _, rfl⟩
private lemma pt_treeNode_root : PTime eTN eN TreeNode.root := pt_p5 fun _ => ⟨_, _, _, _, rfl⟩
private lemma pt_state_matching : PTime eSt eNPL EdmondsState.matching := pt_p1 fun _ => ⟨_, rfl⟩
private lemma pt_state_y : PTime eSt eIL EdmondsState.y := pt_p2 fun _ => ⟨_, _, rfl⟩
private lemma pt_state_blossoms : PTime eSt eBL EdmondsState.blossoms :=
  pt_p3 fun _ => ⟨_, _, _, rfl⟩
private lemma pt_state_tree : PTime eSt eTNL EdmondsState.tree := pt_p4 fun _ => ⟨_, _, _, _, rfl⟩
private lemma pt_state_nextBid : PTime eSt eN EdmondsState.nextBid :=
  pt_p5 fun _ => ⟨_, _, _, _, rfl⟩
private lemma length_encList_elem_le {α : Type} (e : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (e a).length ≤ (encList e l).length := by
  rw [length_encList_le_sum]
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h'
    · omega
    · have := ih h'; omega
private lemma length_encList_bound {α : Type} (e : α ↪ List Bool) (l : List α) {b : ℕ}
    (hb : ∀ a ∈ l, (e a).length ≤ b) : (encList e l).length ≤ l.length * (2 * b + 3) + 1 := by
  rw [length_encList_le_sum]
  have : ∀ xs : List α, (∀ a ∈ xs, (e a).length ≤ b) →
      (xs.map fun x => 2 * (e x).length + 3).sum ≤ xs.length * (2 * b + 3) := fun xs => by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := h x (by simp); have hxs := ih fun a ha => h a (List.mem_cons_of_mem x ha)
      have hmul : (xs.length + 1) * (2 * b + 3) = xs.length * (2 * b + 3) + (2 * b + 3) :=
        Nat.succ_mul _ _
      omega
  have := this l hb; omega
private lemma length_encPair_eq {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β) :
    (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 2 + (e₂ p.2).length := by
  rw [encPair_eq, List.length_append, length_frame2]
private lemma pt_intList_sum : PTime eIL eIB List.sum := by
  let posPart : ℤ → ℕ | .ofNat n => n | .negSucc _ => 0
  let negPart : ℤ → ℕ | .ofNat _ => 0 | .negSucc n => n + 1
  have hpos : PTime eIB encodeBinaryNat posPart := (cIte lHead (pconst []) lTail).reencode fun z =>
    by cases z with
      | ofNat n => rw [encIntBin_ofNat]; simp [posPart]
      | negSucc n => rw [encIntBin_negSucc]; simp [posPart]
  have hneg : PTime eIB encodeBinaryNat negPart := (cIte lHead (lTail.comp pt_raw_succ)
    (pconst [])).reencode fun z => by cases z with
      | ofNat n => rw [encIntBin_ofNat]; simp [negPart]
      | negSucc n => rw [encIntBin_negSucc]; simp [negPart, evalBits_encodeBinaryNat]
  have hsumMap : ∀ f : ℤ → ℕ, PTime eIB encodeBinaryNat f →
      PTime eIL encodeBinaryNat (fun l => (l.map f).sum) := fun f hf =>
    ((computableInPolyTime_build_binNatList (el_len eIB) ((el_getD eIB 0).comp hf)).comp
      computableInPolyTime_sum_binNatList).of_eq fun l => by
        simp only [Function.comp_apply]; congr 1
        exact List.ext_getElem (by simp) fun i hi _ => by
          have hi' : i < l.length := by simpa using hi
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi']
  have hnat2int : PTime encodeBinaryNat eIB Int.ofNat :=
    (pcons (pconst false) (cId _)).reencode encIntBin_nat
  exact (pt_int_sub ((hsumMap posPart hpos).comp hnat2int)
    ((hsumMap negPart hneg).comp hnat2int)).of_eq fun l => by
    simp only [Function.comp_apply]; induction l with | nil => simp | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons, Int.ofNat_eq_natCast, Nat.cast_add] at ih ⊢
      have hz : (posPart z : ℤ) - (negPart z : ℤ) = z := by
        cases z with
        | ofNat n => simp [posPart, negPart] | negSucc n => simp [posPart, negPart]; omega
      omega
private lemma pt_listMinInt : PTime (eP eIL eIB) eIB
    (fun p : List ℤ × ℤ => listMinInt p.1 p.2) := by
  exact (opt_getD (el_find? (pfst (ea := eIL) (eb := eIB))
    (el_all (pfst.comp pfst) (pt_int_le (pfst.comp psnd) psnd))) psnd).of_eq fun ⟨l, d⟩ => by
    change (l.find? (fun x => l.all fun y => decide (x ≤ y))).getD d = listMinInt l d
    cases l with | nil => rfl | cons a as =>
      have hgen : ∀ (xs : List ℤ) (acc : ℤ), (xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs) ∧
          xs.foldl min acc ≤ acc ∧ ∀ y ∈ xs, xs.foldl min acc ≤ y := fun xs => by
        induction xs with
        | nil => intro _; exact ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
        | cons b bs ih =>
          intro acc; obtain ⟨hmem, hle1, hle2⟩ := ih (min acc b); simp only [List.foldl_cons]
          refine ⟨?_, hle1.trans (min_le_left _ _), fun y hy =>
            (List.mem_cons.mp hy).elim (fun h => h ▸ hle1.trans (min_le_right _ _)) (hle2 y)⟩
          rcases hmem with heq | hbm
          · by_cases hab : acc ≤ b
            · exact Or.inl (by rw [heq, min_eq_left hab])
            · exact Or.inr (by rw [heq, min_eq_right (le_of_not_ge hab)]; simp)
          · exact Or.inr (List.mem_cons_of_mem b hbm)
      obtain ⟨h1, h2, h3⟩ := hgen as a
      have hmem : as.foldl min a ∈ a :: as := List.mem_cons.mpr h1
      have hle : ∀ y ∈ a :: as, as.foldl min a ≤ y := fun y hy =>
        (List.mem_cons.mp hy).elim (fun h => h ▸ h2) (h3 y)
      cases hf : (a :: as).find? (fun x => (a :: as).all fun y => decide (x ≤ y)) with
      | none =>
        exact absurd (List.all_eq_true.mpr fun y hy => decide_eq_true (hle y hy))
          (List.find?_eq_none.mp hf _ hmem)
      | some m =>
        have h1' : m ≤ as.foldl min a := of_decide_eq_true (List.all_eq_true.mp
          (List.find?_some (p := fun x => (a :: as).all fun y => decide (x ≤ y)) hf) _ hmem)
        simpa [listMinInt] using le_antisymm h1' (hle m (List.mem_of_find?_eq_some hf))
private lemma pt_foldlMaxZero : PTime eIL eIB (fun W : List ℤ => W.foldl max 0) := by
  have hneg : PTime eIB eIB (fun z : ℤ => -z) :=
    (pt_int_sub (pconst (0 : ℤ)) (cId eIB)).of_eq fun _ => by simp
  have hne_or : ∀ (xs : List ℤ) (a : ℤ), -(xs.map (- ·)).foldl min (-a) = xs.foldl max a :=
    fun xs => by induction xs with | nil => intro _; simp | cons x xs ih =>
      intro a; simp only [List.map_cons, List.foldl_cons, ← ih (max a x)]; congr 2; omega
  exact (((el_cons (pconst (0 : ℤ)) (el_map (cId eIL) (psnd.comp hneg))).prodMk
    (pconst (0 : ℤ))).comp pt_listMinInt |>.comp hneg).of_eq fun W => by
    simpa [listMinInt] using hne_or W 0

/-! ### Part 1: Basic lookup, slack, and forest primitives -/
private lemma pt_canonEdge : PTime (eP eN eN) eNP (fun p : ℕ × ℕ => canonEdge p.1 p.2) :=
  (cIte pt_nat_le (ep_prod pfst psnd) (ep_prod psnd pfst)).of_eq fun p => by
    by_cases h : p.1 ≤ p.2 <;> simp [canonEdge, h]
private lemma pt_swapPair : PTime eNP eNP swapPair := ep_prod (ep_snd eN eN) (ep_fst eN eN)
private lemma pt_div2Nonneg : PTime eIB eIB div2Nonneg :=
  ((((pt_of_intBin.comp computableInPolyTime_toNat_int).prodMk (pconst 1)).comp
    computableInPolyTime_shiftRight_unary).comp
    (computableInPolyTime_natCast_int.comp pt_to_intBin)).of_eq fun z => by
    simp [div2Nonneg, Nat.shiftRight_eq_div_pow]
private lemma pt_wGet : PTime (eP (eP uU eIL) eNP)
      eIB (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => wGet p.1.1 p.1.2 p.2.1 p.2.2) :=
  el_getD_bin (0 : ℤ) (pfst.comp psnd)
    ((((psnd.comp (ep_fst eN eN)).prodMk ((pfst.comp pfst).comp pt_u2b)).comp
      pt_nat_mul).prodMk (psnd.comp (ep_snd eN eN)) |>.comp pt_nat_add)

/-- Evaluating `matchingTotalWeight N W M` lies in polynomial time. -/
theorem computableInPolyTime_matchingTotalWeight :
    MultiTapePolyTime (fun p : (ℕ × List ℤ) × List (ℕ × ℕ) => matchingTotalWeight p.1.1 p.1.2 p.2)
      (encPair (encPair PaperLib.Computability.encUnary encIntList) encNatPairList) encIntBin := by
  have hU : HasCslibEncoding uU encU := inferInstance
  have hNW : PTime (encPair (encPair encU eIL) eNPL) (eP uU eIL) (fun p => p.1) :=
    (ep_fst _ _).comp (((ep_fst encU eIL).comp hU.of_cslib).prodMk (ep_snd encU eIL))
  exact (el_map (ep_snd (encPair encU eIL) eNPL)
    (((pfst.comp hNW).prodMk psnd).comp pt_wGet)).comp pt_intList_sum
private lemma pt_blossomDualSum : PTime (eP eBL eNP) eIB
    (fun p : List Blossom × (ℕ × ℕ) => blossomDualSum p.1 p.2.1 p.2.2) :=
  (el_map (el_filter pfst
    ((el_mem (psnd.comp pt_blossom_members) ((pfst.comp psnd).comp (ep_fst eN eN))).and
     (el_mem (psnd.comp pt_blossom_members) ((pfst.comp psnd).comp (ep_snd eN eN)))))
    (psnd.comp pt_blossom_z)).comp pt_intList_sum
private lemma pt_slack : PTime (eP (eP (eP uU eIL) eSt) eNP) eIB
    (fun p : ((ℕ × List ℤ) × EdmondsState) × (ℕ × ℕ) =>
      slack p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
  let eIn := eP (eP (eP uU eIL) eSt) eNP
  have hst : PTime eIn eSt (fun p => p.1.2) := pfst.comp psnd
  have hy := hst.comp pt_state_y; have hB := hst.comp pt_state_blossoms
  have huv : PTime eIn eNP (fun p => p.2) := psnd
  exact pt_int_sub (pt_int_add (pt_int_add (el_getD_bin (0 : ℤ) hy (huv.comp (ep_fst eN eN)))
      (el_getD_bin (0 : ℤ) hy (huv.comp (ep_snd eN eN)))) ((hB.prodMk huv).comp pt_blossomDualSum))
    (((pfst.comp pfst).prodMk huv).comp pt_wGet)
private lemma pt_surfaceBlossom? : PTime (eP eBL eN) (encOption eB)
    (fun p : List Blossom × ℕ => surfaceBlossom? p.1 p.2) :=
  el_find? (el_reverse pfst) (el_mem (psnd.comp pt_blossom_members) (pfst.comp psnd))
private lemma pt_surface : PTime (eP eBL eN) eN (fun p : List Blossom × ℕ => surface p.1 p.2) :=
  opt_elim pt_surfaceBlossom? psnd (psnd.comp pt_blossom_bid)
private lemma pt_membersOf : PTime (eP (eP uU eBL) eN) eNL
    (fun p : (ℕ × List Blossom) × ℕ => membersOf p.1.1 p.1.2 p.2) := by
  let eIn := eP (eP uU eBL) eN
  have hN : PTime eIn eN (fun p => p.1.1) := (pfst.comp pfst).comp pt_u2b
  have hB : PTime eIn eBL (fun p => p.1.2) := pfst.comp psnd
  exact (cIte ((psnd.prodMk hN).comp pt_nat_lt) (el_cons psnd (pconst []))
    (opt_elim (el_find? hB (pt_beq (psnd.comp pt_blossom_bid) (pfst.comp psnd))) (pconst [])
      (psnd.comp pt_blossom_members))).of_eq fun p => by
        by_cases h : p.2 < p.1.1 <;> simp [membersOf, h]
private lemma pt_treeNode? : PTime (eP eTNL eN) (encOption eTN)
    (fun p : List TreeNode × ℕ => treeNode? p.1 p.2) :=
  el_find? pfst (pt_beq (psnd.comp pt_treeNode_pid) (pfst.comp psnd))
private lemma pt_isEven : PTime (eP eTNL eN) eBool (fun p : List TreeNode × ℕ => isEven p.1 p.2) :=
  opt_elim pt_treeNode? (pconst false) ((psnd.comp pt_treeNode_isOdd).comp pt_eb2b).not
private lemma pt_isOdd : PTime (eP eTNL eN) eBool (fun p : List TreeNode × ℕ => isOdd p.1 p.2) :=
  opt_elim pt_treeNode? (pconst false) ((psnd.comp pt_treeNode_isOdd).comp pt_eb2b)
private lemma pt_isUnlabeled : PTime (eP eTNL eN) eBool
    (fun p : List TreeNode × ℕ => isUnlabeled p.1 p.2) := (opt_isSome pt_treeNode?).not
private lemma pt_surfaceMate? : PTime (eP (eP eBL eNPL) eN) (encOption (encPair eN eNP))
    (fun p : (List Blossom × List (ℕ × ℕ)) × ℕ => surfaceMate? p.1.1 p.1.2 p.2) := by
  let eIn := eP (eP eBL eNPL) eN; let eQ := eP eIn eNP
  have hM : PTime eIn eNPL (fun p => p.1.2) := pfst.comp psnd
  have hB : PTime eQ eBL (fun q => q.1.1.1) := (pfst.comp pfst).comp pfst
  have hp : PTime eQ eN (fun q => q.1.2) := pfst.comp psnd
  have he1 : PTime eQ eN (fun q => q.2.1) := psnd.comp (ep_fst eN eN)
  have he2 : PTime eQ eN (fun q => q.2.2) := psnd.comp (ep_snd eN eN)
  have hs1 := (hB.prodMk he1).comp pt_surface; have hs2 := (hB.prodMk he2).comp pt_surface
  have hfind := el_find? hM (((pt_beq hs1 hp).and (pt_bne hs2 hp)).or
    ((pt_beq hs2 hp).and (pt_bne hs1 hp)))
  exact (opt_elim hfind (pconst none) (opt_some (cIte (pt_beq hs1 hp)
    (ep_prod hs2 (ep_prod he1 he2)) (ep_prod hs1 (ep_prod he2 he1))))).of_eq fun p => by
    dsimp only [Function.comp_apply, surfaceMate?]
    cases p.1.2.find? fun e => (surface p.1.1 e.1 == p.2 && surface p.1.1 e.2 != p.2) ||
      (surface p.1.1 e.2 == p.2 && surface p.1.1 e.1 != p.2) <;> rfl
private lemma pt_surfaceIds : PTime (eP uU eBL) eNL
    (fun p : ℕ × List Blossom => surfaceIds p.1 p.2) := by
  have hrange : PTime (eP uU eBL) eNL (fun p => List.range p.1) :=
    (el_build pfst (psnd.comp pt_u2b)).of_eq fun _ => by simp
  have hdedup : PTime eNL eNL (fun L : List ℕ => L.foldl (fun acc x =>
      if decide (x ∈ acc) then acc else acc ++ [x]) []) := by
    have hstep : PTime (eP eNL uU) eNL (fun q : List ℕ × ℕ =>
        if !decide (q.1.getD q.2 0 ∈ q.1.take q.2) then [q.1.getD q.2 0] else []) :=
      cIte (el_mem (el_take pfst psnd) (el_getD eN 0)).not
        (el_cons (el_getD eN 0) (pconst [])) (pconst [])
    exact (el_flatMapRange (el_len eN) hstep).of_eq fun L => by
      have hgen : ∀ (xs acc : List ℕ), xs.foldl (fun a x => if decide (x ∈ a) then a else a ++ [x])
          acc = acc ++ (List.range xs.length).flatMap fun i =>
            if !decide (xs.getD i 0 ∈ acc ++ xs.take i) then [xs.getD i 0] else [] := fun xs => by
        induction xs with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; rw [List.foldl_cons, List.length_cons, List.range_succ_eq_map,
            List.flatMap_cons, List.flatMap_map, List.getD_cons_zero, List.take_zero,
            List.append_nil]
          by_cases hx : x ∈ acc
          · simp only [hx, decide_true, ↓reduceIte, Bool.not_true, ih acc]
            congr 1; refine List.flatMap_congr fun i _ => ?_
            by_cases ha : xs.getD i 0 ∈ acc <;> by_cases ht : xs.getD i 0 ∈ xs.take i <;>
              by_cases he : xs.getD i 0 = x <;> simp_all
          · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
              List.singleton_append, ih (acc ++ [x]), List.append_assoc]; rfl
      simpa using (hgen L []).symm
  exact (el_map hrange (((pfst.comp psnd).prodMk psnd).comp pt_surface)).comp hdedup
private lemma pt_initTree : PTime (eP (eP uU eNPL) eBL) eTNL
    (fun p : (ℕ × List (ℕ × ℕ)) × List Blossom => initTree p.1.1 p.1.2 p.2) := by
  let eIn := eP (eP uU eNPL) eBL; have hN : PTime eIn uU (fun p => p.1.1) := pfst.comp pfst
  have hM : PTime eIn eNPL (fun p => p.1.2) := pfst.comp psnd
  have hB : PTime eIn eBL (fun p => p.2) := psnd
  exact el_map (el_filter ((hN.prodMk hB).comp pt_surfaceIds) (opt_isSome ((((pfst.comp hB).prodMk
    (pfst.comp hM)).prodMk psnd).comp pt_surfaceMate?)).not)
    (pt_treeNode_mk psnd (pconst false) (pconst none) (pconst (0, 0)) psnd)
private lemma pt_pathStep : PTime (eP eTNL eNL) eNL
    (fun p : List TreeNode × List ℕ => pathStep p.1 p.2) := by
  let eIn := eP eTNL eNL; have htree : PTime eIn eTNL (fun p => p.1) := pfst
  have hacc : PTime eIn eNL (fun p => p.2) := psnd
  have hpar := opt_elim ((htree.prodMk ((hacc.prodMk (pconst 0)).comp (el_getD eN 0))).comp
    pt_treeNode?) (pconst none) (psnd.comp pt_treeNode_parent)
  exact (cIte (peq (hacc.comp (el_len eN)) (pconst 0)) (pconst [])
    (opt_elim hpar hacc (el_cons psnd (pfst.comp hacc)))).of_eq fun ⟨tree, acc⟩ => by
    cases acc with | nil => simp [pathStep] | cons cur rest =>
      dsimp only [Function.comp_apply, pathStep, List.head?_cons, List.getD_cons_zero]
      simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      cases h : treeNode? tree cur with
      | none => simp [h]
      | some tn => cases hp : tn.parent <;> simp [h, hp]
private lemma pt_pathFromRoot : PTime (eP (eP uU eTNL) eN) eNL
    (fun p : (ℕ × List TreeNode) × ℕ => pathFromRoot p.1.1 p.1.2 p.2) := by
  let eIn := eP (eP uU eTNL) eN; have hN : PTime eIn uU (fun p => p.1.1) := pfst.comp pfst
  have htree : PTime eIn eTNL (fun p => p.1.2) := pfst.comp psnd
  have hv : PTime eIn eN (fun p => p.2) := psnd
  have hstep : PTime (eP (eP eIn uU) eNL) eNL
      (fun q : (((ℕ × List TreeNode) × ℕ) × ℕ) × List ℕ => pathStep q.1.1.1.2 q.2) :=
    (((pfst.comp pfst).comp htree).prodMk psnd).comp pt_pathStep
  have hiter := pt_iter_dec (pt_decList pt_decNat) (decList_enc decNat_enc)
    hN (el_cons hv (pconst [])) hstep
    (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 5 * Polynomial.X + Polynomial.C 5)
    fun p j hj => by
      have hlen_rec : ∀ k, (Nat.rec (motive := fun _ => List ℕ) [p.2]
          (fun _ acc => pathStep p.1.2 acc) k).length ≤ k + 1 ∧
          ∀ v ∈ Nat.rec (motive := fun _ => List ℕ) [p.2] (fun _ acc => pathStep p.1.2 acc) k,
            (eN v).length ≤ (eTNL p.1.2).length + (eN p.2).length := fun k => by
        induction k with
        | zero => exact ⟨le_rfl, fun v hv => by rw [List.mem_singleton.mp hv]; omega⟩
        | succ k ih =>
          dsimp only at ih ⊢
          set xs : List ℕ := Nat.rec (motive := fun _ => List ℕ) [p.2]
            (fun _ acc => pathStep p.1.2 acc) k
          have ih1 : xs.length ≤ k + 1 := ih.1
          have ih2 : ∀ v ∈ xs, (eN v).length ≤ (eTNL p.1.2).length + (eN p.2).length := ih.2
          change (pathStep p.1.2 xs).length ≤ _ ∧ ∀ v ∈ pathStep p.1.2 xs, _; dsimp only [pathStep]
          cases hh : xs.head? with
          | none => exact ⟨by simp, fun _ h => by cases h⟩
          | some cur =>
            dsimp only; cases ht : treeNode? p.1.2 cur with
            | none => exact ⟨by simp; omega, ih2⟩
            | some tn =>
              dsimp only [Option.bind_some]; cases hp : tn.parent with
              | none => exact ⟨by simp; omega, ih2⟩
              | some par =>
                refine ⟨by simp; omega, fun v hv => ?_⟩
                rcases List.mem_cons.mp hv with rfl | hv'
                · have htn_le := length_encList_elem_le eTN (List.mem_of_find?_eq_some ht)
                  have hpar_le : (eN v).length ≤ (eTN tn).length := by
                    change _ ≤ (frame2 (eN tn.pid) ++ (frame2 (encBool tn.isOdd) ++
                      (frame2 (encOptNat tn.parent) ++ (frame2 (eNP tn.parentEdge) ++
                        eN tn.root)))).length
                    simp only [List.length_append, length_frame2, hp, encOptNat, encOption_some,
                      List.length_cons]; dsimp only [eN]; omega
                  change (eTN tn).length ≤ (eTNL p.1.2).length at htn_le; omega
                · exact ih2 v hv'
      obtain ⟨h1, h2⟩ := hlen_rec j; have hbound := length_encList_bound eN _ h2
      have hj' : j ≤ p.1.1 := hj
      have hL : (eIn p).length = p.1.1 + (eTNL p.1.2).length + (eN p.2).length := by
        simp [eIn, unaryUnit_def, add_assoc]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      calc (eNL _).length ≤ (j + 1) * (2 * ((eTNL p.1.2).length + (eN p.2).length) + 3) + 1 :=
            hbound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) 1)
        _ ≤ ((eIn p).length + 1) * (2 * (eIn p).length + 3) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
        _ ≤ 4 * (eIn p).length * (eIn p).length + 5 * (eIn p).length + 5 := by nlinarith
  exact hiter.of_eq fun p => by
    have hrec : ∀ k, Nat.rec [p.2] (fun _ acc => pathStep p.1.2 acc) k =
        (pathStep p.1.2)^[k] [p.2] := fun k => by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ← ih]
    exact hrec p.1.1
private lemma pt_commonPrefixLen : PTime (eP eNL eNL) uU
      (fun p : List ℕ × List ℕ => commonPrefixLen p.1 p.2) := by
  let eIn := eP eNL eNL; have hl1 : PTime eIn eNL (fun p => p.1) := pfst
  have hl2 : PTime eIn eNL (fun p => p.2) := psnd
  exact (hl1.comp (el_len eN)).count_lt ((plt psnd ((pfst.comp hl2).comp (el_len eN))).and
    ((padd psnd (pconst 1)).forall_lt
      (pt_beq (((pfst.comp (pfst.comp hl1)).prodMk psnd).comp (el_getD eN 0))
        (((pfst.comp (pfst.comp hl2)).prodMk psnd).comp (el_getD eN 0)))))
private lemma pt_rotateLeft {α : Type} [Inhabited α] (e : α ↪ List Bool) :
    PTime (eP (encList e) uU) (encList e) (fun p : List α × ℕ => rotateLeft p.1 p.2) :=
  el_append (el_drop pfst psnd) (el_take pfst psnd)

/-! ### Part 2: Atomic primal-dual transitions (`expand`, `grow`, `shrink`, `augment`, `dual`) -/
private lemma pt_expandStep : PTime (eP (eP uU eSt) (eP eB eTN)) eSt
    (fun p : (ℕ × EdmondsState) × (Blossom × TreeNode) => expandStep p.1.1 p.1.2 p.2.1 p.2.2) := by
  let eIn := eP (eP uU eSt) (eP eB eTN); have hN : PTime eIn uU (fun p => p.1.1) := pfst.comp pfst
  have hst : PTime eIn eSt (fun p => p.1.2) := pfst.comp psnd
  have hB : PTime eIn eB (fun p => p.2.1) := psnd.comp pfst
  have htnB : PTime eIn eTN (fun p => p.2.2) := psnd.comp psnd
  have hcyc := hB.comp pt_blossom_cycle; have hce := hB.comp pt_blossom_cycleEdges
  have hL := hcyc.comp (el_len eN); have hbid := hB.comp pt_blossom_bid
  have hj := el_findRange hL (el_mem ((((pfst.comp hN).prodMk
    ((pfst.comp hst).comp pt_state_blossoms)).prodMk (((pfst.comp hcyc).prodMk psnd).comp
    (el_getD eN 0))).comp pt_membersOf) ((pfst.comp (htnB.comp pt_treeNode_parentEdge)).comp
    (ep_fst eN eN)))
  have hc0 := (hcyc.prodMk (pconst 0)).comp (el_getD eN 0)
  have h2t := pmul (pconst 2) (psnd (ea := eIn) (eb := uU))
  have hcycT : PTime (eP eIn uU) eNL _ := pfst.comp hcyc
  have hceT : PTime (eP eIn uU) eNPL _ := pfst.comp hce
  have hrtT : PTime (eP eIn uU) eN _ := pfst.comp (htnB.comp pt_treeNode_root)
  have hcE1 := (hcycT.prodMk (padd h2t (pconst 1))).comp (el_getD eN 0)
  have hidx := padd (pfst.comp hj) h2t
  have hcE2 := (hcycT.prodMk (padd hidx (pconst 1))).comp (el_getD eN 0)
  have heven := el_flatMapRange (pdiv hj (pconst 2)) (el_cons (pt_treeNode_mk hcE1 (pconst false)
      (opt_some ((hcycT.prodMk (padd h2t (pconst 2))).comp (el_getD eN 0)))
      ((hceT.prodMk (padd h2t (pconst 1))).comp (el_getD eNP (0, 0))) hrtT) (el_cons
      (pt_treeNode_mk ((hcycT.prodMk h2t).comp (el_getD eN 0)) (pconst true) (opt_some hcE1)
        ((hceT.prodMk h2t).comp (el_getD eNP (0, 0))) hrtT) (pconst [])))
  have hodd := el_flatMapRange (psub (pdiv hL (pconst 2)) (pdiv hj (pconst 2))) (el_cons
      (pt_treeNode_mk hcE2 (pconst false) (opt_some ((hcycT.prodMk hidx).comp (el_getD eN 0)))
        (((hceT.prodMk hidx).comp (el_getD eNP (0, 0))).comp pt_swapPair) hrtT) (el_cons
      (pt_treeNode_mk ((hcycT.prodMk (pmod (padd hidx (pconst 2)) (pfst.comp hL))).comp
        (el_getD eN 0)) (pconst true) (opt_some hcE2) (((hceT.prodMk (padd hidx (pconst 1))).comp
        (el_getD eNP (0, 0))).comp pt_swapPair) hrtT) (pconst [])))
  exact (pt_state_mk (hst.comp pt_state_matching) (hst.comp pt_state_y)
    (el_filter (hst.comp pt_state_blossoms) (pt_bne (psnd.comp pt_blossom_bid) (pfst.comp hbid)))
    (el_append (el_map (el_filter (hst.comp pt_state_tree) (pt_bne (psnd.comp pt_treeNode_pid)
      (pfst.comp hbid))) (cIte (pt_beq (psnd.comp pt_treeNode_parent) (opt_some (pfst.comp hbid)))
      (pt_treeNode_mk (psnd.comp pt_treeNode_pid) (psnd.comp pt_treeNode_isOdd)
        (opt_some (pfst.comp hc0)) (psnd.comp pt_treeNode_parentEdge) (psnd.comp pt_treeNode_root))
      psnd)) (el_cons (pt_treeNode_mk ((hcyc.prodMk hj).comp (el_getD eN 0)) (pconst true)
      (htnB.comp pt_treeNode_parent) (htnB.comp pt_treeNode_parentEdge)
      (htnB.comp pt_treeNode_root))
      (cIte (peq (pmod hj (pconst 2)) (pconst 0)) heven hodd))) (hst.comp pt_state_nextBid)).of_eq
    fun p => by
      by_cases hmod : ((List.range p.2.1.cycle.length).find? fun idx =>
        decide (p.2.2.parentEdge.1 ∈ membersOf p.1.1 p.1.2.blossoms
          (p.2.1.cycle.getD idx 0))).getD 0 % 2 = 0 <;> simp [expandStep]
private lemma pt_growStep : PTime (eP eSt (eP eNP (eP eNP (eP eN (eP eNP eN))))) eSt
    (fun p : EdmondsState × ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × (ℕ × ℕ) × ℕ)) => growStep p.1 p.2.1.1
      p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2.1.1 p.2.2.2.2.1.2 p.2.2.2.2.2) := by
  let eG := eP eSt (eP eNP (eP eNP (eP eN (eP eNP eN))))
  have hst : PTime eG eSt (fun p => p.1) := pfst; have ht1 : PTime eG _ (fun p => p.2) := psnd
  have ht2 := ht1.comp psnd; have ht3 := ht2.comp psnd; have ht4 := ht3.comp psnd
  have hpq := ht2.comp pfst; have hrt := ht4.comp psnd
  exact pt_state_mk (hst.comp pt_state_matching) (hst.comp pt_state_y) (hst.comp pt_state_blossoms)
    (el_append (hst.comp pt_state_tree) (el_cons (pt_treeNode_mk (hpq.comp (ep_snd eN eN))
      (pconst true) (opt_some (hpq.comp (ep_fst eN eN))) ((ht1.comp pfst).comp pt_swapPair) hrt)
      (el_cons (pt_treeNode_mk (ht3.comp pfst) (pconst false) (opt_some (hpq.comp (ep_snd eN eN)))
        ((ht4.comp pfst).comp pt_swapPair) hrt) (pconst [])))) (hst.comp pt_state_nextBid)
private lemma pt_shrinkStep : PTime (eP (eP uU eSt) (eP eNP eNP)) eSt
      (fun p : (ℕ × EdmondsState) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        shrinkStep p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let eIn := eP (eP uU eSt) (eP eNP eNP); have hN : PTime eIn uU (fun p => p.1.1) := pfst.comp pfst
  have hst : PTime eIn eSt (fun p => p.1.2) := pfst.comp psnd
  have htree := hst.comp pt_state_tree; have hblos := hst.comp pt_state_blossoms
  have huv : PTime eIn eNP (fun p => p.2.1) := psnd.comp pfst
  have hpq : PTime eIn eNP (fun p => p.2.2) := psnd.comp psnd
  have hp := hpq.comp (ep_fst eN eN); have hq := hpq.comp (ep_snd eN eN)
  have hpathP := ((hN.prodMk htree).prodMk hp).comp pt_pathFromRoot
  have hpathQ := ((hN.prodMk htree).prodMk hq).comp pt_pathFromRoot
  have hcp1 := psub ((hpathP.prodMk hpathQ).comp pt_commonPrefixLen) (pconst 1)
  have harmP := el_drop hpathP hcp1; have harmQ := el_drop hpathQ hcp1
  have hlca := cIte (peq (harmP.comp (el_len eN)) (pconst 0)) hp
    ((harmP.prodMk (pconst 0)).comp (el_getD eN 0))
  have hrevQ := el_reverse (el_drop harmQ (pconst 1)); have hcyc := el_append harmP hrevQ
  have hpe_n : PTime (eP eIn eN) eNP (fun q => (treeNode? q.1.1.2.tree q.2).elim (0, 0)
      TreeNode.parentEdge) := opt_elim (((pfst.comp htree).prodMk psnd).comp pt_treeNode?)
    (pconst (0, 0)) (psnd.comp pt_treeNode_parentEdge)
  have hcycEdges := el_append (el_append (el_map (el_drop harmP (pconst 1))
    (hpe_n.comp pt_swapPair)) (el_cons huv (pconst []))) (el_map hrevQ hpe_n)
  have hmems := el_flatMap hcyc
    ((((pfst.comp hN).prodMk (pfst.comp hblos)).prodMk psnd).comp pt_membersOf)
  have hnewBid := hst.comp pt_state_nextBid
  have htnLca := opt_getD ((htree.prodMk hlca).comp pt_treeNode?)
    (pt_treeNode_mk hlca (pconst false) (pconst none) (pconst (0, 0)) hlca)
  have hisNone := (opt_isSome (htnLca.comp pt_treeNode_parent)).not
  have hkept := el_map (el_filter htree (el_mem (pfst.comp hcyc) (psnd.comp pt_treeNode_pid)).not)
    (pt_treeNode_mk (psnd.comp pt_treeNode_pid) (psnd.comp pt_treeNode_isOdd)
      (opt_elim (psnd.comp pt_treeNode_parent) (pconst none)
        (cIte (el_mem ((pfst.comp pfst).comp hcyc) psnd)
          (opt_some ((pfst.comp pfst).comp hnewBid)) (opt_some psnd)))
      (psnd.comp pt_treeNode_parentEdge) (cIte ((pt_beq (psnd.comp pt_treeNode_root)
        (pfst.comp hlca)).and (pfst.comp hisNone))
        (pfst.comp hnewBid) (psnd.comp pt_treeNode_root)))
  exact (pt_state_mk (hst.comp pt_state_matching) (hst.comp pt_state_y)
    (el_append hblos (el_cons (pt_blossom_mk hnewBid hmems hcyc hcycEdges (pconst (0 : ℤ)))
      (pconst []))) (el_append hkept (el_cons (pt_treeNode_mk hnewBid (pconst false)
      (htnLca.comp pt_treeNode_parent) (htnLca.comp pt_treeNode_parentEdge)
      (cIte hisNone hnewBid (htnLca.comp pt_treeNode_root))) (pconst [])))
    (hnewBid.comp pt_nat_succ)).of_eq fun p => by
    dsimp only [Function.comp_apply, id_eq, shrinkStep]
    have hhead : ∀ (l : List ℕ) (d : ℕ), (if decide (l.length = 0) = true then d else l.getD 0 0) =
      l.getD 0 d := fun l d => by cases l <;> simp
    have hn : ∀ o : Option ℕ, (!o.isSome) = o.isNone := fun o => by cases o <;> rfl
    have hpar : ∀ (o : Option ℕ) (P : ℕ → Bool) (b : ℕ),
        (o.elim none fun par => if P par = true then some b else some par) =
        (match o with | some par => if P par = true then some b else some par | none => none) :=
      fun o _ _ => by cases o <;> rfl
    simp only [hhead, hn, hpar, Nat.succ_eq_add_one, Prod.mk.eta]; rfl
private lemma pt_armAugmentData : PTime (eP (eP eTNL eNL) eN) (encPair eNPL (encPair eNPL eNPL))
      (fun p : (List TreeNode × List ℕ) × ℕ => armAugmentData p.1.1 p.1.2 p.2) := by
  let eIn := eP (eP eTNL eNL) eN; have htree : PTime eIn eTNL (fun p => p.1.1) := pfst.comp pfst
  have hpath : PTime eIn eNL (fun p => p.1.2) := pfst.comp psnd
  have ha := pdiv (hpath.comp (el_len eN)) (pconst 2)
  have h2t := pmul (pconst 2) (psnd (ea := eIn) (eb := uU))
  have hxE := ((pfst.comp hpath).prodMk h2t).comp (el_getD eN 0)
  have hxO := ((pfst.comp hpath).prodMk (padd h2t (pconst 1))).comp (el_getD eN 0)
  have hpe2 := opt_elim
    (((pfst.comp htree).prodMk (((pfst.comp hpath).prodMk (padd h2t (pconst 2))).comp
      (el_getD eN 0))).comp pt_treeNode?) (pconst (0, 0)) (psnd.comp pt_treeNode_parentEdge)
  have hpe1 := opt_elim (((pfst.comp htree).prodMk hxO).comp pt_treeNode?) (pconst (0, 0))
    (psnd.comp pt_treeNode_parentEdge)
  exact ep_prod (el_build ha (((hpe2.comp (ep_fst eN eN)).prodMk
      (hpe2.comp (ep_snd eN eN))).comp pt_canonEdge))
    (ep_prod (el_build ha (((hpe1.comp (ep_fst eN eN)).prodMk
        (hpe1.comp (ep_snd eN eN))).comp pt_canonEdge))
      (el_append (el_flatMapRange ha (el_cons (ep_prod hxE (hpe1.comp (ep_snd eN eN)))
          (el_cons (ep_prod hxO (hpe1.comp (ep_fst eN eN))) (pconst []))))
        (el_cons (ep_prod ((hpath.prodMk (pmul (pconst 2) ha)).comp (el_getD eN 0)) psnd)
          (pconst []))))
private abbrev RebaseAcc := List (ℕ × ℕ) × List (ℕ × ℕ) × List Blossom
private abbrev encRebaseAcc : RebaseAcc ↪ List Bool := encPair eNPL (encPair eNPL eBL)
private def decBlossom (bs : List Bool) : Blossom :=
  let t := decPair decNat (decPair (decList decNat) (decPair (decList decNat)
    (decPair (decList (decPair decNat decNat)) decInt))) bs
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
private lemma decBlossom_enc (B : Blossom) : decBlossom (eB B) = B := by
  have heq : decPair decNat (decPair (decList decNat) (decPair (decList decNat)
      (decPair (decList (decPair decNat decNat)) decInt))) (eB B) =
      (B.bid, B.members, B.cycle, B.cycleEdges, B.z) :=
    decPair_enc decNat_enc (decPair_enc (decList_enc decNat_enc)
      (decPair_enc (decList_enc decNat_enc)
        (decPair_enc (decList_enc (decPair_enc decNat_enc decNat_enc)) decInt_enc))) _
  simp only [decBlossom, heq]
private lemma pt_decBlossom : PTime idB eB decBlossom := cEnc
    (pt_decPair pt_decNat (pt_decPair (pt_decList pt_decNat) (pt_decPair (pt_decList pt_decNat)
        (pt_decPair (pt_decList (pt_decPair pt_decNat pt_decNat)) pt_decInt)))) fun _ => rfl
private lemma pt_rebaseOneBlossom : PTime (eP (eP (eP uU eBL) encRebaseAcc) eB) encRebaseAcc
      (fun p : ((ℕ × List Blossom) × RebaseAcc) × Blossom =>
        rebaseOneBlossom p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let eIn := eP (eP (eP uU eBL) encRebaseAcc) eB; let eQ := eP eIn eNP
  have hN : PTime eIn uU (fun p => p.1.1.1) := (pfst.comp pfst).comp pfst
  have horig : PTime eIn eBL (fun p => p.1.1.2) := (pfst.comp pfst).comp psnd
  have hacc : PTime eIn encRebaseAcc (fun p => p.1.2) := pfst.comp psnd
  have hM := hacc.comp (ep_fst eNPL _); have hB : PTime eIn eB (fun p => p.2) := psnd
  have hreq := (hacc.comp (ep_snd eNPL _)).comp (ep_fst eNPL eBL)
  have houtB := (hacc.comp (ep_snd eNPL _)).comp (ep_snd eNPL eBL)
  have hfind := el_find? hreq
    (pt_beq (psnd.comp (ep_fst eN eN)) (pfst.comp (hB.comp pt_blossom_bid)))
  have hNq : PTime eQ uU (fun q => q.1.1.1.1) := pfst.comp hN
  have horigq : PTime eQ eBL (fun q => q.1.1.1.2) := pfst.comp horig
  have hBq : PTime eQ eB (fun q => q.1.2) := pfst.comp hB
  have hvq : PTime eQ eN (fun q => q.2.2) := psnd.comp (ep_snd eN eN)
  have hcyc := hBq.comp pt_blossom_cycle; have hce := hBq.comp pt_blossom_cycleEdges
  have hL := hcyc.comp (el_len eN)
  have hj := el_findRange hL (el_mem ((((pfst.comp hNq).prodMk (pfst.comp horigq)).prodMk
      (((pfst.comp hcyc).prodMk psnd).comp (el_getD eN 0))).comp pt_membersOf) (pfst.comp hvq))
  have hcj := (hcyc.prodMk hj).comp (el_getD eN 0); have hr := pdiv hj (pconst 2)
  have hcnt := psub (pdiv hL (pconst 2)) hr
  have h2t := pmul (pconst 2) (psnd (ea := eQ) (eb := uU))
  have hcycT : PTime (eP eQ uU) eNL _ := pfst.comp hcyc
  have hceT : PTime (eP eQ uU) eNPL _ := pfst.comp hce
  have heE1 := (hceT.prodMk (padd h2t (pconst 1))).comp (el_getD eNP (0, 0))
  have heE0 := (hceT.prodMk h2t).comp (el_getD eNP (0, 0))
  have h2rs := pmul (pconst 2) (padd (pfst.comp hr) (psnd (ea := eQ) (eb := uU)))
  have hidxO := padd h2rs (pconst 2)
  have heO1 := (hceT.prodMk (padd h2rs (pconst 1))).comp (el_getD eNP (0, 0))
  have heO2 := (hceT.prodMk hidxO).comp (el_getD eNP (0, 0))
  have hev := peq (pmod hj (pconst 2)) (pconst 0)
  have hrem := cIte hev (el_build hr (((heE1.comp (ep_fst eN eN)).prodMk
      (heE1.comp (ep_snd eN eN))).comp pt_canonEdge)) (el_build hcnt (((heO1.comp
      (ep_fst eN eN)).prodMk (heO1.comp (ep_snd eN eN))).comp pt_canonEdge))
  have hadd := cIte hev (el_build hr (((heE0.comp (ep_fst eN eN)).prodMk
      (heE0.comp (ep_snd eN eN))).comp pt_canonEdge)) (el_build hcnt (((heO2.comp
      (ep_fst eN eN)).prodMk (heO2.comp (ep_snd eN eN))).comp pt_canonEdge))
  have hnewReqs := cIte hev (el_append (el_flatMapRange hr
      (el_cons (ep_prod ((hcycT.prodMk h2t).comp (el_getD eN 0)) (heE0.comp (ep_fst eN eN)))
        (el_cons (ep_prod ((hcycT.prodMk (padd h2t (pconst 1))).comp (el_getD eN 0))
          (heE0.comp (ep_snd eN eN))) (pconst [])))) (el_cons (ep_prod hcj hvq) (pconst [])))
    (el_cons (ep_prod hcj hvq) (el_flatMapRange hcnt
      (el_cons (ep_prod ((hcycT.prodMk hidxO).comp (el_getD eN 0)) (heO2.comp (ep_fst eN eN)))
        (el_cons (ep_prod ((hcycT.prodMk (pmod (padd hidxO (pconst 1)) (pfst.comp hL))).comp
          (el_getD eN 0)) (heO2.comp (ep_snd eN eN))) (pconst [])))))
  have hB' := pt_blossom_mk (hBq.comp pt_blossom_bid) (hBq.comp pt_blossom_members)
    ((hcyc.prodMk hj).comp (pt_rotateLeft eN))
    ((hce.prodMk hj).comp (pt_rotateLeft eNP)) (hBq.comp pt_blossom_z)
  exact (opt_elim hfind (ep_prod hM (ep_prod hreq (el_cons hB houtB)))
    (ep_prod (el_append (el_filter (pfst.comp hM) (el_mem (pfst.comp hrem) psnd).not) hadd)
      (ep_prod (el_append (pfst.comp hreq) hnewReqs) (el_cons hB' (pfst.comp houtB))))).of_eq
    fun p => by
      dsimp only [Function.comp_apply, id_eq, rebaseOneBlossom]
      cases h : p.1.2.2.1.find? fun r => r.1 == p.2.bid with
      | none => rfl
      | some rv => dsimp only [Option.elim_some]; split_ifs <;> first | rfl | simp_all
private lemma length_encBlossom_fields_le (B : Blossom) : (eNL B.cycle).length ≤ (eB B).length ∧
    (eNPL B.cycleEdges).length ≤ (eB B).length := by
  have heq : eB B = frame2 (eN B.bid) ++ (frame2 (eNL B.members) ++
      (frame2 (eNL B.cycle) ++ (frame2 (eNPL B.cycleEdges) ++ eIB B.z))) := rfl
  rw [heq]; simp only [List.length_append, length_frame2]; omega
private lemma length_encBlossom_rotateLeft (B : Blossom) (j : ℕ) :
    (eB ⟨B.bid, B.members, rotateLeft B.cycle j, rotateLeft B.cycleEdges j, B.z⟩).length =
      (eB B).length := by
  have hperm : ∀ {α : Type} (e : α ↪ List Bool) (l : List α),
      (encList e (rotateLeft l j)).length = (encList e l).length := fun e l => by
    have hp : (rotateLeft l j).Perm l :=
      List.perm_append_comm.trans (by rw [List.take_append_drop])
    rw [length_encList_le_sum, length_encList_le_sum, (hp.map _).sum_eq]
  have heq : ∀ B' : Blossom, (eB B').length = 2 * (eN B'.bid).length + 2 +
      (2 * (eNL B'.members).length + 2 + (2 * (eNL B'.cycle).length + 2 +
      (2 * (eNPL B'.cycleEdges).length + 2 + (eIB B'.z).length))) := fun B' => by
    change (frame2 (eN B'.bid) ++ (frame2 (eNL B'.members) ++
      (frame2 (eNL B'.cycle) ++ (frame2 (eNPL B'.cycleEdges) ++ eIB B'.z)))).length = _
    simp only [List.length_append, length_frame2]
  rw [heq, heq]; dsimp only; rw [hperm eN B.cycle, hperm eNP B.cycleEdges]
private lemma rebaseOneBlossom_growth (N : ℕ) (orig : List Blossom) (acc : RebaseAcc) (B : Blossom)
    {S : ℕ} (hB_le : (eB B).length ≤ S) (hreq_v : ∀ r ∈ acc.2.1, (eN r.2).length ≤ S) :
    let acc' := rebaseOneBlossom N orig acc B
    (∀ r ∈ acc'.2.1, (eN r.2).length ≤ S) ∧
    (eNPL acc'.1).length ≤ (eNPL acc.1).length + (S + 1) * (6 * S + 9) ∧
    (eNPL acc'.2.1).length ≤ (eNPL acc.2.1).length + (S + 1) * (6 * S + 9) ∧
    (eBL acc'.2.2).length ≤ (eBL acc.2.2).length + (2 * S + 3) := by
  have hgetC : ∀ i, (eN (B.cycle.getD i 0)).length ≤ S := fun i => by
    by_cases hi : i < B.cycle.length
    · rw [List.getD_eq_getElem _ _ hi]; exact (length_encList_elem_le eN
        (List.getElem_mem hi)).trans ((length_encBlossom_fields_le B).1.trans hB_le)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), encNat_eq_bin]; simp
  have hgetE : ∀ i, (eN (B.cycleEdges.getD i (0, 0)).1).length ≤ S ∧
      (eN (B.cycleEdges.getD i (0, 0)).2).length ≤ S := fun i => by
    by_cases hi : i < B.cycleEdges.length
    · rw [List.getD_eq_getElem _ _ hi]
      have h1 := (length_encList_elem_le eNP (List.getElem_mem hi)).trans
        ((length_encBlossom_fields_le B).2.trans hB_le)
      rw [length_encPair_eq] at h1; dsimp only [eN]; omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), encNat_eq_bin]; simp
  have hlist_app : ∀ {α : Type} (e : α ↪ List Bool) (l₁ l₂ : List α),
      (encList e (l₁ ++ l₂)).length + 1 = (encList e l₁).length + (encList e l₂).length :=
    fun e l₁ l₂ => by rw [length_encList_le_sum, length_encList_le_sum, length_encList_le_sum,
      List.map_append, List.sum_append]; omega
  have hlist_filt : ∀ {α : Type} (e : α ↪ List Bool) (p : α → Bool) (l : List α),
      (encList e (l.filter p)).length ≤ (encList e l).length := fun {α} e p l => by
    rw [length_encList_le_sum, length_encList_le_sum]
    have : ∀ xs : List α, ((xs.filter p).map fun x => 2 * (e x).length + 3).sum ≤
        (xs.map fun x => 2 * (e x).length + 3).sum := fun xs => by
      induction xs with | nil => simp | cons a as ih =>
        rw [List.filter_cons]; split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega
    have := this l; omega
  have hlist_cons : ∀ {α : Type} (e : α ↪ List Bool) (a : α) (l : List α),
      (encList e (a :: l)).length = 2 * (e a).length + 3 + (encList e l).length := fun e a l => by
    rw [length_encList_le_sum, length_encList_le_sum]; simp; omega
  have hpair_bd : ∀ (l : List (ℕ × ℕ)), l.length ≤ S + 1 →
      (∀ x ∈ l, (eN x.1).length ≤ S ∧ (eN x.2).length ≤ S) →
      (eNPL l).length ≤ (S + 1) * (6 * S + 7) + 1 := fun l hl hbd => by
    have h1 := length_encList_bound eNP l (b := 3 * S + 2) fun x hx => by
      have ⟨h1, h2⟩ := hbd x hx; rw [length_encPair_eq]; dsimp only [eN] at h1 h2; omega
    rw [show 2 * (3 * S + 2) + 3 = 6 * S + 7 by omega] at h1
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (6 * S + 7) hl) 1)
  have hcanon_bd : ∀ (a b : ℕ), (eN a).length ≤ S → (eN b).length ≤ S →
      (eN (canonEdge a b).1).length ≤ S ∧ (eN (canonEdge a b).2).length ≤ S :=
    fun a b ha hb => by simp only [canonEdge]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  rcases acc with ⟨M, req, outB⟩; dsimp only [rebaseOneBlossom]
  cases hfind : req.find? fun r => r.1 == B.bid with
  | none =>
    refine ⟨hreq_v, Nat.le_add_right _ _, Nat.le_add_right _ _, ?_⟩
    change (encList eB (B :: outB)).length ≤ (encList eB outB).length + (2 * S + 3)
    rw [hlist_cons]; omega
  | some rv =>
    have hv_le : (eN rv.2).length ≤ S := hreq_v rv (List.mem_of_find?_eq_some hfind)
    have hL_le : B.cycle.length ≤ S :=
      (length_le_encList eN B.cycle).trans ((length_encBlossom_fields_le B).1.trans hB_le)
    have hclose : ∀ (remL addL nrL : List (ℕ × ℕ)) (j : ℕ), addL.length ≤ S + 1 →
        (∀ x ∈ addL, (eN x.1).length ≤ S ∧ (eN x.2).length ≤ S) → nrL.length ≤ S + 1 →
        (∀ x ∈ nrL, (eN x.1).length ≤ S ∧ (eN x.2).length ≤ S) →
        (∀ r ∈ req ++ nrL, (eN r.2).length ≤ S) ∧
        (eNPL ((M.filter fun e => !decide (e ∈ remL)) ++ addL)).length ≤
          (eNPL M).length + (S + 1) * (6 * S + 9) ∧
        (eNPL (req ++ nrL)).length ≤ (eNPL req).length + (S + 1) * (6 * S + 9) ∧
        (eBL (⟨B.bid, B.members, rotateLeft B.cycle j,
          rotateLeft B.cycleEdges j, B.z⟩ :: outB)).length ≤ (eBL outB).length + (2 * S + 3) :=
      fun remL addL nrL j ha_l ha_v hnr_l hnr_v => by
        have hadd := hpair_bd addL ha_l ha_v; have hnr := hpair_bd nrL hnr_l hnr_v
        have h1 := hlist_app eNP (M.filter fun e => !decide (e ∈ remL)) addL
        have h2 := hlist_filt eNP (fun e => !decide (e ∈ remL)) M; have h3 := hlist_app eNP req nrL
        have h4 := hlist_cons eB
          ⟨B.bid, B.members, rotateLeft B.cycle j, rotateLeft B.cycleEdges j, B.z⟩ outB
        rw [length_encBlossom_rotateLeft] at h4
        change _ ∧ (encList eNP _).length ≤ (encList eNP M).length + _ ∧
          (encList eNP _).length ≤ (encList eNP req).length + _ ∧
          (encList eB _).length ≤ (encList eB outB).length + _
        refine ⟨fun x hx => (List.mem_append.mp hx).elim (hreq_v x) (fun h => (hnr_v x h).2),
          by nlinarith, by nlinarith, by omega⟩
    set L := B.cycle.length
    set j := ((List.range L).find? fun idx =>
      decide (rv.2 ∈ membersOf N orig (B.cycle.getD idx 0))).getD 0
    have hj_le : j ≤ L := by
      dsimp only [j]
      cases hf : (List.range L).find? fun idx =>
          decide (rv.2 ∈ membersOf N orig (B.cycle.getD idx 0)) with
      | none => simp
      | some idx => have := List.mem_range.mp (List.mem_of_find?_eq_some hf); simp; omega
    dsimp only; split_ifs with hev
    · set r := j / 2
      refine hclose _ _ _ j (by simp; omega) (fun x hx => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact hcanon_bd _ _ (hgetE _).1 (hgetE _).2)
        (by simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil]
            rw [show ((List.range r).map fun _ => 2).sum = 2 * r by simp [Nat.mul_comm]]; omega)
        (fun x hx => by
          rw [List.mem_append, List.mem_flatMap, List.mem_singleton] at hx
          rcases hx with ⟨t, _, hxt⟩ | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxt
            exact hxt.elim (fun h => h ▸ ⟨hgetC _, (hgetE _).1⟩)
              (fun h => h ▸ ⟨hgetC _, (hgetE _).2⟩)
          · exact ⟨hgetC _, hv_le⟩)
    · set r := j / 2; set cnt := L / 2 - r
      refine hclose _ _ _ j (by simp; omega) (fun x hx => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact hcanon_bd _ _ (hgetE _).1 (hgetE _).2)
        (by simp only [List.length_cons, List.length_flatMap, List.length_nil]
            rw [show ((List.range cnt).map fun _ => 2).sum = 2 * cnt by simp [Nat.mul_comm]]; omega)
        (fun x hx => by
          rw [List.mem_cons, List.mem_flatMap] at hx
          rcases hx with rfl | ⟨s, _, hxs⟩
          · exact ⟨hgetC _, hv_le⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
            exact hxs.elim (fun h => h ▸ ⟨hgetC _, (hgetE _).1⟩)
              (fun h => h ▸ ⟨hgetC _, (hgetE _).2⟩))
private lemma pt_augmentStep : PTime (eP (eP uU eSt) (eP eNP eNP)) eSt
      (fun p : (ℕ × EdmondsState) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        augmentStep p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let eIn := eP (eP uU eSt) (eP eNP eNP); have hN : PTime eIn uU (fun p => p.1.1) := pfst.comp pfst
  have hst : PTime eIn eSt (fun p => p.1.2) := pfst.comp psnd
  have htree := hst.comp pt_state_tree; have hM := hst.comp pt_state_matching
  have hblos := hst.comp pt_state_blossoms
  have huv : PTime eIn eNP (fun p => p.2.1) := psnd.comp pfst
  have hpq : PTime eIn eNP (fun p => p.2.2) := psnd.comp psnd
  have hu := huv.comp (ep_fst eN eN); have hv := huv.comp (ep_snd eN eN)
  have hp := hpq.comp (ep_fst eN eN); have hq := hpq.comp (ep_snd eN eN)
  have harmP := ((htree.prodMk (((hN.prodMk htree).prodMk hp).comp pt_pathFromRoot)).prodMk hu).comp
    pt_armAugmentData
  have harmQ := ((htree.prodMk (((hN.prodMk htree).prodMk hq).comp pt_pathFromRoot)).prodMk hv).comp
    pt_armAugmentData
  let initFn (p : (ℕ × EdmondsState) × ((ℕ × ℕ) × (ℕ × ℕ))) : RebaseAcc :=
    let (remP, addP, reqP) := armAugmentData p.1.2.tree
      (pathFromRoot p.1.1 p.1.2.tree p.2.2.1) p.2.1.1
    let (remQ, addQ, reqQ) := armAugmentData p.1.2.tree
      (pathFromRoot p.1.1 p.1.2.tree p.2.2.2) p.2.1.2
    ((p.1.2.matching.filter fun e => !decide (e ∈ remP ++ remQ)) ++
      (canonEdge p.2.1.1 p.2.1.2 :: (addP ++ addQ)), reqP ++ reqQ, [])
  have hinit : PTime eIn encRebaseAcc initFn := ep_prod
      (el_append (el_filter hM (el_mem (pfst.comp (el_append (harmP.comp (ep_fst eNPL _))
        (harmQ.comp (ep_fst eNPL _)))) psnd).not)
        (el_cons ((hu.prodMk hv).comp pt_canonEdge)
          (el_append ((harmP.comp (ep_snd eNPL _)).comp (ep_fst eNPL _))
            ((harmQ.comp (ep_snd eNPL _)).comp (ep_fst eNPL _)))))
      (ep_prod (el_append ((harmP.comp (ep_snd eNPL _)).comp (ep_snd eNPL _))
        ((harmQ.comp (ep_snd eNPL _)).comp (ep_snd eNPL _))) (pconst []))
  have hdecR := pt_decPair (pt_decList (pt_decPair pt_decNat pt_decNat))
    (pt_decPair (pt_decList (pt_decPair pt_decNat pt_decNat)) (pt_decList pt_decBlossom))
  have hdecR_e := decPair_enc (decList_enc (decPair_enc decNat_enc decNat_enc))
    (decPair_enc (decList_enc (decPair_enc decNat_enc decNat_enc)) (decList_enc decBlossom_enc))
  obtain ⟨Binit, hBinit⟩ := hinit.exists_output_length_poly; let eF := eP (eP eIn uU) encRebaseAcc
  have hstep : PTime eF encRebaseAcc
      (fun q : (((ℕ × EdmondsState) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) × RebaseAcc =>
        rebaseOneBlossom q.1.1.1.1 q.1.1.1.2.blossoms q.2
          (q.1.1.1.2.blossoms.reverse.getD q.1.2 default)) :=
    ((((pfst.comp (pfst.comp hN)).prodMk (pfst.comp (pfst.comp hblos))).prodMk psnd).prodMk
      (((pfst.comp (pfst.comp (el_reverse hblos))).prodMk (pfst.comp psnd)).comp
        (el_getD eB default))).comp pt_rebaseOneBlossom
  have hrec_eq : ∀ (x : (ℕ × EdmondsState) × ((ℕ × ℕ) × (ℕ × ℕ))) (acc0 : RebaseAcc) (j : ℕ),
      j ≤ x.1.2.blossoms.length → Nat.rec acc0 (fun k acc => rebaseOneBlossom x.1.1
        x.1.2.blossoms acc (x.1.2.blossoms.reverse.getD k default)) j =
        (x.1.2.blossoms.reverse.take j).foldl (rebaseOneBlossom x.1.1 x.1.2.blossoms) acc0 := by
    intro x acc0 j; induction j with | zero => intro _; simp | succ j ih =>
      intro hj; dsimp only; rw [ih (by omega), List.take_succ_eq_append_getElem (by simp; omega),
        List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getD_eq_getElem _ _ (by simp; omega)]
  let SPoly : Polynomial ℕ := Binit + Polynomial.X + 1
  let BPoly : Polynomial ℕ := Polynomial.C 5 *
    (SPoly + SPoly * ((SPoly + 1) * (Polynomial.C 6 * SPoly + Polynomial.C 9)) + Polynomial.C 4)
  have hfold := pt_iter_dec hdecR hdecR_e (hblos.comp (el_len eB)) hinit hstep BPoly
    fun x j hj => by
      set S := SPoly.eval (eIn x).length
      have hS_init : (encRebaseAcc (initFn x)).length ≤ S := by
        have := hBinit x; dsimp only [S, SPoly]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; omega
      have hS_blos : (eBL x.1.2.blossoms).length ≤ S := by
        have hbl : (eBL x.1.2.blossoms).length ≤ (eSt x.1.2).length := by
          change _ ≤ (frame2 (eNPL x.1.2.matching) ++ (frame2 (eIL x.1.2.y) ++
            (frame2 (eBL x.1.2.blossoms) ++ (frame2 (eTNL x.1.2.tree) ++ eN x.1.2.nextBid)))).length
          simp only [List.length_append, length_frame2]; omega
        have hst_le : (eSt x.1.2).length ≤ (eIn x).length := by simp [eIn]; omega
        dsimp only [S, SPoly]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; omega
      have hinv : ∀ k, k ≤ x.1.2.blossoms.length →
          let a : RebaseAcc := Nat.rec (initFn x) (fun k acc => rebaseOneBlossom x.1.1
            x.1.2.blossoms acc (x.1.2.blossoms.reverse.getD k default)) k
          (∀ r ∈ a.2.1, (eN r.2).length ≤ S) ∧ (eNPL a.1).length ≤ S + k * ((S + 1) * (6 * S + 9)) ∧
          (eNPL a.2.1).length ≤ S + k * ((S + 1) * (6 * S + 9)) ∧
          (eBL a.2.2).length ≤ S + k * (2 * S + 3) := fun k => by
        induction k with
        | zero =>
          intro _
          have ha0 : (eNPL (initFn x).1).length ≤ S ∧ (eNPL (initFn x).2.1).length ≤ S ∧
              (eBL (initFn x).2.2).length ≤ S := by
            rw [length_encPair_eq, length_encPair_eq] at hS_init
            exact ⟨by omega, by omega, by omega⟩
          exact ⟨fun r hr => by have h1 := (length_encList_elem_le eNP hr).trans ha0.2.1
                                rw [length_encPair_eq] at h1; dsimp only [eN]; omega,
            ha0.1.trans (Nat.le_add_right _ _), ha0.2.1.trans (Nat.le_add_right _ _),
            ha0.2.2.trans (Nat.le_add_right _ _)⟩
        | succ k ih =>
          intro hk; obtain ⟨hrv, h1, h2, h3⟩ := ih (by omega)
          have hBmem : x.1.2.blossoms.reverse.getD k default ∈ x.1.2.blossoms := by
            rw [List.getD_eq_getElem _ _ (by simp; omega)]
            exact List.mem_reverse.mp (List.getElem_mem (by simp; omega))
          obtain ⟨hrv', h1', h2', h3'⟩ := rebaseOneBlossom_growth x.1.1 x.1.2.blossoms _ _
            ((length_encList_elem_le eB hBmem).trans hS_blos) hrv
          dsimp only; exact ⟨hrv', by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega,
            by rw [Nat.succ_mul]; omega⟩
      obtain ⟨_, h1, h2, h3⟩ := hinv j hj
      have hjS : j ≤ S := hj.trans ((length_le_encList eB x.1.2.blossoms).trans hS_blos)
      have hmul1 := Nat.mul_le_mul_right ((S + 1) * (6 * S + 9)) hjS
      have hmul2 : j * (2 * S + 3) ≤ S * ((S + 1) * (6 * S + 9)) :=
        (Nat.mul_le_mul_right _ hjS).trans (Nat.mul_le_mul_left S
          ((by omega : 2 * S + 3 ≤ 6 * S + 9).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos S))))
      set res : RebaseAcc := Nat.rec (initFn x) (fun k acc => rebaseOneBlossom x.1.1
        x.1.2.blossoms acc (x.1.2.blossoms.reverse.getD k default)) j
      have h1' := h1.trans (Nat.add_le_add_left hmul1 S)
      have h2' := h2.trans (Nat.add_le_add_left hmul1 S)
      have h3' := h3.trans (Nat.add_le_add_left hmul2 S)
      change (encRebaseAcc res).length ≤ _; rw [length_encPair_eq, length_encPair_eq]
      simp only [BPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one]
      dsimp only [S] at h1' h2' h3' ⊢; omega
  have hM1 := hfold.comp (ep_fst eNPL _)
  have hB1 := (hfold.comp (ep_snd eNPL _)).comp (ep_snd eNPL eBL)
  exact (pt_state_mk hM1 (hst.comp pt_state_y) hB1 (((hN.prodMk hM1).prodMk hB1).comp pt_initTree)
    (hst.comp pt_state_nextBid)).of_eq fun x => by
      dsimp only [Function.comp_apply, augmentStep, initFn]
      rw [hrec_eq x (initFn x) x.1.2.blossoms.length le_rfl, ← List.length_reverse,
        List.take_length]
private lemma pt_pairs : PTime uU eNPL
      (fun N : ℕ => (List.range N).flatMap fun u => (List.range N).map fun v => (u, v)) :=
  el_flatMapRange (cId uU) (el_build (pfst (ea := uU) (eb := uU))
      (ep_prod ((pfst (ea := eP uU uU) (eb := uU)).comp (psnd.comp pt_u2b)) (psnd.comp pt_u2b)))
private lemma pt_dualStep : PTime (eP (eP uU eIL) eSt) eSt
    (fun p : (ℕ × List ℤ) × EdmondsState => dualStep p.1.1 p.1.2 p.2) := by
  let eIn := eP (eP uU eIL) eSt; have hN : PTime eIn uU (fun p => p.1.1) := pfst.comp pfst
  have hst : PTime eIn eSt (fun p => p.2) := psnd
  have hblos := hst.comp pt_state_blossoms; have htree := hst.comp pt_state_tree
  have hpairs := hN.comp pt_pairs
  have hp1 := ((pfst.comp hblos).prodMk (psnd.comp (ep_fst eN eN))).comp pt_surface
  have hp2 := ((pfst.comp hblos).prodMk (psnd.comp (ep_snd eN eN))).comp pt_surface
  have hev1 := ((pfst.comp htree).prodMk hp1).comp pt_isEven
  have hev2 := ((pfst.comp htree).prodMk hp2).comp pt_isEven
  have hdelta := ((el_append (el_append (el_map (el_filter hpairs (((pt_bne hp1 hp2).and hev1).and
      hev2)) (pt_slack.comp pt_div2Nonneg)) (el_map (el_filter hpairs (hev1.and
      (((pfst.comp htree).prodMk hp2).comp pt_isUnlabeled))) pt_slack)) (el_map (el_filter hblos
      (((pfst.comp htree).prodMk (psnd.comp pt_blossom_bid)).comp pt_isOdd))
      ((psnd.comp pt_blossom_z).comp pt_div2Nonneg))).prodMk (pconst (0 : ℤ))).comp pt_listMinInt
  have hpv := ((pfst.comp hblos).prodMk (psnd.comp pt_u2b)).comp pt_surface
  have hyv := ((pfst.comp (hst.comp pt_state_y)).prodMk psnd).comp (el_getD eIB 0)
  have h2d := pt_int_mul (pconst (2 : ℤ)) ((pfst (ea := eIn) (eb := eB)).comp hdelta)
  exact pt_state_mk (hst.comp pt_state_matching) (el_build hN (cIte (((pfst.comp htree).prodMk
      hpv).comp pt_isEven) (pt_int_sub hyv (pfst.comp hdelta)) (cIte (((pfst.comp htree).prodMk
      hpv).comp pt_isOdd) (pt_int_add hyv (pfst.comp hdelta)) hyv)))
    (el_map hblos (cIte (((pfst.comp htree).prodMk (psnd.comp pt_blossom_bid)).comp pt_isEven)
      (pt_blossom_mk (psnd.comp pt_blossom_bid) (psnd.comp pt_blossom_members)
        (psnd.comp pt_blossom_cycle) (psnd.comp pt_blossom_cycleEdges)
        (pt_int_add (psnd.comp pt_blossom_z) h2d)) (cIte (((pfst.comp htree).prodMk
        (psnd.comp pt_blossom_bid)).comp pt_isOdd) (pt_blossom_mk (psnd.comp pt_blossom_bid)
        (psnd.comp pt_blossom_members) (psnd.comp pt_blossom_cycle)
        (psnd.comp pt_blossom_cycleEdges)
        (pt_int_sub (psnd.comp pt_blossom_z) h2d)) psnd))) htree (hst.comp pt_state_nextBid)

/-! ### Part 3: Top-level polynomial-time certificates for `edmondsInit` and `edmondsStep` -/

/-- Constructing the initial primal-dual state `edmondsInit N W` lies in polynomial time. -/
theorem computableInPolyTime_edmondsInit :
    MultiTapePolyTime (fun p : ℕ × List ℤ => edmondsInit p.1 p.2)
      (encPair PaperLib.Computability.encUnary encIntList) encEdmondsState := by
  have hU : HasCslibEncoding uU encU := inferInstance
  have hN := (ep_fst encU eIL).comp hU.of_cslib; have hW := ep_snd encU eIL
  exact (pt_state_mk (pconst []) (el_build hN (pfst.comp (hW.comp pt_foldlMaxZero))) (pconst [])
    (el_build hN (pt_treeNode_mk (psnd.comp pt_u2b) (pconst false)
      (pconst none) (pconst (0, 0)) (psnd.comp pt_u2b)))
    (hN.comp pt_u2b)).of_eq fun ⟨N, W⟩ => by simp [edmondsInit]

/-- Executing a single primal-dual iteration `edmondsStep N W st` lies in polynomial time. -/
theorem computableInPolyTime_edmondsStep :
    MultiTapePolyTime (fun p : (ℕ × List ℤ) × EdmondsState => edmondsStep p.1.1 p.1.2 p.2)
      (encPair (encPair PaperLib.Computability.encUnary encIntList) encEdmondsState)
      encEdmondsState := by
  have hU : HasCslibEncoding uU encU := inferInstance; let eIn := eP (eP uU eIL) eSt
  have hto : PTime (encPair (encPair encU eIL) eSt) eIn id :=
    ((ep_fst _ _).comp (((ep_fst encU eIL).comp hU.of_cslib).prodMk
      (ep_snd encU eIL))).prodMk (ep_snd _ _)
  suffices hcore : PTime eIn eSt
      (fun p : (ℕ × List ℤ) × EdmondsState => edmondsStep p.1.1 p.1.2 p.2) from hto.comp hcore
  have hN : PTime eIn uU (fun p => p.1.1) := pfst.comp pfst; have hNbin := hN.comp pt_u2b
  have hst : PTime eIn eSt (fun p => p.2) := psnd; have hM := hst.comp pt_state_matching
  have hblos := hst.comp pt_state_blossoms; have htree := hst.comp pt_state_tree
  have hbf := el_find? (pfst.comp hblos)
    (pt_beq (psnd.comp pt_blossom_bid) ((pfst.comp psnd).comp pt_treeNode_pid))
  have hf1 := el_find? htree ((((psnd.comp pt_treeNode_isOdd).comp pt_eb2b).and
      (((pfst.comp hNbin).prodMk (psnd.comp pt_treeNode_pid)).comp pt_nat_le)).and
      (opt_elim hbf (pconst false) (pt_beq (psnd.comp pt_blossom_z) (pconst (0 : ℤ)))))
  have hpairs := hN.comp pt_pairs; have hslk0 := pt_beq pt_slack (pconst (0 : ℤ))
  have hp1 := ((pfst.comp hblos).prodMk (psnd.comp (ep_fst eN eN))).comp pt_surface
  have hp2 := ((pfst.comp hblos).prodMk (psnd.comp (ep_snd eN eN))).comp pt_surface
  have hev1 := ((pfst.comp htree).prodMk hp1).comp pt_isEven
  have hev2 := ((pfst.comp htree).prodMk hp2).comp pt_isEven
  have hf2 := el_find? hpairs ((hev1.and (((pfst.comp htree).prodMk hp2).comp pt_isUnlabeled)).and
    hslk0)
  have hrootP := opt_elim (((pfst.comp htree).prodMk hp1).comp pt_treeNode?) hp1
    (psnd.comp pt_treeNode_root)
  have hrootQ := opt_elim (((pfst.comp htree).prodMk hp2).comp pt_treeNode?) hp2
    (psnd.comp pt_treeNode_root)
  have harg := ((pfst.comp hN).prodMk (pfst.comp hst)).prodMk (psnd.prodMk (ep_prod hp1 hp2))
  exact (cIte (peq (pmul (pconst 2) (hM.comp (el_len eNP))) hN) hst
    (opt_elim hf1 (opt_elim hf2 (opt_elim (el_find? hpairs ((((pt_bne hp1 hp2).and hev1).and
      hev2).and hslk0)) pt_dualStep (cIte (pt_bne hrootP hrootQ) (harg.comp pt_augmentStep)
      (harg.comp pt_shrinkStep))) (opt_elim ((((pfst.comp hblos).prodMk (pfst.comp hM)).prodMk
      hp2).comp pt_surfaceMate?) (pfst.comp hst) (((pfst.comp (pfst.comp hst)).prodMk
      ((pfst.comp psnd).prodMk ((ep_prod (pfst.comp hp1) (pfst.comp hp2)).prodMk ((psnd.comp
      (ep_fst eN eNP)).prodMk ((psnd.comp (ep_snd eN eNP)).prodMk (pfst.comp hrootP)))))).comp
      pt_growStep))) (opt_elim hbf (pfst.comp hst) ((((pfst.comp (pfst.comp hN)).prodMk
      (pfst.comp (pfst.comp hst))).prodMk (psnd.prodMk (pfst.comp psnd))).comp
      pt_expandStep)))).of_eq fun p => by
    dsimp only [Function.comp_apply, id_eq, edmondsStep]
    by_cases h : 2 * p.2.matching.length = p.1.1
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h]
      cases h1 : p.2.tree.find? fun tn => tn.isOdd && decide (p.1.1 ≤ tn.pid) &&
          ((p.2.blossoms.find? fun B => B.bid == tn.pid).elim false fun B => B.z == 0) with
      | some tnB =>
        dsimp only [Option.elim_some]
        cases h1b : p.2.blossoms.find? fun B => B.bid == tnB.pid <;> rfl
      | none =>
        dsimp only [Option.elim_none]
        cases h2 : ((List.range p.1.1).flatMap fun u => (List.range p.1.1).map fun v =>
          (u, v)).find? fun e => isEven p.2.tree (surface p.2.blossoms e.1) &&
            isUnlabeled p.2.tree (surface p.2.blossoms e.2) &&
            (slack p.1.1 p.1.2 p.2 e.1 e.2 == 0) with
        | some uv =>
          rcases uv with ⟨u, v⟩; dsimp only [Option.elim_some]
          cases h2m : surfaceMate? p.2.blossoms p.2.matching (surface p.2.blossoms v) with
          | none => rfl | some m => rcases m with ⟨r, a, b⟩; rfl
        | none =>
          dsimp only [Option.elim_none]
          cases h3 : ((List.range p.1.1).flatMap fun u => (List.range p.1.1).map fun v =>
            (u, v)).find? fun e => surface p.2.blossoms e.1 != surface p.2.blossoms e.2 &&
              isEven p.2.tree (surface p.2.blossoms e.1) &&
              isEven p.2.tree (surface p.2.blossoms e.2) &&
              (slack p.1.1 p.1.2 p.2 e.1 e.2 == 0) with
          | none => rfl | some uv => rcases uv with ⟨u, v⟩; rfl

end PaperLib.Complexity.Edmonds
