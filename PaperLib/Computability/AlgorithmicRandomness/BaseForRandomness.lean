module

public import PaperLib.Computability.AlgorithmicRandomness.KTrivial
public import PaperLib.Computability.AlgorithmicRandomness.KuceraGacs
public import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
public import PaperLib.Computability.AlgorithmicRandomness.OracleTest
public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.KolmogorovComplexity.Invariance

import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Bases for Martin-Löf Randomness and the Hirschfeldt–Nies–Stephan Theorem

This module defines bases for Martin-Löf randomness
(`PaperLib.Computability.IsBaseForMartinLofRandom`) and proves the **Hirschfeldt–Nies–Stephan
Hungry-Sets Theorem** (2007, Theorem 3.2): every base for Martin-Löf randomness is K-trivial.
Combining this with the Kučera–Gács theorem
(`PaperLib.Computability.exists_isMartinLofRandom_turingReducible`) yields the standard-Lean-axioms
proof that every sequence low for Martin-Löf randomness is a base for Martin-Löf randomness and
therefore K-trivial.

## Main declarations

- `PaperLib.Computability.IsBaseForMartinLofRandom`,
  `PaperLib.Computability.isBaseForMartinLofRandom_iff`: bases for Martin-Löf randomness on
  `ℕ → Bool`.
- `PaperLib.Computability.isKTrivial_of_isBaseForMartinLofRandom`: the Hirschfeldt–Nies–Stephan
  hungry-sets theorem (every base for Martin-Löf randomness is K-trivial).
- `PaperLib.Computability.isBaseForMartinLofRandom_of_isLowForMartinLofRandom`,
  `PaperLib.Computability.isKTrivial_of_isLowForMartinLofRandom`: every sequence low for
  Martin-Löf randomness is a base for Martin-Löf randomness and hence K-trivial.

## References

- Denis R. Hirschfeldt, André Nies, and Frank Stephan (2007), *"Using random sets as oracles"*,
  *Journal of the London Mathematical Society* 75(3), 610–622, Theorem 3.2,
  DOI `10.1112/jlms/jdm020`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University
  Press, Theorem 5.1.22, DOI `10.1093/acprof:oso/9780199230761.001.0001`.
- Rodney G. Downey and Denis R. Hirschfeldt (2010), *Algorithmic Randomness and Complexity*,
  Theory and Applications of Computability, Springer, Theorem 11.4.2,
  DOI `10.1007/978-0-387-68441-3`.

- module overview.
-:
  `PaperLib.Computability.IsBaseForMartinLofRandom`,
  `PaperLib.Computability.isBaseForMartinLofRandom_iff`.
-
  `PaperLib.Computability.isKTrivial_of_isBaseForMartinLofRandom`,
  `PaperLib.Computability.isBaseForMartinLofRandom_of_isLowForMartinLofRandom`,
  `PaperLib.Computability.isKTrivial_of_isLowForMartinLofRandom`.
-/

open Computability
open TauCeti.Oracle.Single
open TauCeti.Oracle.Single.Code
open scoped ENNReal

public section

namespace PaperLib.Computability

/-- An infinite binary sequence `X : ℕ → Bool` is a *base for Martin-Löf randomness*
(Hirschfeldt–Nies–Stephan 2007) if there exists a sequence `Z : ℕ → Bool` that is Martin-Löf
random relative to `X` and computes `X`. -/
def IsBaseForMartinLofRandom (X : ℕ → Bool) : Prop :=
  ∃ Z : ℕ → Bool, IsOracleMartinLofRandom X Z ∧
    TuringReducible (boolSeqSet X).oracle (boolSeqSet Z).oracle

/-- Characterization unfolding `PaperLib.Computability.IsBaseForMartinLofRandom`. -/
lemma isBaseForMartinLofRandom_iff {X : ℕ → Bool} :
    IsBaseForMartinLofRandom X ↔
      ∃ Z : ℕ → Bool, IsOracleMartinLofRandom X Z ∧
        TuringReducible (boolSeqSet X).oracle (boolSeqSet Z).oracle :=
  Iff.rfl

section HungrySetHelpers

private lemma primrec_pow2 : Primrec (fun n : ℕ ↦ 2 ^ n) := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.pow_succ, ih]

private lemma length_wordsOfLength (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wordsOfLength_succ, ih, Nat.pow_succ, Nat.mul_two]

private lemma two_pow_mul_inv_pow {k M : ℕ} (hk : k ≤ M) :
    ((2 ^ (M - k) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M = (2 : ℝ≥0∞)⁻¹ ^ k := by
  have hsplit : (2 : ℝ≥0∞)⁻¹ ^ M = (2 : ℝ≥0∞)⁻¹ ^ (M - k) * (2 : ℝ≥0∞)⁻¹ ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have h20 : (2 : ℝ≥0∞) ^ (M - k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2t : (2 : ℝ≥0∞) ^ (M - k) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [hsplit, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞)⁻¹ ^ (M - k) = ((2 : ℝ≥0∞) ^ (M - k))⁻¹ from ENNReal.inv_pow.symm,
    ENNReal.mul_inv_cancel h20 h2t, one_mul]

private def scaledSum (B : List (List Bool)) (M : ℕ) : ℕ :=
  (B.map (fun u ↦ 2 ^ (M - u.length))).sum

private lemma primrec_scaledSum : Primrec₂ scaledSum := by
  have hmap : Primrec₂ (fun (B : List (List Bool)) (M : ℕ) ↦
      B.map (fun u ↦ 2 ^ (M - u.length))) :=
    (Primrec.list_map Primrec.fst
      (primrec_pow2.comp
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_length.comp Primrec.snd))).to₂).to₂
  have hsum : Primrec (fun l : List ℕ ↦ l.sum) := by
    refine (Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l ↦ ?_
    exact List.sum_eq_foldl.symm
  exact hsum.comp hmap

private lemma scaledSum_append (B₁ B₂ : List (List Bool)) (M : ℕ) :
    scaledSum (B₁ ++ B₂) M = scaledSum B₁ M + scaledSum B₂ M := by
  simp [scaledSum, List.map_append, List.sum_append]

private lemma sum_two_inv_pow_eq_scaledSum {B : List (List Bool)} {M : ℕ}
    (hM : ∀ u ∈ B, u.length ≤ M) :
    (B.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
      (scaledSum B M : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M := by
  induction B with
  | nil => simp [scaledSum]
  | cons a as ih =>
    have ha : a.length ≤ M := hM a List.mem_cons_self
    have has : ∀ u ∈ as, u.length ≤ M := fun u hu ↦ hM u (List.mem_cons_of_mem a hu)
    rw [List.map_cons, List.sum_cons, ih has]
    simp only [scaledSum, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    rw [two_pow_mul_inv_pow ha]

private lemma fairCoinMeasure_biUnion_pairwise_disjoint {L : List (List Bool)}
    (hdisj : L.Pairwise fun u v ↦ Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v)) :
    fairCoinMeasure (⋃ u ∈ L, PiNat.wordCylinder u) =
      (L.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at hdisj
    have hunion : (⋃ u ∈ a :: as, PiNat.wordCylinder u) =
        PiNat.wordCylinder a ∪ ⋃ u ∈ as, PiNat.wordCylinder u := by
      ext Y; simp
    have hda : Disjoint (PiNat.wordCylinder a) (⋃ u ∈ as, PiNat.wordCylinder u) := by
      rw [Set.disjoint_iUnion_right]
      intro u
      rw [Set.disjoint_iUnion_right]
      intro hu
      exact hdisj.1 u hu
    have hmeas : MeasurableSet (⋃ u ∈ as, PiNat.wordCylinder u) :=
      MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ PiNat.measurableSet_wordCylinder u
    rw [hunion, MeasureTheory.measure_union hda hmeas, fairCoinMeasure_wordCylinder,
      ih hdisj.2, List.map_cons, List.sum_cons]

private def listAns (τ : List Bool) : List ℕ :=
  τ.map (fun b ↦ if b then 1 else 0)

private lemma primrec_listAns : Primrec listAns :=
  Primrec.list_map Primrec.id
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)).to₂

private def computesPrefix (c : Code) (s : ℕ) (τ σ : List Bool) : Bool :=
  (List.range σ.length).all fun i ↦
    match evaln (fun z ↦ (listAns τ)[z]?) s c i with
    | some d => decide (d.output = if σ[i]?.getD false then 1 else 0)
    | none => false

private lemma primrec_computesPrefix (c : Code) :
    Primrec (fun p : (ℕ × List Bool) × List Bool ↦ computesPrefix c p.1.1 p.1.2 p.2) := by
  have hstep : PrimrecRel (fun (i : ℕ) (p : (ℕ × List Bool) × List Bool) ↦
      (match evaln (fun z ↦ (listAns p.1.2)[z]?) p.1.1 c i with
      | some d => decide (d.output = if p.2[i]?.getD false then 1 else 0)
      | none => false) = true) := by
    have hev : Primrec (fun q : ℕ × ((ℕ × List Bool) × List Bool) ↦
        evaln (fun z ↦ (listAns q.2.1.2)[z]?) q.2.1.1 c q.1) :=
      primrec_evaln_list.comp
        ((primrec_listAns.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).pair
          ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
            ((Primrec.const c).pair Primrec.fst)))
    have hbit : Primrec (fun q : ℕ × ((ℕ × List Bool) × List Bool) ↦
        if (q.2.2[q.1]?).getD false then 1 else 0) :=
      Primrec.ite
        (Primrec.eq.comp
          (Primrec.option_getD.comp
            (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
            (Primrec.const false))
          (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)
    have hval : Primrec (fun q : ℕ × ((ℕ × List Bool) × List Bool) ↦
        (evaln (fun z ↦ (listAns q.2.1.2)[z]?) q.2.1.1 c q.1).map
          (fun d ↦ decide (d.output = if q.2.2[q.1]?.getD false then 1 else 0))) :=
      Primrec.option_map hev
        ((Primrec.eq.comp (Halt.primrec_output.comp Primrec.snd)
          (hbit.comp Primrec.fst)).decide).to₂
    refine (Primrec.eq.comp (Primrec.option_getD.comp hval (Primrec.const false))
      (Primrec.const true)).of_eq fun q ↦ ?_
    dsimp only
    cases evaln (fun z ↦ (listAns q.2.1.2)[z]?) q.2.1.1 c q.1 <;> simp
  refine ((PrimrecRel.forall_mem_list hstep).comp
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id).decide.of_eq
    fun p ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp [computesPrefix, List.all_eq_true]

private lemma computesPrefix_sound {X Z : ℕ → Bool} {c : Code}
    (hc : c.eval (boolSeqSet Z).oracle = (boolSeqSet X).oracle)
    {s : ℕ} {τ σ : List Bool} (hcomp : computesPrefix c s τ σ = true)
    (hZτ : Z ∈ PiNat.wordCylinder τ) :
    σ = prefixWord X σ.length := by
  refine List.ext_getElem (by rw [length_prefixWord]) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_prefixWord X σ.length i hi₂]
  have hall := List.all_eq_true.mp hcomp i (List.mem_range.mpr hi₁)
  cases hev : evaln (fun z ↦ (listAns τ)[z]?) s c i with
  | none => rw [hev] at hall; simp at hall
  | some d =>
    rw [hev] at hall
    have hout : d.output = if σ[i] then 1 else 0 := by
      have hget : σ[i]?.getD false = σ[i] := by simp [List.getElem?_eq_getElem hi₁]
      rw [hget] at hall
      exact of_decide_eq_true hall
    have hsound : d.output ∈ c.eval (boolSeqSet Z).oracle i := by
      refine evaln_sound hev fun z _ y hy ↦ ?_
      have hlen : z < τ.length := by
        by_contra hge
        have hnone : (listAns τ)[z]? = none :=
          List.getElem?_eq_none (by simp [listAns]; omega)
        rw [hnone] at hy
        simp at hy
      have hyEq : y = if τ[z] then 1 else 0 := by
        have hsome : (listAns τ)[z]? = some (if τ[z] then 1 else 0) := by
          simp [listAns, List.getElem?_eq_getElem hlen]
        rw [hsome] at hy
        exact (Option.some.inj hy).symm
      have hZz : Z z = τ[z] := by
        have hpref := mem_wordCylinder_iff_prefixWord.mp hZτ
        have hget := congr_arg (fun l ↦ l[z]?) hpref
        have hlen' : z < (prefixWord Z τ.length).length := by rw [length_prefixWord]; exact hlen
        rw [List.getElem?_eq_getElem hlen', List.getElem?_eq_getElem hlen,
          getElem_prefixWord Z τ.length z hlen'] at hget
        exact Option.some.inj hget
      rw [Set.oracle_apply, Part.mem_some_iff, hyEq, ← hZz]
      by_cases hZt : Z z = true <;> simp [hZt, Set.indicator, mem_boolSeqSet_iff]
    rw [hc, Set.oracle_apply, Part.mem_some_iff, hout] at hsound
    by_cases hXi : X i = true <;> by_cases hσi : σ[i] = true <;>
      simp [hXi, hσi, Set.indicator, mem_boolSeqSet_iff] at hsound ⊢

private lemma computesPrefix_complete {X Z : ℕ → Bool} {c : Code}
    (hc : c.eval (boolSeqSet Z).oracle = (boolSeqSet X).oracle) (n : ℕ) :
    ∃ s : ℕ, computesPrefix c s (prefixWord Z s) (prefixWord X n) = true := by
  have hex : ∀ i < n, ∃ k d,
      evaln (setAnswers (boolSeqSet Z)) k c i = some d ∧
      d.output = (if X i then 1 else 0) := by
    intro i _
    have hmem : (if X i then 1 else 0) ∈ c.eval (boolSeqSet Z).oracle i := by
      rw [hc, Set.oracle_apply, Part.mem_some_iff]
      by_cases hXi : X i = true <;> simp [hXi, Set.indicator, mem_boolSeqSet_iff]
    refine exists_evaln_eq_some_of_mem_eval (fun z y hy ↦ ?_) hmem
    rw [Set.oracle_apply, Part.mem_some_iff] at hy
    rw [setAnswers_apply, hy]
  choose K D hKD using hex
  let s : ℕ := (List.range n).foldl (fun acc i ↦ max acc (if h : i < n then K i h else 0)) n
  have hs_ge : ∀ i (hi : i < n), K i hi ≤ s := by
    have haux : ∀ (l : List ℕ) (init : ℕ),
        (∀ x ∈ l, ∀ h : x < n, K x h ≤ l.foldl
          (fun acc i ↦ max acc (if h : i < n then K i h else 0)) init) ∧
        init ≤ l.foldl (fun acc i ↦ max acc (if h : i < n then K i h else 0)) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨fun _ h ↦ (nomatch h), le_rfl⟩
      | cons a as ih =>
        intro init
        let init' := max init (if h : a < n then K a h else 0)
        have hih := ih init'
        refine ⟨fun x hx hxlt ↦ ?_, (le_max_left _ _).trans hih.2⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · have hka : K x hxlt ≤ init' := by
            simp only [init', hxlt, ↓reduceDIte]
            exact le_max_right _ _
          exact hka.trans hih.2
        · exact hih.1 x hmem hxlt
    intro i hi
    exact (haux (List.range n) n).1 i (List.mem_range.mpr hi) hi
  refine ⟨s, List.all_eq_true.mpr fun i hi ↦ ?_⟩
  rw [List.mem_range, length_prefixWord] at hi
  have h1 := evaln_mono (hs_ge i hi) (hKD i hi).1
  have huse : (D i hi).use ≤ s := evaln_use_le h1
  have heqOn : Set.EqOn (setAnswers (boolSeqSet Z))
      (fun z ↦ (listAns (prefixWord Z s))[z]?) (Set.Iio (D i hi).use) := by
    intro z hz
    have hzs : z < s := (Set.mem_Iio.mp hz).trans_le huse
    rw [setAnswers_apply]
    have hget : (listAns (prefixWord Z s))[z]? = some (if Z z then 1 else 0) := by
      have hlen : z < (prefixWord Z s).length := by rw [length_prefixWord]; exact hzs
      simp [listAns, List.getElem?_eq_getElem hlen, getElem_prefixWord Z s z hlen]
    dsimp only
    rw [hget]
    by_cases hZz : Z z = true <;> simp [hZz, Set.indicator, mem_boolSeqSet_iff]
  have h2 := evaln_eq_some_of_eqOn h1 heqOn
  rw [h2]
  have hgetX : (prefixWord X n)[i]?.getD false = X i := by
    have hlen : i < (prefixWord X n).length := by rw [length_prefixWord]; exact hi
    simp [List.getElem?_eq_getElem hlen, getElem_prefixWord X n i hlen]
  dsimp only
  rw [hgetX, (hKD i hi).2]
  simp

private lemma computesPrefix_mono {c : Code} {s₁ s₂ : ℕ} {τ σ : List Bool}
    (hle : s₁ ≤ s₂) (h : computesPrefix c s₁ τ σ = true) :
    computesPrefix c s₂ τ σ = true := by
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  have h1 := List.all_eq_true.mp h i hi
  cases hev : evaln (fun z ↦ (listAns τ)[z]?) s₁ c i with
  | none => rw [hev] at h1; simp at h1
  | some d =>
    rw [hev] at h1
    rw [evaln_mono hle hev]
    exact h1

private abbrev Entry := (List Bool × List Bool) × List Bool

private def bucketOf (entries : List Entry) (p σ : List Bool) : List (List Bool) :=
  (entries.filter (fun e ↦ decide (e.1 = (p, σ)))).map Prod.snd

private lemma primrec_bucketOf :
    Primrec (fun q : List Entry × (List Bool × List Bool) ↦ bucketOf q.1 q.2.1 q.2.2) := by
  have hR : PrimrecRel (fun (e : Entry) (k : List Bool × List Bool) ↦ e.1 = k) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hfilt : Primrec (fun q : List Entry × (List Bool × List Bool) ↦
      q.1.filter (fun e ↦ decide (e.1 = q.2))) :=
    (hR.listFilter.comp Primrec.fst Primrec.snd).of_eq fun q ↦
      List.filter_congr fun _ _ ↦ by simp
  exact Primrec.list_map hfilt (Primrec.snd.comp Primrec.snd).to₂

private def subdivideWord (w : List Bool) (M : ℕ) : List (List Bool) :=
  (wordsOfLength (M - w.length)).map (fun r ↦ w ++ r)

private lemma primrec_subdivideWord : Primrec₂ subdivideWord :=
  (Primrec.list_map
    (primrec_wordsOfLength.comp
      (Primrec.nat_sub.comp Primrec.snd (Primrec.list_length.comp Primrec.fst)))
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

private lemma length_subdivideWord (w : List Bool) (M : ℕ) :
    (subdivideWord w M).length = 2 ^ (M - w.length) := by
  simp [subdivideWord, length_wordsOfLength]

private lemma length_mem_subdivideWord {w v : List Bool} {M : ℕ}
    (hwM : w.length ≤ M) (hv : v ∈ subdivideWord w M) : v.length = M := by
  rcases List.mem_map.mp hv with ⟨r, hr, rfl⟩
  rw [List.length_append, mem_wordsOfLength.mp hr]
  omega

private lemma prefix_mem_subdivideWord {w v : List Bool} {M : ℕ}
    (hv : v ∈ subdivideWord w M) : w <+: v := by
  rcases List.mem_map.mp hv with ⟨r, _, rfl⟩
  exact List.prefix_append w r

private lemma pairwise_disjoint_subdivideWord (w : List Bool) (M : ℕ) :
    (subdivideWord w M).Pairwise
      fun u v ↦ Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v) := by
  have hnodup : (subdivideWord w M).Nodup :=
    (nodup_wordsOfLength (M - w.length)).map fun _ _ h ↦ List.append_cancel_left h
  refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_)
  have hne : (subdivideWord w M)[i]'hi ≠ (subdivideWord w M)[j]'hj :=
    fun hEq ↦ Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
  rcases List.mem_map.mp (List.getElem_mem hi) with ⟨r₁, hr₁, hEq₁⟩
  rcases List.mem_map.mp (List.getElem_mem hj) with ⟨r₂, hr₂, hEq₂⟩
  have hlen : ((subdivideWord w M)[i]'hi).length = ((subdivideWord w M)[j]'hj).length := by
    rw [← hEq₁, ← hEq₂, List.length_append, List.length_append,
      mem_wordsOfLength.mp hr₁, mem_wordsOfLength.mp hr₂]
  refine PiNat.disjoint_wordCylinder_iff.mpr fun h ↦ hne ?_
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs0 : s = [] := List.eq_nil_of_length_eq_zero <| by
      have := congr_arg List.length hs; rw [List.length_append] at this; omega
    subst hs0; simpa using hs
  · have hs0 : s = [] := List.eq_nil_of_length_eq_zero <| by
      have := congr_arg List.length hs; rw [List.length_append] at this; omega
    subst hs0; simpa using hs.symm

private lemma biUnion_subdivideWord (w : List Bool) {M : ℕ} (hwM : w.length ≤ M) :
    (⋃ v ∈ subdivideWord w M, PiNat.wordCylinder v) = PiNat.wordCylinder w := by
  ext Y
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨v, hv, hYv⟩
    exact (prefix_mem_subdivideWord hv).wordCylinder_subset hYv
  · intro hYw
    let r : List Bool := (prefixWord Y M).drop w.length
    have hrlen : r.length = M - w.length := by
      simp [r, length_prefixWord]
    have hEq : w ++ r = prefixWord Y M := by
      have hpref : w <+: prefixWord Y M := (mem_wordCylinder_iff_isPrefix hwM).mp hYw
      rcases hpref with ⟨t, ht⟩
      have hrt : r = t := by simp only [r, ← ht, List.drop_left]
      rw [hrt, ht]
    refine ⟨w ++ r, List.mem_map.mpr ⟨r, mem_wordsOfLength.mpr hrlen, rfl⟩, ?_⟩
    rw [hEq]
    exact prefixWord_self_mem_wordCylinder Y M

/-- Add as much of a single disjoint cylinder `w` as fits into bucket `(p, σ)` with target
measure `2⁻¹ ^ (p.length + d)`, without ever overshooting the target. -/
private def addPiece (d : ℕ) (p σ w : List Bool) (entries : List Entry) : List Entry :=
  let B := bucketOf entries p σ
  let M := max (max w.length (p.length + d)) (maxLenList B)
  let a := scaledSum B M
  let T := 2 ^ (M - (p.length + d))
  if a < T then
    let piece := (subdivideWord w M).take (T - a)
    entries ++ piece.map (fun v ↦ ((p, σ), v))
  else
    entries

private lemma primrec_addPiece :
    Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦
      addPiece q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  let hd : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hp : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hσ : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hw : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hent : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.2) :=
    Primrec.snd
  let hB := primrec_bucketOf.comp (hent.pair (hp.pair hσ))
  let hpd := Primrec.nat_add.comp (Primrec.list_length.comp hp) hd
  let hM := Primrec.nat_max.comp
    (Primrec.nat_max.comp (Primrec.list_length.comp hw) hpd)
    (primrec_maxLenList.comp hB)
  let ha := primrec_scaledSum.comp hB hM
  let hT := primrec_pow2.comp (Primrec.nat_sub.comp hM hpd)
  let hpiece := Primrec.list_take.comp (Primrec.nat_sub.comp hT ha)
    (primrec_subdivideWord.comp hw hM)
  let hmapped := Primrec.list_map hpiece
    (Primrec.pair ((hp.pair hσ).comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.ite (Primrec.nat_lt.comp ha hT) (Primrec.list_append.comp hent hmapped) hent

private lemma isPrefix_addPiece (d : ℕ) (p σ w : List Bool) (entries : List Entry) :
    entries <+: addPiece d p σ w entries := by
  dsimp only [addPiece]
  split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

private lemma bucketOf_append_map_ne {p σ p' σ' : List Bool} {entries : List Entry}
    {piece : List (List Bool)} (hne : (p', σ') ≠ (p, σ)) :
    bucketOf (entries ++ piece.map (fun v ↦ ((p, σ), v))) p' σ' = bucketOf entries p' σ' := by
  simp only [bucketOf, List.filter_append, List.map_append]
  have hempty : (piece.map (fun v ↦ ((p, σ), v))).filter
      (fun e ↦ decide (e.1 = (p', σ'))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨_, _, rfl⟩
    simp [Ne.symm hne]
  rw [hempty, List.map_nil, List.append_nil]

private lemma addPiece_invariants {d : ℕ} {p σ w : List Bool} {entries : List Entry}
    (hdisj : entries.Pairwise fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2))
    (hdisj_w : ∀ e ∈ entries, Disjoint (PiNat.wordCylinder e.2) (PiNat.wordCylinder w))
    (hbound : ∀ p' σ',
      ((bucketOf entries p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
        (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) :
    let entries' := addPiece d p σ w entries
    entries'.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) ∧
    (∀ p' σ',
      ((bucketOf entries' p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
        (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) ∧
    (∀ e ∈ entries', e ∈ entries ∨ (e.1 = (p, σ) ∧ w <+: e.2)) ∧
    (PiNat.wordCylinder w ⊆ ⋃ u ∈ bucketOf entries' p σ, PiNat.wordCylinder u ∨
      ((bucketOf entries' p σ).map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
        (2 : ℝ≥0∞)⁻¹ ^ (p.length + d)) := by
  dsimp only [addPiece]
  set B := bucketOf entries p σ
  set M := max (max w.length (p.length + d)) (maxLenList B)
  set a := scaledSum B M
  set T := 2 ^ (M - (p.length + d))
  have hwM : w.length ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hpdM : p.length + d ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hBM : ∀ u ∈ B, u.length ≤ M := fun u hu ↦ (length_le_maxLenList hu).trans (le_max_right _ _)
  have hBsum : (B.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
      (a : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M := sum_two_inv_pow_eq_scaledSum hBM
  have hTmul : (T : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M = (2 : ℝ≥0∞)⁻¹ ^ (p.length + d) :=
    two_pow_mul_inv_pow hpdM
  by_cases hlt : a < T
  · simp only [hlt, ↓reduceIte]
    set piece := (subdivideWord w M).take (T - a)
    have hpiece_sub : ∀ v ∈ piece, v ∈ subdivideWord w M := fun v hv ↦ List.mem_of_mem_take hv
    have hpiece_len : ∀ v ∈ piece, v.length = M := fun v hv ↦
      length_mem_subdivideWord hwM (hpiece_sub v hv)
    have hpiece_pref : ∀ v ∈ piece, w <+: v := fun v hv ↦
      prefix_mem_subdivideWord (hpiece_sub v hv)
    have hpiece_disj : piece.Pairwise fun u v ↦
        Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v) :=
      (pairwise_disjoint_subdivideWord w M).take
    have hnew_disj : (entries ++ piece.map (fun v ↦ ((p, σ), v))).Pairwise
        fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2) := by
      rw [List.pairwise_append]
      refine ⟨hdisj, ?_, fun e he e' he' ↦ ?_⟩
      · rw [List.pairwise_map]
        exact hpiece_disj
      · rcases List.mem_map.mp he' with ⟨v, hv, rfl⟩
        exact (hdisj_w e he).mono_right (hpiece_pref v hv).wordCylinder_subset
    have hbucket_eq : bucketOf (entries ++ piece.map (fun v ↦ ((p, σ), v))) p σ = B ++ piece := by
      simp only [bucketOf, B, List.filter_append, List.map_append]
      congr 1
      have hfilt : (piece.map (fun v ↦ ((p, σ), v))).filter (fun e ↦ decide (e.1 = (p, σ))) =
          piece.map (fun v ↦ ((p, σ), v)) := by
        rw [List.filter_eq_self]
        intro e he
        rcases List.mem_map.mp he with ⟨_, _, rfl⟩
        simp
      rw [hfilt, List.map_map]
      simp
    have hpiece_sum : (piece.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
        (piece.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M := by
      have hcongr : piece.map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length) =
          List.replicate piece.length ((2 : ℝ≥0∞)⁻¹ ^ M) := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [List.getElem_map, List.getElem_replicate]
        rw [hpiece_len _ (List.getElem_mem (by simpa using hi₁))]
      rw [hcongr, List.sum_replicate, nsmul_eq_mul]
    have hnew_sum : ((B ++ piece).map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
        ((a + piece.length : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M := by
      rw [List.map_append, List.sum_append, hBsum, hpiece_sum, Nat.cast_add, add_mul]
    have hlen_le : piece.length ≤ T - a := List.length_take_le _ _
    have ha_add_le : a + piece.length ≤ T := by omega
    refine ⟨hnew_disj, fun p' σ' ↦ ?_, fun e he ↦ ?_, ?_⟩
    · by_cases hEq : (p', σ') = (p, σ)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        rw [hbucket_eq, hnew_sum, ← hTmul]
        gcongr
      · rw [bucketOf_append_map_ne hEq]
        exact hbound p' σ'
    · rcases List.mem_append.mp he with he | he
      · exact Or.inl he
      · rcases List.mem_map.mp he with ⟨v, hv, rfl⟩
        exact Or.inr ⟨rfl, hpiece_pref v hv⟩
    · by_cases htake : T - a ≤ (subdivideWord w M).length
      · right
        rw [hbucket_eq, hnew_sum, ← hTmul]
        have hplen : piece.length = T - a := List.length_take_of_le htake
        rw [hplen, Nat.add_sub_of_le hlt.le]
      · left
        have hpeq : piece = subdivideWord w M := List.take_of_length_le (Nat.le_of_not_ge htake)
        rw [hbucket_eq, hpeq, ← biUnion_subdivideWord w hwM]
        intro Y hY
        rcases Set.mem_iUnion₂.mp hY with ⟨v, hv, hYv⟩
        exact Set.mem_iUnion₂.mpr ⟨v, List.mem_append_right B hv, hYv⟩
  · simp only [hlt, ↓reduceIte]
    have hTle : T ≤ a := Nat.le_of_not_lt hlt
    have hale : a ≤ T := by
      have hle := hbound p σ
      rw [hBsum, ← hTmul] at hle
      have hne0 : (2 : ℝ≥0∞)⁻¹ ^ M ≠ 0 :=
        pow_ne_zero M (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      have hnetop : (2 : ℝ≥0∞)⁻¹ ^ M ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
      exact Nat.cast_le.mp ((ENNReal.mul_le_mul_iff_left hne0 hnetop).mp hle)
    refine ⟨hdisj, hbound, fun e he ↦ Or.inl he, Or.inr ?_⟩
    rw [hBsum, le_antisymm hale hTle, hTmul]

/-- Process a candidate cylinder `τ` for bucket `(p, σ)` by folding `addPiece` over the unused
subcylinders `cylinderDiffList τ (entries.map Prod.snd)`. -/
private def processCandidate (d : ℕ) (p σ τ : List Bool) (entries : List Entry) : List Entry :=
  (cylinderDiffList τ (entries.map Prod.snd)).foldl (fun acc w ↦ addPiece d p σ w acc) entries

private lemma primrec_processCandidate :
    Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦
      processCandidate q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  let hd : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hp : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hσ : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hτ : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hent : Primrec (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry ↦ q.2) :=
    Primrec.snd
  let hused := Primrec.list_map hent (Primrec.snd.comp Primrec.snd).to₂
  let hdiff := primrec_cylinderDiffList.comp hτ hused
  have hstep : Primrec₂ (fun (q : (((ℕ × List Bool) × List Bool) × List Bool) × List Entry)
      (r : List Entry × List Bool) ↦
      addPiece q.1.1.1.1 q.1.1.1.2 q.1.1.2 r.2 r.1) :=
    (primrec_addPiece.comp
      (((((hd.comp Primrec.fst).pair (hp.comp Primrec.fst)).pair
        (hσ.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.snd))).to₂
  exact Primrec.list_foldl hdiff hent hstep

private lemma processCandidate_invariants {d : ℕ} {p σ τ : List Bool} {entries : List Entry}
    (hdisj : entries.Pairwise fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2))
    (hbound : ∀ p' σ',
      ((bucketOf entries p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
        (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) :
    let entries' := processCandidate d p σ τ entries
    entries <+: entries' ∧
    entries'.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) ∧
    (∀ p' σ',
      ((bucketOf entries' p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
        (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) ∧
    (∀ e ∈ entries', e ∈ entries ∨ (e.1 = (p, σ) ∧ τ <+: e.2)) ∧
    ((PiNat.wordCylinder τ \ ⋃ e ∈ entries, PiNat.wordCylinder e.2) ⊆
        ⋃ u ∈ bucketOf entries' p σ, PiNat.wordCylinder u ∨
      ((bucketOf entries' p σ).map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
        (2 : ℝ≥0∞)⁻¹ ^ (p.length + d)) := by
  let ws := cylinderDiffList τ (entries.map Prod.snd)
  have hws_pf : InformationTheory.IsPrefixFree {w : List Bool | w ∈ ws} :=
    isPrefixFree_cylinderDiffList τ (entries.map Prod.snd)
  have hws_nodup : ws.Nodup := nodup_cylinderDiffList τ (entries.map Prod.snd)
  have hws_disj_self : ws.Pairwise fun u v ↦
      Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    have hne : ws[i]'hi ≠ ws[j]'hj :=
      fun hEq ↦ Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hws_nodup).mp hEq)
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      hne (h.elim (fun h1 ↦ hws_pf _ (List.getElem_mem hi) _ (List.getElem_mem hj) h1)
        (fun h2 ↦ (hws_pf _ (List.getElem_mem hj) _ (List.getElem_mem hi) h2).symm))
  have hws_pref : ∀ w ∈ ws, τ <+: w := fun w hw ↦
    (mem_cylinderDiffList_iff.mp hw).2.1
  have hws_disj_ent : ∀ w ∈ ws, ∀ e ∈ entries,
      Disjoint (PiNat.wordCylinder e.2) (PiNat.wordCylinder w) := by
    intro w hw e he
    have havoid : ∀ u ∈ entries.map Prod.snd, ¬ u <+: w :=
      (mem_cylinderDiffList_iff.mp hw).2.2
    have hlen : max τ.length (maxLenList (entries.map Prod.snd)) = w.length :=
      (mem_cylinderDiffList_iff.mp hw).1.symm
    have helen : e.2.length ≤ w.length := by
      rw [← hlen]
      exact (length_le_maxLenList (List.mem_map.mpr ⟨e, he, rfl⟩)).trans (le_max_right _ _)
    refine PiNat.disjoint_wordCylinder_iff.mpr fun h ↦ ?_
    rcases h with h1 | h2
    · exact havoid e.2 (List.mem_map.mpr ⟨e, he, rfl⟩) h1
    · have hEq : e.2 = w := (List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le helen)).symm
      exact havoid e.2 (List.mem_map.mpr ⟨e, he, rfl⟩) (hEq ▸ List.prefix_refl w)
  have hws_union : PiNat.wordCylinder τ \ ⋃ e ∈ entries, PiNat.wordCylinder e.2 =
      ⋃ w ∈ ws, PiNat.wordCylinder w := by
    have hmap : (⋃ u ∈ entries.map Prod.snd, PiNat.wordCylinder u) =
        ⋃ e ∈ entries, PiNat.wordCylinder e.2 := by
      ext Y
      simp only [Set.mem_iUnion, List.mem_map, exists_prop]
      exact ⟨fun ⟨_, ⟨e, he, hEq⟩, hYu⟩ ↦ ⟨e, he, hEq ▸ hYu⟩,
        fun ⟨e, he, hYe⟩ ↦ ⟨e.2, ⟨e, he, rfl⟩, hYe⟩⟩
    rw [← hmap, wordCylinder_diff_biUnion_eq_cylinderDiffList]
  -- Induct over a list `ls` whose cylinders are pairwise disjoint and disjoint from `acc`.
  have hfold : ∀ (ls : List (List Bool)) (acc : List Entry),
      ls.Pairwise (fun u v ↦ Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v)) →
      (∀ w ∈ ls, τ <+: w) →
      (∀ w ∈ ls, ∀ e ∈ acc, Disjoint (PiNat.wordCylinder e.2) (PiNat.wordCylinder w)) →
      acc.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) →
      (∀ p' σ', ((bucketOf acc p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
        (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) →
      let acc' := ls.foldl (fun a w ↦ addPiece d p σ w a) acc
      acc <+: acc' ∧
      acc'.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) ∧
      (∀ p' σ', ((bucketOf acc' p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
        (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) ∧
      (∀ e ∈ acc', e ∈ acc ∨ (e.1 = (p, σ) ∧ τ <+: e.2)) ∧
      ((⋃ w ∈ ls, PiNat.wordCylinder w) ⊆ ⋃ u ∈ bucketOf acc' p σ, PiNat.wordCylinder u ∨
        ((bucketOf acc' p σ).map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
          (2 : ℝ≥0∞)⁻¹ ^ (p.length + d)) := by
    intro ls
    induction ls with
    | nil =>
      intro acc _ _ _ hda hba
      exact ⟨List.prefix_refl _, hda, hba, fun _ h ↦ Or.inl h, Or.inl (by simp)⟩
    | cons w rest ih =>
      intro acc hls_disj hls_pref hls_acc hda hba
      rw [List.pairwise_cons] at hls_disj
      have hinv := addPiece_invariants (d := d) (p := p) (σ := σ) (w := w)
        hda (hls_acc w List.mem_cons_self) hba
      let acc₁ := addPiece d p σ w acc
      have hpref₁ : acc <+: acc₁ := isPrefix_addPiece d p σ w acc
      have hrest_acc₁ : ∀ w' ∈ rest, ∀ e ∈ acc₁,
          Disjoint (PiNat.wordCylinder e.2) (PiNat.wordCylinder w') := by
        intro w' hw' e he
        rcases hinv.2.2.1 e he with he0 | ⟨_, hwe⟩
        · exact hls_acc w' (List.mem_cons_of_mem w hw') e he0
        · exact (hls_disj.1 w' hw').mono_left hwe.wordCylinder_subset
      have hih := ih acc₁ hls_disj.2 (fun w' hw' ↦ hls_pref w' (List.mem_cons_of_mem w hw'))
        hrest_acc₁ hinv.1 hinv.2.1
      refine ⟨hpref₁.trans hih.1, hih.2.1, hih.2.2.1, fun e he ↦ ?_, ?_⟩
      · rcases hih.2.2.2.1 e he with he₁ | hnew
        · rcases hinv.2.2.1 e he₁ with he₀ | ⟨hk, hwe⟩
          · exact Or.inl he₀
          · exact Or.inr ⟨hk, (hls_pref w List.mem_cons_self).trans hwe⟩
        · exact Or.inr hnew
      · have hmono_bucket : bucketOf acc₁ p σ ⊆
            bucketOf (rest.foldl (fun a w ↦ addPiece d p σ w a) acc₁) p σ :=
          fun u hu ↦ by
            rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
            rcases List.mem_filter.mp he with ⟨he1, he2⟩
            exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hih.1.subset he1, he2⟩, rfl⟩
        have hsum_mono : ((bucketOf acc₁ p σ).map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
            ((bucketOf (rest.foldl (fun a w ↦ addPiece d p σ w a) acc₁) p σ).map
              (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum := by
          rcases hih.1 with ⟨tail, htail⟩
          simp only [bucketOf, ← htail, List.filter_append, List.map_append, List.sum_append]
          exact le_self_add
        rcases hinv.2.2.2 with hw_cov | hw_full
        · rcases hih.2.2.2.2 with hrest_cov | hrest_full
          · left
            intro Y hY
            rcases Set.mem_iUnion₂.mp hY with ⟨u, hu, hYu⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · rcases Set.mem_iUnion₂.mp (hw_cov hYu) with ⟨v, hv, hYv⟩
              exact Set.mem_iUnion₂.mpr ⟨v, hmono_bucket hv, hYv⟩
            · exact hrest_cov (Set.mem_iUnion₂.mpr ⟨u, hu', hYu⟩)
          · exact Or.inr hrest_full
        · right
          exact le_antisymm (hih.2.2.1 p σ) (hw_full ▸ hsum_mono)
  have hres := hfold ws entries hws_disj_self hws_pref hws_disj_ent hdisj hbound
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, ?_⟩
  simpa only [hws_union, processCandidate] using hres.2.2.2.2

/-- Enumerate halting pairs `(p, n)` such that `List.replicate n false ∈ univPrefixMachine p []`,
given a `Nat.Partrec.Code` computing `fun p ↦ univPrefixMachine p []`. -/
private def haltingProgs (uCode : Nat.Partrec.Code) (s : ℕ) : List (List Bool × ℕ) :=
  (List.range s).filterMap fun k ↦
    (Encodable.decode (α := List Bool) k).bind fun p ↦
      if Encodable.encode p = k then
        (uCode.evaln s k).bind fun m ↦
          (Encodable.decode (α := List Bool) m).bind fun x ↦
            if x.all (fun b ↦ !b) then some (p, x.length) else none
      else none

private lemma primrec_haltingProgs (uCode : Nat.Partrec.Code) :
    Primrec (haltingProgs uCode) := by
  have hallFalse : Primrec (fun x : List Bool ↦ x.all (fun b ↦ !b)) := by
    have hR : PrimrecRel (fun (b : Bool) (_ : Unit) ↦ b = false) :=
      Primrec.eq.comp Primrec.fst (Primrec.const false)
    refine ((PrimrecRel.forall_mem_list hR).comp Primrec.id (Primrec.const ())).decide.of_eq
      fun x ↦ Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])
  have hevaln : Primrec (fun p : (ℕ × ℕ) × List Bool ↦ uCode.evaln p.1.1 p.1.2) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp Primrec.fst).pair (Primrec.const uCode)).pair
        (Primrec.snd.comp Primrec.fst))
  have hinner3 : Primrec₂ (fun (q : ((ℕ × ℕ) × List Bool) × ℕ) (x : List Bool) ↦
      if x.all (fun b ↦ !b) then some (q.1.2, x.length) else none) :=
    (Primrec.ite
      (Primrec.eq.comp (hallFalse.comp Primrec.snd) (Primrec.const true))
      (Primrec.option_some.comp
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.list_length.comp Primrec.snd)))
      (Primrec.const none)).to₂
  have hinner2 : Primrec₂ (fun (q : (ℕ × ℕ) × List Bool) (m : ℕ) ↦
      (Encodable.decode (α := List Bool) m).bind fun x ↦
        if x.all (fun b ↦ !b) then some (q.2, x.length) else none) :=
    (Primrec.option_bind (Primrec.decode.comp Primrec.snd) hinner3).to₂
  have hinner1 : Primrec₂ (fun (q : ℕ × ℕ) (p : List Bool) ↦
      if Encodable.encode p = q.2 then
        (uCode.evaln q.1 q.2).bind fun m ↦
          (Encodable.decode (α := List Bool) m).bind fun x ↦
            if x.all (fun b ↦ !b) then some (p, x.length) else none
      else none) :=
    (Primrec.ite
      (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.option_bind hevaln hinner2)
      (Primrec.const none)).to₂
  have hfn : Primrec₂ (fun (s k : ℕ) ↦
      (Encodable.decode (α := List Bool) k).bind fun p ↦
        if Encodable.encode p = k then
          (uCode.evaln s k).bind fun m ↦
            (Encodable.decode (α := List Bool) m).bind fun x ↦
              if x.all (fun b ↦ !b) then some (p, x.length) else none
        else none) :=
    (Primrec.option_bind (Primrec.decode.comp Primrec.snd) hinner1).to₂
  have hred : Primrec (fun l : List (Option (List Bool × ℕ)) ↦ l.reduceOption) := by
    have hcons : Primrec₂ (fun (_ : List (Option (List Bool × ℕ)))
        (p : Option (List Bool × ℕ) × List (Option (List Bool × ℕ)) × List (List Bool × ℕ)) ↦
        Option.casesOn (motive := fun _ ↦ List (List Bool × ℕ)) p.1 p.2.2
          (fun v ↦ v :: p.2.2)) :=
      (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp Primrec.snd
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂).to₂
    refine (Primrec.list_rec Primrec.id (Primrec.const []) hcons).of_eq fun l ↦ ?_
    induction l with
    | nil => rfl
    | cons a as ih =>
      dsimp only at ih ⊢
      cases a with
      | none => simpa [List.reduceOption] using ih
      | some v => simpa [List.reduceOption] using congr_arg (v :: ·) ih
  refine (hred.comp (Primrec.list_map Primrec.list_range hfn)).of_eq fun s ↦ ?_
  have haux : ∀ (l : List ℕ) (f : ℕ → Option (List Bool × ℕ)),
      (l.map f).reduceOption = l.filterMap f := by
    intro l f
    induction l with
    | nil => rfl
    | cons a as _ =>
      cases hfa : f a with
      | none => simp [List.reduceOption, hfa]
      | some v => simp [List.reduceOption, hfa]
  exact haux (List.range s) _

private def allWordsUpTo (s : ℕ) : List (List Bool) :=
  ((List.range (s + 1)).map wordsOfLength).flatten

private lemma primrec_allWordsUpTo : Primrec allWordsUpTo := by
  have hflat : Primrec (fun l : List (List (List Bool)) ↦ l.flatten) := by
    refine (Primrec.list_foldr Primrec.id (Primrec.const [])
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l ↦ ?_
    induction l with
    | nil => rfl
    | cons a as ih => simpa using congr_arg (a ++ ·) ih
  exact hflat.comp (Primrec.list_map (Primrec.list_range.comp (Primrec.succ))
    (primrec_wordsOfLength.comp Primrec.snd).to₂)

private lemma mem_allWordsUpTo_iff {s : ℕ} {τ : List Bool} :
    τ ∈ allWordsUpTo s ↔ τ.length ≤ s := by
  simp only [allWordsUpTo, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, hτ⟩
    rw [mem_wordsOfLength.mp hτ]
    omega
  · intro hle
    exact ⟨wordsOfLength τ.length, ⟨τ.length, Nat.lt_succ_of_le hle, rfl⟩,
      mem_wordsOfLength.mpr rfl⟩

/-- List of all active `(p, σ, τ)` triples eligible for processing at stage `s`. -/
private def stageTriples (c : Code) (uCode : Nat.Partrec.Code) (s : ℕ) :
    List ((List Bool × List Bool) × List Bool) :=
  let progs := haltingProgs uCode s
  let taus := allWordsUpTo s
  ((progs.map fun pn ↦
    ((wordsOfLength pn.2).map fun σ ↦
      (taus.filter fun τ ↦ computesPrefix c s τ σ).map fun τ ↦
        ((pn.1, σ), τ)).flatten).flatten)

private lemma primrec_stageTriples (c : Code) (uCode : Nat.Partrec.Code) :
    Primrec (stageTriples c uCode) := by
  have hflat : ∀ {α : Type} [Primcodable α], Primrec (fun l : List (List α) ↦ l.flatten) := by
    intro α _
    refine (Primrec.list_foldr Primrec.id (Primrec.const [])
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l ↦ ?_
    induction l with
    | nil => rfl
    | cons a as ih => simpa using congr_arg (a ++ ·) ih
  have hinner : Primrec₂ (fun (q : (ℕ × List (List Bool)) × (List Bool × ℕ)) (σ : List Bool) ↦
      (q.1.2.filter fun τ ↦ computesPrefix c q.1.1 τ σ).map fun τ ↦ ((q.2.1, σ), τ)) := by
    have hR : PrimrecRel (fun (τ : List Bool)
        (r : ((ℕ × List (List Bool)) × (List Bool × ℕ)) × List Bool) ↦
        computesPrefix c r.1.1.1 τ r.2 = true) :=
      Primrec.eq.comp
        ((primrec_computesPrefix c).comp
          (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
              Primrec.fst).pair
            (Primrec.snd.comp Primrec.snd)))
        (Primrec.const true)
    have hfilt : Primrec (fun r : ((ℕ × List (List Bool)) × (List Bool × ℕ)) × List Bool ↦
        r.1.1.2.filter fun τ ↦ computesPrefix c r.1.1.1 τ r.2) :=
      (hR.listFilter.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.id).of_eq
        fun r ↦ List.filter_congr fun _ _ ↦ by simp
    exact (Primrec.list_map hfilt
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd).to₂).to₂
  have hmid : Primrec₂ (fun (q : ℕ × List (List Bool)) (pn : List Bool × ℕ) ↦
      ((wordsOfLength pn.2).map fun σ ↦
        (q.2.filter fun τ ↦ computesPrefix c q.1 τ σ).map fun τ ↦ ((pn.1, σ), τ)).flatten) :=
    (hflat.comp (Primrec.list_map (primrec_wordsOfLength.comp (Primrec.snd.comp Primrec.snd))
      hinner)).to₂
  exact hflat.comp (Primrec.list_map (primrec_haltingProgs uCode)
    (hmid.comp (Primrec.pair Primrec.fst (primrec_allWordsUpTo.comp Primrec.fst)) Primrec.snd).to₂)

/-- Stage-`s` allocation table for level `d`. -/
private def stageEntries (c : Code) (uCode : Nat.Partrec.Code) (d : ℕ) : ℕ → List Entry
  | 0 => []
  | s + 1 =>
    (stageTriples c uCode (s + 1)).foldl
      (fun acc t ↦ processCandidate d t.1.1 t.1.2 t.2 acc)
      (stageEntries c uCode d s)

private lemma primrec_stageEntries (c : Code) (uCode : Nat.Partrec.Code) :
    Primrec₂ (stageEntries c uCode) := by
  have hstep : Primrec₂ (fun (d : ℕ) (p : ℕ × List Entry) ↦
      (stageTriples c uCode (p.1 + 1)).foldl
        (fun acc t ↦ processCandidate d t.1.1 t.1.2 t.2 acc) p.2) := by
    have hfstep : Primrec₂ (fun (q : ℕ × (ℕ × List Entry))
        (r : List Entry × ((List Bool × List Bool) × List Bool)) ↦
        processCandidate q.1 r.2.1.1 r.2.1.2 r.2.2 r.1) :=
      (primrec_processCandidate.comp
        (((((Primrec.fst.comp Primrec.fst).pair
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.fst.comp Primrec.snd))).to₂
    exact (Primrec.list_foldl
      ((primrec_stageTriples c uCode).comp
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd) hfstep).to₂
  refine (Primrec.nat_rec (Primrec.const []) hstep).of_eq fun d s ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only at ih ⊢
    rw [stageEntries, ih]

private lemma isPrefix_processCandidate (d : ℕ) (p σ τ : List Bool) (entries : List Entry) :
    entries <+: processCandidate d p σ τ entries := by
  have hfold : ∀ (ls : List (List Bool)) (acc : List Entry),
      acc <+: ls.foldl (fun a w ↦ addPiece d p σ w a) acc := by
    intro ls
    induction ls with
    | nil => intro acc; exact List.prefix_refl acc
    | cons w rest ih => intro acc; exact (isPrefix_addPiece d p σ w acc).trans (ih _)
  unfold processCandidate
  exact hfold _ entries

private lemma isPrefix_foldl_processCandidate (d : ℕ)
    (ts : List ((List Bool × List Bool) × List Bool)) (acc : List Entry) :
    acc <+: ts.foldl (fun a t ↦ processCandidate d t.1.1 t.1.2 t.2 a) acc := by
  induction ts generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons t rest ih => exact (isPrefix_processCandidate d t.1.1 t.1.2 t.2 acc).trans (ih _)

private lemma isPrefix_stageEntries_succ (c : Code) (uCode : Nat.Partrec.Code) (d s : ℕ) :
    stageEntries c uCode d s <+: stageEntries c uCode d (s + 1) :=
  isPrefix_foldl_processCandidate d _ _

private lemma isPrefix_stageEntries_of_le (c : Code) (uCode : Nat.Partrec.Code) (d : ℕ)
    {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    stageEntries c uCode d s₁ <+: stageEntries c uCode d s₂ := by
  induction hle with
  | refl => exact List.prefix_refl _
  | @step m _ ih => exact ih.trans (isPrefix_stageEntries_succ c uCode d m)

private lemma stageEntries_invariants (c : Code) (uCode : Nat.Partrec.Code) (d s : ℕ) :
    let E := stageEntries c uCode d s
    E.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) ∧
    (∀ p' σ', ((bucketOf E p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
      (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) ∧
    (∀ e ∈ E, (e.1.1, e.1.2.length) ∈ haltingProgs uCode s ∧
      ∃ s' τ', s' ≤ s ∧ computesPrefix c s' τ' e.1.2 = true ∧ τ' <+: e.2) := by
  have hhalt_mono : ∀ {a b : ℕ}, a ≤ b →
      ∀ pn ∈ haltingProgs uCode a, pn ∈ haltingProgs uCode b := by
    intro a b hab pn hpn
    simp only [haltingProgs, List.mem_filterMap, List.mem_range, Option.bind_eq_some_iff] at hpn ⊢
    rcases hpn with ⟨k, hk, p, hdec, hrest⟩
    refine ⟨k, lt_of_lt_of_le hk hab, p, hdec, ?_⟩
    split_ifs at hrest ⊢ with henc
    rcases Option.bind_eq_some_iff.mp hrest with ⟨m, hev, hrest2⟩
    exact Option.bind_eq_some_iff.mpr
      ⟨m, Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hab (Option.mem_def.mpr hev)), hrest2⟩
  induction s with
  | zero =>
    refine ⟨List.Pairwise.nil, fun p' σ' ↦ ?_, fun _ h ↦ nomatch h⟩
    simp [stageEntries, bucketOf]
  | succ s ih =>
    have hts : ∀ t ∈ stageTriples c uCode (s + 1),
        (t.1.1, t.1.2.length) ∈ haltingProgs uCode (s + 1) ∧
          computesPrefix c (s + 1) t.2 t.1.2 = true := by
      intro t ht
      simp only [stageTriples, List.mem_flatten, List.mem_map] at ht
      rcases ht with ⟨_, ⟨pn, hpn, rfl⟩, hmem1⟩
      rcases List.mem_flatten.mp hmem1 with ⟨_, hmem2, hmem3⟩
      rcases List.mem_map.mp hmem2 with ⟨σ, hσ, rfl⟩
      rcases List.mem_map.mp hmem3 with ⟨τ, hτ, rfl⟩
      rcases List.mem_filter.mp hτ with ⟨_, hcomp⟩
      exact ⟨(mem_wordsOfLength.mp hσ).symm ▸ hpn, hcomp⟩
    have hfold : ∀ (ts : List ((List Bool × List Bool) × List Bool)) (acc : List Entry),
        (∀ t ∈ ts, (t.1.1, t.1.2.length) ∈ haltingProgs uCode (s + 1) ∧
          computesPrefix c (s + 1) t.2 t.1.2 = true) →
        acc.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) →
        (∀ p' σ', ((bucketOf acc p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
          (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) →
        (∀ e ∈ acc, (e.1.1, e.1.2.length) ∈ haltingProgs uCode (s + 1) ∧
          ∃ s' τ', s' ≤ s + 1 ∧ computesPrefix c s' τ' e.1.2 = true ∧ τ' <+: e.2) →
        let acc' := ts.foldl (fun a t ↦ processCandidate d t.1.1 t.1.2 t.2 a) acc
        acc'.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) ∧
        (∀ p' σ', ((bucketOf acc' p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
          (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) ∧
        (∀ e ∈ acc', (e.1.1, e.1.2.length) ∈ haltingProgs uCode (s + 1) ∧
          ∃ s' τ', s' ≤ s + 1 ∧ computesPrefix c s' τ' e.1.2 = true ∧ τ' <+: e.2) := by
      intro ts
      induction ts with
      | nil => intro acc _ h1 h2 h3; exact ⟨h1, h2, h3⟩
      | cons t rest iht =>
        intro acc htall h1 h2 h3
        have ht0 := htall t List.mem_cons_self
        have hinv := processCandidate_invariants (d := d) (p := t.1.1) (σ := t.1.2) (τ := t.2)
          h1 h2
        refine iht _ (fun t' ht' ↦ htall t' (List.mem_cons_of_mem t ht')) hinv.2.1 hinv.2.2.1
          fun e he ↦ ?_
        rcases hinv.2.2.2.1 e he with he0 | ⟨he1, hτe⟩
        · exact h3 e he0
        · refine ⟨he1.symm ▸ ht0.1, s + 1, t.2, le_rfl, ?_, hτe⟩
          have hσEq : e.1.2 = t.1.2 := congr_arg Prod.snd he1
          rw [hσEq]
          exact ht0.2
    refine hfold (stageTriples c uCode (s + 1)) (stageEntries c uCode d s) hts ih.1 ih.2.1
      fun e he ↦ ?_
    rcases ih.2.2 e he with ⟨hhalt, s', τ', hs', hcomp, hpref⟩
    exact ⟨hhalt_mono (Nat.le_succ s) _ hhalt, s', τ', hs'.trans (Nat.le_succ s), hcomp, hpref⟩

private lemma stageEntries_process_triple {c : Code} {uCode : Nat.Partrec.Code} {d s : ℕ}
    {p σ τ : List Bool} (ht : ((p, σ), τ) ∈ stageTriples c uCode (s + 1)) :
    (∀ Y ∈ PiNat.wordCylinder τ,
        Y ∈ ⋃ e ∈ stageEntries c uCode d (s + 1), PiNat.wordCylinder e.2) ∨
      ((bucketOf (stageEntries c uCode d (s + 1)) p σ).map
        (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
        (2 : ℝ≥0∞)⁻¹ ^ (p.length + d) := by
  have hfold : ∀ (ts : List ((List Bool × List Bool) × List Bool)) (acc : List Entry),
      acc.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) →
      (∀ p' σ', ((bucketOf acc p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
        (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) →
      ((p, σ), τ) ∈ ts →
      let acc' := ts.foldl (fun a t ↦ processCandidate d t.1.1 t.1.2 t.2 a) acc
      (∀ Y ∈ PiNat.wordCylinder τ, Y ∈ ⋃ e ∈ acc', PiNat.wordCylinder e.2) ∨
        ((bucketOf acc' p σ).map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum =
          (2 : ℝ≥0∞)⁻¹ ^ (p.length + d) := by
    intro ts
    induction ts with
    | nil => intro _ _ _ h; exact nomatch h
    | cons t rest ih =>
      intro acc hdisj hbound hmem
      have hinv := processCandidate_invariants (d := d) (p := t.1.1) (σ := t.1.2) (τ := t.2)
        hdisj hbound
      let acc₁ := processCandidate d t.1.1 t.1.2 t.2 acc
      have hpref_rest :
          acc₁ <+: rest.foldl (fun a r ↦ processCandidate d r.1.1 r.1.2 r.2 a) acc₁ :=
        isPrefix_foldl_processCandidate d rest acc₁
      have hbound_final : ∀ p' σ',
          ((bucketOf (rest.foldl (fun a r ↦ processCandidate d r.1.1 r.1.2 r.2 a) acc₁) p' σ').map
            (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤ (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d) := by
        have hb : ∀ (ls : List ((List Bool × List Bool) × List Bool)) (a0 : List Entry),
            a0.Pairwise (fun a b ↦ Disjoint (PiNat.wordCylinder a.2) (PiNat.wordCylinder b.2)) →
            (∀ p' σ', ((bucketOf a0 p' σ').map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
              (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d)) →
            ∀ p' σ',
              ((bucketOf (ls.foldl (fun a r ↦ processCandidate d r.1.1 r.1.2 r.2 a) a0) p' σ').map
                (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤ (2 : ℝ≥0∞)⁻¹ ^ (p'.length + d) := by
          intro ls
          induction ls with
          | nil => intro a0 _ h0; exact h0
          | cons r rs ihr =>
            intro a0 hd0 hb0
            have hi := processCandidate_invariants (d := d) (p := r.1.1) (σ := r.1.2) (τ := r.2)
              hd0 hb0
            exact ihr _ hi.2.1 hi.2.2.1
        exact hb rest acc₁ hinv.2.1 hinv.2.2.1
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rcases hinv.2.2.2.2 with hcov | hfull
        · left
          intro Y hYτ
          by_cases hYacc : Y ∈ ⋃ e ∈ acc, PiNat.wordCylinder e.2
          · rcases Set.mem_iUnion₂.mp hYacc with ⟨e, he, hYe⟩
            exact Set.mem_iUnion₂.mpr ⟨e, (hinv.1.trans hpref_rest).subset he, hYe⟩
          · rcases Set.mem_iUnion₂.mp (hcov ⟨hYτ, hYacc⟩) with ⟨u, hu, hYu⟩
            rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
            exact Set.mem_iUnion₂.mpr ⟨e, hpref_rest.subset (List.mem_filter.mp he).1, hYu⟩
        · right
          have hmono_sum : ((bucketOf acc₁ p σ).map (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum ≤
              ((bucketOf (rest.foldl (fun a r ↦ processCandidate d r.1.1 r.1.2 r.2 a) acc₁) p σ).map
                (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum := by
            rcases hpref_rest with ⟨tail, htail⟩
            simp only [bucketOf, ← htail, List.filter_append, List.map_append, List.sum_append]
            exact le_self_add
          exact le_antisymm (hbound_final p σ) (hfull ▸ hmono_sum)
      · exact ih acc₁ hinv.2.1 hinv.2.2.1 hrest
  have hinv0 := stageEntries_invariants c uCode d s
  exact hfold (stageTriples c uCode (s + 1)) (stageEntries c uCode d s) hinv0.1 hinv0.2.1 ht

end HungrySetHelpers

section MainTheorems

/-- **Hirschfeldt–Nies–Stephan Theorem (Hungry-Sets Construction)**: every base for Martin-Löf
randomness `X : ℕ → Bool` is K-trivial.

*Reference*: Denis R. Hirschfeldt, André Nies, and Frank Stephan (2007), *"Using random sets as
oracles"*, *Journal of the London Mathematical Society* 75(3), 610–622, Theorem 3.2; André Nies
(2009), *Computability and Randomness*, Oxford University Press, Theorem 5.1.22. -/
theorem isKTrivial_of_isBaseForMartinLofRandom {X : ℕ → Bool}
    (hX : IsBaseForMartinLofRandom X) : IsKTrivial X := by
  obtain ⟨Z, hZ_rand, hXZ⟩ := isBaseForMartinLofRandom_iff.mp hX
  obtain ⟨c, hc⟩ := turingReducible_iff_exists_code.mp hXZ
  -- Extract a Nat.Partrec.Code `uCode` computing `fun p ↦ univPrefixMachine p []`.
  have hu_partrec : Partrec (fun p : List Bool ↦ univPrefixMachine p []) :=
    isPrefixFreeMachine_univPrefixMachine.1.comp Computable.id (Computable.const [])
  obtain ⟨uCode, huCode⟩ := Nat.Partrec.Code.exists_code.mp hu_partrec
  -- Soundness and completeness of `haltingProgs uCode`.
  have hhalt_sound : ∀ {s : ℕ} {p : List Bool} {n : ℕ},
      (p, n) ∈ haltingProgs uCode s → List.replicate n false ∈ univPrefixMachine p [] := by
    intro s p n hmem
    simp only [haltingProgs, List.mem_filterMap, List.mem_range, Option.bind_eq_some_iff] at hmem
    rcases hmem with ⟨k, _, p', _, hrest⟩
    split_ifs at hrest with henc
    rcases Option.bind_eq_some_iff.mp hrest with ⟨m, hev, hrest2⟩
    rcases Option.bind_eq_some_iff.mp hrest2 with ⟨x, hdec2, hrest3⟩
    split_ifs at hrest3 with hall
    rcases Prod.mk.inj (Option.some.inj hrest3) with ⟨hpEq', rfl⟩
    subst hpEq'
    have hx_rep : x = List.replicate x.length false := by
      refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
      have hbi := List.all_eq_true.mp hall (x[i]'hi₁) (List.getElem_mem hi₁)
      rw [List.getElem_replicate]
      simpa using hbi
    have heval : m ∈ uCode.eval (Encodable.encode p') :=
      henc ▸ Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hev)
    rw [huCode] at heval
    simp only [Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def, Encodable.encodek,
      Part.mem_map_iff] at heval
    rcases heval with ⟨p'', hp'', y, hy, hm⟩
    have hpEq : p'' = p' := (Option.some.inj hp'').symm
    subst hpEq
    have hyx : y = x := by
      have := congr_arg (Encodable.decode (α := List Bool)) hm
      rw [Encodable.encodek, hdec2] at this
      exact Option.some.inj this
    rwa [hyx, hx_rep] at hy
  have hhalt_complete : ∀ {p : List Bool} {n : ℕ},
      List.replicate n false ∈ univPrefixMachine p [] →
      ∃ s₀ : ℕ, ∀ s ≥ s₀, (p, n) ∈ haltingProgs uCode s := by
    intro p n hmem
    have heval : Encodable.encode (List.replicate n false) ∈ uCode.eval (Encodable.encode p) := by
      rw [huCode]
      simp only [Part.mem_bind_iff, Part.mem_ofOption, Option.mem_def, Encodable.encodek,
        Part.mem_map_iff]
      exact ⟨p, rfl, List.replicate n false, hmem, rfl⟩
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp heval
    refine ⟨max t (Encodable.encode p + 1), fun s hs ↦ ?_⟩
    have hts : t ≤ s := (le_max_left _ _).trans hs
    have hk : Encodable.encode p < s := (le_max_right _ _).trans hs
    have hevs : uCode.evaln s (Encodable.encode p) =
        some (Encodable.encode (List.replicate n false)) :=
      Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hts ht)
    simp only [haltingProgs, List.mem_filterMap, List.mem_range]
    refine ⟨Encodable.encode p, hk, ?_⟩
    simp [hevs, List.all_eq_true]
  -- Define the X-Martin-Löf test `G d`.
  let G : ℕ → Set (ℕ → Bool) := fun d ↦
    ⋃ (s : ℕ) (e ∈ stageEntries c uCode d s) (_ : e.1.2 = prefixWord X e.1.2.length),
      PiNat.wordCylinder e.2
  have hG_test : IsOracleMartinLofTest X G := by
    refine isOracleMartinLofTest_iff.mpr ⟨?_, fun d ↦ ?_⟩
    · -- Uniform X-c.e. openness of G
      let R : ℕ × List Bool → Prop := fun q ↦
        ∃ s : ℕ, ∃ e ∈ stageEntries c uCode q.1 s,
          e.1.2 = prefixWord X e.1.2.length ∧ e.2 = q.2
      have hR : REPredIn {(boolSeqSet X).oracle} R := by
        let P : (ℕ × List Bool) × ℕ → Prop := fun r ↦
          ∃ e ∈ stageEntries c uCode r.1.1 r.2,
            e.1.2 = prefixWord X e.1.2.length ∧ e.2 = r.1.2
        have hP : ComputablePredIn {(boolSeqSet X).oracle} P := by
          let rawCheck : ((ℕ × List Bool) × ℕ) × List Bool → Bool := fun x ↦
            (stageEntries c uCode x.1.1.1 x.1.2).any fun e ↦
              decide (e.1.2 = x.2.take e.1.2.length) && decide (e.2 = x.1.1.2)
          have hraw_prim : Primrec rawCheck := by
            have hRany : PrimrecRel (fun (e : Entry) (q : ((ℕ × List Bool) × ℕ) × List Bool) ↦
                e.1.2 = q.2.take e.1.2.length ∧ e.2 = q.1.1.2) :=
              (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.list_take.comp
                  (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                  (Primrec.snd.comp Primrec.snd))).and
                (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
                  (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
            refine ((PrimrecRel.exists_mem_list hRany).comp
              ((primrec_stageEntries c uCode).comp
                (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.snd.comp Primrec.fst))
              Primrec.id).decide.of_eq fun x ↦
              Bool.eq_iff_iff.mpr (by simp [rawCheck, List.any_eq_true])
          have hmaxLen : Primrec (fun r : (ℕ × List Bool) × ℕ ↦
              maxLenList ((stageEntries c uCode r.1.1 r.2).map (fun e ↦ e.1.2))) :=
            primrec_maxLenList.comp
              (Primrec.list_map
                ((primrec_stageEntries c uCode).comp
                  (Primrec.fst.comp Primrec.fst) Primrec.snd)
                (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).to₂)
          have hprefX : ComputableIn {(boolSeqSet X).oracle}
              (fun n : ℕ ↦ prefixWord X n) :=
            computableIn_prefixWord (computableIn_self_boolSeqSet X)
          have hcomp : ComputableIn {(boolSeqSet X).oracle}
              (fun r : (ℕ × List Bool) × ℕ ↦
                rawCheck (r, prefixWord X
                  (maxLenList ((stageEntries c uCode r.1.1 r.2).map (fun e ↦ e.1.2))))) :=
            hraw_prim.computableIn.comp
              (ComputableIn.pair ComputableIn.id (hprefX.comp hmaxLen.computableIn))
          refine computablePredIn_iff.mpr ⟨_, hcomp, fun r ↦ ?_⟩
          simp only [rawCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, P]
          refine exists_congr fun e ↦ and_congr_right fun he ↦ ?_
          have hle : e.1.2.length ≤
              maxLenList ((stageEntries c uCode r.1.1 r.2).map (fun e ↦ e.1.2)) :=
            length_le_maxLenList (List.mem_map.mpr ⟨e, he, rfl⟩)
          rw [take_prefixWord X hle]
        exact hP.rePredIn_exists_nat
      refine isUniformOracleCEOpenSeq_iff.mpr ⟨R, hR, fun d ↦ ?_⟩
      ext Y
      simp only [G, R, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨s, e, he, hpref, hYe⟩ ↦ ⟨e.2, ⟨s, e, he, hpref, rfl⟩, hYe⟩,
        fun ⟨u, ⟨s, e, he, hpref, hEq⟩, hYu⟩ ↦ ⟨s, e, he, hpref, hEq ▸ hYu⟩⟩
    · -- Measure bound: fairCoinMeasure (G d) ≤ 2⁻¹ ^ d
      let Gs : ℕ → Set (ℕ → Bool) := fun s ↦
        ⋃ (e ∈ stageEntries c uCode d s) (_ : e.1.2 = prefixWord X e.1.2.length),
          PiNat.wordCylinder e.2
      have hG_eq : G d = ⋃ s : ℕ, Gs s := rfl
      have hGs_mono : Monotone Gs := by
        intro s₁ s₂ hle Y hY
        rcases Set.mem_iUnion.mp hY with ⟨e, hY⟩
        rcases Set.mem_iUnion.mp hY with ⟨he, hY⟩
        rcases Set.mem_iUnion.mp hY with ⟨hpref, hYe⟩
        exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr
          ⟨(isPrefix_stageEntries_of_le c uCode d hle).subset he,
            Set.mem_iUnion.mpr ⟨hpref, hYe⟩⟩⟩
      rw [hG_eq, hGs_mono.measure_iUnion]
      refine iSup_le fun s ↦ ?_
      let domU : Set (List Bool) := {p : List Bool | (univPrefixMachine p []).Dom}
      have hdomU_pf : InformationTheory.IsPrefixFree domU :=
        isPrefixFreeMachine_univPrefixMachine.2 []
      have hdomU_kraft : (∑' p : domU, (2 : ℝ≥0∞)⁻¹ ^ p.val.length) ≤ 1 := by
        rw [← fairCoinMeasure_biUnion_of_isPrefixFree hdomU_pf]
        exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans fairCoinMeasure_univ.le
      let F : Finset (List Bool × ℕ) := (haltingProgs uCode s).toFinset
      have hinv := stageEntries_invariants c uCode d s
      have hGs_sub : Gs s ⊆
          ⋃ pn ∈ F, ⋃ u ∈ bucketOf (stageEntries c uCode d s) pn.1 (prefixWord X pn.2),
            PiNat.wordCylinder u := by
        intro Y hY
        rcases Set.mem_iUnion.mp hY with ⟨e, hY⟩
        rcases Set.mem_iUnion.mp hY with ⟨he, hY⟩
        rcases Set.mem_iUnion.mp hY with ⟨hpref, hYe⟩
        have hpn : (e.1.1, e.1.2.length) ∈ F := List.mem_toFinset.mpr (hinv.2.2 e he).1
        refine Set.mem_iUnion₂.mpr ⟨(e.1.1, e.1.2.length), hpn, Set.mem_iUnion₂.mpr ⟨e.2, ?_, hYe⟩⟩
        exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true (Prod.ext rfl hpref)⟩,
          rfl⟩
      calc fairCoinMeasure (Gs s)
          ≤ fairCoinMeasure (⋃ pn ∈ F,
              ⋃ u ∈ bucketOf (stageEntries c uCode d s) pn.1 (prefixWord X pn.2),
                PiNat.wordCylinder u) := MeasureTheory.measure_mono hGs_sub
        _ ≤ ∑ pn ∈ F, fairCoinMeasure
              (⋃ u ∈ bucketOf (stageEntries c uCode d s) pn.1 (prefixWord X pn.2),
                PiNat.wordCylinder u) := MeasureTheory.measure_biUnion_finset_le F _
        _ ≤ ∑ pn ∈ F, (2 : ℝ≥0∞)⁻¹ ^ (pn.1.length + d) := by
            refine Finset.sum_le_sum fun pn _ ↦ ?_
            have hdisj_b : (bucketOf (stageEntries c uCode d s) pn.1 (prefixWord X pn.2)).Pairwise
                fun u v ↦ Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v) := by
              rw [bucketOf, List.pairwise_map]
              exact hinv.1.filter _
            rw [fairCoinMeasure_biUnion_pairwise_disjoint hdisj_b]
            exact hinv.2.1 pn.1 (prefixWord X pn.2)
        _ = (2 : ℝ≥0∞)⁻¹ ^ d * ∑ pn ∈ F, (2 : ℝ≥0∞)⁻¹ ^ pn.1.length := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun pn _ ↦ by rw [pow_add, mul_comm]
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ d * ∑' p : domU, (2 : ℝ≥0∞)⁻¹ ^ p.val.length := by
            gcongr
            have hFsub : ∀ pn ∈ F, pn.1 ∈ domU := fun pn hpn ↦
              Part.dom_iff_mem.mpr ⟨List.replicate pn.2 false,
                hhalt_sound (List.mem_toFinset.mp hpn)⟩
            have hFinj : Function.Injective (fun pn : {x // x ∈ F} ↦
                (⟨pn.val.1, hFsub pn.val pn.property⟩ : domU)) := by
              intro a b h
              have hpEq : a.val.1 = b.val.1 := congr_arg Subtype.val h
              have h1 := hhalt_sound (List.mem_toFinset.mp a.property)
              have h2 := hhalt_sound (List.mem_toFinset.mp b.property)
              rw [← hpEq] at h2
              have hnEq : a.val.2 = b.val.2 := by
                simpa using congr_arg List.length (Part.mem_unique h1 h2)
              exact Subtype.ext (Prod.ext hpEq hnEq)
            let Fsub : Finset domU :=
                F.attach.map ⟨fun pn ↦ ⟨pn.val.1, hFsub pn.val pn.property⟩, hFinj⟩
            have hsumEq : (∑ pn ∈ F, (2 : ℝ≥0∞)⁻¹ ^ pn.1.length) =
                ∑ p ∈ Fsub, (2 : ℝ≥0∞)⁻¹ ^ p.val.length := by
              simp [Fsub, Finset.sum_attach
                (f := fun pn : List Bool × ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ pn.1.length)]
            rw [hsumEq]
            exact sum_le_tsum Fsub
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ d * 1 := by gcongr
        _ = (2 : ℝ≥0∞)⁻¹ ^ d := mul_one _
  -- Since Z is X-Martin-Löf random, pick d such that Z ∉ G d.
  have hnot_inter : Z ∉ ⋂ d : ℕ, G d := isOracleMartinLofRandom_iff.mp hZ_rand G hG_test
  rw [Set.mem_iInter] at hnot_inter
  push Not at hnot_inter
  obtain ⟨d, hZd⟩ := hnot_inter
  -- Define the unrelativized c.e. Kraft–Chaitin request set S_d.
  let S : Set (ℕ × List Bool) :=
    {q : ℕ × List Bool | ∃ s : ℕ, ∃ p : List Bool,
      (p, q.2.length) ∈ haltingProgs uCode s ∧
      p.length + d = q.1 ∧
      let B := bucketOf (stageEntries c uCode d s) p q.2
      let M := max (p.length + d) (maxLenList B)
      scaledSum B M = 2 ^ (M - (p.length + d))}
  have hS_re : REPred (· ∈ S) := by
    let P : (ℕ × List Bool) × ℕ → Prop := fun r ↦
      ∃ pn ∈ haltingProgs uCode r.2,
        pn.2 = r.1.2.length ∧ pn.1.length + d = r.1.1 ∧
        let B := bucketOf (stageEntries c uCode d r.2) pn.1 r.1.2
        let M := max (pn.1.length + d) (maxLenList B)
        scaledSum B M = 2 ^ (M - (pn.1.length + d))
    have hP_prim : PrimrecPred P := by
      have hR : PrimrecRel (fun (pn : List Bool × ℕ) (r : (ℕ × List Bool) × ℕ) ↦
          pn.2 = r.1.2.length ∧ pn.1.length + d = r.1.1 ∧
          let B := bucketOf (stageEntries c uCode d r.2) pn.1 r.1.2
          let M := max (pn.1.length + d) (maxLenList B)
          scaledSum B M = 2 ^ (M - (pn.1.length + d))) := by
        let hpn : Primrec (fun x : (List Bool × ℕ) × ((ℕ × List Bool) × ℕ) ↦ x.1) := Primrec.fst
        let hr : Primrec (fun x : (List Bool × ℕ) × ((ℕ × List Bool) × ℕ) ↦ x.2) := Primrec.snd
        let hp := Primrec.fst.comp hpn
        let hn := Primrec.snd.comp hpn
        let hq1 := Primrec.fst.comp (Primrec.fst.comp hr)
        let hσ := Primrec.snd.comp (Primrec.fst.comp hr)
        let hs := Primrec.snd.comp hr
        let hE := (primrec_stageEntries c uCode).comp (Primrec.const d) hs
        let hB := primrec_bucketOf.comp (hE.pair (hp.pair hσ))
        let hpd := Primrec.nat_add.comp (Primrec.list_length.comp hp) (Primrec.const d)
        let hM := Primrec.nat_max.comp hpd (primrec_maxLenList.comp hB)
        exact (Primrec.eq.comp hn (Primrec.list_length.comp hσ)).and
          ((Primrec.eq.comp hpd hq1).and
            (Primrec.eq.comp (primrec_scaledSum.comp hB hM)
              (primrec_pow2.comp (Primrec.nat_sub.comp hM hpd))))
      exact (PrimrecRel.exists_mem_list hR).comp
        ((primrec_haltingProgs uCode).comp Primrec.snd) Primrec.id
    refine (ComputablePred.rePred_exists
      (p := fun (q : ℕ × List Bool) (s : ℕ) ↦ P (q, s))
      hP_prim.computablePred).of_eq fun q ↦ ?_
    simp only [P, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, ⟨p, n⟩, hpn, rfl, hlen, hfull⟩
      exact ⟨s, p, hpn, hlen, hfull⟩
    · rintro ⟨s, p, hpn, hlen, hfull⟩
      exact ⟨s, (p, q.2.length), hpn, rfl, hlen, hfull⟩
  -- Prove the Kraft sum of S is ≤ 1 using pairwise disjointness of all buckets!
  have hS_kraft : (∑' q : S, (2 : ℝ≥0∞)⁻¹ ^ q.val.1) ≤ 1 := by
    let witness : S → ℕ × List Bool := fun q ↦
      let s := Classical.choose q.property
      let p := Classical.choose (Classical.choose_spec q.property)
      (s, p)
    have hwit_spec : ∀ q : S,
        let s := (witness q).1
        let p := (witness q).2
        (p, q.val.2.length) ∈ haltingProgs uCode s ∧
        p.length + d = q.val.1 ∧
        fairCoinMeasure (⋃ u ∈ bucketOf (stageEntries c uCode d s) p q.val.2,
          PiNat.wordCylinder u) = (2 : ℝ≥0∞)⁻¹ ^ q.val.1 := by
      intro q
      dsimp only [witness]
      set s := Classical.choose q.property
      have hs := Classical.choose_spec q.property
      set p := Classical.choose hs
      have hp := Classical.choose_spec hs
      refine ⟨hp.1, hp.2.1, ?_⟩
      have hinv := stageEntries_invariants c uCode d s
      have hdisj_b : (bucketOf (stageEntries c uCode d s) p q.val.2).Pairwise
          fun u v ↦ Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v) := by
        rw [bucketOf, List.pairwise_map]
        exact hinv.1.filter _
      rw [fairCoinMeasure_biUnion_pairwise_disjoint hdisj_b]
      set B := bucketOf (stageEntries c uCode d s) p q.val.2
      set M := max (p.length + d) (maxLenList B)
      have hBM : ∀ u ∈ B, u.length ≤ M := fun u hu ↦
        (length_le_maxLenList hu).trans (le_max_right _ _)
      rw [sum_two_inv_pow_eq_scaledSum hBM, hp.2.2, two_pow_mul_inv_pow (le_max_left _ _), hp.2.1]
    let Bset : S → Set (ℕ → Bool) := fun q ↦
      ⋃ u ∈ bucketOf (stageEntries c uCode d (witness q).1) (witness q).2 q.val.2,
        PiNat.wordCylinder u
    have hBset_disj : Pairwise fun q₁ q₂ : S ↦ Disjoint (Bset q₁) (Bset q₂) := by
      intro q₁ q₂ hne
      have hkey_ne : ((witness q₁).2, q₁.val.2) ≠ ((witness q₂).2, q₂.val.2) := by
        intro hEq
        rcases Prod.mk.inj hEq with ⟨hpEq, hσEq⟩
        have hdEq : q₁.val.1 = q₂.val.1 := by
          rw [← (hwit_spec q₁).2.1, ← (hwit_spec q₂).2.1, hpEq]
        exact hne (Subtype.ext (Prod.ext hdEq hσEq))
      rw [Set.disjoint_left]
      intro Y hY₁ hY₂
      rcases Set.mem_iUnion₂.mp hY₁ with ⟨u₁, hu₁, hYu₁⟩
      rcases Set.mem_iUnion₂.mp hY₂ with ⟨u₂, hu₂, hYu₂⟩
      rcases List.mem_map.mp hu₁ with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.mp hu₂ with ⟨e₂, he₂, rfl⟩
      rcases List.mem_filter.mp he₁ with ⟨he₁_mem, he₁_key⟩
      rcases List.mem_filter.mp he₂ with ⟨he₂_mem, he₂_key⟩
      have hk₁ : e₁.1 = ((witness q₁).2, q₁.val.2) := of_decide_eq_true he₁_key
      have hk₂ : e₂.1 = ((witness q₂).2, q₂.val.2) := of_decide_eq_true he₂_key
      have he_ne : e₁ ≠ e₂ := fun hEq ↦
        hkey_ne (hk₁.symm.trans ((congr_arg Prod.fst hEq).trans hk₂))
      let sMax := max (witness q₁).1 (witness q₂).1
      have hmem₁ : e₁ ∈ stageEntries c uCode d sMax :=
        (isPrefix_stageEntries_of_le c uCode d (le_max_left _ _)).subset he₁_mem
      have hmem₂ : e₂ ∈ stageEntries c uCode d sMax :=
        (isPrefix_stageEntries_of_le c uCode d (le_max_right _ _)).subset he₂_mem
      have hpw := (stageEntries_invariants c uCode d sMax).1
      obtain ⟨i₁, hi₁, hEq₁⟩ := List.getElem_of_mem hmem₁
      obtain ⟨i₂, hi₂, hEq₂⟩ := List.getElem_of_mem hmem₂
      have hi_ne : i₁ ≠ i₂ := fun hEq ↦ he_ne (hEq₁.symm.trans (by subst hEq; exact hEq₂))
      have hdij : Disjoint (PiNat.wordCylinder e₁.2) (PiNat.wordCylinder e₂.2) := by
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · simpa only [hEq₁, hEq₂] using List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ hlt
        · simpa only [hEq₁, hEq₂] using (List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ hgt).symm
      exact Set.disjoint_left.mp hdij hYu₁ hYu₂
    have hBset_meas : ∀ q : S, MeasurableSet (Bset q) := fun q ↦
      MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ PiNat.measurableSet_wordCylinder u
    have hcount : Countable S := S.to_countable
    calc (∑' q : S, (2 : ℝ≥0∞)⁻¹ ^ q.val.1)
        = ∑' q : S, fairCoinMeasure (Bset q) :=
          tsum_congr fun q ↦ (hwit_spec q).2.2.symm
      _ = fairCoinMeasure (⋃ q : S, Bset q) :=
          (MeasureTheory.measure_iUnion hBset_disj hBset_meas).symm
      _ ≤ fairCoinMeasure Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := fairCoinMeasure_univ
  -- Apply the Kraft–Chaitin Theorem to S.
  obtain ⟨cKC, hcKC⟩ := exists_prefixComplexity_le_of_rePred_kraft hS_re hS_kraft
  -- Prove that `(prefixComplexity (List.replicate n false) + d, prefixWord X n) ∈ S` for every n!
  refine isKTrivial_iff.mpr ⟨d + cKC, fun n ↦ ?_⟩
  obtain ⟨p, hp_len, hp_mem⟩ := exists_prog_prefixComplexity (List.replicate n false)
  obtain ⟨s₁, hs₁⟩ := hhalt_complete hp_mem
  obtain ⟨s₂, hs₂⟩ := computesPrefix_complete hc n
  let s := max s₁ s₂
  have hpn_mem : (p, n) ∈ haltingProgs uCode (s + 1) :=
    hs₁ (s + 1) ((le_max_left s₁ s₂).trans (Nat.le_succ s))
  have hcomp_s : computesPrefix c (s + 1) (prefixWord Z s₂) (prefixWord X n) = true :=
    computesPrefix_mono ((le_max_right s₁ s₂).trans (Nat.le_succ s)) hs₂
  have htau_mem : prefixWord Z s₂ ∈ allWordsUpTo (s + 1) :=
    mem_allWordsUpTo_iff.mpr
      (by rw [length_prefixWord]; exact (le_max_right s₁ s₂).trans (Nat.le_succ s))
  have htriple : ((p, prefixWord X n), prefixWord Z s₂) ∈ stageTriples c uCode (s + 1) := by
    simp only [stageTriples, List.mem_flatten, List.mem_map]
    refine ⟨_, ⟨(p, n), hpn_mem, rfl⟩, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
      ⟨prefixWord X n, mem_wordsOfLength.mpr (length_prefixWord X n), rfl⟩,
      List.mem_map.mpr ⟨prefixWord Z s₂, List.mem_filter.mpr ⟨htau_mem, hcomp_s⟩, rfl⟩⟩⟩
  have hfull : ((bucketOf (stageEntries c uCode d (s + 1)) p (prefixWord X n)).map
      (fun u ↦ (2 : ℝ≥0∞)⁻¹ ^ u.length)).sum = (2 : ℝ≥0∞)⁻¹ ^ (p.length + d) := by
    rcases stageEntries_process_triple htriple with hcov | hfull
    · exfalso
      have hZ_in : Z ∈ ⋃ e ∈ stageEntries c uCode d (s + 1), PiNat.wordCylinder e.2 :=
        hcov Z (prefixWord_self_mem_wordCylinder Z s₂)
      rcases Set.mem_iUnion₂.mp hZ_in with ⟨e, he, hZe⟩
      obtain ⟨_, s', τ', _, hcomp', hτ'e⟩ := (stageEntries_invariants c uCode d (s + 1)).2.2 e he
      have hZτ' : Z ∈ PiNat.wordCylinder τ' := hτ'e.wordCylinder_subset hZe
      have hpref' : e.1.2 = prefixWord X e.1.2.length := computesPrefix_sound hc hcomp' hZτ'
      exact hZd (Set.mem_iUnion.mpr ⟨s + 1, Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr
        ⟨he, Set.mem_iUnion.mpr ⟨hpref', hZe⟩⟩⟩⟩)
    · exact hfull
  have hmemS : (p.length + d, prefixWord X n) ∈ S := by
    refine ⟨s + 1, p, by rwa [length_prefixWord], rfl, ?_⟩
    set B := bucketOf (stageEntries c uCode d (s + 1)) p (prefixWord X n)
    set M := max (p.length + d) (maxLenList B)
    have hBM : ∀ u ∈ B, u.length ≤ M := fun u hu ↦
      (length_le_maxLenList hu).trans (le_max_right _ _)
    rw [sum_two_inv_pow_eq_scaledSum hBM,
      ← two_pow_mul_inv_pow (k := p.length + d) (M := M) (le_max_left _ _)] at hfull
    have hne0 : (2 : ℝ≥0∞)⁻¹ ^ M ≠ 0 :=
      pow_ne_zero M (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    have hnetop : (2 : ℝ≥0∞)⁻¹ ^ M ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
    exact Nat.cast_injective ((ENNReal.mul_left_inj hne0 hnetop).mp hfull)
  have hbound := hcKC (p.length + d) (prefixWord X n) hmemS
  rw [hp_len, Nat.add_assoc] at hbound
  exact hbound

/-- Every sequence `X : ℕ → Bool` that is low for Martin-Löf randomness is a base for
Martin-Löf randomness (via the Kučera–Gács theorem). -/
theorem isBaseForMartinLofRandom_of_isLowForMartinLofRandom {X : ℕ → Bool}
    (hX : IsLowForMartinLofRandom X) : IsBaseForMartinLofRandom X := by
  obtain ⟨Z, hZ_mlr, hXZ⟩ := exists_isMartinLofRandom_turingReducible X
  exact ⟨Z, isLowForMartinLofRandom_iff_forall_imp.mp hX Z hZ_mlr, hXZ⟩

/-- Every sequence `X : ℕ → Bool` that is low for Martin-Löf randomness is K-trivial, proved
under standard Lean axioms via Kučera–Gács and the Hirschfeldt–Nies–Stephan hungry-sets
theorem. -/
theorem isKTrivial_of_isLowForMartinLofRandom {X : ℕ → Bool}
    (hX : IsLowForMartinLofRandom X) : IsKTrivial X :=
  isKTrivial_of_isBaseForMartinLofRandom
    (isBaseForMartinLofRandom_of_isLowForMartinLofRandom hX)

end MainTheorems

end PaperLib.Computability

