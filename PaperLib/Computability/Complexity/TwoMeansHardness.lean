/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.EuclideanKMeans
public import PaperLib.Computability.Complexity.PositiveNAESAT

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# NP-Completeness of Euclidean `2`-Means and `k`-Means Clustering

This module proves NP-hardness and NP-completeness (under standard Lean axioms) on multi-stack
Turing machines for **Euclidean `2`-Means (`TwoMeans`)** and **Euclidean `k`-Means
(`EuclideanKMeans`)** via a polynomial-time many-one reduction from `NAEEUThreeSAT`
(`TwoMeans.fromNAEEUThreeSAT`) that establishes an explicit rational additive cost gap
(`TwoMeans.fromNAEEUThreeSAT_gap`) between satisfiable and unsatisfiable instances.

## Main definitions

- `PaperLib.Computability.Complexity.NAEEUThreeSAT`: exact-3 distinct-variable NAE-SAT on
  `NAECNF ℕ`.
- `PaperLib.Computability.Complexity.TwoMeans.yesInstance`,
  `PaperLib.Computability.Complexity.TwoMeans.noInstance`,
  `PaperLib.Computability.Complexity.TwoMeans.gapOf`,
  `PaperLib.Computability.Complexity.TwoMeans.fromNAEEUThreeSAT`: polynomial-time gap reduction from
  `NAEEUThreeSAT` to `TwoMeans`.

## Main results

- `PaperLib.Computability.Complexity.TwoMeans.fromNAEEUThreeSAT_gap`,
  `PaperLib.Computability.Complexity.TwoMeans.fromNAEEUThreeSAT_mem_iff`,
  `PaperLib.Computability.Complexity.TwoMeans.fromNAEEUThreeSAT_mem_EuclideanKMeans_iff`.
- `PaperLib.Computability.Complexity.polyTimeReducible_NAEEUThreeSAT_TwoMeans`,
  `PaperLib.Computability.Complexity.polyTimeReducible_NAEEUThreeSAT_EuclideanKMeans`.
- `PaperLib.Computability.Complexity.TwoMeans_npHard`,
  `PaperLib.Computability.Complexity.TwoMeans_npComplete`,
  `PaperLib.Computability.Complexity.EuclideanKMeans_npHard`,
  `PaperLib.Computability.Complexity.EuclideanKMeans_npComplete`.

## References

- D. Aloise, A. Deshpande, P. Hansen, and P. Popat, *NP-hardness of Euclidean sum-of-squares
  clustering*, Mach. Learn. **75** (2009), no. 2, 245–248, doi:10.1007/s10994-009-5103-0.
- S. Dasgupta, *The hardness of `k`-means clustering*, Technical Report CS2008-0916, University of
  California, San Diego, 2008.

## Tags

computational complexity, NP-completeness, 2-means, k-means clustering, NAE-3SAT
-/

public section

namespace PaperLib.Computability.Complexity

open Finset _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-- Exact-3 distinct-variable not-all-equal satisfiability (`NAEEUThreeSAT`) on `NAECNF ℕ`. -/
@[expose] def NAEEUThreeSAT : Set (NAECNF ℕ) :=
  {φ | IsExactThreeDistinctCNF φ ∧ NAESatisfiable φ}

namespace TwoMeans

private def tokVars (ts : List ℕ) : List ℕ :=
  (List.range ts.length).flatMap fun i ↦
    let t := ts.getD i 0
    if !decide (t = 0) &&
        ((List.range i).all fun j ↦
          decide (ts.getD j 0 = 0) || !decide ((ts.getD j 0 - 1) / 2 = (t - 1) / 2)) then
      [(t - 1) / 2]
    else []

private def naeVars (φ : NAECNF ℕ) : List ℕ := tokVars (naeCNFToks φ)

private lemma mem_naeVars {φ : NAECNF ℕ} {u : ℕ} :
    u ∈ naeVars φ ↔ ∃ c ∈ φ, ∃ b : Bool, (u, b) ∈ c := by
  set ts := naeCNFToks φ
  simp only [naeVars, tokVars, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hu⟩
    split_ifs at hu with hcond
    · rw [List.mem_singleton] at hu
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      obtain ⟨p, c, q, r, hφ, hr, rfl⟩ := naeCNFToks_decomp φ hi
      have hseg : ts.getD ((naeCNFToks p).length + r) 0 = (naeClauseToks c).getD r 0 := by
        rw [show ts = naeCNFToks (p ++ c :: q) from congrArg naeCNFToks hφ]
        exact naeCNFToks_getD_seg p c q hr
      rw [hseg] at hcond hu
      have hrc : r < c.length := by
        by_contra hge
        have hreq : r = c.length := by rw [naeClauseToks_len] at hr; omega
        rw [hreq, naeClauseToks_getD_end] at hcond; exact hcond.1 rfl
      rw [naeClauseToks_getD_lt c hrc, naeLitTok_var] at hu
      exact ⟨c, hφ ▸ by simp, (c[r]'hrc).2, hu ▸ List.getElem_mem hrc⟩
    · nomatch hu
  · rintro ⟨c, hc, b, hmem⟩
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    obtain ⟨r, hr, hcr⟩ := List.getElem_of_mem hmem
    let P (i : ℕ) : Prop :=
      i < ts.length ∧ ts.getD i 0 ≠ 0 ∧ (ts.getD i 0 - 1) / 2 = u
    have hex : ∃ i, P i := by
      refine ⟨(naeCNFToks p).length + r, ?_, ?_, ?_⟩
      · simp [ts, naeCNFToks, List.flatMap_append, naeClauseToks_len]; omega
      · rw [show ts = naeCNFToks (p ++ c :: q) from rfl,
          naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
          naeClauseToks_getD_lt c hr]; exact naeLitTok_ne_zero _
      · rw [show ts = naeCNFToks (p ++ c :: q) from rfl,
          naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
          naeClauseToks_getD_lt c hr, naeLitTok_var, hcr]
    classical
    let i₀ := Nat.find hex
    obtain ⟨hi₀, hnz₀, hu₀⟩ := Nat.find_spec hex
    refine ⟨i₀, hi₀, ?_⟩
    have hprev : ((List.range i₀).all fun j ↦
        decide (ts.getD j 0 = 0) || !decide ((ts.getD j 0 - 1) / 2 = (ts.getD i₀ 0 - 1) / 2)) =
        true := by
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      intro j hj
      by_cases h0 : ts.getD j 0 = 0
      · exact Or.inl h0
      · right; intro heq
        exact Nat.find_min hex hj ⟨hj.trans hi₀, h0, heq.trans hu₀⟩
    have hts : naeCNFToks (p ++ c :: q) = ts := rfl
    change ts.getD i₀ 0 ≠ 0 at hnz₀; change (ts.getD i₀ 0 - 1) / 2 = u at hu₀
    rw [hts, hprev, decide_eq_false hnz₀]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_singleton, hu₀]

private lemma nodup_naeVars (φ : NAECNF ℕ) : (naeVars φ).Nodup := by
  set ts := naeCNFToks φ
  have hrec : ∀ n, ((List.range n).flatMap fun i ↦
      let t := ts.getD i 0
      if !decide (t = 0) &&
          ((List.range i).all fun j ↦
            decide (ts.getD j 0 = 0) || !decide ((ts.getD j 0 - 1) / 2 = (t - 1) / 2)) then
        [(t - 1) / 2]
      else []).Nodup := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]; dsimp only
      split_ifs with hcond
      · rw [List.nodup_append]; refine ⟨ih, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        simp only [List.mem_flatMap, List.mem_range] at hx
        obtain ⟨j, hj, hxj⟩ := hx
        split_ifs at hxj with hjc
        · rw [List.mem_singleton] at hxj
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hcond hjc
          rcases hcond.2 j hj with h0 | hne
          · exact absurd h0 hjc.1
          · exact fun h ↦ hne (hxj.symm.trans h)
        · nomatch hxj
      · simpa using ih
  exact hrec ts.length

private lemma computableInPolyTime_naeVars :
    ComputableInPolyTime encNAECNF encodeBinaryNatList naeVars := by
  let E := encodeProdList encodeBinaryNatList unaryUnit
  let EJ := encodeProdList E unaryUnit
  have hs : ComputableInPolyTime E encodeBinaryNatList Prod.fst := pfst
  have hi : ComputableInPolyTime E unaryUnit Prod.snd := psnd
  have ht := (hs.prodMk hi).comp computableInPolyTime_getD_binNatList
  have hnz := ((ht.prodMk (pconst 0)).comp computableInPolyTime_eq_binNat).not
  have hv := poly_tokVar ht
  have hsJ : ComputableInPolyTime EJ encodeBinaryNatList (fun q ↦ q.1.1) := pfst.comp pfst
  have hjJ : ComputableInPolyTime EJ unaryUnit Prod.snd := psnd
  have htj := (hsJ.prodMk hjJ).comp computableInPolyTime_getD_binNatList
  have hprev : ComputableInPolyTime E encodeBool
      (fun q : List ℕ × ℕ ↦ (List.range q.2).all fun j ↦
        decide (q.1.getD j 0 = 0) || !decide ((q.1.getD j 0 - 1) / 2 = (q.1.getD q.2 0 - 1) / 2)) :=
    (hi.forall_lt (((htj.prodMk (pconst 0)).comp computableInPolyTime_eq_binNat).or
      (((poly_tokVar htj).prodMk (pfst.comp hv)).comp computableInPolyTime_eq_binNat).not)).of_eq
      fun _ ↦ rfl
  have htok : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList tokVars :=
    (computableInPolyTime_build_flatMap_binNatList computableInPolyTime_length_binNatList
      (ComputableInPolyTime.ite (hnz.and hprev)
        (hv.comp computableInPolyTime_singleton_binNatList) (pconst []))).of_eq fun _ ↦ rfl
  exact poly_naeCNFToks.comp htok

private lemma dite_lt_pos_km {α : Type*} {a k : ℕ} (ha : a < k)
    (t : a < k → α) (e : ¬a < k → α) : dite (a < k) t e = t ha := by split_ifs; rfl

/-- Fixed accepted `TwoMeans` instance (`n = 2, d = 1, k = 2, bound = 0`). -/
def yesInstance : EuclideanKMeansInstance := ⟨2, 1, [[0], [2]], 2, 0⟩

/-- Fixed rejected `TwoMeans` instance (`n = 3, d = 1, points = [[0], [4], [8]], k = 2, bound = 2`)
whose optimal `2`-means cost is at least `4 = 2 + 2`. -/
def noInstance : EuclideanKMeansInstance := ⟨3, 1, [[0], [4], [8]], 2, 2⟩

private theorem yesInstance_mem : yesInstance ∈ TwoMeans := by
  refine ⟨rfl, ?_⟩
  obtain ⟨P, hPcard, hPsum⟩ :=
    EuclideanKMeans.exists_finpartition_sum_of_assign
      (fun v : Fin 2 ↦ v.val)
      (fun a ↦ if h : a < 2 then ⟨a, h⟩ else ⟨0, by decide⟩)
      (fun v ↦ v.isLt)
      (fun a ha ↦ by rw [dite_lt_pos_km ha])
      (kmeansClusterCost 1 [[0], [2]])
  refine ⟨P, hPcard, ?_⟩
  change kmeansCost 2 1 [[0], [2]] P ≤ 0
  rw [kmeansCost_eq_sum_parts, hPsum]
  refine sum_nonpos fun a ha ↦ ?_
  have ha' : a < 2 := Finset.mem_range.mp ha
  have hsub : (univ.filter fun v : Fin 2 ↦ v.val = a) = {⟨a, ha'⟩} := by
    ext v; simp [Fin.ext_iff]
  rw [hsub, kmeansClusterCost_singleton]

private theorem noInstance_gap (P : Finpartition (univ : Finset (Fin 3)))
    (hPcard : P.parts.card = 2) :
    (4 : ℚ) ≤ kmeansCost 3 1 [[0], [4], [8]] P := by
  have hex2 : ∃ C ∈ P.parts, 2 ≤ C.card := by
    by_contra hall; push Not at hall
    have hs : (P.parts.sup id).card = 3 := by rw [P.sup_parts, card_univ, Fintype.card_fin]
    have hsum3 : ∑ C ∈ P.parts, C.card = 3 := by
      calc ∑ C ∈ P.parts, C.card = (P.parts.sup id).card := by
            rw [sup_eq_biUnion, card_biUnion (fun A hA B hB hAB ↦ P.disjoint hA hB hAB)]; rfl
        _ = 3 := hs
    have hle2 : ∑ C ∈ P.parts, C.card ≤ P.parts.card :=
      (sum_le_sum (g := fun _ ↦ 1) fun C hC ↦ by have := hall C hC; omega).trans_eq (by simp)
    omega
  obtain ⟨C, hCP, hC2⟩ := hex2
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < C.card)
  have hCne : C.Nonempty := ⟨i, hi⟩
  have hCle3 : C.card ≤ 3 := (card_le_univ C).trans_eq (Fintype.card_fin 3)
  have hpair16 : (16 : ℚ) ≤ (pointCoord [[0], [4], [8]] i.val 0 -
      pointCoord [[0], [4], [8]] j.val 0) ^ 2 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num
  have hpair_symm : (16 : ℚ) ≤ (pointCoord [[0], [4], [8]] j.val 0 -
      pointCoord [[0], [4], [8]] i.val 0) ^ 2 := by
    linarith [show (pointCoord [[0], [4], [8]] j.val 0 - pointCoord [[0], [4], [8]] i.val 0) ^ 2 =
        (pointCoord [[0], [4], [8]] i.val 0 - pointCoord [[0], [4], [8]] j.val 0) ^ 2 by ring]
  have hCcost : (4 : ℚ) ≤ kmeansClusterCost 1 [[0], [4], [8]] C := by
    rw [kmeansClusterCost_eq_half_pairwise 1 [[0], [4], [8]] hCne]
    have hnum : (32 : ℚ) ≤ ∑ u ∈ C, ∑ w ∈ C, ∑ r ∈ Finset.range 1,
        (pointCoord [[0], [4], [8]] u.val r - pointCoord [[0], [4], [8]] w.val r) ^ 2 := by
      have hsub : ({i, j} : Finset (Fin 3)) ⊆ C := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h1 : ∑ u ∈ ({i, j} : Finset (Fin 3)), ∑ w ∈ ({i, j} : Finset (Fin 3)),
          ∑ r ∈ Finset.range 1,
            (pointCoord [[0], [4], [8]] u.val r - pointCoord [[0], [4], [8]] w.val r) ^ 2 ≤
          ∑ u ∈ C, ∑ w ∈ C, ∑ r ∈ Finset.range 1,
            (pointCoord [[0], [4], [8]] u.val r - pointCoord [[0], [4], [8]] w.val r) ^ 2 :=
        (sum_le_sum fun u _ ↦ sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).trans
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [sum_pair hij, sum_pair hij, sum_pair hij] at h1
      simp only [Finset.sum_range_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h1 ⊢
      linarith
    have hden_pos : (0 : ℚ) < 2 * (C.card : ℚ) := by have := hCne.card_pos; positivity
    have hden_le : 2 * (C.card : ℚ) ≤ 6 := by
      linarith [show (C.card : ℚ) ≤ 3 by exact_mod_cast hCle3]
    rw [le_div_iff₀ hden_pos]; linarith
  exact hCcost.trans (single_le_sum (fun B _ ↦ kmeansClusterCost_nonneg 1 [[0], [4], [8]] B) hCP)

private def naeClausePairVal (u : ℕ) (pol : Bool) (ℓA ℓB : NAELiteral ℕ) : ℚ :=
  if decide (u = ℓA.1) then
    if pol == ℓA.2 then (1 : ℚ) else -1
  else if decide (u = ℓB.1) then
    if pol == ℓB.2 then (-1 : ℚ) else 1
  else 0

private def naeCoordVal (V : List ℕ) (φ : NAECNF ℕ) (L : ℚ) (p r : ℕ) : ℚ :=
  let v := V.length
  let varIdx := p / 2
  let pol := decide (p % 2 = 0)
  if decide (r < v) then
    if decide (r = varIdx) then (if pol then L else -L) else 0
  else
    let t := r - v
    let c := φ.getD (t / 3) []
    let slot := t % 3
    let nextSlot := (slot + 1) % 3
    naeClausePairVal (V.getD varIdx 0) pol (c.getD slot (0, false)) (c.getD nextSlot (0, false))

private def naePoints (φ : NAECNF ℕ) : List (List ℚ) :=
  let V := naeVars φ
  let v := V.length
  let m := φ.length
  let L : ℚ := (((3 * m + 4) * v : ℕ) : ℚ)
  (List.range (2 * v)).map fun p ↦
    (List.range (v + 3 * m)).map fun r ↦ naeCoordVal V φ L p r

/-- Strict rational additive cost gap produced by `TwoMeans.fromNAEEUThreeSAT`. -/
def gapOf (φ : NAECNF ℕ) : ℚ :=
  if tokExact3Check (naeCNFToks φ) && decide (1 ≤ φ.length) then
    16 / ((naeVars φ).length : ℚ)
  else 2

/-- Polynomial-time reduction from `NAEEUThreeSAT` to `TwoMeans`. -/
def fromNAEEUThreeSAT (φ : NAECNF ℕ) : EuclideanKMeansInstance :=
  if !tokExact3Check (naeCNFToks φ) then noInstance
  else if decide (φ.length = 0) then yesInstance
  else
    let V := naeVars φ
    let v := V.length
    let m := φ.length
    let L : ℚ := (((3 * m + 4) * v : ℕ) : ℚ)
    let bound : ℚ := 2 * ((v - 1 : ℕ) : ℚ) * (L * L) + 12 * (m : ℚ) - (16 * (m : ℚ)) / (v : ℚ)
    ⟨2 * v, v + 3 * m, naePoints φ, 2, bound⟩

private lemma exactThree_clause {c : NAEClause ℕ} (h : c.length = 3 ∧ (c.map Prod.fst).Nodup) :
    ∃ ℓ₀ ℓ₁ ℓ₂, c = [ℓ₀, ℓ₁, ℓ₂] ∧ ℓ₀.1 ≠ ℓ₁.1 ∧ ℓ₀.1 ≠ ℓ₂.1 ∧ ℓ₁.1 ≠ ℓ₂.1 := by
  rcases c with _ | ⟨ℓ₀, _ | ⟨ℓ₁, _ | ⟨ℓ₂, _ | _⟩⟩⟩
  · exact absurd h.1 (by simp)
  · exact absurd h.1 (by simp)
  · exact absurd h.1 (by simp)
  · have hnd := h.2
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hnd
    exact ⟨ℓ₀, ℓ₁, ℓ₂, rfl, hnd.1.1, hnd.1.2, hnd.2.1⟩
  · exact absurd h.1 (by simp)

private lemma three_le_length_naeVars {φ : NAECNF ℕ} (hsyn : IsExactThreeDistinctCNF φ)
    (hm : 1 ≤ φ.length) : 3 ≤ (naeVars φ).length := by
  have hc0_mem : φ[0]'(by omega) ∈ φ := List.getElem_mem _
  obtain ⟨ℓ₀, ℓ₁, ℓ₂, hEq, h01, h02, h12⟩ := exactThree_clause (hsyn _ hc0_mem)
  have hm0 : ℓ₀.1 ∈ (naeVars φ).toFinset :=
    List.mem_toFinset.mpr (mem_naeVars.mpr ⟨φ[0]'(by omega), hc0_mem, ℓ₀.2, by rw [hEq]; simp⟩)
  have hm1 : ℓ₁.1 ∈ (naeVars φ).toFinset :=
    List.mem_toFinset.mpr (mem_naeVars.mpr ⟨φ[0]'(by omega), hc0_mem, ℓ₁.2, by rw [hEq]; simp⟩)
  have hm2 : ℓ₂.1 ∈ (naeVars φ).toFinset :=
    List.mem_toFinset.mpr (mem_naeVars.mpr ⟨φ[0]'(by omega), hc0_mem, ℓ₂.2, by rw [hEq]; simp⟩)
  have hsub : ({ℓ₀.1, ℓ₁.1, ℓ₂.1} : Finset ℕ) ⊆ (naeVars φ).toFinset := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({ℓ₀.1, ℓ₁.1, ℓ₂.1} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  calc 3 = ({ℓ₀.1, ℓ₁.1, ℓ₂.1} : Finset ℕ).card := hcard3.symm
    _ ≤ (naeVars φ).toFinset.card := card_le_card hsub
    _ = (naeVars φ).length := List.toFinset_card_of_nodup (nodup_naeVars φ)

private lemma naeCNFToks_length_of_exact3 {φ : NAECNF ℕ} (hsyn : IsExactThreeDistinctCNF φ) :
    (naeCNFToks φ).length = 4 * φ.length := by
  induction φ with
  | nil => rfl
  | cons c ψ ih =>
    have hc : c.length = 3 := (hsyn c (by simp)).1
    have ih' := ih fun d hd ↦ hsyn d (by simp [hd])
    simp only [naeCNFToks, List.flatMap_cons, List.length_append, naeClauseToks_len, hc,
      List.length_cons] at ih' ⊢; omega

private lemma naeCNFToks_getD_of_exact3 {φ : NAECNF ℕ} (hsyn : IsExactThreeDistinctCNF φ)
    {cIdx slot : ℕ} (hc : cIdx < φ.length) (hs : slot < 3) :
    (naeCNFToks φ).getD (4 * cIdx + slot) 0 =
      naeLitTok ((φ.getD cIdx []).getD slot (0, false)) := by
  induction φ generalizing cIdx with
  | nil => simp at hc
  | cons c ψ ih =>
    have hclen : c.length = 3 := (hsyn c (by simp)).1
    have hctlen : (naeClauseToks c).length = 4 := by rw [naeClauseToks_len, hclen]
    cases cIdx with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      have h0 := naeCNFToks_getD_seg [] c ψ (r := slot) (by omega)
      have hnil : (naeCNFToks []).length = 0 := rfl
      rw [hnil, Nat.zero_add, List.nil_append] at h0
      rw [h0, naeClauseToks_getD_lt c (by omega), List.getD_eq_getElem c _ (by omega)]
    | succ k =>
      have hk : k < ψ.length := by simp at hc; omega
      have hψ : IsExactThreeDistinctCNF ψ := fun d hd ↦ hsyn d (by simp [hd])
      simp only [List.getD_cons_succ]
      rw [← ih hψ hk]
      simp only [naeCNFToks, List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show (naeClauseToks c).length ≤ 4 * (k + 1) + slot by omega),
        hctlen, show 4 * (k + 1) + slot - 4 = 4 * k + slot by omega]

private lemma rat_div_nat_num_den {a b : ℕ} (hb : 0 < b) :
    let g := Nat.gcd a b
    ((a : ℚ) / (b : ℚ)).num = ((a / g : ℕ) : ℤ) ∧ ((a : ℚ) / (b : ℚ)).den = b / g := by
  intro g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hbg_pos : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb hgb) hg_pos
  let q : ℚ := ⟨((a / g : ℕ) : ℤ), b / g, hbg_pos.ne', by
    have hcop := Nat.coprime_div_gcd_div_gcd hg_pos
    simpa only [Int.natAbs_natCast] using hcop⟩
  have hq : q = (a : ℚ) / (b : ℚ) := by
    rw [← Rat.num_div_den q]
    change ((a / g : ℕ) : ℚ) / ((b / g : ℕ) : ℚ) = (a : ℚ) / (b : ℚ)
    have hgnz : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hbnz : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hbg_nz : ((b / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hbg_pos.ne'
    have ha_mul : ((a / g : ℕ) : ℚ) * (g : ℚ) = (a : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hga
    have hb_mul : ((b / g : ℕ) : ℚ) * (g : ℚ) = (b : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hgb
    rw [div_eq_div_iff hbg_nz hbnz]
    calc ((a / g : ℕ) : ℚ) * (b : ℚ)
        = ((a / g : ℕ) : ℚ) * (((b / g : ℕ) : ℚ) * (g : ℚ)) := by rw [hb_mul]
      _ = (((a / g : ℕ) : ℚ) * (g : ℚ)) * ((b / g : ℕ) : ℚ) := by ring
      _ = (a : ℚ) * ((b / g : ℕ) : ℚ) := by rw [ha_mul]
  rw [← hq]; exact ⟨rfl, rfl⟩

private def coordNumCode (ts V : List ℕ) (Lnat p r : ℕ) : ℕ :=
  let v := V.length
  let varIdx := p / 2
  let pol := decide (p % 2 = 0)
  if decide (r < v) then
    if decide (r = varIdx) then
      if pol then intToNatCode (Lnat : ℤ) else intToNatCode (-(Lnat : ℤ))
    else 0
  else
    let t := r - v
    let cIdx := t / 3
    let slot := t % 3
    let nextSlot := (slot + 1) % 3
    let tokA := ts.getD (4 * cIdx + slot) 0
    let tokB := ts.getD (4 * cIdx + nextSlot) 0
    let u := V.getD varIdx 0
    if decide (u = (tokA - 1) / 2) then
      if pol == decide (tokA % 2 = 0) then intToNatCode 1 else intToNatCode (-1)
    else if decide (u = (tokB - 1) / 2) then
      if pol == decide (tokB % 2 = 0) then intToNatCode (-1) else intToNatCode 1
    else 0

theorem computableInPolyTime_fromNAEEUThreeSAT :
    ComputableInPolyTime encNAECNF encEuclideanKMeans fromNAEEUThreeSAT := by
  let E := encNAECNF
  let EI := encodeProdList E unaryUnit
  have hts : ComputableInPolyTime E encodeBinaryNatList naeCNFToks := poly_naeCNFToks
  have hsyn : ComputableInPolyTime E encodeBool (fun φ ↦ tokExact3Check (naeCNFToks φ)) :=
    hts.comp poly_tokExact3Check
  have htsLen : ComputableInPolyTime E unaryUnit (fun φ ↦ (naeCNFToks φ).length) :=
    hts.comp computableInPolyTime_length_binNatList
  have hm : ComputableInPolyTime E unaryUnit (fun φ ↦ (naeCNFToks φ).length / 4) :=
    pdiv htsLen (pconst 4)
  have hV : ComputableInPolyTime E encodeBinaryNatList naeVars := computableInPolyTime_naeVars
  have hv : ComputableInPolyTime E unaryUnit (fun φ ↦ (naeVars φ).length) :=
    hV.comp computableInPolyTime_length_binNatList
  have h2v := pmul (pconst 2) hv; have hd := padd hv (pmul (pconst 3) hm)
  have hLnatB := (pmul (padd (pmul (pconst 3) hm) (pconst 4)) hv).comp
    computableInPolyTime_unary_to_binary
  have hmB := hm.comp computableInPolyTime_unary_to_binary
  have hvB := hv.comp computableInPolyTime_unary_to_binary
  have hLpos := (hLnatB.comp computableInPolyTime_natCast_int).comp
    computableInPolyTime_intToNatCode
  have hLneg := ((hLnatB.comp computableInPolyTime_natCast_int).comp
    computableInPolyTime_neg_int).comp computableInPolyTime_intToNatCode
  have hφI : ComputableInPolyTime EI E Prod.fst := pfst
  have hkI : ComputableInPolyTime EI unaryUnit Prod.snd := psnd
  have htsI := hφI.comp hts; have hVI := hφI.comp hV; have hvI := hφI.comp hv
  have hdI := hφI.comp hd; have hLposI := hφI.comp hLpos; have hLnegI := hφI.comp hLneg
  let mkCoord (hpF hrF : NAECNF ℕ × ℕ → ℕ)
      (hpC : ComputableInPolyTime EI unaryUnit hpF)
      (hrC : ComputableInPolyTime EI unaryUnit hrF) :=
    let hvarIdx := pdiv hpC (pconst 2); let hpol := peq (pmod hpC (pconst 2)) (pconst 0)
    let ht := psub hrC hvI; let hcIdx := pdiv ht (pconst 3)
    let hslot := pmod ht (pconst 3); let hnext := pmod (padd hslot (pconst 1)) (pconst 3)
    let htokA := (htsI.prodMk (padd (pmul (pconst 4) hcIdx) hslot)).comp
      computableInPolyTime_getD_binNatList
    let htokB := (htsI.prodMk (padd (pmul (pconst 4) hcIdx) hnext)).comp
      computableInPolyTime_getD_binNatList
    let hu := (hVI.prodMk hvarIdx).comp computableInPolyTime_getD_binNatList
    let hpolA := htokA.comp computableInPolyTime_mod2_eq_zero_binNat
    let hpolB := htokB.comp computableInPolyTime_mod2_eq_zero_binNat
    let hbeqA := (hpol.and hpolA).or (hpol.not.and hpolA.not)
    let hbeqB := (hpol.and hpolB).or (hpol.not.and hpolB.not)
    ComputableInPolyTime.ite (plt hrC hvI)
      (ComputableInPolyTime.ite (peq hrC hvarIdx)
        (ComputableInPolyTime.ite hpol hLposI hLnegI) (pconst 0))
      (ComputableInPolyTime.ite
        ((hu.prodMk (poly_tokVar htokA)).comp computableInPolyTime_eq_binNat)
        (ComputableInPolyTime.ite hbeqA (pconst (intToNatCode 1)) (pconst (intToNatCode (-1))))
        (ComputableInPolyTime.ite
          ((hu.prodMk (poly_tokVar htokB)).comp computableInPolyTime_eq_binNat)
          (ComputableInPolyTime.ite hbeqB (pconst (intToNatCode (-1))) (pconst (intToNatCode 1)))
          (pconst 0)))
  have hrectEntry := ComputableInPolyTime.ite (peq (pmod hkI (pconst 2)) (pconst 1)) (pconst 1)
    (mkCoord (fun q ↦ (q.2 / 2) / ((naeVars q.1).length + 3 * ((naeCNFToks q.1).length / 4)))
      (fun q ↦ (q.2 / 2) % ((naeVars q.1).length + 3 * ((naeCNFToks q.1).length / 4)))
      (pdiv (pdiv hkI (pconst 2)) hdI) (pmod (pdiv hkI (pconst 2)) hdI))
  have hrectBuild :=
    computableInPolyTime_build_binNatList (pmul (pconst 2) (pmul h2v hd)) hrectEntry
  have hrowW := padd (pconst 1) (pmul (pconst 2) hd); have hrowWI := hφI.comp hrowW
  have hposI := pmod hkI hrowWI; have hp1I := psub hposI (pconst 1)
  have hmatEntry := ComputableInPolyTime.ite (peq hposI (pconst 0))
    (hdI.comp computableInPolyTime_unary_to_binary)
    (ComputableInPolyTime.ite (peq (pmod hp1I (pconst 2)) (pconst 1)) (pconst 1)
      (mkCoord
        (fun q ↦ q.2 / (1 + 2 * ((naeVars q.1).length + 3 * ((naeCNFToks q.1).length / 4))))
        (fun q ↦
          (q.2 % (1 + 2 * ((naeVars q.1).length + 3 * ((naeCNFToks q.1).length / 4))) - 1) / 2)
        (pdiv hkI hrowWI) (pdiv hp1I (pconst 2))))
  have hmatBuild := computableInPolyTime_build_binNatList (pmul h2v hrowW) hmatEntry
  have hv1B := (psub hv (pconst 1)).comp computableInPolyTime_unary_to_binary
  have hLsqB := (hLnatB.prodMk hLnatB).comp computableInPolyTime_mul_nat_binary
  have ht1B := (((pconst 2).prodMk hv1B).comp computableInPolyTime_mul_nat_binary |>.prodMk hLsqB)
    |>.comp computableInPolyTime_mul_nat_binary
  have ht2B := ((pconst 12).prodMk hmB).comp computableInPolyTime_mul_nat_binary
  have hnumB := (((ht1B.prodMk ht2B).comp computableInPolyTime_add_nat_binary |>.prodMk hvB).comp
    computableInPolyTime_mul_nat_binary |>.prodMk
    (((pconst (ea := E) (eb := encodeBinaryNat) 16).prodMk hmB).comp
      computableInPolyTime_mul_nat_binary)).comp computableInPolyTime_sub_nat_binary
  have hgB := (hnumB.prodMk hvB).comp computableInPolyTime_extGcdG
  have hbNum := (((hnumB.prodMk hgB).comp computableInPolyTime_div_nat_binary).comp
    computableInPolyTime_natCast_int).comp computableInPolyTime_intToNatCode
  have hbDen := (hvB.prodMk hgB).comp computableInPolyTime_div_nat_binary
  have hbList := (hbNum.prodMk (hbDen.comp computableInPolyTime_singleton_binNatList)).comp
    computableInPolyTime_cons_binNatList
  have hconsRaw := h2v.prodMk (hd.prodMk (hrectBuild.prodMk
    (hmatBuild.prodMk ((pconst (ea := E) (eb := encodeBinaryNat) 2).prodMk hbList))))
  have hrawAll : ComputableInPolyTime E encKMProd (fun φ ↦ toKMRaw (fromNAEEUThreeSAT φ)) := by
    refine (ComputableInPolyTime.ite hsyn.not (pconst (toKMRaw noInstance))
      (ComputableInPolyTime.ite (peq hm (pconst 0)) (pconst (toKMRaw yesInstance)) hconsRaw)).of_eq
      fun φ ↦ ?_
    unfold fromNAEEUThreeSAT
    by_cases hs : tokExact3Check (naeCNFToks φ) = true
    · have hsynφ : IsExactThreeDistinctCNF φ := (tokExact3Check_iff φ).mp hs
      have hm_eq : (naeCNFToks φ).length / 4 = φ.length := by
        rw [naeCNFToks_length_of_exact3 hsynφ]; omega
      simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm_eq]
      by_cases hm0 : φ.length = 0
      · simp [hm0]
      · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, toKMRaw]
        set V := naeVars φ; set v := V.length; set m := φ.length; set d := v + 3 * m
        set Lnat := (3 * m + 4) * v; set L : ℚ := (Lnat : ℚ)
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hv3 : 3 ≤ v := three_le_length_naeVars hsynφ hm1
        have hcoord : ∀ (p r : ℕ), p < 2 * v → r < d →
            (let q := pointCoord (naePoints φ) p r
             intToNatCode q.num = coordNumCode (naeCNFToks φ) V Lnat p r ∧ q.den = 1) := by
          intro p r hp hr
          dsimp only; rw [naePoints, pointCoord_map_range _ hp hr]
          unfold naeCoordVal coordNumCode; dsimp only [V]
          by_cases hrv : r < (naeVars φ).length
          · simp only [hrv, decide_true, ↓reduceIte]
            by_cases hreq : r = p / 2
            · simp only [hreq, decide_true, ↓reduceIte]
              cases decide (p % 2 = 0)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [show -(((3 * m + 4) * v : ℕ) : ℚ) = -(((Lnat : ℤ) : ℚ)) by simp [Lnat],
                  ← Int.cast_neg, Rat.num_intCast, Rat.den_intCast]; exact ⟨rfl, rfl⟩
              · simp only [↓reduceIte]
                rw [show (((3 * m + 4) * v : ℕ) : ℚ) = ((Lnat : ℤ) : ℚ) by simp [Lnat],
                  Rat.num_intCast, Rat.den_intCast]; exact ⟨rfl, rfl⟩
            · simp [hreq]
          · simp only [hrv, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hcIdx_lt : (r - (naeVars φ).length) / 3 < m := by dsimp [V, v, d] at hr; omega
            have hslot_lt : (r - (naeVars φ).length) % 3 < 3 := Nat.mod_lt _ (by decide)
            have hnext_lt : ((r - (naeVars φ).length) % 3 + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
            have htA := naeCNFToks_getD_of_exact3 hsynφ hcIdx_lt hslot_lt
            have htB := naeCNFToks_getD_of_exact3 hsynφ hcIdx_lt hnext_lt
            rw [htA, htB, naeLitTok_var, naeLitTok_var, naeLitTok_pol, naeLitTok_pol]
            unfold naeClausePairVal; split_ifs <;> simp
        have hbool_beq : ∀ a b : Bool, ((a && b) || (!a && !b)) = (a == b) := by
          intro a b; cases a <;> cases b <;> rfl
        have hrect_eq : ((List.range (2 * (2 * v * d))).map fun k ↦
            if decide (k % 2 = 1) then 1
            else coordNumCode (naeCNFToks φ) V Lnat ((k / 2) / d) ((k / 2) % d)) =
            kmEncodeRectRat (2 * v) d (naePoints φ) := by
          have hlenR : (kmEncodeRectRat (2 * v) d (naePoints φ)).length = 2 * (2 * v * d) := by
            simp [kmEncodeRectRat, length_flatMap_const
              (f := fun idx : ℕ ↦
                let q := pointCoord (naePoints φ) (idx / d) (idx % d); [intToNatCode q.num, q.den])
              (m := 2) (fun _ ↦ rfl), mul_comm]
          refine List.ext_getElem (by rw [hlenR, List.length_map, List.length_range])
            fun k hk₁ hk₂ ↦ ?_
          simp only [List.length_map, List.length_range] at hk₁
          have hdpos : 0 < d := by omega
          have hidx_lt : k / 2 < 2 * v * d := by omega
          have hp : (k / 2) / d < 2 * v := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)
          have hr : (k / 2) % d < d := Nat.mod_lt _ hdpos
          rw [List.getElem_map, List.getElem_range]
          have hget : (kmEncodeRectRat (2 * v) d (naePoints φ))[k]'hk₂ =
              (kmEncodeRectRat (2 * v) d (naePoints φ)).getD k 0 :=
            (List.getD_eq_getElem _ 0 hk₂).symm
          rw [hget]
          have hk_eq : k = (k / 2) * 2 + k % 2 := by have := Nat.div_add_mod k 2; omega
          have h0 := getD_flatMap_const
            (f := fun idx : ℕ ↦
              let q := pointCoord (naePoints φ) (idx / d) (idx % d); [intToNatCode q.num, q.den])
            (m := 2) (fun _ ↦ rfl) (List.range (2 * v * d)) 0 (k := k / 2) (j := k % 2)
            (by simp [hidx_lt]) (Nat.mod_lt k (by omega))
          rw [← hk_eq, List.getElem_range] at h0
          change _ = (kmEncodeRectRat (2 * v) d (naePoints φ)).getD k 0
          rw [kmEncodeRectRat, h0]
          obtain ⟨hnum, hden⟩ := hcoord ((k / 2) / d) ((k / 2) % d) hp hr
          rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar <;> simp [hpar, hnum, hden]
        have hmat_eq : ((List.range (2 * v * (1 + 2 * d))).map fun k ↦
            if decide (k % (1 + 2 * d) = 0) then d
            else if decide ((k % (1 + 2 * d) - 1) % 2 = 1) then 1
            else coordNumCode (naeCNFToks φ) V Lnat (k / (1 + 2 * d))
              ((k % (1 + 2 * d) - 1) / 2)) =
            kmEncodeRatMat (naePoints φ) := by
          let rowOf (p : ℕ) : List ℚ := (List.range d).map fun r ↦ naeCoordVal V φ L p r
          have hmat_flat : kmEncodeRatMat (naePoints φ) =
              (List.range (2 * v)).flatMap fun p ↦
                (rowOf p).length :: kmEncodeRatList (rowOf p) := by
            simp [kmEncodeRatMat, naePoints, List.flatMap_map, rowOf, V, v, m, d, L, Lnat]
          have hrow_len : ∀ p : ℕ, ((rowOf p).length :: kmEncodeRatList (rowOf p)).length =
              1 + 2 * d := fun p ↦ by simp [rowOf, length_kmEncodeRatList]; omega
          have hlenM : (kmEncodeRatMat (naePoints φ)).length = 2 * v * (1 + 2 * d) := by
            rw [hmat_flat, length_flatMap_const (m := 1 + 2 * d) hrow_len, List.length_range]
          refine List.ext_getElem (by rw [hlenM, List.length_map, List.length_range])
            fun k hk₁ hk₂ ↦ ?_
          simp only [List.length_map, List.length_range] at hk₁
          have hp : k / (1 + 2 * d) < 2 * v :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk₁)
          have hpos_lt : k % (1 + 2 * d) < 1 + 2 * d := Nat.mod_lt _ (by omega)
          have hk_eq : k = (k / (1 + 2 * d)) * (1 + 2 * d) + k % (1 + 2 * d) := by
            have := Nat.div_add_mod k (1 + 2 * d); rw [mul_comm] at this; omega
          have hget : (kmEncodeRatMat (naePoints φ))[k]'hk₂ =
              (kmEncodeRatMat (naePoints φ)).getD k 0 := (List.getD_eq_getElem _ 0 hk₂).symm
          rw [List.getElem_map, List.getElem_range, hget]
          have h0 := getD_flatMap_const
            (f := fun p : ℕ ↦ (rowOf p).length :: kmEncodeRatList (rowOf p))
            (m := 1 + 2 * d) hrow_len (List.range (2 * v)) 0
            (k := k / (1 + 2 * d)) (j := k % (1 + 2 * d)) (by simp [hp]) hpos_lt
          rw [← hk_eq, List.getElem_range] at h0
          change _ = (kmEncodeRatMat (naePoints φ)).getD k 0; rw [hmat_flat, h0]
          by_cases hpos0 : k % (1 + 2 * d) = 0
          · simp [hpos0, rowOf]
          · simp only [hpos0, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hr : (k % (1 + 2 * d) - 1) / 2 < d := by omega
            rw [show k % (1 + 2 * d) = (k % (1 + 2 * d) - 1) + 1 by omega, List.getD_cons_succ]
            set row := rowOf (k / (1 + 2 * d))
            have hrow_eq_len : row.length = d := by simp [row, rowOf]
            have hrow_entry : row[(k % (1 + 2 * d) - 1) / 2]'(by rw [hrow_eq_len]; exact hr) =
                pointCoord (naePoints φ) (k / (1 + 2 * d)) ((k % (1 + 2 * d) - 1) / 2) := by
              simp [row, rowOf, pointCoord, List.getD_eq_getElem?_getD, naePoints, hp, hr,
                V, v, m, d, L, Lnat]
            have h1 := getD_flatMap_const (f := fun q : ℚ ↦ [intToNatCode q.num, q.den])
              (m := 2) (fun _ ↦ rfl) row 0
              (k := (k % (1 + 2 * d) - 1) / 2) (j := (k % (1 + 2 * d) - 1) % 2)
              (by rw [hrow_eq_len]; exact hr) (Nat.mod_lt _ (by omega))
            rw [show ((k % (1 + 2 * d) - 1) / 2) * 2 + (k % (1 + 2 * d) - 1) % 2 =
                k % (1 + 2 * d) - 1 by have := Nat.div_add_mod (k % (1 + 2 * d) - 1) 2; omega,
              hrow_entry] at h1
            rw [kmEncodeRatList, h1]
            obtain ⟨hnum, hden⟩ := hcoord (k / (1 + 2 * d)) ((k % (1 + 2 * d) - 1) / 2) hp hr
            rcases Nat.mod_two_eq_zero_or_one (k % (1 + 2 * d) - 1) with hpar | hpar <;>
              simp [hpar, hnum, hden]
        have hbound_eq :
            let numNat := (2 * (v - 1) * (Lnat * Lnat) + 12 * m) * v - 16 * m
            let g := extGcdG numNat v
            let bd : ℚ := 2 * ((v - 1 : ℕ) : ℚ) * (L * L) + 12 * (m : ℚ) - (16 * (m : ℚ)) / (v : ℚ)
            [intToNatCode ((numNat / g : ℕ) : ℤ), v / g] = [intToNatCode bd.num, bd.den] := by
          dsimp only; set numNat := (2 * (v - 1) * (Lnat * Lnat) + 12 * m) * v - 16 * m
          have h16le : 16 * m ≤ (2 * (v - 1) * (Lnat * Lnat) + 12 * m) * v :=
            (show 16 * m ≤ 12 * m * 3 by omega).trans ((Nat.mul_le_mul_left (12 * m) hv3).trans
              (Nat.mul_le_mul_right v (Nat.le_add_left _ _)))
          have hrat_eq : 2 * ((v - 1 : ℕ) : ℚ) * (L * L) + 12 * (m : ℚ) - (16 * (m : ℚ)) / (v : ℚ) =
              (numNat : ℚ) / (v : ℚ) := by
            have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hnum_q : (numNat : ℚ) =
                (2 * ((v - 1 : ℕ) : ℚ) * (L * L) + 12 * (m : ℚ)) * (v : ℚ) - 16 * (m : ℚ) := by
              rw [show numNat = (2 * (v - 1) * (Lnat * Lnat) + 12 * m) * v - 16 * m from rfl,
                Nat.cast_sub h16le]; push_cast [L]; ring
            rw [hnum_q]; field_simp [hv_ne]
          obtain ⟨hbn, hbd⟩ := rat_div_nat_num_den (a := numNat) (b := v) (by omega)
          rw [hrat_eq, hbn, hbd, extGcdG_eq_gcd]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))))
        · simpa only [Function.comp_apply, id_eq, hm_eq, hbool_beq, coordNumCode] using hrect_eq
        · simpa only [Function.comp_apply, id_eq, hm_eq, hbool_beq, coordNumCode] using hmat_eq
        · simpa only [Function.comp_apply, id_eq, hm_eq] using hbound_eq
    · simp [hs]
  exact computableInPolyTime_of_encode_eq (hrawAll.comp EuclideanKMeans.hasCslib_kmRaw.to_cslib)
    fun _ ↦ rfl

private lemma sum_fin_two_mul (v : ℕ) (f : Fin (2 * v) → ℚ) :
    ∑ p : Fin (2 * v), f p =
      ∑ i : Fin v, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  let g : ℕ → ℚ := fun p ↦ if hp : p < 2 * v then f ⟨p, hp⟩ else 0
  have hfg : ∀ p : Fin (2 * v), f p = g p.val := fun p ↦ by simp [g, p.isLt]
  rw [sum_congr rfl fun p _ ↦ hfg p, Fin.sum_univ_eq_sum_range g]
  have hrhs : ∑ i : Fin v, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) =
      ∑ i ∈ Finset.range v, (g (2 * i) + g (2 * i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g (2 * i) + g (2 * i + 1))]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi0 : 2 * i.val < 2 * v := by omega
    have hi1 : 2 * i.val + 1 < 2 * v := by omega
    simp [g, hi0, hi1]
  rw [hrhs]
  have hrange : ∀ k ≤ v, ∑ p ∈ Finset.range (2 * k), g p =
      ∑ i ∈ Finset.range k, (g (2 * i) + g (2 * i + 1)) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih (by omega), Finset.sum_range_succ, add_assoc]
  exact hrange v le_rfl

private lemma twoPart_coord_cost {n : ℕ} {C₁ C₂ : Finset (Fin n)}
    (h1 : C₁.Nonempty) (h2 : C₂.Nonempty) (hdisj : Disjoint C₁ C₂)
    (hunion : C₁ ∪ C₂ = (univ : Finset (Fin n))) (a : Fin n → ℚ)
    (hsum0 : ∑ i : Fin n, a i = 0) :
    (∑ i ∈ C₁, (a i - (∑ j ∈ C₁, a j) / (C₁.card : ℚ)) ^ 2) +
      (∑ i ∈ C₂, (a i - (∑ j ∈ C₂, a j) / (C₂.card : ℚ)) ^ 2) =
      (∑ i : Fin n, (a i) ^ 2) -
        ((n : ℚ) / ((C₁.card : ℚ) * (C₂.card : ℚ))) * (∑ i ∈ C₁, a i) ^ 2 := by
  have hm1 : (C₁.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h1.card_pos.ne'
  have hm2 : (C₂.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h2.card_pos.ne'
  have hS : (∑ i ∈ C₁, a i) + (∑ i ∈ C₂, a i) = 0 := by rw [← sum_union hdisj, hunion]; exact hsum0
  have hS2 : (∑ i ∈ C₂, a i) ^ 2 = (∑ i ∈ C₁, a i) ^ 2 := by
    have : ∑ i ∈ C₂, a i = -(∑ i ∈ C₁, a i) := by linarith
    rw [this, neg_sq]
  have hQ : (∑ i ∈ C₁, (a i) ^ 2) + (∑ i ∈ C₂, (a i) ^ 2) = ∑ i : Fin n, (a i) ^ 2 := by
    rw [← sum_union hdisj, hunion]
  have hcard : (C₁.card : ℚ) + (C₂.card : ℚ) = (n : ℚ) := by
    have hc : C₁.card + C₂.card = n := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    exact_mod_cast hc
  rw [coord_variance_eq C₁ h1 a, coord_variance_eq C₂ h2 a, hS2, ← hQ, ← hcard]
  field_simp [hm1, hm2]; ring

private lemma pointCoord_naePoints {φ : NAECNF ℕ} {p r : ℕ}
    (hp : p < 2 * (naeVars φ).length) (hr : r < (naeVars φ).length + 3 * φ.length) :
    pointCoord (naePoints φ) p r =
      naeCoordVal (naeVars φ) φ
        ((((3 * φ.length + 4) * (naeVars φ).length : ℕ) : ℚ)) p r :=
  pointCoord_map_range _ hp hr

private lemma two_mul_div_two (k : ℕ) : (2 * k) / 2 = k := Nat.mul_div_right k (by decide)
private lemma two_mul_add_one_div_two (k : ℕ) : (2 * k + 1) / 2 = k := by omega
private lemma decide_two_mul_mod_two (k : ℕ) : decide ((2 * k) % 2 = 0) = true :=
  decide_eq_true (Nat.mul_mod_right 2 k)
private lemma decide_two_mul_add_one_mod_two (k : ℕ) : decide ((2 * k + 1) % 2 = 0) = false :=
  decide_eq_false (by omega)

private lemma nae_three_diff_sq (b₀ b₁ b₂ : Bool) :
    let e₀ : ℚ := if b₀ then 1 else -1
    let e₁ : ℚ := if b₁ then 1 else -1
    let e₂ : ℚ := if b₂ then 1 else -1
    (e₀ - e₁) ^ 2 + (e₁ - e₂) ^ 2 + (e₂ - e₀) ^ 2 =
      if (b₀ || b₁ || b₂) && (!b₀ || !b₁ || !b₂) then (8 : ℚ) else 0 := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> norm_num

private lemma evalNAELit_not (σ : ℕ → Bool) (l : NAELiteral ℕ) :
    evalNAELit (fun u ↦ !σ u) l = !(evalNAELit σ l) := by
  dsimp only [evalNAELit]; cases σ l.1 <;> cases l.2 <;> rfl

private lemma clause_evalNAE_iff_three (σ : ℕ → Bool) (ℓ₀ ℓ₁ ℓ₂ : NAELiteral ℕ) :
    (evalNAEClause σ [ℓ₀, ℓ₁, ℓ₂] && evalNAEClause (fun u ↦ !σ u) [ℓ₀, ℓ₁, ℓ₂]) =
      ((evalNAELit σ ℓ₀ || evalNAELit σ ℓ₁ || evalNAELit σ ℓ₂) &&
        (!evalNAELit σ ℓ₀ || !evalNAELit σ ℓ₁ || !evalNAELit σ ℓ₂)) := by
  simp only [evalNAEClause, List.any_cons, List.any_nil, Bool.or_false, evalNAELit_not]
  cases evalNAELit σ ℓ₀ <;> cases evalNAELit σ ℓ₁ <;> cases evalNAELit σ ℓ₂ <;> rfl

private lemma getD_eq_iff_of_nodup {v : ℕ} {V : List ℕ} (hVlen : V.length = v) (hVnd : V.Nodup)
    (i j : Fin v) {u : ℕ} (hju : V[j.val]'(hVlen.symm ▸ j.isLt) = u) :
    V.getD i.val 0 = u ↔ i = j := by
  have hi' : i.val < V.length := hVlen.symm ▸ i.isLt
  have hj' : j.val < V.length := hVlen.symm ▸ j.isLt
  rw [List.getD_eq_getElem V 0 hi', ← hju]
  refine ⟨fun h ↦ ?_, fun h ↦ by cases h; rfl⟩
  have hi_idx : V.idxOf V[i.val] = i.val := hVnd.idxOf_getElem i.val hi'
  have hj_idx : V.idxOf V[j.val] = j.val := hVnd.idxOf_getElem j.val hj'
  rw [h] at hi_idx; exact Fin.ext (hi_idx.symm.trans hj_idx)

private lemma clausePair_stats {v : ℕ} {V : List ℕ} (hVlen : V.length = v) (hVnd : V.Nodup)
    {ℓA ℓB : NAELiteral ℕ} (hAB : ℓA.1 ≠ ℓB.1) (hAmem : ℓA.1 ∈ V) (hBmem : ℓB.1 ∈ V) :
    (∑ p : Fin (2 * v),
        naeClausePairVal (V.getD (p.val / 2) 0) (decide (p.val % 2 = 0)) ℓA ℓB = 0) ∧
      (∑ p : Fin (2 * v),
        (naeClausePairVal (V.getD (p.val / 2) 0) (decide (p.val % 2 = 0)) ℓA ℓB) ^ 2 = 4) := by
  obtain ⟨iA_nat, hiA_lt, hiA_eq⟩ := List.getElem_of_mem hAmem
  obtain ⟨iB_nat, hiB_lt, hiB_eq⟩ := List.getElem_of_mem hBmem
  let iA : Fin v := ⟨iA_nat, hVlen ▸ hiA_lt⟩
  let iB : Fin v := ⟨iB_nat, hVlen ▸ hiB_lt⟩
  have hiAB : iA ≠ iB := fun hEq ↦ hAB (by
    have : iA_nat = iB_nat := congrArg Fin.val hEq; subst this; exact hiA_eq.symm.trans hiB_eq)
  have hA_iff (i : Fin v) : V.getD i.val 0 = ℓA.1 ↔ i = iA :=
    getD_eq_iff_of_nodup hVlen hVnd i iA hiA_eq
  have hB_iff (i : Fin v) : V.getD i.val 0 = ℓB.1 ↔ i = iB :=
    getD_eq_iff_of_nodup hVlen hVnd i iB hiB_eq
  constructor
  · rw [sum_fin_two_mul]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [two_mul_div_two, two_mul_add_one_div_two, decide_two_mul_mod_two,
      decide_two_mul_add_one_mod_two]; unfold naeClausePairVal
    by_cases h1 : V.getD i.val 0 = ℓA.1
    · rw [decide_eq_true h1]; simp only [↓reduceIte]; cases ℓA.2 <;> norm_num
    · rw [decide_eq_false h1]; by_cases h2 : V.getD i.val 0 = ℓB.1
      · rw [decide_eq_true h2]; simp only [Bool.false_eq_true, ↓reduceIte]; cases ℓB.2 <;> norm_num
      · rw [decide_eq_false h2]; norm_num
  · rw [sum_fin_two_mul]
    have hpair_sq : ∀ i : Fin v,
        (naeClausePairVal (V.getD ((2 * i.val) / 2) 0) (decide ((2 * i.val) % 2 = 0)) ℓA ℓB) ^ 2 +
          (naeClausePairVal (V.getD ((2 * i.val + 1) / 2) 0)
            (decide ((2 * i.val + 1) % 2 = 0)) ℓA ℓB) ^ 2 =
        if i = iA ∨ i = iB then 2 else 0 := fun i ↦ by
      rw [two_mul_div_two, two_mul_add_one_div_two, decide_two_mul_mod_two,
        decide_two_mul_add_one_mod_two]; unfold naeClausePairVal
      by_cases h1 : i = iA
      · rw [decide_eq_true ((hA_iff i).mpr h1)]; simp only [h1, true_or, ↓reduceIte]
        cases ℓA.2 <;> norm_num
      · rw [decide_eq_false fun h ↦ h1 ((hA_iff i).mp h)]
        by_cases h2 : i = iB
        · rw [decide_eq_true ((hB_iff i).mpr h2)]
          simp only [h2, or_true, Bool.false_eq_true, ↓reduceIte]; cases ℓB.2 <;> norm_num
        · rw [decide_eq_false fun h ↦ h2 ((hB_iff i).mp h)]
          have hor : ¬(i = iA ∨ i = iB) := by tauto
          simp only [hor, Bool.false_eq_true, ↓reduceIte]; norm_num
    rw [sum_congr rfl fun i _ ↦ hpair_sq i, ← sum_filter]
    have hfilt : (univ.filter fun i : Fin v ↦ i = iA ∨ i = iB) = {iA, iB} := by ext i; simp
    rw [hfilt, sum_pair hiAB]; norm_num

private lemma clausePair_split_sum {v : ℕ} {V : List ℕ} (hVlen : V.length = v) (hVnd : V.Nodup)
    {C₁ : Finset (Fin (2 * v))} (σ : ℕ → Bool)
    (hsplit : ∀ i : Fin v,
      ((⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔ σ (V.getD i.val 0) = true) ∧
      ((⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔ σ (V.getD i.val 0) = false))
    {ℓA ℓB : NAELiteral ℕ} (hAB : ℓA.1 ≠ ℓB.1) (hAmem : ℓA.1 ∈ V) (hBmem : ℓB.1 ∈ V) :
    ∑ p ∈ C₁, naeClausePairVal (V.getD (p.val / 2) 0) (decide (p.val % 2 = 0)) ℓA ℓB =
      (if evalNAELit σ ℓA then (1 : ℚ) else -1) - (if evalNAELit σ ℓB then (1 : ℚ) else -1) := by
  obtain ⟨iA_nat, hiA_lt, hiA_eq⟩ := List.getElem_of_mem hAmem
  obtain ⟨iB_nat, hiB_lt, hiB_eq⟩ := List.getElem_of_mem hBmem
  let iA : Fin v := ⟨iA_nat, hVlen ▸ hiA_lt⟩
  let iB : Fin v := ⟨iB_nat, hVlen ▸ hiB_lt⟩
  have hiAB : iA ≠ iB := fun hEq ↦ hAB (by
    have : iA_nat = iB_nat := congrArg Fin.val hEq; subst this; exact hiA_eq.symm.trans hiB_eq)
  have hA_iff (i : Fin v) : V.getD i.val 0 = ℓA.1 ↔ i = iA :=
    getD_eq_iff_of_nodup hVlen hVnd i iA hiA_eq
  have hB_iff (i : Fin v) : V.getD i.val 0 = ℓB.1 ↔ i = iB :=
    getD_eq_iff_of_nodup hVlen hVnd i iB hiB_eq
  have hind : ∑ p ∈ C₁, naeClausePairVal (V.getD (p.val / 2) 0) (decide (p.val % 2 = 0)) ℓA ℓB =
      ∑ p : Fin (2 * v), if p ∈ C₁ then
        naeClausePairVal (V.getD (p.val / 2) 0) (decide (p.val % 2 = 0)) ℓA ℓB else 0 := by
    rw [← sum_filter, filter_univ_mem]
  rw [hind, sum_fin_two_mul]
  have hpair : ∀ i : Fin v,
      (if (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ then
          naeClausePairVal (V.getD ((2 * i.val) / 2) 0) (decide ((2 * i.val) % 2 = 0)) ℓA ℓB
        else 0) +
        (if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ then
          naeClausePairVal (V.getD ((2 * i.val + 1) / 2) 0)
            (decide ((2 * i.val + 1) % 2 = 0)) ℓA ℓB else 0) =
      (if i = iA then (if evalNAELit σ ℓA then (1 : ℚ) else -1) else 0) +
        (if i = iB then -(if evalNAELit σ ℓB then (1 : ℚ) else -1) else 0) := fun i ↦ by
    rw [two_mul_div_two, two_mul_add_one_div_two, decide_two_mul_mod_two,
      decide_two_mul_add_one_mod_two]; obtain ⟨hs0, hs1⟩ := hsplit i
    by_cases hi1 : i = iA
    · subst hi1; have hAi_eq := (hA_iff iA).mpr rfl
      unfold naeClausePairVal; rw [decide_eq_true hAi_eq]; simp only [hiAB, ↓reduceIte, add_zero]
      rw [hAi_eq] at hs0 hs1
      cases hb : σ ℓA.1
      · have hnot0 : (⟨2 * iA.val, by omega⟩ : Fin (2 * v)) ∉ C₁ :=
          fun h ↦ Bool.false_ne_true (hb.symm.trans (hs0.mp h))
        have hin1 := hs1.mpr hb; cases hp : ℓA.2 <;> simp [hnot0, hin1, evalNAELit, hb, hp]
      · have hin0 := hs0.mpr hb
        have hnot1 : (⟨2 * iA.val + 1, by omega⟩ : Fin (2 * v)) ∉ C₁ :=
          fun h ↦ Bool.false_ne_true ((hs1.mp h).symm.trans hb)
        cases hp : ℓA.2 <;> simp [hin0, hnot1, evalNAELit, hb, hp]
    · have hAi := decide_eq_false fun h ↦ hi1 ((hA_iff i).mp h)
      by_cases hi2 : i = iB
      · subst hi2; have hBi_eq := (hB_iff iB).mpr rfl
        unfold naeClausePairVal; rw [hAi, decide_eq_true hBi_eq]
        simp only [hiAB.symm, Bool.false_eq_true, ↓reduceIte, zero_add]; rw [hBi_eq] at hs0 hs1
        cases hb : σ ℓB.1
        · have hnot0 : (⟨2 * iB.val, by omega⟩ : Fin (2 * v)) ∉ C₁ :=
            fun h ↦ Bool.false_ne_true (hb.symm.trans (hs0.mp h))
          have hin1 := hs1.mpr hb; cases hp : ℓB.2 <;> simp [hnot0, hin1, evalNAELit, hb, hp]
        · have hin0 := hs0.mpr hb
          have hnot1 : (⟨2 * iB.val + 1, by omega⟩ : Fin (2 * v)) ∉ C₁ :=
            fun h ↦ Bool.false_ne_true ((hs1.mp h).symm.trans hb)
          cases hp : ℓB.2 <;> simp [hin0, hnot1, evalNAELit, hb, hp]
      · unfold naeClausePairVal; rw [hAi, decide_eq_false fun h ↦ hi2 ((hB_iff i).mp h)]
        simp [hi1, hi2]
  rw [sum_congr rfl fun i _ ↦ hpair i, sum_add_distrib]; simp [sub_eq_add_neg]

private lemma varCoord_stats {φ : NAECNF ℕ} {r : ℕ} (hr : r < (naeVars φ).length)
    (C₁ : Finset (Fin (2 * (naeVars φ).length))) :
    let v := (naeVars φ).length
    let L : ℚ := (((3 * φ.length + 4) * v : ℕ) : ℚ)
    (∑ p : Fin (2 * v), pointCoord (naePoints φ) p.val r = 0) ∧
    (∑ p : Fin (2 * v), (pointCoord (naePoints φ) p.val r) ^ 2 = 2 * (L * L)) ∧
    (∑ p ∈ C₁, pointCoord (naePoints φ) p.val r =
      (if (⟨2 * r, by omega⟩ : Fin (2 * v)) ∈ C₁ then L else 0) +
      (if (⟨2 * r + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ then -L else 0)) := by
  dsimp only
  let v := (naeVars φ).length
  let L : ℚ := (((3 * φ.length + 4) * v : ℕ) : ℚ)
  let rFin : Fin v := ⟨r, hr⟩
  have hpt : ∀ p : Fin (2 * v), pointCoord (naePoints φ) p.val r =
      if r = p.val / 2 then (if p.val % 2 = 0 then L else -L) else 0 := fun p ↦ by
    rw [pointCoord_naePoints p.isLt (by omega)]; simp [naeCoordVal, v, L, hr]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_fin_two_mul]; refine sum_eq_zero fun i _ ↦ ?_
    have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    rw [hpt ⟨2 * i.val, by omega⟩, hpt ⟨2 * i.val + 1, by omega⟩, two_mul_div_two,
      two_mul_add_one_div_two, Nat.mul_mod_right]
    simp only [hm1, ↓reduceIte]; split_ifs <;> ring
  · rw [sum_fin_two_mul]
    have hq_term : ∀ i : Fin v,
        (pointCoord (naePoints φ) (2 * i.val) r) ^ 2 +
          (pointCoord (naePoints φ) (2 * i.val + 1) r) ^ 2 =
        if i = rFin then 2 * (L * L) else 0 := fun i ↦ by
      have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      rw [hpt ⟨2 * i.val, by omega⟩, hpt ⟨2 * i.val + 1, by omega⟩, two_mul_div_two,
        two_mul_add_one_div_two, Nat.mul_mod_right]
      simp only [hm1, ↓reduceIte]
      by_cases hir : i = rFin
      · subst hir; simp [rFin]; ring
      · have hne : r ≠ i.val := fun h ↦ hir (Fin.ext h.symm); simp [hne, hir]
    rw [sum_congr rfl fun i _ ↦ hq_term i, sum_ite_eq']; simp only [mem_univ, ↓reduceIte]; rfl
  · have hind : ∑ p ∈ C₁, pointCoord (naePoints φ) p.val r =
        ∑ p : Fin (2 * v), if p ∈ C₁ then pointCoord (naePoints φ) p.val r else 0 := by
      rw [← sum_filter, filter_univ_mem]
    rw [hind, sum_fin_two_mul]
    have hs_term : ∀ i : Fin v,
        (if (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ then
            pointCoord (naePoints φ) (2 * i.val) r else 0) +
          (if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ then
            pointCoord (naePoints φ) (2 * i.val + 1) r else 0) =
        if i = rFin then
          ((if (⟨2 * r, by omega⟩ : Fin (2 * v)) ∈ C₁ then L else 0) +
            (if (⟨2 * r + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ then -L else 0))
        else 0 := fun i ↦ by
      have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      rw [hpt ⟨2 * i.val, by omega⟩, hpt ⟨2 * i.val + 1, by omega⟩, two_mul_div_two,
        two_mul_add_one_div_two, Nat.mul_mod_right]
      simp only [hm1, ↓reduceIte]
      by_cases hir : i = rFin
      · subst hir; simp [rFin]
      · have hne : r ≠ i.val := fun h ↦ hir (Fin.ext h.symm); simp [hne, hir]
    rw [sum_congr rfl fun i _ ↦ hs_term i, sum_ite_eq']; simp only [mem_univ, ↓reduceIte]; rfl

private lemma card_eq_of_split_all {v : ℕ} {C₁ : Finset (Fin (2 * v))}
    (hsplit : ∀ i : Fin v,
      ((⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∉ C₁)) : C₁.card = v := by
  have hq : (C₁.card : ℚ) = (v : ℚ) := by
    have hc : (C₁.card : ℚ) = ∑ p : Fin (2 * v), if p ∈ C₁ then (1 : ℚ) else 0 := by
      rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul, mul_one]
    rw [hc, sum_fin_two_mul]
    have h1_each : ∀ i : Fin v,
        (if (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ then (1 : ℚ) else 0) +
          (if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ then (1 : ℚ) else 0) = 1 := fun i ↦ by
      have hsp := hsplit i
      by_cases hp0 : (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
        by_cases hp1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ <;> simp [hp0, hp1] at hsp ⊢
    rw [sum_congr rfl fun i _ ↦ h1_each i, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  exact_mod_cast hq

private lemma split_partition_cost {φ : NAECNF ℕ} (hsyn : IsExactThreeDistinctCNF φ)
    (hm : 1 ≤ φ.length) {C₁ C₂ : Finset (Fin (2 * (naeVars φ).length))}
    (h1 : C₁.Nonempty) (h2 : C₂.Nonempty) (hdisj : Disjoint C₁ C₂)
    (hunion : C₁ ∪ C₂ = univ) (hcard1 : C₁.card = (naeVars φ).length)
    (hcard2 : C₂.card = (naeVars φ).length) (σ : ℕ → Bool)
    (hsplit : ∀ i : Fin (naeVars φ).length,
      ((⟨2 * i.val, by omega⟩ : Fin (2 * (naeVars φ).length)) ∈ C₁ ↔
        σ ((naeVars φ).getD i.val 0) = true) ∧
      ((⟨2 * i.val + 1, by omega⟩ : Fin (2 * (naeVars φ).length)) ∈ C₁ ↔
        σ ((naeVars φ).getD i.val 0) = false)) :
    let v := (naeVars φ).length
    let m := φ.length
    let L : ℚ := (((3 * m + 4) * v : ℕ) : ℚ)
    let satCount := φ.countP fun c ↦ evalNAEClause σ c && evalNAEClause (fun u ↦ !σ u) c
    kmeansClusterCost (v + 3 * m) (naePoints φ) C₁ +
      kmeansClusterCost (v + 3 * m) (naePoints φ) C₂ =
      2 * ((v - 1 : ℕ) : ℚ) * (L * L) + 12 * (m : ℚ) -
        (16 * (satCount : ℚ)) / (v : ℚ) := by
  dsimp only
  let V := naeVars φ; let v := V.length; let m := φ.length
  let L : ℚ := (((3 * m + 4) * v : ℕ) : ℚ)
  have hv3 : 3 ≤ v := three_le_length_naeVars hsyn hm
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kmeansClusterCost_eq_sum_range, kmeansClusterCost_eq_sum_range, ← sum_add_distrib,
    Finset.sum_range_add]
  have hfactor : ((2 * v : ℕ) : ℚ) / ((C₁.card : ℚ) * (C₂.card : ℚ)) = 2 / (v : ℚ) := by
    rw [hcard1, hcard2]; change ((2 * v : ℕ) : ℚ) / ((v : ℚ) * (v : ℚ)) = 2 / (v : ℚ)
    push_cast; field_simp [hv_ne]
  have hvar_each : ∀ r ∈ Finset.range v,
      (∑ i ∈ C₁, (pointCoord (naePoints φ) i.val r -
          (∑ j ∈ C₁, pointCoord (naePoints φ) j.val r) / (C₁.card : ℚ)) ^ 2) +
        (∑ i ∈ C₂, (pointCoord (naePoints φ) i.val r -
          (∑ j ∈ C₂, pointCoord (naePoints φ) j.val r) / (C₂.card : ℚ)) ^ 2) =
      2 * (L * L) - (2 / (v : ℚ)) * (L * L) := fun r hr ↦ by
    have hr_lt : r < v := Finset.mem_range.mp hr
    obtain ⟨hsum0, hQ, hS1_eq⟩ := varCoord_stats hr_lt C₁
    rw [twoPart_coord_cost h1 h2 hdisj hunion _ hsum0, hfactor, hQ, hS1_eq]
    obtain ⟨hs0, hs1⟩ := hsplit ⟨r, hr_lt⟩
    cases hb : σ (V.getD r 0)
    · have hnot0 : (⟨2 * r, by omega⟩ : Fin (2 * v)) ∉ C₁ :=
        fun h ↦ Bool.false_ne_true (hb.symm.trans (hs0.mp h))
      simp only [hnot0, hs1.mpr hb, ↓reduceIte, zero_add, neg_sq]; rw [sq]
    · have hnot1 : (⟨2 * r + 1, by omega⟩ : Fin (2 * v)) ∉ C₁ :=
        fun h ↦ Bool.false_ne_true ((hs1.mp h).symm.trans hb)
      simp only [hs0.mpr hb, hnot1, ↓reduceIte, add_zero]; rw [sq]
  have hvar_sum : ∑ r ∈ Finset.range v,
      ((∑ i ∈ C₁, (pointCoord (naePoints φ) i.val r -
          (∑ j ∈ C₁, pointCoord (naePoints φ) j.val r) / (C₁.card : ℚ)) ^ 2) +
        (∑ i ∈ C₂, (pointCoord (naePoints φ) i.val r -
          (∑ j ∈ C₂, pointCoord (naePoints φ) j.val r) / (C₂.card : ℚ)) ^ 2)) =
      2 * ((v - 1 : ℕ) : ℚ) * (L * L) := by
    rw [sum_congr rfl hvar_each, sum_const, card_range, nsmul_eq_mul,
      show ((v - 1 : ℕ) : ℚ) = (v : ℚ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    field_simp [hv_ne]
  have h3m_split : ∀ g : ℕ → ℚ, ∑ t ∈ Finset.range (3 * m), g t =
      ∑ cIdx ∈ Finset.range m, (g (3 * cIdx) + g (3 * cIdx + 1) + g (3 * cIdx + 2)) := fun g ↦ by
    have hrec : ∀ k, ∑ t ∈ Finset.range (3 * k), g t =
        ∑ cIdx ∈ Finset.range k, (g (3 * cIdx) + g (3 * cIdx + 1) + g (3 * cIdx + 2)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    exact hrec m
  rw [hvar_sum, h3m_split]
  have hclause_each : ∀ cIdx ∈ Finset.range m,
      (let g := fun t ↦
        (∑ i ∈ C₁, (pointCoord (naePoints φ) i.val (v + t) -
            (∑ j ∈ C₁, pointCoord (naePoints φ) j.val (v + t)) / (C₁.card : ℚ)) ^ 2) +
          (∑ i ∈ C₂, (pointCoord (naePoints φ) i.val (v + t) -
            (∑ j ∈ C₂, pointCoord (naePoints φ) j.val (v + t)) / (C₂.card : ℚ)) ^ 2)
       g (3 * cIdx) + g (3 * cIdx + 1) + g (3 * cIdx + 2)) =
      12 - (2 / (v : ℚ)) *
        (if evalNAEClause σ (φ.getD cIdx []) && evalNAEClause (fun u ↦ !σ u) (φ.getD cIdx [])
         then (8 : ℚ) else 0) := fun cIdx hcIdx ↦ by
    have hc_lt : cIdx < φ.length := Finset.mem_range.mp hcIdx
    have hc_mem : φ[cIdx] ∈ φ := List.getElem_mem hc_lt
    have hc_getD : φ.getD cIdx [] = φ[cIdx] := List.getD_eq_getElem φ [] hc_lt
    rw [hc_getD]
    obtain ⟨ℓ₀, ℓ₁, ℓ₂, hcEq, h01, h02, h12⟩ := exactThree_clause (hsyn _ hc_mem)
    have hm0 : ℓ₀.1 ∈ V := mem_naeVars.mpr ⟨φ[cIdx], hc_mem, ℓ₀.2, by rw [hcEq]; simp⟩
    have hm1 : ℓ₁.1 ∈ V := mem_naeVars.mpr ⟨φ[cIdx], hc_mem, ℓ₁.2, by rw [hcEq]; simp⟩
    have hm2 : ℓ₂.1 ∈ V := mem_naeVars.mpr ⟨φ[cIdx], hc_mem, ℓ₂.2, by rw [hcEq]; simp⟩
    have hslot_val : ∀ (slot : ℕ) (ℓA ℓB : NAELiteral ℕ), slot < 3 →
        (φ[cIdx]).getD slot (0, false) = ℓA → (φ[cIdx]).getD ((slot + 1) % 3) (0, false) = ℓB →
        ℓA.1 ≠ ℓB.1 → ℓA.1 ∈ V → ℓB.1 ∈ V →
        (∑ i ∈ C₁, (pointCoord (naePoints φ) i.val (v + (3 * cIdx + slot)) -
            (∑ j ∈ C₁, pointCoord (naePoints φ) j.val (v + (3 * cIdx + slot))) /
              (C₁.card : ℚ)) ^ 2) +
          (∑ i ∈ C₂, (pointCoord (naePoints φ) i.val (v + (3 * cIdx + slot)) -
            (∑ j ∈ C₂, pointCoord (naePoints φ) j.val (v + (3 * cIdx + slot))) /
              (C₂.card : ℚ)) ^ 2) =
        4 - (2 / (v : ℚ)) * ((if evalNAELit σ ℓA then (1 : ℚ) else -1) -
          (if evalNAELit σ ℓB then (1 : ℚ) else -1)) ^ 2 :=
      fun slot ℓA ℓB hslot hgetA hgetB hAB hAV hBV ↦ by
        have hpt_slot : ∀ p : Fin (2 * v),
            pointCoord (naePoints φ) p.val (v + (3 * cIdx + slot)) =
              naeClausePairVal (V.getD (p.val / 2) 0) (decide (p.val % 2 = 0)) ℓA ℓB := fun p ↦ by
          rw [pointCoord_naePoints p.isLt (by dsimp [V, v, m] at *; omega)]; unfold naeCoordVal
          have hnot_lt : decide (v + (3 * cIdx + slot) < v) = false := decide_eq_false (by omega)
          have hsub : v + (3 * cIdx + slot) - v = 3 * cIdx + slot := by omega
          have hdiv : (3 * cIdx + slot) / 3 = cIdx := by omega
          have hmod : (3 * cIdx + slot) % 3 = slot := by omega
          dsimp only [V, v] at hnot_lt hsub ⊢
          rw [hnot_lt]
          simp only [Bool.false_eq_true, ↓reduceIte, hsub, hdiv, hmod, hc_getD, hgetA, hgetB]
        obtain ⟨hsum0, hsq4⟩ := clausePair_stats (v := v) rfl (nodup_naeVars φ) hAB hAV hBV
        have hsum0' : ∑ p : Fin (2 * v), pointCoord (naePoints φ) p.val (v + (3 * cIdx + slot)) =
            0 := by simpa only [hpt_slot] using hsum0
        have hsq4' : ∑ p : Fin (2 * v),
            (pointCoord (naePoints φ) p.val (v + (3 * cIdx + slot))) ^ 2 = 4 := by
          simpa only [hpt_slot] using hsq4
        have hS1' : ∑ p ∈ C₁, pointCoord (naePoints φ) p.val (v + (3 * cIdx + slot)) =
            (if evalNAELit σ ℓA then (1 : ℚ) else -1) -
              (if evalNAELit σ ℓB then (1 : ℚ) else -1) := by
          simpa only [hpt_slot] using
            clausePair_split_sum (v := v) rfl (nodup_naeVars φ) σ hsplit hAB hAV hBV
        rw [twoPart_coord_cost h1 h2 hdisj hunion _ hsum0', hfactor, hsq4', hS1']
    dsimp only
    have hs0 := hslot_val 0 ℓ₀ ℓ₁ (by decide) (by rw [hcEq]; rfl) (by rw [hcEq]; rfl) h01 hm0 hm1
    have hs1 := hslot_val 1 ℓ₁ ℓ₂ (by decide) (by rw [hcEq]; rfl) (by rw [hcEq]; rfl) h12 hm1 hm2
    have hs2 := hslot_val 2 ℓ₂ ℓ₀ (by decide) (by rw [hcEq]; rfl)
      (by rw [hcEq]; rfl) h02.symm hm2 hm0
    simp only [add_zero] at hs0
    rw [hs0, hs1, hs2, hcEq, clause_evalNAE_iff_three]
    have hdiff := nae_three_diff_sq (evalNAELit σ ℓ₀) (evalNAELit σ ℓ₁) (evalNAELit σ ℓ₂)
    dsimp only at hdiff; linear_combination -(2 / (v : ℚ)) * hdiff
  rw [sum_congr rfl hclause_each]
  have hlist_count : ∀ (ψ : NAECNF ℕ),
      ∑ x ∈ Finset.range ψ.length,
        (if evalNAEClause σ (ψ.getD x []) && evalNAEClause (fun u ↦ !σ u) (ψ.getD x [])
         then (8 : ℚ) else 0) =
      8 * ((ψ.countP fun c ↦ evalNAEClause σ c && evalNAEClause (fun u ↦ !σ u) c : ℕ) : ℚ) := by
    intro ψ; induction ψ with
    | nil => simp
    | cons c cs ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.countP_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [ih, Nat.cast_add]
      cases (evalNAEClause σ c && evalNAEClause (fun u ↦ !σ u) c) <;> simp; ring
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, hlist_count φ]
  dsimp [m]; ring

private lemma nonsplit_var_cost_lower {φ : NAECNF ℕ} (hsyn : IsExactThreeDistinctCNF φ)
    (hm : 1 ≤ φ.length) {C₁ C₂ : Finset (Fin (2 * (naeVars φ).length))}
    (h1 : C₁.Nonempty) (h2 : C₂.Nonempty) (hdisj : Disjoint C₁ C₂)
    (hunion : C₁ ∪ C₂ = univ)
    (hnonsplit : ¬(∀ i : Fin (naeVars φ).length,
      ((⟨2 * i.val, by omega⟩ : Fin (2 * (naeVars φ).length)) ∈ C₁ ↔
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (naeVars φ).length)) ∉ C₁))) :
    let v := (naeVars φ).length
    let m := φ.length
    let L : ℚ := (((3 * m + 4) * v : ℕ) : ℚ)
    2 * ((v - 1 : ℕ) : ℚ) * (L * L) + 12 * (m : ℚ) + 16 ≤
      kmeansClusterCost (v + 3 * m) (naePoints φ) C₁ +
        kmeansClusterCost (v + 3 * m) (naePoints φ) C₂ := by
  dsimp only
  let V := naeVars φ; let v := V.length; let m := φ.length
  let L : ℚ := (((3 * m + 4) * v : ℕ) : ℚ)
  have hv3 : 3 ≤ v := three_le_length_naeVars hsyn hm
  have hv_pos : (0 : ℚ) < (v : ℚ) := Nat.cast_pos.mpr (by omega)
  let splitPred (i : Fin v) : Bool :=
    decide ((⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁) !=
      decide ((⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁)
  let splitSet : Finset (Fin v) := univ.filter fun i ↦ splitPred i = true
  have hsplitPred_iff : ∀ i : Fin v, splitPred i = true ↔
      ((⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∉ C₁) := fun i ↦ by
    dsimp [splitPred]
    by_cases h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
      by_cases h1' : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ <;> simp [h0, h1']
  have hsplit_lt : splitSet.card < v := by
    by_contra hge
    have hEq : splitSet = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
    exact hnonsplit fun i ↦
      (hsplitPred_iff i).mp (mem_filter.mp (hEq.symm ▸ mem_univ i : i ∈ splitSet)).2
  let s := splitSet.card
  rw [kmeansClusterCost_eq_sum_range, kmeansClusterCost_eq_sum_range, ← sum_add_distrib,
    Finset.sum_range_add]
  have hclause_nn : 0 ≤ ∑ t ∈ Finset.range (3 * m),
      ((∑ i ∈ C₁, (pointCoord (naePoints φ) i.val (v + t) -
          (∑ j ∈ C₁, pointCoord (naePoints φ) j.val (v + t)) / (C₁.card : ℚ)) ^ 2) +
        (∑ i ∈ C₂, (pointCoord (naePoints φ) i.val (v + t) -
          (∑ j ∈ C₂, pointCoord (naePoints φ) j.val (v + t)) / (C₂.card : ℚ)) ^ 2)) :=
    sum_nonneg fun _ _ ↦ add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hvar_each : ∀ r ∈ Finset.range v,
      (∑ i ∈ C₁, (pointCoord (naePoints φ) i.val r -
          (∑ j ∈ C₁, pointCoord (naePoints φ) j.val r) / (C₁.card : ℚ)) ^ 2) +
        (∑ i ∈ C₂, (pointCoord (naePoints φ) i.val r -
          (∑ j ∈ C₂, pointCoord (naePoints φ) j.val r) / (C₂.card : ℚ)) ^ 2) =
      2 * (L * L) - (((2 * v : ℕ) : ℚ) / ((C₁.card : ℚ) * (C₂.card : ℚ))) *
        (if hr' : r < v then (if (⟨r, hr'⟩ : Fin v) ∈ splitSet then L * L else 0) else 0) :=
    fun r hr ↦ by
      have hr_lt : r < v := Finset.mem_range.mp hr
      obtain ⟨hsum0, hQ, hS1_eq⟩ := varCoord_stats hr_lt C₁
      rw [twoPart_coord_cost h1 h2 hdisj hunion _ hsum0, hQ, hS1_eq]
      simp only [hr_lt, ↓reduceDIte, splitSet, mem_filter, mem_univ, true_and, hsplitPred_iff]
      by_cases hp0 : (⟨2 * r, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
        by_cases hp1 : (⟨2 * r + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
        simp only [hp0, hp1, not_true_eq_false, not_false_eq_true, iff_true, iff_false, iff_self,
          ↓reduceIte, add_neg_cancel, zero_add, add_zero, zero_pow two_ne_zero, neg_sq] <;>
        first | rw [sq] | rfl
  let bothOne : Finset (Fin v) := univ.filter fun i ↦
    (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ ∧ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁
  let bothTwo : Finset (Fin v) := univ.filter fun i ↦
    (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∉ C₁ ∧ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∉ C₁
  let a := bothOne.card; let b := bothTwo.card
  have hsab : s + a + b = v := by
    have hsum1 : ∀ i : Fin v,
        (if i ∈ splitSet then 1 else 0) + (if i ∈ bothOne then 1 else 0) +
          (if i ∈ bothTwo then 1 else 0) = (1 : ℕ) := fun i ↦ by
      simp only [splitSet, bothOne, bothTwo, mem_filter, mem_univ, true_and, hsplitPred_iff]
      by_cases h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
        by_cases h1' : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ <;> simp [h0, h1']
    have htot : ∑ i : Fin v, ((if i ∈ splitSet then 1 else 0) + (if i ∈ bothOne then 1 else 0) +
        (if i ∈ bothTwo then 1 else 0)) = ∑ _i : Fin v, (1 : ℕ) :=
      sum_congr rfl fun i _ ↦ hsum1 i
    simp only [sum_add_distrib, ← sum_filter, filter_univ_mem, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at htot
    exact htot
  have hc1_eq : C₁.card = s + 2 * a := by
    have h1q : ((C₁.card : ℕ) : ℚ) = ((s + 2 * a : ℕ) : ℚ) := by
      have hcard_q : (C₁.card : ℚ) = ∑ p : Fin (2 * v), if p ∈ C₁ then (1 : ℚ) else 0 := by
        rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_q, sum_fin_two_mul]
      have hpair1 : ∀ i : Fin v,
          (if (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ then (1 : ℚ) else 0) +
            (if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ then (1 : ℚ) else 0) =
          (if i ∈ splitSet then (1 : ℚ) else 0) + 2 * (if i ∈ bothOne then (1 : ℚ) else 0) :=
        fun i ↦ by
          simp only [splitSet, bothOne, mem_filter, mem_univ, true_and, hsplitPred_iff]
          by_cases hp0 : (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
            by_cases hp1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
            simp [hp0, hp1]; norm_num
      rw [sum_congr rfl fun i _ ↦ hpair1 i, sum_add_distrib, ← mul_sum]
      simp only [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul, mul_one]
      dsimp [s, a]; push_cast; ring
    exact_mod_cast h1q
  have h12 : C₁.card + C₂.card = 2 * v := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hc2_eq : C₂.card = s + 2 * b := by omega
  have hprod_ge : s * v + 1 ≤ C₁.card * C₂.card := by
    have hc1_pos : 1 ≤ C₁.card := h1.card_pos; have hc2_pos : 1 ≤ C₂.card := h2.card_pos
    rw [hc1_eq] at hc1_pos; rw [hc2_eq] at hc2_pos; rw [hc1_eq, hc2_eq]
    have hab_pos : 1 ≤ a + b := by omega
    have hid : (s + 2 * a) * (s + 2 * b) = s * (s + a + b) + (s * (a + b) + 4 * a * b) := by ring
    rw [← hsab, hid]
    by_cases hs0 : s = 0
    · rw [hs0] at hc1_pos hc2_pos ⊢; nlinarith
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0; nlinarith
  have hprod_le : C₁.card * C₂.card ≤ v * v := by
    nlinarith [sq_nonneg ((C₁.card : ℤ) - (C₂.card : ℤ))]
  have hvar_sum : ∑ r ∈ Finset.range v,
      ((∑ i ∈ C₁, (pointCoord (naePoints φ) i.val r -
          (∑ j ∈ C₁, pointCoord (naePoints φ) j.val r) / (C₁.card : ℚ)) ^ 2) +
        (∑ i ∈ C₂, (pointCoord (naePoints φ) i.val r -
          (∑ j ∈ C₂, pointCoord (naePoints φ) j.val r) / (C₂.card : ℚ)) ^ 2)) =
      2 * (v : ℚ) * (L * L) -
        (((2 * v : ℕ) : ℚ) / ((C₁.card : ℚ) * (C₂.card : ℚ))) * ((s : ℚ) * (L * L)) := by
    rw [sum_congr rfl hvar_each, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    have hsplit_sum : ∑ r ∈ Finset.range v,
        (if hr' : r < v then (if (⟨r, hr'⟩ : Fin v) ∈ splitSet then L * L else 0) else 0) =
        (s : ℚ) * (L * L) := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hfc : ∀ r : Fin v,
          (if hr' : r.val < v then (if (⟨r.val, hr'⟩ : Fin v) ∈ splitSet then L * L else 0)
            else 0) = (if r ∈ splitSet then L * L else 0) :=
        fun r ↦ by simp only [r.isLt, ↓reduceDIte, Fin.eta]
      rw [sum_congr rfl fun r _ ↦ hfc r, ← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul]
    rw [hsplit_sum]; ring
  rw [hvar_sum]
  have hm_prod_pos : (0 : ℚ) < (C₁.card : ℚ) * (C₂.card : ℚ) :=
    mul_pos (Nat.cast_pos.mpr h1.card_pos) (Nat.cast_pos.mpr h2.card_pos)
  have hdiff_var :
      2 * ((v - 1 : ℕ) : ℚ) * (L * L) + (2 * (L * L)) / ((v : ℚ) * (v : ℚ)) ≤
        2 * (v : ℚ) * (L * L) -
          (((2 * v : ℕ) : ℚ) / ((C₁.card : ℚ) * (C₂.card : ℚ))) * ((s : ℚ) * (L * L)) := by
    rw [show ((v - 1 : ℕ) : ℚ) = (v : ℚ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    have hprod_ge_q : (s : ℚ) * (v : ℚ) + 1 ≤ (C₁.card : ℚ) * (C₂.card : ℚ) := by
      exact_mod_cast hprod_ge
    have hprod_le_q : (C₁.card : ℚ) * (C₂.card : ℚ) ≤ (v : ℚ) * (v : ℚ) := by
      exact_mod_cast hprod_le
    have hstep1 : (((2 * v : ℕ) : ℚ) / ((C₁.card : ℚ) * (C₂.card : ℚ))) * ((s : ℚ) * (L * L)) ≤
        2 * (L * L) * (1 - 1 / ((C₁.card : ℚ) * (C₂.card : ℚ))) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div, one_sub_div hm_prod_pos.ne',
        mul_div_assoc', le_div_iff₀ hm_prod_pos, div_mul_cancel₀ _ hm_prod_pos.ne']
      nlinarith [show 0 ≤ 2 * (L * L) by positivity]
    have hstep2 := div_le_div_of_nonneg_left (show (0 : ℚ) ≤ 2 * (L * L) by positivity)
      hm_prod_pos hprod_le_q
    linarith [show 2 * (L * L) * (1 - 1 / ((C₁.card : ℚ) * (C₂.card : ℚ))) =
        2 * (L * L) - (2 * (L * L)) / ((C₁.card : ℚ) * (C₂.card : ℚ)) by ring,
      show 2 * ((v : ℚ) - 1) * (L * L) = 2 * (v : ℚ) * (L * L) - 2 * (L * L) by ring]
  have hL_val : (2 * (L * L)) / ((v : ℚ) * (v : ℚ)) = 2 * ((3 * m + 4 : ℕ) : ℚ) ^ 2 := by
    dsimp [L]; push_cast; field_simp [hv_pos.ne']
  have hm_ge1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hlarge : 12 * (m : ℚ) + 16 ≤ 2 * ((3 * m + 4 : ℕ) : ℚ) ^ 2 := by push_cast; nlinarith
  linarith

/-- **Gap theorem for `TwoMeans.fromNAEEUThreeSAT`**:
every reduced instance has `k = 2`, `n ≥ 2`, and `gapOf φ > 0`; satisfiable `NAEEUThreeSAT`
formulas map to `TwoMeans` instances of cost at most `bound`, whereas unsatisfiable formulas have
every `2`-partition cost at least `bound + gapOf φ`. -/
theorem fromNAEEUThreeSAT_gap (φ : NAECNF ℕ) :
    let x := fromNAEEUThreeSAT φ
    x.k = 2 ∧ 2 ≤ x.n ∧ 0 < gapOf φ ∧
      (φ ∈ NAEEUThreeSAT → x ∈ TwoMeans) ∧
      (φ ∉ NAEEUThreeSAT →
        ∀ P : Finpartition (univ : Finset (Fin x.n)), P.parts.card = 2 →
          x.bound + gapOf φ ≤ kmeansCost x.n x.d x.points P) := by
  dsimp only
  by_cases hsyn_b : tokExact3Check (naeCNFToks φ) = true
  · have hsyn : IsExactThreeDistinctCNF φ := (tokExact3Check_iff φ).mp hsyn_b
    by_cases hm0 : φ.length = 0
    · have hφnil : φ = [] := List.eq_nil_of_length_eq_zero hm0
      have hmemNAE : φ ∈ NAEEUThreeSAT := by
        rw [hφnil]; exact And.intro (fun c hc ↦ nomatch hc) (Exists.intro (fun _ ↦ false) rfl)
      have hx_eq : fromNAEEUThreeSAT φ = yesInstance := by simp [fromNAEEUThreeSAT, hsyn_b, hm0]
      have hgap_eq : gapOf φ = 2 := by simp [gapOf, hm0]
      rw [hx_eq, hgap_eq]
      exact ⟨rfl, le_rfl, by norm_num, fun _ ↦ yesInstance_mem, fun hnot ↦ (hnot hmemNAE).elim⟩
    · have hm1 : 1 ≤ φ.length := Nat.pos_of_ne_zero hm0
      have hv3 : 3 ≤ (naeVars φ).length := three_le_length_naeVars hsyn hm1
      have hx_eq : fromNAEEUThreeSAT φ =
          (let V := naeVars φ; let v := V.length; let m := φ.length
           let L : ℚ := (((3 * m + 4) * v : ℕ) : ℚ)
           ⟨2 * v, v + 3 * m, naePoints φ, 2,
             2 * ((v - 1 : ℕ) : ℚ) * (L * L) + 12 * (m : ℚ) - (16 * (m : ℚ)) / (v : ℚ)⟩) := by
        simp [fromNAEEUThreeSAT, hsyn_b, hm0]
      have hgap_eq : gapOf φ = 16 / ((naeVars φ).length : ℚ) := by simp [gapOf, hsyn_b, hm1]
      rw [hx_eq, hgap_eq]; dsimp only
      have hv_pos : (0 : ℚ) < ((naeVars φ).length : ℚ) := Nat.cast_pos.mpr (by omega)
      refine ⟨rfl, by omega, div_pos (by norm_num) hv_pos, ?_, ?_⟩
      · rintro ⟨_, σ, hσ⟩; refine ⟨rfl, ?_⟩
        let V := naeVars φ; let v := V.length
        let α : Fin (2 * v) → ℕ := fun p ↦
          if (decide (p.val % 2 = 0)) == σ (V.getD (p.val / 2) 0) then 0 else 1
        let cOf : ℕ → Fin (2 * v) := fun a ↦
          if a = 0 then if σ (V.getD 0 0) then ⟨0, by dsimp [V, v]; omega⟩
            else ⟨1, by dsimp [V, v]; omega⟩
          else if σ (V.getD 0 0) then ⟨1, by dsimp [V, v]; omega⟩
            else ⟨0, by dsimp [V, v]; omega⟩
        have hα_lt : ∀ p : Fin (2 * v), α p < 2 := fun p ↦ by dsimp [α]; split_ifs <;> decide
        have hα0 : α ⟨0, by dsimp [V, v]; omega⟩ = if σ (V.getD 0 0) then 0 else 1 := by
          have h0 : (0 : ℕ) / 2 = 0 := rfl
          change (if (decide (0 % 2 = 0) == σ (V.getD (0 / 2) 0)) = true then 0 else 1) = _
          rw [h0]; cases σ (V.getD 0 0) <;> rfl
        have hα1 : α ⟨1, by dsimp [V, v]; omega⟩ = if σ (V.getD 0 0) then 1 else 0 := by
          have h1 : (1 : ℕ) / 2 = 0 := rfl
          change (if (decide (1 % 2 = 0) == σ (V.getD (1 / 2) 0)) = true then 0 else 1) = _
          rw [h1]; cases σ (V.getD 0 0) <;> rfl
        have hc_eq : ∀ a < 2, α (cOf a) = a := fun a ha ↦ by
          interval_cases a
          · change α (if σ (V.getD 0 0) then ⟨0, _⟩ else ⟨1, _⟩) = 0
            split_ifs with hb <;> simp only [hα0, hα1, hb, Bool.false_eq_true, ↓reduceIte]
          · change α (if σ (V.getD 0 0) then ⟨1, _⟩ else ⟨0, _⟩) = 1
            split_ifs with hb <;> simp only [hα0, hα1, hb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨P, hPcard, hPsum⟩ := EuclideanKMeans.exists_finpartition_sum_of_assign α cOf
          hα_lt hc_eq (kmeansClusterCost (v + 3 * φ.length) (naePoints φ))
        refine ⟨P, hPcard, ?_⟩
        change kmeansCost (2 * v) (v + 3 * φ.length) (naePoints φ) P ≤ _
        rw [kmeansCost_eq_sum_parts, hPsum, Finset.sum_range_succ, Finset.sum_range_one]
        let C₁ := univ.filter fun p : Fin (2 * v) ↦ α p = 0
        let C₂ := univ.filter fun p : Fin (2 * v) ↦ α p = 1
        have h1 : C₁.Nonempty := ⟨cOf 0, mem_filter.mpr ⟨mem_univ _, hc_eq 0 (by decide)⟩⟩
        have h2 : C₂.Nonempty := ⟨cOf 1, mem_filter.mpr ⟨mem_univ _, hc_eq 1 (by decide)⟩⟩
        have hdisj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
          have e1 := (mem_filter.mp hp1).2; have e2 := (mem_filter.mp hp2).2; omega
        have hunion : C₁ ∪ C₂ = univ := by
          ext p; simp only [mem_union, C₁, C₂, mem_filter, mem_univ, true_and, iff_true]
          have := hα_lt p; omega
        have hsplit : ∀ i : Fin v,
            ((⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔ σ (V.getD i.val 0) = true) ∧
            ((⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔ σ (V.getD i.val 0) = false) :=
          fun i ↦ by
            simp only [C₁, mem_filter, mem_univ, true_and, α, two_mul_div_two,
              two_mul_add_one_div_two, decide_two_mul_mod_two, decide_two_mul_add_one_mod_two]
            cases σ (V.getD i.val 0) <;> simp
        have hcard1 : C₁.card = v := card_eq_of_split_all fun i ↦ by
          obtain ⟨hs0, hs1⟩ := hsplit i; cases σ (V.getD i.val 0) <;> simp [hs0, hs1]
        have hcard2 : C₂.card = v := by
          have h12 : C₁.card + C₂.card = 2 * v := by
            rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
          omega
        have hcost_eq := split_partition_cost hsyn hm1 h1 h2 hdisj hunion hcard1 hcard2 σ hsplit
        dsimp only at hcost_eq
        have hcount_all :
            (φ.countP fun c ↦ evalNAEClause σ c && evalNAEClause (fun u ↦ !σ u) c) = φ.length := by
          rw [List.countP_eq_length]; intro c hc
          simp only [evalNAECNF, List.all_eq_true, Bool.and_eq_true] at hσ
          obtain ⟨h1c, h2c⟩ := hσ c hc; have h1c' : evalNAEClause σ c = true := h1c
          have h2c' : evalNAEClause (fun u ↦ !σ u) c = true := by
            obtain ⟨l, hl, hln⟩ := List.any_eq_true.mp h2c
            exact List.any_eq_true.mpr ⟨l, hl, by rw [evalNAELit_not]; exact hln⟩
          simp [h1c', h2c']
        rw [hcount_all] at hcost_eq
        change kmeansClusterCost (v + 3 * φ.length) (naePoints φ) C₁ +
          kmeansClusterCost (v + 3 * φ.length) (naePoints φ) C₂ ≤ _; linarith
      · intro hnotNAE P hPcard
        let V := naeVars φ; let v := V.length; let m := φ.length
        obtain ⟨C₁, C₂, hCne, hPparts⟩ := Finset.card_eq_two.mp hPcard
        have hC1_mem : C₁ ∈ P.parts := hPparts ▸ mem_insert_self C₁ {C₂}
        have hC2_mem : C₂ ∈ P.parts := hPparts ▸ mem_insert_of_mem (mem_singleton_self C₂)
        have h1 := P.nonempty_of_mem_parts hC1_mem; have h2 := P.nonempty_of_mem_parts hC2_mem
        have hdisj : Disjoint C₁ C₂ := P.disjoint hC1_mem hC2_mem hCne
        have hunion : C₁ ∪ C₂ = univ := by
          simpa only [hPparts, sup_insert, sup_singleton, id_eq] using P.sup_parts
        rw [kmeansCost_eq_sum_parts, hPparts, sum_pair hCne]
        by_cases hsplit_all : ∀ i : Fin v,
            ((⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔
              (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∉ C₁)
        · let σ : ℕ → Bool := fun u ↦ if hmem : u ∈ V then
            decide ((⟨2 * V.idxOf u, by have := List.idxOf_lt_length_iff.mpr hmem; omega⟩ :
              Fin (2 * v)) ∈ C₁) else false
          have hsplit_σ : ∀ i : Fin v,
              ((⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔ σ (V.getD i.val 0) = true) ∧
              ((⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ ↔ σ (V.getD i.val 0) = false) :=
            fun i ↦ by
              have hσi : σ (V.getD i.val 0) =
                  decide ((⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁) := by
                rw [List.getD_eq_getElem V 0 i.isLt]; dsimp [σ]
                simp only [List.getElem_mem i.isLt, ↓reduceDIte]; congr 1
                exact propext (iff_of_eq (congrArg (· ∈ C₁)
                  (Fin.ext (by dsimp only; rw [(nodup_naeVars φ).idxOf_getElem i.val i.isLt]))))
              rw [hσi]; have hsp := hsplit_all i
              by_cases hp0 : (⟨2 * i.val, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
                by_cases hp1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * v)) ∈ C₁ <;>
                simp [hp0, hp1] at hsp ⊢
          have hcard1 : C₁.card = v := card_eq_of_split_all hsplit_all
          have hcard2 : C₂.card = v := by
            have h12 : C₁.card + C₂.card = 2 * v := by
              rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
            omega
          have hcost_eq :=
            split_partition_cost hsyn hm1 h1 h2 hdisj hunion hcard1 hcard2 σ hsplit_σ
          dsimp only at hcost_eq
          set sc := φ.countP fun c ↦ evalNAEClause σ c && evalNAEClause (fun u ↦ !σ u) c
          have hcount_lt : sc < m := by
            have hle : sc ≤ m := List.countP_le_length
            by_contra hge
            have hall := List.countP_eq_length.mp (show sc = φ.length by omega)
            apply hnotNAE; refine ⟨hsyn, σ, ?_⟩
            simp only [evalNAECNF, List.all_eq_true, Bool.and_eq_true]
            intro c hc; obtain ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp (hall c hc)
            refine ⟨h1c, List.any_eq_true.mpr ?_⟩
            obtain ⟨l, hl, hln⟩ := List.any_eq_true.mp h2c
            exact ⟨l, hl, by rw [← evalNAELit_not]; exact hln⟩
          have hcount_le_q : (sc : ℚ) ≤ (m : ℚ) - 1 := by
            have hq : (sc : ℚ) + 1 ≤ (m : ℚ) := by exact_mod_cast hcount_lt
            linarith
          rw [hcost_eq]
          have hdiv_le : (16 * (sc : ℚ)) / (v : ℚ) ≤ (16 * (m : ℚ)) / (v : ℚ) - 16 / (v : ℚ) := by
            rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hv_pos.le
          linarith
        · have hlow := nonsplit_var_cost_lower hsyn hm1 h1 h2 hdisj hunion hsplit_all
          dsimp only at hlow
          have hpos_div : 0 ≤ (16 * (m : ℚ)) / (v : ℚ) := by positivity
          have h16_le : 16 / (v : ℚ) ≤ 16 := by
            rw [div_le_iff₀ hv_pos]
            have : (1 : ℚ) ≤ (v : ℚ) := by exact_mod_cast (show 1 ≤ v by dsimp [V, v]; omega)
            linarith
          linarith
  · have hnot_syn : ¬IsExactThreeDistinctCNF φ := fun h ↦ hsyn_b ((tokExact3Check_iff φ).mpr h)
    rw [show fromNAEEUThreeSAT φ = noInstance by simp [fromNAEEUThreeSAT, hsyn_b],
      show gapOf φ = 2 by simp [gapOf, hsyn_b]]
    refine ⟨rfl, by decide, by norm_num, fun h ↦ (hnot_syn h.1).elim, fun _ P hP ↦ ?_⟩
    exact (by norm_num : (2 : ℚ) + 2 = 4).trans_le (noInstance_gap P hP)

theorem fromNAEEUThreeSAT_mem_iff (φ : NAECNF ℕ) :
    fromNAEEUThreeSAT φ ∈ TwoMeans ↔ φ ∈ NAEEUThreeSAT := by
  obtain ⟨hk2, _, hgap_pos, hyes, hno⟩ := fromNAEEUThreeSAT_gap φ
  refine ⟨fun hmem ↦ ?_, hyes⟩; by_contra hnot
  obtain ⟨_, P, hPcard, hcost⟩ := hmem; rw [hk2] at hPcard
  linarith [hno hnot P hPcard]

theorem fromNAEEUThreeSAT_mem_EuclideanKMeans_iff (φ : NAECNF ℕ) :
    fromNAEEUThreeSAT φ ∈ EuclideanKMeans ↔ φ ∈ NAEEUThreeSAT := by
  obtain ⟨hk2, _, _, _, _⟩ := fromNAEEUThreeSAT_gap φ
  exact (show fromNAEEUThreeSAT φ ∈ TwoMeans ↔ fromNAEEUThreeSAT φ ∈ EuclideanKMeans by
    simp [mem_twoMeans_iff, hk2]).symm.trans (fromNAEEUThreeSAT_mem_iff φ)

end TwoMeans

private lemma polyTimeReducible_positiveNAEEUThreeSAT_NAEEUThreeSAT :
    PolyTimeManyOneReducible encNAECNF encNAECNF positiveNAEEUThreeSAT NAEEUThreeSAT := by
  let f : NAECNF ℕ → NAECNF ℕ := fun φ ↦ if positiveCNFCheck φ then φ else [[]]
  have hf : ComputableInPolyTime encNAECNF encNAECNF f :=
    (ComputableInPolyTime.ite ((poly_naeCNFToks.comp poly_tokPosCheck).of_eq fun φ ↦
      tokPosCheck_eq φ) (computableInPolyTime_id encNAECNF)
      (computableInPolyTime_const encNAECNF encNAECNF [[]])).of_eq fun _ ↦ rfl
  refine polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun φ ↦ ?_⟩
  dsimp only [f]
  by_cases hp : positiveCNFCheck φ = true
  · simp only [hp, ↓reduceIte]; exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hp, h3⟩⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact iff_of_false (fun ⟨_, h2, _⟩ ↦ hp h2) (fun ⟨_, σ, hσ⟩ ↦ by simp [evalNAECNF] at hσ)

/-- `NAEEUThreeSAT` reduces to `TwoMeans` in polynomial time. -/
theorem polyTimeReducible_NAEEUThreeSAT_TwoMeans :
    PolyTimeManyOneReducible encNAECNF encEuclideanKMeans NAEEUThreeSAT TwoMeans :=
  polyTimeManyOneReducible_iff.mpr
    ⟨TwoMeans.fromNAEEUThreeSAT, TwoMeans.computableInPolyTime_fromNAEEUThreeSAT,
      fun φ ↦ (TwoMeans.fromNAEEUThreeSAT_mem_iff φ).symm⟩

/-- `NAEEUThreeSAT` reduces to `EuclideanKMeans` in polynomial time. -/
theorem polyTimeReducible_NAEEUThreeSAT_EuclideanKMeans :
    PolyTimeManyOneReducible encNAECNF encEuclideanKMeans NAEEUThreeSAT EuclideanKMeans :=
  polyTimeManyOneReducible_iff.mpr
    ⟨TwoMeans.fromNAEEUThreeSAT, TwoMeans.computableInPolyTime_fromNAEEUThreeSAT,
      fun φ ↦ (TwoMeans.fromNAEEUThreeSAT_mem_EuclideanKMeans_iff φ).symm⟩

/-- **Euclidean `2`-Means is `NP`-hard.** -/
theorem TwoMeans_npHard : IsNPHard encEuclideanKMeans TwoMeans :=
  IsNPHard.of_threeSAT_reducible ((polyTimeManyOneReducible_threeSAT_positiveNAEEUThreeSAT.trans
    polyTimeReducible_positiveNAEEUThreeSAT_NAEEUThreeSAT).trans
      polyTimeReducible_NAEEUThreeSAT_TwoMeans)

/-- **Euclidean `2`-Means is `NP`-complete.** -/
theorem TwoMeans_npComplete : IsNPComplete encEuclideanKMeans TwoMeans :=
  isNPComplete_iff.mpr ⟨TwoMeans.mem_NP, TwoMeans_npHard⟩

/-- **Euclidean `k`-Means is `NP`-hard** (already for fixed `k = 2`). -/
theorem EuclideanKMeans_npHard : IsNPHard encEuclideanKMeans EuclideanKMeans :=
  IsNPHard.of_threeSAT_reducible ((polyTimeManyOneReducible_threeSAT_positiveNAEEUThreeSAT.trans
    polyTimeReducible_positiveNAEEUThreeSAT_NAEEUThreeSAT).trans
      polyTimeReducible_NAEEUThreeSAT_EuclideanKMeans)

/-- **Euclidean `k`-Means is `NP`-complete.** -/
theorem EuclideanKMeans_npComplete : IsNPComplete encEuclideanKMeans EuclideanKMeans :=
  isNPComplete_iff.mpr ⟨EuclideanKMeans.mem_NP, EuclideanKMeans_npHard⟩

end PaperLib.Computability.Complexity
