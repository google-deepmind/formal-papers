/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.SourceCoding.IntervalBinning.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Monotonic PMF Interval Binning and Convergence Bound

Greedy and paired-singleton contiguous interval partitions for monotonic probability mass functions
`p : PMF (Fin T)` on finite alphabets, together with non-asymptotic
$\mathcal{O}((\log_2 T) / (k - 1))$ base-$2$ binned bit-cost redundancy bounds and a uniform
sharpness witness on $\mathrm{Fin}\,9$. All results are proved under standard Lean axioms.

## Main results

- `PaperLib.InformationTheory.exists_intervalPartition_weight_le`: pure-threshold greedy partition
  into at most $k \ge 2$ bins whose nontrivial bins each have weight at most $2 / (k - 1)$.
- `PaperLib.InformationTheory.exists_intervalPartition_paired`: paired-singleton greedy partition
  into at most $k \ge 2$ bins whose nontrivial bins either have weight at most $3 / (2(k - 1))$ or
  are $2$-element intervals with point masses in $(3 / (4(k - 1)),\, 3 / (2(k - 1))]$.
- `PaperLib.InformationTheory.exists_intervalPartition_monotonic_bound`,
  `PaperLib.InformationTheory.exists_intervalPartition_monotonic_bound_of_pos`: base-$2$ binned
  bit-cost redundancy bound $\hat{H}_2(B, p) - H_2(p) \le \frac{3 \log_2 T}{k - 1} \cdot
  \frac{T}{T - 1}$ for monotonic distributions using at most $k \ge 2$ bins.
- `PaperLib.InformationTheory.exists_fin_nine_uniform_no_small_nontrivial_bin`: sharpness witness on
  $\mathrm{Fin}\,9$ with $k = 8$ showing every partition has a nontrivial bin of weight at least
  $2 / 9 > 3 / (2(8 - 1))$.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Chapter 5, `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.
* T. C. Hu and A. C. Tucker, *Optimal Computer Search Trees and Variable-Length Alphabetical
  Codes* (1971), *SIAM Journal on Applied Mathematics*, `doi:10.1137/0121057`.
* Martin Loncaric, Niels Jeppesen, Ben Zinberg, *Pcodec: Better Compression for Numerical
  Sequences*, arXiv:2502.06112 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory (pmfEntropyBase pmfEntropyBase_def)

namespace PaperLib.InformationTheory

/-! ### Order-reversal helpers and extended weight functions -/

section Reversal

private lemma map_rev_apply {T : ℕ} (p : PMF (Fin T)) (x : Fin T) :
    p.map Fin.rev x = p (Fin.rev x) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Fin.rev x)]
  · simp [Fin.rev_rev]
  · intro y _ hy; exact ite_eq_right fun h ↦ hy (by rw [h, Fin.rev_rev])
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma pmfEntropyBase_map_finRev {T : ℕ} (D : ℕ) (p : PMF (Fin T)) :
    pmfEntropyBase D (p.map Fin.rev) = pmfEntropyBase D p := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, Finset.sum_congr rfl fun x _ ↦
    by rw [map_rev_apply]]
  congr 1; exact Equiv.sum_comp (Fin.revPerm : Fin T ≃ Fin T) (fun y ↦ Real.negMulLog (p y).toReal)

private lemma monotone_map_finRev_of_antitone {T : ℕ} {p : PMF (Fin T)}
    (hp : Antitone (fun x ↦ (p x).toReal)) :
    Monotone (fun x ↦ ((p.map Fin.rev) x).toReal) := fun x y hxy ↦ by
  change ((p.map Fin.rev) x).toReal ≤ ((p.map Fin.rev) y).toReal
  rw [map_rev_apply, map_rev_apply]; refine hp ?_
  change (Fin.rev y).val ≤ (Fin.rev x).val; rw [Fin.val_rev, Fin.val_rev]
  have : x.val ≤ y.val := hxy; omega

private lemma reverse_binSet_toReal {T : ℕ} (B : IntervalPartition T) (p : PMF (Fin T))
    (i : Fin B.numBins) :
    ∀ x ∈ B.reverse.binSet i,
      ∃ y ∈ B.binSet (Fin.rev i), (p x).toReal = ((p.map Fin.rev) y).toReal := by
  intro x hx; rw [B.reverse_binSet, Finset.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [Function.Embedding.coeFn_mk, map_rev_apply]⟩

private def wOfPMF {T : ℕ} (p : PMF (Fin T)) (x : ℕ) : ℝ :=
  if hx : x < T then (p ⟨x, hx⟩).toReal else 0

private lemma wOfPMF_of_lt {T : ℕ} (p : PMF (Fin T)) {x : ℕ} (hx : x < T) :
    wOfPMF p x = (p ⟨x, hx⟩).toReal := dite_eq_left hx

private lemma wOfPMF_nonneg {T : ℕ} (p : PMF (Fin T)) (x : ℕ) : 0 ≤ wOfPMF p x := by
  dsimp [wOfPMF]; split_ifs <;> simp [ENNReal.toReal_nonneg]

private lemma wOfPMF_mono {T : ℕ} {p : PMF (Fin T)}
    (hp : Monotone (fun x ↦ (p x).toReal)) {x y : ℕ} (hxy : x ≤ y) (hy : y < T) :
    wOfPMF p x ≤ wOfPMF p y := by
  rw [wOfPMF_of_lt p (lt_of_le_of_lt hxy hy), wOfPMF_of_lt p hy]; exact hp (Fin.mk_le_mk.mpr hxy)

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ∑ i : Fin n, f i = ∑ i ∈ Finset.range n, (if hi : i < n then f ⟨i, hi⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < n then f ⟨i, hi⟩ else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left i.isLt]

end Reversal

/-! ### Contiguous interval lists and greedy partitioning -/

section GreedyConstruction

private structure ContigList (a b : ℕ) (L : List (ℕ × ℕ)) : Prop where
  le_end : a ≤ b
  empty_iff : L = [] ↔ a = b
  pair_le : ∀ p ∈ L, p.1 ≤ p.2
  head_eq : ∀ h : 0 < L.length, L[0].1 = a
  last_eq : ∀ h : 0 < L.length, L[L.length - 1].2 = b - 1
  adj : ∀ (i : ℕ) (hi : i + 1 < L.length), L[i + 1].1 = L[i].2 + 1

private lemma ContigList.getElem_second_mono {a b : ℕ} {L : List (ℕ × ℕ)} (h : ContigList a b L) :
    ∀ (k i : ℕ) (hik : i + k < L.length), L[i].2 ≤ L[i + k].2
  | 0, _, _ => le_rfl
  | k + 1, i, hik => by
      have hik1 : i + k + 1 < L.length := by omega
      have h1 : L[i].2 ≤ L[i + k].2 := h.getElem_second_mono k i (by omega)
      have h2 : (L[i + k + 1]'hik1).1 = L[i + k].2 + 1 := h.adj (i + k) hik1
      have h3 : (L[i + k + 1]'hik1).1 ≤ (L[i + k + 1]'hik1).2 :=
        h.pair_le (L[i + k + 1]'hik1) (List.getElem_mem hik1)
      have hcongr : L[i + (k + 1)] = L[i + k + 1]'hik1 := rfl
      rw [hcongr]; omega

private lemma ContigList.pair_lt {a b : ℕ} {L : List (ℕ × ℕ)} (h : ContigList a b L) :
    ∀ p ∈ L, p.2 < b := by
  intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hpos : 0 < L.length := Nat.zero_lt_of_lt hi
  have hab : a < b := lt_of_le_of_ne h.le_end fun e ↦
    List.ne_nil_of_length_pos hpos (h.empty_iff.mpr e)
  have hle : L[i].2 ≤ L[i + (L.length - 1 - i)].2 :=
    h.getElem_second_mono (L.length - 1 - i) i (by omega)
  have hcongr : L[i + (L.length - 1 - i)] = L[L.length - 1] := by congr 1; omega
  rw [hcongr, h.last_eq hpos] at hle; omega

private def ContigList.toIntervalPartition {T : ℕ} {L : List (ℕ × ℕ)}
    (h : ContigList 0 T L) : IntervalPartition T where
  numBins := L.length
  lower i := L[i.val].1
  upper i := L[i.val].2
  lower_le_upper i := h.pair_le L[i.val] (List.getElem_mem i.isLt)
  empty_iff := by rw [List.length_eq_zero_iff, h.empty_iff]; exact eq_comm
  lower_zero := h.head_eq
  upper_last := h.last_eq
  succ_lower := h.adj

private lemma toIntervalPartition_length {T : ℕ} {L : List (ℕ × ℕ)} (h : ContigList 0 T L)
    (i : Fin (h.toIntervalPartition).numBins) {a b : ℕ} (hab : L[i.val] = (a, b)) :
    (h.toIntervalPartition).length i = b - a + 1 := by
  rw [(h.toIntervalPartition).length_def]; change L[i.val].2 - L[i.val].1 + 1 = b - a + 1; rw [hab]

private lemma toIntervalPartition_isTrivial_iff {T : ℕ} {L : List (ℕ × ℕ)}
    (h : ContigList 0 T L) (i : Fin (h.toIntervalPartition).numBins) {a b : ℕ}
    (hab : L[i.val] = (a, b)) :
    (h.toIntervalPartition).IsTrivial i ↔ a = b := by
  rw [(h.toIntervalPartition).isTrivial_iff_lower_eq_upper]
  change L[i.val].1 = L[i.val].2 ↔ a = b; rw [hab]

private lemma toIntervalPartition_weight {T : ℕ} {L : List (ℕ × ℕ)} (h : ContigList 0 T L)
    (p : PMF (Fin T)) (i : Fin (h.toIntervalPartition).numBins) :
    (h.toIntervalPartition).weight p i = ∑ x ∈ Finset.Icc L[i.val].1 L[i.val].2, wOfPMF p x := by
  let B := h.toIntervalPartition; rw [B.weight_def]
  have hlt : L[i.val].2 < T := B.upper_lt i; have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) hlt
  refine Finset.sum_nbij' (fun x : Fin T ↦ x.val)
    (fun n ↦ if hn : n < T then ⟨n, hn⟩ else ⟨0, hT⟩)
    (fun x hx ↦ Finset.mem_Icc.mpr ((B.mem_binSet_iff i x).mp hx))
    (fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; rw [dite_eq_left (lt_of_le_of_lt hn.2 hlt), B.mem_binSet_iff]
      exact hn)
    (fun _ _ ↦ by simp) (fun n hn ↦ by rw [Finset.mem_Icc] at hn; simp [lt_of_le_of_lt hn.2 hlt])
    (fun x hx ↦ by rw [B.mem_binSet_iff] at hx; rw [wOfPMF_of_lt p (lt_of_le_of_lt hx.2 hlt)])

private lemma toIntervalPartition_forall_binSet {T : ℕ} {L : List (ℕ × ℕ)}
    (h : ContigList 0 T L) (p : PMF (Fin T))
    (i : Fin (h.toIntervalPartition).numBins) {a b : ℕ} (hab : L[i.val] = (a, b))
    (P : ℝ → Prop) :
    (∀ x ∈ (h.toIntervalPartition).binSet i, P (p x).toReal) ↔
      ∀ y ∈ Finset.Icc a b, P (wOfPMF p y) := by
  let B := h.toIntervalPartition; have hlt : L[i.val].2 < T := B.upper_lt i
  constructor
  · intro hbin y hy; rw [Finset.mem_Icc] at hy
    have hy' : y ∈ Finset.Icc L[i.val].1 L[i.val].2 := by rw [hab]; exact Finset.mem_Icc.mpr hy
    have hyT : y < T := lt_of_le_of_lt (Finset.mem_Icc.mp hy').2 hlt
    rw [wOfPMF_of_lt p hyT]
    exact hbin ⟨y, hyT⟩ ((B.mem_binSet_iff i _).mpr (Finset.mem_Icc.mp hy'))
  · intro hicc x hx; rw [B.mem_binSet_iff] at hx
    rw [← wOfPMF_of_lt p (lt_of_le_of_lt hx.2 hlt)]
    have hx' : x.val ∈ Finset.Icc L[i.val].1 L[i.val].2 := Finset.mem_Icc.mpr hx
    rw [hab] at hx'; exact hicc x.val hx'

private lemma ContigList.append {a b c : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (h₁ : ContigList a b L₁) (h₂ : ContigList b c L₂) : ContigList a c (L₁ ++ L₂) where
  le_end := le_trans h₁.le_end h₂.le_end
  empty_iff := by
    rw [List.append_eq_nil_iff, h₁.empty_iff, h₂.empty_iff]
    have := h₁.le_end; have := h₂.le_end; omega
  pair_le := fun p hp ↦ (List.mem_append.mp hp).elim (h₁.pair_le p) (h₂.pair_le p)
  head_eq := by
    intro hpos
    by_cases h1 : L₁ = []
    · have hab := h₁.empty_iff.mp h1; subst h1
      simp only [List.nil_append] at hpos ⊢; exact (h₂.head_eq hpos).trans hab.symm
    · have h1pos := List.length_pos_of_ne_nil h1
      rw [List.getElem_append_left h1pos]; exact h₁.head_eq h1pos
  last_eq := by
    intro hpos
    by_cases h2 : L₂ = []
    · have hbc := h₂.empty_iff.mp h2; subst h2
      simp only [List.append_nil] at hpos ⊢; exact (h₁.last_eq hpos).trans (by rw [hbc])
    · have h2pos := List.length_pos_of_ne_nil h2
      have hlen : L₁.length + (L₂.length - 1) < (L₁ ++ L₂).length := by
        rw [List.length_append]; omega
      have hidx : (L₁ ++ L₂)[(L₁ ++ L₂).length - 1] = L₂[L₂.length - 1] := by
        rw [show (L₁ ++ L₂)[(L₁ ++ L₂).length - 1] =
            (L₁ ++ L₂)[L₁.length + (L₂.length - 1)]'hlen by
          congr 1; simp only [List.length_append]; omega,
          List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      rw [hidx, h₂.last_eq h2pos]
  adj := by
    intro i hi; rw [List.length_append] at hi
    by_cases hi1 : i + 1 < L₁.length
    · rw [List.getElem_append_left hi1, List.getElem_append_left (Nat.lt_of_succ_lt hi1)]
      exact h₁.adj i hi1
    · by_cases heq : i + 1 = L₁.length
      · have h1pos : 0 < L₁.length := by omega
        have h2pos : 0 < L₂.length := by omega
        have hab : a < b := lt_of_le_of_ne h₁.le_end fun e ↦
          List.ne_nil_of_length_pos h1pos (h₁.empty_iff.mpr e)
        have hidx1 : (L₁ ++ L₂)[i + 1] = L₂[0] := by
          rw [List.getElem_append_right (by omega)]; congr 1; omega
        have hidx2 : (L₁ ++ L₂)[i] = L₁[L₁.length - 1] := by
          rw [List.getElem_append_left (by omega)]; congr 1; omega
        rw [hidx1, hidx2, h₂.head_eq h2pos, h₁.last_eq h1pos]; omega
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          show L₂[i + 1 - L₁.length] = L₂[(i - L₁.length) + 1] by congr 1; omega]
        exact h₂.adj (i - L₁.length) (by omega)

private lemma contigList_singleton {a b : ℕ} (hab : a ≤ b) : ContigList a (b + 1) [(a, b)] where
  le_end := by omega
  empty_iff := by simp; omega
  pair_le := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hab
  head_eq := by intro _; rfl
  last_eq := by intro _; simp
  adj := by intro i hi; simp at hi

private lemma contigList_affine (a step len : ℕ) (hstep : 1 ≤ step) :
    ContigList a (a + step * len)
      ((List.range len).map (fun j ↦ (a + step * j, a + step * j + (step - 1)))) where
  le_end := Nat.le_add_right a (step * len)
  empty_iff := by
    rw [List.map_eq_nil_iff, List.range_eq_nil]; constructor <;> intro h <;> nlinarith
  pair_le := by intro p hp; rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; omega
  head_eq := by
    intro hpos; simp only [List.length_map, List.length_range] at hpos
    simp [List.getElem_map, List.getElem_range]
  last_eq := by
    intro hpos; simp only [List.length_map, List.length_range] at hpos ⊢
    rw [List.getElem_map, List.getElem_range, show len = (len - 1) + 1 by omega,
      mul_add_one, Nat.add_sub_cancel]
    omega
  adj := by
    intro i hi; simp only [List.length_map, List.length_range] at hi
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range, mul_add_one]
    omega

private lemma ContigList.reverse_interval {N : ℕ} {L : List (ℕ × ℕ)} (h : ContigList 0 N L) :
    ContigList 0 N (L.reverse.map (fun ab ↦ (N - 1 - ab.2, N - 1 - ab.1))) where
  le_end := h.le_end
  empty_iff := by rw [List.map_eq_nil_iff, List.reverse_eq_nil_iff, h.empty_iff]
  pair_le := by
    intro p hp; rcases List.mem_map.mp hp with ⟨ab, hab, rfl⟩
    have hab' := List.mem_reverse.mp hab
    have := h.pair_le ab hab'; have := h.pair_lt ab hab'; omega
  head_eq := by
    intro hpos; simp only [List.length_map, List.length_reverse] at hpos
    rw [List.getElem_map, List.getElem_reverse]; simp only [Nat.sub_zero]; rw [h.last_eq hpos]
    have hN : 0 < N := lt_of_le_of_ne h.le_end fun e ↦
      List.ne_nil_of_length_pos hpos (h.empty_iff.mpr e)
    omega
  last_eq := by
    intro hpos; simp only [List.length_map, List.length_reverse] at hpos ⊢
    rw [List.getElem_map, List.getElem_reverse]
    change N - 1 - L[L.length - 1 - (L.length - 1)].1 = N - 1
    rw [show L[L.length - 1 - (L.length - 1)] = L[0] by congr 1; omega,
      h.head_eq hpos, Nat.sub_zero]
  adj := by
    intro i hi; simp only [List.length_map, List.length_reverse] at hi
    rw [List.getElem_map, List.getElem_map, List.getElem_reverse, List.getElem_reverse]
    let j : ℕ := L.length - 1 - (i + 1); have hj : j + 1 < L.length := by omega
    change N - 1 - L[j].2 = (N - 1 - L[L.length - 1 - i].1) + 1
    rw [show L[L.length - 1 - i] = L[j + 1] by congr 1; omega, h.adj j hj]
    have hlt := h.pair_lt L[j + 1] (List.getElem_mem hj)
    have hle := h.pair_le L[j + 1] (List.getElem_mem hj)
    rw [h.adj j hj] at hle; omega

private def greedyEnd (w : ℕ → ℝ) (τ : ℝ) (N a : ℕ) (ha : a < N) (hwa : w a ≤ τ) : ℕ :=
  ((Finset.Ico a N).filter (fun b ↦ ∑ x ∈ Finset.Icc a b, w x ≤ τ)).max'
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ha⟩, by simpa using hwa⟩⟩

private lemma greedyEnd_mem (w : ℕ → ℝ) (τ : ℝ) (N a : ℕ) (ha : a < N) (hwa : w a ≤ τ) :
    a ≤ greedyEnd w τ N a ha hwa ∧ greedyEnd w τ N a ha hwa < N :=
  Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

private lemma greedyEnd_sum_le (w : ℕ → ℝ) (τ : ℝ) (N a : ℕ) (ha : a < N) (hwa : w a ≤ τ) :
    ∑ x ∈ Finset.Icc a (greedyEnd w τ N a ha hwa), w x ≤ τ := by
  let S := (Finset.Ico a N).filter (fun b ↦ ∑ x ∈ Finset.Icc a b, w x ≤ τ)
  have hne : S.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ha⟩, by simpa using hwa⟩⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2

private lemma greedyEnd_stop (w : ℕ → ℝ) (τ : ℝ) (N a : ℕ) (ha : a < N) (hwa : w a ≤ τ)
    (hb : greedyEnd w τ N a ha hwa + 1 < N) :
    τ < (∑ x ∈ Finset.Icc a (greedyEnd w τ N a ha hwa), w x) +
      w (greedyEnd w τ N a ha hwa + 1) := by
  set b := greedyEnd w τ N a ha hwa; have hab := (greedyEnd_mem w τ N a ha hwa).1
  have hnot : b + 1 ∉ (Finset.Ico a N).filter (fun y ↦ ∑ x ∈ Finset.Icc a y, w x ≤ τ) :=
    fun hmem ↦ by have hle := Finset.le_max' _ (b + 1) hmem; change b + 1 ≤ b at hle; omega
  rw [Finset.mem_filter, Finset.mem_Ico, not_and] at hnot
  have hgt : τ < ∑ x ∈ Finset.Icc a (b + 1), w x := lt_of_not_ge (hnot ⟨by omega, hb⟩)
  rwa [Finset.sum_Icc_succ_top (by omega)] at hgt

private def greedyList (w : ℕ → ℝ) (τ : ℝ) (N : ℕ) (hw : ∀ x < N, w x ≤ τ) (a : ℕ) :
    List (ℕ × ℕ) :=
  if ha : a < N then
    let b := greedyEnd w τ N a ha (hw a ha)
    (a, b) :: greedyList w τ N hw (b + 1)
  else []
termination_by N - a
decreasing_by have := (greedyEnd_mem w τ N a ha (hw a ha)).1; omega

private lemma contigList_greedyList (w : ℕ → ℝ) (τ : ℝ) (N : ℕ) (hw : ∀ x < N, w x ≤ τ)
    (a : ℕ) (ha : a ≤ N) : ContigList a N (greedyList w τ N hw a) := by
  fun_induction greedyList w τ N hw a with
  | case1 a ha_lt b ih =>
      have hm := greedyEnd_mem w τ N a ha_lt (hw a ha_lt)
      exact (contigList_singleton hm.1).append (ih (by omega))
  | case2 a ha_lt =>
      have heq : a = N := by omega
      subst heq
      exact ⟨le_rfl, by simp, by simp, by simp, by simp, by simp⟩

private lemma greedyList_sum_le (w : ℕ → ℝ) (τ : ℝ) (N : ℕ) (hw : ∀ x < N, w x ≤ τ) (a : ℕ) :
    ∀ p ∈ greedyList w τ N hw a, ∑ x ∈ Finset.Icc p.1 p.2, w x ≤ τ := by
  fun_induction greedyList w τ N hw a with
  | case1 a ha_lt b ih =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · exact greedyEnd_sum_le w τ N a ha_lt (hw a ha_lt)
      · exact ih p hp
  | case2 _a _ha_lt => simp

private lemma greedyList_stop (w : ℕ → ℝ) (τ : ℝ) (N : ℕ) (hw : ∀ x < N, w x ≤ τ) (a : ℕ) :
    ∀ (i : ℕ) (hi : i + 1 < (greedyList w τ N hw a).length),
      τ < (∑ x ∈ Finset.Icc (greedyList w τ N hw a)[i].1 (greedyList w τ N hw a)[i].2, w x) +
        w ((greedyList w τ N hw a)[i].2 + 1) := by
  fun_induction greedyList w τ N hw a with
  | case1 a ha_lt b ih =>
      intro i hi
      have hdef : greedyList w τ N hw a = (a, b) :: greedyList w τ N hw (b + 1) := by
        rw [greedyList, dite_eq_left ha_lt]
      simp_rw [hdef] at hi ⊢
      cases i with
      | zero =>
          simp only [List.length_cons, List.getElem_cons_zero] at hi ⊢
          have hne : greedyList w τ N hw (b + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hb_lt : b + 1 < N := by
            by_contra hge; exact hne (by rw [greedyList]; exact dite_eq_right hge)
          exact greedyEnd_stop w τ N a ha_lt (hw a ha_lt) hb_lt
      | succ j =>
          simp only [List.length_cons, List.getElem_cons_succ] at hi ⊢
          exact ih j (by omega)
  | case2 a ha_lt =>
      intro i hi
      have hemp : greedyList w τ N hw a = [] := by rw [greedyList]; exact dite_eq_right ha_lt
      simp_rw [hemp, List.length_nil] at hi; omega

private lemma sum_Icc_rev (w : ℕ → ℝ) {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    ∑ x ∈ Finset.Icc (n - 1 - b) (n - 1 - a), w x =
      ∑ y ∈ Finset.Icc a b, (if y < n then w (n - 1 - y) else 0) :=
  Finset.sum_nbij' (fun x ↦ n - 1 - x) (fun y ↦ n - 1 - y)
    (fun _ hx ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hx; omega))
    (fun _ hy ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hy; omega))
    (fun _ hx ↦ by rw [Finset.mem_Icc] at hx; omega)
    (fun _ hy ↦ by rw [Finset.mem_Icc] at hy; omega)
    (fun x hx ↦ by
      rw [Finset.mem_Icc] at hx
      rw [ite_eq_left (by omega : n - 1 - x < n), show n - 1 - (n - 1 - x) = x by omega])

private def revGreedyList (w : ℕ → ℝ) (τ : ℝ) (N : ℕ) (hw : ∀ x < N, w x ≤ τ) :
    List (ℕ × ℕ) :=
  let wRev : ℕ → ℝ := fun x ↦ if x < N then w (N - 1 - x) else 0
  have hwRev : ∀ x < N, wRev x ≤ τ := fun x hx ↦ by
    dsimp [wRev]; rw [ite_eq_left hx]; exact hw (N - 1 - x) (by omega)
  (greedyList wRev τ N hwRev 0).reverse.map (fun ab ↦ (N - 1 - ab.2, N - 1 - ab.1))

private lemma revGreedyList_contig (w : ℕ → ℝ) (τ : ℝ) (N : ℕ) (hw : ∀ x < N, w x ≤ τ) :
    ContigList 0 N (revGreedyList w τ N hw) :=
  (contigList_greedyList _ τ N _ 0 (Nat.zero_le N)).reverse_interval

private lemma revGreedyList_sum_le (w : ℕ → ℝ) (τ : ℝ) (N : ℕ) (hw : ∀ x < N, w x ≤ τ) :
    ∀ p ∈ revGreedyList w τ N hw, ∑ x ∈ Finset.Icc p.1 p.2, w x ≤ τ := by
  dsimp [revGreedyList]; intro ab hab; rcases List.mem_map.mp hab with ⟨cd, hcd, rfl⟩
  have hLrev := contigList_greedyList (fun x ↦ if x < N then w (N - 1 - x) else 0)
    τ N (fun x hx ↦ by rw [ite_eq_left hx]; exact hw (N - 1 - x) (by omega)) 0 (Nat.zero_le N)
  have hcd' := List.mem_reverse.mp hcd
  rw [sum_Icc_rev w (hLrev.pair_le cd hcd') (hLrev.pair_lt cd hcd')]
  exact greedyList_sum_le _ τ N _ 0 cd hcd'

private lemma revGreedyList_stop (w : ℕ → ℝ) (τ : ℝ) (N : ℕ) (hw : ∀ x < N, w x ≤ τ) :
    ∀ (i : ℕ), 0 < i → ∀ (hi : i < (revGreedyList w τ N hw).length),
      0 < (revGreedyList w τ N hw)[i].1 ∧ (revGreedyList w τ N hw)[i].2 < N ∧
      τ < (∑ x ∈ Finset.Icc (revGreedyList w τ N hw)[i].1 (revGreedyList w τ N hw)[i].2, w x) +
        w ((revGreedyList w τ N hw)[i].1 - 1) := by
  intro i hi0 hi
  have hLrev := contigList_greedyList (fun x ↦ if x < N then w (N - 1 - x) else 0)
    τ N (fun x hx ↦ by rw [ite_eq_left hx]; exact hw (N - 1 - x) (by omega)) 0 (Nat.zero_le N)
  set L_rev := greedyList (fun x ↦ if x < N then w (N - 1 - x) else 0)
    τ N (fun x hx ↦ by rw [ite_eq_left hx]; exact hw (N - 1 - x) (by omega)) 0
  have hlen_eq : (revGreedyList w τ N hw).length = L_rev.length := by simp [revGreedyList, L_rev]
  let j : ℕ := L_rev.length - 1 - i; have hj_succ : j + 1 < L_rev.length := by omega
  have hj : j < L_rev.length := Nat.lt_of_succ_lt hj_succ
  have hLS_eq : (revGreedyList w τ N hw)[i] = (N - 1 - L_rev[j].2, N - 1 - L_rev[j].1) := by
    simp only [revGreedyList, L_rev, List.getElem_map, List.getElem_reverse]; rfl
  have hstop := greedyList_stop _ τ N _ 0 j hj_succ
  have hnext_lt := hLrev.pair_lt _ (List.getElem_mem hj_succ)
  have hnext_le := hLrev.pair_le _ (List.getElem_mem hj_succ)
  have hadj := hLrev.adj j hj_succ
  have hb1_lt : L_rev[j].2 + 1 < N := by omega
  have hcur_le := hLrev.pair_le _ (List.getElem_mem hj)
  have hsum_eq :
      ∑ y ∈ Finset.Icc L_rev[j].1 L_rev[j].2, (if y < N then w (N - 1 - y) else 0) =
        ∑ x ∈ Finset.Icc (revGreedyList w τ N hw)[i].1 (revGreedyList w τ N hw)[i].2, w x := by
    rw [hLS_eq, sum_Icc_rev w hcur_le (by omega)]
  have hwRev_next : (if L_rev[j].2 + 1 < N then w (N - 1 - (L_rev[j].2 + 1)) else 0) =
      w ((revGreedyList w τ N hw)[i].1 - 1) := by rw [hLS_eq, ite_eq_left hb1_lt]; congr 1
  rw [hsum_eq, hwRev_next] at hstop
  refine ⟨?_, ?_, hstop⟩ <;> · rw [hLS_eq]; omega

private lemma revGreedyList_ge_two {w : ℕ → ℝ} {τ : ℝ} {N : ℕ} (hτ : 0 < τ)
    (hw_mono : ∀ x y, x ≤ y → y < N → w x ≤ w y) (hw : ∀ x < N, w x ≤ τ)
    (i : ℕ) (hi0 : 0 < i) (hi : i < (revGreedyList w τ N hw).length)
    (hlt_ab : (revGreedyList w τ N hw)[i].1 < (revGreedyList w τ N hw)[i].2) :
    (2 / 3 : ℝ) * τ <
      ∑ x ∈ Finset.Icc (revGreedyList w τ N hw)[i].1 (revGreedyList w τ N hw)[i].2, w x := by
  obtain ⟨ha_pos, hb_lt, hstop⟩ := revGreedyList_stop w τ N hw i hi0 hi
  set a := (revGreedyList w τ N hw)[i].1; set b := (revGreedyList w τ N hw)[i].2
  set t : ℕ := b - a + 1; have ht2 : 2 ≤ t := by omega
  have hcard : (Finset.Icc a b).card = t := by rw [Nat.card_Icc]; omega
  have hsum_ge : (t : ℝ) * w (a - 1) ≤ ∑ x ∈ Finset.Icc a b, w x :=
    (by rw [Finset.sum_const, hcard, nsmul_eq_mul] :
      (t : ℝ) * w (a - 1) = ∑ _x ∈ Finset.Icc a b, w (a - 1)).symm ▸
      Finset.sum_le_sum fun x hx ↦ hw_mono (a - 1) x
        (by rw [Finset.mem_Icc] at hx; omega) (by rw [Finset.mem_Icc] at hx; omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht_real : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hmul_le : (t : ℝ) * ((∑ x ∈ Finset.Icc a b, w x) + w (a - 1)) ≤
      ((t : ℝ) + 1) * ∑ x ∈ Finset.Icc a b, w x := by linarith
  have hlt_mul := lt_of_lt_of_le (mul_lt_mul_of_pos_left hstop (by positivity)) hmul_le
  have h23_le : (2 / 3 : ℝ) ≤ (t : ℝ) / ((t : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) ht_pos]; linarith
  have h2 : ((t : ℝ) / ((t : ℝ) + 1)) * τ < ∑ x ∈ Finset.Icc a b, w x := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ ht_pos]; linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h23_le hτ.le) h2

private lemma numBins_le_of_erase {m k : ℕ} (hk : 2 ≤ k) (f : Fin m → ℝ)
    (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : ∑ i, f i = 1) (z0 : Fin m)
    (hf_gt : ∀ i, i ≠ z0 → 1 / ((k : ℝ) - 1) < f i) : m ≤ k := by
  by_cases hm1 : m ≤ 1
  · omega
  · have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    let S_rem : Finset (Fin m) := Finset.univ.erase z0
    have hcard : S_rem.card = m - 1 := by simp [S_rem]
    have hS_ne : S_rem.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_erase : ((m - 1 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1)) < ∑ i ∈ S_rem, f i := by
      have hlt := Finset.sum_lt_sum_of_nonempty hS_ne fun i hi ↦ hf_gt i (Finset.ne_of_mem_erase hi)
      rwa [Finset.sum_const, hcard, nsmul_eq_mul] at hlt
    have hsum_le : ∑ i ∈ S_rem, f i ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hf_nn).trans_eq hf_sum
    have hmul_lt : ((m - 1 : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have := mul_lt_mul_of_pos_right (lt_of_lt_of_le hsum_erase hsum_le) hk1_pos
      rwa [mul_assoc, one_div_mul_cancel hk1_pos.ne', mul_one, one_mul] at this
    have hm_lt : m - 1 < k - 1 := by exact_mod_cast hmul_lt
    omega

end GreedyConstruction

/-! ### Threshold prefix cut-points and pure-threshold greedy partition -/

section PureThresholdPartition

private def prefixCount (w : ℕ → ℝ) (T : ℕ) (c : ℝ) : ℕ :=
  ((Finset.range T).filter (fun x ↦ w x ≤ c)).card

private lemma prefixCount_le (w : ℕ → ℝ) (T : ℕ) (c : ℝ) : prefixCount w T c ≤ T :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range T)

private lemma lt_prefixCount_spec {w : ℕ → ℝ} {T : ℕ}
    (hw : ∀ x y, x ≤ y → y < T → w x ≤ w y) (c : ℝ) :
    ∀ x < prefixCount w T c, w x ≤ c := by
  intro x hx; by_contra hnot
  have hsub : (Finset.range T).filter (fun y ↦ w y ≤ c) ⊆ Finset.range x := by
    intro y hy; rw [Finset.mem_filter, Finset.mem_range] at hy; rw [Finset.mem_range]
    by_contra hyx; exact hnot ((hw x y (by omega) hy.1).trans hy.2)
  have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
  change prefixCount w T c ≤ x at hcard; omega

private lemma prefixCount_le_spec {w : ℕ → ℝ} {T : ℕ}
    (hw : ∀ x y, x ≤ y → y < T → w x ≤ w y) (c : ℝ) :
    ∀ x, prefixCount w T c ≤ x → x < T → c < w x := by
  intro x hx hxT; by_contra hnot; push Not at hnot
  have hsub : Finset.range (x + 1) ⊆ (Finset.range T).filter (fun y ↦ w y ≤ c) := by
    intro y hy; rw [Finset.mem_range] at hy; rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (hw y x (by omega) hxT).trans hnot⟩
  have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
  change x + 1 ≤ prefixCount w T c at hcard; omega

private lemma prefixCount_mono (w : ℕ → ℝ) (T : ℕ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    prefixCount w T c₁ ≤ prefixCount w T c₂ :=
  Finset.card_le_card fun _ hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hc⟩

private lemma exists_intervalPartition_weight_le_mono {T k : ℕ} (hk : 2 ≤ k) (p : PMF (Fin T))
    (hp : Monotone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      ∀ i : Fin B.numBins, B.IsTrivial i ∨ B.weight p i ≤ 2 / ((k : ℝ) - 1) := by
  by_cases hTk : T ≤ k
  · exact ⟨IntervalPartition.discrete T, by simpa using hTk,
      fun i ↦ Or.inl (IntervalPartition.isTrivial_discrete T i)⟩
  · have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    set τ₁ : ℝ := 1 / ((k : ℝ) - 1); set τ₂ : ℝ := 2 / ((k : ℝ) - 1)
    have hτ₁₂ : τ₁ ≤ τ₂ := div_le_div_of_nonneg_right (by norm_num) hk1_pos.le
    let w := wOfPMF p
    have hw_mono : ∀ x y, x ≤ y → y < T → w x ≤ w y := fun _ _ hxy hy ↦ wOfPMF_mono hp hxy hy
    set N : ℕ := prefixCount w T τ₁; have hNT : N ≤ T := prefixCount_le w T τ₁
    have hlt_N : ∀ x < N, w x ≤ τ₂ := fun x hx ↦ (lt_prefixCount_spec hw_mono τ₁ x hx).trans hτ₁₂
    have hge_N : ∀ x, N ≤ x → x < T → τ₁ < w x := prefixCount_le_spec hw_mono τ₁
    let L_S := greedyList w τ₂ N hlt_N 0
    let L_A := (List.range (T - N)).map (fun j ↦ (N + j, N + j))
    let L := L_S ++ L_A
    have hLS : ContigList 0 N L_S := contigList_greedyList w τ₂ N hlt_N 0 (Nat.zero_le N)
    have hLA : ContigList N T L_A := by
      have h := contigList_affine N 1 (T - N) le_rfl
      simp only [one_mul, Nat.add_sub_cancel' hNT, Nat.sub_self, add_zero] at h; exact h
    have hL : ContigList 0 T L := hLS.append hLA
    let B := hL.toIntervalPartition
    have hperBin : ∀ i : Fin B.numBins, B.IsTrivial i ∨ B.weight p i ≤ τ₂ := by
      intro i
      rcases List.mem_append.mp (List.getElem_mem i.isLt) with hmemS | hmemA
      · exact Or.inr ((toIntervalPartition_weight hL p i).symm ▸
          greedyList_sum_le w τ₂ N hlt_N 0 _ hmemS)
      · rcases List.mem_map.mp hmemA with ⟨j, _, hj⟩
        exact Or.inl ((toIntervalPartition_isTrivial_iff hL i hj.symm).mpr rfl)
    refine ⟨B, ?_, hperBin⟩
    change L.length ≤ k; set m := L.length
    have hm_pos : 0 < m := by
      change 0 < (L_S ++ L_A).length; rw [List.length_append]
      by_contra h0
      have := hLS.empty_iff.mp (List.length_eq_zero_iff.mp (by omega))
      have := hLA.empty_iff.mp (List.length_eq_zero_iff.mp (by omega)); omega
    let wBin : (ℕ × ℕ) → ℝ := fun ab ↦ ∑ x ∈ Finset.Icc ab.1 ab.2, w x
    have hsum_all : ∑ i : Fin m, wBin L[i.val] = 1 :=
      (Finset.sum_congr rfl fun i _ ↦ (toIntervalPartition_weight hL p i).symm).trans
        (B.sum_weight p)
    let z0 : Fin m := if hN0 : N = 0 then ⟨0, hm_pos⟩ else ⟨L_S.length - 1, by
      change L_S.length - 1 < (L_S ++ L_A).length; rw [List.length_append]
      by_contra hle; exact hN0 (hLS.empty_iff.mp (List.length_eq_zero_iff.mp (by omega))).symm⟩
    refine numBins_le_of_erase hk (fun i : Fin m ↦ wBin L[i.val])
      (fun i ↦ Finset.sum_nonneg fun x _ ↦ wOfPMF_nonneg p x) hsum_all z0 fun i hi_ne ↦ ?_
    by_cases hiS : i.val < L_S.length
    · have hN_ne : N ≠ 0 := fun hN0 ↦ by
        rw [hLS.empty_iff.mpr hN0.symm, List.length_nil] at hiS; omega
      have hz0_val : z0.val = L_S.length - 1 := by dsimp [z0]; rw [dite_eq_right hN_ne]
      have hi_succ : i.val + 1 < L_S.length := by
        have : i.val ≠ z0.val := fun e ↦ hi_ne (Fin.ext e); omega
      dsimp [wBin, L]; rw [List.getElem_append_left hiS]
      have hstop := greedyList_stop w τ₂ N hlt_N 0 i.val hi_succ
      have hb_lt : L_S[i.val].2 + 1 < N := by
        have := hLS.pair_lt _ (List.getElem_mem hi_succ)
        have := hLS.adj i.val hi_succ; have := hLS.pair_le _ (List.getElem_mem hi_succ); omega
      have hw_next := lt_prefixCount_spec hw_mono τ₁ (L_S[i.val].2 + 1) hb_lt
      have hτ_eq : τ₂ - τ₁ = τ₁ := by dsimp [τ₁, τ₂]; ring
      linarith
    · have hiA : i.val - L_S.length < L_A.length := by
        have : i.val < (L_S ++ L_A).length := i.isLt; rw [List.length_append] at this; omega
      dsimp [wBin, L]; rw [List.getElem_append_right (by omega)]
      simp only [L_A, List.length_map, List.length_range] at hiA ⊢
      rw [List.getElem_map, List.getElem_range, Finset.Icc_self, Finset.sum_singleton]
      exact hge_N (N + (i.val - L_S.length)) (by omega) (by omega)

/-- For any integer $k \ge 2$ and any monotonic (nondecreasing or nonincreasing) probability mass
function `p : PMF (Fin T)`, there exists a contiguous interval partition `B` of `Fin T` with
`B.numBins ≤ k` such that every nontrivial bin `i` has weight `B.weight p i ≤ 2 / ((k : ℝ) - 1)`. -/
theorem exists_intervalPartition_weight_le {T k : ℕ} (hk : 2 ≤ k) (p : PMF (Fin T))
    (hmono : Monotone (fun x ↦ (p x).toReal) ∨ Antitone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      ∀ i : Fin B.numBins, B.IsTrivial i ∨ B.weight p i ≤ 2 / ((k : ℝ) - 1) := by
  rcases hmono with hp | hp
  · exact exists_intervalPartition_weight_le_mono hk p hp
  · obtain ⟨B, hnum, hbins⟩ :=
      exists_intervalPartition_weight_le_mono hk (p.map Fin.rev)
        (monotone_map_finRev_of_antitone hp)
    refine ⟨B.reverse, by simpa using hnum, fun i ↦ ?_⟩
    rcases hbins (Fin.rev i) with htriv | hwt
    · exact Or.inl ((B.reverse.isTrivial_iff i).mpr
        (by rw [B.reverse_length, ← B.isTrivial_iff]; exact htriv))
    · exact Or.inr (by rw [B.weight_reverse]; exact hwt)

end PureThresholdPartition

/-! ### Paired-singleton greedy partition for monotonic PMFs -/

section PairedPartition

private lemma paired_list_length_le {k nS₀ nS : ℕ} (hk : 2 ≤ k) (hnS_bound : nS ≤ nS₀ + 1)
    (w : ℕ → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (L_S L_MA : List (ℕ × ℕ)) (hLS : ContigList 0 nS L_S)
    (m : ℕ) (hm_eq : (L_S ++ L_MA).length = m) (hm_pos : 0 < m)
    (hsum_all : ∑ i : Fin m,
      ∑ x ∈ Finset.Icc (L_S ++ L_MA)[i.val].1 (L_S ++ L_MA)[i.val].2, w x = 1)
    (hS_half : ∀ x < nS₀, w x ≤ (3 / (2 * ((k : ℝ) - 1))) / 2)
    (hS_stop : ∀ (i : ℕ), 0 < i → ∀ (hiS : i < L_S.length),
      0 < L_S[i].1 ∧ L_S[i].2 < nS ∧
      3 / (2 * ((k : ℝ) - 1)) <
        (∑ x ∈ Finset.Icc L_S[i].1 L_S[i].2, w x) + w (L_S[i].1 - 1))
    (hS_ge_two : ∀ (i : ℕ), 0 < i → ∀ (hiS : i < L_S.length),
      L_S[i].1 < L_S[i].2 →
      (2 / 3 : ℝ) * (3 / (2 * ((k : ℝ) - 1))) < ∑ x ∈ Finset.Icc L_S[i].1 L_S[i].2, w x)
    (hMA_gt : ∀ (j : ℕ) (hj : j < L_MA.length),
      3 / (2 * ((k : ℝ) - 1)) < ∑ x ∈ Finset.Icc L_MA[j].1 L_MA[j].2, w x) :
    m ≤ k := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set τ : ℝ := 3 / (2 * ((k : ℝ) - 1)); set τ₁ : ℝ := 1 / ((k : ℝ) - 1)
  have hτ₁_pos : 0 < τ₁ := div_pos zero_lt_one hk1_pos
  have hτ_div_3 : (2 / 3 : ℝ) * τ = τ₁ := by dsimp [τ₁, τ]; field_simp [hk1_pos.ne']
  have hτ₁_lt_τ : τ₁ < τ := by
    have : 0 < τ := div_pos (by norm_num) (by positivity)
    linarith
  have hm_len : m = L_S.length + L_MA.length := by rw [← hm_eq, List.length_append]
  let L := L_S ++ L_MA; let wBin : (ℕ × ℕ) → ℝ := fun ab ↦ ∑ x ∈ Finset.Icc ab.1 ab.2, w x
  have hwBin_nn : ∀ ab, 0 ≤ wBin ab := fun ab ↦ Finset.sum_nonneg fun x _ ↦ hw_nn x
  have hMA_gt' : ∀ i : Fin m, L_S.length ≤ i.val → τ < wBin L[i.val] := fun i hiS ↦ by
    have hj : i.val - L_S.length < L_MA.length := by have := i.isLt; omega
    rw [show L[i.val] = L_MA[i.val - L_S.length] from List.getElem_append_right hiS]
    exact hMA_gt (i.val - L_S.length) hj
  have hS_singleton_lt : ∀ (i : ℕ), 0 < i → ∀ (hiS : i < L_S.length),
      L_S[i].1 = L_S[i].2 → L_S[i].1 < nS₀ → False := by
    intro i hi0 hiS heq_ab ha_lt
    obtain ⟨_, _, hstop⟩ := hS_stop i hi0 hiS
    have h1 := hS_half L_S[i].1 ha_lt; have h2 := hS_half (L_S[i].1 - 1) (by omega)
    rw [← heq_ab, Finset.Icc_self, Finset.sum_singleton] at hstop; linarith
  by_cases hex_triv : ∃ (i : ℕ) (_hi0 : 0 < i) (hiS : i < L_S.length), L_S[i].1 = L_S[i].2
  · rcases hex_triv with ⟨i, hi0, hiS, heq_ab⟩
    obtain ⟨_, hb_lt, hstop⟩ := hS_stop i hi0 hiS
    have hi_last : i = L_S.length - 1 := by
      by_contra hne; have hi1 : i + 1 < L_S.length := by omega
      have hadj := hLS.adj i hi1; have hle := hLS.pair_le L_S[i + 1] (List.getElem_mem hi1)
      have hnext_lt := hLS.pair_lt L_S[i + 1] (List.getElem_mem hi1)
      exact hS_singleton_lt i hi0 hiS heq_ab (by omega)
    have hLS2 : 2 ≤ L_S.length := by omega
    let idx1 : Fin m := ⟨L_S.length - 2, by omega⟩; let idx2 : Fin m := ⟨L_S.length - 1, by omega⟩
    have hidx12 : idx1 ≠ idx2 := fun h ↦ by
      have := congrArg Fin.val h; change L_S.length - 2 = L_S.length - 1 at this; omega
    have hlast : L_S.length - 1 < L_S.length := by omega
    have hprev : L_S.length - 2 < L_S.length := by omega
    have hadj_prev : L_S[L_S.length - 1].1 = L_S[L_S.length - 2].2 + 1 := by
      have hadj := hLS.adj (L_S.length - 2) (by omega)
      rwa [show L_S[L_S.length - 2 + 1] = L_S[L_S.length - 1] by congr 1; omega] at hadj
    have hpair_gt : τ < wBin L[idx1.val] + wBin L[idx2.val] := by
      dsimp [L]; rw [List.getElem_append_left hprev, List.getElem_append_left hlast]
      have hmem_prev : L_S[L_S.length - 1].1 - 1 ∈
          Finset.Icc L_S[L_S.length - 2].1 L_S[L_S.length - 2].2 := by
        rw [Finset.mem_Icc]
        have := hLS.pair_le L_S[L_S.length - 2] (List.getElem_mem hprev); omega
      have hle_prev_sum := Finset.single_le_sum (fun x _ ↦ hw_nn x) hmem_prev
      have hidx_i : L_S[L_S.length - 1] = L_S[i] := by congr 1; omega
      rw [hidx_i] at hle_prev_sum ⊢; dsimp [wBin] at hle_prev_sum ⊢; linarith
    let S_rem : Finset (Fin m) := Finset.univ.filter
      (fun j : Fin m ↦ j.val ≠ 0 ∧ j.val ≠ L_S.length - 2 ∧ j.val ≠ L_S.length - 1)
    have hS_gt : ∀ j ∈ S_rem, τ₁ < wBin L[j.val] := by
      intro j hj; rw [Finset.mem_filter] at hj; rcases hj.2 with ⟨hj0, hj1, hj2⟩
      by_cases hjS : j.val < L_S.length
      · rw [show L[j.val] = L_S[j.val] from List.getElem_append_left hjS]
        have hle_ab := hLS.pair_le L_S[j.val] (List.getElem_mem hjS)
        have hlt_ab : L_S[j.val].1 < L_S[j.val].2 := by
          by_contra hnot; have heq_j : L_S[j.val].1 = L_S[j.val].2 := by omega
          have hj1_lt : j.val + 1 < L_S.length := by omega
          have hadj := hLS.adj j.val hj1_lt
          have hle := hLS.pair_le L_S[j.val + 1] (List.getElem_mem hj1_lt)
          have hmono := hLS.getElem_second_mono (L_S.length - 1 - (j.val + 1)) (j.val +
              1) (by omega)
          rw [show L_S[j.val + 1 + (L_S.length - 1 - (j.val + 1))] = L_S[L_S.length - 1] by
            congr 1; omega] at hmono
          have hlast_lt := hLS.pair_lt L_S[L_S.length - 1] (List.getElem_mem hlast)
          exact hS_singleton_lt j.val (by omega) hjS heq_j (by omega)
        have h23 := hS_ge_two j.val (by omega) hjS hlt_ab
        change τ₁ < wBin L_S[j.val]; rw [← hτ_div_3]; exact h23
      · exact lt_trans hτ₁_lt_τ (hMA_gt' j (by omega))
    have hcard_ge : (m : ℝ) - 3 ≤ (S_rem.card : ℝ) := by
      let z0 : Fin m := ⟨0, hm_pos⟩
      have hsub : (Finset.univ : Finset (Fin m)) ⊆ insert z0 (insert idx1 (insert idx2 S_rem)) := by
        intro j _; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, z0, idx1, idx2, S_rem]; omega
      have hcard := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1))
      rw [Finset.card_fin] at hcard
      have hm_real : (m : ℝ) ≤ (S_rem.card : ℝ) + 3 := by exact_mod_cast hcard
      linarith
    have hidx1_not : idx1 ∉ S_rem := by simp [S_rem, idx1]
    have hidx2_not : idx2 ∉ S_rem := by simp [S_rem, idx2]
    have hsum_sub : wBin L[idx1.val] + wBin L[idx2.val] + ∑ j ∈ S_rem, wBin L[j.val] ≤ 1 := by
      rw [add_assoc]
      rw [← Finset.sum_insert (f := fun j : Fin m ↦ wBin L[j.val]) hidx2_not,
        ← Finset.sum_insert (f := fun j : Fin m ↦ wBin L[j.val]) (by simp [hidx12, hidx1_not])]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ hwBin_nn L[j.val]).trans_eq hsum_all
    have hsum_S_ge : ((m : ℝ) - 3) * τ₁ ≤ ∑ j ∈ S_rem, wBin L[j.val] :=
      (mul_le_mul_of_nonneg_right hcard_ge hτ₁_pos.le).trans
        ((by rw [Finset.sum_const, nsmul_eq_mul] :
          (S_rem.card : ℝ) * τ₁ = ∑ _j ∈ S_rem, τ₁).symm ▸
          Finset.sum_le_sum fun j hj ↦ (hS_gt j hj).le)
    have hmul_lt := mul_lt_mul_of_pos_right (by linarith : τ + ((m : ℝ) - 3) * τ₁ < 1)
      (by positivity : 0 < 2 * ((k : ℝ) - 1))
    have hsimp : (τ + ((m : ℝ) - 3) * τ₁) * (2 * ((k : ℝ) - 1)) = 3 + 2 * ((m : ℝ) - 3) := by
      dsimp [τ, τ₁]; field_simp [hk1_pos.ne']
    rw [hsimp, one_mul] at hmul_lt
    have hm_real : 2 * (m : ℝ) < 2 * (k : ℝ) + 1 := by linarith
    have hm_nat : 2 * m < 2 * k + 1 := by exact_mod_cast hm_real
    omega
  · push Not at hex_triv; let z0 : Fin m := ⟨0, hm_pos⟩
    refine numBins_le_of_erase hk (fun j : Fin m ↦ wBin L[j.val])
      (fun j ↦ hwBin_nn L[j.val]) hsum_all z0 fun j hj ↦ ?_
    have hj0 : 0 < j.val := by have : j.val ≠ 0 := fun e ↦ hj (Fin.ext e); omega
    by_cases hjS : j.val < L_S.length
    · rw [show L[j.val] = L_S[j.val] from List.getElem_append_left hjS]
      have hle_ab := hLS.pair_le L_S[j.val] (List.getElem_mem hjS)
      have hne_ab := hex_triv j.val hj0 hjS
      have h23 := hS_ge_two j.val hj0 hjS (by omega)
      change τ₁ < wBin L_S[j.val]; rw [← hτ_div_3]; exact h23
    · exact lt_trans hτ₁_lt_τ (hMA_gt' j (by omega))

private lemma exists_intervalPartition_paired_mono {T k : ℕ} (hk : 2 ≤ k) (p : PMF (Fin T))
    (hp : Monotone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      ∀ i : Fin B.numBins,
        let τ : ℝ := 3 / (2 * ((k : ℝ) - 1))
        (B.weight p i ≤ τ ∧ (p ⟨B.upper i, B.upper_lt i⟩).toReal ≤ τ) ∨
        (B.length i = 2 ∧ ∀ x ∈ B.binSet i, τ / 2 < (p x).toReal ∧ (p x).toReal ≤ τ) ∨
        (B.IsTrivial i ∧ τ < (p ⟨B.upper i, B.upper_lt i⟩).toReal) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set τ : ℝ := 3 / (2 * ((k : ℝ) - 1))
  have hτ_pos : 0 < τ := div_pos (by norm_num) (by positivity)
  by_cases hTk : T ≤ k
  · refine ⟨IntervalPartition.discrete T, by simpa using hTk, fun i ↦ ?_⟩
    let xi : Fin T := ⟨i.val, by simpa using i.isLt⟩
    have hwt : (IntervalPartition.discrete T).weight p i = (p xi).toReal := by
      rw [(IntervalPartition.discrete T).weight_def, IntervalPartition.discrete_binSet,
        Finset.sum_singleton]
    have hpt : (p ⟨(IntervalPartition.discrete T).upper i,
        (IntervalPartition.discrete T).upper_lt i⟩).toReal = (p xi).toReal := by congr 1
    rcases le_or_gt (p xi).toReal τ with hle | hgt
    · exact Or.inl ⟨hwt ▸ hle, hpt ▸ hle⟩
    · exact Or.inr (Or.inr ⟨IntervalPartition.isTrivial_discrete T i, hpt ▸ hgt⟩)
  · let w := wOfPMF p
    have hw_mono : ∀ x y, x ≤ y → y < T → w x ≤ w y := fun _ _ hxy hy ↦ wOfPMF_mono hp hxy hy
    set nS₀ : ℕ := prefixCount w T (τ / 2); set nSM : ℕ := prefixCount w T τ
    have hnS₀_le : nS₀ ≤ nSM := prefixCount_mono w T (by linarith)
    have hnSM_le : nSM ≤ T := prefixCount_le w T τ
    set q : ℕ := (nSM - nS₀) / 2; set r : ℕ := (nSM - nS₀) % 2
    have _hqr : nSM - nS₀ = 2 * q + r := (Nat.div_add_mod (nSM - nS₀) 2).symm
    have _hr_lt : r < 2 := Nat.mod_lt _ (by norm_num)
    set nS : ℕ := nS₀ + r; have hnS_add : nS + 2 * q = nSM := by omega
    have hnS_le : nS ≤ nSM := by omega
    have hnS_le_T : nS ≤ T := le_trans hnS_le hnSM_le
    have hw_nS : ∀ x < nS, w x ≤ τ := fun x hx ↦ lt_prefixCount_spec hw_mono τ x (by omega)
    let L_S := revGreedyList w τ nS hw_nS
    let L_M := (List.range q).map (fun j ↦ (nS + 2 * j, nS + 2 * j + 1))
    let L_A := (List.range (T - nSM)).map (fun j ↦ (nSM + j, nSM + j))
    let L := L_S ++ (L_M ++ L_A)
    have hLS : ContigList 0 nS L_S := revGreedyList_contig w τ nS hw_nS
    have hLM : ContigList nS nSM L_M := by
      have h := contigList_affine nS 2 q (by norm_num); rwa [hnS_add] at h
    have hLA : ContigList nSM T L_A := by
      have h := contigList_affine nSM 1 (T - nSM) le_rfl
      simp only [one_mul, Nat.add_sub_cancel' hnSM_le, Nat.sub_self, add_zero] at h; exact h
    have hL : ContigList 0 T L := hLS.append (hLM.append hLA)
    let B := hL.toIntervalPartition
    have hperBin : ∀ i : Fin B.numBins,
        (B.weight p i ≤ τ ∧ (p ⟨B.upper i, B.upper_lt i⟩).toReal ≤ τ) ∨
        (B.length i = 2 ∧ ∀ x ∈ B.binSet i, τ / 2 < (p x).toReal ∧ (p x).toReal ≤ τ) ∨
        (B.IsTrivial i ∧ τ < (p ⟨B.upper i, B.upper_lt i⟩).toReal) := by
      intro i
      rcases List.mem_append.mp (List.getElem_mem i.isLt) with hmemS | hmemMA
      · refine Or.inl ⟨?_, ?_⟩
        · rw [toIntervalPartition_weight hL p i]; exact revGreedyList_sum_le w τ nS hw_nS _ hmemS
        · have hlt_nS := hLS.pair_lt _ hmemS
          rw [← wOfPMF_of_lt p (B.upper_lt i)]
          exact lt_prefixCount_spec hw_mono τ L[i.val].2 (by omega)
      · rcases List.mem_append.mp hmemMA with hmemM | hmemA
        · rcases List.mem_map.mp hmemM with ⟨j, hj, hj_eq⟩; rw [List.mem_range] at hj
          refine Or.inr (Or.inl ⟨by rw [toIntervalPartition_length hL i hj_eq.symm]; omega, ?_⟩)
          rw [toIntervalPartition_forall_binSet hL p i hj_eq.symm (fun y ↦ τ / 2 < y ∧ y ≤ τ)]
          intro y hy; rw [Finset.mem_Icc] at hy
          exact ⟨prefixCount_le_spec hw_mono (τ / 2) y (by omega) (by omega),
            lt_prefixCount_spec hw_mono τ y (by omega)⟩
        · rcases List.mem_map.mp hmemA with ⟨j, hj, hj_eq⟩; rw [List.mem_range] at hj
          refine Or.inr (Or.inr ⟨(toIntervalPartition_isTrivial_iff hL i hj_eq.symm).mpr rfl, ?_⟩)
          rw [← wOfPMF_of_lt p (B.upper_lt i)]
          change τ < wOfPMF p L[i.val].2
          rw [show L[i.val].2 = nSM + j from congrArg Prod.snd hj_eq.symm]
          exact prefixCount_le_spec hw_mono τ (nSM + j) (by omega) (by omega)
    refine ⟨B, ?_, hperBin⟩
    change L.length ≤ k
    have hm_pos : 0 < L.length := by
      simp only [L, List.length_append]
      by_contra h0
      have := hLS.empty_iff.mp (List.length_eq_zero_iff.mp (by omega))
      have := hLM.empty_iff.mp (List.length_eq_zero_iff.mp (by omega))
      have := hLA.empty_iff.mp (List.length_eq_zero_iff.mp (by omega)); omega
    have hsum_all : ∑ i : Fin L.length, ∑ x ∈ Finset.Icc L[i.val].1 L[i.val].2, w x = 1 :=
      (Finset.sum_congr rfl fun i _ ↦ (toIntervalPartition_weight hL p i).symm).trans
        (B.sum_weight p)
    have hMA_gt : ∀ (j : ℕ) (hj : j < (L_M ++ L_A).length),
        τ < ∑ x ∈ Finset.Icc (L_M ++ L_A)[j].1 (L_M ++ L_A)[j].2, w x := by
      intro j hj
      by_cases hjM : j < L_M.length
      · rw [List.getElem_append_left hjM]
        simp only [L_M, List.length_map, List.length_range] at hjM ⊢
        rw [List.getElem_map, List.getElem_range]
        have hIcc : Finset.Icc (nS + 2 * j) (nS + 2 * j + 1) =
            {nS + 2 * j, nS + 2 * j + 1} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hIcc, Finset.sum_pair (by omega)]
        have ha1 := prefixCount_le_spec hw_mono (τ / 2) (nS + 2 * j) (by omega) (by omega)
        have ha2 := prefixCount_le_spec hw_mono (τ / 2) (nS + 2 * j + 1) (by omega) (by omega)
        linarith
      · have hjA : j - L_M.length < L_A.length := by rw [List.length_append] at hj; omega
        rw [List.getElem_append_right (by omega)]
        simp only [L_A, List.length_map, List.length_range] at hjA ⊢
        rw [List.getElem_map, List.getElem_range, Finset.Icc_self, Finset.sum_singleton]
        exact prefixCount_le_spec hw_mono τ (nSM + (j - L_M.length)) (by omega) (by omega)
    exact paired_list_length_le hk (by omega : nS ≤ nS₀ + 1) w (wOfPMF_nonneg p)
      L_S (L_M ++ L_A) hLS L.length rfl hm_pos hsum_all
      (lt_prefixCount_spec hw_mono (τ / 2)) (revGreedyList_stop w τ nS hw_nS)
      (fun i hi0 hiS hlt ↦ revGreedyList_ge_two hτ_pos
        (fun x y hxy hy ↦ hw_mono x y hxy (by omega)) hw_nS i hi0 hiS hlt)
      hMA_gt

/-- For any integer $k \ge 2$ and any monotonic (nondecreasing or nonincreasing) probability mass
function `p : PMF (Fin T)`, there exists a contiguous interval partition `B` of `Fin T` with
`B.numBins ≤ k` such that every bin `i` is either trivial, has weight at most
`3 / (2 * ((k : ℝ) - 1))`, or is a $2$-element interval whose point masses lie in
`(3 / (4 * ((k : ℝ) - 1)),\, 3 / (2 * ((k : ℝ) - 1))]`. -/
theorem exists_intervalPartition_paired {T k : ℕ} (hk : 2 ≤ k) (p : PMF (Fin T))
    (hmono : Monotone (fun x ↦ (p x).toReal) ∨ Antitone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      ∀ i : Fin B.numBins,
        B.IsTrivial i ∨
          B.weight p i ≤ 3 / (2 * ((k : ℝ) - 1)) ∨
          (B.length i = 2 ∧ ∀ x ∈ B.binSet i,
            3 / (4 * ((k : ℝ) - 1)) < (p x).toReal ∧ (p x).toReal ≤ 3 / (2 * ((k : ℝ) - 1))) := by
  have hdiv : (3 : ℝ) / (2 * ((k : ℝ) - 1)) / 2 = 3 / (4 * ((k : ℝ) - 1)) := by
    rw [div_div, show 2 * ((k : ℝ) - 1) * 2 = 4 * ((k : ℝ) - 1) by ring]
  rcases hmono with hp | hp
  · obtain ⟨B, hnum, hbins⟩ := exists_intervalPartition_paired_mono hk p hp
    refine ⟨B, hnum, fun i ↦ ?_⟩
    rcases hbins i with ⟨hwt, _⟩ | ⟨hlen, hband⟩ | ⟨htriv, _⟩
    · exact Or.inr (Or.inl hwt)
    · exact Or.inr (Or.inr ⟨hlen, fun x hx ↦ by rw [← hdiv]; exact hband x hx⟩)
    · exact Or.inl htriv
  · obtain ⟨B, hnum, hbins⟩ :=
      exists_intervalPartition_paired_mono hk (p.map Fin.rev) (monotone_map_finRev_of_antitone hp)
    refine ⟨B.reverse, by simpa using hnum, fun i ↦ ?_⟩
    rcases hbins (Fin.rev i) with ⟨hwt, _⟩ | ⟨hlen, hband⟩ | ⟨htriv, _⟩
    · exact Or.inr (Or.inl (by rw [B.weight_reverse]; exact hwt))
    · refine Or.inr (Or.inr ⟨by rw [B.reverse_length]; exact hlen, fun x hx ↦ ?_⟩)
      obtain ⟨y, hy, hpx⟩ := reverse_binSet_toReal B p i x hx; rw [hpx, ← hdiv]; exact hband y hy
    · exact Or.inl ((B.reverse.isTrivial_iff i).mpr
        (by rw [B.reverse_length, ← B.isTrivial_iff]; exact htriv))

end PairedPartition

/-! ### Entropy-gap convergence bound for monotonic PMFs -/

section MonotonicConvergence

private def binGap {T : ℕ} (B : IntervalPartition T) (p : PMF (Fin T))
    (i : Fin B.numBins) : ℝ :=
  B.weight p i * Real.log (B.length i) + Real.negMulLog (B.weight p i) -
    ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal

private lemma bitCostBase_sub_pmfEntropyBase_eq_sum_binGap {T : ℕ} (B : IntervalPartition T)
    (p : PMF (Fin T)) :
    (B.bitCostBase 2 p - pmfEntropyBase 2 p) * Real.log 2 = ∑ i : Fin B.numBins, binGap B p i := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [B.bitCostBase_def, ← B.sum_partialEntropyBase 2 p, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [B.binBitCostBase_def, B.partialEntropyBase_def, ← sub_div, Nat.cast_ofNat,
      div_mul_cancel₀ _ hlog2, binGap]

private lemma binGap_eq_zero_of_isTrivial {T : ℕ} (B : IntervalPartition T) (p : PMF (Fin T))
    {i : Fin B.numBins} (hi : B.IsTrivial i) : binGap B p i = 0 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have heq := B.binBitCostBase_eq_partialEntropyBase_of_isTrivial 2 p hi
  rw [B.binBitCostBase_def, B.partialEntropyBase_def, Nat.cast_ofNat, div_left_inj₀ hlog2] at heq
  rw [binGap, heq, sub_self]

private lemma binGap_eq_zero_of_weight_eq_zero {T : ℕ} (B : IntervalPartition T) (p : PMF (Fin T))
    {i : Fin B.numBins} (hw : B.weight p i = 0) : binGap B p i = 0 := by
  have hpx0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
    (B.weight_def p i ▸ hw)
  rw [binGap, hw, zero_mul, Real.negMulLog_zero, add_zero,
    Finset.sum_eq_zero fun x hx ↦ by simp [hpx0 x hx], sub_zero]

private lemma binGap_le_weight_mul_log {T : ℕ} (B : IntervalPartition T)
    (p : PMF (Fin T)) (i : Fin B.numBins) : binGap B p i ≤ B.weight p i * Real.log T := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right
    (B.binBitCostBase_sub_partialEntropyBase_le (by norm_num : 2 ≤ 2) p i) hlog2_pos.le
  rw [B.binBitCostBase_def, B.partialEntropyBase_def, ← sub_div, Nat.cast_ofNat,
    div_mul_cancel₀ _ hlog2_pos.ne', div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
  change binGap B p i ≤ B.weight p i * Real.log (B.length i) at hmul
  have hlen_le : B.length i ≤ T :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq B.sum_length
  exact hmul.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr (B.length_pos i)) (by exact_mod_cast hlen_le))
    (B.weight_nonneg p i))

private lemma paired_binGap_le {a b τ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ τ) :
    (a + b) * Real.log 2 + Real.negMulLog (a + b) - (Real.negMulLog a + Real.negMulLog b) ≤
      τ * (Real.log b - Real.log a) := by
  have h2 : (2 : ℝ) ≤ (a + b) / a := by rw [le_div_iff₀ ha]; linarith
  have hlog2 := Real.log_le_log (by norm_num) h2
  have hlog_div1 := Real.log_div (by linarith : a + b ≠ 0) ha.ne'
  have hid :
      (a + b) * Real.log 2 + Real.negMulLog (a + b) - (Real.negMulLog a + Real.negMulLog b) =
        b * (Real.log b - Real.log a) + (a + b) * (Real.log 2 - Real.log ((a + b) / a)) := by
    simp only [Real.negMulLog_def]; rw [hlog_div1]; ring
  have hterm1 := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Real.log_le_log ha hab))
  have hterm2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a + b) (sub_nonpos.mpr hlog2)
  linarith

private lemma paired_bin_binGap_le {T : ℕ} (B : IntervalPartition T) (p : PMF (Fin T))
    (hp : Monotone (fun x ↦ (p x).toReal)) {i : Fin B.numBins} {τ : ℝ} (hτ : 0 < τ)
    (hlen : B.length i = 2)
    (hband : ∀ x ∈ B.binSet i, τ / 2 < (p x).toReal ∧ (p x).toReal ≤ τ) :
    binGap B p i ≤
      τ * (Real.log (p ⟨B.upper i, B.upper_lt i⟩).toReal -
        Real.log (p ⟨B.lower i, B.lower_lt i⟩).toReal) := by
  let x₀ : Fin T := ⟨B.lower i, B.lower_lt i⟩; let x₁ : Fin T := ⟨B.upper i, B.upper_lt i⟩
  have hlu := B.lower_le_upper i
  have hup_eq : B.upper i = B.lower i + 1 := by have := B.length_def i; omega
  have hx01 : x₀ ≠ x₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₀, x₁] at this; omega
  have hbin : B.binSet i = {x₀, x₁} := by
    ext x
    simp only [B.mem_binSet_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, x₀, x₁]
    omega
  have hx0_pos : 0 < (p x₀).toReal :=
    lt_trans (by linarith) (hband x₀ (by rw [hbin]; exact Finset.mem_insert_self _ _)).1
  have hx01_le : (p x₀).toReal ≤ (p x₁).toReal := hp (Fin.mk_le_mk.mpr hlu)
  have hx1_le : (p x₁).toReal ≤ τ := (hband x₁ (by rw [hbin]; simp)).2
  rw [binGap, hlen, Nat.cast_ofNat, B.weight_def, hbin, Finset.sum_pair hx01,
    Finset.sum_pair hx01]
  exact paired_binGap_le hx0_pos hx01_le hx1_le

private lemma typeI_bin_binGap_le {T : ℕ} (B : IntervalPartition T) (p : PMF (Fin T))
    (hp : Monotone (fun x ↦ (p x).toReal)) {i : Fin B.numBins} {τ qPrev : ℝ}
    (hqPrev_pos : 0 < qPrev) (hqPrev_le : ∀ x ∈ B.binSet i, qPrev ≤ (p x).toReal)
    (hw_pos : 0 < B.weight p i) (hw_le : B.weight p i ≤ τ) :
    binGap B p i ≤
      τ * (Real.log (p ⟨B.upper i, B.upper_lt i⟩).toReal - Real.log qPrev) := by
  let x₁ : Fin T := ⟨B.upper i, B.upper_lt i⟩; set q := (p x₁).toReal
  have hx1_mem : x₁ ∈ B.binSet i := (B.mem_binSet_iff i x₁).mpr ⟨B.lower_le_upper i, le_rfl⟩
  have hqPrev_qi := hqPrev_le x₁ hx1_mem
  have hlen_mul_le : (B.length i : ℝ) * qPrev ≤ B.weight p i := by
    calc
      (B.length i : ℝ) * qPrev
        = ∑ _x ∈ B.binSet i, qPrev := by rw [Finset.sum_const, B.card_binSet, nsmul_eq_mul]
      _ ≤ ∑ x ∈ B.binSet i, (p x).toReal := Finset.sum_le_sum hqPrev_le
      _ = B.weight p i := (B.weight_def p i).symm
  have hlog_len : Real.log (B.length i) ≤ Real.log (B.weight p i) - Real.log qPrev := by
    rw [← Real.log_div hw_pos.ne' hqPrev_pos.ne']
    exact Real.log_le_log (Nat.cast_pos.mpr (B.length_pos i))
      ((le_div_iff₀ hqPrev_pos).mpr hlen_mul_le)
  have hent_ge : -B.weight p i * Real.log q ≤ ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal := by
    calc
      -B.weight p i * Real.log q
        = -(∑ x ∈ B.binSet i, (p x).toReal) * Real.log q := by rw [B.weight_def]
      _ = ∑ x ∈ B.binSet i, -(p x).toReal * Real.log q := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      _ ≤ ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rcases eq_or_ne (p x).toReal 0 with hpx0 | hpx_ne
          · simp [hpx0]
          · have hpx_pos : 0 < (p x).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx_ne)
            have hpx_le : (p x).toReal ≤ q :=
              hp (Fin.mk_le_mk.mpr ((B.mem_binSet_iff i x).mp hx).2)
            rw [Real.negMulLog_def]
            exact mul_le_mul_of_nonpos_left (Real.log_le_log hpx_pos hpx_le)
              (neg_nonpos.mpr hpx_pos.le)
  have hgap_le_w : binGap B p i ≤ B.weight p i * (Real.log q - Real.log qPrev) := by
    have hmul1 := mul_le_mul_of_nonneg_left hlog_len hw_pos.le
    rw [binGap, Real.negMulLog_def]; simp only [Real.negMulLog_def] at hent_ge; linarith
  exact hgap_le_w.trans (mul_le_mul_of_nonneg_right hw_le
    (sub_nonneg.mpr (Real.log_le_log hqPrev_pos hqPrev_qi)))

private lemma sum_Ico_sub_prev (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico (a + 1) (b + 1), (f i - f (i - 1)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih]; simp only [Nat.add_sub_cancel]; ring

private lemma subcase_two_b_bound {T : ℕ} (hT : 2 ≤ T) {u : ℝ}
    (hu1 : 1 / ((T : ℝ) - 1) ≤ u) (hu2 : u ≤ (T : ℝ) / ((T : ℝ) - 1)) :
    (u + 1) * Real.log T - Real.log u ≤ 2 * (((T : ℝ) / ((T : ℝ) - 1)) * Real.log T) := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hT_pos : (0 : ℝ) < T := by linarith
  set x : ℝ := ((T : ℝ) - 1) * u
  have hx1 : 1 ≤ x := by
    rw [← mul_one_div_cancel hT1_pos.ne']; exact mul_le_mul_of_nonneg_left hu1 hT1_pos.le
  have hxT : x ≤ T := by
    have h := mul_le_mul_of_nonneg_left hu2 hT1_pos.le
    rw [mul_div_cancel₀ _ hT1_pos.ne'] at h; exact h
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos zero_lt_one hT1_pos) hu1
  let α : ℝ := ((T : ℝ) - x) / ((T : ℝ) - 1); let β : ℝ := (x - 1) / ((T : ℝ) - 1)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hxT) hT1_pos.le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hx1) hT1_pos.le
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hT1_pos.ne']; ring
  have hconv : α * 1 + β * (T : ℝ) = x := by dsimp [α, β]; field_simp [hT1_pos.ne']; ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (by simp : (1 : ℝ) ∈ Set.Ioi 0)
    hT_pos hα hβ hαβ
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hconv] at hconc
  rw [Real.log_mul hT1_pos.ne' hu_pos.ne'] at hconc
  have hβ_eq : β = u - 1 / ((T : ℝ) - 1) := by dsimp [β, x]; field_simp [hT1_pos.ne']
  have hdiv_eq : 1 + 1 / ((T : ℝ) - 1) = (T : ℝ) / ((T : ℝ) - 1) := by
    field_simp [hT1_pos.ne']; ring
  have hmul_split : (u + 1) * Real.log T =
      β * Real.log T + ((T : ℝ) / ((T : ℝ) - 1)) * Real.log T := by
    rw [hβ_eq, ← add_mul]; congr 1; linarith
  have hlog_sub := Real.log_le_log hT1_pos (by linarith : (T : ℝ) - 1 ≤ T)
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlog_le : Real.log T ≤ ((T : ℝ) / ((T : ℝ) - 1)) * Real.log T :=
    le_mul_of_one_le_left hlogT ((one_le_div hT1_pos).mpr (by linarith))
  linarith

private lemma subcase_two_b_step {T : ℕ} (hT : 2 ≤ T) (B : IntervalPartition T)
    (p : PMF (Fin T)) (hp : Monotone (fun x ↦ (p x).toReal)) (q w g : ℕ → ℝ)
    (hq_def : ∀ (i : ℕ) (hi : i < B.numBins),
      q i = (p ⟨B.upper ⟨i, hi⟩, B.upper_lt ⟨i, hi⟩⟩).toReal)
    (hw_def : ∀ (i : ℕ) (hi : i < B.numBins), w i = B.weight p ⟨i, hi⟩)
    (hg_def : ∀ (i : ℕ) (hi : i < B.numBins), g i = binGap B p ⟨i, hi⟩)
    {τ : ℝ} (hτ_pos : 0 < τ) {r₀ s₀ r : ℕ} (hs₀_r₀ : r₀ ≤ s₀) (hs₀_r : s₀ < r)
    (hr_le : r ≤ B.numBins) (hqs_pos : 0 < q s₀)
    (hws_le : B.weight p ⟨s₀, lt_of_lt_of_le hs₀_r hr_le⟩ ≤ τ)
    (hw'_lt : ∑ i ∈ Finset.Ico r₀ s₀, w i < τ / ((T : ℝ) - 1))
    (hs₀_ge : τ / ((T : ℝ) - 1) ≤ ∑ i ∈ Finset.Ico r₀ (s₀ + 1), w i)
    (htele : ∑ i ∈ Finset.Ico (s₀ + 1) r, g i ≤ τ * (Real.log τ - Real.log (q s₀))) :
    ∑ i ∈ Finset.Ico r₀ r, g i ≤ 2 * τ * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) := by
  have hs₀_m : s₀ < B.numBins := lt_of_lt_of_le hs₀_r hr_le
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  set θ : ℝ := τ / ((T : ℝ) - 1); have hθ_pos : 0 < θ := div_pos hτ_pos hT1_pos
  set w_sh : ℝ := ∑ i ∈ Finset.Ico r₀ (s₀ + 1), w i
  have hw_sh_eq : w_sh = (∑ i ∈ Finset.Ico r₀ s₀, w i) + w s₀ := Finset.sum_Ico_succ_top hs₀_r₀ w
  have hws_le' : w s₀ ≤ τ := by rw [hw_def s₀ hs₀_m]; exact hws_le
  have hw_sh_lt : w_sh < θ + τ := by linarith
  have hsh_coarse : ∑ i ∈ Finset.Ico r₀ (s₀ + 1), g i ≤ w_sh * Real.log T := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : i < B.numBins := by rw [Finset.mem_Ico] at hi; omega
    rw [hg_def i him, hw_def i him]; exact binGap_le_weight_mul_log B p ⟨i, him⟩
  have hqs_eq := hq_def s₀ hs₀_m
  have hw_sh_le_Tq : w_sh ≤ (T : ℝ) * q s₀ := by
    let lenNat : ℕ → ℝ := fun i ↦ if hi : i < B.numBins then (B.length ⟨i, hi⟩ : ℝ) else 0
    have hterm : ∀ i ∈ Finset.Ico r₀ (s₀ + 1), w i ≤ lenNat i * q s₀ := by
      intro i hi; rw [Finset.mem_Ico] at hi; have him : i < B.numBins := by omega
      dsimp [lenNat]; rw [hw_def i him, dite_eq_left him, hqs_eq, B.weight_def]
      let bi : Fin B.numBins := ⟨i, him⟩; let bs : Fin B.numBins := ⟨s₀, hs₀_m⟩
      calc
        ∑ x ∈ B.binSet bi, (p x).toReal
          ≤ ∑ _x ∈ B.binSet bi, (p ⟨B.upper bs, B.upper_lt bs⟩).toReal :=
            Finset.sum_le_sum fun x hx ↦ hp (Fin.mk_le_mk.mpr (le_trans
              ((B.mem_binSet_iff bi x).mp hx).2
              (B.upper_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))))
        _ = (B.length bi : ℝ) * (p ⟨B.upper bs, B.upper_lt bs⟩).toReal := by
            rw [Finset.sum_const, B.card_binSet, nsmul_eq_mul]
    have hsum_len : ∑ i ∈ Finset.Ico r₀ (s₀ + 1), lenNat i ≤ T := by
      have hsub : Finset.Ico r₀ (s₀ + 1) ⊆ Finset.range B.numBins := fun i hi ↦ by
        rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      have hlen_nn : ∀ i, 0 ≤ lenNat i := fun i ↦ by dsimp [lenNat]; split_ifs <;> positivity
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hlen_nn i).trans_eq
        (by rw [← sum_fin_eq_sum_range B.numBins (fun i ↦ (B.length i : ℝ)),
          ← Nat.cast_sum, B.sum_length])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_len hqs_pos.le
  have hw_sh_pos : 0 < w_sh := lt_of_lt_of_le hθ_pos hs₀_ge
  have hlog_qs := Real.log_le_log (by positivity : 0 < w_sh / T)
    ((div_le_iff₀ (by positivity : (0 : ℝ) < T)).mpr (hw_sh_le_Tq.trans_eq (mul_comm _ _)))
  set u : ℝ := w_sh / τ; have hw_sh_tau : w_sh = τ * u := by dsimp [u]; field_simp [hτ_pos.ne']
  have hu1 : 1 / ((T : ℝ) - 1) ≤ u := by
    dsimp [u, θ] at hs₀_ge ⊢; rw [div_le_div_iff₀ hT1_pos hτ_pos]
    rw [div_le_iff₀ hT1_pos] at hs₀_ge; linarith
  have hu2 : u ≤ (T : ℝ) / ((T : ℝ) - 1) := by
    dsimp [u]; rw [div_le_iff₀ hτ_pos]
    have hsum_eq : (T : ℝ) / ((T : ℝ) - 1) * τ = θ + τ := by
      dsimp [θ]; field_simp [hT1_pos.ne']; ring
    linarith
  have hlog_diff : Real.log τ - Real.log (q s₀) ≤ Real.log T - Real.log u := by
    have hlog_div : Real.log (w_sh / T) = Real.log τ + Real.log u - Real.log T := by
      rw [hw_sh_tau, Real.log_div (mul_pos hτ_pos (by positivity)).ne' (by positivity),
        Real.log_mul hτ_pos.ne' (by positivity)]
    linarith
  have hsplit := (Finset.sum_Ico_consecutive g
    (by omega : r₀ ≤ s₀ + 1) (by omega : s₀ + 1 ≤ r)).symm
  have hbound_u : ∑ i ∈ Finset.Ico r₀ r, g i ≤ τ * ((u + 1) * Real.log T - Real.log u) := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hlog_diff hτ_pos.le
    have h2 : w_sh * Real.log T + τ * (Real.log T - Real.log u) =
        τ * ((u + 1) * Real.log T - Real.log u) := by rw [hw_sh_tau]; ring
    linarith
  have htau_comm : τ * (2 * ((T : ℝ) / ((T : ℝ) - 1) * Real.log T)) =
      2 * τ * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) := by ring
  exact (hbound_u.trans (mul_le_mul_of_nonneg_left
    (subcase_two_b_bound hT hu1 hu2) hτ_pos.le)).trans_eq htau_comm

private lemma zero_prefix_cut {T : ℕ} (B : IntervalPartition T) (p : PMF (Fin T))
    (hp : Monotone (fun x ↦ (p x).toReal)) (r : ℕ) (hr : r ≤ B.numBins) (q w : ℕ → ℝ)
    (hq_def : ∀ (i : ℕ) (hi : i < B.numBins),
      q i = (p ⟨B.upper ⟨i, hi⟩, B.upper_lt ⟨i, hi⟩⟩).toReal)
    (hw_def : ∀ (i : ℕ) (hi : i < B.numBins), w i = B.weight p ⟨i, hi⟩)
    (hw_nn : ∀ i, 0 ≤ w i) (hq_nn : ∀ i, 0 ≤ q i) :
    ∃ r₀ ≤ r, (∀ i < r₀, w i = 0) ∧ (∀ i, r₀ ≤ i → i < r → 0 < w i ∧ 0 < q i) := by
  have hq_le_w : ∀ (i : ℕ), i < B.numBins → q i ≤ w i := fun i hi ↦ by
    rw [hq_def i hi, hw_def i hi, B.weight_def]; let bi : Fin B.numBins := ⟨i, hi⟩
    exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      ((B.mem_binSet_iff bi ⟨B.upper bi, B.upper_lt bi⟩).mpr ⟨B.lower_le_upper bi, le_rfl⟩)
  have hw_le : ∀ (i : ℕ) (hi : i < B.numBins), w i ≤ (B.length ⟨i, hi⟩ : ℝ) * q i := by
    intro i hi; rw [hw_def i hi, hq_def i hi, B.weight_def]; let bi : Fin B.numBins := ⟨i, hi⟩
    calc
      ∑ x ∈ B.binSet bi, (p x).toReal
        ≤ ∑ _x ∈ B.binSet bi, (p ⟨B.upper bi, B.upper_lt bi⟩).toReal :=
          Finset.sum_le_sum fun x hx ↦ hp (Fin.mk_le_mk.mpr ((B.mem_binSet_iff bi x).mp hx).2)
      _ = (B.length bi : ℝ) * (p ⟨B.upper bi, B.upper_lt bi⟩).toReal := by
          rw [Finset.sum_const, B.card_binSet, nsmul_eq_mul]
  have hq_mono : ∀ i j, i ≤ j → j < B.numBins → q i ≤ q j := fun i j hij hj ↦ by
    have hi : i < B.numBins := lt_of_le_of_lt hij hj; rw [hq_def i hi, hq_def j hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hp (Fin.mk_le_mk.mpr
        (le_trans (B.upper_lt_of_lt (Fin.mk_lt_mk.mpr hlt)).le (B.lower_le_upper ⟨j, hj⟩)))
  set r₀ : ℕ := ((Finset.range r).filter (fun i ↦ w i = 0)).card
  have hr₀_le : r₀ ≤ r := (Finset.card_filter_le _ _).trans_eq (Finset.card_range r)
  have hlt_r₀ : ∀ i < r₀, w i = 0 := by
    intro i hi; by_contra hne
    have hi_m : i < B.numBins := lt_of_lt_of_le (lt_of_lt_of_le hi hr₀_le) hr
    have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hne)
    have hsub : (Finset.range r).filter (fun j ↦ w j = 0) ⊆ Finset.range i := by
      intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj; rw [Finset.mem_range]
      by_contra hji; have hj_m : j < B.numBins := lt_of_lt_of_le hj.1 hr
      have hmul_le : (B.length ⟨i, hi_m⟩ : ℝ) * q i ≤ 0 :=
        (mul_le_mul_of_nonneg_left ((hq_mono i j (by omega) hj_m).trans (hq_le_w j hj_m))
          (Nat.cast_nonneg _)).trans_eq (by rw [hj.2, mul_zero])
      linarith [hw_le i hi_m]
    have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
    change r₀ ≤ i at hcard; omega
  have hge_r₀ : ∀ i, r₀ ≤ i → i < r → 0 < w i := by
    intro i hi hir; by_contra hnot
    have hwi0 : w i = 0 := le_antisymm (le_of_not_gt hnot) (hw_nn i)
    have hsub : Finset.range (i + 1) ⊆ (Finset.range r).filter (fun j ↦ w j = 0) := by
      intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hj_m : j < B.numBins := by omega
      have hir_m : i < B.numBins := lt_of_lt_of_le hir hr
      have hmul_le : (B.length ⟨j, hj_m⟩ : ℝ) * q j ≤ 0 :=
        (mul_le_mul_of_nonneg_left ((hq_mono j i (by omega) hir_m).trans (hq_le_w i hir_m))
          (Nat.cast_nonneg _)).trans_eq (by rw [hwi0, mul_zero])
      exact le_antisymm ((hw_le j hj_m).trans hmul_le) (hw_nn j)
    have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
    change i + 1 ≤ r₀ at hcard; omega
  refine ⟨r₀, hr₀_le, hlt_r₀, fun i hi hir ↦ ⟨hge_r₀ i hi hir, ?_⟩⟩
  have hwi := hge_r₀ i hi hir; have hle := hw_le i (lt_of_lt_of_le hir hr)
  by_contra hq0
  have hqi0 : q i = 0 := le_antisymm (le_of_not_gt hq0) (hq_nn i)
  rw [hqi0, mul_zero] at hle; linarith

private lemma subcase_two_a_step {T : ℕ} (hT : 2 ≤ T) (B : IntervalPartition T)
    (p : PMF (Fin T)) (hp : Monotone (fun x ↦ (p x).toReal)) (q w g : ℕ → ℝ)
    (hq_def : ∀ (i : ℕ) (hi : i < B.numBins),
      q i = (p ⟨B.upper ⟨i, hi⟩, B.upper_lt ⟨i, hi⟩⟩).toReal)
    (hw_def : ∀ (i : ℕ) (hi : i < B.numBins), w i = B.weight p ⟨i, hi⟩)
    (hg_def : ∀ (i : ℕ) (hi : i < B.numBins), g i = binGap B p ⟨i, hi⟩)
    {τ : ℝ} (hτ_pos : 0 < τ) {r₀ s₀ r : ℕ} (hs₀_r₀ : r₀ ≤ s₀) (hs₀_r : s₀ < r)
    (hr_le : r ≤ B.numBins) (hlen : B.length ⟨s₀, lt_of_lt_of_le hs₀_r hr_le⟩ = 2)
    (hband : ∀ x ∈ B.binSet ⟨s₀, lt_of_lt_of_le hs₀_r hr_le⟩,
      τ / 2 < (p x).toReal ∧ (p x).toReal ≤ τ)
    (hw'_lt : ∑ i ∈ Finset.Ico r₀ s₀, w i < τ / ((T : ℝ) - 1))
    (htele : ∑ i ∈ Finset.Ico (s₀ + 1) r, g i ≤ τ * (Real.log τ - Real.log (q s₀))) :
    ∑ i ∈ Finset.Ico r₀ r, g i ≤ 2 * τ * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) := by
  have hs₀_m : s₀ < B.numBins := lt_of_lt_of_le hs₀_r hr_le
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set θ : ℝ := τ / ((T : ℝ) - 1)
  have hpre_coarse : ∑ i ∈ Finset.Ico r₀ s₀, g i ≤ (∑ i ∈ Finset.Ico r₀ s₀, w i) * Real.log T := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : i < B.numBins := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (le_trans hs₀_r.le hr_le)
    rw [hg_def i him, hw_def i him]; exact binGap_le_weight_mul_log B p ⟨i, him⟩
  have hgs₀ : g s₀ ≤ τ * (Real.log (q s₀) -
      Real.log (p ⟨B.lower ⟨s₀, hs₀_m⟩, B.lower_lt ⟨s₀, hs₀_m⟩⟩).toReal) := by
    rw [hg_def s₀ hs₀_m, hq_def s₀ hs₀_m]; exact paired_bin_binGap_le B p hp hτ_pos hlen hband
  let x₀ : Fin T := ⟨B.lower ⟨s₀, hs₀_m⟩, B.lower_lt ⟨s₀, hs₀_m⟩⟩
  have hx0_mem : x₀ ∈ B.binSet ⟨s₀, hs₀_m⟩ :=
    (B.mem_binSet_iff ⟨s₀, hs₀_m⟩ x₀).mpr ⟨le_rfl, B.lower_le_upper ⟨s₀, hs₀_m⟩⟩
  have hlog_x0 := Real.log_le_log (by linarith : 0 < τ / 2) (hband x₀ hx0_mem).1.le
  have hlog_tau_x0 : Real.log τ - Real.log (p x₀).toReal ≤ Real.log 2 := by
    have hdiv2 : Real.log τ - Real.log (τ / 2) = Real.log 2 := by
      rw [← Real.log_div hτ_pos.ne' (by linarith : τ / 2 ≠ 0)]; congr 1; field_simp [hτ_pos.ne']
    linarith
  have hsplit : ∑ i ∈ Finset.Ico r₀ r, g i =
      (∑ i ∈ Finset.Ico r₀ s₀, g i) + (g s₀ + ∑ i ∈ Finset.Ico (s₀ + 1) r, g i) := by
    rw [← Finset.sum_Ico_consecutive g hs₀_r₀ hs₀_r.le, Finset.sum_eq_sum_Ico_succ_bot hs₀_r]
  have h1 := mul_le_mul_of_nonneg_right hw'_lt.le hlogT_nn
  have h2 : g s₀ + ∑ i ∈ Finset.Ico (s₀ + 1) r, g i ≤ τ * Real.log 2 :=
    (add_le_add hgs₀ htele).trans ((by ring :
      τ * (Real.log (q s₀) - Real.log (p x₀).toReal) + τ * (Real.log τ - Real.log (q s₀)) =
        τ * (Real.log τ - Real.log (p x₀).toReal)).symm ▸
      mul_le_mul_of_nonneg_left hlog_tau_x0 hτ_pos.le)
  have hlog2_T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT2
  have h_eq : θ * Real.log T + τ * Real.log T =
      τ * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) := by
    dsimp [θ]; field_simp [hT1_pos.ne']; ring
  have hnn : 0 ≤ τ * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg hτ_pos.le hlogT_nn) (div_nonneg (by linarith) hT1_pos.le)
  have h3 : θ * Real.log T + τ * Real.log 2 ≤
      2 * τ * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) := by
    linarith [mul_le_mul_of_nonneg_left hlog2_T hτ_pos.le]
  rw [hsplit]; linarith

private lemma monotonic_gap_tele {T : ℕ} (B : IntervalPartition T) (p : PMF (Fin T))
    (hp : Monotone (fun x ↦ (p x).toReal)) {τ : ℝ} (hτ_pos : 0 < τ)
    (hbins : ∀ i : Fin B.numBins,
      (B.weight p i ≤ τ ∧ (p ⟨B.upper i, B.upper_lt i⟩).toReal ≤ τ) ∨
      (B.length i = 2 ∧ ∀ x ∈ B.binSet i, τ / 2 < (p x).toReal ∧ (p x).toReal ≤ τ) ∨
      (B.IsTrivial i ∧ τ < (p ⟨B.upper i, B.upper_lt i⟩).toReal))
    (q w g : ℕ → ℝ)
    (hq_def : ∀ (i : ℕ) (hi : i < B.numBins),
      q i = (p ⟨B.upper ⟨i, hi⟩, B.upper_lt ⟨i, hi⟩⟩).toReal)
    (hw_def : ∀ (i : ℕ) (hi : i < B.numBins), w i = B.weight p ⟨i, hi⟩)
    (hg_def : ∀ (i : ℕ) (hi : i < B.numBins), g i = binGap B p ⟨i, hi⟩)
    {r₀ r : ℕ} (hr_le : r ≤ B.numBins) (hlt_r : ∀ i < r, q i ≤ τ)
    (hmid_pos : ∀ i, r₀ ≤ i → i < r → 0 < w i ∧ 0 < q i) :
    ∀ i, r₀ < i → i < r → g i ≤ τ * (Real.log (q i) - Real.log (q (i - 1))) := by
  intro i hi hir
  have him : i < B.numBins := lt_of_lt_of_le hir hr_le; have hi1_m : i - 1 < B.numBins := by omega
  have hq_prev_pos : 0 < q (i - 1) := (hmid_pos (i - 1) (by omega) (by omega)).2
  have hq_prev_le_x : ∀ x ∈ B.binSet ⟨i, him⟩, q (i - 1) ≤ (p x).toReal := by
    intro x hx; rw [hq_def (i - 1) hi1_m]
    have hsep : B.upper ⟨i - 1, hi1_m⟩ < B.lower ⟨i, him⟩ :=
      B.upper_lt_of_lt (Fin.mk_lt_mk.mpr (by omega))
    exact hp (Fin.mk_le_mk.mpr (le_trans hsep.le ((B.mem_binSet_iff ⟨i, him⟩ x).mp hx).1))
  rw [hg_def i him, hq_def i him]; have hqi_le : q i ≤ τ := hlt_r i hir
  rcases hbins ⟨i, him⟩ with ⟨hw_le, _⟩ | ⟨hlen, hband⟩ | ⟨_, hqi_gt⟩
  · exact typeI_bin_binGap_le B p hp hq_prev_pos hq_prev_le_x
      (by rw [← hw_def i him]; exact (hmid_pos i (by omega) hir).1) hw_le
  · have hpaired := paired_bin_binGap_le B p hp hτ_pos hlen hband
    have hx0_mem : (⟨B.lower ⟨i, him⟩, B.lower_lt ⟨i, him⟩⟩ : Fin T) ∈ B.binSet ⟨i, him⟩ :=
      (B.mem_binSet_iff ⟨i, him⟩ _).mpr ⟨le_rfl, B.lower_le_upper ⟨i, him⟩⟩
    have hlog_le := Real.log_le_log hq_prev_pos (hq_prev_le_x _ hx0_mem)
    exact hpaired.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hlog_le _) hτ_pos.le)
  · rw [← hq_def i him] at hqi_gt; exact False.elim (not_le_of_gt hqi_gt hqi_le)

private lemma exists_intervalPartition_monotonic_bound_mono {T k : ℕ} (hT : 2 ≤ T) (hk : 2 ≤ k)
    (p : PMF (Fin T)) (hp : Monotone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p - pmfEntropyBase 2 p ≤
        (3 * Real.logb 2 T / ((k : ℝ) - 1)) * ((T : ℝ) / ((T : ℝ) - 1)) := by
  obtain ⟨B, hnum, hbins⟩ := exists_intervalPartition_paired_mono hk p hp
  refine ⟨B, hnum, ?_⟩
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set τ : ℝ := 3 / (2 * ((k : ℝ) - 1))
  have hτ_pos : 0 < τ := div_pos (by norm_num) (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  let q : ℕ → ℝ := fun i ↦
    if hi : i < B.numBins then (p ⟨B.upper ⟨i, hi⟩, B.upper_lt ⟨i, hi⟩⟩).toReal else 0
  let w : ℕ → ℝ := fun i ↦ if hi : i < B.numBins then B.weight p ⟨i, hi⟩ else 0
  let g : ℕ → ℝ := fun i ↦ if hi : i < B.numBins then binGap B p ⟨i, hi⟩ else 0
  have hq_def : ∀ (i : ℕ) (hi : i < B.numBins),
      q i = (p ⟨B.upper ⟨i, hi⟩, B.upper_lt ⟨i, hi⟩⟩).toReal := fun _ hi ↦ dite_eq_left hi
  have hw_def : ∀ (i : ℕ) (hi : i < B.numBins), w i = B.weight p ⟨i, hi⟩ :=
    fun _ hi ↦ dite_eq_left hi
  have hg_def : ∀ (i : ℕ) (hi : i < B.numBins), g i = binGap B p ⟨i, hi⟩ :=
    fun _ hi ↦ dite_eq_left hi
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by dsimp [q]; split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; split_ifs <;> simp [B.weight_nonneg]
  have hq_mono : ∀ i j, i ≤ j → j < B.numBins → q i ≤ q j := fun i j hij hj ↦ by
    have hi : i < B.numBins := lt_of_le_of_lt hij hj; rw [hq_def i hi, hq_def j hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hp (Fin.mk_le_mk.mpr
        (le_trans (B.upper_lt_of_lt (Fin.mk_lt_mk.mpr hlt)).le (B.lower_le_upper ⟨j, hj⟩)))
  set r : ℕ := prefixCount q B.numBins τ; have hr_le : r ≤ B.numBins := prefixCount_le q B.numBins τ
  have hlt_r := lt_prefixCount_spec hq_mono τ; have hge_r := prefixCount_le_spec hq_mono τ
  obtain ⟨r₀, hr₀_le, hlt_r₀, hmid_pos⟩ :=
    zero_prefix_cut B p hp r hr_le q w hq_def hw_def hw_nn hq_nn
  have hg_low : ∀ i < r₀, g i = 0 := fun i hi ↦ by
    have him : i < B.numBins := lt_of_lt_of_le (lt_of_lt_of_le hi hr₀_le) hr_le
    rw [hg_def i him]
    exact binGap_eq_zero_of_weight_eq_zero B p (by rw [← hw_def i him]; exact hlt_r₀ i hi)
  have hg_high : ∀ i, r ≤ i → i < B.numBins → g i = 0 := fun i hir him ↦ by
    rw [hg_def i him]; have hqi_gt : τ < q i := hge_r i hir him; rw [hq_def i him] at hqi_gt
    rcases hbins ⟨i, him⟩ with ⟨_, hle⟩ | ⟨_, hband⟩ | ⟨htriv, _⟩
    · exact False.elim (not_le_of_gt hqi_gt hle)
    · have hx1 : (⟨B.upper ⟨i, him⟩, B.upper_lt ⟨i, him⟩⟩ : Fin T) ∈ B.binSet ⟨i, him⟩ :=
        (B.mem_binSet_iff ⟨i, him⟩ _).mpr ⟨B.lower_le_upper ⟨i, him⟩, le_rfl⟩
      exact False.elim (not_le_of_gt hqi_gt (hband _ hx1).2)
    · exact binGap_eq_zero_of_isTrivial B p htriv
  have hg_tele := monotonic_gap_tele B p hp hτ_pos hbins q w g hq_def hw_def hg_def
    hr_le hlt_r hmid_pos
  have hsum_split : ∑ i : Fin B.numBins, binGap B p i = ∑ i ∈ Finset.Ico r₀ r, g i := by
    rw [sum_fin_eq_sum_range]
    change ∑ i ∈ Finset.range B.numBins, g i = ∑ i ∈ Finset.Ico r₀ r, g i
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive g (Nat.zero_le r₀) (le_trans hr₀_le hr_le),
      ← Finset.sum_Ico_consecutive g hr₀_le hr_le,
      Finset.sum_eq_zero fun i hi ↦ hg_low i (Finset.mem_Ico.mp hi).2, zero_add,
      Finset.sum_eq_zero fun i hi ↦ hg_high i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2,
      add_zero]
  have htarget : ∑ i ∈ Finset.Ico r₀ r, g i ≤ 2 * τ * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) := by
    set θ : ℝ := τ / ((T : ℝ) - 1); have hθ_pos : 0 < θ := div_pos hτ_pos hT1_pos
    set W : ℝ := ∑ i ∈ Finset.Ico r₀ r, w i
    by_cases hW : W < θ
    · have h1 : ∑ i ∈ Finset.Ico r₀ r, g i ≤ θ * Real.log T := by
        refine (Finset.sum_le_sum (g := fun i ↦ w i * Real.log T) fun i hi ↦ ?_).trans ?_
        · have him : i < B.numBins := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hr_le
          rw [hg_def i him, hw_def i him]; exact binGap_le_weight_mul_log B p ⟨i, him⟩
        · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hW.le hlogT_nn
      rw [show θ * Real.log T = τ * Real.log T / ((T : ℝ) - 1) by dsimp [θ]; ring] at h1
      rw [show 2 * τ * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) =
        (2 * (T : ℝ)) * (τ * Real.log T / ((T : ℝ) - 1)) by ring]
      exact h1.trans (le_mul_of_one_le_left
        (div_nonneg (mul_nonneg hτ_pos.le hlogT_nn) hT1_pos.le) (by linarith))
    · have hW_ge : θ ≤ W := le_of_not_gt hW
      have hr₀_lt_r : r₀ < r := by
        by_contra hnot; have heq : r₀ = r := by omega
        have : W = 0 := by simp [W, heq]
        linarith
      let S : Finset ℕ := (Finset.Ico r₀ r).filter (fun s ↦ θ ≤ ∑ i ∈ Finset.Ico r₀ (s + 1), w i)
      have hS_ne : S.Nonempty := ⟨r - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rwa [show (r - 1) + 1 = r by omega]⟩⟩
      set s₀ : ℕ := S.min' hS_ne; have hs₀_mem := S.min'_mem hS_ne
      have hs₀_r₀ : r₀ ≤ s₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₀_mem).1).1
      have hs₀_r : s₀ < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₀_mem).1).2
      have hs₀_m : s₀ < B.numBins := lt_of_lt_of_le hs₀_r hr_le
      have hs₀_ge : θ ≤ ∑ i ∈ Finset.Ico r₀ (s₀ + 1), w i := (Finset.mem_filter.mp hs₀_mem).2
      have hw'_lt : ∑ i ∈ Finset.Ico r₀ s₀, w i < θ := by
        rcases eq_or_lt_of_le hs₀_r₀ with heq | hlt
        · rw [← heq, Finset.Ico_self, Finset.sum_empty]; exact hθ_pos
        · by_contra hge; push Not at hge
          have hmem : s₀ - 1 ∈ S := by
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by omega, by omega⟩, by rwa [show (s₀ - 1) + 1 = s₀ by omega]⟩
          have hle := Finset.min'_le S (s₀ - 1) hmem; change s₀ ≤ s₀ - 1 at hle; omega
      have hqr_pos : 0 < q (r - 1) := (hmid_pos (r - 1) (by omega) (by omega)).2
      have hlog_qr := Real.log_le_log hqr_pos (hlt_r (r - 1) (by omega))
      have htele : ∑ i ∈ Finset.Ico (s₀ + 1) r, g i ≤ τ * (Real.log τ - Real.log (q s₀)) := by
        refine (Finset.sum_le_sum fun i hi ↦
          hg_tele i (by rw [Finset.mem_Ico] at hi; omega) (Finset.mem_Ico.mp hi).2).trans ?_
        rw [← Finset.mul_sum, show r = (r - 1) + 1 by omega,
          sum_Ico_sub_prev (fun i ↦ Real.log (q i)) (by omega : s₀ ≤ r - 1)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hlog_qr _) hτ_pos.le
      have hqs_pos : 0 < q s₀ := (hmid_pos s₀ hs₀_r₀ hs₀_r).2
      rcases hbins ⟨s₀, hs₀_m⟩ with ⟨hws_le, _⟩ | ⟨hlen, hband⟩ | ⟨_, hqs_gt⟩
      · exact subcase_two_b_step hT B p hp q w g hq_def hw_def hg_def hτ_pos
          hs₀_r₀ hs₀_r hr_le hqs_pos hws_le hw'_lt hs₀_ge htele
      · exact subcase_two_a_step hT B p hp q w g hq_def hw_def hg_def hτ_pos
          hs₀_r₀ hs₀_r hr_le hlen hband hw'_lt htele
      · exact False.elim (not_le_of_gt hqs_gt (by rw [← hq_def s₀ hs₀_m]; exact hlt_r s₀ hs₀_r))
  have hmain : (B.bitCostBase 2 p - pmfEntropyBase 2 p) * Real.log 2 ≤
      (3 / ((k : ℝ) - 1)) * Real.log T * ((T : ℝ) / ((T : ℝ) - 1)) := by
    rw [bitCostBase_sub_pmfEntropyBase_eq_sum_binGap, hsum_split]
    refine htarget.trans_eq ?_; dsimp [τ]; field_simp [hk1_pos.ne']
  have hdiv := div_le_div_of_nonneg_right hmain hlog2_pos.le
  rw [mul_div_cancel_right₀ _ hlog2_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_; rw [Real.logb]; field_simp [hk1_pos.ne', hT1_pos.ne', hlog2_pos.ne']

/-- For integers $T \ge 2$ and $k \ge 2$ and any monotonic (nondecreasing or nonincreasing)
probability mass function `p : PMF (Fin T)`, there exists a contiguous interval partition `B` of
`Fin T` with `B.numBins ≤ k` such that
`B.bitCostBase 2 p - pmfEntropyBase 2 p` is at most
`(3 * Real.logb 2 T / ((k : ℝ) - 1)) * ((T : ℝ) / ((T : ℝ) - 1))`. -/
theorem exists_intervalPartition_monotonic_bound {T k : ℕ} (hT : 2 ≤ T) (hk : 2 ≤ k)
    (p : PMF (Fin T))
    (hmono : Monotone (fun x ↦ (p x).toReal) ∨ Antitone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p - pmfEntropyBase 2 p ≤
        (3 * Real.logb 2 T / ((k : ℝ) - 1)) * ((T : ℝ) / ((T : ℝ) - 1)) := by
  rcases hmono with hp | hp
  · exact exists_intervalPartition_monotonic_bound_mono hT hk p hp
  · obtain ⟨B, hnum, hbound⟩ :=
      exists_intervalPartition_monotonic_bound_mono hT hk (p.map Fin.rev)
        (monotone_map_finRev_of_antitone hp)
    refine ⟨B.reverse, by simpa using hnum, ?_⟩
    rwa [B.bitCostBase_reverse, ← pmfEntropyBase_map_finRev 2 p]

/-- Extension of `exists_intervalPartition_monotonic_bound` to all positive alphabet sizes
$T \ge 1$ (at $T = 1$, the discrete singleton partition achieves equality $0 = 0$). -/
theorem exists_intervalPartition_monotonic_bound_of_pos {T k : ℕ} (hT : 1 ≤ T) (hk : 2 ≤ k)
    (p : PMF (Fin T))
    (hmono : Monotone (fun x ↦ (p x).toReal) ∨ Antitone (fun x ↦ (p x).toReal)) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p - pmfEntropyBase 2 p ≤
        (3 * Real.logb 2 T / ((k : ℝ) - 1)) * ((T : ℝ) / ((T : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hT with rfl | hT2
  · refine ⟨IntervalPartition.discrete 1, by rw [IntervalPartition.discrete_numBins]; omega, ?_⟩
    rw [IntervalPartition.bitCostBase_discrete (le_refl 2) 1 p, sub_self]; simp
  · exact exists_intervalPartition_monotonic_bound (by omega) hk p hmono

end MonotonicConvergence

/-! ### Sharpness witness on `Fin 9` -/

section Witnesses

/-- Sharpness witness for `exists_intervalPartition_paired`: for `T = 9` and `k = 8`, the
uniform distribution `PMF.uniformFintype (Fin 9)` is both monotone and antitone, and every
contiguous interval partition `B` of `Fin 9` with `B.numBins ≤ 8` has a nontrivial bin of weight
at least `2 / 9 > 3 / (2 * ((8 : ℝ) - 1))`. -/
theorem exists_fin_nine_uniform_no_small_nontrivial_bin :
    ∃ p : PMF (Fin 9),
      Monotone (fun x ↦ (p x).toReal) ∧
      Antitone (fun x ↦ (p x).toReal) ∧
      (3 : ℝ) / (2 * ((8 : ℝ) - 1)) < 2 / 9 ∧
      ∀ B : IntervalPartition 9, B.numBins ≤ 8 →
        ∃ i : Fin B.numBins, ¬ B.IsTrivial i ∧ (2 : ℝ) / 9 ≤ B.weight p i := by
  let p : PMF (Fin 9) := PMF.uniformFintype (Fin 9)
  have hp : ∀ x : Fin 9, (p x).toReal = 1 / 9 := fun x ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_fin]
    change ((9 : ℝ≥0∞)⁻¹).toReal = 1 / 9; norm_num
  refine ⟨p, fun x y _ ↦ le_of_eq ((hp x).trans (hp y).symm),
    fun x y _ ↦ le_of_eq ((hp y).trans (hp x).symm), by norm_num, fun B hB ↦ ?_⟩
  have hex : ∃ i : Fin B.numBins, ¬ B.IsTrivial i := by
    by_contra hall; push Not at hall
    have : (B.numBins : ℕ) = 9 := (by simp : B.numBins = ∑ _i : Fin B.numBins, 1).trans
      ((Finset.sum_congr rfl fun i _ ↦ ((B.isTrivial_iff i).mp (hall i)).symm).trans B.sum_length)
    omega
  rcases hex with ⟨i, hi⟩; refine ⟨i, hi, ?_⟩
  have hlen2 : (2 : ℝ) ≤ B.length i := by
    have := B.length_pos i; have : B.length i ≠ 1 := fun h ↦ hi ((B.isTrivial_iff i).mpr h)
    exact_mod_cast (by omega : 2 ≤ B.length i)
  rw [B.weight_def, Finset.sum_congr rfl fun x _ ↦ hp x, Finset.sum_const,
    B.card_binSet, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hlen2 (by norm_num : (0 : ℝ) ≤ 1 / 9)).trans_eq' (by norm_num)

end Witnesses
end PaperLib.InformationTheory
end
