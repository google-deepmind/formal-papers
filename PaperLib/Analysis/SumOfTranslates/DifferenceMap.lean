/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.Continuity

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Admissible Set, Difference Map, and $(PM_0)$ Propagation for Sum of Translates

This module introduces the admissible node domain `SumOfTranslates.intervalAdmissibleSet` and
Fenton's difference map `SumOfTranslates.intervalDiffMap` on $[0, 1]$, and establishes:

1. **Domain and map properties**: compactness of `closedIntervalSimplex`, inclusion of
   `intervalAdmissibleSet` in `intervalSimplex`, openness, nonemptiness, continuity of
   `intervalDiffMap`, and characterization of zero difference (`intervalDiffMap_eq_zero_iff`).
2. **Concave derivative propagation of $(PM_0)$**: propagation of periodized $0$-monotonicity
   everywhere to left/right derivatives (`rightDeriv_sub_one_le`, `leftDeriv_sub_one_le`),
   together with a uniform positive lower bound on $K'_+(u) - K'_-(w)$.
3. **$\ell^1$ M-matrix lower bound**: `SumOfTranslates.mul_sum_abs_le_sum_abs_mulVec` for
   matrices with nonnegative off-diagonal entries and uniformly negative column sums.

## Main declarations

* `SumOfTranslates.intervalAdmissibleSet`, `SumOfTranslates.intervalDiffMap`,
  `SumOfTranslates.isCompact_closedIntervalSimplex`,
  `SumOfTranslates.intervalAdmissibleSet_subset_intervalSimplex`,
  `SumOfTranslates.isOpen_intervalAdmissibleSet`, `SumOfTranslates.nonempty_intervalAdmissibleSet`,
  `SumOfTranslates.intervalDiffMap_eq_zero_iff`, `SumOfTranslates.continuousOn_intervalDiffMap`.
* `SumOfTranslates.HasPeriodizedMonotonicity.rightDeriv_sub_one_le`,
  `SumOfTranslates.HasPeriodizedMonotonicity.leftDeriv_sub_one_le`,
  `SumOfTranslates.HasPeriodizedMonotonicity.exists_pos_le_rightDeriv_sub_leftDeriv`,
  `SumOfTranslates.mul_sum_abs_le_sum_abs_mulVec`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace SumOfTranslates

/-! ### Admissible set, simplex compactness, and difference map -/

/-- The admissible domain $Y = \{x \in \overline{S}_{[0,1]} : \forall k,\, m_k(x) > -\infty\}$
where all interval maxima are finite. -/
@[expose] public def intervalAdmissibleSet {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal) :
    Set (Fin n → ℝ) :=
  {x ∈ closedIntervalSimplex n | ∀ k : Fin (n + 1), intervalMax K J x k ≠ ⊥}

/-- Unfolding lemma for `intervalAdmissibleSet`. -/
public theorem intervalAdmissibleSet_def {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal) :
    intervalAdmissibleSet K J =
      {x ∈ closedIntervalSimplex n | ∀ k : Fin (n + 1), intervalMax K J x k ≠ ⊥} := rfl

/-- Membership characterization of `intervalAdmissibleSet`. -/
@[simp, grind =]
public theorem mem_intervalAdmissibleSet_iff {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    {x : Fin n → ℝ} :
    x ∈ intervalAdmissibleSet K J ↔
      x ∈ closedIntervalSimplex n ∧ ∀ k : Fin (n + 1), intervalMax K J x k ≠ ⊥ := Iff.rfl

/-- The interval difference map
$\Phi(x)_k = m_{k+1}(x) - m_k(x)$ for $k \in \{0, \dots, n-1\}$. -/
@[expose] public def intervalDiffMap {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ (intervalMax K J x k.succ).toReal - (intervalMax K J x k.castSucc).toReal

/-- Unfolding lemma for `intervalDiffMap`. -/
public theorem intervalDiffMap_def {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) :
    intervalDiffMap K J x =
      fun k ↦ (intervalMax K J x k.succ).toReal - (intervalMax K J x k.castSucc).toReal := rfl

/-- Coordinate evaluation of `intervalDiffMap`. -/
@[simp, grind =]
public theorem intervalDiffMap_apply {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) (k : Fin n) :
    intervalDiffMap K J x k =
      (intervalMax K J x k.succ).toReal - (intervalMax K J x k.castSucc).toReal := rfl

/-- For kernel functions and an upper-bounded field on $[0, 1]$, every interval maximum on
`closedIntervalSimplex n` is strictly less than `⊤`. -/
public theorem intervalMax_ne_top {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hJ : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (B : EReal))
    {x : Fin n → ℝ} (hx : x ∈ closedIntervalSimplex n) (k : Fin (n + 1)) :
    intervalMax K J x k ≠ ⊤ := by
  have hm_le : intervalMax K J x k ≤ intervalMaxSup K J x := by
    rw [intervalMaxSup_eq_iSup_intervalMax K J hx]
    exact le_iSup (fun j ↦ intervalMax K J x j) k
  exact ne_top_of_le_ne_top
    (intervalMaxSup_ne_top hK hJ fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hx j) hm_le

/-- The closed interval simplex `closedIntervalSimplex n` is compact in $\mathbb{R}^n$. -/
public theorem isCompact_closedIntervalSimplex (n : ℕ) : IsCompact (closedIntervalSimplex n) := by
  have hsub : closedIntervalSimplex n ⊆ Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1 :=
    fun x hx j _ ↦ mem_Icc_of_mem_closedIntervalSimplex hx j
  have hclosed : IsClosed (closedIntervalSimplex n) := by
    have heq : closedIntervalSimplex n =
        ⋂ p : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≤ p.2},
          {x : Fin n → ℝ | extendedNode x p.val.1 ≤ extendedNode x p.val.2} := by
      ext x
      simp only [mem_closedIntervalSimplex_iff, mem_iInter, mem_ofPred_eq, Subtype.forall,
        Prod.forall]
      exact ⟨fun hx i j hij ↦ hx hij, fun hx i j hij ↦ hx i j hij⟩
    rw [heq]
    exact isClosed_iInter fun p ↦
      isClosed_le (continuous_extendedNode p.val.1) (continuous_extendedNode p.val.2)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private theorem isOpen_intervalSimplex (n : ℕ) : IsOpen (intervalSimplex n) := by
  have heq : intervalSimplex n =
      ⋂ k : Fin (n + 1), {x : Fin n → ℝ | extendedNode x k.castSucc < extendedNode x k.succ} := by
    ext x
    simp only [mem_intervalSimplex_iff, Fin.strictMono_iff_lt_succ, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_lt (continuous_extendedNode k.castSucc) (continuous_extendedNode k.succ)

private theorem intervalSimplex_subset_closedIntervalSimplex (n : ℕ) :
    intervalSimplex n ⊆ closedIntervalSimplex n :=
  fun _ hx ↦ (mem_intervalSimplex_iff.mp hx).monotone

/-- When all kernels $K_j$ are singular, the admissible set $Y$ is contained in the open
interval simplex `intervalSimplex n`. -/
public theorem intervalAdmissibleSet_subset_intervalSimplex {n : ℕ} {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hKs : ∀ j, IsSingularKernel (K j)) :
    intervalAdmissibleSet K J ⊆ intervalSimplex n := by
  intro x hx
  rw [mem_intervalAdmissibleSet_iff] at hx
  rw [mem_intervalSimplex_iff, Fin.strictMono_iff_lt_succ]
  intro k
  refine lt_of_le_of_ne (hx.1 (Fin.castSucc_le_succ k)) fun heq ↦ ?_
  have hn0 : 0 < n := by
    by_contra h0
    have hn : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn
    have hk0 : k.val = 0 := by have := k.isLt; omega
    have h0' : k.castSucc = (0 : Fin (0 + 2)) := Fin.ext (by simp)
    have h1' : k.succ = Fin.last (0 + 1) := by
      rw [Fin.ext_iff, Fin.val_succ, Fin.val_last, hk0]
    rw [h0', h1', extendedNode_zero, extendedNode_last] at heq
    norm_num at heq
  have hj_ex : ∃ j : Fin n, extendedNode x k.castSucc = x j := by
    by_cases hk0 : k.val = 0
    · refine ⟨⟨0, hn0⟩, ?_⟩
      rw [heq, show k.succ = (⟨0, hn0⟩ : Fin n).castSucc.succ from Fin.ext (by simp [hk0]),
        extendedNode_castSucc_succ]
    · exact ⟨⟨k.val - 1, by have := k.isLt; omega⟩, extendedNode_castSucc_of_ne_zero x hk0⟩
  obtain ⟨j, hj⟩ := hj_ex
  apply hx.2 k
  rw [intervalMax_def]
  simp only [iSup_eq_bot]
  intro t ht
  rw [intervalPiece_def, mem_Icc, ← heq] at ht
  have htc : t = x j := by linarith [ht.1, ht.2, hj]
  have hKbot : K j (t - x j) = ⊥ := by rw [htc, sub_self]; exact isSingularKernel_iff.mp (hKs j)
  have hpure : pureSumTranslates K x t = ⊥ := by
    rw [pureSumTranslates_apply,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ K i (t - x i)) (Finset.mem_univ j), hKbot]
    exact EReal.bot_add _
  rw [sumTranslates_apply, hpure]
  exact EReal.add_bot _

/-- Under singular kernels and an upper-bounded external field, `intervalAdmissibleSet K J`
is open in $\mathbb{R}^n$. -/
public theorem isOpen_intervalAdmissibleSet {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : IsFieldFunOnIcc n J) : IsOpen (intervalAdmissibleSet K J) := by
  have heq : intervalAdmissibleSet K J =
      intervalSimplex n ∩ ⋂ k : Fin (n + 1),
        (fun x ↦ intervalMax K J x k) ⁻¹' Ioi (⊥ : EReal) := by
    ext x
    simp only [mem_intervalAdmissibleSet_iff, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi,
      bot_lt_iff_ne_bot]
    exact ⟨fun ⟨hx, hne⟩ ↦ ⟨intervalAdmissibleSet_subset_intervalSimplex hKs ⟨hx, hne⟩, hne⟩,
      fun ⟨hx, hne⟩ ↦ ⟨intervalSimplex_subset_closedIntervalSimplex n hx, hne⟩⟩
  rw [heq, inter_iInter]
  refine isOpen_iInter_of_finite fun k ↦ ?_
  have hcont : ContinuousOn (fun x ↦ intervalMax K J x k) (intervalSimplex n) :=
    (continuousOn_intervalMax_of_singular hK hKs hJ.1 k).mono
      (intervalSimplex_subset_closedIntervalSimplex n)
  exact hcont.isOpen_inter_preimage (isOpen_intervalSimplex n) isOpen_Ioi

private theorem finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    exact ⟨hf a (Finset.mem_insert_self a u),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-- For any kernel functions and external $n$-field function $J$ on $[0, 1]$, the admissible
set `intervalAdmissibleSet K J` is nonempty. -/
public theorem nonempty_intervalAdmissibleSet {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hJ : IsFieldFunOnIcc n J) :
    (intervalAdmissibleSet K J).Nonempty := by
  have helper : ∀ (s : Finset ℝ), (∀ t ∈ s, t ∈ Icc (0 : ℝ) 1 ∧ J t ≠ ⊥) → n < s.card →
      (intervalAdmissibleSet K J).Nonempty := by
    intro s hs hcard
    let emb : Fin (n + 1) ↪o ℝ := s.orderEmbOfCardLe (by omega)
    let t : Fin (n + 1) → ℝ := emb
    have ht_strict : StrictMono t := emb.strictMono
    have ht_mem : ∀ k : Fin (n + 1), t k ∈ Icc (0 : ℝ) 1 ∧ J (t k) ≠ ⊥ :=
      fun k ↦ hs (t k) (Finset.orderEmbOfCardLe_mem s (by omega) k)
    let x : Fin n → ℝ := fun j ↦ (t j.castSucc + t j.succ) / 2
    have hx_Ioo : ∀ j : Fin n, x j ∈ Ioo (0 : ℝ) 1 := fun j ↦ by
      have hlt := ht_strict (Fin.castSucc_lt_succ (i := j))
      exact ⟨by dsimp [x]; linarith [(ht_mem j.castSucc).1.1],
        by dsimp [x]; linarith [(ht_mem j.succ).1.2]⟩
    have hx_left : ∀ k : Fin (n + 1), extendedNode x k.castSucc ≤ t k := fun k ↦ by
      by_cases hk0 : k.val = 0
      · rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]), extendedNode_zero]
        exact (ht_mem k).1.1
      · rw [extendedNode_castSucc_of_ne_zero x hk0]; dsimp [x]
        have hlt : t ⟨k.val - 1, by have := k.isLt; omega⟩ < t k :=
          ht_strict (Fin.lt_def.mpr (by dsimp; omega))
        rw [show t ⟨k.val - 1 + 1, by have := k.isLt; omega⟩ = t k from
          congrArg t (Fin.ext (by dsimp; omega))]
        linarith
    have hx_right : ∀ k : Fin (n + 1), t k ≤ extendedNode x k.succ := fun k ↦ by
      by_cases hkn : k.val = n
      · rw [show k.succ = Fin.last (n + 1) from Fin.ext (by simp [hkn]), extendedNode_last]
        exact (ht_mem k).1.2
      · have hlt_n : k.val < n := by have := k.isLt; omega
        rw [extendedNode_succ_of_lt x hlt_n]; dsimp [x]
        have hlt : t k < t ⟨k.val + 1, by omega⟩ :=
          ht_strict (Fin.lt_def.mpr (by dsimp; omega))
        rw [show t ⟨k.val, by omega⟩ = t k from congrArg t (Fin.ext rfl)]
        linarith
    have hx_strict : StrictMono (extendedNode x) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro k
      by_cases hkn : k.val = n
      · by_cases hk0 : k.val = 0
        · rw [show k.castSucc = 0 from Fin.ext (by simp [hk0]),
            show k.succ = Fin.last (n + 1) from Fin.ext (by simp [hkn]),
            extendedNode_zero, extendedNode_last]; norm_num
        · have hlt : extendedNode x k.castSucc < t k := by
            rw [extendedNode_castSucc_of_ne_zero x hk0]; dsimp [x]
            have h1 : t ⟨k.val - 1, by have := k.isLt; omega⟩ < t k :=
              ht_strict (Fin.lt_def.mpr (by dsimp; omega))
            rw [show t ⟨k.val - 1 + 1, by have := k.isLt; omega⟩ = t k from
              congrArg t (Fin.ext (by dsimp; omega))]
            linarith
          exact hlt.trans_le (hx_right k)
      · have hlt_n : k.val < n := by have := k.isLt; omega
        have hlt : t k < extendedNode x k.succ := by
          rw [extendedNode_succ_of_lt x hlt_n]; dsimp [x]
          have h2 : t k < t ⟨k.val + 1, by omega⟩ := ht_strict (Fin.lt_def.mpr (by dsimp; omega))
          rw [show t ⟨k.val, by omega⟩ = t k from congrArg t (Fin.ext rfl)]
          linarith
        exact (hx_left k).trans_lt hlt
    refine ⟨x, hx_strict.monotone, fun k ↦ ?_⟩
    have htk_ne : ∀ j : Fin n, t k ≠ x j := fun j heq ↦ by
      have hlt1 : t j.castSucc < t j.succ := ht_strict (Fin.castSucc_lt_succ (i := j))
      rcases lt_or_ge j.val k.val with hjk | hkj
      · have hle1 : t j.succ ≤ t k := ht_strict.monotone (Fin.le_def.mpr (by dsimp; omega))
        dsimp [x] at heq; linarith
      · have hle1 : t k ≤ t j.castSucc := ht_strict.monotone (Fin.le_def.mpr (by dsimp; omega))
        dsimp [x] at heq; linarith
    have hF_nbot : sumTranslates K J x (t k) ≠ ⊥ := by
      rw [sumTranslates_apply, EReal.add_ne_bot_iff, pureSumTranslates_apply]
      refine ⟨(ht_mem k).2, finset_sum_ne_bot Finset.univ fun j _ ↦ ?_⟩
      rcases lt_or_gt_of_ne (htk_ne j) with hlt | hgt
      · exact (hK j).ne_bot_neg _ ⟨by linarith [(ht_mem k).1.1, (hx_Ioo j).2], sub_neg.mpr hlt⟩
      · exact (hK j).ne_bot_pos _ ⟨sub_pos.mpr hgt, by linarith [(ht_mem k).1.2, (hx_Ioo j).1]⟩
    have hle : sumTranslates K J x (t k) ≤ intervalMax K J x k := by
      rw [intervalMax_def]
      exact le_iSup₂ (f := fun r _ ↦ sumTranslates K J x r) (t k) ⟨hx_left k, hx_right k⟩
    exact fun hbot ↦ hF_nbot (le_bot_iff.mp (hle.trans_eq hbot))
  rcases hJ.2 with ⟨s, hs, hcard⟩ | ⟨s, hs, hcard⟩
  · exact helper s (fun t ht ↦ ⟨Ico_subset_Icc_self (hs t ht).1, (hs t ht).2⟩) hcard
  · exact helper s (fun t ht ↦ ⟨Ioc_subset_Icc_self (hs t ht).1, (hs t ht).2⟩) hcard

/-- On the admissible set, `intervalDiffMap K J x = 0` holds if and only if all interval maxima
$m_k(x)$ are equal. -/
public theorem intervalDiffMap_eq_zero_iff {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hJ : IsFieldFunOnIcc n J)
    {x : Fin n → ℝ} (hx : x ∈ intervalAdmissibleSet K J) :
    intervalDiffMap K J x = 0 ↔
      ∀ j k : Fin (n + 1), intervalMax K J x j = intervalMax K J x k := by
  rw [mem_intervalAdmissibleSet_iff] at hx
  have hfin : ∀ k : Fin (n + 1),
      ((intervalMax K J x k).toReal : EReal) = intervalMax K J x k := fun k ↦
    EReal.coe_toReal (intervalMax_ne_top hK hJ.1 hx.1 k) (hx.2 k)
  constructor
  · intro hzero
    have hsucc : ∀ k : Fin n, intervalMax K J x k.succ = intervalMax K J x k.castSucc := by
      intro k
      have hk := congrFun hzero k
      simp only [intervalDiffMap_apply, Pi.zero_apply, sub_eq_zero] at hk
      rw [← hfin k.succ, ← hfin k.castSucc, hk]
    have h0 : ∀ k : Fin (n + 1), intervalMax K J x k = intervalMax K J x 0 := fun k ↦ by
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih => rw [hsucc k, ih]
    exact fun j k ↦ by rw [h0 j, h0 k]
  · intro heq; ext k; simp [intervalDiffMap_apply, heq k.succ k.castSucc]

/-! ### Concave derivative propagation of $(PM_0)$ and M-matrix bound -/

private theorem concaveOn_differentiableWithinAt_Ioi {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioo a b) f) (hx : x ∈ Ioo a b) :
    DifferentiableWithinAt ℝ f (Ioi x) x := by
  have hx_int : x ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  simpa using (hf.neg.differentiableWithinAt_Ioi_of_mem_interior hx_int).neg

private theorem concaveOn_differentiableWithinAt_Iio {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioo a b) f) (hx : x ∈ Ioo a b) :
    DifferentiableWithinAt ℝ f (Iio x) x := by
  have hx_int : x ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  simpa using (hf.neg.differentiableWithinAt_Iio_of_mem_interior hx_int).neg

private theorem concaveOn_antitoneOn_rightDeriv {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioo a b) f) :
    AntitoneOn (fun x ↦ derivWithin f (Ioi x) x) (Ioo a b) := by
  intro x hx y hy hxy
  have hx_int : x ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  have hy_int : y ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  simpa only [derivWithin.neg, neg_neg] using
    neg_le_neg (hf.neg.monotoneOn_rightDeriv hx_int hy_int hxy)

/-- Right-derivative is at most left-derivative at any point of $(-1, 0)$ for a kernel function. -/
public theorem IsKernelFun.rightDeriv_le_leftDeriv_neg {K : ℝ → EReal} (hK : IsKernelFun K)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    derivWithin (fun s ↦ (K s).toReal) (Ioi x) x ≤
      derivWithin (fun s ↦ (K s).toReal) (Iio x) x := by
  have hx_int : x ∈ interior (Ioo (-1 : ℝ) 0) := by rwa [isOpen_Ioo.interior_eq]
  simpa only [derivWithin.neg, neg_neg] using
    neg_le_neg (hK.concave_neg.neg.leftDeriv_le_rightDeriv_of_mem_interior hx_int)

/-- Right-derivative of a kernel function is antitone on $(-1, 0)$. -/
public theorem IsKernelFun.antitoneOn_rightDeriv_neg {K : ℝ → EReal} (hK : IsKernelFun K) :
    AntitoneOn (fun x ↦ derivWithin (fun s ↦ (K s).toReal) (Ioi x) x) (Ioo (-1 : ℝ) 0) :=
  concaveOn_antitoneOn_rightDeriv hK.concave_neg

/-- Right-derivative of a kernel function is antitone on $(0, 1)$. -/
public theorem IsKernelFun.antitoneOn_rightDeriv_pos {K : ℝ → EReal} (hK : IsKernelFun K) :
    AntitoneOn (fun x ↦ derivWithin (fun s ↦ (K s).toReal) (Ioi x) x) (Ioo (0 : ℝ) 1) :=
  concaveOn_antitoneOn_rightDeriv hK.concave_pos

private theorem concaveOn_antitoneOn_leftDeriv {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioo a b) f) :
    AntitoneOn (fun x ↦ derivWithin f (Iio x) x) (Ioo a b) := by
  intro x hx y hy hxy
  have hx_int : x ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  have hy_int : y ∈ interior (Ioo a b) := by rwa [isOpen_Ioo.interior_eq]
  simpa only [derivWithin.neg, neg_neg] using
    neg_le_neg (hf.neg.monotoneOn_leftDeriv hx_int hy_int hxy)

private theorem concaveOn_lipschitzOnWith_Icc {a₀ b₀ a b : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioo a₀ b₀) f) (hab : a ≤ b) (hsub : Icc a b ⊆ Ioo a₀ b₀) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Icc a b) := by
  let L0 : ℝ := max |derivWithin f (Ioi a) a| |derivWithin f (Iio b) b|
  refine ⟨Real.toNNReal L0, LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hleft : derivWithin f (Iio b) b ≤ slope f x y :=
      (concaveOn_antitoneOn_leftDeriv hf (hsub hy) (hsub ⟨hab, le_rfl⟩) hy.2).trans
        (hf.leftDeriv_le_slope (hsub hx) (hsub hy) hlt
          (concaveOn_differentiableWithinAt_Iio hf (hsub hy)))
    have hright : slope f x y ≤ derivWithin f (Ioi a) a :=
      (hf.slope_le_rightDeriv (hsub hx) (hsub hy) hlt
        (concaveOn_differentiableWithinAt_Ioi hf (hsub hx))).trans
        (concaveOn_antitoneOn_rightDeriv hf (hsub ⟨le_rfl, hab⟩) (hsub hx) hx.1)
    have habs : |slope f x y| ≤ L0 := abs_le.mpr
      ⟨by linarith [neg_le_abs (derivWithin f (Iio b) b),
        le_max_right |derivWithin f (Ioi a) a| |derivWithin f (Iio b) b|],
       by linarith [le_abs_self (derivWithin f (Ioi a) a),
        le_max_left |derivWithin f (Ioi a) a| |derivWithin f (Iio b) b|]⟩
    have hpos : 0 < y - x := sub_pos.mpr hlt
    rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [slope_def_field, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at habs
    simpa [abs_sub_comm] using habs

/-- A kernel function is Lipschitz on any closed subinterval $[a, b] \subset (-1, 0)$. -/
public theorem IsKernelFun.lipschitzOnWith_neg_Icc {K : ℝ → EReal} (hK : IsKernelFun K)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 0) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun s ↦ (K s).toReal) (Icc a b) :=
  concaveOn_lipschitzOnWith_Icc hK.concave_neg hab hsub

/-- A kernel function is Lipschitz on any closed subinterval $[a, b] \subset (0, 1)$. -/
public theorem IsKernelFun.lipschitzOnWith_pos_Icc {K : ℝ → EReal} (hK : IsKernelFun K)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Ioo (0 : ℝ) 1) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun s ↦ (K s).toReal) (Icc a b) :=
  concaveOn_lipschitzOnWith_Icc hK.concave_pos hab hsub

private theorem concaveOn_integral_deriv_eq_sub {a₀ b₀ a b : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioo a₀ b₀) f) (hab : a ≤ b) (hsub : Icc a b ⊆ Ioo a₀ b₀) :
    IntervalIntegrable (deriv f) volume a b ∧ ∫ s in a..b, deriv f s = f b - f a := by
  obtain ⟨L, hL⟩ := concaveOn_lipschitzOnWith_Icc hf hab hsub
  rw [← uIcc_of_le hab] at hL
  have hac : AbsolutelyContinuousOnInterval f a b := hL.absolutelyContinuousOnInterval
  exact ⟨hac.intervalIntegrable_deriv, hac.integral_deriv_eq_sub⟩

private theorem slope_sub_one_le_slope_of_pm0 {K : ℝ → EReal}
    (hK : IsKernelFun K) (hPM : HasPeriodizedMonotonicity K 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    slope (fun s ↦ (K s).toReal) (a - 1) (b - 1) ≤ slope (fun s ↦ (K s).toReal) a b := by
  let k : ℝ → ℝ := fun s ↦ (K s).toReal
  have hk_shift : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ k (t - 1)) := by
    refine ⟨convex_Ioo 0 1, ?_⟩
    intro x hx y hy p q hp hq hpq
    have hx' : x - 1 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y - 1 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h := hK.concave_neg.2 hx' hy' hp hq hpq
    have heq : (p • x + q • y) - 1 = p • (x - 1) + q • (y - 1) := by
      simp only [smul_eq_mul]; nlinarith
    dsimp only; rw [heq]; exact h
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨hi1, heq1⟩ := concaveOn_integral_deriv_eq_sub hk_shift hab.le hsub
  obtain ⟨hi2, heq2⟩ := concaveOn_integral_deriv_eq_sub hK.concave_pos hab.le hsub
  have hpm_ae := (hasPeriodizedMonotonicity_def K 0).mp hPM
  have hle_ae : (fun s ↦ deriv (fun r ↦ k (r - 1)) s) ≤ᵐ[volume.restrict (Icc a b)] deriv k := by
    filter_upwards [ae_mono (Measure.restrict_mono (hsub.trans Ioo_subset_Icc_self) le_rfl) hpm_ae]
      with s hs
    rw [deriv_comp_sub_const]; linarith
  have hint := intervalIntegral.integral_mono_ae_restrict hab.le hi1 hi2 hle_ae
  rw [heq1, heq2] at hint
  rw [slope_def_field, slope_def_field, show (b - 1) - (a - 1) = b - a by ring]
  exact div_le_div_of_nonneg_right hint (sub_pos.mpr hab).le

/-- Periodized $0$-monotonicity $(PM_0)$ propagates to the everywhere right-derivative
inequality $K'_+(t - 1) \le K'_+(t)$ for all $t \in (0, 1)$. -/
public theorem HasPeriodizedMonotonicity.rightDeriv_sub_one_le {K : ℝ → EReal}
    (hK : IsKernelFun K) (hPM : HasPeriodizedMonotonicity K 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    derivWithin (fun s ↦ (K s).toReal) (Ioi (t - 1)) (t - 1) ≤
      derivWithin (fun s ↦ (K s).toReal) (Ioi t) t := by
  let k : ℝ → ℝ := fun s ↦ (K s).toReal
  have ht1 : t - 1 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd_tend : Tendsto (slope k (t - 1)) (𝓝[>] (t - 1))
      (𝓝 (derivWithin k (Ioi (t - 1)) (t - 1))) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (concaveOn_differentiableWithinAt_Ioi hK.concave_neg ht1).hasDerivWithinAt
  have hshift_tend : Tendsto (fun u : ℝ ↦ u - 1) (𝓝[>] t) (𝓝[>] (t - 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_lt_sub_right hu 1
  have hev : ∀ᶠ u in 𝓝[>] t, slope k (t - 1) (u - 1) ≤ derivWithin k (Ioi t) t := by
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))]
      with u ⟨hu1, hu2⟩
    exact (slope_sub_one_le_slope_of_pm0 hK hPM ht.1 (mem_Ioi.mp hu1) (mem_Iio.mp hu2)).trans
      (hK.concave_pos.slope_le_rightDeriv ht ⟨ht.1.trans (mem_Ioi.mp hu1), mem_Iio.mp hu2⟩
        (mem_Ioi.mp hu1) (concaveOn_differentiableWithinAt_Ioi hK.concave_pos ht))
  exact le_of_tendsto (hd_tend.comp hshift_tend) hev

/-- Periodized $0$-monotonicity $(PM_0)$ propagates to the everywhere left-derivative
inequality $K'_-(t - 1) \le K'_-(t)$ for all $t \in (0, 1)$. -/
public theorem HasPeriodizedMonotonicity.leftDeriv_sub_one_le {K : ℝ → EReal}
    (hK : IsKernelFun K) (hPM : HasPeriodizedMonotonicity K 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    derivWithin (fun s ↦ (K s).toReal) (Iio (t - 1)) (t - 1) ≤
      derivWithin (fun s ↦ (K s).toReal) (Iio t) t := by
  let k : ℝ → ℝ := fun s ↦ (K s).toReal
  have ht1 : t - 1 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd_tend : Tendsto (slope k t) (𝓝[<] t) (𝓝 (derivWithin k (Iio t) t)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
      (concaveOn_differentiableWithinAt_Iio hK.concave_pos ht).hasDerivWithinAt
  have hev : ∀ᶠ z in 𝓝[<] t, derivWithin k (Iio (t - 1)) (t - 1) ≤ slope k t z := by
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds ht.1))]
      with z ⟨hz1, hz2⟩
    have hz_lt : z < t := mem_Iio.mp hz1
    have hz_pos : 0 < z := mem_Ioi.mp hz2
    have hz1_mem : z - 1 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith [ht.2]⟩
    have hl := hK.concave_neg.leftDeriv_le_slope hz1_mem ht1 (sub_lt_sub_right hz_lt 1)
      (concaveOn_differentiableWithinAt_Iio hK.concave_neg ht1)
    rw [slope_comm]
    exact hl.trans (slope_sub_one_le_slope_of_pm0 hK hPM hz_pos hz_lt ht.2)
  exact ge_of_tendsto hd_tend hev

/-- Under strict concavity and $(PM_0)$, there is a uniform positive lower bound on
$K'_+(u) - K'_-(w)$ whenever $-1 + \delta_0 \le u - 1 < w \le -\delta_0$ and
$w - (u - 1) \ge \eta > 0$. -/
public theorem HasPeriodizedMonotonicity.exists_pos_le_rightDeriv_sub_leftDeriv {K : ℝ → EReal}
    (hK : IsKernelFun K) (hKsc : IsStrictConcaveKernel K)
    (hPM : HasPeriodizedMonotonicity K 0) {δ₀ η : ℝ} (hδ₀ : 0 < δ₀) (hη : 0 < η) :
    ∃ γ > 0, ∀ u w : ℝ, -1 + δ₀ ≤ u - 1 → w ≤ -δ₀ → η ≤ w - (u - 1) →
      γ ≤ derivWithin (fun s ↦ (K s).toReal) (Ioi u) u -
        derivWithin (fun s ↦ (K s).toReal) (Iio w) w := by
  by_cases hgap : 1 - 2 * δ₀ < η
  · exact ⟨1, one_pos, fun u w hu hw hwu ↦ by exfalso; linarith⟩
  · push Not at hgap
    let a : ℝ := -1 + δ₀
    let b : ℝ := -δ₀
    have hab_len : 0 < b - a := by dsimp [a, b]; linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (half_pos hη) hab_len)
    let step : ℝ := (b - a) / (N + 1 : ℝ)
    have hstep_pos : 0 < step := by dsimp [step]; positivity
    have hstep_lt : step < η / 2 := by
      dsimp [step]
      have hmul := mul_lt_mul_of_pos_left hN hab_len
      have hne : b - a ≠ 0 := hab_len.ne'
      field_simp at hmul ⊢; linarith
    let g : Fin (N + 2) → ℝ := fun i ↦ a + i.val * step
    have hg_mem : ∀ i : Fin (N + 2), g i ∈ Ioo (-1 : ℝ) 0 := fun i ↦ by
      have hi1 : (i.val : ℝ) ≤ N + 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hge_a : a ≤ g i := by dsimp [g]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
      have hle_b : g i ≤ b := by
        dsimp [g, step]
        have hposN : (0 : ℝ) < N + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hi1 (div_nonneg hab_len.le hposN.le),
          show (N + 1 : ℝ) * ((b - a) / (N + 1 : ℝ)) = b - a by field_simp]
      exact ⟨by dsimp [a] at hge_a; linarith, by dsimp [b] at hle_b; linarith⟩
    let k : ℝ → ℝ := fun s ↦ (K s).toReal
    have hk_sc : StrictConcaveOn ℝ (Ioo (-1 : ℝ) 0) k := (isStrictConcaveKernel_iff.mp hKsc).1
    let c : Fin (N + 1) → ℝ := fun i ↦
      derivWithin k (Ioi (g i.castSucc)) (g i.castSucc) -
        derivWithin k (Iio (g i.succ)) (g i.succ)
    have hc_pos : ∀ i : Fin (N + 1), 0 < c i := fun i ↦ by
      have hlt : g i.castSucc < g i.succ := by
        dsimp [g]; simp only [Nat.cast_add, Nat.cast_one]; linarith
      have h1 := hk_sc.slope_lt_rightDeriv (hg_mem i.castSucc) (hg_mem i.succ) hlt
        (concaveOn_differentiableWithinAt_Ioi hK.concave_neg (hg_mem i.castSucc))
      have h2 := hk_sc.leftDeriv_lt_slope (hg_mem i.castSucc) (hg_mem i.succ) hlt
        (concaveOn_differentiableWithinAt_Iio hK.concave_neg (hg_mem i.succ))
      dsimp [c]; linarith
    let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty c
    refine ⟨γ, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc_pos i, fun u w hu hw hwu ↦ ?_⟩
    let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun i ↦ u - 1 ≤ g i.castSucc)
    have hS_ne : S.Nonempty := ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hlast : g (Fin.last N).castSucc = b - step := by
        dsimp [g, step]; have hposN : (0 : ℝ) < N + 1 := by positivity
        field_simp; ring
      rw [hlast]; dsimp [b] at hw ⊢; linarith⟩⟩
    let i₀ : Fin (N + 1) := S.min' hS_ne
    have hi₀_left : u - 1 ≤ g i₀.castSucc := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
    have hi₀_lt : g i₀.castSucc < (u - 1) + step := by
      by_cases hi₀_zero : i₀.val = 0
      · rw [show i₀.castSucc = 0 from Fin.ext (by simp [hi₀_zero]), show g 0 = a by simp [g]]
        dsimp [a] at hu ⊢; linarith
      · let j : Fin (N + 1) := ⟨i₀.val - 1, by have := i₀.isLt; omega⟩
        have hj_not : j ∉ S := fun hm ↦ not_le_of_gt (Fin.lt_def.mpr (by dsimp [j]; omega))
          (S.min'_le j hm)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_not
        have hsucc_j : g i₀.castSucc = g j.castSucc + step := by
          dsimp [g, j]
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi₀_zero), Nat.cast_one]; ring
        linarith
    have hi₀_right : g i₀.succ ≤ w := by
      have hsucc : g i₀.succ = g i₀.castSucc + step := by
        dsimp [g]; simp only [Nat.cast_add, Nat.cast_one]; ring
      linarith
    have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu1_mem : u - 1 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    have hw_mem : w ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hu1_mem.1, hwu], by linarith⟩
    have hpm := hPM.rightDeriv_sub_one_le hK hu_mem
    have h1 := concaveOn_antitoneOn_rightDeriv hK.concave_neg hu1_mem (hg_mem i₀.castSucc) hi₀_left
    have h2 := concaveOn_antitoneOn_leftDeriv hK.concave_neg (hg_mem i₀.succ) hw_mem hi₀_right
    have hγ_le : γ ≤ c i₀ := Finset.inf'_le _ (Finset.mem_univ i₀)
    dsimp [c] at hγ_le; linarith

/-- Sign-paired $\ell^1$ M-matrix lower bound used in integral estimates. -/
public theorem mul_sum_abs_le_neg_sum_sign_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ} (h_off : ∀ k j : Fin n, k ≠ j → 0 ≤ A k j)
    (h_col : ∀ j : Fin n, ∑ k : Fin n, A k j ≤ -γ) (v : Fin n → ℝ) :
    γ * ∑ j : Fin n, |v j| ≤
      -∑ k : Fin n, (if 0 ≤ v k then (1 : ℝ) else -1) * ∑ j : Fin n, A k j * v j := by
  let s : Fin n → ℝ := fun k ↦ if 0 ≤ v k then 1 else -1
  have hs_le_one : ∀ a b : Fin n, s a * s b ≤ 1 := fun a b ↦ by dsimp [s]; split_ifs <;> norm_num
  have hs_self : ∀ j : Fin n, s j * s j = 1 := fun j ↦ by dsimp [s]; split_ifs <;> norm_num
  have hs_mul_abs : ∀ j : Fin n, s j * |v j| = v j := fun j ↦ by
    dsimp [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hterm : ∀ j : Fin n, γ * |v j| ≤ -v j * ∑ k : Fin n, s k * A k j := by
    intro j
    have hsum_le : ∑ k : Fin n, (s j * s k) * A k j ≤ ∑ k : Fin n, A k j := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (s j * s k) * A k j) (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ A k j) (Finset.mem_univ j)]
      refine add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
      · rw [hs_self j, one_mul]
      · exact mul_le_of_le_one_left (h_off k j (Finset.mem_erase.mp hk).1) (hs_le_one j k)
    have hneg : γ ≤ -∑ k : Fin n, (s j * s k) * A k j := by linarith [hsum_le, h_col j]
    have hmul := mul_le_mul_of_nonneg_right hneg (abs_nonneg (v j))
    have hid : (-∑ k : Fin n, (s j * s k) * A k j) * |v j| =
        -v j * ∑ k : Fin n, s k * A k j := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [← hs_mul_abs j]
      ring
    linarith [hmul, hid]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
  simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [s]; ring

/-- **$\ell^1$ M-matrix lower bound**: if `A` has nonnegative off-diagonal entries and
column sums bounded above by `-γ`, then `γ * ∑ j, |v j| ≤ ∑ k, |∑ j, A k j * v j|`. -/
public theorem mul_sum_abs_le_sum_abs_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (h_off : ∀ k j : Fin n, k ≠ j → 0 ≤ A k j)
    (h_col : ∀ j : Fin n, ∑ k : Fin n, A k j ≤ -γ) (v : Fin n → ℝ) :
    γ * ∑ j : Fin n, |v j| ≤ ∑ k : Fin n, |∑ j : Fin n, A k j * v j| := by
  refine (mul_sum_abs_le_neg_sum_sign_mulVec h_off h_col v).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let sk : ℝ := if 0 ≤ v k then 1 else -1
  have hsk : |sk| = 1 := by dsimp [sk]; split_ifs <;> norm_num
  have h1 : -(sk * ∑ j : Fin n, A k j * v j) ≤ |sk * ∑ j : Fin n, A k j * v j| := neg_le_abs _
  rwa [abs_mul, hsk, one_mul] at h1

/-- Continuity of the real-valued interval maximum on `intervalAdmissibleSet K J`. -/
public theorem continuousOn_toReal_intervalMax {n : ℕ} {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (B : EReal)) (k : Fin (n + 1)) :
    ContinuousOn (fun x ↦ (intervalMax K J x k).toReal) (intervalAdmissibleSet K J) := by
  refine EReal.continuousOn_toReal.comp
    ((continuousOn_intervalMax_of_singular hK hKs hJ k).mono fun _ hx ↦ hx.1) fun x hx ↦ ?_
  rw [mem_intervalAdmissibleSet_iff] at hx
  rintro (hbot | htop)
  · exact hx.2 k hbot
  · exact intervalMax_ne_top hK hJ hx.1 k htop

/-- The difference map `intervalDiffMap K J` is continuous on `intervalAdmissibleSet K J`. -/
public theorem continuousOn_intervalDiffMap {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : IsFieldFunOnIcc n J) :
    ContinuousOn (intervalDiffMap K J) (intervalAdmissibleSet K J) :=
  continuousOn_pi.mpr fun k ↦ (continuousOn_toReal_intervalMax hK hKs hJ.1 k.succ).sub
    (continuousOn_toReal_intervalMax hK hKs hJ.1 k.castSucc)

end SumOfTranslates
