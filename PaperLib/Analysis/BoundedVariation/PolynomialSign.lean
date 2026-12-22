module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Total Variation and $L^1$ Derivative Bounds via Polynomial Sign Partitions

This module establishes sharp total variation and $L^1$ derivative bounds for bounded continuous
functions $f : \mathbb{R} \to \mathbb{R}$ whose derivative factors as $f'(t) = w(t) P(t)$ with a
nonnegative weight $w(t) \ge 0$ and a real polynomial $P \in \mathbb{R}[X]$ of degree at most $d$.

Between consecutive real roots of $P$, the intermediate value theorem forces $P$ to maintain a
constant sign, so $f$ is monotone or antitone on each subinterval of the root partition and its
variation on each subinterval is bounded by $2 M$, where $M$ is a uniform bound on $|f|$. Summing
over the at most $\deg(P) + 1$ subintervals yields the sharp bound $2(\deg(P) + 1) M$ on compact
intervals $[a, b]$, on closed rays $[a, \infty)$, and on the whole real line $\mathbb{R}$.

## Main declarations

* `MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial` and
  `MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le`: sharp $L^1$ bound
  `∫ t in a..b, |f' t| ≤ 2 * ((d : ℝ) + 1) * M` on a compact interval `[a, b]`.
* `MeasureTheory.setIntegral_abs_Icc_le_of_deriv_eq_mul_polynomial`,
  `MeasureTheory.setIntegral_abs_Icc_le_of_deriv_eq_mul_polynomial_le`,
  `MeasureTheory.setIntegral_abs_Ioo_le_of_deriv_eq_mul_polynomial`, and
  `MeasureTheory.setIntegral_abs_Ioo_le_of_deriv_eq_mul_polynomial_le`: set-integral formulations
  on `Set.Icc a b` and `Set.Ioo a b`.
* `MeasureTheory.eVariationOn_Icc_le_of_deriv_eq_mul_polynomial` and
  `MeasureTheory.boundedVariationOn_Icc_of_deriv_eq_mul_polynomial`: Jordan total variation bound
  `eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * M)` and
  `BoundedVariationOn f (Set.Icc a b)`.
* `MeasureTheory.integrableOn_Ici_of_deriv_eq_mul_polynomial`,
  `MeasureTheory.setIntegral_abs_Ici_le_of_deriv_eq_mul_polynomial`, and
  `MeasureTheory.setIntegral_norm_Ici_le_of_deriv_eq_mul_polynomial`: integrability and $L^1$ bounds
  on a closed ray `Set.Ici a`.
* `MeasureTheory.integrable_of_deriv_eq_mul_polynomial`,
  `MeasureTheory.integral_abs_le_of_deriv_eq_mul_polynomial`, and
  `MeasureTheory.integral_norm_le_of_deriv_eq_mul_polynomial`: whole-line `Integrable` and $L^1$
  bounds on `ℝ`, together with `MeasureTheory.eVariationOn_Ici_le_of_deriv_eq_mul_polynomial`,
  `MeasureTheory.boundedVariationOn_Ici_of_deriv_eq_mul_polynomial`,
  `MeasureTheory.eVariationOn_univ_le_of_deriv_eq_mul_polynomial`, and
  `MeasureTheory.boundedVariationOn_univ_of_deriv_eq_mul_polynomial`.
* `MeasureTheory.integrableOn_Ici_deriv_div_one_add_sq`,
  `MeasureTheory.setIntegral_abs_Ici_deriv_div_one_add_sq_le`,
  `MeasureTheory.intervalIntegral_abs_deriv_chebyshevThree_eq`, and
  `MeasureTheory.eVariationOn_chebyshevThree_Icc_eq`: non-vacuity witness $t / (1 + t^2)$ on
  $[0, \infty)$ and exact-equality Chebyshev cubic witness $4 t^3 - 3 t$ on $[-1, 1]$.

## References

* Xueke Pu, Wenli Zhou, Dongfen Bian, *Linear stability analysis of the Couette flow for the 2D
  Euler-Poisson system*, arXiv:2401.17102 (2024) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Filter
open scoped Topology

/-! ### Polynomial root partitions and subinterval sign constancy -/

section Helpers

private lemma polynomial_sign_constant_of_no_roots {P : Polynomial ℝ} {c d : ℝ} (hcd : c < d)
    (hno : ∀ t ∈ Set.Ioo c d, P.eval t ≠ 0) :
    (∀ t ∈ Set.Ioo c d, 0 < P.eval t) ∨ (∀ t ∈ Set.Ioo c d, P.eval t < 0) := by
  let m : ℝ := (c + d) / 2
  have hm : m ∈ Set.Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hcont : Continuous fun t : ℝ ↦ P.eval t := P.continuous
  rcases lt_or_gt_of_ne (hno m hm) with hm_neg | hm_pos
  · right
    intro t ht
    by_contra! ht_nonneg
    rcases le_total m t with hmt | htm
    · obtain ⟨x, hx, hx0⟩ :=
        intermediate_value_Icc hmt hcont.continuousOn ⟨hm_neg.le, ht_nonneg⟩
      exact hno x ⟨hm.1.trans_le hx.1, hx.2.trans_lt ht.2⟩ hx0
    · obtain ⟨x, hx, hx0⟩ :=
        intermediate_value_Icc' htm hcont.continuousOn ⟨hm_neg.le, ht_nonneg⟩
      exact hno x ⟨ht.1.trans_le hx.1, hx.2.trans_lt hm.2⟩ hx0
  · left
    intro t ht
    by_contra! ht_nonpos
    rcases le_total t m with htm | hmt
    · obtain ⟨x, hx, hx0⟩ :=
        intermediate_value_Icc htm hcont.continuousOn ⟨ht_nonpos, hm_pos.le⟩
      exact hno x ⟨ht.1.trans_le hx.1, hx.2.trans_lt hm.2⟩ hx0
    · obtain ⟨x, hx, hx0⟩ :=
        intermediate_value_Icc' hmt hcont.continuousOn ⟨ht_nonpos, hm_pos.le⟩
      exact hno x ⟨hm.1.trans_le hx.1, hx.2.trans_lt ht.2⟩ hx0

private lemma exists_root_partition_of_lt {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hP : P ≠ 0) :
    ∃ (k : ℕ) (p : ℕ → ℝ), k ≤ P.natDegree ∧ Monotone p ∧ p 0 = a ∧ p (k + 1) = b ∧
      ∀ i < k + 1, p i < p (i + 1) ∧
        ((∀ t ∈ Set.Ioo (p i) (p (i + 1)), 0 < P.eval t) ∨
         (∀ t ∈ Set.Ioo (p i) (p (i + 1)), P.eval t < 0)) := by
  classical
  let S : Finset ℝ := P.roots.toFinset.filter (fun r ↦ a < r ∧ r < b)
  let s : List ℝ := S.sort (· ≤ ·)
  have hs_len : s.length = S.card := S.length_sort (· ≤ ·)
  have hk : S.card ≤ P.natDegree := by
    calc S.card ≤ P.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hs_mem : ∀ j (hj : j < s.length), a < s[j] ∧ s[j] < b := by
    intro j hj
    have hmem : s[j] ∈ S := (S.mem_sort (· ≤ ·)).1 (List.getElem_mem hj)
    exact (Finset.mem_filter.1 hmem).2
  have hs_lt : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j → s[i] < s[j] := by
    intro i j hi hj hij
    have hle : s[i] ≤ s[j] :=
      (List.pairwise_iff_getElem.1 (S.pairwise_sort (· ≤ ·))) i j hi hj hij
    have hne : s[i] ≠ s[j] := fun heq ↦
      hij.ne ((List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).1 heq)
    exact lt_of_le_of_ne hle hne
  let p : ℕ → ℝ := fun i ↦ if i = 0 then a else if h : i - 1 < s.length then s[i - 1] else b
  have hp0 : p 0 = a := by simp [p]
  have hpk : p (S.card + 1) = b := by simp [p, hs_len]
  have hp_lt : ∀ i < S.card + 1, p i < p (i + 1) := by
    intro i hi
    rcases i with _ | m
    · have hp1 : p 1 = if h : 0 < s.length then s[0] else b := by
        dsimp only [p]
        rw [ite_eq_right (fun h ↦ absurd h one_ne_zero), Nat.sub_self]
      rw [hp0, hp1]
      split_ifs with h0
      · exact (hs_mem 0 h0).1
      · exact hab
    · have hm : m < s.length := by omega
      have h1 : p (m + 1) = s[m] := by
        dsimp only [p]
        rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.add_sub_cancel,
          dite_eq_left hm]
      have h2 : p (m + 2) = if h : m + 1 < s.length then s[m + 1] else b := by
        dsimp only [p]
        rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero (m + 1)))]
        have hsub : m + 2 - 1 = m + 1 := by omega
        simp only [hsub]
      rw [h1, h2]
      split_ifs with hm1
      · exact hs_lt m (m + 1) hm hm1 (Nat.lt_succ_self m)
      · exact (hs_mem m hm).2
  have hp_mono : Monotone p := by
    refine monotone_nat_of_le_succ fun i ↦ ?_
    by_cases hi : i < S.card + 1
    · exact (hp_lt i hi).le
    · have hpi : p i = b := by
        dsimp only [p]
        rw [ite_eq_right (fun h ↦ absurd h (by omega)),
          dite_eq_right (fun h ↦ absurd h (by omega))]
      have hpi1 : p (i + 1) = b := by
        dsimp only [p]
        rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero i)),
          dite_eq_right (fun h ↦ absurd h (by omega))]
      rw [hpi, hpi1]
  refine ⟨S.card, p, hk, hp_mono, hp0, hpk, fun i hi ↦ ⟨hp_lt i hi, ?_⟩⟩
  refine polynomial_sign_constant_of_no_roots (hp_lt i hi) fun t ht hroot ↦ ?_
  have hta : a < t := hp0 ▸ (hp_mono (Nat.zero_le i)).trans_lt ht.1
  have htb : t < b := hpk ▸ ht.2.trans_le (hp_mono hi)
  have ht_S : t ∈ S := Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
    ((Polynomial.mem_roots hP).2 hroot), hta, htb⟩
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.1 ((S.mem_sort (· ≤ ·)).2 ht_S)
  have hpj : p (j + 1) = t := by
    dsimp only [p]
    rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero j)), Nat.add_sub_cancel,
      dite_eq_left hj, hjt]
  rcases le_or_gt (j + 1) i with hji | hij
  · exact (ht.1.trans_le (hpj ▸ hp_mono hji)).false
  · exact (ht.2.trans_le (hpj ▸ hp_mono hij)).false

private lemma abs_intervalIntegral_le_of_monotone_subinterval {f f' : ℝ → ℝ} {c d M : ℝ}
    (hcd : c ≤ d) (hf_cont : ContinuousOn f (Set.Icc c d))
    (hf_bound : ∀ t ∈ Set.Icc c d, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo c d, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume c d)
    (hsign : (∀ t ∈ Set.Ioo c d, 0 ≤ f' t) ∨ (∀ t ∈ Set.Ioo c d, f' t ≤ 0)) :
    ∫ t in c..d, |f' t| ≤ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg (f c)).trans (hf_bound c (Set.left_mem_Icc.2 hcd))
  rcases hcd.eq_or_lt with rfl | hlt
  · simp; linarith
  have hsub_int : ∫ t in c..d, f' t = f d - f c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hf_cont hf_deriv hf'_int
  have hfd : |f d| ≤ M := hf_bound d (Set.right_mem_Icc.2 hcd)
  have hfc : |f c| ≤ M := hf_bound c (Set.left_mem_Icc.2 hcd)
  rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
  rcases hsign with hpos | hneg
  · have hcongr : ∫ t in Set.Ioo c d, |f' t| = ∫ t in Set.Ioo c d, f' t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ abs_of_nonneg (hpos t ht)
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd, hsub_int]
    linarith [le_abs_self (f d), neg_le_abs (f c)]
  · have hcongr : ∫ t in Set.Ioo c d, |f' t| = ∫ t in Set.Ioo c d, -f' t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ abs_of_nonpos (hneg t ht)
    rw [hcongr, integral_neg, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hcd, hsub_int]
    linarith [le_abs_self (f c), neg_le_abs (f d)]

private lemma eVariationOn_Icc_le_of_monotone_subinterval {f f' : ℝ → ℝ} {c d M : ℝ}
    (hcd : c ≤ d) (hf_cont : ContinuousOn f (Set.Icc c d))
    (hf_bound : ∀ t ∈ Set.Icc c d, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo c d, HasDerivAt f (f' t) t)
    (hsign : (∀ t ∈ Set.Ioo c d, 0 ≤ f' t) ∨ (∀ t ∈ Set.Ioo c d, f' t ≤ 0)) :
    eVariationOn f (Set.Icc c d) ≤ ENNReal.ofReal (2 * M) := by
  have hfc : |f c| ≤ M := hf_bound c (Set.left_mem_Icc.2 hcd)
  have hfd : |f d| ≤ M := hf_bound d (Set.right_mem_Icc.2 hcd)
  rcases hsign with hpos | hneg
  · have hmono : MonotoneOn f (Set.Icc c d) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c d) (f' := f') hf_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hf_deriv t ht).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact hpos t ht
    have heq := hmono.eVariationOn_eq (Set.left_mem_Icc.2 hcd) (Set.right_mem_Icc.2 hcd)
    rw [Set.inter_self] at heq
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f d), neg_le_abs (f c)])
  · have hmono_neg : MonotoneOn (-f) (Set.Icc c d) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c d) (f' := -f') hf_cont.neg ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hf_deriv t ht).neg).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact neg_nonneg.2 (hneg t ht)
    have heq_neg := hmono_neg.eVariationOn_eq (Set.left_mem_Icc.2 hcd) (Set.right_mem_Icc.2 hcd)
    rw [Set.inter_self] at heq_neg
    have hvar : eVariationOn f (Set.Icc c d) = eVariationOn (-f) (Set.Icc c d) := by
      simp only [eVariationOn, Pi.neg_apply]
      congr 1 with p
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [edist_dist, Real.dist_eq, abs_sub_comm]
    rw [hvar, heq_neg]
    exact ENNReal.ofReal_le_ofReal (by
      simp only [Pi.neg_apply, sub_neg_eq_add]
      linarith [le_abs_self (f c), neg_le_abs (f d)])

end Helpers

/-! ### Compact interval $L^1$ derivative bounds -/

namespace MeasureTheory

/-- If `f` is continuous on `[a, b]`, bounded by `M` in absolute value, and differentiable on
`(a, b)` with integrable derivative factoring as `f' t = w t * P.eval t` for `w t ≥ 0` and a
real polynomial `P`, then `∫ t in a..b, |f' t| ≤ 2 * ((P.natDegree : ℝ) + 1) * M`. -/
theorem intervalIntegral_abs_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioo a b, f' t = w t * P.eval t) :
    ∫ t in a..b, |f' t| ≤ 2 * ((P.natDegree : ℝ) + 1) * M := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    positivity
  by_cases hP : P = 0
  · have hzero : ∫ t in a..b, |f' t| = 0 := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ t in Set.Ioo a b, |f' t| = ∫ _ in Set.Ioo a b, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          simp [hf'_eq t ht, hP]
      rw [hcongr, integral_zero]
    rw [hzero]
    positivity
  obtain ⟨k, p, hk, hp_mono, hp0, hpk, hpart⟩ := exists_root_partition_of_lt hlt hP
  have hbound_sub : ∀ i ∈ Finset.range (k + 1), ∫ t in p i..p (i + 1), |f' t| ≤ 2 * M := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨hpi_lt, hsign⟩ := hpart i hi
    have hIcc_sub : Set.Icc (p i) (p (i + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hp0 ▸ hp_mono (Nat.zero_le i)) (hpk ▸ hp_mono hi)
    have hIoo_sub : Set.Ioo (p i) (p (i + 1)) ⊆ Set.Ioo a b :=
      Set.Ioo_subset_Ioo (hp0 ▸ hp_mono (Nat.zero_le i)) (hpk ▸ hp_mono hi)
    have hint_sub : IntervalIntegrable f' volume (p i) (p (i + 1)) :=
      hf'_int.mono_set (Set.uIcc_subset_uIcc
        (Set.uIcc_of_le hab ▸ hIcc_sub (Set.left_mem_Icc.2 hpi_lt.le))
        (Set.uIcc_of_le hab ▸ hIcc_sub (Set.right_mem_Icc.2 hpi_lt.le)))
    have hf'_sign : (∀ t ∈ Set.Ioo (p i) (p (i + 1)), 0 ≤ f' t) ∨
        (∀ t ∈ Set.Ioo (p i) (p (i + 1)), f' t ≤ 0) := by
      rcases hsign with hpos | hneg
      · left
        intro t ht
        rw [hf'_eq t (hIoo_sub ht)]
        exact mul_nonneg (hw_nonneg t (hIoo_sub ht)) (hpos t ht).le
      · right
        intro t ht
        rw [hf'_eq t (hIoo_sub ht)]
        exact mul_nonpos_of_nonneg_of_nonpos (hw_nonneg t (hIoo_sub ht)) (hneg t ht).le
    exact abs_intervalIntegral_le_of_monotone_subinterval hpi_lt.le
      (hf_cont.mono hIcc_sub) (fun t ht ↦ hf_bound t (hIcc_sub ht))
      (fun t ht ↦ hf_deriv t (hIoo_sub ht)) hint_sub hf'_sign
  have hsum : ∑ i ∈ Finset.range (k + 1), ∫ t in p i..p (i + 1), |f' t| =
      ∫ t in a..b, |f' t| := by
    have hadj : ∀ i < k + 1, IntervalIntegrable (fun t ↦ |f' t|) volume (p i) (p (i + 1)) := by
      intro i hi
      have hIcc_sub : Set.Icc (p i) (p (i + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hp0 ▸ hp_mono (Nat.zero_le i)) (hpk ▸ hp_mono hi)
      exact hf'_int.abs.mono_set (Set.uIcc_subset_uIcc
        (Set.uIcc_of_le hab ▸ hIcc_sub (Set.left_mem_Icc.2 (hp_mono (Nat.le_succ i))))
        (Set.uIcc_of_le hab ▸ hIcc_sub (Set.right_mem_Icc.2 (hp_mono (Nat.le_succ i)))))
    simpa only [hp0, hpk] using intervalIntegral.sum_integral_adjacent_intervals hadj
  calc ∫ t in a..b, |f' t|
      = ∑ i ∈ Finset.range (k + 1), ∫ t in p i..p (i + 1), |f' t| := hsum.symm
    _ ≤ ∑ _ ∈ Finset.range (k + 1), (2 * M) := Finset.sum_le_sum hbound_sub
    _ = 2 * ((k : ℝ) + 1) * M := by simp; ring
    _ ≤ 2 * ((P.natDegree : ℝ) + 1) * M := by
        have hk_real : (k : ℝ) ≤ P.natDegree := Nat.cast_le.2 hk
        nlinarith

/-- Degree-upper-bound form of `MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial`:
if `P.natDegree ≤ d`, then `∫ t in a..b, |f' t| ≤ 2 * ((d : ℝ) + 1) * M`. -/
theorem intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a b M : ℝ} {d : ℕ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioo a b, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    ∫ t in a..b, |f' t| ≤ 2 * ((d : ℝ) + 1) * M := by
  refine (intervalIntegral_abs_le_of_deriv_eq_mul_polynomial hab hM hf_cont hf_bound hf_deriv
    hf'_int hw_nonneg hf'_eq).trans ?_
  have hd_real : (P.natDegree : ℝ) ≤ d := Nat.cast_le.2 hd
  nlinarith

/-- Closed-interval set-integral version of
`MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial`. -/
theorem setIntegral_abs_Icc_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioo a b, f' t = w t * P.eval t) :
    ∫ t in Set.Icc a b, |f' t| ≤ 2 * ((P.natDegree : ℝ) + 1) * M := by
  rw [integral_Icc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_abs_le_of_deriv_eq_mul_polynomial hab hM hf_cont hf_bound hf_deriv
    hf'_int hw_nonneg hf'_eq

/-- Degree-upper-bound closed-interval set-integral version of
`MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le`. -/
theorem setIntegral_abs_Icc_le_of_deriv_eq_mul_polynomial_le {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a b M : ℝ} {d : ℕ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioo a b, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    ∫ t in Set.Icc a b, |f' t| ≤ 2 * ((d : ℝ) + 1) * M := by
  rw [integral_Icc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le hab hM hf_cont hf_bound hf_deriv
    hf'_int hw_nonneg hf'_eq hd

/-- Open-interval set-integral version of
`MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial`. -/
theorem setIntegral_abs_Ioo_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioo a b, f' t = w t * P.eval t) :
    ∫ t in Set.Ioo a b, |f' t| ≤ 2 * ((P.natDegree : ℝ) + 1) * M := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_abs_le_of_deriv_eq_mul_polynomial hab hM hf_cont hf_bound hf_deriv
    hf'_int hw_nonneg hf'_eq

/-- Degree-upper-bound open-interval set-integral version of
`MeasureTheory.intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le`. -/
theorem setIntegral_abs_Ioo_le_of_deriv_eq_mul_polynomial_le {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a b M : ℝ} {d : ℕ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioo a b, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    ∫ t in Set.Ioo a b, |f' t| ≤ 2 * ((d : ℝ) + 1) * M := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le hab hM hf_cont hf_bound hf_deriv
    hf'_int hw_nonneg hf'_eq hd

/-! ### Jordan total variation on compact intervals -/

/-- If `f` is continuous on `[a, b]`, bounded by `M` in absolute value, and differentiable on
`(a, b)` with derivative `f' t = w t * P.eval t` for `w t ≥ 0` and a polynomial `P` with
`P.natDegree ≤ d`, then `eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * M)`. -/
theorem eVariationOn_Icc_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a b M : ℝ} {d : ℕ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hw_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioo a b, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * M) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Set.Icc_self, eVariationOn.subsingleton _ Set.subsingleton_singleton]
    exact bot_le
  by_cases hP : P = 0
  · have hpos : ∀ t ∈ Set.Ioo a b, 0 ≤ f' t := fun t ht ↦ by simp [hf'_eq t ht, hP]
    refine (eVariationOn_Icc_le_of_monotone_subinterval hab hf_cont hf_bound hf_deriv
      (Or.inl hpos)).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  obtain ⟨k, p, hk, hp_mono, hp0, hpk, hpart⟩ := exists_root_partition_of_lt hlt hP
  have hsum : ∑ i ∈ Finset.range (k + 1), eVariationOn f (Set.Icc (p i) (p (i + 1))) =
      eVariationOn f (Set.Icc a b) := by
    simpa only [hp0, hpk] using eVariationOn.sum' f hp_mono (n := k + 1)
  have hsub_le : ∀ i ∈ Finset.range (k + 1),
      eVariationOn f (Set.Icc (p i) (p (i + 1))) ≤ ENNReal.ofReal (2 * M) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨hpi_lt, hsign⟩ := hpart i hi
    have hIcc_sub : Set.Icc (p i) (p (i + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hp0 ▸ hp_mono (Nat.zero_le i)) (hpk ▸ hp_mono hi)
    have hIoo_sub : Set.Ioo (p i) (p (i + 1)) ⊆ Set.Ioo a b :=
      Set.Ioo_subset_Ioo (hp0 ▸ hp_mono (Nat.zero_le i)) (hpk ▸ hp_mono hi)
    have hf'_sign : (∀ t ∈ Set.Ioo (p i) (p (i + 1)), 0 ≤ f' t) ∨
        (∀ t ∈ Set.Ioo (p i) (p (i + 1)), f' t ≤ 0) := by
      rcases hsign with hpos | hneg
      · left
        intro t ht
        rw [hf'_eq t (hIoo_sub ht)]
        exact mul_nonneg (hw_nonneg t (hIoo_sub ht)) (hpos t ht).le
      · right
        intro t ht
        rw [hf'_eq t (hIoo_sub ht)]
        exact mul_nonpos_of_nonneg_of_nonpos (hw_nonneg t (hIoo_sub ht)) (hneg t ht).le
    exact eVariationOn_Icc_le_of_monotone_subinterval hpi_lt.le
      (hf_cont.mono hIcc_sub) (fun t ht ↦ hf_bound t (hIcc_sub ht))
      (fun t ht ↦ hf_deriv t (hIoo_sub ht)) hf'_sign
  calc eVariationOn f (Set.Icc a b)
      = ∑ i ∈ Finset.range (k + 1), eVariationOn f (Set.Icc (p i) (p (i + 1))) := hsum.symm
    _ ≤ ∑ _ ∈ Finset.range (k + 1), ENNReal.ofReal (2 * M) := Finset.sum_le_sum hsub_le
    _ = ((k + 1 : ℕ) : ENNReal) * ENNReal.ofReal (2 * M) := by simp
    _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (2 * M)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * M) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hk_le_d : (k : ℝ) ≤ d := Nat.cast_le.2 (hk.trans hd)
        push_cast
        nlinarith

/-- Under the polynomial-sign factorization hypotheses on `[a, b]`, `f` has bounded variation
on `Set.Icc a b`. -/
theorem boundedVariationOn_Icc_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hw_nonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioo a b, f' t = w t * P.eval t) :
    BoundedVariationOn f (Set.Icc a b) := by
  have hM : 0 ≤ M := (abs_nonneg (f a)).trans (hf_bound a (Set.left_mem_Icc.2 hab))
  exact ne_of_lt ((eVariationOn_Icc_le_of_deriv_eq_mul_polynomial hab hM hf_cont hf_bound hf_deriv
    hw_nonneg hf'_eq le_rfl).trans_lt ENNReal.ofReal_lt_top)

/-! ### Ray $[a, \infty)$ and whole-line $\mathbb{R}$ integrability and variation bounds -/

/-- If `f` is continuous and bounded by `M` on `[a, ∞)`, differentiable on `(a, ∞)` with locally
integrable derivative factoring as `f' t = w t * P.eval t` for `w t ≥ 0` and a polynomial `P`,
then `f'` is integrable on `Set.Ici a`. -/
theorem integrableOn_Ici_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a M : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici a))
    (hf_bound : ∀ t ∈ Set.Ici a, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt f (f' t) t)
    (hf'_int : ∀ b ≥ a, IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioi a, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioi a, f' t = w t * P.eval t) :
    IntegrableOn f' (Set.Ici a) volume := by
  have hM : 0 ≤ M := (abs_nonneg (f a)).trans (hf_bound a (Set.mem_Ici.2 le_rfl))
  have hIoi : IntegrableOn f' (Set.Ioi a) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * ((P.natDegree : ℝ) + 1) * M)
      a (fun b ↦ ?_) tendsto_id ?_
    · by_cases hba : b ≤ a
      · simp [Set.Ioc_eq_empty_of_le hba]
      · exact (hf'_int b (not_le.1 hba).le).1
    · refine eventually_atTop.2 ⟨a, fun b hb ↦ ?_⟩
      simp only [Real.norm_eq_abs]
      exact intervalIntegral_abs_le_of_deriv_eq_mul_polynomial hb hM
        (hf_cont.mono Set.Icc_subset_Ici_self)
        (fun t ht ↦ hf_bound t (Set.Icc_subset_Ici_self ht))
        (fun t ht ↦ hf_deriv t (Set.Ioo_subset_Ioi_self ht))
        (hf'_int b hb)
        (fun t ht ↦ hw_nonneg t (Set.Ioo_subset_Ioi_self ht))
        (fun t ht ↦ hf'_eq t (Set.Ioo_subset_Ioi_self ht))
  exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hIoi

/-- If `f` satisfies the polynomial-sign factorization hypotheses on `[a, ∞)` with
`P.natDegree ≤ d`, then `∫ t in Set.Ici a, |f' t| ≤ 2 * ((d : ℝ) + 1) * M`. -/
theorem setIntegral_abs_Ici_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a M : ℝ} {d : ℕ}
    (hf_cont : ContinuousOn f (Set.Ici a))
    (hf_bound : ∀ t ∈ Set.Ici a, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt f (f' t) t)
    (hf'_int : ∀ b ≥ a, IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioi a, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioi a, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    ∫ t in Set.Ici a, |f' t| ≤ 2 * ((d : ℝ) + 1) * M := by
  have hM : 0 ≤ M := (abs_nonneg (f a)).trans (hf_bound a (Set.mem_Ici.2 le_rfl))
  have hint : IntegrableOn f' (Set.Ici a) volume :=
    integrableOn_Ici_of_deriv_eq_mul_polynomial hf_cont hf_bound hf_deriv hf'_int hw_nonneg hf'_eq
  have hint_abs : IntegrableOn (fun t ↦ |f' t|) (Set.Ioi a) volume := by
    have hnorm := (hint.mono_set Set.Ioi_subset_Ici_self).norm
    simpa only [IntegrableOn, Real.norm_eq_abs] using hnorm
  have htend : Tendsto (fun b : ℝ ↦ ∫ t in a..b, |f' t|) atTop (𝓝 (∫ t in Set.Ioi a, |f' t|)) :=
    intervalIntegral_tendsto_integral_Ioi a hint_abs tendsto_id
  have hbound : ∀ᶠ b in atTop, ∫ t in a..b, |f' t| ≤ 2 * ((d : ℝ) + 1) * M := by
    refine eventually_atTop.2 ⟨a, fun b hb ↦ ?_⟩
    exact intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le hb hM
      (hf_cont.mono Set.Icc_subset_Ici_self)
      (fun t ht ↦ hf_bound t (Set.Icc_subset_Ici_self ht))
      (fun t ht ↦ hf_deriv t (Set.Ioo_subset_Ioi_self ht))
      (hf'_int b hb)
      (fun t ht ↦ hw_nonneg t (Set.Ioo_subset_Ioi_self ht))
      (fun t ht ↦ hf'_eq t (Set.Ioo_subset_Ioi_self ht)) hd
  rw [integral_Ici_eq_integral_Ioi]
  exact le_of_tendsto htend hbound

/-- Norm formulation of `MeasureTheory.setIntegral_abs_Ici_le_of_deriv_eq_mul_polynomial`. -/
theorem setIntegral_norm_Ici_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a M : ℝ} {d : ℕ}
    (hf_cont : ContinuousOn f (Set.Ici a))
    (hf_bound : ∀ t ∈ Set.Ici a, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt f (f' t) t)
    (hf'_int : ∀ b ≥ a, IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t ∈ Set.Ioi a, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioi a, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    ∫ t in Set.Ici a, ‖f' t‖ ≤ 2 * ((d : ℝ) + 1) * M := by
  simpa only [Real.norm_eq_abs] using
    setIntegral_abs_Ici_le_of_deriv_eq_mul_polynomial hf_cont hf_bound hf_deriv hf'_int
      hw_nonneg hf'_eq hd

/-- If `f` is continuous and bounded by `M` on `ℝ`, differentiable everywhere with locally
integrable derivative factoring as `f' t = w t * P.eval t` for `w t ≥ 0` and a polynomial `P`,
then `f'` is integrable on `ℝ`. -/
theorem integrable_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ} {P : Polynomial ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bound : ∀ t : ℝ, |f t| ≤ M)
    (hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'_int : ∀ a b : ℝ, IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t : ℝ, 0 ≤ w t)
    (hf'_eq : ∀ t : ℝ, f' t = w t * P.eval t) :
    Integrable f' volume := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bound 0)
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine integrable_of_intervalIntegral_norm_bounded (a := fun n : ℕ ↦ -(n : ℝ))
    (b := fun n : ℕ ↦ (n : ℝ)) (2 * ((P.natDegree : ℝ) + 1) * M)
    (fun n ↦ (hf'_int (-(n : ℝ)) (n : ℝ)).1) ha hb (Eventually.of_forall fun n ↦ ?_)
  have hle : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [Real.norm_eq_abs]
  exact intervalIntegral_abs_le_of_deriv_eq_mul_polynomial hle hM hf_cont.continuousOn
    (fun t _ ↦ hf_bound t) (fun t _ ↦ hf_deriv t) (hf'_int (-(n : ℝ)) (n : ℝ))
    (fun t _ ↦ hw_nonneg t) (fun t _ ↦ hf'_eq t)

/-- If `f` satisfies the polynomial-sign factorization hypotheses on `ℝ` with `P.natDegree ≤ d`,
then `∫ t, |f' t| ≤ 2 * ((d : ℝ) + 1) * M`. -/
theorem integral_abs_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ} {P : Polynomial ℝ} {M : ℝ}
    {d : ℕ} (hf_cont : Continuous f) (hf_bound : ∀ t : ℝ, |f t| ≤ M)
    (hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'_int : ∀ a b : ℝ, IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t : ℝ, 0 ≤ w t)
    (hf'_eq : ∀ t : ℝ, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    ∫ t, |f' t| ≤ 2 * ((d : ℝ) + 1) * M := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bound 0)
  have hint : Integrable f' volume :=
    integrable_of_deriv_eq_mul_polynomial hf_cont hf_bound hf_deriv hf'_int hw_nonneg hf'_eq
  have hint_abs : Integrable (fun t ↦ |f' t|) volume := by
    simpa only [Real.norm_eq_abs] using hint.norm
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun n : ℕ ↦ ∫ t in -(n : ℝ)..(n : ℝ), |f' t|) atTop (𝓝 (∫ t, |f' t|)) :=
    intervalIntegral_tendsto_integral (a := fun n : ℕ ↦ -(n : ℝ))
      (b := fun n : ℕ ↦ (n : ℝ)) hint_abs ha hb
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have hle : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact intervalIntegral_abs_le_of_deriv_eq_mul_polynomial_le hle hM hf_cont.continuousOn
    (fun t _ ↦ hf_bound t) (fun t _ ↦ hf_deriv t) (hf'_int (-(n : ℝ)) (n : ℝ))
    (fun t _ ↦ hw_nonneg t) (fun t _ ↦ hf'_eq t) hd

/-- Norm formulation of `MeasureTheory.integral_abs_le_of_deriv_eq_mul_polynomial`. -/
theorem integral_norm_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ} {P : Polynomial ℝ} {M : ℝ}
    {d : ℕ} (hf_cont : Continuous f) (hf_bound : ∀ t : ℝ, |f t| ≤ M)
    (hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'_int : ∀ a b : ℝ, IntervalIntegrable f' volume a b)
    (hw_nonneg : ∀ t : ℝ, 0 ≤ w t)
    (hf'_eq : ∀ t : ℝ, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    ∫ t, ‖f' t‖ ≤ 2 * ((d : ℝ) + 1) * M := by
  simpa only [Real.norm_eq_abs] using
    integral_abs_le_of_deriv_eq_mul_polynomial hf_cont hf_bound hf_deriv hf'_int hw_nonneg
      hf'_eq hd

/-- Ray total-variation bound `eVariationOn f (Set.Ici a) ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * M)`
under the polynomial-sign factorization hypotheses on `[a, ∞)`. -/
theorem eVariationOn_Ici_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a M : ℝ} {d : ℕ}
    (hf_cont : ContinuousOn f (Set.Ici a))
    (hf_bound : ∀ t ∈ Set.Ici a, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt f (f' t) t)
    (hw_nonneg : ∀ t ∈ Set.Ioi a, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioi a, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    eVariationOn f (Set.Ici a) ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * M) := by
  have hM : 0 ≤ M := (abs_nonneg (f a)).trans (hf_bound a (Set.mem_Ici.2 le_rfl))
  rw [eVariationOn.eq_biSup_inter_Icc]
  simp only [Set.mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
  intro c b hc hb hcb
  have hsub_Icc : Set.Icc c b ⊆ Set.Ici a := (Set.Icc_subset_Ici_iff hcb).2 hc
  have hsub_Ioo : Set.Ioo c b ⊆ Set.Ioi a := fun _ ht ↦ hc.trans_lt ht.1
  have hinter : Set.Ici a ∩ Set.Icc c b = Set.Icc c b := Set.inter_eq_right.2 hsub_Icc
  rw [hinter]
  exact eVariationOn_Icc_le_of_deriv_eq_mul_polynomial hcb hM (hf_cont.mono hsub_Icc)
    (fun t ht ↦ hf_bound t (hsub_Icc ht))
    (fun t ht ↦ hf_deriv t (hsub_Ioo ht))
    (fun t ht ↦ hw_nonneg t (hsub_Ioo ht))
    (fun t ht ↦ hf'_eq t (hsub_Ioo ht)) hd

/-- Bounded variation on `Set.Ici a` under the polynomial-sign factorization hypotheses. -/
theorem boundedVariationOn_Ici_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {a M : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici a))
    (hf_bound : ∀ t ∈ Set.Ici a, |f t| ≤ M)
    (hf_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt f (f' t) t)
    (hw_nonneg : ∀ t ∈ Set.Ioi a, 0 ≤ w t)
    (hf'_eq : ∀ t ∈ Set.Ioi a, f' t = w t * P.eval t) :
    BoundedVariationOn f (Set.Ici a) :=
  ne_of_lt ((eVariationOn_Ici_le_of_deriv_eq_mul_polynomial hf_cont hf_bound hf_deriv hw_nonneg
    hf'_eq le_rfl).trans_lt ENNReal.ofReal_lt_top)

/-- Whole-line total-variation bound
`eVariationOn f Set.univ ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * M)` under the polynomial-sign
factorization hypotheses on `ℝ`. -/
theorem eVariationOn_univ_le_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {M : ℝ} {d : ℕ}
    (hf_cont : Continuous f) (hf_bound : ∀ t : ℝ, |f t| ≤ M)
    (hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hw_nonneg : ∀ t : ℝ, 0 ≤ w t)
    (hf'_eq : ∀ t : ℝ, f' t = w t * P.eval t)
    (hd : P.natDegree ≤ d) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * M) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bound 0)
  rw [eVariationOn.eq_biSup_inter_Icc]
  simp only [Set.mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
  intro a b _ _ hab
  rw [Set.univ_inter]
  exact eVariationOn_Icc_le_of_deriv_eq_mul_polynomial hab hM hf_cont.continuousOn
    (fun t _ ↦ hf_bound t) (fun t _ ↦ hf_deriv t) (fun t _ ↦ hw_nonneg t)
    (fun t _ ↦ hf'_eq t) hd

/-- Whole-line bounded variation on `Set.univ` under the polynomial-sign factorization
hypotheses. -/
theorem boundedVariationOn_univ_of_deriv_eq_mul_polynomial {f f' w : ℝ → ℝ}
    {P : Polynomial ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bound : ∀ t : ℝ, |f t| ≤ M)
    (hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hw_nonneg : ∀ t : ℝ, 0 ≤ w t)
    (hf'_eq : ∀ t : ℝ, f' t = w t * P.eval t) :
    BoundedVariationOn f Set.univ :=
  ne_of_lt ((eVariationOn_univ_le_of_deriv_eq_mul_polynomial hf_cont hf_bound hf_deriv hw_nonneg
    hf'_eq le_rfl).trans_lt ENNReal.ofReal_lt_top)

/-! ### Non-vacuity and exact sharpness witnesses -/

section Witnesses

private lemma hasDerivAt_div_one_add_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2)) ((1 - t ^ 2) / (1 + t ^ 2) ^ 2) t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_id' t).div (((hasDerivAt_pow 2 t).const_add 1)) hden
  refine h.congr_deriv ?_
  ring

private lemma continuous_div_one_add_sq :
    Continuous fun t : ℝ ↦ t / (1 + t ^ 2) :=
  continuous_id.div (continuous_const.add (continuous_id.pow 2))
    fun t ↦ (by positivity : 0 < 1 + t ^ 2).ne'

private lemma intervalIntegrable_deriv_div_one_add_sq (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) / (1 + t ^ 2) ^ 2) volume a b := by
  refine Continuous.intervalIntegrable ?_ a b
  exact (continuous_const.sub (continuous_id.pow 2)).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2)
    fun t ↦ (by positivity : 0 < (1 + t ^ 2) ^ 2).ne'

private lemma natDegree_one_sub_X_sq :
    (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
  have hlt : (1 : Polynomial ℝ).natDegree < (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
    simp
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt]
  simp

private lemma natDegree_chebyshevThree_deriv :
    (Polynomial.C 12 * Polynomial.X ^ 2 - Polynomial.C 3 : Polynomial ℝ).natDegree = 2 := by
  have hlt : (Polynomial.C 3 : Polynomial ℝ).natDegree <
      (Polynomial.C 12 * Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (by norm_num)]
    simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
    Polynomial.natDegree_C_mul (by norm_num)]
  simp

private lemma abs_div_one_add_sq_le (t : ℝ) : |t / (1 + t ^ 2)| ≤ 1 / 2 := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

private lemma abs_chebyshevThree_le_one {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |4 * t ^ 3 - 3 * t| ≤ 1 := by
  have hsq_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hpol : (4 * t ^ 3 - 3 * t) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (4 * t ^ 2 - 1)]
  exact (sq_le_one_iff_abs_le_one _).1 hpol

private lemma hasDerivAt_chebyshevThree (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3 - 3 * x) (12 * t ^ 2 - 3) t := by
  have h := ((hasDerivAt_pow 3 t).const_mul 4).sub ((hasDerivAt_id' t).const_mul 3)
  refine h.congr_deriv ?_
  ring

/-- Non-vacuity witness on `[0, ∞)`: the derivative of `t ↦ t / (1 + t ^ 2)` factors as
`(1 + t ^ 2)⁻¹ ^ 2 * (1 - t ^ 2)` and is integrable on `Set.Ici 0`. -/
theorem integrableOn_Ici_deriv_div_one_add_sq :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) / (1 + t ^ 2) ^ 2) (Set.Ici 0) volume :=
  integrableOn_Ici_of_deriv_eq_mul_polynomial
    (f := fun t : ℝ ↦ t / (1 + t ^ 2))
    (w := fun t : ℝ ↦ 1 / (1 + t ^ 2) ^ 2)
    (P := 1 - Polynomial.X ^ 2)
    (M := 1 / 2) continuous_div_one_add_sq.continuousOn
    (fun t _ ↦ abs_div_one_add_sq_le t)
    (fun t _ ↦ hasDerivAt_div_one_add_sq t)
    (fun b _ ↦ intervalIntegrable_deriv_div_one_add_sq 0 b)
    (fun t _ ↦ by positivity)
    (fun t _ ↦ by simp [div_eq_mul_inv]; ring)

/-- Explicit ray $L^1$ bound for the rational witness `t ↦ t / (1 + t ^ 2)` on `[0, ∞)`,
giving `∫ t in Set.Ici 0, |(1 - t ^ 2) / (1 + t ^ 2) ^ 2| ≤ 3`. -/
theorem setIntegral_abs_Ici_deriv_div_one_add_sq_le :
    ∫ t in Set.Ici (0 : ℝ), |(1 - t ^ 2) / (1 + t ^ 2) ^ 2| ≤ 3 := by
  have hle := setIntegral_abs_Ici_le_of_deriv_eq_mul_polynomial
    (f := fun t : ℝ ↦ t / (1 + t ^ 2))
    (f' := fun t : ℝ ↦ (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
    (w := fun t : ℝ ↦ 1 / (1 + t ^ 2) ^ 2)
    (P := 1 - Polynomial.X ^ 2)
    (a := 0) (M := 1 / 2) (d := 2) continuous_div_one_add_sq.continuousOn
    (fun t _ ↦ abs_div_one_add_sq_le t)
    (fun t _ ↦ hasDerivAt_div_one_add_sq t)
    (fun b _ ↦ intervalIntegrable_deriv_div_one_add_sq 0 b)
    (fun t _ ↦ by positivity)
    (fun t _ ↦ by simp [div_eq_mul_inv]; ring) natDegree_one_sub_X_sq.le
  norm_num at hle
  exact hle

/-- Exact-equality Chebyshev cubic witness on `[-1, 1]`: for `f t = 4 * t ^ 3 - 3 * t`,
`M = 1`, and `P = 12 * X ^ 2 - 3` (`natDegree = 2`), the bound `2 * ((2 : ℝ) + 1) * 1 = 6` is
attained with equality: `∫ t in (-1 : ℝ)..1, |12 * t ^ 2 - 3| = 6`. -/
theorem intervalIntegral_abs_deriv_chebyshevThree_eq :
    ∫ t in (-1 : ℝ)..1, |12 * t ^ 2 - 3| = 2 * ((2 : ℝ) + 1) * 1 := by
  have hf'_cont : Continuous fun t : ℝ ↦ 12 * t ^ 2 - 3 := by fun_prop
  have habs_cont : Continuous fun t : ℝ ↦ |12 * t ^ 2 - 3| := hf'_cont.abs
  have h1 : ∫ t in (-1 : ℝ)..(-1 / 2 : ℝ), |12 * t ^ 2 - 3| = 2 := by
    have hle : (-1 : ℝ) ≤ -1 / 2 := by norm_num
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Set.Ioo (-1 : ℝ) (-1 / 2), |12 * t ^ 2 - 3| =
        ∫ t in Set.Ioo (-1 : ℝ) (-1 / 2), 12 * t ^ 2 - 3 :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ abs_of_nonneg (by nlinarith [ht.1, ht.2])
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_chebyshevThree t) (hf'_cont.intervalIntegrable _ _)]
    norm_num
  have h2 : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |12 * t ^ 2 - 3| = 2 := by
    have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Set.Ioo (-1 / 2 : ℝ) (1 / 2), |12 * t ^ 2 - 3| =
        ∫ t in Set.Ioo (-1 / 2 : ℝ) (1 / 2), -(12 * t ^ 2 - 3) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ abs_of_nonpos (by nlinarith [ht.1, ht.2])
    rw [hcongr, integral_neg, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_chebyshevThree t) (hf'_cont.intervalIntegrable _ _)]
    norm_num
  have h3 : ∫ t in (1 / 2 : ℝ)..1, |12 * t ^ 2 - 3| = 2 := by
    have hle : (1 / 2 : ℝ) ≤ 1 := by norm_num
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Set.Ioo (1 / 2 : ℝ) 1, |12 * t ^ 2 - 3| =
        ∫ t in Set.Ioo (1 / 2 : ℝ) 1, 12 * t ^ 2 - 3 :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ abs_of_nonneg (by nlinarith [ht.1, ht.2])
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_chebyshevThree t) (hf'_cont.intervalIntegrable _ _)]
    norm_num
  have hsplit1 : ∫ t in (-1 : ℝ)..1, |12 * t ^ 2 - 3| =
      (∫ t in (-1 : ℝ)..(-1 / 2 : ℝ), |12 * t ^ 2 - 3|) +
        ∫ t in (-1 / 2 : ℝ)..1, |12 * t ^ 2 - 3| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (habs_cont.intervalIntegrable _ _) (habs_cont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ t in (-1 / 2 : ℝ)..1, |12 * t ^ 2 - 3| =
      (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |12 * t ^ 2 - 3|) +
        ∫ t in (1 / 2 : ℝ)..1, |12 * t ^ 2 - 3| :=
    (intervalIntegral.integral_add_adjacent_intervals
      (habs_cont.intervalIntegrable _ _) (habs_cont.intervalIntegrable _ _)).symm
  rw [hsplit1, hsplit2, h1, h2, h3]
  norm_num

/-- Exact-equality total variation for the Chebyshev cubic witness `4 * t ^ 3 - 3 * t` on
`[-1, 1]`, attaining `eVariationOn f (Set.Icc (-1) 1) = ENNReal.ofReal (2 * ((2 : ℝ) + 1) * 1)`. -/
theorem eVariationOn_chebyshevThree_Icc_eq :
    eVariationOn (fun t : ℝ ↦ 4 * t ^ 3 - 3 * t) (Set.Icc (-1) 1) =
      ENNReal.ofReal (2 * ((2 : ℝ) + 1) * 1) := by
  let f : ℝ → ℝ := fun t ↦ 4 * t ^ 3 - 3 * t
  have hupper : eVariationOn f (Set.Icc (-1) 1) ≤ ENNReal.ofReal (2 * ((2 : ℝ) + 1) * 1) := by
    refine eVariationOn_Icc_le_of_deriv_eq_mul_polynomial
      (f' := fun t : ℝ ↦ 12 * t ^ 2 - 3)
      (w := fun _ : ℝ ↦ 1)
      (P := Polynomial.C 12 * Polynomial.X ^ 2 - Polynomial.C 3)
      (a := -1) (b := 1) (M := 1) (d := 2) (by norm_num) zero_le_one
      (by fun_prop) (fun t ht ↦ abs_chebyshevThree_le_one ht)
      (fun t _ ↦ hasDerivAt_chebyshevThree t) (fun _ _ ↦ zero_le_one)
      (fun t _ ↦ by simp) natDegree_chebyshevThree_deriv.le
  refine le_antisymm hupper ?_
  have hadd1 : eVariationOn f (Set.Icc (-1) (-1 / 2)) + eVariationOn f (Set.Icc (-1 / 2) 1) =
      eVariationOn f (Set.Icc (-1) 1) := by
    simpa only [Set.univ_inter] using
      eVariationOn.Icc_add_Icc f (s := Set.univ) (a := -1) (b := -1 / 2) (c := 1)
        (by norm_num) (by norm_num) (Set.mem_univ _)
  have hadd2 : eVariationOn f (Set.Icc (-1 / 2) (1 / 2)) + eVariationOn f (Set.Icc (1 / 2) 1) =
      eVariationOn f (Set.Icc (-1 / 2) 1) := by
    simpa only [Set.univ_inter] using
      eVariationOn.Icc_add_Icc f (s := Set.univ) (a := -1 / 2) (b := 1 / 2) (c := 1)
        (by norm_num) (by norm_num) (Set.mem_univ _)
  have he1 : ENNReal.ofReal 2 ≤ eVariationOn f (Set.Icc (-1) (-1 / 2)) := by
    have hed := eVariationOn.edist_le f (x := (-1 : ℝ)) (y := (-1 / 2 : ℝ))
      (s := Set.Icc (-1) (-1 / 2)) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    rw [edist_dist, Real.dist_eq, show |(4 * (-1 : ℝ) ^ 3 - 3 * (-1)) -
      (4 * (-1 / 2 : ℝ) ^ 3 - 3 * (-1 / 2))| = 2 by norm_num] at hed
    exact hed
  have he2 : ENNReal.ofReal 2 ≤ eVariationOn f (Set.Icc (-1 / 2) (1 / 2)) := by
    have hed := eVariationOn.edist_le f (x := (-1 / 2 : ℝ)) (y := (1 / 2 : ℝ))
      (s := Set.Icc (-1 / 2) (1 / 2)) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    rw [edist_dist, Real.dist_eq, show |(4 * (-1 / 2 : ℝ) ^ 3 - 3 * (-1 / 2)) -
      (4 * (1 / 2 : ℝ) ^ 3 - 3 * (1 / 2))| = 2 by norm_num] at hed
    exact hed
  have he3 : ENNReal.ofReal 2 ≤ eVariationOn f (Set.Icc (1 / 2) 1) := by
    have hed := eVariationOn.edist_le f (x := (1 / 2 : ℝ)) (y := (1 : ℝ))
      (s := Set.Icc (1 / 2) 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    rw [edist_dist, Real.dist_eq, show |(4 * (1 / 2 : ℝ) ^ 3 - 3 * (1 / 2)) -
      (4 * (1 : ℝ) ^ 3 - 3 * 1)| = 2 by norm_num] at hed
    exact hed
  calc ENNReal.ofReal (2 * ((2 : ℝ) + 1) * 1)
      = ENNReal.ofReal 2 + (ENNReal.ofReal 2 + ENNReal.ofReal 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    _ ≤ eVariationOn f (Set.Icc (-1) (-1 / 2)) +
          (eVariationOn f (Set.Icc (-1 / 2) (1 / 2)) + eVariationOn f (Set.Icc (1 / 2) 1)) :=
        add_le_add he1 (add_le_add he2 he3)
    _ = eVariationOn f (Set.Icc (-1) 1) := by rw [hadd2, hadd1]

end Witnesses

end MeasureTheory
