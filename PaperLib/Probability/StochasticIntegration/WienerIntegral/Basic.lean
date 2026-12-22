module

public import TauCeti.Probability.BrownianMotion.TimeIntegral.Basic
public import TauCeti.Probability.Process.TimeMeasure

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Finance.SimpleStrategy.Refinement

/-!
# The Paley–Wiener–Zygmund Deterministic $L^2$ Integral and Gaussian Isometry

For a real pre-Brownian motion `B : ℝ≥0 → Ω → ℝ` under `P` and finite horizon `T : ℝ≥0`,
orthogonality of Brownian increments in `L²(P)` extends elementary step integrals uniquely from
interval indicators `indicatorConstLp 2 measurableSet_Ioc ...` to a real linear isometry
`IsPreBrownianReal.wienerIntegralL2 : Lp ℝ 2 (timeMeasure T) →ₗᵢ[ℝ] Lp ℝ 2 P` whose images are
jointly centered Gaussian with independence equivalent to `L²(timeMeasure T)` orthogonality.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2`: bundled Paley–Wiener–Zygmund real linear
  isometry `Lp ℝ 2 (timeMeasure T) →ₗᵢ[ℝ] Lp ℝ 2 P`.
* `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2_indicatorConstLp_Ioc_of_le`,
  `ProbabilityTheory.IsPreBrownianReal.eq_wienerIntegralL2_of_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsPreBrownianReal.existsUnique_wienerIntegralL2_clm`: indicator evaluation
  and continuous-linear uniqueness.
* `ProbabilityTheory.IsPreBrownianReal.norm_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.inner_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.integral_wienerIntegralL2_eq_zero`,
  `ProbabilityTheory.IsPreBrownianReal.covariance_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.variance_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2_zero`,
  `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2_const`,
  `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2_lpConst`,
  `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2_one`: isometry, moments, and constants.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.hasGaussianLaw_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.hasGaussianLaw_prod_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.indepFun_wienerIntegralL2_iff`: Gaussian laws and
  orthogonality–independence equivalence.

## References

* Christopher W. Curtis, David M. Bortz, *Weak-form Extended Dynamic Mode Decomposition*,
  arXiv:2607.25950 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

namespace IsPreBrownianReal

/-! ### Construction and uniqueness of the Paley–Wiener–Zygmund linear isometry -/

section Construction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma smul_indicatorConstLp_one (T : ℝ≥0) {s : Set ℝ≥0} (hs : MeasurableSet s) (c : ℝ) :
    c • indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) (1 : ℝ) =
      indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) c := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul c (indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hs)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hs)
      (hμs := measure_ne_top _ _) (c := c)] with x hx1 hx2 hx3
  rw [hx1, hx3]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx2]
  by_cases hxs : x ∈ s <;> simp [hxs]

private lemma dense_span_indicatorConstLp_Ioc (T : ℝ≥0) :
    (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) 1}).topologicalClosure = ⊤ := by
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro s (rfl | ⟨a, b, rfl⟩)
      · exact measurableSet_singleton 0
      · exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨x, hx0, hx⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨x, hx, hx0⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, m + 1, rfl⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge x
        refine ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans ?_⟩
        exact_mod_cast Nat.le_succ m
  have hfin : ∀ s ∈ S, timeMeasure T s ≠ ∞ := fun s _ ↦ measure_ne_top _ _
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  apply top_unique
  rw [← hd]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro g ⟨s, hs, rfl⟩
  rcases hs with rfl | ⟨a, b, rfl⟩
  · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := {0})
        (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 := by
      apply norm_eq_zero.mp
      simp [norm_indicatorConstLp, measureReal_def]
    rw [hz]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨a, b, rfl⟩

private lemma inner_toL2_sub_eq_zero (hB : IsPreBrownianReal B P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ⟪hB.toL2 b - hB.toL2 a, hB.toL2 d - hB.toL2 c⟫_ℝ = 0 := by
  simp only [inner_sub_left, inner_sub_right, hB.inner_toL2,
    min_eq_left (hab.trans (hbc.trans hcd)), min_eq_left (hbc.trans hcd),
    min_eq_left (hab.trans hbc), min_eq_left hbc]
  ring

private lemma norm_sum_smul_toL2_sub_sq (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Iic n)) (c : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range n, c j • (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T))‖ ^ 2 =
      ∑ j ∈ Finset.range n,
        c j ^ 2 * (((min (τ (j + 1)) T : ℝ≥0) : ℝ) - ((min (τ j) T : ℝ≥0) : ℝ)) := by
  have hstep (j : ℕ) (hj : j < n) : min (τ j) T ≤ min (τ (j + 1)) T :=
    min_le_min_right T (hτ hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))
  let v : ℕ → Lp ℝ 2 P := fun j ↦
    if j < n then c j • (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T)) else 0
  have hsum :
      (∑ j ∈ Finset.range n, c j • (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T))) =
        ∑ j ∈ Finset.range n, v j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [v, Finset.mem_range.mp hj]
  have horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0 := by
    intro i j hij
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [v, hi, hj, ↓reduceIte, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial]
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have hmid : min (τ (i + 1)) T ≤ min (τ j) T :=
            min_le_min_right T (hτ (Nat.succ_le_of_lt hi) hj.le (Nat.succ_le_of_lt hlt))
          rw [hB.inner_toL2_sub_eq_zero (hstep i hi) hmid (hstep j hj), mul_zero, mul_zero]
        · have hmid : min (τ (j + 1)) T ≤ min (τ i) T :=
            min_le_min_right T (hτ (Nat.succ_le_of_lt hj) hi.le (Nat.succ_le_of_lt hlt))
          rw [real_inner_comm, hB.inner_toL2_sub_eq_zero (hstep j hj) hmid (hstep i hi),
            mul_zero, mul_zero]
      · simp [v, hj]
    · simp [v, hi]
  rw [hsum, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  simp only [v, hjn, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hB.norm_toL2_sub_sq]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hstep j hjn))]

private lemma norm_sum_indicatorConstLp_sq (T : ℝ≥0) {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Iic n)) (c : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range n, indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ j) (τ (j + 1)))
      measurableSet_Ioc (measure_ne_top _ _) (c j)‖ ^ 2 =
      ∑ j ∈ Finset.range n,
        c j ^ 2 * (((min (τ (j + 1)) T : ℝ≥0) : ℝ) - ((min (τ j) T : ℝ≥0) : ℝ)) := by
  let w : ℕ → Lp ℝ 2 (timeMeasure T) := fun j ↦
    if j < n then indicatorConstLp 2 (s := Ioc (τ j) (τ (j + 1)))
      measurableSet_Ioc (measure_ne_top _ _) (c j) else 0
  have hw_sum : (∑ j ∈ Finset.range n, indicatorConstLp (μ := timeMeasure T) 2
      (s := Ioc (τ j) (τ (j + 1))) measurableSet_Ioc (measure_ne_top _ _) (c j)) =
      ∑ j ∈ Finset.range n, w j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [w, Finset.mem_range.mp hj]
  have horth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℝ = 0 := by
    intro i j hij
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [w, hi, hj, ↓reduceIte]
        have hdisj : Disjoint (Ioc (τ i) (τ (i + 1))) (Ioc (τ j) (τ (j + 1))) := by
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · exact Set.disjoint_left.mpr fun s hsi hsj ↦
              hsj.1.not_ge (hsi.2.trans (hτ (Nat.succ_le_of_lt hi) hj.le (Nat.succ_le_of_lt hlt)))
          · exact Set.disjoint_left.mpr fun s hsi hsj ↦
              hsi.1.not_ge (hsj.2.trans (hτ (Nat.succ_le_of_lt hj) hi.le (Nat.succ_le_of_lt hlt)))
        rw [L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
          hdisj.inter_eq, measureReal_empty, zero_smul]
      · simp [w, hj]
    · simp [w, hi]
  rw [hw_sum, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hstep : τ j ≤ τ (j + 1) := hτ hjn.le (Nat.succ_le_of_lt hjn) (Nat.le_succ j)
  simp only [w, hjn, ↓reduceIte]
  rw [← real_inner_self_eq_norm_sq,
    L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
    inter_self, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_comm,
    measureReal_def, timeMeasure_Ioc]
  congr 1
  rcases le_or_gt (τ j) T with hjT | hjT
  · have hmin : min (τ j) T = τ j := min_eq_left hjT
    have hnn : 0 ≤ ((min (τ (j + 1)) T : ℝ≥0) : ℝ) - (τ j : ℝ) := by
      rw [← hmin]
      exact sub_nonneg.mpr (by exact_mod_cast min_le_min_right T hstep)
    rw [ENNReal.toReal_ofReal hnn, hmin]
  · have h1 : min (τ j) T = T := min_eq_right hjT.le
    have h2 : min (τ (j + 1)) T = T := min_eq_right (hjT.le.trans hstep)
    have hnp : ((min (τ (j + 1)) T : ℝ≥0) : ℝ) - (τ j : ℝ) ≤ 0 := by
      rw [h2]; exact sub_nonpos.mpr (by exact_mod_cast hjT.le)
    rw [ENNReal.ofReal_of_nonpos hnp, ENNReal.toReal_zero, h1, h2, sub_self]

private lemma finsupp_sum_eq_common_grid (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (b : ℕ → ℝ),
      StrictMonoOn τ (Iic n) ∧
      v.sum (fun p c ↦ if p.1 ≤ p.2 then c • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) else 0) =
        ∑ j ∈ Finset.range n, b j • (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T)) ∧
      v.sum (fun p c ↦ indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) c) =
        ∑ j ∈ Finset.range n, indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ j) (τ (j + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (b j) := by
  classical
  let d : Finset ℝ≥0 := insert 0 (v.support.image Prod.fst ∪ v.support.image Prod.snd)
  obtain ⟨τ, -, hτ, -, himage, -⟩ := d.exists_strictMonoOn_Iic_surj ⟨0, Finset.mem_insert_self _ _⟩
  let n := d.card - 1
  have hsurj (x : ℝ≥0) (hx : x ∈ d) : ∃ j ≤ n, τ j = x := by
    have hximg : x ∈ τ '' Iic n := himage ▸ hx
    exact hximg
  have hleft (p : ℝ≥0 × ℝ≥0) : ∃ j ≤ n, p ∈ v.support → τ j = p.1 := by
    by_cases hp : p ∈ v.support
    · obtain ⟨j, hj, heq⟩ := hsurj p.1
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      exact ⟨j, hj, fun _ ↦ heq⟩
    · exact ⟨0, Nat.zero_le n, fun h ↦ absurd h hp⟩
  have hright (p : ℝ≥0 × ℝ≥0) : ∃ j ≤ n, p ∈ v.support → τ j = p.2 := by
    by_cases hp : p ∈ v.support
    · obtain ⟨j, hj, heq⟩ := hsurj p.2
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
      exact ⟨j, hj, fun _ ↦ heq⟩
    · exact ⟨0, Nat.zero_le n, fun h ↦ absurd h hp⟩
  let L (p : ℝ≥0 × ℝ≥0) : ℕ := (hleft p).choose
  let U (p : ℝ≥0 × ℝ≥0) : ℕ := (hright p).choose
  have hL (p : ℝ≥0 × ℝ≥0) (hp : p ∈ v.support) : L p ≤ n ∧ τ (L p) = p.1 :=
    ⟨(hleft p).choose_spec.1, (hleft p).choose_spec.2 hp⟩
  have hU (p : ℝ≥0 × ℝ≥0) (hp : p ∈ v.support) : U p ≤ n ∧ τ (U p) = p.2 :=
    ⟨(hright p).choose_spec.1, (hright p).choose_spec.2 hp⟩
  let b (j : ℕ) : ℝ := ∑ p ∈ v.support, if L p ≤ j ∧ j < U p then v p else 0
  have htel (p : ℝ≥0 × ℝ≥0) (hp : p ∈ v.support) :
      (if p.1 ≤ p.2 then v p • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) else 0) =
        ∑ j ∈ Finset.range n,
          (if L p ≤ j ∧ j < U p then v p else 0) •
            (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T)) := by
    rcases le_or_gt p.1 p.2 with hp12 | hp12
    · have hLU : L p ≤ U p := by
        by_contra hgt
        have hlt : U p < L p := Nat.lt_of_not_ge hgt
        have hτlt : τ (U p) < τ (L p) := hτ (hU p hp).1 (hL p hp).1 hlt
        rw [(hU p hp).2, (hL p hp).2] at hτlt
        exact hτlt.not_ge hp12
      simp only [hp12, ↓reduceIte]
      have hsub : Finset.Ico (L p) (U p) ⊆ Finset.range n := fun j hj ↦
        Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (hU p hp).1)
      have hsum_ico : (∑ j ∈ Finset.range n,
          (if L p ≤ j ∧ j < U p then v p else 0) •
            (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T))) =
          ∑ j ∈ Finset.Ico (L p) (U p),
            v p • (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T)) := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [Finset.mem_Ico.mp hj]
        · intro j _ hj
          rw [Finset.mem_Ico] at hj
          simp [hj]
      rw [hsum_ico, ← Finset.smul_sum,
        Finset.sum_Ico_sub (fun j ↦ hB.toL2 (min (τ j) T)) hLU, (hU p hp).2, (hL p hp).2]
    · have hUL : U p < L p := by
        by_contra hge
        have hτle : τ (L p) ≤ τ (U p) :=
          hτ.monotoneOn (hL p hp).1 (hU p hp).1 (Nat.le_of_not_lt hge)
        rw [(hL p hp).2, (hU p hp).2] at hτle
        exact hp12.not_ge hτle
      simp only [hp12.not_ge, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬(L p ≤ j ∧ j < U p) := fun h ↦ (h.1.trans_lt h.2).not_gt hUL
      simp [hnot]
  refine ⟨n, τ, b, hτ, ?_, ?_⟩
  · rw [Finsupp.sum, Finset.sum_congr rfl htel, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b, Finset.sum_smul]
  · apply Lp.ext
    have hcoe1 := Lp.coeFn_finsetSum (s := v.support) (fun p ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) (v p))
    have hcoe2 := Lp.coeFn_finsetSum (s := Finset.range n) (fun j ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ j) (τ (j + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (b j))
    have ht1 : (∀ᶠ s in ae (timeMeasure T), ∀ p ∈ v.support,
        indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
          measurableSet_Ioc (measure_ne_top _ _) (v p) s =
          (Ioc p.1 p.2).indicator (fun _ ↦ v p) s) :=
      eventually_all_finset v.support |>.mpr fun p _ ↦ indicatorConstLp_coeFn
    have ht2 : (∀ᶠ s in ae (timeMeasure T), ∀ j ∈ Finset.range n,
        indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ j) (τ (j + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (b j) s =
          (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ b j) s) :=
      eventually_all_finset (Finset.range n) |>.mpr fun j _ ↦ indicatorConstLp_coeFn
    filter_upwards [hcoe1, hcoe2, ht1, ht2] with s hs1 hs2 h1 h2
    rw [Finsupp.sum, hs1, hs2]
    simp only [Finset.sum_apply]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have hsh := simpleHolding_eq_sum_indicator_Ioc (Ω := Unit) v.support hτ.monotoneOn L U
      (fun p hp ↦ (hL p hp).1) (fun p hp ↦ (hU p hp).1) (fun p _ ↦ v p) s ()
    rw [simpleHolding_def] at hsh
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans hsh.symm
    rw [(hL p hp).2, (hU p hp).2]

private noncomputable def stepToLp (T : ℝ≥0) :
    ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (timeMeasure T) :=
  Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
    indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) 1

private noncomputable def stepWiener (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
    if p.1 ≤ p.2 then hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T) else 0

private lemma denseRange_stepToLp (T : ℝ≥0) : DenseRange (stepToLp T) := by
  change Dense (Set.range (stepToLp T))
  have hset : Set.range (fun p : ℝ≥0 × ℝ≥0 ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
      {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} := by
    ext g
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨(a, b), rfl⟩
  have hrange : Set.range (stepToLp T) =
      (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} :
        Set (Lp ℝ 2 (timeMeasure T))) := by
    rw [← LinearMap.coe_range, stepToLp, Finsupp.range_linearCombination, hset]
  rw [hrange, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    dense_span_indicatorConstLp_Ioc T, Submodule.top_coe]

private lemma stepWiener_eq_sum (hB : IsPreBrownianReal B P) (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    stepWiener hB T v =
      v.sum fun p c ↦ if p.1 ≤ p.2 then c • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) else 0 := by
  rw [stepWiener, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  split_ifs <;> simp

private lemma stepToLp_eq_sum (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    stepToLp T v =
      v.sum fun p c ↦ indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) c := by
  rw [stepToLp, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun p _ ↦ smul_indicatorConstLp_one T measurableSet_Ioc (v p)

private lemma norm_stepWiener_eq (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ‖stepWiener hB T v‖ = ‖stepToLp T v‖ := by
  obtain ⟨n, τ, b, hτ, hlhs, hrhs⟩ := hB.finsupp_sum_eq_common_grid T v
  have hsq : ‖stepWiener hB T v‖ ^ 2 = ‖stepToLp T v‖ ^ 2 := by
    rw [hB.stepWiener_eq_sum, stepToLp_eq_sum, hlhs, hrhs,
      hB.norm_sum_smul_toL2_sub_sq T hτ.monotoneOn b,
      norm_sum_indicatorConstLp_sq T hτ.monotoneOn b]
  nlinarith [norm_nonneg (stepWiener hB T v), norm_nonneg (stepToLp T v)]

/-- **The Paley–Wiener–Zygmund deterministic Wiener integral** on `(0, T]`: the unique real linear
isometry `Lp ℝ 2 (timeMeasure T) →ₗᵢ[ℝ] Lp ℝ 2 P` sending the half-open interval indicator
`c · 1_{(a, b]}` (`a ≤ b`) to the clipped Brownian increment
`c • (hB.toL2 (min b T) - hB.toL2 (min a T))`. -/
def wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    Lp ℝ 2 (timeMeasure T) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (stepWiener hB T).extendOfIsometry (denseRange_stepToLp T) (hB.norm_stepWiener_eq T)

private lemma wienerIntegralL2_stepToLp (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    hB.wienerIntegralL2 T (stepToLp T v) = stepWiener hB T v :=
  LinearMap.extendOfIsometry_eq _ (denseRange_stepToLp T) (hB.norm_stepWiener_eq T) v

/-- Evaluation of `wienerIntegralL2` on an arbitrary half-open interval indicator
`indicatorConstLp 2 measurableSet_Ioc _ c` (vanishing when `b < a`). -/
@[simp, grind =]
theorem wienerIntegralL2_indicatorConstLp_Ioc (hB : IsPreBrownianReal B P) (T a b : ℝ≥0)
    (c : ℝ) :
    hB.wienerIntegralL2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c) =
      if a ≤ b then c • (hB.toL2 (min b T) - hB.toL2 (min a T)) else 0 := by
  have heq : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc a b)
      measurableSet_Ioc (measure_ne_top _ _) c = stepToLp T (Finsupp.single (a, b) c) := by
    rw [stepToLp, Finsupp.linearCombination_single, smul_indicatorConstLp_one]
  rw [heq, hB.wienerIntegralL2_stepToLp, stepWiener, Finsupp.linearCombination_single]
  dsimp only
  split_ifs <;> simp

/-- For `a ≤ b` in `ℝ≥0`, `wienerIntegralL2 T` sends `c · 1_{(a, b]}` to
`c • (hB.toL2 (min b T) - hB.toL2 (min a T))`. -/
theorem wienerIntegralL2_indicatorConstLp_Ioc_of_le (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    {a b : ℝ≥0} (hab : a ≤ b) (c : ℝ) :
    hB.wienerIntegralL2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) c) =
      c • (hB.toL2 (min b T) - hB.toL2 (min a T)) := by
  rw [hB.wienerIntegralL2_indicatorConstLp_Ioc, ite_eq_left_iff.mpr fun h ↦ absurd hab h]

/-- **Uniqueness of the Paley–Wiener–Zygmund continuous linear operator**: any continuous linear
map `L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P` matching `hB.toL2 (min b T) - hB.toL2 (min a T)` on
every ordered half-open interval indicator `1_{(a, b]}` (`a ≤ b`) coincides with
`(hB.wienerIntegralL2 T).toContinuousLinearMap`. -/
theorem eq_wienerIntegralL2_of_indicatorConstLp_Ioc (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ ⦃a b : ℝ≥0⦄, a ≤ b →
      L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
        hB.toL2 (min b T) - hB.toL2 (min a T)) :
    L = (hB.wienerIntegralL2 T).toContinuousLinearMap := by
  symm
  change (stepWiener hB T).extendOfNorm (stepToLp T) = L
  refine LinearMap.extendOfNorm_unique (denseRange_stepToLp T) 1
    (fun v ↦ by simp [hB.norm_stepWiener_eq T v]) L ?_
  apply Finsupp.lhom_ext'
  intro ⟨a, b⟩
  apply LinearMap.ext_ring
  change L (stepToLp T (Finsupp.single (a, b) 1)) = stepWiener hB T (Finsupp.single (a, b) 1)
  rw [stepToLp, stepWiener, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul]
  dsimp only
  rcases le_or_gt a b with hab | hab
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, hL hab]
  · have hemp : Ioc a b = ∅ := Set.Ioc_eq_empty hab.not_gt
    have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = 0 := by
      apply norm_eq_zero.mp
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), hemp, measureReal_empty]
      norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab.not_ge, hz, map_zero]

/-- **Existence and uniqueness of the Paley–Wiener–Zygmund continuous linear map** characterized by
ordered interval indicators `1_{(a, b]}` (`a ≤ b`). -/
theorem existsUnique_wienerIntegralL2_clm (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    ∃! L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P,
      ∀ ⦃a b : ℝ≥0⦄, a ≤ b →
        L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
          hB.toL2 (min b T) - hB.toL2 (min a T) :=
  ⟨(hB.wienerIntegralL2 T).toContinuousLinearMap,
    fun _ _ hab ↦ by simpa using hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hab 1,
    fun L hL ↦ hB.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T L hL⟩

/-- Norm preservation (`L²` Itô–Wiener isometry) for deterministic integrands. -/
@[grind =]
theorem norm_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    ‖hB.wienerIntegralL2 T f‖ = ‖f‖ :=
  (hB.wienerIntegralL2 T).norm_map f

/-- Inner product preservation for deterministic Wiener integrals. -/
@[grind =]
theorem inner_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) :
    ⟪hB.wienerIntegralL2 T f, hB.wienerIntegralL2 T g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (hB.wienerIntegralL2 T).inner_map_map f g

/-- Every deterministic Wiener integral has expectation zero under `P`. -/
@[simp, grind =]
theorem integral_wienerIntegralL2_eq_zero (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, hB.wienerIntegralL2 T f ω ∂P = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hint_eq (Y : Lp ℝ 2 P) : ∫ ω, Y ω ∂P = ⟪oneP, Y⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    rw [h1]
    simp [RCLike.inner_apply]
  let Φ : Lp ℝ 2 (timeMeasure T) →L[ℝ] ℝ :=
    (innerSL ℝ oneP).comp (hB.wienerIntegralL2 T).toContinuousLinearMap
  have hΦ_eq (g : Lp ℝ 2 (timeMeasure T)) : Φ g = ∫ ω, hB.wienerIntegralL2 T g ω ∂P := by
    simpa [Φ, innerSL_apply_apply] using (hint_eq (hB.wienerIntegralL2 T g)).symm
  rw [← hΦ_eq f]
  refine (denseRange_stepToLp T).induction ?_ (isClosed_eq Φ.continuous continuous_const) f
  rintro _ ⟨v, rfl⟩
  rw [stepToLp_eq_sum, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hΦ_eq, hB.wienerIntegralL2_indicatorConstLp_Ioc]
  rcases le_or_gt p.1 p.2 with hp | hp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hsub : ∫ ω, (v p • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) : Lp ℝ 2 P) ω ∂P =
        ∫ ω, v p * (B (min p.2 T) ω - B (min p.1 T) ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (v p) (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)),
        Lp.coeFn_sub (hB.toL2 (min p.2 T)) (hB.toL2 (min p.1 T)),
        hB.coeFn_toL2 (min p.2 T), hB.coeFn_toL2 (min p.1 T)] with ω h0 h1 h2 h3
      rw [h0]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1, Pi.sub_apply, h2, h3]
    rw [hsub, integral_const_mul, integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, sub_self, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp.not_ge]
    refine (integral_congr_ae (Lp.coeFn_zero ℝ 2 P)).trans ?_
    simp

/-- Covariance of two deterministic Wiener integrals equals their `L²(timeMeasure T)` inner
product. -/
@[simp, grind =]
theorem covariance_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) :
    cov[hB.wienerIntegralL2 T f, hB.wienerIntegralL2 T g; P] = ⟪f, g⟫_ℝ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp (hB.wienerIntegralL2 T f)) (Lp.memLp (hB.wienerIntegralL2 T g)),
    hB.integral_wienerIntegralL2_eq_zero, hB.integral_wienerIntegralL2_eq_zero, mul_zero, sub_zero,
    ← hB.inner_wienerIntegralL2 T f g, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Variance of a deterministic Wiener integral equals its squared `L²(timeMeasure T)` norm. -/
@[simp, grind =]
theorem variance_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    Var[hB.wienerIntegralL2 T f; P] = ‖f‖ ^ 2 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [← covariance_self (Lp.stronglyMeasurable _).aemeasurable,
    hB.covariance_wienerIntegralL2, real_inner_self_eq_norm_sq]

/-- At horizon `T = 0`, the deterministic Wiener integral vanishes identically. -/
@[simp, grind =]
theorem wienerIntegralL2_zero (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (timeMeasure 0)) :
    hB.wienerIntegralL2 0 f = 0 := by
  apply norm_eq_zero.mp
  rw [hB.norm_wienerIntegralL2]
  have h0 : eLpNorm (⇑f) 2 (timeMeasure 0) = 0 := by simp [timeMeasure_zero]
  rw [Lp.norm_def, h0, ENNReal.toReal_zero]

/-- On a constant integrand `c`, `wienerIntegralL2 T` evaluates to `c • hB.toL2 T`. -/
theorem wienerIntegralL2_const (hB : IsPreBrownianReal B P) (T : ℝ≥0) (c : ℝ) :
    hB.wienerIntegralL2 T ((memLp_const c).toLp (fun _ ↦ c)) = c • hB.toL2 T := by
  have heq : (memLp_const (μ := timeMeasure T) (p := 2) c).toLp (fun _ ↦ c) =
      indicatorConstLp 2 (s := Ioc 0 T) measurableSet_Ioc (measure_ne_top _ _) c := by
    apply Lp.ext
    have hae : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
      rw [timeMeasure_def]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [(memLp_const (μ := timeMeasure T) (p := 2) c).coeFn_toLp,
      indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := measurableSet_Ioc)
        (hμs := measure_ne_top _ _) (c := c), hae] with s hs1 hs2 hs_mem
    rw [hs1, hs2, Set.indicator_of_mem hs_mem]
  rw [heq, hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T (zero_le : (0 : ℝ≥0) ≤ T) c,
    min_self, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), hB.toL2_zero, sub_zero]

/-- On `Lp.const 2 (timeMeasure T) c`, `wienerIntegralL2 T` evaluates to `c • hB.toL2 T`. -/
@[simp, grind =]
theorem wienerIntegralL2_lpConst (hB : IsPreBrownianReal B P) (T : ℝ≥0) (c : ℝ) :
    hB.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) c) = c • hB.toL2 T := by
  have heq : Lp.const 2 (timeMeasure T) c = (memLp_const c).toLp (fun _ ↦ c) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (timeMeasure T) c,
      (memLp_const (μ := timeMeasure T) (p := 2) c).coeFn_toLp] with s h1 h2
    rw [h1, h2]
    rfl
  rw [heq, hB.wienerIntegralL2_const]

/-- For the constant integrand `1` (`Lp.const 2 (timeMeasure T) 1`), `wienerIntegralL2 T` equals
`hB.toL2 T`. -/
theorem wienerIntegralL2_one (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    hB.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1) = hB.toL2 T := by
  rw [hB.wienerIntegralL2_lpConst, one_smul]

end Construction

/-! ### Centered Gaussian law and orthogonality–independence equivalence -/

section GaussianAndIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma hasGaussianLaw_stepWiener (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    HasGaussianLaw (stepWiener hB T v) P := by
  classical
  obtain ⟨n, τ, b, -, hlhs, -⟩ := hB.finsupp_sum_eq_common_grid T v
  rw [hB.stepWiener_eq_sum, hlhs]
  let J : Finset ℝ≥0 := (Finset.range (n + 1)).image (fun j ↦ min (τ j) T)
  have hmem_succ (j : ℕ) (hj : j ∈ Finset.range n) : min (τ (j + 1)) T ∈ J :=
    Finset.mem_image.mpr
      ⟨j + 1, Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)), rfl⟩
  have hmem_curr (j : ℕ) (hj : j ∈ Finset.range n) : min (τ j) T ∈ J :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), rfl⟩
  let termCLM (j : {k // k ∈ Finset.range n}) : (J → ℝ) →L[ℝ] ℝ :=
    b j.val •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
          ⟨min (τ (j.val + 1)) T, hmem_succ j.val j.property⟩ -
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
          ⟨min (τ j.val) T, hmem_curr j.val j.property⟩)
  let L : (J → ℝ) →L[ℝ] ℝ := ∑ j ∈ (Finset.range n).attach, termCLM j
  have hG : HasGaussianLaw (fun ω ↦ L (J.restrict (B · ω))) P :=
    (hB.isGaussianProcess.hasGaussianLaw J).map_fun L
  refine hG.congr ?_
  have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range n)
    (fun j ↦ b j • (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T)))
  have hcoe_terms : ∀ᶠ ω in ae P, ∀ j ∈ Finset.range n,
      (b j • (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T)) : Lp ℝ 2 P) ω =
        b j * (B (min (τ (j + 1)) T) ω - B (min (τ j) T) ω) := by
    refine eventually_all_finset (Finset.range n) |>.mpr fun j _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (b j) (hB.toL2 (min (τ (j + 1)) T) - hB.toL2 (min (τ j) T)),
      Lp.coeFn_sub (hB.toL2 (min (τ (j + 1)) T)) (hB.toL2 (min (τ j) T)),
      hB.coeFn_toL2 (min (τ (j + 1)) T), hB.coeFn_toL2 (min (τ j) T)] with ω h1 h2 h3 h4
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2, Pi.sub_apply, h3, h4]
  filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]
  simp only [L, termCLM, sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    Finset.restrict_def, smul_eq_mul]
  exact Finset.sum_attach (Finset.range n) fun j ↦
    b j * (B (min (τ (j + 1)) T) ω - B (min (τ j) T) ω)

private lemma hasLaw_stepWiener (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    HasLaw (hB.wienerIntegralL2 T (stepToLp T v))
      (gaussianReal 0 (‖hB.wienerIntegralL2 T (stepToLp T v)‖₊ ^ 2)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hG : HasGaussianLaw (hB.wienerIntegralL2 T (stepToLp T v)) P := by
    rw [hB.wienerIntegralL2_stepToLp]
    exact hB.hasGaussianLaw_stepWiener T v
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hB.integral_wienerIntegralL2_eq_zero, hB.variance_wienerIntegralL2]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnNorm, hB.norm_wienerIntegralL2]

/-- **Centered Gaussian law of the deterministic Wiener integral**: for every
`f : Lp ℝ 2 (timeMeasure T)`, `hB.wienerIntegralL2 T f` has distribution
`gaussianReal 0 (‖f‖₊ ^ 2)` under `P`. -/
theorem hasLaw_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    HasLaw (hB.wienerIntegralL2 T f) (gaussianReal 0 (‖f‖₊ ^ 2)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmem : f ∈ closure (Set.range (stepToLp T)) := (denseRange_stepToLp T) f
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  choose v hv using hu_mem
  let g : ℕ → Lp ℝ 2 P := fun n ↦ hB.wienerIntegralL2 T (stepToLp T (v n))
  let target : Lp ℝ 2 P := hB.wienerIntegralL2 T f
  have hg_tend : Tendsto g atTop (𝓝 target) := by
    have hu' : Tendsto (fun n ↦ stepToLp T (v n)) atTop (𝓝 f) := by
      simpa only [hv] using hu_tend
    exact (hB.wienerIntegralL2 T).continuous.tendsto f |>.comp hu'
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(g n) - ⇑target) 2 P) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖g n - target‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg_tend
    have hcoe : (fun n ↦ ENNReal.ofReal ‖g n - target‖) =
        fun n ↦ eLpNorm (⇑(g n) - ⇑target) 2 P := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub (g n) target)]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  have hprob : TendstoInMeasure P (fun n ↦ ⇑(g n)) atTop (⇑target) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp
  have hdist : TendstoInDistribution (fun n ↦ ⇑(g n)) atTop (⇑target) (fun _ ↦ P) P :=
    hprob.tendstoInDistribution fun n ↦ (Lp.stronglyMeasurable (g n)).aemeasurable
  refine ⟨(Lp.stronglyMeasurable target).aemeasurable, ?_⟩
  have hnorm_eq : ‖target‖₊ = ‖f‖₊ :=
    NNReal.eq (hB.norm_wienerIntegralL2 T f)
  rw [← hnorm_eq]
  apply Measure.ext_of_charFun
  ext t
  have hcf := hdist.tendsto_charFun t
  have hcf_n : (fun n ↦ charFun (P.map (⇑(g n))) t) =
      fun n ↦ Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2))) := by
    ext n
    rw [(hB.hasLaw_stepWiener T (v n)).map_eq, charFun_gaussianReal]
    dsimp only [g]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, zero_sub]
  rw [hcf_n] at hcf
  have hcf_lim : Tendsto (fun n ↦ Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2)))) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))))) := by
    have hnorm_t : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 ‖target‖) :=
      (continuous_norm.tendsto target).comp hg_tend
    have hr : Tendsto (fun n ↦ -(‖g n‖ ^ 2 * t ^ 2 / 2)) atTop
        (𝓝 (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
      (((hnorm_t.pow 2).mul_const (t ^ 2)).div_const 2).neg
    have hc : Tendsto (fun n ↦ Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2))) atTop
        (𝓝 (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2)))) :=
      (Complex.continuous_ofReal.tendsto _).comp hr
    exact (Complex.continuous_exp.tendsto _).comp hc
  have heq : charFun (P.map (⇑target)) t =
      Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
    tendsto_nhds_unique hcf hcf_lim
  change charFun (P.map (⇑target)) t = charFun (gaussianReal 0 (‖target‖₊ ^ 2)) t
  rw [heq, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, zero_sub]

/-- Every deterministic Wiener integral `hB.wienerIntegralL2 T f` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f : Lp ℝ 2 (timeMeasure T)) :
    HasGaussianLaw (hB.wienerIntegralL2 T f) P :=
  (hB.hasLaw_wienerIntegralL2 T f).hasGaussianLaw

/-- Any pair of deterministic Wiener integrals `(hB.wienerIntegralL2 T f, hB.wienerIntegralL2 T g)`
is jointly Gaussian on `ℝ × ℝ` under `P`. -/
theorem hasGaussianLaw_prod_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) :
    HasGaussianLaw (fun ω ↦ (hB.wienerIntegralL2 T f ω, hB.wienerIntegralL2 T g ω)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have haemeas : AEMeasurable
      (fun ω ↦ (hB.wienerIntegralL2 T f ω, hB.wienerIntegralL2 T g ω)) P :=
    (Lp.stronglyMeasurable _).aemeasurable.prodMk (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let α : ℝ := L (1, 0)
  let β : ℝ := L (0, 1)
  have hL_pair (x y : ℝ) : L (x, y) = α * x + β * y := by
    have hdecomp : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [α, β]
    ring
  let h : Lp ℝ 2 (timeMeasure T) := α • f + β • g
  refine ⟨0, ‖h‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
  have hae : L ∘ (fun ω ↦ (hB.wienerIntegralL2 T f ω, hB.wienerIntegralL2 T g ω)) =ᵐ[P]
      hB.wienerIntegralL2 T h := by
    have hlin : hB.wienerIntegralL2 T h =
        α • hB.wienerIntegralL2 T f + β • hB.wienerIntegralL2 T g := by
      simp [h, map_add, map_smul]
    rw [hlin]
    filter_upwards [
      Lp.coeFn_add (α • hB.wienerIntegralL2 T f) (β • hB.wienerIntegralL2 T g),
      Lp.coeFn_smul α (hB.wienerIntegralL2 T f),
      Lp.coeFn_smul β (hB.wienerIntegralL2 T g)] with ω hadd hsmul1 hsmul2
    simp only [Function.comp_apply, hL_pair]
    rw [hadd, Pi.add_apply, hsmul1, hsmul2]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 T h).map_eq]

/-- **Orthogonality–independence equivalence for deterministic Wiener integrals**:
`hB.wienerIntegralL2 T f` and `hB.wienerIntegralL2 T g` are stochastically independent under `P`
if and only if `⟪f, g⟫_ℝ = 0` in `Lp ℝ 2 (timeMeasure T)`. -/
theorem indepFun_wienerIntegralL2_iff (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (timeMeasure T)) :
    IndepFun (hB.wienerIntegralL2 T f) (hB.wienerIntegralL2 T g) P ↔ ⟪f, g⟫_ℝ = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  constructor
  · intro hind
    rw [← hB.covariance_wienerIntegralL2 T f g]
    exact hind.covariance_eq_zero (Lp.memLp _) (Lp.memLp _)
  · intro horth
    refine (hB.hasGaussianLaw_prod_wienerIntegralL2 T f g).indepFun_of_covariance_eq_zero ?_
    rw [hB.covariance_wienerIntegralL2 T f g, horth]

end GaussianAndIndependence

end IsPreBrownianReal

end ProbabilityTheory
