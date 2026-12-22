module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import PaperLib.Analysis.Asymptotics.Karamata
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Long-Range Dependent Covariance Sequences and Karamata–Toeplitz Asymptotics

Discrete Karamata power-sum and Toeplitz double-sum asymptotics for long-range dependent (LRD)
covariance sequences built on `PaperLib.Analysis.Asymptotics.RegularVariation`,
`PaperLib.Analysis.Asymptotics.Karamata`, and
`PaperLib.Probability.StochasticProcess.FractionalBrownian`.

## Main declarations

* `ProbabilityTheory.IsLRDCovarianceSeq`, `isLRDCovarianceSeq_def`, `isLRDCovarianceSeq_iff`,
  `IsLRDCovarianceSeq.D_pos`, `IsLRDCovarianceSeq.D_lt_one`, `IsLRDCovarianceSeq.isSlowlyVarying`,
  `IsLRDCovarianceSeq.measurable_L`, `IsLRDCovarianceSeq.tendsto_div`,
  `IsLRDCovarianceSeq.isSlowlyVarying_pow`, `IsLRDCovarianceSeq.eventually_pos_r`.
* `ProbabilityTheory.fbmIncrementCorr`, `fbmIncrementCorr_def`, `fbmIncrementCorr_apply`,
  `fbmIncrementCorr_zero`, `fbmIncrementCorr_eq_fbmCov_diff`,
  `isCovarianceKernel_fbmIncrementCorr`, `fbmIncrementCorr_pos`,
  `isLRDCovarianceSeq_fbmIncrementCorr`, `not_isLRDCovarianceSeq_zero`,
  `exists_nontrivial_isLRDCovarianceSeq`, `exists_not_isLRDCovarianceSeq`.
* `ProbabilityTheory.tendsto_sum_rpow_mul_slowlyVarying_div`,
  `ProbabilityTheory.tendsto_sum_toeplitz_rpow_mul_slowlyVarying_div`.
* `ProbabilityTheory.IsLRDCovarianceSeq.tendsto_sum_toeplitz_pow_div`,
  `ProbabilityTheory.IsLRDCovarianceSeq.tendsto_sum_toeplitz_abs_pow_div`,
  `ProbabilityTheory.IsLRDCovarianceSeq.exists_rpow_sandwich_of_tendsto`,
  `ProbabilityTheory.IsLRDCovarianceSeq.exists_sum_toeplitz_abs_pow_succ_div_le`,
  `ProbabilityTheory.eventually_one_le_and_two_mul_le_of_isBigO_rpow`,
  `ProbabilityTheory.IsLRDCovarianceSeq.exists_block_variance_ratio_le_rpow`,
  `ProbabilityTheory.IsLRDCovarianceSeq.tendsto_avg_crossBlock_diagram_zero`.

## References

* Andrew Feutrill, Matthew Roughan, *NPD Entropy: A Non-Parametric Differential Entropy Rate
  Estimator*, arXiv:2105.11580 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Asymptotics Matrix NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Long-Range Dependent Covariance Sequences -/

/-- A real sequence `r : ℕ → ℝ` is a **long-range dependent (LRD) covariance sequence** with
memory decay exponent `D ∈ (0, 1)` and Borel measurable slowly varying modulation `L : ℝ → ℝ` if
`r(k) / (k^(-D) * L(k)) → 1` as `k → ∞`. -/
def IsLRDCovarianceSeq (r : ℕ → ℝ) (D : ℝ) (L : ℝ → ℝ) : Prop :=
  0 < D ∧ D < 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
    Tendsto (fun k : ℕ ↦ r k / ((k : ℝ) ^ (-D) * L k)) atTop (𝓝 1)

/-- Definitional expansion of `IsLRDCovarianceSeq`. -/
lemma isLRDCovarianceSeq_def (r : ℕ → ℝ) (D : ℝ) (L : ℝ → ℝ) :
    IsLRDCovarianceSeq r D L =
      (0 < D ∧ D < 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
        Tendsto (fun k : ℕ ↦ r k / ((k : ℝ) ^ (-D) * L k)) atTop (𝓝 1)) := rfl

/-- Characterization of `IsLRDCovarianceSeq r D L`. -/
@[simp, grind =]
lemma isLRDCovarianceSeq_iff {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ} :
    IsLRDCovarianceSeq r D L ↔
      0 < D ∧ D < 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
        Tendsto (fun k : ℕ ↦ r k / ((k : ℝ) ^ (-D) * L k)) atTop (𝓝 1) := Iff.rfl

namespace IsLRDCovarianceSeq

variable {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- The memory decay exponent `D` of an LRD covariance sequence is strictly positive. -/
lemma D_pos (h : IsLRDCovarianceSeq r D L) : 0 < D := h.1

/-- The memory decay exponent `D` of an LRD covariance sequence is strictly less than `1`. -/
lemma D_lt_one (h : IsLRDCovarianceSeq r D L) : D < 1 := h.2.1

/-- The modulation function `L` of an LRD covariance sequence is slowly varying at `+∞`. -/
lemma isSlowlyVarying (h : IsLRDCovarianceSeq r D L) : Asymptotics.IsSlowlyVarying L := h.2.2.1

/-- The modulation function `L` of an LRD covariance sequence is Borel measurable. -/
lemma measurable_L (h : IsLRDCovarianceSeq r D L) : Measurable L := h.2.2.2.1

/-- Asymptotic ratio limit `r(k) / (k^(-D) * L(k)) → 1` as `k → ∞`. -/
lemma tendsto_div (h : IsLRDCovarianceSeq r D L) :
    Tendsto (fun k : ℕ ↦ r k / ((k : ℝ) ^ (-D) * L k)) atTop (𝓝 1) := h.2.2.2.2

/-- Every natural power `x ↦ L(x)^m` of the slowly varying factor is slowly varying at `+∞`. -/
lemma isSlowlyVarying_pow (h : IsLRDCovarianceSeq r D L) (m : ℕ) :
    Asymptotics.IsSlowlyVarying (fun x ↦ L x ^ m) := by
  simpa only [Real.rpow_natCast] using h.isSlowlyVarying.rpow_const (m : ℝ)

/-- Every LRD covariance sequence is eventually strictly positive. -/
lemma eventually_pos_r (h : IsLRDCovarianceSeq r D L) : ∀ᶠ k in atTop, 0 < r k := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually h.isSlowlyVarying.eventually_pos,
    h.tendsto_div.eventually (lt_mem_nhds zero_lt_one)] with k hk hLk hratio
  exact (div_pos_iff_of_pos_right
    (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) (-D)) hLk)).mp hratio

end IsLRDCovarianceSeq

/-! ### 2. Fractional Gaussian Noise Increment Correlation Witness -/

/-- The lag-`k` correlation sequence of unit increments of fractional Brownian motion with Hurst
exponent `H : ℝ`: `((k + 1)^(2H) - 2 k^(2H) + |k - 1|^(2H)) / 2`. -/
noncomputable def fbmIncrementCorr (H : ℝ) (k : ℕ) : ℝ :=
  (((k : ℝ) + 1) ^ (2 * H) - 2 * (k : ℝ) ^ (2 * H) + |(k : ℝ) - 1| ^ (2 * H)) / 2

/-- Definitional expansion of `fbmIncrementCorr`. -/
lemma fbmIncrementCorr_def (H : ℝ) :
    fbmIncrementCorr H = fun k : ℕ ↦
      (((k : ℝ) + 1) ^ (2 * H) - 2 * (k : ℝ) ^ (2 * H) + |(k : ℝ) - 1| ^ (2 * H)) / 2 := rfl

/-- Pointwise evaluation formula for `fbmIncrementCorr`. -/
@[simp, grind =]
lemma fbmIncrementCorr_apply (H : ℝ) (k : ℕ) :
    fbmIncrementCorr H k =
      (((k : ℝ) + 1) ^ (2 * H) - 2 * (k : ℝ) ^ (2 * H) + |(k : ℝ) - 1| ^ (2 * H)) / 2 := rfl

/-- At lag `0`, `fbmIncrementCorr H 0 = 1` for every nonzero Hurst exponent `H ≠ 0`. -/
lemma fbmIncrementCorr_zero {H : ℝ} (hH : H ≠ 0) : fbmIncrementCorr H 0 = 1 := by
  rw [fbmIncrementCorr_apply, Nat.cast_zero, zero_add, zero_sub, abs_neg, abs_one,
    Real.one_rpow, Real.zero_rpow (mul_ne_zero two_ne_zero hH)]; ring

/-- Relation between `fbmIncrementCorr H` and the fractional Brownian covariance kernel `fbmCov H`:
`fbmIncrementCorr H |i - j|` equals the covariance of the unit increments `B^H_{i+1} - B^H_i` and
`B^H_{j+1} - B^H_j`. -/
theorem fbmIncrementCorr_eq_fbmCov_diff (H : ℝ) (i j : ℕ) :
    fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)) =
      fbmCov H ((i + 1 : ℕ) : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) -
      fbmCov H ((i + 1 : ℕ) : ℝ≥0) (j : ℝ≥0) -
      fbmCov H (i : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) +
      fbmCov H (i : ℝ≥0) (j : ℝ≥0) := by
  have hcast : (Int.natAbs ((i : ℤ) - j) : ℝ) = |(i : ℝ) - j| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast]
  have h2 : |((j : ℝ) - ((i : ℝ) + 1))| ^ (2 * H) + |((j : ℝ) + 1 - (i : ℝ))| ^ (2 * H) =
      (|(i : ℝ) - j| + 1) ^ (2 * H) + abs (|(i : ℝ) - j| - 1) ^ (2 * H) := by
    rcases le_total (j : ℝ) (i : ℝ) with hji | hij
    · rw [abs_of_nonneg (sub_nonneg.mpr hji),
        show (j : ℝ) - ((i : ℝ) + 1) = -(((i : ℝ) - j) + 1) by ring, abs_neg,
        abs_of_nonneg (by linarith),
        show (j : ℝ) + 1 - (i : ℝ) = -(((i : ℝ) - j) - 1) by ring, abs_neg]
    · rw [abs_sub_comm (i : ℝ) (j : ℝ), abs_of_nonneg (sub_nonneg.mpr hij), add_comm,
        show (j : ℝ) + 1 - (i : ℝ) = ((j : ℝ) - i) + 1 by ring, abs_of_nonneg (by linarith),
        show (j : ℝ) - ((i : ℝ) + 1) = ((j : ℝ) - i) - 1 by ring]
  simp only [fbmIncrementCorr_apply, fbmCov_apply, Nat.cast_add, Nat.cast_one, NNReal.coe_natCast,
    NNReal.coe_add, NNReal.coe_one, hcast, show (j : ℝ) + 1 - ((i : ℝ) + 1) = (j : ℝ) - i by ring,
    abs_sub_comm (j : ℝ) (i : ℝ)]
  linarith [h2]

/-- Positive semidefiniteness of the stationary fractional Gaussian noise covariance kernel
`(i, j) ↦ fbmIncrementCorr H |i - j|` for every `0 < H ≤ 1`, deduced from
`isCovarianceKernel_fbmCov`. -/
theorem isCovarianceKernel_fbmIncrementCorr {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsCovarianceKernel (fun i j : ℕ ↦ fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j))) := by
  classical
  rw [isCovarianceKernel_iff]; intro I
  let J : Finset ℝ≥0 :=
    I.image (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ≥0)) ∪ I.image (fun i : ℕ ↦ (i : ℝ≥0))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ by
    simp only [Matrix.of_apply, star_trivial]
    rw [show Int.natAbs ((j.val : ℤ) - i.val) = Int.natAbs ((i.val : ℤ) - j.val) by
      rw [← Int.natAbs_neg, neg_sub]]) fun c ↦ ?_
  let d : J → ℝ := fun t ↦
    (∑ i : I, if ((i.val + 1 : ℕ) : ℝ≥0) = t.val then c i else 0) -
    (∑ i : I, if (i.val : ℝ≥0) = t.val then c i else 0)
  have hdirac : ∀ (g : ℝ≥0 → ℝ) (f : I → ℝ≥0), (∀ i : I, f i ∈ J) →
      ∑ t : J, (∑ i : I, if f i = t.val then c i else 0) * g t.val = ∑ i : I, c i * g (f i) := by
    intro g f hf
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single ⟨f i, hf i⟩
      (fun _ _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h.symm))
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have hmem1 : ∀ i : I, ((i.val + 1 : ℕ) : ℝ≥0) ∈ J :=
    fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property)
  have hmem0 : ∀ i : I, (i.val : ℝ≥0) ∈ J :=
    fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)
  have hquad : star c ⬝ᵥ
      ((Matrix.of fun i j : I ↦ fbmIncrementCorr H (Int.natAbs ((i.val : ℤ) - j.val))) *ᵥ c) =
      star d ⬝ᵥ ((Matrix.of fun s t : J ↦ fbmCov H s.val t.val) *ᵥ d) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    have hinner : ∀ s : J, ∑ t : J, fbmCov H s.val t.val * d t =
        (∑ j : I, c j * fbmCov H s.val ((j.val + 1 : ℕ) : ℝ≥0)) -
        (∑ j : I, c j * fbmCov H s.val (j.val : ℝ≥0)) := fun s ↦ by
      simp_rw [d, mul_sub, Finset.sum_sub_distrib, mul_comm (fbmCov H s.val _)]
      rw [hdirac _ _ hmem1, hdirac _ _ hmem0]
    simp_rw [hinner, d, sub_mul, Finset.sum_sub_distrib]
    let Φ : ℝ≥0 → ℝ := fun x ↦
      (∑ j : I, c j * fbmCov H x ((j.val + 1 : ℕ) : ℝ≥0)) - ∑ j : I, c j * fbmCov H x (j.val : ℝ≥0)
    rw [hdirac Φ _ hmem1, hdirac Φ _ hmem0]
    simp_rw [Φ, ← Finset.sum_sub_distrib, Finset.mul_sum, fbmIncrementCorr_eq_fbmCov_diff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact hquad ▸ (isCovarianceKernel_iff.mp
    (isCovarianceKernel_fbmCov hH0 hH1) J).dotProduct_mulVec_nonneg d

/-- For Hurst exponent `H > 1 / 2`, every fractional Gaussian noise increment correlation
`fbmIncrementCorr H k` (`k : ℕ`) is strictly positive. -/
theorem fbmIncrementCorr_pos {H : ℝ} (hH : 1 / 2 < H) (k : ℕ) : 0 < fbmIncrementCorr H k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [fbmIncrementCorr_zero (by linarith)]; exact zero_lt_one
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hlt := (strictConvexOn_rpow (p := 2 * H) (by linarith)).2
      (Set.mem_Ici.mpr (sub_nonneg.mpr hk1)) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ k + 1))
      (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    rw [show (1 / 2 : ℝ) * ((k : ℝ) - 1) + (1 / 2 : ℝ) * ((k : ℝ) + 1) = (k : ℝ) by ring] at hlt
    rw [fbmIncrementCorr_apply, abs_of_nonneg (sub_nonneg.mpr hk1)]; linarith

private lemma tendsto_secondDiff_rpow_div_sq (p : ℝ) :
    Tendsto (fun u : ℝ ↦ ((1 + u) ^ p - 2 + (1 - u) ^ p) / u ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (p * (p - 1))) := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ p - 2 + (1 - t) ^ p
  let g' : ℝ → ℝ := fun t ↦ p * (1 + t) ^ (p - 1) - p * (1 - t) ^ (p - 1)
  have hg'_lim : Tendsto (fun t : ℝ ↦ g' t / (2 * t)) (𝓝[>] (0 : ℝ)) (𝓝 (p * (p - 1))) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (p - 1)) (p - 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := p - 1)
        (Or.inl (by norm_num))
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (p - 1)) (-(p - 1)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub 1).rpow_const (p := p - 1)
        (Or.inl (by norm_num))
    have hsub : HasDerivAt g' (2 * (p * (p - 1))) 0 := by
      convert (h1.const_mul p).sub (h2.const_mul p) using 1; ring
    have hdiv := ((hasDerivAt_iff_tendsto_slope_zero.mp hsub).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ (ht : 0 < t).ne')).div_const (2 : ℝ)
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hdiv
    refine hdiv.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    have hg'0 : g' 0 = 0 := by simp [g']
    simp only [smul_eq_mul, zero_add, hg'0, sub_zero]; field_simp [ht.ne']
  rw [Metric.tendsto_nhdsWithin_nhds] at hg'_lim ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hg'_lim ε hε
  refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun u (hu : 0 < u) hdu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hu] at hdu
  have hu_half : u < 1 / 2 := hdu.trans_le (min_le_right _ _)
  have hg_cont : ContinuousOn g (Icc 0 u) :=
    (((continuousOn_const.add continuousOn_id).rpow_const fun t (ht : t ∈ Icc 0 u) ↦
      Or.inl (by dsimp only [Pi.add_apply, id]; linarith [ht.1])).sub continuousOn_const).add
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Icc 0 u) ↦
        Or.inl (by dsimp only [Pi.sub_apply, id]; linarith [ht.2, hu_half]))
  have hg_deriv : ∀ t ∈ Ioo 0 u, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hd1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p) (Or.inl (by linarith [ht.1]))
    have hd2 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p)
      (Or.inl (by linarith [ht.2, hu_half]))
    exact (show 1 * p * (1 + t) ^ (p - 1) + -1 * p * (1 - t) ^ (p - 1) = g' t by
      dsimp only [g']; ring) ▸ (hd1.sub_const 2).add hd2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hu hg_cont hg_deriv
    (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
    (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
  have hratio_eq : g u / u ^ 2 = g' c / (2 * c) := by
    rw [show g 0 = 0 by dsimp only [g]; norm_num, sub_zero, zero_pow two_ne_zero, sub_zero] at hc_eq
    rw [div_eq_div_iff (pow_pos hu 2).ne' (mul_pos two_pos hc_mem.1).ne']; linarith
  rw [show ((1 + u) ^ p - 2 + (1 - u) ^ p) / u ^ 2 = g u / u ^ 2 from rfl, hratio_eq]
  refine hδ hc_mem.1 ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
  exact hc_mem.2.trans (hdu.trans_le (min_le_left _ _))

/-- For every Hurst exponent `1 / 2 < H < 1`, the fractional Gaussian noise increment correlation
sequence `fbmIncrementCorr H` is a long-range dependent covariance sequence with memory decay
exponent `D = 2 - 2 * H` and constant slowly varying factor `H * (2 * H - 1)`. -/
theorem isLRDCovarianceSeq_fbmIncrementCorr {H : ℝ} (hH_half : 1 / 2 < H) (hH_lt : H < 1) :
    IsLRDCovarianceSeq (fbmIncrementCorr H) (2 - 2 * H) (fun _ ↦ H * (2 * H - 1)) := by
  have hc_pos : 0 < H * (2 * H - 1) := by nlinarith
  refine ⟨by linarith, by linarith, Asymptotics.isSlowlyVarying_const hc_pos, measurable_const, ?_⟩
  have hlim := ((tendsto_secondDiff_rpow_div_sq (2 * H)).comp
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)).div_const
    (2 * (H * (2 * H - 1)))
  rw [show 2 * H * (2 * H - 1) / (2 * (H * (2 * H - 1))) = 1 by
    field_simp [hc_pos.ne', (by linarith : 2 * H - 1 ≠ 0)]] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hadd : (1 + (k : ℝ)⁻¹) ^ (2 * H) = ((k : ℝ) + 1) ^ (2 * H) / (k : ℝ) ^ (2 * H) := by
    rw [show 1 + (k : ℝ)⁻¹ = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne'],
      Real.div_rpow (by positivity) hk_pos.le]
  have hsub : (1 - (k : ℝ)⁻¹) ^ (2 * H) = |(k : ℝ) - 1| ^ (2 * H) / (k : ℝ) ^ (2 * H) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hk_ge),
      show 1 - (k : ℝ)⁻¹ = ((k : ℝ) - 1) / (k : ℝ) by field_simp [hk_pos.ne'],
      Real.div_rpow (sub_nonneg.mpr hk_ge) hk_pos.le]
  have hpow : (k : ℝ) ^ (-(2 - 2 * H)) = (k : ℝ) ^ (2 * H) * ((k : ℝ)⁻¹) ^ 2 := by
    rw [show -(2 - 2 * H) = 2 * H + (-2 : ℝ) by ring, Real.rpow_add hk_pos,
      Real.rpow_neg hk_pos.le, Real.rpow_two, inv_pow]
  simp only [Function.comp_apply, fbmIncrementCorr_apply, hadd, hsub, hpow]
  field_simp [(Real.rpow_pos_of_pos hk_pos (2 * H)).ne', hk_pos.ne', hc_pos.ne']

/-- The identically zero sequence is not a long-range dependent covariance sequence for any
parameters `D` and `L`. -/
theorem not_isLRDCovarianceSeq_zero (D : ℝ) (L : ℝ → ℝ) :
    ¬ IsLRDCovarianceSeq (fun _ ↦ 0) D L := fun h ↦ by
  have h0 : Tendsto (fun k : ℕ ↦ (0 : ℝ) / ((k : ℝ) ^ (-D) * L k)) atTop (𝓝 0) := by
    simpa only [zero_div] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)
  exact zero_ne_one (tendsto_nhds_unique h0 h.tendsto_div)

/-- Non-vacuity witness: there exists a strictly positive LRD covariance sequence (realized by
fractional Gaussian noise increments at `H = 3 / 4`). -/
theorem exists_nontrivial_isLRDCovarianceSeq :
    ∃ r D L, (∀ k, 0 < r k) ∧ IsLRDCovarianceSeq r D L :=
  ⟨fbmIncrementCorr (3 / 4), 2 - 2 * (3 / 4), fun _ ↦ (3 / 4) * (2 * (3 / 4) - 1),
    fbmIncrementCorr_pos (by norm_num),
    isLRDCovarianceSeq_fbmIncrementCorr (by norm_num) (by norm_num)⟩

/-- Non-tautology witness for `IsLRDCovarianceSeq`. -/
theorem exists_not_isLRDCovarianceSeq : ∃ r D L, ¬ IsLRDCovarianceSeq r D L :=
  ⟨fun _ ↦ 0, 1 / 2, fun _ ↦ 1, not_isLRDCovarianceSeq_zero _ _⟩

/-! ### 3. Discrete Karamata Power-Sum and Toeplitz Double-Sum Asymptotics -/

private lemma sum_toeplitz_eq (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (Int.natAbs ((i : ℤ) - j)) =
      (n : ℝ) * f 0 + 2 * ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ j ∈ Finset.range n, f (Int.natAbs ((n : ℤ) - j)) =
        ∑ k ∈ Finset.Ico 1 (n + 1), f k :=
      Finset.sum_bij (fun j _ ↦ n - j)
        (fun j hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ _ ↦ by
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun k hk ↦ ⟨n - k, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
          by have := Finset.mem_Ico.mp hk; omega⟩)
        (fun j hj ↦ by
          have := Finset.mem_range.mp hj
          rw [show (n : ℤ) - j = ((n - j : ℕ) : ℤ) by omega, Int.natAbs_natCast])
    have hcol : ∑ i ∈ Finset.range n, f (Int.natAbs ((i : ℤ) - n)) =
        ∑ k ∈ Finset.Ico 1 (n + 1), f k :=
      (Finset.sum_congr rfl fun _ _ ↦ by rw [← Int.natAbs_neg, neg_sub]).trans hrow
    have hlhs : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        f (Int.natAbs ((i : ℤ) - j)) =
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (Int.natAbs ((i : ℤ) - j))) +
          f 0 + 2 * ∑ k ∈ Finset.Ico 1 (n + 1), f k := by
      rw [Finset.sum_range_succ]; simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib, sub_self, Int.natAbs_zero, hrow, hcol]; ring
    have hrhs_diff : ∑ k ∈ Finset.Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - k) * f k =
        (∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * f k) + ∑ k ∈ Finset.Ico 1 (n + 1), f k := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hn),
          Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hn)]
        simp only [Nat.cast_add, Nat.cast_one]
        rw [show (∑ k ∈ Finset.Ico 1 n, ((n : ℝ) + 1 - k) * f k) =
          (∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * f k) + ∑ k ∈ Finset.Ico 1 n, f k by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        ring
    rw [hlhs, ih, hrhs_diff, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_toeplitz_offDiag_eq (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if i = j then (0 : ℝ) else f (Int.natAbs ((i : ℤ) - j))) =
      2 * ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * f k := by
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else f k
  have hfg : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if i = j then (0 : ℝ) else f (Int.natAbs ((i : ℤ) - j))) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g (Int.natAbs ((i : ℤ) - j)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [g, Int.natAbs_eq_zero, sub_eq_zero, Int.natCast_inj]
  rw [hfg, sum_toeplitz_eq g n, show g 0 = 0 from ite_eq_left rfl, mul_zero, zero_add]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun k hk ↦ by
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    simp [g, hk0])

/-- **Discrete Karamata power-sum asymptotics**: for Borel measurable slowly varying `L` and
exponent `α < 1`,
`(∑ k ∈ Finset.Ico 1 n, k^(-α) * L k) / (n^(1 - α) * L n) → (1 - α)⁻¹` as `n → ∞`. -/
theorem tendsto_sum_rpow_mul_slowlyVarying_div {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hmeas : Measurable L) {α : ℝ} (hα : α < 1) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-α) * L k) /
      ((n : ℝ) ^ (1 - α) * L n)) atTop (𝓝 (1 - α)⁻¹) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-α + 1) * L n / (-α + 1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually hL.eventually_pos] with n hn hLn
    exact div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne' hLn.ne')
      (by linarith)
  have hIcc : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-α) * L k) /
      ((n : ℝ) ^ (1 - α) * L n)) atTop (𝓝 (1 - α)⁻¹) := by
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp
      (hL.isEquivalent_sum_Icc_rpow_mul hmeas (β := -α) (by linarith))).div_const (1 - α)
    rw [one_div] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    dsimp only [Pi.div_apply]; rw [show (-α + 1 : ℝ) = 1 - α by ring]; field_simp [h1α.ne']
  have hlast : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-α) * L n) / ((n : ℝ) ^ (1 - α) * L n))
      atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually hL.eventually_ne_zero] with n hn hLn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow : (n : ℝ) ^ (1 - α) = (n : ℝ) * (n : ℝ) ^ (-α) := by
      rw [show (1 - α : ℝ) = 1 + (-α) by ring, Real.rpow_add hn_pos, Real.rpow_one]
    simp only [Function.comp_apply, hpow]
    field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (-α)).ne', hLn]
  simpa only [sub_zero] using (hIcc.sub hlast).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext; simp, Finset.sum_Ico_succ_top hn,
      add_div, add_sub_cancel_right]⟩)

/-- **Discrete Karamata Toeplitz double-sum asymptotics**: for Borel measurable slowly varying `L`
and exponent `α < 1`, the normalized off-diagonal Toeplitz double sum of `|i - j|^(-α) * L(|i - j|)`
converges to `2 / ((1 - α) * (2 - α))`. -/
theorem tendsto_sum_toeplitz_rpow_mul_slowlyVarying_div {L : ℝ → ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hmeas : Measurable L) {α : ℝ} (hα : α < 1) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if i = j then (0 : ℝ)
        else (Int.natAbs ((i : ℤ) - j) : ℝ) ^ (-α) * L (Int.natAbs ((i : ℤ) - j))) /
      ((n : ℝ) ^ (2 - α) * L n)) atTop (𝓝 (2 / ((1 - α) * (2 - α)))) := by
  have hdiff := ((tendsto_sum_rpow_mul_slowlyVarying_div hL hmeas hα).const_mul 2).sub
    ((tendsto_sum_rpow_mul_slowlyVarying_div hL hmeas (α := α - 1) (by linarith)).const_mul 2)
  rw [show 2 * (1 - α)⁻¹ - 2 * (1 - (α - 1))⁻¹ = 2 / ((1 - α) * (2 - α)) by
    rw [show 1 - (α - 1) = 2 - α by ring]
    field_simp [(sub_pos.mpr hα).ne', (by linarith : 0 < 2 - α).ne']; ring] at hdiff
  refine hdiff.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sum_toeplitz_offDiag_eq (fun k ↦ (k : ℝ) ^ (-α) * L k) n]
  have hsplit : ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * ((k : ℝ) ^ (-α) * L k) =
      (n : ℝ) * (∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-α) * L k) -
      ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-(α - 1)) * L k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1
    have hkp : (k : ℝ) * (k : ℝ) ^ (-α) = (k : ℝ) ^ (-(α - 1)) := by
      rw [show -(α - 1) = 1 + (-α) by ring, Real.rpow_add hk_pos, Real.rpow_one]
    linear_combination -L k * hkp
  have hpow1 : (n : ℝ) ^ (2 - α) = (n : ℝ) * (n : ℝ) ^ (1 - α) := by
    rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add hn_pos, Real.rpow_one]
  rw [hsplit, show (1 - (α - 1) : ℝ) = 2 - α by ring, mul_sub, sub_div, hpow1]
  congr 1
  · field_simp [hn_pos.ne']
  · rw [mul_div_assoc]

/-! ### 4. LRD Toeplitz Double-Sum Asymptotics, Sandwich Bounds, and Decay Estimates -/

private lemma eventually_rpow_neg_le_slowlyVarying {M : ℝ → ℝ}
    (hM : Asymptotics.IsSlowlyVarying M) (hmeas : Measurable M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-δ) ≤ M k := by
  filter_upwards [eventually_ge_atTop 1,
    ((hM.tendsto_rpow_mul_atTop hmeas hδ).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with k hk hge
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Real.rpow_neg hk_pos.le]
  exact (inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hk_pos δ)).mpr hge

private lemma eventually_slowlyVarying_le_rpow {M : ℝ → ℝ}
    (hM : Asymptotics.IsSlowlyVarying M) (hmeas : Measurable M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, M k ≤ (k : ℝ) ^ δ := by
  filter_upwards [eventually_ge_atTop 1,
    ((hM.tendsto_rpow_neg_mul_nhds_zero hmeas hδ).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one)] with k hk hlt
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [Function.comp_apply, Real.rpow_neg hk_pos.le] at hlt
  simpa only [mul_one] using (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hk_pos δ)).mp hlt.le

private lemma exists_le_rpow_of_eventually {f : ℕ → ℝ} {ρ : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hev : ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ ρ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → f n ≤ C * (n : ℝ) ^ ρ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC₀
  refine ⟨max C₀ (∑ n ∈ Finset.Ico 1 N, f n / (n : ℝ) ^ ρ),
    hC₀_pos.trans_le (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hlt : n < N
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos ρ)).mp
      ((Finset.single_le_sum (fun j _ ↦ div_nonneg (hf j) (Real.rpow_nonneg (Nat.cast_nonneg j) _))
        (Finset.mem_Ico.mpr ⟨hn, hlt⟩)).trans (le_max_right _ _))
  · exact (hN n (not_lt.mp hlt)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le ρ))

private lemma tendsto_const_mul_rpow_neg_zero (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-ε)) atTop (𝓝 0) := by
  simpa only [mul_zero, Function.comp_apply] using
    ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul C

private lemma tendsto_sum_toeplitz_of_tendsto_div (a : ℕ → ℝ) (M : ℝ → ℝ) (α : ℝ)
    (hM : Asymptotics.IsSlowlyVarying M) (hmeas : Measurable M) (hα : α < 1)
    (ha : Tendsto (fun k : ℕ ↦ a k / ((k : ℝ) ^ (-α) * M k)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a (Int.natAbs ((i : ℤ) - j))) /
      ((n : ℝ) ^ (2 - α) * M n)) atTop (𝓝 (2 / ((1 - α) * (2 - α)))) := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-α) * M k
  let Sg : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if i = j then (0 : ℝ) else g (Int.natAbs ((i : ℤ) - j))
  let Sa : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    a (Int.natAbs ((i : ℤ) - j))
  have hSg := tendsto_sum_toeplitz_rpow_mul_slowlyVarying_div hM hmeas hα
  have hdiff_zero : Tendsto (fun n : ℕ ↦ (Sa n - Sg n) / ((n : ℝ) ^ (2 - α) * M n))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let L0 : ℝ := 2 / ((1 - α) * (2 - α))
    have hL0_pos : 0 < L0 := div_pos two_pos (mul_pos (by linarith) (by linarith))
    let η : ℝ := ε / (2 * (L0 + 1))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and <|
      (tendsto_natCast_atTop_atTop.eventually hM.eventually_pos).and <|
      ha.eventually (Metric.ball_mem_nhds 1 hη_pos)
    let Chead : ℝ := |a 0| + 2 * ∑ k ∈ Finset.Ico 1 K₀, (|a k - g k| + η * |g k|)
    have h_inv_zero : Tendsto (fun n : ℕ ↦ Chead * (n : ℝ) / ((n : ℝ) ^ (2 - α) * M n))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ Chead * ((n : ℝ) ^ (1 - α) * M n)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
          ((hM.tendsto_rpow_mul_atTop hmeas (by linarith : 0 < 1 - α)).comp
            tendsto_natCast_atTop_atTop)).const_mul Chead
      refine h0.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [show (n : ℝ) ^ (2 - α) = (n : ℝ) * (n : ℝ) ^ (1 - α) by
        rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add hn_pos, Real.rpow_one],
        mul_assoc (n : ℝ), div_eq_mul_inv, mul_inv]
      linear_combination -Chead * ((n : ℝ) ^ (1 - α) * M n)⁻¹ * (mul_inv_cancel₀ hn_pos.ne')
    obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_ge_atTop (max 1 K₀)).and <|
      (tendsto_natCast_atTop_atTop.eventually hM.eventually_pos).and <|
      (h_inv_zero.eventually (gt_mem_nhds (half_pos hε))).and <|
      hSg.eventually (gt_mem_nhds (lt_add_one L0))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn_ge, hMn_pos, hinv_lt, hSg_lt⟩ := hN n hn
    have hn1 : 1 ≤ n := (le_max_left 1 K₀).trans hn_ge
    have hnK : K₀ ≤ n := (le_max_right 1 K₀).trans hn_ge
    have hK₀1 : 1 ≤ K₀ := (hK₀ K₀ le_rfl).1
    have hdenom_pos : 0 < (n : ℝ) ^ (2 - α) * M n :=
      mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _) hMn_pos
    have hdiff_eq : Sa n - Sg n = (n : ℝ) * a 0 +
        2 * (∑ k ∈ Finset.Ico 1 K₀, ((n : ℝ) - k) * (a k - g k)) +
        2 * (∑ k ∈ Finset.Ico K₀ n, ((n : ℝ) - k) * (a k - g k)) := by
      dsimp only [Sa, Sg]; rw [sum_toeplitz_eq a n, sum_toeplitz_offDiag_eq g n]
      have hsub : (∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * a k) -
          (∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * g k) =
          (∑ k ∈ Finset.Ico 1 K₀, ((n : ℝ) - k) * (a k - g k)) +
          ∑ k ∈ Finset.Ico K₀ n, ((n : ℝ) - k) * (a k - g k) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_Ico_consecutive _ hK₀1 hnK]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have htail_bound : |∑ k ∈ Finset.Ico K₀ n, ((n : ℝ) - k) * (a k - g k)| ≤
        η * ∑ k ∈ Finset.Ico K₀ n, ((n : ℝ) - k) * g k := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      obtain ⟨hk_ge, hk_lt⟩ := Finset.mem_Ico.mp hk
      obtain ⟨hk1, hMk_pos, hball⟩ := hK₀ k hk_ge
      have hgk_pos : 0 < g k := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk1) _) hMk_pos
      have hnk : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr hk_lt.le)
      rw [Real.dist_eq, div_sub_one hgk_pos.ne', abs_div, abs_of_pos hgk_pos] at hball
      rw [abs_mul, abs_of_nonneg hnk]; nlinarith [(div_lt_iff₀ hgk_pos).mp hball]
    have hhead_le : ∀ f : ℕ → ℝ, |∑ k ∈ Finset.Ico 1 K₀, ((n : ℝ) - k) * f k| ≤
        (n : ℝ) * ∑ k ∈ Finset.Ico 1 K₀, |f k| := fun f ↦ by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hkle : (k : ℝ) ≤ n := Nat.cast_le.mpr ((Finset.mem_Ico.mp hk).2.le.trans hnK)
      rw [abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg (f k)]
    have htail_g : 2 * ∑ k ∈ Finset.Ico K₀ n, ((n : ℝ) - k) * g k ≤
        Sg n + 2 * (n : ℝ) * ∑ k ∈ Finset.Ico 1 K₀, |g k| := by
      have hSg_eq : Sg n = 2 * ((∑ k ∈ Finset.Ico 1 K₀, ((n : ℝ) - k) * g k) +
          ∑ k ∈ Finset.Ico K₀ n, ((n : ℝ) - k) * g k) := by
        rw [Finset.sum_Ico_consecutive _ hK₀1 hnK]; exact sum_toeplitz_offDiag_eq g n
      linarith [hSg_eq, neg_abs_le (∑ k ∈ Finset.Ico 1 K₀, ((n : ℝ) - k) * g k), hhead_le g]
    have hnum_le : |Sa n - Sg n| ≤ Chead * (n : ℝ) + η * Sg n := by
      have htri : |Sa n - Sg n| ≤ (n : ℝ) * |a 0| +
          2 * |∑ k ∈ Finset.Ico 1 K₀, ((n : ℝ) - k) * (a k - g k)| +
          2 * |∑ k ∈ Finset.Ico K₀ n, ((n : ℝ) - k) * (a k - g k)| := by
        have h1 := hdiff_eq ▸ (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hna : |(n : ℝ) * a 0| = (n : ℝ) * |a 0| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        have h2a : ∀ x : ℝ, |2 * x| = 2 * |x| := fun x ↦ by rw [abs_mul, abs_of_pos two_pos]
        rwa [hna, h2a, h2a] at h1
      have hCeq : Chead * (n : ℝ) = (n : ℝ) * |a 0| +
          2 * ((n : ℝ) * ∑ k ∈ Finset.Ico 1 K₀, |a k - g k|) +
          η * (2 * (n : ℝ) * ∑ k ∈ Finset.Ico 1 K₀, |g k|) := by
        dsimp only [Chead]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      nlinarith [htri, hhead_le (fun k ↦ a k - g k), htail_bound, htail_g, hCeq]
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hdenom_pos]
    calc |Sa n - Sg n| / ((n : ℝ) ^ (2 - α) * M n)
        ≤ Chead * (n : ℝ) / ((n : ℝ) ^ (2 - α) * M n) +
          η * (Sg n / ((n : ℝ) ^ (2 - α) * M n)) := by
          rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right hnum_le hdenom_pos.le
      _ < ε / 2 + η * (L0 + 1) := by nlinarith [hinv_lt, hSg_lt]
      _ = ε := by dsimp only [η]; field_simp [(by positivity : (0 : ℝ) < L0 + 1).ne']; ring
  simpa only [add_zero] using (hSg.add hdiff_zero).congr fun n ↦ by dsimp only [Sa, Sg]; ring

namespace IsLRDCovarianceSeq

variable {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- **LRD Toeplitz double-sum asymptotics** for `r(|i - j|)^m`: for `m * D < 1`,
`(∑ i < n, ∑ j < n, r(|i - j|)^m) / (n^(2 - m D) * L(n)^m) → 2 / ((1 - m D) * (2 - m D))`. -/
theorem tendsto_sum_toeplitz_pow_div (h : IsLRDCovarianceSeq r D L) {m : ℕ}
    (hmD : (m : ℝ) * D < 1) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, r (Int.natAbs ((i : ℤ) - j)) ^ m) /
      ((n : ℝ) ^ (2 - (m : ℝ) * D) * L n ^ m))
      atTop (𝓝 (2 / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)))) := by
  refine tendsto_sum_toeplitz_of_tendsto_div (fun k ↦ r k ^ m) (fun x ↦ L x ^ m) ((m : ℝ) * D)
    (h.isSlowlyVarying_pow m) (h.measurable_L.pow_const m) hmD ?_
  have hpow := h.tendsto_div.pow m; rw [one_pow] at hpow
  refine hpow.congr' (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
  rw [div_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (-D)) m,
    ← Real.rpow_mul (Nat.cast_nonneg k), show -D * (m : ℝ) = -((m : ℝ) * D) by ring]

/-- **LRD Toeplitz double-sum asymptotics** for `|r(|i - j|)|^m`: for `m * D < 1`,
`(∑ i < n, ∑ j < n, |r(|i - j|)|^m) / (n^(2 - m D) * L(n)^m) → 2 / ((1 - m D) * (2 - m D))`. -/
theorem tendsto_sum_toeplitz_abs_pow_div (h : IsLRDCovarianceSeq r D L) {m : ℕ}
    (hmD : (m : ℝ) * D < 1) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |r (Int.natAbs ((i : ℤ) - j))| ^ m) /
      ((n : ℝ) ^ (2 - (m : ℝ) * D) * L n ^ m))
      atTop (𝓝 (2 / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)))) := by
  refine tendsto_sum_toeplitz_of_tendsto_div (fun k ↦ |r k| ^ m) (fun x ↦ L x ^ m) ((m : ℝ) * D)
    (h.isSlowlyVarying_pow m) (h.measurable_L.pow_const m) hmD ?_
  have hpow := h.tendsto_div.pow m; rw [one_pow] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1, h.eventually_pos_r] with k _ hrk
  rw [abs_of_pos hrk, div_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (-D)) m,
    ← Real.rpow_mul (Nat.cast_nonneg k), show -D * (m : ℝ) = -((m : ℝ) * D) by ring]

/-- **Polynomial sandwich bounds**: if `v : ℕ → ℝ` is strictly positive on `k ≥ 1` and
`v k / (k^(2 - m D) * L(k)^m) → c_v > 0`, then for every `δ > 0` there exist `c₁, c₂ > 0` such that
`c₁ * k^(2 - m D - δ) ≤ v k ≤ c₂ * k^(2 - m D + δ)` for all `k ≥ 1`. -/
theorem exists_rpow_sandwich_of_tendsto (h : IsLRDCovarianceSeq r D L) {m : ℕ}
    {v : ℕ → ℝ} (hv_pos : ∀ k : ℕ, 1 ≤ k → 0 < v k) {c_v : ℝ} (hc_v : 0 < c_v)
    (hv : Tendsto (fun k : ℕ ↦ v k / ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m)) atTop (𝓝 c_v))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ (2 - (m : ℝ) * D - δ) ≤ v k ∧
      v k ≤ c₂ * (k : ℝ) ^ (2 - (m : ℝ) * D + δ) := by
  have hLm := h.isSlowlyVarying_pow m
  have hLm_meas : Measurable (fun x ↦ L x ^ m) := h.measurable_L.pow_const m
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and <|
    (tendsto_natCast_atTop_atTop.eventually hLm.eventually_pos).and <|
    (eventually_rpow_neg_le_slowlyVarying hLm hLm_meas hδ).and <|
    (eventually_slowlyVarying_le_rpow hLm hLm_meas hδ).and <|
    (hv.eventually (lt_mem_nhds (half_lt_self hc_v))).and
    (hv.eventually (gt_mem_nhds (lt_mul_of_one_lt_left hc_v one_lt_two)))
  let S : Finset ℕ := Finset.Ico 1 (max 2 K₀)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let c₁ : ℝ := min (c_v / 2) (S.inf' hS_ne fun k ↦ v k / (k : ℝ) ^ (2 - (m : ℝ) * D - δ))
  let c₂ : ℝ := max (2 * c_v) (S.sup' hS_ne fun k ↦ v k / (k : ℝ) ^ (2 - (m : ℝ) * D + δ))
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hc_v) ((Finset.lt_inf'_iff hS_ne).mpr fun k hk ↦
    div_pos (hv_pos k (Finset.mem_Ico.mp hk).1)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1) _))
  refine ⟨c₁, hc₁_pos, c₂, (mul_pos two_pos hc_v).trans_le (le_max_left _ _), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hlt : k < K₀
  · have hkS : k ∈ S := Finset.mem_Ico.mpr ⟨hk, hlt.trans_le (le_max_right _ _)⟩
    exact ⟨(le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mp
        ((min_le_right _ _).trans (Finset.inf'_le _ hkS)),
      (div_le_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mp
        ((Finset.le_sup' (fun k ↦ v k / (k : ℝ) ^ (2 - (m : ℝ) * D + δ)) hkS).trans
          (le_max_right _ _))⟩
  · obtain ⟨_, hLmk_pos, hlow, hhigh, hv_lo, hv_hi⟩ := hK₀ k (not_lt.mp hlt)
    have hdenom : 0 < (k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m :=
      mul_pos (Real.rpow_pos_of_pos hk_pos _) hLmk_pos
    constructor
    · calc c₁ * (k : ℝ) ^ (2 - (m : ℝ) * D - δ)
          ≤ c_v / 2 * ((k : ℝ) ^ (2 - (m : ℝ) * D) * (k : ℝ) ^ (-δ)) := by
            rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hk_pos.le _)
        _ ≤ c_v / 2 * ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m) := by gcongr
        _ ≤ v k := (le_div_iff₀ hdenom).mp hv_lo.le
    · calc v k
          ≤ 2 * c_v * ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m) := (div_le_iff₀ hdenom).mp hv_hi.le
        _ ≤ 2 * c_v * ((k : ℝ) ^ (2 - (m : ℝ) * D) * (k : ℝ) ^ δ) := by gcongr
        _ ≤ c₂ * (k : ℝ) ^ (2 - (m : ℝ) * D + δ) := by
            rw [Real.rpow_add hk_pos]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma exists_abs_le_rpow (h : IsLRDCovarianceSeq r D L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → |r k| ≤ C * (k : ℝ) ^ (-D + δ) := by
  refine exists_le_rpow_of_eventually (fun _ ↦ abs_nonneg _) ⟨2, two_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually h.isSlowlyVarying.eventually_pos,
    eventually_slowlyVarying_le_rpow h.isSlowlyVarying h.measurable_L hδ,
    h.tendsto_div.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with k hk hLk hL_le hball
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdenom : 0 < (k : ℝ) ^ (-D) * L k := mul_pos (Real.rpow_pos_of_pos hk_pos (-D)) hLk
  rw [Real.dist_eq] at hball
  have habs : |r k / ((k : ℝ) ^ (-D) * L k)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (r k / ((k : ℝ) ^ (-D) * L k)) 1; rw [abs_one] at this; linarith
  rw [abs_div, abs_of_pos hdenom] at habs
  calc |r k| ≤ 2 * ((k : ℝ) ^ (-D) * L k) := (div_le_iff₀ hdenom).mp habs
    _ ≤ 2 * ((k : ℝ) ^ (-D) * (k : ℝ) ^ δ) := by gcongr
    _ = 2 * (k : ℝ) ^ (-D + δ) := by rw [← Real.rpow_add hk_pos]

private lemma exists_sum_Ico_rpow_le {α : ℝ} (hα : α < 1) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-α) ≤ C * (n : ℝ) ^ (1 - α) := by
  have hlim := tendsto_sum_rpow_mul_slowlyVarying_div
    (Asymptotics.isSlowlyVarying_const zero_lt_one) measurable_const hα
  simp only [mul_one] at hlim
  refine exists_le_rpow_of_eventually
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    ⟨(1 - α)⁻¹ + 1, add_pos (inv_pos.mpr (sub_pos.mpr hα)) zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds (lt_add_one (1 - α)⁻¹))] with n hn hlt
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mp hlt.le

/-- **Higher-order `(m + 1)`-th power Toeplitz decay**: for any `m` with `m * D < 1` and any
positive sequence `v` with `v k / (k^(2 - m D) * L(k)^m) → c_v > 0`, there exist `γ > 0` and
`C > 0` such that
`(∑ i < n, ∑ j < n, |r(|i - j|)|^(m + 1)) / v n ≤ C * n^(-γ)` for all `n ≥ 1`, uniformly across
all three regimes `(m + 1) * D < 1`, `= 1`, and `> 1`. -/
theorem exists_sum_toeplitz_abs_pow_succ_div_le (h : IsLRDCovarianceSeq r D L) {m : ℕ}
    (hmD : (m : ℝ) * D < 1) {v : ℕ → ℝ} (hv_pos : ∀ k : ℕ, 1 ≤ k → 0 < v k)
    {c_v : ℝ} (hc_v : 0 < c_v)
    (hv : Tendsto (fun k : ℕ ↦ v k / ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m)) atTop (𝓝 c_v)) :
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        |r (Int.natAbs ((i : ℤ) - j))| ^ (m + 1)) / v n ≤ C * (n : ℝ) ^ (-γ) := by
  let η : ℝ := min (D / 2) ((1 - (m : ℝ) * D) / 2)
  have hη_pos : 0 < η := lt_min (half_pos h.D_pos) (half_pos (sub_pos.mpr hmD))
  let α : ℝ := (m : ℝ) * D + η
  have hα_lt : α < 1 := by dsimp only [α]; linarith [min_le_right (D / 2) ((1 - (m : ℝ) * D) / 2)]
  let δ₁ : ℝ := η / ((m + 1 : ℕ) : ℝ)
  obtain ⟨C_r, hCr_pos, hCr⟩ := h.exists_abs_le_rpow (div_pos hη_pos (by positivity) : 0 < δ₁)
  obtain ⟨C_s, hCs_pos, hCs⟩ := exists_sum_Ico_rpow_le hα_lt
  obtain ⟨c₁, hc₁_pos, _, _, hsand⟩ :=
    h.exists_rpow_sandwich_of_tendsto hv_pos hc_v hv (half_pos hη_pos)
  let C : ℝ := (|r 0| ^ (m + 1) + 2 * C_r ^ (m + 1) * C_s) / c₁
  refine ⟨η / 2, half_pos hη_pos, C, div_pos (by positivity) hc₁_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm_le : ∀ k : ℕ, 1 ≤ k → |r k| ^ (m + 1) ≤ C_r ^ (m + 1) * (k : ℝ) ^ (-α) := by
    intro k hk
    have hpow := pow_le_pow_left₀ (abs_nonneg (r k)) (hCr k hk) (m + 1)
    rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (-D + δ₁)) (m + 1),
      ← Real.rpow_mul (Nat.cast_nonneg k)] at hpow
    have hexp : (-D + δ₁) * ((m + 1 : ℕ) : ℝ) ≤ -α := by
      have hδm : δ₁ * ((m + 1 : ℕ) : ℝ) = η :=
        div_mul_cancel₀ η (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)).ne'
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      dsimp only [α]; nlinarith [hδm, hcast, min_le_left (D / 2) ((1 - (m : ℝ) * D) / 2)]
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) hexp) (pow_nonneg hCr_pos.le _))
  have hnum_le : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      |r (Int.natAbs ((i : ℤ) - j))| ^ (m + 1) ≤
      (|r 0| ^ (m + 1) + 2 * C_r ^ (m + 1) * C_s) * (n : ℝ) ^ (2 - α) := by
    rw [sum_toeplitz_eq (fun k ↦ |r k| ^ (m + 1)) n]
    have hsum_le : ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * |r k| ^ (m + 1) ≤
        C_r ^ (m + 1) * C_s * (n : ℝ) ^ (2 - α) := by
      calc ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * |r k| ^ (m + 1)
          ≤ ∑ k ∈ Finset.Ico 1 n, (n : ℝ) * (C_r ^ (m + 1) * (k : ℝ) ^ (-α)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul
              (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hterm_le k (Finset.mem_Ico.mp hk).1)
              (pow_nonneg (abs_nonneg _) _) hn_pos.le
        _ = (n : ℝ) * (C_r ^ (m + 1) * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-α)) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (n : ℝ) * (C_r ^ (m + 1) * (C_s * (n : ℝ) ^ (1 - α))) := by gcongr; exact hCs n hn
        _ = C_r ^ (m + 1) * C_s * (n : ℝ) ^ (2 - α) := by
            rw [show (n : ℝ) ^ (2 - α) = (n : ℝ) * (n : ℝ) ^ (1 - α) by
              rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add hn_pos, Real.rpow_one]]
            ring
    have hnpow1 : (n : ℝ) ≤ (n : ℝ) ^ (2 - α) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n)
          (by linarith : (1 : ℝ) ≤ 2 - α)
    nlinarith [pow_nonneg (abs_nonneg (r 0)) (m + 1), hnpow1, hsum_le]
  calc (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          |r (Int.natAbs ((i : ℤ) - j))| ^ (m + 1)) / v n
      ≤ ((|r 0| ^ (m + 1) + 2 * C_r ^ (m + 1) * C_s) * (n : ℝ) ^ (2 - α)) /
          (c₁ * (n : ℝ) ^ (2 - (m : ℝ) * D - η / 2)) :=
        div_le_div₀ (by positivity) hnum_le
          (mul_pos hc₁_pos (Real.rpow_pos_of_pos hn_pos _)) (hsand n hn).1
    _ = C * (n : ℝ) ^ (-(η / 2)) := by
        dsimp only [C]; rw [mul_div_mul_comm, ← Real.rpow_sub hn_pos]
        congr 2; dsimp only [α]; ring

end IsLRDCovarianceSeq

/-- If a block-length sequence `l : ℕ → ℕ` diverges to `+∞` and satisfies
`l(n) = O(n^(1 - ε))` for some `ε > 0`, then eventually `1 ≤ l n` and `2 * l n ≤ n`. -/
theorem eventually_one_le_and_two_mul_le_of_isBigO_rpow {l : ℕ → ℕ} {ε : ℝ}
    (hl_top : Tendsto l atTop atTop) (hε : 0 < ε)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∀ᶠ n in atTop, 1 ≤ l n ∧ 2 * l n ≤ n := by
  obtain ⟨C, _, hC⟩ := hl_O.exists_pos
  filter_upwards [eventually_ge_atTop 1, hl_top.eventually_ge_atTop 1, hC.bound,
    (tendsto_const_mul_rpow_neg_zero (2 * C) hε).eventually (gt_mem_nhds zero_lt_one)]
    with n hn1 hl1 hln hlt
  refine ⟨hl1, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hln
  have h2l : (2 : ℝ) * (l n : ℝ) ≤ (n : ℝ) :=
    calc (2 : ℝ) * (l n : ℝ) ≤ 2 * (C * (n : ℝ) ^ (1 - ε)) := by gcongr
      _ = (2 * C * (n : ℝ) ^ (-ε)) * (n : ℝ) := by
          rw [show (1 - ε : ℝ) = -ε + 1 by ring, Real.rpow_add hn_pos, Real.rpow_one]; ring
      _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hlt.le hn_pos.le
      _ = (n : ℝ) := one_mul _
  exact_mod_cast h2l

namespace IsLRDCovarianceSeq

variable {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- **Block variance ratio decay**: under `1 ≤ m`, `l n → ∞`, `0 < ε < 1`,
`l n = O(n^(1 - ε))`, and `v k / (k^(2 - m D) * L(k)^m) → c_v > 0`, there exist `lam > 0`
and `C > 0` such that eventually
`((l n : ℝ) / n)^2 * (v n / v (l n)) ≤ C * (l n)^(-lam)`. -/
theorem exists_block_variance_ratio_le_rpow (h : IsLRDCovarianceSeq r D L) {m : ℕ}
    (hm : 1 ≤ m) {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)))
    {v : ℕ → ℝ} {c_v : ℝ} (hc_v : 0 < c_v)
    (hv : Tendsto (fun k : ℕ ↦ v k / ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m)) atTop (𝓝 c_v)) :
    ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      ((l n : ℝ) / n) ^ 2 * (v n / v (l n)) ≤ C * (l n : ℝ) ^ (-lam) := by
  have hmD_pos : 0 < (m : ℝ) * D := mul_pos (by exact_mod_cast hm) h.D_pos
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  obtain ⟨T, _, hT_posL, hpot⟩ := (h.isSlowlyVarying_pow m).exists_potter_bound
    (h.measurable_L.pow_const m) one_lt_two (half_pos hmD_pos)
  obtain ⟨C_O, hCO_pos, hCO⟩ := hl_O.exists_pos
  let lam : ℝ := ε * ((m : ℝ) * D) / (2 * (1 - ε))
  let C : ℝ := 8 * C_O ^ (((m : ℝ) * D) / (2 * (1 - ε)))
  refine ⟨lam, div_pos (mul_pos hε0 hmD_pos) (mul_pos two_pos h1ε),
    C, mul_pos (by norm_num) (Real.rpow_pos_of_pos hCO_pos _), ?_⟩
  filter_upwards [eventually_one_le_and_two_mul_le_of_isBigO_rpow hl_top hε0 hl_O,
    (tendsto_natCast_atTop_atTop.comp hl_top).eventually (eventually_ge_atTop T),
    hv.eventually (gt_mem_nhds (lt_mul_of_one_lt_left hc_v one_lt_two)),
    (hv.comp hl_top).eventually (lt_mem_nhds (half_lt_self hc_v)),
    hCO.bound] with n ⟨hl1, h2l⟩ hTl hv_hi hvl_lo hO
  have hl_pos : (0 : ℝ) < l n := Nat.cast_pos.mpr hl1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl_le_n : (l n : ℝ) ≤ n := by exact_mod_cast (by omega : l n ≤ n)
  have hLn_pos : 0 < L n ^ m := hT_posL n (hTl.trans hl_le_n)
  have hLl_pos : 0 < L (l n) ^ m := hT_posL (l n) hTl
  have hpot_step : L n ^ m / L (l n) ^ m ≤ 2 * ((n : ℝ) / l n) ^ ((m : ℝ) * D / 2) := by
    have hp := hpot (l n) hTl n (hTl.trans hl_le_n)
    rwa [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hl_pos).mpr hl_le_n) (half_pos hmD_pos)]
      at hp
  have hdiv_le : v n / v (l n) ≤
      4 * (((n : ℝ) / l n) ^ (2 - (m : ℝ) * D) * (L n ^ m / L (l n) ^ m)) := by
    refine (div_le_div₀ (by positivity)
      ((div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hn_pos _) hLn_pos)).mp hv_hi.le)
      (mul_pos (half_pos hc_v) (mul_pos (Real.rpow_pos_of_pos hl_pos _) hLl_pos))
      ((le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hl_pos _) hLl_pos)).mp hvl_lo.le)).trans_eq ?_
    rw [Real.div_rpow hn_pos.le hl_pos.le]
    field_simp [hc_v.ne', (Real.rpow_pos_of_pos hl_pos _).ne', hLl_pos.ne']; ring
  have hratio1 : ((l n : ℝ) / n) ^ 2 * (v n / v (l n)) ≤
      8 * ((l n : ℝ) / n) ^ ((m : ℝ) * D / 2) := by
    have hnl_pos : 0 < (n : ℝ) / l n := div_pos hn_pos hl_pos
    have hpow_simp : ((l n : ℝ) / n) ^ 2 * ((n : ℝ) / l n) ^ (2 - (m : ℝ) * D) *
        ((n : ℝ) / l n) ^ ((m : ℝ) * D / 2) = ((l n : ℝ) / n) ^ ((m : ℝ) * D / 2) := by
      rw [← Real.rpow_two, show ((l n : ℝ) / n) = ((n : ℝ) / l n)⁻¹ by rw [inv_div],
        Real.inv_rpow hnl_pos.le, ← Real.rpow_neg hnl_pos.le,
        Real.inv_rpow hnl_pos.le, ← Real.rpow_neg hnl_pos.le,
        ← Real.rpow_add hnl_pos, ← Real.rpow_add hnl_pos]
      congr 1; ring
    calc ((l n : ℝ) / n) ^ 2 * (v n / v (l n))
        ≤ ((l n : ℝ) / n) ^ 2 * (4 * (((n : ℝ) / l n) ^ (2 - (m : ℝ) * D) *
            (2 * ((n : ℝ) / l n) ^ ((m : ℝ) * D / 2)))) := by
          gcongr; exact hdiv_le.trans (by gcongr)
      _ = 8 * ((l n : ℝ) / n) ^ ((m : ℝ) * D / 2) := by rw [← hpow_simp]; ring
  rw [Real.norm_of_nonneg hl_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hO
  have hln_rpow : ((l n : ℝ) / C_O) ^ (1 / (1 - ε)) ≤ (n : ℝ) := by
    have hr := Real.rpow_le_rpow (div_nonneg hl_pos.le hCO_pos.le)
      ((div_le_iff₀' hCO_pos).mpr hO) (by positivity : 0 ≤ 1 / (1 - ε))
    rwa [← Real.rpow_mul hn_pos.le, mul_one_div_cancel h1ε.ne', Real.rpow_one] at hr
  have hfrac_le : (l n : ℝ) / n ≤ C_O ^ (1 / (1 - ε)) * (l n : ℝ) ^ (-(ε / (1 - ε))) := by
    calc (l n : ℝ) / n
        ≤ (l n : ℝ) / ((l n : ℝ) / C_O) ^ (1 / (1 - ε)) :=
          div_le_div_of_nonneg_left hl_pos.le
            (Real.rpow_pos_of_pos (div_pos hl_pos hCO_pos) _) hln_rpow
      _ = C_O ^ (1 / (1 - ε)) * (l n : ℝ) ^ (-(ε / (1 - ε))) := by
          rw [Real.div_rpow hl_pos.le hCO_pos.le, div_div_eq_mul_div,
            show (l n : ℝ) * C_O ^ (1 / (1 - ε)) / (l n : ℝ) ^ (1 / (1 - ε)) =
              C_O ^ (1 / (1 - ε)) * ((l n : ℝ) ^ (1 : ℝ) / (l n : ℝ) ^ (1 / (1 - ε))) by
                rw [Real.rpow_one]; ring, ← Real.rpow_sub hl_pos]
          congr 2; field_simp [h1ε.ne']; ring
  have hrpow := Real.rpow_le_rpow (div_nonneg hl_pos.le hn_pos.le) hfrac_le (half_pos hmD_pos).le
  rw [Real.mul_rpow (Real.rpow_nonneg hCO_pos.le _) (Real.rpow_nonneg hl_pos.le _),
    ← Real.rpow_mul hCO_pos.le, ← Real.rpow_mul hl_pos.le,
    show 1 / (1 - ε) * ((m : ℝ) * D / 2) = (m : ℝ) * D / (2 * (1 - ε)) by field_simp [h1ε.ne'],
    show -(ε / (1 - ε)) * ((m : ℝ) * D / 2) = -lam by
      dsimp only [lam]; field_simp [h1ε.ne']] at hrpow
  calc ((l n : ℝ) / n) ^ 2 * (v n / v (l n))
      ≤ 8 * (C_O ^ ((m : ℝ) * D / (2 * (1 - ε))) * (l n : ℝ) ^ (-lam)) :=
        hratio1.trans (by gcongr)
    _ = C * (l n : ℝ) ^ (-lam) := by dsimp only [C]; ring

end IsLRDCovarianceSeq

/-! ### 5. Cross-Block Four-Sum Diagram Decay -/

private def toeplitzAbsPow (r : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |r (Int.natAbs ((i : ℤ) - j))| ^ m

private def crossBlockSum (r : ℕ → ℝ) (a b c L_n u w : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
    ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n,
      (|r (Int.natAbs ((i : ℤ) - j))| * |r (Int.natAbs ((i' : ℤ) - j'))|) ^ a *
      (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + i' : ℕ)))| *
        |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + j' : ℕ)))|) ^ b *
      (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j' : ℕ)))| *
        |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + i' : ℕ)))|) ^ c

private lemma crossBlockSum_nonneg (r : ℕ → ℝ) (a b c L_n u w : ℕ) :
    0 ≤ crossBlockSum r a b c L_n u w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma sum_four_mul_eq (f g : ℕ → ℕ → ℝ) (L : ℕ) :
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
      ∑ i' ∈ Finset.range L, ∑ j' ∈ Finset.range L, f i j * g i' j') =
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, f i j) *
    (∑ i' ∈ Finset.range L, ∑ j' ∈ Finset.range L, g i' j') := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma pow_mul_pow_mul_pow_le_sum_pow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {a b c m : ℕ} (habc : a + b + c = m) :
    x ^ a * y ^ b * z ^ c ≤ x ^ m + y ^ m + z ^ m := by
  let M : ℝ := max x (max y z)
  have h1 : x ^ a * y ^ b * z ^ c ≤ M ^ m := by
    have : x ≤ M := le_max_left _ _
    have : y ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have : z ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    rw [← habc, pow_add, pow_add]; gcongr
  have h2 : M ^ m ≤ x ^ m + y ^ m + z ^ m := by
    have : 0 ≤ x ^ m := pow_nonneg hx m
    have : 0 ≤ y ^ m := pow_nonneg hy m
    have : 0 ≤ z ^ m := pow_nonneg hz m
    rcases max_choice x (max y z) with hM | hM
    · rw [show M = x from hM]; linarith
    · rcases max_choice y z with hM2 | hM2
      · rw [show M = y from hM.trans hM2]; linarith
      · rw [show M = z from hM.trans hM2]; linarith
  exact h1.trans h2

private lemma sum_shifted_le_sum_toeplitz_three_mul {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    {u w L : ℕ} (huw : Int.natAbs ((u : ℤ) - w) ≤ 2 * L) :
    ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
      f (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ))) ≤
      ∑ p ∈ Finset.range (3 * L), ∑ q ∈ Finset.range (3 * L),
        f (Int.natAbs ((p : ℤ) - q)) := by
  let u₀ : ℕ := min u w
  have hu_le : u - u₀ ≤ 2 * L := by omega
  have hw_le : w - u₀ ≤ 2 * L := by omega
  simp_rw [show ∀ i j : ℕ, Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)) =
    Int.natAbs ((((u - u₀ + i : ℕ) : ℤ) - ((w - u₀ + j : ℕ) : ℤ))) from fun _ _ ↦ by congr 1; omega]
  have h1 : ∀ i ∈ Finset.range L,
      ∑ j ∈ Finset.range L, f (Int.natAbs (((u - u₀ + i : ℕ) : ℤ) - ((w - u₀ + j : ℕ) : ℤ))) ≤
      ∑ q ∈ Finset.range (3 * L), f (Int.natAbs (((u - u₀ + i : ℕ) : ℤ) - (q : ℤ))) := by
    intro i _
    rw [← Finset.sum_image (f := fun q : ℕ ↦ f (Int.natAbs (((u - u₀ + i : ℕ) : ℤ) - q)))
      (g := fun j : ℕ ↦ w - u₀ + j) (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) (fun _ _ _ ↦ hf _)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_image (f := fun p : ℕ ↦ ∑ q ∈ Finset.range (3 * L),
    f (Int.natAbs ((p : ℤ) - q))) (g := fun i : ℕ ↦ u - u₀ + i)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)

private lemma near_count_le (N L : ℕ) :
    ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
      (if Int.natAbs ((u : ℤ) - w) ≤ 2 * L then (1 : ℝ) else 0) ≤
      (N : ℝ) * (4 * (L : ℝ) + 1) := by
  have hrow : ∀ u ∈ Finset.range N,
      ∑ w ∈ Finset.range N, (if Int.natAbs ((u : ℤ) - w) ≤ 2 * L then (1 : ℝ) else 0) ≤
        4 * (L : ℝ) + 1 := fun u _ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.range N).filter (fun w : ℕ ↦ Int.natAbs ((u : ℤ) - w) ≤ 2 * L) ⊆
        Finset.Icc (u - 2 * L) (u + 2 * L) := fun w hw ↦ by
      have := (Finset.mem_filter.mp hw).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  exact (Finset.sum_le_sum hrow).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

private lemma crossBlockSum_near_le (r : ℕ → ℝ) {a b c m L_n u w : ℕ}
    (habc : a + b + c = m) (huw : Int.natAbs ((u : ℤ) - w) ≤ 2 * L_n) :
    crossBlockSum r a b c L_n u w ≤ 3 * (toeplitzAbsPow r m (3 * L_n)) ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i j ↦ |r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)))| ^ m
  let Ssh : ℝ := ∑ i ∈ Finset.range L_n, ∑ i' ∈ Finset.range L_n, g i i'
  have hle : crossBlockSum r a b c L_n u w ≤ (toeplitzAbsPow r m L_n) ^ 2 + Ssh ^ 2 + Ssh ^ 2 := by
    have h1 : crossBlockSum r a b c L_n u w ≤
        (∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
          ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n,
            |r (Int.natAbs ((i : ℤ) - j))| ^ m * |r (Int.natAbs ((i' : ℤ) - j'))| ^ m) +
        (∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
          ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n, g i i' * g j j') +
        (∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
          ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n, g i j' * g j i') := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
      simpa only [mul_pow, g] using pow_mul_pow_mul_pow_le_sum_pow
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) habc
    have hA : (∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
        ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n,
          |r (Int.natAbs ((i : ℤ) - j))| ^ m * |r (Int.natAbs ((i' : ℤ) - j'))| ^ m) =
        (toeplitzAbsPow r m L_n) ^ 2 := by rw [sum_four_mul_eq, sq]; rfl
    have hB : (∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
        ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n, g i i' * g j j') = Ssh ^ 2 := by
      rw [show (∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
        ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n, g i i' * g j j') =
        ∑ i ∈ Finset.range L_n, ∑ i' ∈ Finset.range L_n,
          ∑ j ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n, g i i' * g j j' from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, sum_four_mul_eq, sq]
    have hC : (∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
        ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n, g i j' * g j i') = Ssh ^ 2 := by
      trans ∑ i ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n,
          ∑ j ∈ Finset.range L_n, ∑ i' ∈ Finset.range L_n, g i j' * g j i'
      · exact Finset.sum_congr rfl fun _ _ ↦
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      · rw [sum_four_mul_eq, sq]
    rwa [hA, hB, hC] at h1
  have hSm_mono : toeplitzAbsPow r m L_n ≤ toeplitzAbsPow r m (3 * L_n) :=
    (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ ↦ by positivity)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hsh_le : Ssh ≤ toeplitzAbsPow r m (3 * L_n) :=
    sum_shifted_le_sum_toeplitz_three_mul (f := fun k ↦ |r k| ^ m) (fun _ ↦ by positivity) huw
  have hsq1 := pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hSm_mono 2
  have hsq2 := pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hsh_le 2
  linarith

private lemma crossBlockSum_far_le {r : ℕ → ℝ} {D δ C_r : ℝ} (hCr_pos : 0 < C_r) (hδD : δ < D)
    (hCr : ∀ k : ℕ, 1 ≤ k → |r k| ≤ C_r * (k : ℝ) ^ (-D + δ))
    {a b c L_n u w : ℕ} (hfar : 2 * L_n < Int.natAbs ((u : ℤ) - w)) :
    crossBlockSum r a b c L_n u w ≤
      (C_r * 2 ^ (D - δ)) ^ (2 * (b + c)) *
      (Int.natAbs ((u : ℤ) - w) : ℝ) ^ (-(2 * ((b + c : ℕ) : ℝ) * (D - δ))) *
      (toeplitzAbsPow r a L_n) ^ 2 := by
  let k : ℕ := Int.natAbs ((u : ℤ) - w)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let B : ℝ := C_r * 2 ^ (D - δ) * (k : ℝ) ^ (-(D - δ))
  have hcross : ∀ i ∈ Finset.range L_n, ∀ j ∈ Finset.range L_n,
      |r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)))| ≤ B := by
    intro i hi j hj
    have hiL := Finset.mem_range.mp hi; have hjL := Finset.mem_range.mp hj
    have hd1 : 1 ≤ Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)) := by omega
    have hdk : (k : ℝ) / 2 ≤ (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)) : ℝ) := by
      have : (k : ℝ) ≤ 2 * (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)) : ℝ) := by
        exact_mod_cast (by omega : k ≤ 2 * Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)))
      linarith
    have hpow_le : (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)) : ℝ) ^ (-D + δ) ≤
        ((k : ℝ) / 2) ^ (-(D - δ)) := by
      rw [show (-D + δ : ℝ) = -(D - δ) by ring,
        Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hk_pos) _)
        (Real.rpow_le_rpow (half_pos hk_pos).le hdk (sub_pos.mpr hδD).le)
    calc |r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j : ℕ)))|
        ≤ C_r * ((k : ℝ) / 2) ^ (-(D - δ)) :=
          (hCr _ hd1).trans (mul_le_mul_of_nonneg_left hpow_le hCr_pos.le)
      _ = B := by
          dsimp only [B]
          rw [Real.div_rpow hk_pos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]; ring
  have hpair : ∀ {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ ∈ Finset.range L_n) (hj₁ : j₁ ∈ Finset.range L_n)
      (hi₂ : i₂ ∈ Finset.range L_n) (hj₂ : j₂ ∈ Finset.range L_n) (e : ℕ),
      (|r (Int.natAbs (((u + i₁ : ℕ) : ℤ) - (w + j₁ : ℕ)))| *
        |r (Int.natAbs (((u + i₂ : ℕ) : ℤ) - (w + j₂ : ℕ)))|) ^ e ≤ B ^ (2 * e) := by
    intro i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ e
    rw [two_mul, pow_add, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hcross i₁ hi₁ j₁ hj₁) (hcross i₂ hi₂ j₂ hj₂) (abs_nonneg _) (by positivity)) e
  have hBC_eq : B ^ (2 * b) * B ^ (2 * c) =
      (C_r * 2 ^ (D - δ)) ^ (2 * (b + c)) * (k : ℝ) ^ (-(2 * ((b + c : ℕ) : ℝ) * (D - δ))) := by
    dsimp only [B]
    rw [← pow_add, show 2 * b + 2 * c = 2 * (b + c) by ring, mul_pow,
      ← Real.rpow_natCast ((k : ℝ) ^ (-(D - δ))) (2 * (b + c)), ← Real.rpow_mul hk_pos.le]
    congr 2; push_cast; ring
  rw [← hBC_eq]
  calc crossBlockSum r a b c L_n u w
      ≤ ∑ i ∈ Finset.range L_n, ∑ j ∈ Finset.range L_n,
          ∑ i' ∈ Finset.range L_n, ∑ j' ∈ Finset.range L_n,
            B ^ (2 * b) * B ^ (2 * c) *
              (|r (Int.natAbs ((i : ℤ) - j))| * |r (Int.natAbs ((i' : ℤ) - j'))|) ^ a := by
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
          Finset.sum_le_sum fun i' hi' ↦ Finset.sum_le_sum fun j' hj' ↦ ?_
        rw [mul_assoc, mul_comm (B ^ (2 * b) * B ^ (2 * c))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hpair hi hi' hj hj' b)
          (hpair hi hj' hj hi' c) (by positivity) (by positivity)) (by positivity)
    _ = B ^ (2 * b) * B ^ (2 * c) * (toeplitzAbsPow r a L_n) ^ 2 := by
        simp_rw [← Finset.mul_sum]; congr 1; simp_rw [mul_pow, sum_four_mul_eq, sq]; rfl

private lemma eventually_div_sub_add_one_le {l : ℕ → ℕ} {ε : ℝ}
    (hl_top : Tendsto l atTop atTop) (hε0 : 0 < ε)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ C_O > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 ≤ l n ∧ 2 * l n ≤ n) ∧ (l n : ℝ) / (n - l n + 1 : ℝ) ≤ 2 * C_O * (n : ℝ) ^ (-ε) := by
  obtain ⟨C_O, hCO_pos, hCO⟩ := hl_O.exists_pos
  refine ⟨C_O, hCO_pos, ?_⟩
  filter_upwards [eventually_one_le_and_two_mul_le_of_isBigO_rpow hl_top hε0 hl_O,
    hCO.bound] with n ⟨hl1, h2l⟩ hO
  refine ⟨⟨hl1, h2l⟩, ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2lr : 2 * (l n : ℝ) ≤ n := by exact_mod_cast h2l
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hO
  calc (l n : ℝ) / ((n : ℝ) - (l n : ℝ) + 1)
      ≤ (C_O * (n : ℝ) ^ (1 - ε)) / ((n : ℝ) / 2) :=
        div_le_div₀ (by positivity) hO (half_pos hn_pos) (by linarith)
    _ = 2 * C_O * (n : ℝ) ^ (-ε) := by
        rw [show (1 - ε : ℝ) = -ε + 1 by ring, Real.rpow_add hn_pos, Real.rpow_one]
        field_simp [hn_pos.ne']

namespace IsLRDCovarianceSeq

variable {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

private lemma exists_toeplitz_abs_pow_le_rpow (h : IsLRDCovarianceSeq r D L) {a : ℕ}
    (haD : (a : ℝ) * D < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      toeplitzAbsPow r a n ≤ C * (n : ℝ) ^ (2 - (a : ℝ) * D + δ) := by
  let c₀ : ℝ := 2 / ((1 - (a : ℝ) * D) * (2 - (a : ℝ) * D)) + 1
  have hc₀_pos : 0 < c₀ :=
    add_pos (div_pos two_pos (mul_pos (by linarith) (by linarith))) zero_lt_one
  refine exists_le_rpow_of_eventually
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    ⟨c₀, hc₀_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (h.isSlowlyVarying_pow a).eventually_pos,
    eventually_slowlyVarying_le_rpow (h.isSlowlyVarying_pow a) (h.measurable_L.pow_const a) hδ,
    (h.tendsto_sum_toeplitz_abs_pow_div haD).eventually (gt_mem_nhds (lt_add_one _))]
    with n hn hLa hLa_le hS_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc toeplitzAbsPow r a n
      ≤ c₀ * ((n : ℝ) ^ (2 - (a : ℝ) * D) * L n ^ a) :=
        (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hn_pos _) hLa)).mp hS_lt.le
    _ ≤ c₀ * ((n : ℝ) ^ (2 - (a : ℝ) * D) * (n : ℝ) ^ δ) := by gcongr
    _ = c₀ * (n : ℝ) ^ (2 - (a : ℝ) * D + δ) := by rw [← Real.rpow_add hn_pos]

private lemma sum_far_crossBlock_le {r : ℕ → ℝ} {D δ C_r : ℝ} (hCr_pos : 0 < C_r) (hδD : δ < D)
    (hCr : ∀ k : ℕ, 1 ≤ k → |r k| ≤ C_r * (k : ℝ) ^ (-D + δ)) {a b c L_n N : ℕ} :
    ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
      (if 2 * L_n < Int.natAbs ((u : ℤ) - w) then crossBlockSum r a b c L_n u w else 0) ≤
      (C_r * 2 ^ (D - δ)) ^ (2 * (b + c)) * (toeplitzAbsPow r a L_n) ^ 2 *
        (2 * (N : ℝ) * ∑ k ∈ Finset.Ico (2 * L_n + 1) N,
          (k : ℝ) ^ (-(2 * ((b + c : ℕ) : ℝ) * (D - δ)))) := by
  let β : ℝ := 2 * ((b + c : ℕ) : ℝ) * (D - δ)
  have h1 : ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
      (if 2 * L_n < Int.natAbs ((u : ℤ) - w) then crossBlockSum r a b c L_n u w else 0) ≤
      (C_r * 2 ^ (D - δ)) ^ (2 * (b + c)) * (toeplitzAbsPow r a L_n) ^ 2 *
        ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
          (if u = w then (0 : ℝ) else
            if 2 * L_n < Int.natAbs ((u : ℤ) - w) then
              (Int.natAbs ((u : ℤ) - w) : ℝ) ^ (-β) else 0) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
    by_cases hfar : 2 * L_n < Int.natAbs ((u : ℤ) - w)
    · have hne : u ≠ w := by intro h; subst h; simp at hfar
      rw [ite_eq_left hfar, ite_eq_right hne, ite_eq_left hfar]
      exact (crossBlockSum_far_le hCr_pos hδD hCr hfar).trans_eq (by ring)
    · by_cases heq : u = w <;> simp [heq, hfar]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_toeplitz_offDiag_eq (fun k ↦ if 2 * L_n < k then (k : ℝ) ^ (-β) else 0) N,
    mul_assoc (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hflt : (Finset.Ico 1 N).filter (fun k ↦ 2 * L_n < k) = Finset.Ico (2 * L_n + 1) N := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [show ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (if 2 * L_n < k then (k : ℝ) ^ (-β) else 0) =
      ∑ k ∈ Finset.Ico (2 * L_n + 1) N, ((N : ℝ) - k) * (k : ℝ) ^ (-β) by
    rw [← hflt, Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Real.rpow_nonneg (Nat.cast_nonneg k) _)

private lemma sum_Ico_rpow_neg_le_mul_rpow {θ β C_θ : ℝ} {L_n N : ℕ}
    (hL : 1 ≤ L_n) (hθβ : θ ≤ β)
    (hCθ : ∑ k ∈ Finset.Ico 1 N, (k : ℝ) ^ (-θ) ≤ C_θ * (N : ℝ) ^ (1 - θ)) :
    ∑ k ∈ Finset.Ico (2 * L_n + 1) N, (k : ℝ) ^ (-β) ≤
      (L_n : ℝ) ^ (θ - β) * (C_θ * (N : ℝ) ^ (1 - θ)) := by
  have hL_pos : (0 : ℝ) < L_n := Nat.cast_pos.mpr hL
  calc ∑ k ∈ Finset.Ico (2 * L_n + 1) N, (k : ℝ) ^ (-β)
      ≤ ∑ k ∈ Finset.Ico (2 * L_n + 1) N, (L_n : ℝ) ^ (θ - β) * (k : ℝ) ^ (-θ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hLk : (L_n : ℝ) ≤ k := by
          have := (Finset.mem_Ico.mp hk).1; exact_mod_cast (by omega : L_n ≤ k)
        have hk_pos : (0 : ℝ) < k := hL_pos.trans_le hLk
        rw [show -β = (θ - β) + (-θ) by ring, Real.rpow_add hk_pos]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk_pos.le _)
        rw [show θ - β = -(β - θ) by ring, Real.rpow_neg hk_pos.le, Real.rpow_neg hL_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _)
          (Real.rpow_le_rpow hL_pos.le hLk (sub_nonneg.mpr hθβ))
    _ = (L_n : ℝ) ^ (θ - β) * ∑ k ∈ Finset.Ico (2 * L_n + 1) N, (k : ℝ) ^ (-θ) := by
        rw [Finset.mul_sum]
    _ ≤ (L_n : ℝ) ^ (θ - β) * (C_θ * (N : ℝ) ^ (1 - θ)) := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
          simp only [Finset.mem_Ico] at hk ⊢; omega)
          (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hCθ

private lemma tendsto_far_crossBlock_zero (h : IsLRDCovarianceSeq r D L) {m a b c : ℕ}
    (hmD : (m : ℝ) * D < 1) (habc : a + b + c = m) (hbc : 1 ≤ b + c)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)))
    {v : ℕ → ℝ} {c_v : ℝ} (hc_v : 0 < c_v)
    (hv : Tendsto (fun k : ℕ ↦ v k / ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m)) atTop (𝓝 c_v)) :
    Tendsto (fun n : ℕ ↦
      ((n - l n + 1 : ℝ) ^ 2 * (v (l n)) ^ 2)⁻¹ *
        ∑ u ∈ Finset.range (n - l n + 1), ∑ w ∈ Finset.range (n - l n + 1),
          if 2 * l n < Int.natAbs ((u : ℤ) - w) then crossBlockSum r a b c (l n) u w else 0)
      atTop (𝓝 0) := by
  let s : ℕ := b + c
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hbc
  have has : (a : ℝ) + s = m := by dsimp only [s]; exact_mod_cast (by omega : a + (b + c) = m)
  have haD : (a : ℝ) * D < 1 := by
    have : (a : ℝ) ≤ m := by exact_mod_cast (by omega : a ≤ m)
    nlinarith [h.D_pos]
  let θ : ℝ := min (1 / 2) ((s : ℝ) * D)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (mul_pos hs_pos h.D_pos)
  let δ : ℝ := min (D / 2) (θ * ε / (2 * (2 * (s : ℝ) + 5)))
  have hδ_pos : 0 < δ := lt_min (half_pos h.D_pos) (div_pos (mul_pos hθ_pos hε0) (by positivity))
  have hδ_lt_D : δ < D := (min_le_left _ _).trans_lt (half_lt_self h.D_pos)
  let β : ℝ := 2 * (s : ℝ) * (D - δ)
  have hθ_le_β : θ ≤ β := by
    have := min_le_left (D / 2) (θ * ε / (2 * (2 * (s : ℝ) + 5)))
    have := min_le_right (1 / 2 : ℝ) ((s : ℝ) * D)
    dsimp only [β]; nlinarith [hs_pos]
  have hγ_pos : 0 < θ * ε - (2 * (s : ℝ) + 4) * δ := by
    have := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (2 * (s : ℝ) + 5))).mp
      (min_le_right (D / 2) (θ * ε / (2 * (2 * (s : ℝ) + 5))) : δ ≤ _)
    nlinarith [hδ_pos]
  obtain ⟨C_O, hCO_pos, hfrac_ev⟩ := eventually_div_sub_add_one_le hl_top hε0 hl_O
  obtain ⟨C_r, hCr_pos, hCr⟩ := h.exists_abs_le_rpow hδ_pos
  obtain ⟨C_a, hCa_pos, hCa⟩ := h.exists_toeplitz_abs_pow_le_rpow haD hδ_pos
  obtain ⟨C_θ, hCθ_pos, hCθ⟩ :=
    exists_sum_Ico_rpow_le (α := θ) ((min_le_left _ _).trans_lt (by norm_num))
  let C_2 : ℝ := 2 * (C_r * 2 ^ (D - δ)) ^ (2 * s) * (C_a / (c_v / 2)) ^ 2
  let C_tot : ℝ := C_2 * C_θ * (2 * C_O) ^ θ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs
      · exact crossBlockSum_nonneg ..
      · exact le_rfl)) ?_ (tendsto_const_mul_rpow_neg_zero C_tot hγ_pos)
  filter_upwards [hfrac_ev,
    (tendsto_natCast_atTop_atTop.comp hl_top).eventually (h.isSlowlyVarying_pow m).eventually_pos,
    hl_top.eventually (eventually_rpow_neg_le_slowlyVarying (h.isSlowlyVarying_pow m)
      (h.measurable_L.pow_const m) hδ_pos),
    (hv.comp hl_top).eventually (lt_mem_nhds (half_lt_self hc_v))]
    with n ⟨⟨hl1, h2l⟩, hfrac⟩ hLl hlow hvl
  let N : ℕ := n - l n + 1
  have hN_cast : (N : ℝ) = (n - l n + 1 : ℝ) := by
    dsimp only [N]; rw [Nat.cast_add, Nat.cast_sub (by omega : l n ≤ n), Nat.cast_one]
  have hl_pos : (0 : ℝ) < l n := Nat.cast_pos.mpr hl1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl_le : (l n : ℝ) ≤ n := by exact_mod_cast (by omega : l n ≤ n)
  have hvl_lo : c_v / 2 * (l n : ℝ) ^ (2 - (m : ℝ) * D - δ) ≤ v (l n) := by
    rw [sub_eq_add_neg, Real.rpow_add hl_pos]
    exact (by gcongr : c_v / 2 * ((l n : ℝ) ^ (2 - (m : ℝ) * D) * (l n : ℝ) ^ (-δ)) ≤
      c_v / 2 * ((l n : ℝ) ^ (2 - (m : ℝ) * D) * L (l n) ^ m)).trans
      ((le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hl_pos _) hLl)).mp hvl.le)
  have hvl_pos : 0 < v (l n) :=
    (mul_pos (half_pos hc_v) (Real.rpow_pos_of_pos hl_pos _)).trans_le hvl_lo
  have hSa_v : (toeplitzAbsPow r a (l n) / v (l n)) ^ 2 ≤
      (C_a / (c_v / 2)) ^ 2 * (l n : ℝ) ^ (2 * (s : ℝ) * D + 4 * δ) := by
    have h1 : toeplitzAbsPow r a (l n) / v (l n) ≤
        (C_a / (c_v / 2)) * (l n : ℝ) ^ ((s : ℝ) * D + 2 * δ) :=
      (div_le_div₀ (by positivity) (hCa (l n) hl1)
        (mul_pos (half_pos hc_v) (Real.rpow_pos_of_pos hl_pos _)) hvl_lo).trans_eq
        (by rw [mul_div_mul_comm, ← Real.rpow_sub hl_pos]; congr 2; nlinarith [has])
    have hsq := pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity) hvl_pos.le) h1 2
    rw [mul_pow, ← Real.rpow_natCast ((l n : ℝ) ^ ((s : ℝ) * D + 2 * δ)) 2,
      ← Real.rpow_mul hl_pos.le] at hsq
    exact hsq.trans_eq (by congr 2; push_cast; ring)
  have hsum_le := sum_Ico_rpow_neg_le_mul_rpow hl1 hθ_le_β (hCθ N (by omega))
  have hfrac_pow := Real.rpow_le_rpow (div_nonneg hl_pos.le hN_pos.le) (hN_cast ▸ hfrac) hθ_pos.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le] at hfrac_pow
  rw [← hN_cast]
  calc ((N : ℝ) ^ 2 * (v (l n)) ^ 2)⁻¹ * ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
        (if 2 * l n < Int.natAbs ((u : ℤ) - w) then crossBlockSum r a b c (l n) u w else 0)
      ≤ ((N : ℝ) ^ 2 * (v (l n)) ^ 2)⁻¹ * ((C_r * 2 ^ (D - δ)) ^ (2 * s) *
          (toeplitzAbsPow r a (l n)) ^ 2 *
          (2 * (N : ℝ) * ∑ k ∈ Finset.Ico (2 * l n + 1) N, (k : ℝ) ^ (-β))) :=
        mul_le_mul_of_nonneg_left (sum_far_crossBlock_le hCr_pos hδ_lt_D hCr) (by positivity)
    _ = 2 * (C_r * 2 ^ (D - δ)) ^ (2 * s) * (toeplitzAbsPow r a (l n) / v (l n)) ^ 2 *
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico (2 * l n + 1) N, (k : ℝ) ^ (-β)) := by
        field_simp [hN_pos.ne', hvl_pos.ne']
    _ ≤ 2 * (C_r * 2 ^ (D - δ)) ^ (2 * s) *
        ((C_a / (c_v / 2)) ^ 2 * (l n : ℝ) ^ (2 * (s : ℝ) * D + 4 * δ)) *
        ((N : ℝ)⁻¹ * ((l n : ℝ) ^ (θ - β) * (C_θ * (N : ℝ) ^ (1 - θ)))) := by gcongr
    _ = C_2 * C_θ * (((l n : ℝ) / N) ^ θ * (l n : ℝ) ^ ((2 * (s : ℝ) + 4) * δ)) := by
        have hl_pow : (l n : ℝ) ^ (2 * (s : ℝ) * D + 4 * δ) * (l n : ℝ) ^ (θ - β) =
            (l n : ℝ) ^ θ * (l n : ℝ) ^ ((2 * (s : ℝ) + 4) * δ) := by
          rw [← Real.rpow_add hl_pos, ← Real.rpow_add hl_pos]; congr 1; dsimp only [β]; ring
        have hN_pow : (N : ℝ)⁻¹ * (N : ℝ) ^ (1 - θ) = ((N : ℝ) ^ θ)⁻¹ := by
          rw [show (1 - θ : ℝ) = 1 + (-θ) by ring, Real.rpow_add hN_pos, Real.rpow_one,
            Real.rpow_neg hN_pos.le]; field_simp [hN_pos.ne']
        dsimp only [C_2]; rw [Real.div_rpow hl_pos.le hN_pos.le, div_eq_mul_inv]
        linear_combination 2 * (C_r * 2 ^ (D - δ)) ^ (2 * s) * (C_a / (c_v / 2)) ^ 2 * C_θ *
          ((N : ℝ)⁻¹ * (N : ℝ) ^ (1 - θ) * hl_pow +
            (l n : ℝ) ^ θ * (l n : ℝ) ^ ((2 * (s : ℝ) + 4) * δ) * hN_pow)
    _ ≤ C_2 * C_θ * (((2 * C_O) ^ θ * (n : ℝ) ^ (-ε * θ)) *
          (n : ℝ) ^ ((2 * (s : ℝ) + 4) * δ)) := by
        have : 0 ≤ (2 * (s : ℝ) + 4) * δ := by positivity
        gcongr
    _ = C_tot * (n : ℝ) ^ (-(θ * ε - (2 * (s : ℝ) + 4) * δ)) := by
        dsimp only [C_tot]; rw [mul_assoc ((2 * C_O) ^ θ), ← Real.rpow_add hn_pos,
          show -ε * θ + (2 * (s : ℝ) + 4) * δ = -(θ * ε - (2 * (s : ℝ) + 4) * δ) by ring]; ring

/-- **Cross-block four-sum diagram decay**: for an LRD covariance sequence `r` with `m * D < 1`,
any diagram exponents `a + b + c = m` with `1 ≤ b + c` (at least one cross-block edge), block
length `l n → ∞` satisfying `l n = O(n^(1 - ε))` (`0 < ε`), and normalizing sequence `v` with
`v k / (k^(2 - m D) * L(k)^m) → c_v > 0`, the normalized average of cross-block four-sums tends
to `0` as `n → ∞`. -/
theorem tendsto_avg_crossBlock_diagram_zero (h : IsLRDCovarianceSeq r D L) {m a b c : ℕ}
    (hmD : (m : ℝ) * D < 1) (habc : a + b + c = m) (hbc : 1 ≤ b + c)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)))
    {v : ℕ → ℝ} {c_v : ℝ} (hc_v : 0 < c_v)
    (hv : Tendsto (fun k : ℕ ↦ v k / ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m)) atTop (𝓝 c_v)) :
    Tendsto (fun n : ℕ ↦
      ((n - l n + 1 : ℝ) ^ 2 * (v (l n)) ^ 2)⁻¹ *
        ∑ u ∈ Finset.range (n - l n + 1), ∑ w ∈ Finset.range (n - l n + 1),
          ∑ i ∈ Finset.range (l n), ∑ j ∈ Finset.range (l n),
            ∑ i' ∈ Finset.range (l n), ∑ j' ∈ Finset.range (l n),
              (|r (Int.natAbs ((i : ℤ) - j))| * |r (Int.natAbs ((i' : ℤ) - j'))|) ^ a *
              (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + i' : ℕ)))| *
                |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + j' : ℕ)))|) ^ b *
              (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j' : ℕ)))| *
                |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + i' : ℕ)))|) ^ c)
      atTop (𝓝 0) := by
  have hnear_lim : Tendsto (fun n : ℕ ↦
      3 * (4 * (l n : ℝ) + 1) / (n - l n + 1 : ℝ) * (toeplitzAbsPow r m (3 * l n) / v (l n)) ^ 2)
      atTop (𝓝 0) := by
    have hSm_v : Tendsto (fun n : ℕ ↦ toeplitzAbsPow r m (3 * l n) / v (l n)) atTop
        (𝓝 (3 ^ (2 - (m : ℝ) * D) *
          (2 / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D))) / c_v)) := by
      have h3l : Tendsto (fun n : ℕ ↦ 3 * l n) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩).comp hl_top
      have hprod := ((((h.tendsto_sum_toeplitz_abs_pow_div hmD).comp h3l).mul
        (((h.isSlowlyVarying_pow m).tendsto_div (by norm_num : (0 : ℝ) < 3)).comp
          (tendsto_natCast_atTop_atTop.comp hl_top))).const_mul ((3 : ℝ) ^ (2 - (m : ℝ) * D))).div
        (hv.comp hl_top) hc_v.ne'
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [hl_top.eventually_ge_atTop 1,
        (tendsto_natCast_atTop_atTop.comp hl_top).eventually
          (h.isSlowlyVarying_pow m).eventually_pos,
        (tendsto_natCast_atTop_atTop.comp h3l).eventually
          (h.isSlowlyVarying_pow m).eventually_pos] with n hl1 hLl hL3l
      have hl_pos : (0 : ℝ) < l n := Nat.cast_pos.mpr hl1
      simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat] at hLl hL3l
      simp only [Pi.div_apply, Function.comp_apply, toeplitzAbsPow, Nat.cast_mul, Nat.cast_ofNat]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hl_pos.le]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne',
        (Real.rpow_pos_of_pos hl_pos _).ne', hLl.ne', hL3l.ne']
    have hfrac_zero : Tendsto (fun n : ℕ ↦ 3 * (4 * (l n : ℝ) + 1) / (n - l n + 1 : ℝ))
        atTop (𝓝 0) := by
      obtain ⟨C_O, _, hfrac_ev⟩ := eventually_div_sub_add_one_le hl_top hε0 hl_O
      refine squeeze_zero' ?_ ?_ (tendsto_const_mul_rpow_neg_zero (30 * C_O) hε0)
      · filter_upwards [hfrac_ev] with n ⟨⟨_, h2l⟩, _⟩
        have hl_le : (l n : ℝ) ≤ n := by exact_mod_cast (by omega : l n ≤ n)
        exact div_nonneg (by positivity) (by linarith)
      · filter_upwards [hfrac_ev] with n ⟨⟨hl1, h2l⟩, hfrac⟩
        have hl_ge1 : (1 : ℝ) ≤ l n := by exact_mod_cast hl1
        have hl_le : (l n : ℝ) ≤ n := by exact_mod_cast (by omega : l n ≤ n)
        have hN_pos : (0 : ℝ) < (n : ℝ) - l n + 1 := by linarith
        calc 3 * (4 * (l n : ℝ) + 1) / ((n : ℝ) - (l n : ℝ) + 1)
            ≤ 15 * ((l n : ℝ) / ((n : ℝ) - (l n : ℝ) + 1)) := by
              rw [← mul_div_assoc (15 : ℝ)]
              exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
          _ ≤ 15 * (2 * C_O * (n : ℝ) ^ (-ε)) := by gcongr
          _ = 30 * C_O * (n : ℝ) ^ (-ε) := by ring
    simpa only [zero_mul] using hfrac_zero.mul (hSm_v.pow 2)
  have hupper_lim := hnear_lim.add
    (h.tendsto_far_crossBlock_zero hmD habc hbc hl_top hε0 hl_O hc_v hv)
  rw [add_zero] at hupper_lim
  refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦
          crossBlockSum_nonneg r a b c (l n) u w)) ?_ hupper_lim
  filter_upwards [eventually_one_le_and_two_mul_le_of_isBigO_rpow hl_top hε0 hl_O,
    (hv.comp hl_top).eventually (lt_mem_nhds (half_lt_self hc_v)),
    (tendsto_natCast_atTop_atTop.comp hl_top).eventually (h.isSlowlyVarying_pow m).eventually_pos]
    with n ⟨hl1, h2l⟩ hvl_lo hLl
  let N : ℕ := n - l n + 1
  have hN_cast : (N : ℝ) = (n - l n + 1 : ℝ) := by
    dsimp only [N]; rw [Nat.cast_add, Nat.cast_sub (by omega : l n ≤ n), Nat.cast_one]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hvl_pos : 0 < v (l n) :=
    (div_pos_iff_of_pos_right (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl1) _) hLl)).mp
      ((half_pos hc_v).trans hvl_lo)
  have hsplit : ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N, crossBlockSum r a b c (l n) u w =
      (∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
        if Int.natAbs ((u : ℤ) - w) ≤ 2 * l n then crossBlockSum r a b c (l n) u w else 0) +
      (∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
        if 2 * l n < Int.natAbs ((u : ℤ) - w) then crossBlockSum r a b c (l n) u w else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by
      by_cases hle : Int.natAbs ((u : ℤ) - w) ≤ 2 * l n
      · rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hle), add_zero]
      · rw [ite_eq_right hle, ite_eq_left (not_le.mp hle), zero_add]
  have hnear_sum : ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
      (if Int.natAbs ((u : ℤ) - w) ≤ 2 * l n then crossBlockSum r a b c (l n) u w else 0) ≤
      (N : ℝ) * (4 * (l n : ℝ) + 1) * (3 * (toeplitzAbsPow r m (3 * l n)) ^ 2) := by
    calc ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
          (if Int.natAbs ((u : ℤ) - w) ≤ 2 * l n then crossBlockSum r a b c (l n) u w else 0)
        ≤ (∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
            if Int.natAbs ((u : ℤ) - w) ≤ 2 * l n then (1 : ℝ) else 0) *
            (3 * (toeplitzAbsPow r m (3 * l n)) ^ 2) := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
          by_cases hle : Int.natAbs ((u : ℤ) - w) ≤ 2 * l n
          · rw [ite_eq_left hle, ite_eq_left hle, one_mul]; exact crossBlockSum_near_le r habc hle
          · rw [ite_eq_right hle, ite_eq_right hle, zero_mul]
      _ ≤ (N : ℝ) * (4 * (l n : ℝ) + 1) * (3 * (toeplitzAbsPow r m (3 * l n)) ^ 2) :=
          mul_le_mul_of_nonneg_right (near_count_le N (l n)) (by positivity)
  change ((n - l n + 1 : ℝ) ^ 2 * (v (l n)) ^ 2)⁻¹ *
      ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N, crossBlockSum r a b c (l n) u w ≤ _
  rw [hsplit, mul_add]
  refine add_le_add ?_ le_rfl
  rw [← hN_cast]
  exact (mul_le_mul_of_nonneg_left hnear_sum (by positivity)).trans_eq
    (by field_simp [hN_pos.ne', hvl_pos.ne'])

end IsLRDCovarianceSeq

end ProbabilityTheory
