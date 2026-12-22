module

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# Shifted Legendre Hilbert Basis of $L^2((0, 1))$, Rodrigues Formula, and Sharp Sobolev Bounds

Constructs the orthonormal Hilbert basis `Polynomial.shiftedLegendreHilbertBasis` of
$L^2((0, 1))$ from `Polynomial.shiftedLegendreOrthonormal`, defines the finite-dimensional
orthogonal projections `Polynomial.legendreProjL` onto `Polynomial.legendreSubspace`, proves
the exact Rodrigues representation `Polynomial.rodrigues_shiftedLegendreOrthonormal`, establishes
the sharp $H^1(0, 1)$ projection bound `Polynomial.norm_sub_legendreProjL_le_div_two_mul` with
constant $(2n)^{-1}$, extends the $W^{k,2}(0, 1)$ Legendre projection rate to all orders
$k \in \mathbb{N}$ and all $n \ge 1$ in `Polynomial.norm_sub_legendreProjL_le_of_wkp`, and records
concrete witnesses.

## Main declarations

* `Polynomial.memLp_of_continuousOn_Icc`, `Polynomial.shiftedLegendreLp`,
  `Polynomial.shiftedLegendreLp_apply_ae`, `Polynomial.inner_shiftedLegendreLp`,
  `Polynomial.shiftedLegendreHilbertBasis`,
  `Polynomial.shiftedLegendreHilbertBasis_apply`,
  `Polynomial.repr_shiftedLegendreHilbertBasis_eq_legendreCoeff`: the $L^2((0, 1))$ Hilbert basis.
* `Polynomial.legendreSubspace`, `Polynomial.legendreProjL`,
  `Polynomial.legendreProjL_apply_eq_sum`, `Polynomial.rank_legendreProjL_le`,
  `Polynomial.legendreProjL_coe_ae_eq_legendreProj`,
  `Polynomial.mem_legendreSubspace_of_natDegree_lt`,
  `Polynomial.inner_shiftedLegendreLp_of_natDegree_lt_zero`: finite-rank projections and polynomial
  orthogonality.
* `Polynomial.rodrigues_shiftedLegendreOrthonormal`: exact Rodrigues representation.
* `Polynomial.norm_sub_legendreProjL_le_div_two_mul`,
  `Polynomial.sqrt_integral_sub_legendreProj_sq_le_div_two_mul`: sharp $H^1(0, 1)$ Legendre
  projection rate $(2n)^{-1} \|u'\|_{L^2(0, 1)}$.
* `Polynomial.norm_sub_legendreProjL_le_of_wkp`: all-$n \ge 1$ $W^{k,2}(0, 1)$ projection rate
  $k^k n^{-k} \|u\|_{W^{k,2}(0, 1)}$.
* `Polynomial.shiftedLegendreHilbertBasis_zero_ae`, `Polynomial.norm_sub_legendreProjL_id_one`:
  concrete non-vacuity and exact error witnesses.

## References

* Bernd Hofmann, Peter Mathé, *The degree of ill-posedness of composite linear ill-posed
  problems with focus on the impact of the non-compact Hausdorff moment operator*,
  arXiv:2111.01036 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Real Topology ENNReal InnerProductSpace Nat

namespace Polynomial

section HilbertBasis

private theorem isFiniteMeasure_Ioo :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioo]⟩

/-- Any real-valued function continuous on `[0, 1]` defines an $L^2((0, 1))$ function. -/
theorem memLp_of_continuousOn_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

/-- The `m`-th orthonormal shifted Legendre polynomial as an element of $L^2((0, 1))$. -/
def shiftedLegendreLp (m : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_of_continuousOn_Icc (continuous_shiftedLegendreOrthonormal m).continuousOn).toLp
    (shiftedLegendreOrthonormal m)

/-- Definitional equation for `shiftedLegendreLp`. -/
lemma shiftedLegendreLp_def (m : ℕ) :
    shiftedLegendreLp m =
      (memLp_of_continuousOn_Icc (continuous_shiftedLegendreOrthonormal m).continuousOn).toLp
        (shiftedLegendreOrthonormal m) :=
  rfl

/-- Almost-everywhere pointwise identification of `shiftedLegendreLp m` on `(0, 1)`. -/
theorem shiftedLegendreLp_apply_ae (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      shiftedLegendreLp m x = shiftedLegendreOrthonormal m x :=
  (memLp_of_continuousOn_Icc (continuous_shiftedLegendreOrthonormal m).continuousOn).coeFn_toLp

private theorem intervalIntegral_eq_setIntegral_Ioo {f : ℝ → ℝ} :
    ∫ x in (0 : ℝ)..1, f x = ∫ x, f x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private theorem intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral_eq_setIntegral_Ioo, intervalIntegral_eq_setIntegral_Ioo]
  exact integral_congr_ae h

private theorem norm_lp_sq_eq_intervalIntegral_sq
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖f‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_eq_setIntegral_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, sq]

/-- The $L^2((0, 1))$ inner product with `shiftedLegendreLp m` equals `legendreCoeff`. -/
theorem inner_shiftedLegendreLp_eq_legendreCoeff (m : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ⟪shiftedLegendreLp m, f⟫_ℝ = legendreCoeff (fun x ↦ f x) m := by
  rw [L2.inner_def, legendreCoeff_def, intervalIntegral_eq_setIntegral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [shiftedLegendreLp_apply_ae m] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- $L^2((0, 1))$-orthonormality of `shiftedLegendreLp`. -/
theorem inner_shiftedLegendreLp (m k : ℕ) :
    ⟪shiftedLegendreLp m, shiftedLegendreLp k⟫_ℝ = if m = k then 1 else 0 := by
  rw [inner_shiftedLegendreLp_eq_legendreCoeff,
    legendreCoeff_congr_ae (shiftedLegendreLp_apply_ae k) m,
    legendreCoeff_shiftedLegendreOrthonormal]
  simp [eq_comm]

/-- The sequence `shiftedLegendreLp` is orthonormal in $L^2((0, 1))$. -/
theorem orthonormal_shiftedLegendreLp : Orthonormal ℝ shiftedLegendreLp :=
  orthonormal_iff_ite.mpr inner_shiftedLegendreLp

/-- Each basis vector `shiftedLegendreLp m` has unit $L^2((0, 1))$ norm. -/
@[simp]
theorem norm_shiftedLegendreLp (m : ℕ) : ‖shiftedLegendreLp m‖ = 1 :=
  orthonormal_shiftedLegendreLp.norm_eq_one m

/-- The span of `shiftedLegendreLp` has trivial orthogonal complement in $L^2((0, 1))$. -/
theorem orthogonalComplement_span_shiftedLegendreLp_eq_bot :
    (Submodule.span ℝ (Set.range shiftedLegendreLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo
  have : (volume.restrict (Set.Ioo (0 : ℝ) 1)).WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure
      (volume.restrict (Set.Ioo (0 : ℝ) 1))
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ‖f‖ ≤ 2 * ε := by
    intro ε hε
    have hd := BoundedContinuousFunction.toLp_denseRange ℝ
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    obtain ⟨g, hfg⟩ := Metric.denseRange_iff.mp hd f ε hε
    have hg_cont : ContinuousOn (fun x ↦ g x) (Set.Icc (0 : ℝ) 1) := g.continuous.continuousOn
    have htend := tendsto_integral_sub_legendreProj_sq hg_cont
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨n, hn⟩ := htend (ε ^ 2) (sq_pos_of_pos hε)
    have hn_lt : ∫ x in (0 : ℝ)..1, (g x - legendreProj n g x) ^ 2 < ε ^ 2 := by
      have h0 := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
        fun _ _ ↦ sq_nonneg _)] at h0
      exact h0
    let pLp : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ∑ m ∈ Finset.range n, legendreCoeff g m • shiftedLegendreLp m
    have hp_mem : pLp ∈ Submodule.span ℝ (Set.range shiftedLegendreLp) :=
      Submodule.sum_mem _ fun m _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    have hp_ae : (pLp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] legendreProj n g := by
      have hcoe : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          pLp x = ∑ m ∈ Finset.range n, legendreCoeff g m * shiftedLegendreLp m x := by
        filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n)
          (fun m ↦ legendreCoeff g m • shiftedLegendreLp m),
          (Filter.eventually_all_finset (Finset.range n)).2
            fun m _ ↦ Lp.coeFn_smul (legendreCoeff g m) (shiftedLegendreLp m)]
          with x hsum hsmul
        rw [hsum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hsmul m hm, Pi.smul_apply, smul_eq_mul]
      filter_upwards [hcoe, (Filter.eventually_all_finset (Finset.range n)).2
        fun m _ ↦ shiftedLegendreLp_apply_ae m] with x hx hbasis
      rw [hx, legendreProj_apply]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [hbasis m hm]
    let gLp := BoundedContinuousFunction.toLp 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ℝ g
    have hgp_sq : ‖gLp - pLp‖ ^ 2 < ε ^ 2 := by
      rw [norm_lp_sq_eq_intervalIntegral_sq]
      have hae : (fun x ↦ (gLp - pLp) x ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun x ↦ (g x - legendreProj n g x) ^ 2 := by
        filter_upwards [Lp.coeFn_sub gLp pLp,
          BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ℝ g,
          hp_ae] with x hsub hg hp
        rw [hsub, Pi.sub_apply, hg, hp]
      rw [intervalIntegral_congr_ae_Ioo hae]
      exact hn_lt
    have hgp : ‖gLp - pLp‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le hgp_sq
    have hfp : ‖f - pLp‖ < 2 * ε := by
      change dist f gLp < ε at hfg
      rw [dist_eq_norm] at hfg
      calc ‖f - pLp‖
          = ‖(f - gLp) + (gLp - pLp)‖ := by congr 1; abel
        _ ≤ ‖f - gLp‖ + ‖gLp - pLp‖ := norm_add_le _ _
        _ < ε + ε := add_lt_add hfg hgp
        _ = 2 * ε := by ring
    have horth : ⟪f, pLp⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hf pLp hp_mem
    have hpyth : ‖f‖ ^ 2 ≤ ‖f - pLp‖ ^ 2 := by
      rw [norm_sub_sq_real, horth, mul_zero, sub_zero]
      linarith [sq_nonneg ‖pLp‖]
    have hsq : ‖f‖ ^ 2 ≤ (2 * ε) ^ 2 := hpyth.trans (pow_le_pow_left₀ (norm_nonneg _) hfp.le 2)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have h0 : ‖f‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    simpa [zero_add] using (hnorm_le (ε / 2) (half_pos hε)).trans_eq (by ring)) (norm_nonneg _)
  exact norm_eq_zero.mp h0

/-- The orthonormal shifted Legendre Hilbert basis of $L^2((0, 1))$. -/
def shiftedLegendreHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_shiftedLegendreLp
    orthogonalComplement_span_shiftedLegendreLp_eq_bot

/-- The `m`-th element of `shiftedLegendreHilbertBasis` is `shiftedLegendreLp m`. -/
@[simp, grind =]
theorem shiftedLegendreHilbertBasis_apply (m : ℕ) :
    shiftedLegendreHilbertBasis m = shiftedLegendreLp m := by
  exact congr_fun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_shiftedLegendreLp
    orthogonalComplement_span_shiftedLegendreLp_eq_bot) m

/-- Representation coefficient in `shiftedLegendreHilbertBasis` for an $L^2((0, 1))$ function
agreeing almost everywhere with `g`. -/
theorem repr_shiftedLegendreHilbertBasis_eq_of_ae_eq
    {f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))} {g : ℝ → ℝ}
    (hg : (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) (m : ℕ) :
    shiftedLegendreHilbertBasis.repr f m = legendreCoeff g m := by
  rw [shiftedLegendreHilbertBasis.repr_apply_apply, shiftedLegendreHilbertBasis_apply,
    inner_shiftedLegendreLp_eq_legendreCoeff]
  exact legendreCoeff_congr_ae hg m

/-- Representation coefficient of a continuous function on `[0, 1]` in
`shiftedLegendreHilbertBasis` equals `legendreCoeff`. -/
theorem repr_shiftedLegendreHilbertBasis_eq_legendreCoeff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (m : ℕ) :
    shiftedLegendreHilbertBasis.repr ((memLp_of_continuousOn_Icc hf).toLp f) m =
      legendreCoeff f m :=
  repr_shiftedLegendreHilbertBasis_eq_of_ae_eq (memLp_of_continuousOn_Icc hf).coeFn_toLp m

/-- Parseval identity for `shiftedLegendreLp` in $L^2((0, 1))$. -/
theorem hasSum_sq_inner_shiftedLegendreLp
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    HasSum (fun m ↦ ⟪shiftedLegendreLp m, f⟫_ℝ ^ 2) (‖f‖ ^ 2) := by
  have hs := shiftedLegendreHilbertBasis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at hs
  refine hs.congr_fun fun m ↦ ?_
  rw [shiftedLegendreHilbertBasis_apply, real_inner_comm f, sq]

end HilbertBasis

section LegendreProjectionL

/-- The finite-dimensional subspace of $L^2((0, 1))$ spanned by the first `n` orthonormal
shifted Legendre basis functions. -/
def legendreSubspace (n : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  Submodule.span ℝ (shiftedLegendreHilbertBasis '' (Finset.range n : Set ℕ))

/-- Definitional equation for `legendreSubspace`. -/
lemma legendreSubspace_def (n : ℕ) :
    legendreSubspace n =
      Submodule.span ℝ (shiftedLegendreHilbertBasis '' (Finset.range n : Set ℕ)) :=
  rfl

/-- Every `legendreSubspace n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalLegendreSubspace (n : ℕ) :
    FiniteDimensional ℝ (legendreSubspace n) :=
  FiniteDimensional.span_of_finite ℝ ((Finset.range n).finite_toSet.image _)

/-- The `m`-th basis function lies in `legendreSubspace n` whenever `m < n`. -/
theorem shiftedLegendreLp_mem_legendreSubspace {m n : ℕ} (hmn : m < n) :
    shiftedLegendreLp m ∈ legendreSubspace n := by
  rw [legendreSubspace_def]
  exact Submodule.subset_span ⟨m, Finset.mem_range.mpr hmn, shiftedLegendreHilbertBasis_apply m⟩

/-- The orthogonal projection onto `legendreSubspace n` as a continuous linear operator on
$L^2((0, 1))$. -/
def legendreProjL (n : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (legendreSubspace n).starProjection

/-- Definitional equation for `legendreProjL`. -/
lemma legendreProjL_def (n : ℕ) : legendreProjL n = (legendreSubspace n).starProjection := rfl

/-- The image of `legendreProjL n` lies in `legendreSubspace n`. -/
@[simp]
theorem legendreProjL_mem (n : ℕ) (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    legendreProjL n f ∈ legendreSubspace n := by
  rw [legendreProjL_def]
  exact Submodule.starProjection_apply_mem _ f

/-- `legendreProjL n` fixes every element of `legendreSubspace n`. -/
theorem legendreProjL_eq_self_of_mem {n : ℕ}
    {f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))} (hf : f ∈ legendreSubspace n) :
    legendreProjL n f = f := by
  rw [legendreProjL_def]
  exact Submodule.starProjection_eq_self_iff.mpr hf

/-- Expansion of `legendreProjL n f` as a finite sum over `Finset.range n`. -/
theorem legendreProjL_apply_eq_sum (n : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    legendreProjL n f =
      ∑ m ∈ Finset.range n,
        ⟪shiftedLegendreHilbertBasis m, f⟫_ℝ • shiftedLegendreHilbertBasis m := by
  rw [legendreProjL_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [legendreSubspace_def]
    exact Submodule.sum_mem _ fun m hm ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, Finset.mem_coe.mpr hm, rfl⟩)
  · intro w hw
    rw [legendreSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨k, hk, rfl⟩
      rw [inner_sub_left, shiftedLegendreHilbertBasis.orthonormal.inner_left_sum
          (fun m ↦ ⟪shiftedLegendreHilbertBasis m, f⟫_ℝ) (Finset.mem_coe.mp hk),
        conj_trivial, real_inner_comm f, sub_self]
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_right, hx, mul_zero]

/-- The zeroth Legendre projection is the zero operator. -/
@[simp]
theorem legendreProjL_zero : legendreProjL 0 = 0 := by
  ext f
  rw [legendreProjL_apply_eq_sum]
  simp

/-- The orthogonal projection `legendreProjL n` has rank at most `n`. -/
theorem rank_legendreProjL_le (n : ℕ) : (legendreProjL n).rank ≤ n := by
  have hrange : LinearMap.range (legendreProjL n :
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) ≤ legendreSubspace n := by
    rintro _ ⟨f, rfl⟩
    exact legendreProjL_mem n f
  refine (Submodule.rank_mono hrange).trans ?_
  rw [legendreSubspace_def]
  refine (rank_span_le _).trans ?_
  refine Cardinal.mk_image_le.trans ?_
  simp

/-- Almost-everywhere identification of `legendreProjL n f` with `legendreProj n g` when
`f =ᵐ g` on `(0, 1)`. -/
theorem legendreProjL_coe_ae_eq_of_ae_eq
    {f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))} {g : ℝ → ℝ}
    (hg : (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) (n : ℕ) :
    (legendreProjL n f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] legendreProj n g := by
  rw [legendreProjL_apply_eq_sum]
  have hcoe : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (∑ m ∈ Finset.range n,
          ⟪shiftedLegendreHilbertBasis m, f⟫_ℝ • shiftedLegendreHilbertBasis m) x =
        ∑ m ∈ Finset.range n, ⟪shiftedLegendreLp m, f⟫_ℝ * shiftedLegendreLp m x := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n)
      (fun m ↦ ⟪shiftedLegendreHilbertBasis m, f⟫_ℝ • shiftedLegendreHilbertBasis m),
      (Filter.eventually_all_finset (Finset.range n)).2
        fun m _ ↦ Lp.coeFn_smul ⟪shiftedLegendreHilbertBasis m, f⟫_ℝ
          (shiftedLegendreHilbertBasis m)] with x hsum hsmul
    rw [hsum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hsmul m hm, Pi.smul_apply, smul_eq_mul, shiftedLegendreHilbertBasis_apply]
  filter_upwards [hcoe, (Filter.eventually_all_finset (Finset.range n)).2
    fun m _ ↦ shiftedLegendreLp_apply_ae m] with x hx hbasis
  rw [hx, legendreProj_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hbasis m hm, inner_shiftedLegendreLp_eq_legendreCoeff, legendreCoeff_congr_ae hg m]

/-- For a continuous function on `[0, 1]`, `legendreProjL n` agrees almost everywhere on `(0, 1)`
with `legendreProj n`. -/
theorem legendreProjL_coe_ae_eq_legendreProj {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    (legendreProjL n ((memLp_of_continuousOn_Icc hf).toLp f) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
      legendreProj n f :=
  legendreProjL_coe_ae_eq_of_ae_eq (memLp_of_continuousOn_Icc hf).coeFn_toLp n

/-- Every real polynomial defines an element of $L^2((0, 1))$. -/
theorem memLp_poly_eval (p : ℝ[X]) :
    MemLp (fun x ↦ p.eval x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine memLp_of_continuousOn_Icc ?_
  rw [show (fun x ↦ p.eval x) =
      fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i from
    _root_.funext fun x ↦ p.eval_eq_sum_range x]
  exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_pow i)).continuousOn

/-- Every polynomial of `natDegree < n` defines an element of `legendreSubspace n`. -/
theorem mem_legendreSubspace_of_natDegree_lt {p : ℝ[X]} {n : ℕ} (hp : p.natDegree < n) :
    (memLp_poly_eval p).toLp (fun x ↦ p.eval x) ∈ legendreSubspace n := by
  have hpdeg : p.degree < (n : WithBot ℕ) := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rwa [degree_eq_natDegree hp0, Nat.cast_lt]
  obtain ⟨c, hc⟩ := exists_eq_sum_shiftedLegendreOrthonormal hpdeg
  let v : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ∑ m ∈ Finset.range n, c m • shiftedLegendreLp m
  have hv_mem : v ∈ legendreSubspace n :=
    Submodule.sum_mem _ fun m hm ↦
      Submodule.smul_mem _ _ (shiftedLegendreLp_mem_legendreSubspace (Finset.mem_range.mp hm))
  have hv_eq : (memLp_poly_eval p).toLp (fun x ↦ p.eval x) = v := by
    apply Lp.ext
    filter_upwards [(memLp_poly_eval p).coeFn_toLp,
      Lp.coeFn_fun_finsetSum (Finset.range n) (fun m ↦ c m • shiftedLegendreLp m),
      (Filter.eventually_all_finset (Finset.range n)).2
        fun m _ ↦ Lp.coeFn_smul (c m) (shiftedLegendreLp m),
      (Filter.eventually_all_finset (Finset.range n)).2
        fun m _ ↦ shiftedLegendreLp_apply_ae m] with x hx hsum hsmul hbasis
    rw [hx, hsum, hc x]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hsmul m hm, Pi.smul_apply, smul_eq_mul, hbasis m hm, mul_comm]
  rwa [hv_eq]

/-- Any polynomial of `natDegree < n` is orthogonal in $L^2((0, 1))$ to `shiftedLegendreLp m`
for all `n ≤ m`. -/
theorem inner_shiftedLegendreLp_of_natDegree_lt_zero {p : ℝ[X]} {n m : ℕ}
    (hp : p.natDegree < n) (hnm : n ≤ m) :
    ⟪shiftedLegendreLp m, (memLp_poly_eval p).toLp (fun x ↦ p.eval x)⟫_ℝ = 0 := by
  have hp_mem : (memLp_poly_eval p).toLp (fun x ↦ p.eval x) ∈ legendreSubspace n :=
    mem_legendreSubspace_of_natDegree_lt hp
  rw [legendreSubspace_def] at hp_mem
  refine Submodule.span_induction (p := fun y _ ↦ ⟪shiftedLegendreLp m, y⟫_ℝ = 0)
    ?_ ?_ ?_ ?_ hp_mem
  · rintro _ ⟨k, hk, rfl⟩
    rw [shiftedLegendreHilbertBasis_apply, inner_shiftedLegendreLp]
    have hkn : k < n := Finset.mem_range.mp hk
    simp [show m ≠ k by omega]
  · simp
  · intro _ _ _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c _ _ hx
    rw [inner_smul_right, hx, mul_zero]

end LegendreProjectionL

section RodriguesFormula

private lemma iteratedDeriv_poly_eval (p : ℝ[X]) :
    ∀ (k : ℕ) (t : ℝ), iteratedDeriv k (fun x : ℝ ↦ p.eval x) t = (derivative^[k] p).eval t
  | 0, t => by simp
  | k + 1, t => by
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ (derivative p).eval x :=
      _root_.funext fun x ↦ p.deriv
    rw [hderiv, iteratedDeriv_poly_eval (derivative p) k t, Function.iterate_succ_apply]

private lemma map_iterate_derivative (p : ℤ[X]) :
    ∀ k : ℕ, (derivative^[k] p).map (algebraMap ℤ ℝ) = derivative^[k] (p.map (algebraMap ℤ ℝ))
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← derivative_map,
      map_iterate_derivative p k]

/-- **Exact Rodrigues representation** for the orthonormal shifted Legendre polynomials on `ℝ`:
$\frac{(-1)^m \sqrt{2m + 1}}{m!} \frac{d^m}{dt^m}\bigl(t^m(1 - t)^m\bigr) = \varphi_m(t)$. -/
theorem rodrigues_shiftedLegendreOrthonormal (m : ℕ) (t : ℝ) :
    ((-1 : ℝ) ^ m * Real.sqrt (2 * (m : ℝ) + 1) / (Nat.factorial m : ℝ)) *
        iteratedDeriv m (fun x : ℝ ↦ x ^ m * (1 - x) ^ m) t =
      shiftedLegendreOrthonormal m t := by
  let q : ℤ[X] := X ^ m * (1 - (X : ℤ[X])) ^ m
  have hfun : (fun x : ℝ ↦ x ^ m * (1 - x) ^ m) =
      fun x : ℝ ↦ (q.map (algebraMap ℤ ℝ)).eval x := by
    ext x
    simp [q]
  rw [hfun, iteratedDeriv_poly_eval, ← map_iterate_derivative, ← factorial_mul_shiftedLegendre_eq]
  have hmap : (((m ! : ℤ[X]) * shiftedLegendre m).map (algebraMap ℤ ℝ)).eval t =
      (m ! : ℝ) * aeval t (shiftedLegendre m) := by
    rw [Polynomial.map_mul, eval_mul, Polynomial.map_natCast, eval_natCast, eval_map, ← aeval_def]
  rw [hmap, shiftedLegendreOrthonormal_apply,
    legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two m (2 * t - 1),
    show ((2 * t - 1) + 1) / 2 = t by ring]
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac]

end RodriguesFormula

section SharpH1Bound

private theorem norm_sub_legendreProjL_le
    (n : ℕ) (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖f - legendreProjL n f‖ ≤ ‖f‖ := by
  rw [legendreProjL_def, ← Submodule.starProjection_orthogonal_val]
  exact (legendreSubspace n)ᗮ.norm_starProjection_apply_le f

private theorem norm_sub_legendreProjL_sq_add
    (n : ℕ) (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖f - legendreProjL n f‖ ^ 2 +
      ∑ m ∈ Finset.range n, ⟪shiftedLegendreLp m, f⟫_ℝ ^ 2 = ‖f‖ ^ 2 := by
  have hpy := (legendreSubspace n).norm_sq_eq_add_norm_sq_starProjection f
  rw [Submodule.starProjection_orthogonal_val, ← legendreProjL_def] at hpy
  have hproj : ‖legendreProjL n f‖ ^ 2 = ∑ m ∈ Finset.range n, ⟪shiftedLegendreLp m, f⟫_ℝ ^ 2 := by
    rw [legendreProjL_apply_eq_sum, ← real_inner_self_eq_norm_sq,
      shiftedLegendreHilbertBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [conj_trivial, shiftedLegendreHilbertBasis_apply, sq]
  linarith

private theorem norm_sub_legendreProjL_sq_le_of_tail_bound {n : ℕ}
    {f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))} {B : ℝ}
    (hB : ∀ M : ℕ, ∑ m ∈ Finset.Ico n M, ⟪shiftedLegendreLp m, f⟫_ℝ ^ 2 ≤ B) :
    ‖f - legendreProjL n f‖ ^ 2 ≤ B := by
  have hsum := (hasSum_sq_inner_shiftedLegendreLp f).tendsto_sum_nat
  have hle : ‖f‖ ^ 2 ≤ ∑ m ∈ Finset.range n, ⟪shiftedLegendreLp m, f⟫_ℝ ^ 2 + B := by
    refine le_of_tendsto hsum ?_
    filter_upwards [eventually_ge_atTop n] with M hM
    rw [← Finset.sum_range_add_sum_Ico (fun m ↦ ⟪shiftedLegendreLp m, f⟫_ℝ ^ 2) hM]
    exact add_le_add_right (hB M) _
  linarith [norm_sub_legendreProjL_sq_add n f]

private theorem sum_Ico_inner_w1p_sq_le_sharp
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∑ m ∈ Finset.Ico n M, ⟪shiftedLegendreLp m, TauCeti.W1p.value u⟫_ℝ ^ 2 ≤
      (4 * (n : ℝ) ^ 2)⁻¹ *
        ∑ j ∈ Finset.Ico (n - 1) (M + 1), ⟪shiftedLegendreLp j, TauCeti.W1p.gradient u⟫_ℝ ^ 2 := by
  let q : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
    (Set.projIcc 0 1 zero_le_one x)
  let a : ℕ → ℝ := fun m ↦ ⟪shiftedLegendreLp m, TauCeti.W1p.value u⟫_ℝ
  let b : ℕ → ℝ := fun j ↦ ⟪shiftedLegendreLp j, TauCeti.W1p.gradient u⟫_ℝ
  have ha_eq (m : ℕ) : a m = legendreCoeff q m := by
    rw [show a m = ⟪shiftedLegendreLp m, TauCeti.W1p.value u⟫_ℝ from rfl,
      inner_shiftedLegendreLp_eq_legendreCoeff]
    exact legendreCoeff_congr_ae (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u) m
  have hb_eq (j : ℕ) : b j = legendreCoeff (fun x ↦ TauCeti.W1p.gradient u x) j :=
    inner_shiftedLegendreLp_eq_legendreCoeff j (TauCeti.W1p.gradient u)
  have hterm : ∀ m ∈ Finset.Ico n M,
      a m ^ 2 ≤
        b (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) +
          b (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := hn.trans (Finset.mem_Ico.mp hm).1
    have hip (k : ℕ) :
        legendreIP (fun x ↦ TauCeti.W1p.gradient u x) k =
          b k / Real.sqrt (2 * (k : ℝ) + 1) := by
      rw [hb_eq k, legendreCoeff_eq_sqrt_mul_legendreIP,
        mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
    rw [ha_eq m, legendreCoeff_eq_sqrt_mul_legendreIP,
      legendreIP_intervalRepresentativeL_eq u hm1, hip (m - 1), hip (m + 1)]
    set d0 : ℝ := 2 * (m : ℝ) + 1
    set d1 : ℝ := 2 * ((m - 1 : ℕ) : ℝ) + 1
    set d2 : ℝ := 2 * ((m + 1 : ℕ) : ℝ) + 1
    have hd0 : 0 < d0 := by positivity
    have hd1 : 0 < d1 := by positivity
    have hd2 : 0 < d2 := by positivity
    have h2ab : (b (m - 1) / Real.sqrt d1 - b (m + 1) / Real.sqrt d2) ^ 2 ≤
        2 * (b (m - 1) ^ 2 / d1 + b (m + 1) ^ 2 / d2) := by
      nlinarith [sq_nonneg (b (m - 1) / Real.sqrt d1 + b (m + 1) / Real.sqrt d2),
        show (b (m - 1) / Real.sqrt d1) ^ 2 = b (m - 1) ^ 2 / d1 by
          rw [div_pow, Real.sq_sqrt hd1.le],
        show (b (m + 1) / Real.sqrt d2) ^ 2 = b (m + 1) ^ 2 / d2 by
          rw [div_pow, Real.sq_sqrt hd2.le]]
    calc (Real.sqrt d0 * ((b (m - 1) / Real.sqrt d1 - b (m + 1) / Real.sqrt d2) / (2 * d0))) ^ 2
        = (b (m - 1) / Real.sqrt d1 - b (m + 1) / Real.sqrt d2) ^ 2 / (4 * d0) := by
            rw [mul_pow, div_pow, Real.sq_sqrt hd0.le]; field_simp [hd0.ne']; ring
      _ ≤ (2 * (b (m - 1) ^ 2 / d1 + b (m + 1) ^ 2 / d2)) / (4 * d0) :=
            div_le_div_of_nonneg_right h2ab (by positivity)
      _ = b (m - 1) ^ 2 / (2 * d0 * d1) + b (m + 1) ^ 2 / (2 * d0 * d2) := by
            field_simp [hd0.ne', hd1.ne', hd2.ne']; ring
  let w1 : ℕ → ℝ := fun j ↦ (2 * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1))⁻¹
  let w2 : ℕ → ℝ := fun j ↦
    if n + 1 ≤ j then (2 * (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))⁻¹ else 0
  have h1 :
      ∑ m ∈ Finset.Ico n M,
          b (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) ≤
        ∑ j ∈ Finset.Ico (n - 1) (M + 1), w1 j * b j ^ 2 := by
    have heq :
        ∑ m ∈ Finset.Ico n M,
            b (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) =
          ∑ m ∈ Finset.Ico n M, w1 (m - 1) * b (m - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := hn.trans (Finset.mem_Ico.mp hm).1
      dsimp [w1]
      rw [Nat.cast_sub hm1, Nat.cast_one, div_eq_inv_mul]
      congr 2
      ring
    rw [heq]
    have hinj : Set.InjOn (· - 1) (Finset.Ico n M) := fun x hx y hy hxy ↦ by
      have hx1 : 1 ≤ x := hn.trans (Finset.mem_Ico.mp hx).1
      have hy1 : 1 ≤ y := hn.trans (Finset.mem_Ico.mp hy).1
      dsimp only at hxy
      omega
    rw [← Finset.sum_image (f := fun j ↦ w1 j * b j ^ 2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ ?_
    · rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      rcases Finset.mem_Ico.mp hm with ⟨hm_lo, hm_hi⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · exact mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
  have h2 :
      ∑ m ∈ Finset.Ico n M,
          b (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) ≤
        ∑ j ∈ Finset.Ico (n - 1) (M + 1), w2 j * b j ^ 2 := by
    have heq :
        ∑ m ∈ Finset.Ico n M,
            b (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) =
          ∑ m ∈ Finset.Ico n M, w2 (m + 1) * b (m + 1) ^ 2 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lo : n ≤ m := (Finset.mem_Ico.mp hm).1
      dsimp [w2]
      simp only [show n + 1 ≤ m + 1 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one,
        div_eq_inv_mul]
      congr 2
      ring
    rw [heq]
    have hinj : Set.InjOn (· + 1) (Finset.Ico n M) := fun x _ y _ hxy ↦ by
      dsimp only at hxy
      omega
    rw [← Finset.sum_image (f := fun j ↦ w2 j * b j ^ 2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ ?_
    · rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      rcases Finset.mem_Ico.mp hm with ⟨hm_lo, hm_hi⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · dsimp [w2]
      split_ifs with hj
      · have hpos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
          linarith
        exact mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
      · simp
  have hw_le : ∀ j ∈ Finset.Ico (n - 1) (M + 1),
      (w1 j + w2 j) * b j ^ 2 ≤ (4 * (n : ℝ) ^ 2)⁻¹ * b j ^ 2 := by
    intro j hj
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hj_lo : n - 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_ge_r : (n : ℝ) - 1 ≤ (j : ℝ) := by
      have : n ≤ j + 1 := by omega
      have : (n : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [w1, w2]
    split_ifs with hj_hi
    · have hj_r : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_hi
      have ha1 : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
      have ha2 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
      have ha3 : (0 : ℝ) < 2 * (j : ℝ) + 3 := by linarith
      have hcomb :
          (2 * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1))⁻¹ +
            (2 * (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))⁻¹ =
          ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 3))⁻¹ := by
        field_simp [ha1.ne', ha2.ne', ha3.ne']
        ring
      rw [hcomb]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [sq_nonneg ((j : ℝ) - (n : ℝ) - 1)]
    · rw [add_zero]
      have ha1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
      have ha2 : (0 : ℝ) < 2 * (j : ℝ) + 3 := by linarith
      refine inv_anti₀ (by positivity) ?_
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
  calc ∑ m ∈ Finset.Ico n M, a m ^ 2
      ≤ ∑ m ∈ Finset.Ico n M,
          (b (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) +
            b (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1))) :=
        Finset.sum_le_sum hterm
    _ = ∑ m ∈ Finset.Ico n M,
            b (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) +
          ∑ m ∈ Finset.Ico n M,
            b (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) :=
        Finset.sum_add_distrib
    _ ≤ ∑ j ∈ Finset.Ico (n - 1) (M + 1), w1 j * b j ^ 2 +
          ∑ j ∈ Finset.Ico (n - 1) (M + 1), w2 j * b j ^ 2 := add_le_add h1 h2
    _ = ∑ j ∈ Finset.Ico (n - 1) (M + 1), (w1 j + w2 j) * b j ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.Ico (n - 1) (M + 1), (4 * (n : ℝ) ^ 2)⁻¹ * b j ^ 2 :=
        Finset.sum_le_sum hw_le
    _ = (4 * (n : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.Ico (n - 1) (M + 1), b j ^ 2 :=
        (Finset.mul_sum _ _ _).symm

/-- **Sharp $H^1(0, 1)$ Legendre projection bound**: for every $u \in W^{1, 2}(0, 1)$ and every
$n \ge 1$, $\|u - P_n u\|_{L^2(0, 1)} \le \frac{1}{2n}\|u'\|_{L^2(0, 1)}$. -/
theorem norm_sub_legendreProjL_le_div_two_mul
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖TauCeti.W1p.value u - legendreProjL n (TauCeti.W1p.value u)‖ ≤
      ‖TauCeti.W1p.gradient u‖ / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq :
      ‖TauCeti.W1p.value u - legendreProjL n (TauCeti.W1p.value u)‖ ^ 2 ≤
        (‖TauCeti.W1p.gradient u‖ / (2 * (n : ℝ))) ^ 2 := by
    refine norm_sub_legendreProjL_sq_le_of_tail_bound fun M ↦ ?_
    have htail := sum_Ico_inner_w1p_sq_le_sharp u hn M
    have hbessel :
        ∑ j ∈ Finset.Ico (n - 1) (M + 1), ⟪shiftedLegendreLp j, TauCeti.W1p.gradient u⟫_ℝ ^ 2 ≤
          ‖TauCeti.W1p.gradient u‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        orthonormal_shiftedLegendreLp.sum_inner_products_le
          (s := Finset.Ico (n - 1) (M + 1)) (TauCeti.W1p.gradient u)
    refine htail.trans <| (mul_le_mul_of_nonneg_left hbessel (by positivity)).trans_eq ?_
    rw [div_pow, mul_pow]
    ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- **Sharp $H^1(0, 1)$ Legendre projection bound** for the continuous interval representative
of $u \in W^{1, 2}(0, 1)$. -/
theorem sqrt_integral_sub_legendreProj_sq_le_div_two_mul
    (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (∫ x in (0 : ℝ)..1,
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one u (Set.projIcc 0 1 zero_le_one x) -
          legendreProj n (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
            (Set.projIcc 0 1 zero_le_one t)) x) ^ 2) ≤
      ‖TauCeti.W1p.gradient u‖ / (2 * (n : ℝ)) := by
  let q : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
    (Set.projIcc 0 1 zero_le_one x)
  have hae_val := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u
  have hae_proj := legendreProjL_coe_ae_eq_of_ae_eq hae_val n
  have hnorm_eq :
      ‖TauCeti.W1p.value u - legendreProjL n (TauCeti.W1p.value u)‖ =
        Real.sqrt (∫ x in (0 : ℝ)..1, (q x - legendreProj n q x) ^ 2) := by
    have hsq : ‖TauCeti.W1p.value u - legendreProjL n (TauCeti.W1p.value u)‖ ^ 2 =
        ∫ x in (0 : ℝ)..1, (q x - legendreProj n q x) ^ 2 := by
      rw [norm_lp_sq_eq_intervalIntegral_sq]
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value u)
        (legendreProjL n (TauCeti.W1p.value u)), hae_val, hae_proj] with x hsub hv hp
      rw [hsub, Pi.sub_apply, hv, hp]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm_eq]
  exact norm_sub_legendreProjL_le_div_two_mul u hn

end SharpH1Bound

section AllOrdersWkpBound

/-- **All-$n \ge 1$ $W^{k,2}(0, 1)$ Legendre projection bound**: for every $k \in \mathbb{N}$,
every $u \in W^{k, 2}(0, 1)$, and every $n \ge 1$,
$\|u - P_n u\|_{L^2(0, 1)} \le k^k n^{-k} \|u\|_{W^{k, 2}(0, 1)}$. -/
theorem norm_sub_legendreProjL_le_of_wkp (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 k)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖TauCeti.Wkp.value k u - legendreProjL n (TauCeti.Wkp.value k u)‖ ≤
      ((k : ℝ) ^ k) * (n : ℝ) ^ (-(k : ℤ)) * ‖u‖ := by
  cases k with
  | zero =>
    simpa [TauCeti.Wkp.value_zero] using norm_sub_legendreProjL_le n u
  | succ r =>
    by_cases hnk : r + 1 ≤ n
    · have hrate := sqrt_integral_sub_legendreProj_sq_le_of_wkp_value r u hnk
      have hae := legendreProjL_coe_ae_eq_of_ae_eq
        (Filter.EventuallyEq.rfl (f := fun x ↦ TauCeti.Wkp.value (r + 1) u x)) n
      have hnorm_eq :
          ‖TauCeti.Wkp.value (r + 1) u - legendreProjL n (TauCeti.Wkp.value (r + 1) u)‖ =
            Real.sqrt (∫ x in (0 : ℝ)..1,
              (TauCeti.Wkp.value (r + 1) u x -
                legendreProj n (fun t ↦ TauCeti.Wkp.value (r + 1) u t) x) ^ 2) := by
        have hsq :
            ‖TauCeti.Wkp.value (r + 1) u - legendreProjL n (TauCeti.Wkp.value (r + 1) u)‖ ^ 2 =
              ∫ x in (0 : ℝ)..1,
                (TauCeti.Wkp.value (r + 1) u x -
                  legendreProj n (fun t ↦ TauCeti.Wkp.value (r + 1) u t) x) ^ 2 := by
          rw [norm_lp_sq_eq_intervalIntegral_sq]
          refine intervalIntegral_congr_ae_Ioo ?_
          filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (r + 1) u)
            (legendreProjL n (TauCeti.Wkp.value (r + 1) u)), hae] with x hsub hp
          rw [hsub, Pi.sub_apply, hp]
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_eq]
      exact_mod_cast hrate
    · have hval :
          ‖TauCeti.Wkp.value (r + 1) u - legendreProjL n (TauCeti.Wkp.value (r + 1) u)‖ ≤
            ‖u‖ :=
        (norm_sub_legendreProjL_le n _).trans (TauCeti.Wkp.norm_value_le (r + 1) u)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnk_le : (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ r + 1)
      have hratio : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (n : ℝ) :=
        (one_le_div hn_pos).mpr hnk_le
      have hpow :
          (1 : ℝ) ≤ (((r + 1 : ℕ) : ℝ) ^ (r + 1)) * (n : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
        have h1 : (1 : ℝ) ≤ (((r + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (r + 1) := one_le_pow₀ hratio
        refine h1.trans_eq ?_
        rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
      refine hval.trans ?_
      simpa using mul_le_mul_of_nonneg_right hpow (norm_nonneg u)

end AllOrdersWkpBound

section Witnesses

/-- Non-vacuity witness: the zeroth Legendre Hilbert basis element equals `1` almost everywhere on
`(0, 1)`. -/
theorem shiftedLegendreHilbertBasis_zero_ae :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), shiftedLegendreHilbertBasis 0 x = 1 := by
  filter_upwards [shiftedLegendreLp_apply_ae 0] with x hx
  rw [shiftedLegendreHilbertBasis_apply, hx, shiftedLegendreOrthonormal_zero]

/-- Exact $L^2((0, 1))$ projection error witness for $f(x) = x$ at $n = 1$:
$\|x - P_1 x\|_{L^2(0, 1)} = \frac{1}{2\sqrt{3}}$. -/
theorem norm_sub_legendreProjL_id_one :
    ‖(memLp_of_continuousOn_Icc continuousOn_id).toLp id -
        legendreProjL 1 ((memLp_of_continuousOn_Icc continuousOn_id).toLp id)‖ =
      1 / (2 * Real.sqrt 3) := by
  let idLp := (memLp_of_continuousOn_Icc continuousOn_id).toLp id
  have hcoeff0 : legendreCoeff id 0 = 1 / 2 := by
    rw [legendreCoeff_def]
    simp_rw [shiftedLegendreOrthonormal_zero, mul_one, id]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
      fun x _ ↦ by simpa using ((hasDerivAt_pow 2 x).div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have hproj_eq : ∀ x : ℝ, legendreProj 1 id x = 1 / 2 := fun x ↦ by
    rw [legendreProj_succ, legendreProj_zero, zero_add, hcoeff0, shiftedLegendreOrthonormal_zero,
      mul_one]
  have hsq :
      ‖idLp - legendreProjL 1 idLp‖ ^ 2 = 1 / 12 := by
    rw [norm_lp_sq_eq_intervalIntegral_sq]
    have hae : (fun x ↦ (idLp - legendreProjL 1 idLp) x ^ 2) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ (x - 1 / 2) ^ 2 := by
      filter_upwards [Lp.coeFn_sub idLp (legendreProjL 1 idLp),
        (memLp_of_continuousOn_Icc continuousOn_id).coeFn_toLp,
        legendreProjL_coe_ae_eq_legendreProj continuousOn_id 1] with x hsub hid hp
      rw [hsub, Pi.sub_apply, hid, id, hp, hproj_eq]
    rw [intervalIntegral_congr_ae_Ioo hae]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3 / 3) ((x - 1 / 2) ^ 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
      have h2 := ((hasDerivAt_pow 3 (x - 1 / 2)).comp x h1).div_const 3
      refine h2.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - 1 / 2) ^ 2).intervalIntegrable 0 1)]
    norm_num
  have hnorm_sq : ‖idLp - legendreProjL 1 idLp‖ ^ 2 = (1 / (2 * Real.sqrt 3)) ^ 2 := by
    rw [hsq, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hnorm_sq

/-- Concrete $W^{1,2}(0, 1)$ witness for `norm_sub_legendreProjL_le_div_two_mul`: $u(x) = x$
satisfies $\|u'\|_{L^2(0, 1)} = 1$ and
$\|u - P_1 u\|_{L^2(0, 1)} = \frac{1}{2\sqrt{3}} < \frac{1}{2}$. -/
theorem exists_w1p_id_norm_sub_legendreProjL_one :
    ∃ u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      ‖TauCeti.W1p.gradient u‖ = 1 ∧
        ‖TauCeti.W1p.value u - legendreProjL 1 (TauCeti.W1p.value u)‖ = 1 / (2 * Real.sqrt 3) ∧
        ‖TauCeti.W1p.value u - legendreProjL 1 (TauCeti.W1p.value u)‖ <
          ‖TauCeti.W1p.gradient u‖ / (2 * (1 : ℕ)) := by
  obtain ⟨u, huv, hug⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (p := 2)
      (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      (Metric.isBounded_Ioo 0 1) (ContinuousLinearMap.id ℝ ℝ)
  have hval_eq : TauCeti.W1p.value u = (memLp_of_continuousOn_Icc continuousOn_id).toLp id := by
    apply Lp.ext
    exact huv.trans (memLp_of_continuousOn_Icc continuousOn_id).coeFn_toLp.symm
  have hdual : (InnerProductSpace.toDual ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) = 1 := by
    apply (InnerProductSpace.toDual ℝ ℝ).injective
    ext
    simp
  have hgrad_norm : ‖TauCeti.W1p.gradient u‖ = 1 := by
    have hsq : ‖TauCeti.W1p.gradient u‖ ^ 2 = 1 ^ 2 := by
      rw [norm_lp_sq_eq_intervalIntegral_sq]
      have hae : (fun x ↦ (TauCeti.W1p.gradient u x) ^ 2) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hug] with x hx
        rw [hx, hdual]
        norm_num
      rw [intervalIntegral_congr_ae_Ioo hae]
      norm_num
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp hsq
  refine ⟨u, hgrad_norm, ?_, ?_⟩
  · rw [hval_eq]
    exact norm_sub_legendreProjL_id_one
  · rw [hval_eq, norm_sub_legendreProjL_id_one, hgrad_norm]
    have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    simp only [Nat.cast_one, mul_one]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end Witnesses

end Polynomial
