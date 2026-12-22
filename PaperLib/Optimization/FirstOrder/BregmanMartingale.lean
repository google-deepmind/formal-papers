module

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dual-Norm Bregman–Martingale Inner-Product Bounds

This module develops general-norm Bregman mirror-descent ghost-sequence bounds and their filtered
martingale-difference expectation inequalities (Alacaoglu–Malitsky, Lemma 16), pairing
`TauCeti.IsDualNormPair` with `TauCeti.IsStronglyConvexWrt` and `bregmanDivergence`:

1. **General dual-norm pair calculus**: positive definiteness, triangle inequality, Fenchel–Young
   dual pairing, finite-dimensional ambient coercivity, and inheritance of ambient strong convexity.
2. **Bregman ghost-step and deterministic telescoping bounds**: one-step three-point mirror
   inequality for `bregmanProxObj ψ (innerSL ℝ (-η • u)) 1 w` and pathwise telescoping over
   `Finset.range K`.
3. **Martingale-difference Bregman–inner-product inequalities**: expectation bounds for adapted
   stochastic ghost sequences over both `0`-based (`Finset.range K`) and `1`-based
   (`Finset.Icc 1 K`) horizons under `MeasureTheory.IsMartingaleDifference` and conditional
   zero-mean conditions.
4. **Canonical compact ghost-sequence existence**: realization on nonempty compact convex
   subsets of finite-dimensional real inner product spaces via `Optimization.bregmanProx` on an
   invariant `C^1` core `X₀ ⊆ X` (including `C^1`-everywhere potentials as a corollary).
5. **Non-vacuity and sharpness witnesses**: exact attainment on weighted Euclidean `ℝ²` with
   mean-zero increment and strict Euclidean separation, plus a counterexample showing that the dual
   norm cannot in general be replaced by the ambient Euclidean norm.

## Main declarations

- `Optimization.isDualNormPair_eq_zero_iff_left`, `Optimization.isDualNormPair_eq_zero_iff_right`,
  `Optimization.isDualNormPair_add_le_left`, `Optimization.isDualNormPair_add_le_right`,
  `Optimization.isDualNormPair_inner_le_young`: basic norm-pair inequalities for
  `TauCeti.IsDualNormPair`.
- `Optimization.exists_pos_mul_norm_le_of_isDualNormPair`,
  `Optimization.strongConvexOn_of_isStronglyConvexWrt_isDualNormPair`: finite-dimensional coercivity
  and ambient strong convexity.
- `Optimization.bregman_prox_ghost_step_le`,
  `Optimization.sum_inner_le_bregmanDivergence_add_sum_dualNorm_sq`,
  `Optimization.sum_inner_Icc_le_bregmanDivergence_add_sum_dualNorm_sq`: deterministic Bregman
  ghost-step and telescoping bounds.
- `Optimization.integral_sum_inner_le_bregmanDivergence_add_sum_dualNorm_sq`,
  `Optimization.integral_sum_inner_Icc_le_bregmanDivergence_add_sum_dualNorm_sq`: stochastic
  Bregman–martingale inner-product bounds.
- `Optimization.bregmanMirrorSeq`, `Optimization.bregmanMirrorSeq_zero`,
  `Optimization.bregmanMirrorSeq_succ`, `Optimization.exists_bregmanMirrorSeq_of_isCompact`,
  `Optimization.exists_bregmanMirrorSeq_of_isCompact_c1`: canonical measurable ghost-sequence
  construction on compact convex domains.
- `Optimization.exists_nonEuclidean_bregman_martingale_witness`,
  `Optimization.exists_bregman_martingale_euclidean_norm_counterexample`: non-vacuity and dual-norm
  sharpness witnesses.

## References

* Jelena Diakonikolas, *A Block Coordinate and Variance-Reduced Method for Generalized
  Variational Inequalities of Minty Type*, arXiv:2411.00979 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Optimization

section DualNormCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive definiteness of the left norm in a dual-norm pair. -/
theorem isDualNormPair_eq_zero_iff_left {pNorm qNorm : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {x : E} : pNorm x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, by rintro rfl; exact hd.map_zero_left⟩
  have hle : ⟪x, x⟫_ℝ ≤ pNorm x * qNorm x := hd.inner_le x x
  rw [hx, zero_mul, real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- Positive definiteness of the right norm in a dual-norm pair. -/
theorem isDualNormPair_eq_zero_iff_right {pNorm qNorm : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {v : E} : qNorm v = 0 ↔ v = 0 :=
  isDualNormPair_eq_zero_iff_left hd.symm

/-- Triangle inequality for the left norm in a dual-norm pair. -/
theorem isDualNormPair_add_le_left {pNorm qNorm : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (x y : E) :
    pNorm (x + y) ≤ pNorm x + pNorm y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hle⟩ := hd.exists_dual_left (x + y) hε
  have hx := (hd.inner_le x v).trans (mul_le_of_le_one_right (hd.nonneg_left x) hv)
  have hy := (hd.inner_le y v).trans (mul_le_of_le_one_right (hd.nonneg_left y) hv)
  rw [inner_add_left] at hle
  linarith

/-- Triangle inequality for the right norm in a dual-norm pair. -/
theorem isDualNormPair_add_le_right {pNorm qNorm : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (u v : E) :
    qNorm (u + v) ≤ qNorm u + qNorm v :=
  isDualNormPair_add_le_left hd.symm u v

/-- Young's inequality for a dual-norm pair: for `0 < α`,
`⟪v, u⟫_ℝ ≤ qNorm v ^ 2 / (2 * α) + (α / 2) * pNorm u ^ 2`. -/
theorem isDualNormPair_inner_le_young {pNorm qNorm : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) {α : ℝ} (hα : 0 < α) (v u : E) :
    ⟪v, u⟫_ℝ ≤ qNorm v ^ 2 / (2 * α) + (α / 2) * pNorm u ^ 2 := by
  have h1 : ⟪v, u⟫_ℝ ≤ pNorm u * qNorm v := by
    rw [real_inner_comm]
    exact hd.inner_le u v
  have h2 : pNorm u * qNorm v ≤ qNorm v ^ 2 / (2 * α) + (α / 2) * pNorm u ^ 2 := by
    rw [← sub_nonneg]
    have heq : qNorm v ^ 2 / (2 * α) + (α / 2) * pNorm u ^ 2 - pNorm u * qNorm v =
        (α * pNorm u - qNorm v) ^ 2 / (2 * α) := by
      field_simp
      ring
    rw [heq]
    positivity
  exact h1.trans h2

private lemma continuous_of_isDualNormPair [FiniteDimensional ℝ E]
    {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm) :
    Continuous pNorm := by
  let b := Module.finBasis ℝ E
  let C : ℝ := ∑ i, pNorm (b i) * ‖(b.coord i).toContinuousLinearMap‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hd.nonneg_left (b i)) (norm_nonneg _)
  have hbound : ∀ z : E, pNorm z ≤ C * ‖z‖ := by
    intro z
    have hrep : z = ∑ i, b.coord i z • b i := by
      have hsr := (b.sum_repr z).symm
      simpa only [b.coord_apply] using hsr
    have htri : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (f : _ → E),
        pNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pNorm (f i) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [hd.map_zero_left]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (isDualNormPair_add_le_left hd _ _).trans (add_le_add le_rfl ih)
    calc
      pNorm z = pNorm (∑ i, b.coord i z • b i) := by rw [← hrep]
      _ ≤ ∑ i, pNorm (b.coord i z • b i) := htri _ _
      _ = ∑ i, |b.coord i z| * pNorm (b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ hd.smul_left _ _
      _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * ‖z‖) * pNorm (b i) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hd.nonneg_left _)
        simpa only [Real.norm_eq_abs, LinearMap.coe_toContinuousLinearMap'] using
          (b.coord i).toContinuousLinearMap.le_opNorm z
      _ = C * ‖z‖ := by
        simp only [C, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  refine ⟨ε / (C + 1), by positivity, fun y hy ↦ ?_⟩
  have h1 : pNorm y - pNorm x ≤ C * dist y x := by
    have hadd := isDualNormPair_add_le_left hd x (y - x)
    rw [add_sub_cancel] at hadd
    have hb := hbound (y - x)
    rw [← dist_eq_norm y x] at hb
    linarith
  have h2 : pNorm x - pNorm y ≤ C * dist y x := by
    have hadd := isDualNormPair_add_le_left hd y (x - y)
    rw [add_sub_cancel] at hadd
    have hb := hbound (x - y)
    rw [norm_sub_rev, ← dist_eq_norm y x] at hb
    linarith
  rw [Real.dist_eq, abs_lt]
  have hCd : C * dist y x < ε := by
    calc
      C * dist y x ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hy.le hC
      _ < (C + 1) * (ε / (C + 1)) := by
        nlinarith [div_pos hε (by linarith : 0 < C + 1)]
      _ = ε := mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)
  exact ⟨by linarith, by linarith⟩

/-- In a finite-dimensional real inner product space, any norm in a `TauCeti.IsDualNormPair`
coercively dominates a positive multiple of the ambient Hilbert norm. -/
theorem exists_pos_mul_norm_le_of_isDualNormPair [FiniteDimensional ℝ E]
    {pNorm qNorm : E → ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm) :
    ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ pNorm x := by
  by_cases hE : Nontrivial E
  · have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
    have hne : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      hcomp.exists_isMinOn hne (continuous_of_isDualNormPair hd).continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀_mem
    have hc_pos : 0 < pNorm x₀ := by
      refine lt_of_le_of_ne (hd.nonneg_left x₀) fun h0 ↦ ?_
      have hx0 : x₀ = 0 := (isDualNormPair_eq_zero_iff_left hd).mp h0.symm
      rw [hx0, norm_zero] at hx₀_norm
      exact one_ne_zero hx₀_norm.symm
    refine ⟨pNorm x₀, hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, hd.map_zero_left]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnx.ne']
      have hmin : pNorm x₀ ≤ pNorm (‖x‖⁻¹ • x) := hx₀_min hunit
      rw [hd.smul_left, abs_of_nonneg (inv_nonneg.mpr hnx.le), ← div_eq_inv_mul,
        le_div_iff₀ hnx] at hmin
      exact hmin
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hx : x = 0 := @Subsingleton.elim E hsub x 0
    simp [hx, hd.map_zero_left]

/-- In a finite-dimensional real inner product space, `σ`-strong convexity with respect to
`pNorm` (`0 < σ`) implies `StrongConvexOn` with a positive modulus `m > 0` with respect to the
ambient Hilbert norm. -/
theorem strongConvexOn_of_isStronglyConvexWrt_isDualNormPair [FiniteDimensional ℝ E]
    {X : Set E} {pNorm qNorm ψ : E → ℝ} {σ : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ : TauCeti.IsStronglyConvexWrt X pNorm σ ψ) (hσ : 0 < σ) :
    ∃ m > 0, StrongConvexOn X m ψ := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_le_of_isDualNormPair hd
  refine ⟨σ * c ^ 2, mul_pos hσ (sq_pos_of_pos hc), ⟨hψ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  have hsc := hψ.2 hx hy ha hb hab
  have hsq : (c * ‖x - y‖) ^ 2 ≤ pNorm (x - y) ^ 2 :=
    sq_le_sq' (by linarith [mul_nonneg hc.le (norm_nonneg (x - y)), hd.nonneg_left (x - y)])
      (hle (x - y))
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  calc
    ψ (a • x + b • y) ≤ a • ψ x + b • ψ y - a * b * (σ / 2 * pNorm (x - y) ^ 2) := hsc
    _ ≤ a • ψ x + b • ψ y - a * b * (σ * c ^ 2 / 2 * ‖x - y‖ ^ 2) := by
      have hdiff : σ * c ^ 2 / 2 * ‖x - y‖ ^ 2 ≤ σ / 2 * pNorm (x - y) ^ 2 := by
        calc
          σ * c ^ 2 / 2 * ‖x - y‖ ^ 2 = (σ / 2) * (c * ‖x - y‖) ^ 2 := by ring
          _ ≤ (σ / 2) * pNorm (x - y) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      nlinarith

end DualNormCalculus

section DeterministicBregmanGhost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One-step general-norm Bregman ghost inequality**: if `wNext ∈ X` minimizes
`u ↦ ⟪-η • v, u⟫_ℝ + bregmanDivergence ψ u w` over `X` where `ψ` is `1`-strongly convex on `X`
with respect to `pNorm`, then for every `x ∈ X`,
`⟪v, x⟫_ℝ ≤ ⟪v, w⟫_ℝ + η⁻¹ * (D_ψ(x, w) - D_ψ(x, wNext)) + (η / 2) * qNorm v ^ 2`. -/
theorem bregman_prox_ghost_step_le {X : Set E} {pNorm qNorm ψ : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ : TauCeti.IsStronglyConvexWrt X pNorm 1 ψ)
    {η : ℝ} (hη : 0 < η) {v w wNext x : E}
    (hw : w ∈ X) (hwNext : wNext ∈ X) (hx : x ∈ X)
    (hdiff_w : DifferentiableAt ℝ ψ w) (hdiff_wNext : DifferentiableAt ℝ ψ wNext)
    (hmin : IsMinOn (bregmanProxObj ψ (innerSL ℝ (-η • v)) 1 w) X wNext) :
    ⟪v, x⟫_ℝ ≤ ⟪v, w⟫_ℝ +
      η⁻¹ * (bregmanDivergence ψ x w - bregmanDivergence ψ x wNext) +
      (η / 2) * qNorm v ^ 2 := by
  have hconv : ConvexOn ℝ X ψ := hψ.convexOn zero_le_one
  have h3 := bregman_three_point_prox_le hconv zero_le_one hwNext hx hmin hdiff_wNext
  simp only [innerSL_apply_apply, real_inner_smul_left, one_mul] at h3
  have hquad := hψ.bregmanDivergence_ge hd.neg_left hwNext hw hdiff_w
  have hsplit : η * ⟪v, x⟫_ℝ =
      η * ⟪v, w⟫_ℝ + η * ⟪v, wNext - w⟫_ℝ - η * ⟪v, wNext - x⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right]
    ring
  have hpair : η * ⟪v, wNext - w⟫_ℝ - (1 / 2 : ℝ) * pNorm (wNext - w) ^ 2 ≤
      (η ^ 2 / 2) * qNorm v ^ 2 := by
    have hy1 := isDualNormPair_inner_le_young hd (by positivity : 0 < η⁻¹) v (wNext - w)
    have hmul : η * ⟪v, wNext - w⟫_ℝ ≤
        η * (qNorm v ^ 2 / (2 * η⁻¹) + (η⁻¹ / 2) * pNorm (wNext - w) ^ 2) :=
      mul_le_mul_of_nonneg_left hy1 hη.le
    have heq : η * (qNorm v ^ 2 / (2 * η⁻¹) + (η⁻¹ / 2) * pNorm (wNext - w) ^ 2) =
        (η ^ 2 / 2) * qNorm v ^ 2 + (1 / 2 : ℝ) * pNorm (wNext - w) ^ 2 := by
      field_simp [hη.ne']
    linarith
  have hcomb : η * ⟪v, x⟫_ℝ ≤ η * ⟪v, w⟫_ℝ +
      (bregmanDivergence ψ x w - bregmanDivergence ψ x wNext) +
      (η ^ 2 / 2) * qNorm v ^ 2 := by
    linarith
  have hfin := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hη.le)
  have halg : η⁻¹ * (η * ⟪v, x⟫_ℝ) = ⟪v, x⟫_ℝ := by field_simp [hη.ne']
  have halg2 : η⁻¹ * (η * ⟪v, w⟫_ℝ +
      (bregmanDivergence ψ x w - bregmanDivergence ψ x wNext) + (η ^ 2 / 2) * qNorm v ^ 2) =
      ⟪v, w⟫_ℝ + η⁻¹ * (bregmanDivergence ψ x w - bregmanDivergence ψ x wNext) +
        (η / 2) * qNorm v ^ 2 := by
    field_simp [hη.ne']
  rw [halg, halg2] at hfin
  exact hfin

/-- **Deterministic `0`-based Bregman ghost-sequence telescoping bound** (Alacaoglu–Malitsky,
Lemma 16, deterministic pathwise version): for `w 0 = x₀`, `w (k + 1)` generated by the
mirror step on `X` against `-η • u k`, and any `x ∈ X`,
`∑ k ∈ Finset.range K, ⟪u k, x⟫_ℝ ≤ (∑ k ∈ Finset.range K, ⟪u k, w k⟫_ℝ) +
  η⁻¹ * bregmanDivergence ψ x x₀ + (η / 2) * ∑ k ∈ Finset.range K, qNorm (u k) ^ 2`. -/
theorem sum_inner_le_bregmanDivergence_add_sum_dualNorm_sq
    {X : Set E} {pNorm qNorm ψ : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ : TauCeti.IsStronglyConvexWrt X pNorm 1 ψ)
    {η : ℝ} (hη : 0 < η) (u w : ℕ → E) (x₀ x : E) (K : ℕ)
    (hw0 : w 0 = x₀) (hx : x ∈ X)
    (hw_mem : ∀ k ≤ K, w k ∈ X)
    (hw_diff : ∀ k ≤ K, DifferentiableAt ℝ ψ (w k))
    (hw_min : ∀ k < K,
      IsMinOn (bregmanProxObj ψ (innerSL ℝ (-η • u k)) 1 (w k)) X (w (k + 1))) :
    ∑ k ∈ Finset.range K, ⟪u k, x⟫_ℝ ≤
      (∑ k ∈ Finset.range K, ⟪u k, w k⟫_ℝ) +
        η⁻¹ * bregmanDivergence ψ x x₀ +
        (η / 2) * ∑ k ∈ Finset.range K, qNorm (u k) ^ 2 := by
  have hstep : ∀ k ∈ Finset.range K, ⟪u k, x⟫_ℝ ≤
      ⟪u k, w k⟫_ℝ +
        η⁻¹ * (bregmanDivergence ψ x (w k) - bregmanDivergence ψ x (w (k + 1))) +
        (η / 2) * qNorm (u k) ^ 2 := fun k hk ↦ by
    have hk_lt : k < K := Finset.mem_range.mp hk
    exact bregman_prox_ghost_step_le hd hψ hη (hw_mem k hk_lt.le)
      (hw_mem (k + 1) hk_lt) hx (hw_diff k hk_lt.le) (hw_diff (k + 1) hk_lt) (hw_min k hk_lt)
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele : ∑ k ∈ Finset.range K,
      (bregmanDivergence ψ x (w k) - bregmanDivergence ψ x (w (k + 1))) =
      bregmanDivergence ψ x (w 0) - bregmanDivergence ψ x (w K) :=
    Finset.sum_range_sub' (fun k ↦ bregmanDivergence ψ x (w k)) K
  have hnonneg_last : 0 ≤ bregmanDivergence ψ x (w K) := by
    have hq := hψ.bregmanDivergence_ge hd.neg_left hx (hw_mem K le_rfl) (hw_diff K le_rfl)
    have hnn : 0 ≤ (1 : ℝ) / 2 * pNorm (x - w K) ^ 2 := by
      have : 0 ≤ pNorm (x - w K) := hd.nonneg_left _
      positivity
    exact hnn.trans hq
  rw [htele, hw0] at hsum
  have hdrop : η⁻¹ * (bregmanDivergence ψ x x₀ - bregmanDivergence ψ x (w K)) ≤
      η⁻¹ * bregmanDivergence ψ x x₀ := by
    nlinarith [inv_pos.mpr hη]
  linarith

/-- **Deterministic `1`-based Bregman ghost-sequence telescoping bound** over `Finset.Icc 1 K`. -/
theorem sum_inner_Icc_le_bregmanDivergence_add_sum_dualNorm_sq
    {X : Set E} {pNorm qNorm ψ : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ : TauCeti.IsStronglyConvexWrt X pNorm 1 ψ)
    {η : ℝ} (hη : 0 < η) (u w : ℕ → E) (x₀ x : E) (K : ℕ)
    (hw1 : w 1 = x₀) (hx : x ∈ X)
    (hw_mem : ∀ k, 1 ≤ k → k ≤ K + 1 → w k ∈ X)
    (hw_diff : ∀ k, 1 ≤ k → k ≤ K + 1 → DifferentiableAt ℝ ψ (w k))
    (hw_min : ∀ k ∈ Finset.Icc 1 K,
      IsMinOn (bregmanProxObj ψ (innerSL ℝ (-η • u k)) 1 (w k)) X (w (k + 1))) :
    ∑ k ∈ Finset.Icc 1 K, ⟪u k, x⟫_ℝ ≤
      (∑ k ∈ Finset.Icc 1 K, ⟪u k, w k⟫_ℝ) +
        η⁻¹ * bregmanDivergence ψ x x₀ +
        (η / 2) * ∑ k ∈ Finset.Icc 1 K, qNorm (u k) ^ 2 := by
  have hshift := sum_inner_le_bregmanDivergence_add_sum_dualNorm_sq hd hψ hη
    (fun k ↦ u (k + 1)) (fun k ↦ w (k + 1)) x₀ x K hw1 hx
    (fun k hk ↦ hw_mem (k + 1) (by omega) (by omega))
    (fun k hk ↦ hw_diff (k + 1) (by omega) (by omega))
    (fun k hk ↦ hw_min (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hIcc_eq_range : ∀ (f : ℕ → ℝ),
      ∑ k ∈ Finset.Icc 1 K, f k = ∑ k ∈ Finset.range K, f (k + 1) := by
    intro f
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hIcc_eq_range (fun k ↦ ⟪u k, x⟫_ℝ), hIcc_eq_range (fun k ↦ ⟪u k, w k⟫_ℝ),
    hIcc_eq_range (fun k ↦ qNorm (u k) ^ 2)]
  exact hshift

end DeterministicBregmanGhost

section StochasticBregmanMartingale

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Stochastic Alacaoglu–Malitsky Bregman–martingale inner-product bound** (`0`-based horizon):
for a filtration `ℱ` with `[SigmaFiniteFiltration μ ℱ]`, a martingale-difference process `u`
with `MemLp (u k) 2 μ`, an `ℱ`-adapted ghost sequence `w` generated from `w 0 = x₀` by Bregman
mirror steps with respect to a `1`-strongly convex potential `ψ` (`TauCeti.IsDualNormPair`),
and any (possibly random) `x : Ω → E` taking values in `X`,
`∫ ω, (∑ k ∈ Finset.range K, ⟪u k ω, x ω⟫_ℝ) ∂μ ≤
  η⁻¹ * ∫ ω, bregmanDivergence ψ (x ω) x₀ ∂μ +`
` (η / 2) * ∑ k ∈ Finset.range K, ∫ ω, qNorm (u k ω) ^ 2 ∂μ`. -/
theorem integral_sum_inner_le_bregmanDivergence_add_sum_dualNorm_sq
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {X : Set E} {pNorm qNorm ψ : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ : TauCeti.IsStronglyConvexWrt X pNorm 1 ψ)
    {η : ℝ} (hη : 0 < η) (u w : ℕ → Ω → E) (x₀ : E) (x : Ω → E) (K : ℕ)
    (hu_md : MeasureTheory.IsMartingaleDifference u ℱ μ)
    (hu_L2 : ∀ k < K, MemLp (u k) 2 μ)
    (hw0 : ∀ ω, w 0 ω = x₀)
    (hw_meas : ∀ k < K, StronglyMeasurable[ℱ k] (w k))
    (hw_L2 : ∀ k < K, MemLp (w k) 2 μ)
    (hx : ∀ ω, x ω ∈ X)
    (hw_mem : ∀ k ≤ K, ∀ ω, w k ω ∈ X)
    (hw_diff : ∀ k ≤ K, ∀ ω, DifferentiableAt ℝ ψ (w k ω))
    (hw_min : ∀ k < K, ∀ ω,
      IsMinOn (bregmanProxObj ψ (innerSL ℝ (-η • u k ω)) 1 (w k ω)) X (w (k + 1) ω))
    (hint_ux : ∀ k < K, Integrable (fun ω ↦ ⟪u k ω, x ω⟫_ℝ) μ)
    (hint_D : Integrable (fun ω ↦ bregmanDivergence ψ (x ω) x₀) μ)
    (hint_q : ∀ k < K, Integrable (fun ω ↦ qNorm (u k ω) ^ 2) μ) :
    ∫ ω, (∑ k ∈ Finset.range K, ⟪u k ω, x ω⟫_ℝ) ∂μ ≤
      η⁻¹ * ∫ ω, bregmanDivergence ψ (x ω) x₀ ∂μ +
        (η / 2) * ∑ k ∈ Finset.range K, ∫ ω, qNorm (u k ω) ^ 2 ∂μ := by
  have hpw : ∀ ω, ∑ k ∈ Finset.range K, ⟪u k ω, x ω⟫_ℝ ≤
      (∑ k ∈ Finset.range K, ⟪u k ω, w k ω⟫_ℝ) +
        η⁻¹ * bregmanDivergence ψ (x ω) x₀ +
        (η / 2) * ∑ k ∈ Finset.range K, qNorm (u k ω) ^ 2 := fun ω ↦
    sum_inner_le_bregmanDivergence_add_sum_dualNorm_sq hd hψ hη
      (fun k ↦ u k ω) (fun k ↦ w k ω) x₀ (x ω) K (hw0 ω) (hx ω)
      (fun k hk ↦ hw_mem k hk ω) (fun k hk ↦ hw_diff k hk ω) (fun k hk ↦ hw_min k hk ω)
  have hint_lhs : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, ⟪u k ω, x ω⟫_ℝ) μ :=
    integrable_finsetSum _ fun k hk ↦ hint_ux k (Finset.mem_range.mp hk)
  have hint_uw : ∀ k ∈ Finset.range K, Integrable (fun ω ↦ ⟪u k ω, w k ω⟫_ℝ) μ :=
    fun k hk ↦ hu_md.integrable_inner_right (hu_L2 k (Finset.mem_range.mp hk))
      (hw_L2 k (Finset.mem_range.mp hk))
  have hint_rhs1 : Integrable (fun ω ↦ ∑ k ∈ Finset.range K, ⟪u k ω, w k ω⟫_ℝ) μ :=
    integrable_finsetSum _ hint_uw
  have hint_rhs2 : Integrable (fun ω ↦ η⁻¹ * bregmanDivergence ψ (x ω) x₀) μ :=
    hint_D.const_mul η⁻¹
  have hint_rhs3 : Integrable (fun ω ↦ (η / 2) * ∑ k ∈ Finset.range K, qNorm (u k ω) ^ 2) μ :=
    (integrable_finsetSum _ fun k hk ↦ hint_q k (Finset.mem_range.mp hk)).const_mul (η / 2)
  have hint_rhs : Integrable (fun ω ↦ (∑ k ∈ Finset.range K, ⟪u k ω, w k ω⟫_ℝ) +
      η⁻¹ * bregmanDivergence ψ (x ω) x₀ +
      (η / 2) * ∑ k ∈ Finset.range K, qNorm (u k ω) ^ 2) μ :=
    (hint_rhs1.add hint_rhs2).add hint_rhs3
  have hint_le := integral_mono hint_lhs hint_rhs hpw
  have hzero : ∫ ω, (∑ k ∈ Finset.range K, ⟪u k ω, w k ω⟫_ℝ) ∂μ = 0 := by
    rw [integral_finsetSum _ hint_uw]
    exact Finset.sum_eq_zero fun k hk ↦
      hu_md.integral_inner_right_eq_zero (hw_meas k (Finset.mem_range.mp hk))
        (hu_L2 k (Finset.mem_range.mp hk)) (hw_L2 k (Finset.mem_range.mp hk))
  have hsplit1 :
      ∫ ω, ((∑ k ∈ Finset.range K, ⟪u k ω, w k ω⟫_ℝ) +
          η⁻¹ * bregmanDivergence ψ (x ω) x₀) +
          (η / 2) * ∑ k ∈ Finset.range K, qNorm (u k ω) ^ 2 ∂μ =
        (∫ ω, (∑ k ∈ Finset.range K, ⟪u k ω, w k ω⟫_ℝ) +
          η⁻¹ * bregmanDivergence ψ (x ω) x₀ ∂μ) +
        ∫ ω, (η / 2) * ∑ k ∈ Finset.range K, qNorm (u k ω) ^ 2 ∂μ :=
    integral_add (hint_rhs1.add hint_rhs2) hint_rhs3
  have hsplit2 :
      ∫ ω, (∑ k ∈ Finset.range K, ⟪u k ω, w k ω⟫_ℝ) +
          η⁻¹ * bregmanDivergence ψ (x ω) x₀ ∂μ =
        (∫ ω, ∑ k ∈ Finset.range K, ⟪u k ω, w k ω⟫_ℝ ∂μ) +
        ∫ ω, η⁻¹ * bregmanDivergence ψ (x ω) x₀ ∂μ :=
    integral_add hint_rhs1 hint_rhs2
  rw [hsplit1, hsplit2, hzero, zero_add, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k hk ↦ hint_q k (Finset.mem_range.mp hk)] at hint_le
  exact hint_le

/-- **Stochastic `1`-based Bregman–martingale inner-product bound** over `k ∈ Finset.Icc 1 K`,
matching a filtration `ℱ` with `ℱ (k + 1)`-measurable, integrable `L^2`,
`ℱ k`-conditionally mean-zero increments `u k` and `ℱ k`-measurable ghost iterates `w k` starting
at `w 1 = x₀`. -/
theorem integral_sum_inner_Icc_le_bregmanDivergence_add_sum_dualNorm_sq
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {X : Set E} {pNorm qNorm ψ : E → ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ : TauCeti.IsStronglyConvexWrt X pNorm 1 ψ)
    {η : ℝ} (hη : 0 < η) (u w : ℕ → Ω → E) (x₀ : E) (x : Ω → E) (K : ℕ)
    (hu_meas : ∀ k ∈ Finset.Icc 1 K, StronglyMeasurable[ℱ (k + 1)] (u k))
    (hu_int : ∀ k ∈ Finset.Icc 1 K, Integrable (u k) μ)
    (hu_L2 : ∀ k ∈ Finset.Icc 1 K, MemLp (u k) 2 μ)
    (hu_cond : ∀ k ∈ Finset.Icc 1 K, μ[u k | ℱ k] =ᵐ[μ] 0)
    (hw1 : ∀ ω, w 1 ω = x₀)
    (hw_meas : ∀ k ∈ Finset.Icc 1 K, StronglyMeasurable[ℱ k] (w k))
    (hw_L2 : ∀ k ∈ Finset.Icc 1 K, MemLp (w k) 2 μ)
    (hx : ∀ ω, x ω ∈ X)
    (hw_mem : ∀ k, 1 ≤ k → k ≤ K + 1 → ∀ ω, w k ω ∈ X)
    (hw_diff : ∀ k, 1 ≤ k → k ≤ K + 1 → ∀ ω, DifferentiableAt ℝ ψ (w k ω))
    (hw_min : ∀ k ∈ Finset.Icc 1 K, ∀ ω,
      IsMinOn (bregmanProxObj ψ (innerSL ℝ (-η • u k ω)) 1 (w k ω)) X (w (k + 1) ω))
    (hint_ux : ∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦ ⟪u k ω, x ω⟫_ℝ) μ)
    (hint_D : Integrable (fun ω ↦ bregmanDivergence ψ (x ω) x₀) μ)
    (hint_q : ∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦ qNorm (u k ω) ^ 2) μ) :
    ∫ ω, (∑ k ∈ Finset.Icc 1 K, ⟪u k ω, x ω⟫_ℝ) ∂μ ≤
      η⁻¹ * ∫ ω, bregmanDivergence ψ (x ω) x₀ ∂μ +
        (η / 2) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, qNorm (u k ω) ^ 2 ∂μ := by
  have hpw : ∀ ω, ∑ k ∈ Finset.Icc 1 K, ⟪u k ω, x ω⟫_ℝ ≤
      (∑ k ∈ Finset.Icc 1 K, ⟪u k ω, w k ω⟫_ℝ) +
        η⁻¹ * bregmanDivergence ψ (x ω) x₀ +
        (η / 2) * ∑ k ∈ Finset.Icc 1 K, qNorm (u k ω) ^ 2 := fun ω ↦
    sum_inner_Icc_le_bregmanDivergence_add_sum_dualNorm_sq hd hψ hη
      (fun k ↦ u k ω) (fun k ↦ w k ω) x₀ (x ω) K (hw1 ω) (hx ω)
      (fun k hk1 hkK ↦ hw_mem k hk1 hkK ω) (fun k hk1 hkK ↦ hw_diff k hk1 hkK ω)
      (fun k hk ↦ hw_min k hk ω)
  let uTrunc : ℕ → Ω → E := fun k ω ↦ if k ∈ Finset.Icc 1 K then u k ω else 0
  have huTrunc_eq : ∀ {k}, k ∈ Finset.Icc 1 K → uTrunc k = u k := fun hk ↦
    funext fun ω ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
  have huTrunc_zero : ∀ {k}, k ∉ Finset.Icc 1 K → uTrunc k = 0 := fun hk ↦
    funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
  have hu_md : MeasureTheory.IsMartingaleDifference uTrunc ℱ μ := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k ∈ Finset.Icc 1 K
      · rw [huTrunc_eq hk]; exact hu_meas k hk
      · rw [huTrunc_zero hk]; exact stronglyMeasurable_const
    · by_cases hk : k ∈ Finset.Icc 1 K
      · rw [huTrunc_eq hk]; exact hu_int k hk
      · rw [huTrunc_zero hk]; exact integrable_zero Ω E μ
    · by_cases hk : k ∈ Finset.Icc 1 K
      · rw [huTrunc_eq hk]; exact hu_cond k hk
      · rw [huTrunc_zero hk, condExp_zero]
  have hint_uw : ∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦ ⟪u k ω, w k ω⟫_ℝ) μ := by
    intro k hk
    have hL2_tr : MemLp (uTrunc k) 2 μ := by rw [huTrunc_eq hk]; exact hu_L2 k hk
    have hi := hu_md.integrable_inner_right hL2_tr (hw_L2 k hk)
    simpa only [huTrunc_eq hk] using hi
  have hzero_term : ∀ k ∈ Finset.Icc 1 K, ∫ ω, ⟪u k ω, w k ω⟫_ℝ ∂μ = 0 := fun k hk ↦ by
    have hL2_tr : MemLp (uTrunc k) 2 μ := by rw [huTrunc_eq hk]; exact hu_L2 k hk
    have heq := hu_md.integral_inner_right_eq_zero (hw_meas k hk) hL2_tr (hw_L2 k hk)
    simpa only [huTrunc_eq hk] using heq
  have hint_lhs : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, ⟪u k ω, x ω⟫_ℝ) μ :=
    integrable_finsetSum _ hint_ux
  have hint_rhs1 : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, ⟪u k ω, w k ω⟫_ℝ) μ :=
    integrable_finsetSum _ hint_uw
  have hint_rhs2 : Integrable (fun ω ↦ η⁻¹ * bregmanDivergence ψ (x ω) x₀) μ :=
    hint_D.const_mul η⁻¹
  have hint_rhs3 : Integrable (fun ω ↦ (η / 2) * ∑ k ∈ Finset.Icc 1 K, qNorm (u k ω) ^ 2) μ :=
    (integrable_finsetSum _ hint_q).const_mul (η / 2)
  have hint_rhs : Integrable (fun ω ↦ (∑ k ∈ Finset.Icc 1 K, ⟪u k ω, w k ω⟫_ℝ) +
      η⁻¹ * bregmanDivergence ψ (x ω) x₀ +
      (η / 2) * ∑ k ∈ Finset.Icc 1 K, qNorm (u k ω) ^ 2) μ :=
    (hint_rhs1.add hint_rhs2).add hint_rhs3
  have hint_le := integral_mono hint_lhs hint_rhs hpw
  have hzero : ∫ ω, (∑ k ∈ Finset.Icc 1 K, ⟪u k ω, w k ω⟫_ℝ) ∂μ = 0 := by
    rw [integral_finsetSum _ hint_uw]
    exact Finset.sum_eq_zero hzero_term
  have hsplit1 :
      ∫ ω, ((∑ k ∈ Finset.Icc 1 K, ⟪u k ω, w k ω⟫_ℝ) +
          η⁻¹ * bregmanDivergence ψ (x ω) x₀) +
          (η / 2) * ∑ k ∈ Finset.Icc 1 K, qNorm (u k ω) ^ 2 ∂μ =
        (∫ ω, (∑ k ∈ Finset.Icc 1 K, ⟪u k ω, w k ω⟫_ℝ) +
          η⁻¹ * bregmanDivergence ψ (x ω) x₀ ∂μ) +
        ∫ ω, (η / 2) * ∑ k ∈ Finset.Icc 1 K, qNorm (u k ω) ^ 2 ∂μ :=
    integral_add (hint_rhs1.add hint_rhs2) hint_rhs3
  have hsplit2 :
      ∫ ω, (∑ k ∈ Finset.Icc 1 K, ⟪u k ω, w k ω⟫_ℝ) +
          η⁻¹ * bregmanDivergence ψ (x ω) x₀ ∂μ =
        (∫ ω, ∑ k ∈ Finset.Icc 1 K, ⟪u k ω, w k ω⟫_ℝ ∂μ) +
        ∫ ω, η⁻¹ * bregmanDivergence ψ (x ω) x₀ ∂μ :=
    integral_add hint_rhs1 hint_rhs2
  rw [hsplit1, hsplit2, hzero, zero_add, integral_const_mul, integral_const_mul,
    integral_finsetSum _ hint_q] at hint_le
  exact hint_le

end StochasticBregmanMartingale

section MirrorSeq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical Bregman mirror-descent ghost sequence built recursively via
`Optimization.bregmanProx`. -/
@[expose] noncomputable def bregmanMirrorSeq (X : Set E) (ψ : E → ℝ) (η : ℝ) (u : ℕ → E)
    (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => bregmanProx X ψ (innerSL ℝ (-η • u k)) 1 (bregmanMirrorSeq X ψ η u x₀ k)

/-- Definitional base equation `bregmanMirrorSeq X ψ η u x₀ 0 = x₀`. -/
@[simp, grind =]
theorem bregmanMirrorSeq_zero (X : Set E) (ψ : E → ℝ) (η : ℝ) (u : ℕ → E) (x₀ : E) :
    bregmanMirrorSeq X ψ η u x₀ 0 = x₀ :=
  rfl

/-- Definitional recurrence for `bregmanMirrorSeq` at `k + 1`. -/
@[simp, grind =]
theorem bregmanMirrorSeq_succ (X : Set E) (ψ : E → ℝ) (η : ℝ) (u : ℕ → E) (x₀ : E) (k : ℕ) :
    bregmanMirrorSeq X ψ η u x₀ (k + 1) =
      bregmanProx X ψ (innerSL ℝ (-η • u k)) 1 (bregmanMirrorSeq X ψ η u x₀ k) :=
  rfl

end MirrorSeq

section CompactExistence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuousOn_bregmanProx_core {X X₀ : Set E} {Φ : E → ℝ} {m α : ℝ}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hX₀_sub : X₀ ⊆ X)
    (hΦ_cont : ContinuousOn Φ X) (hΦ_sc : StrongConvexOn X m Φ) (hm : 0 < m) (hα : 0 < α)
    (hdiff : ∀ z ∈ X₀, DifferentiableAt ℝ Φ z)
    (hfderiv_cont : ContinuousOn (fderiv ℝ Φ) X₀)
    (hprox_mem : ∀ (v : StrongDual ℝ E) (y : E), y ∈ X₀ → bregmanProx X Φ v α y ∈ X₀) :
    ContinuousOn (fun p : StrongDual ℝ E × E ↦ bregmanProx X Φ p.1 α p.2) (univ ×ˢ X₀) := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let bound : StrongDual ℝ E × E → ℝ :=
    fun p ↦ (‖p.1 - p₀.1‖ + α * ‖fderiv ℝ Φ p.2 - fderiv ℝ Φ p₀.2‖) / (m * α)
  have h1 :
      Tendsto (fun p : StrongDual ℝ E × E ↦ ‖p.1 - p₀.1‖) (𝓝[univ ×ˢ X₀] p₀) (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact continuous_fst.continuousWithinAt
  have h2 :
      Tendsto (fun p : StrongDual ℝ E × E ↦ ‖fderiv ℝ Φ p.2 - fderiv ℝ Φ p₀.2‖)
        (𝓝[univ ×ˢ X₀] p₀) (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact (hfderiv_cont p₀.2 hp₀.2).comp continuous_snd.continuousWithinAt (fun _ hp ↦ hp.2)
  have hbound : Tendsto bound (𝓝[univ ×ˢ X₀] p₀) (𝓝 0) := by
    have hlim : Tendsto bound (𝓝[univ ×ˢ X₀] p₀) (𝓝 ((0 + α * 0) / (m * α))) :=
      (h1.add (tendsto_const_nhds.mul h2)).div_const (m * α)
    simpa only [mul_zero, add_zero, zero_div] using hlim
  refine squeeze_zero_norm' (Filter.eventually_iff_exists_mem.mpr ⟨univ ×ˢ X₀, self_mem_nhdsWithin,
    fun p hp ↦ ?_⟩) hbound
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hx₁₀ : bregmanProx X Φ p.1 α p.2 ∈ X₀ := hprox_mem p.1 p.2 hp.2
  have hx₂₀ : bregmanProx X Φ p₀.1 α p₀.2 ∈ X₀ := hprox_mem p₀.1 p₀.2 hp₀.2
  exact norm_sub_le_of_isMinOn_bregmanProxObj_two hΦ_sc hm hα
    (hX₀_sub hx₁₀) (hX₀_sub hx₂₀)
    (isMinOn_bregmanProx p.1 α p.2 hX_comp hX_ne hΦ_cont)
    (isMinOn_bregmanProx p₀.1 α p₀.2 hX_comp hX_ne hΦ_cont)
    (hdiff _ hx₁₀) (hdiff _ hx₂₀)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]

private lemma measurable_bregmanProx_comp_core {mSub : MeasurableSpace Ω}
    {X X₀ : Set E} {Φ : E → ℝ} {m α : ℝ}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hX₀_sub : X₀ ⊆ X)
    (hΦ_cont : ContinuousOn Φ X) (hΦ_sc : StrongConvexOn X m Φ) (hm : 0 < m) (hα : 0 < α)
    (hdiff : ∀ z ∈ X₀, DifferentiableAt ℝ Φ z)
    (hfderiv_cont : ContinuousOn (fderiv ℝ Φ) X₀)
    (hprox_mem : ∀ (v : StrongDual ℝ E) (y : E), y ∈ X₀ → bregmanProx X Φ v α y ∈ X₀)
    {v : Ω → StrongDual ℝ E} {y : Ω → E}
    (hv : Measurable[mSub] v) (hy_meas : Measurable[mSub] y) (hy : ∀ ω, y ω ∈ X₀) :
    Measurable[mSub] (fun ω ↦ bregmanProx X Φ (v ω) α (y ω)) := by
  have hcont_on := continuousOn_bregmanProx_core hX_comp hX_ne hX₀_sub hΦ_cont hΦ_sc hm hα
    hdiff hfderiv_cont hprox_mem
  have hcont_sub : Continuous (fun p : StrongDual ℝ E × X₀ ↦ bregmanProx X Φ p.1 α p.2.val) :=
    hcont_on.comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      (fun p ↦ ⟨mem_univ p.1, p.2.property⟩)
  have hpair : @Measurable Ω (StrongDual ℝ E × X₀) mSub inferInstance
      (fun ω : Ω ↦ (v ω, (⟨y ω, hy ω⟩ : X₀))) :=
    hv.prodMk hy_meas.subtype_mk
  exact hcont_sub.measurable.comp hpair

/-- On a nonempty compact convex subset `X` of a finite-dimensional real inner product space `E`,
if `ψ` is continuous and `1`-strongly convex on `X` with respect to `pNorm`, and `X₀ ⊆ X` is an
invariant `C^1` core (`x₀ ∈ X₀`, `bregmanProx X ψ v 1 y ∈ X₀` for `y ∈ X₀`), then
`bregmanMirrorSeq` generates an `ℱ`-adapted `L^2` Bregman mirror ghost sequence in `X₀`. -/
theorem exists_bregmanMirrorSeq_of_isCompact
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X X₀ : Set E} {pNorm qNorm ψ : E → ℝ} {η : ℝ}
    (hX_comp : IsCompact X) (hX₀_sub : X₀ ⊆ X)
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt X pNorm 1 ψ)
    (hψ_cont : ContinuousOn ψ X)
    (hψ_diff : ∀ z ∈ X₀, DifferentiableAt ℝ ψ z)
    (hfderiv_cont : ContinuousOn (fderiv ℝ ψ) X₀)
    (hprox_mem : ∀ (v : StrongDual ℝ E) (y : E), y ∈ X₀ → bregmanProx X ψ v 1 y ∈ X₀)
    (x₀ : E) (hx₀ : x₀ ∈ X₀) (u : ℕ → Ω → E)
    (hu_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (u k)) :
    let w : ℕ → Ω → E := fun k ω ↦ bregmanMirrorSeq X ψ η (fun i ↦ u i ω) x₀ k
    (∀ ω, w 0 ω = x₀) ∧
      (∀ k, StronglyMeasurable[ℱ k] (w k)) ∧
      (∀ k, MemLp (w k) 2 μ) ∧
      (∀ k ω, w k ω ∈ X₀) ∧
      (∀ k ω, DifferentiableAt ℝ ψ (w k ω)) ∧
      (∀ k ω, IsMinOn (bregmanProxObj ψ (innerSL ℝ (-η • u k ω)) 1 (w k ω)) X (w (k + 1) ω)) := by
  intro w
  have hX_ne : X.Nonempty := ⟨x₀, hX₀_sub hx₀⟩
  obtain ⟨m, hm, hψ_strong⟩ := strongConvexOn_of_isStronglyConvexWrt_isDualNormPair hd hψ_sc one_pos
  have hw_mem0 : ∀ k ω, w k ω ∈ X₀ := by
    intro k ω
    induction k with
    | zero => simpa [w] using hx₀
    | succ k ih => simpa [w, bregmanMirrorSeq_succ] using hprox_mem _ _ ih
  have hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k) := by
    intro k
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      have hu_m : Measurable[ℱ (k + 1)] (fun ω ↦ innerSL ℝ (-η • u k ω)) := by
        have hsmul : Measurable[ℱ (k + 1)] (fun ω ↦ (-η) • u k ω) :=
          (hu_meas k).measurable.const_smul (-η)
        exact ((innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous.measurable).comp hsmul
      have hw_m : Measurable[ℱ (k + 1)] (w k) := (ih.mono (ℱ.mono (Nat.le_succ k))).measurable
      have hcomp := measurable_bregmanProx_comp_core hX_comp hX_ne hX₀_sub hψ_cont hψ_strong
        hm one_pos hψ_diff hfderiv_cont hprox_mem hu_m hw_m (hw_mem0 k)
      exact hcomp.stronglyMeasurable
  have hbdd : ∃ R : ℝ, ∀ x ∈ X, ‖x‖ ≤ R := hX_comp.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := hbdd
  have hw_L2 : ∀ k, MemLp (w k) 2 μ := fun k ↦
    MemLp.of_bound ((hw_meas k).mono (ℱ.le k)).aestronglyMeasurable R
      (Eventually.of_forall fun ω ↦ hR (w k ω) (hX₀_sub (hw_mem0 k ω)))
  refine ⟨fun _ ↦ rfl, hw_meas, hw_L2, hw_mem0, fun k ω ↦ hψ_diff _ (hw_mem0 k ω),
    fun k ω ↦ ?_⟩
  simpa [w, bregmanMirrorSeq_succ] using isMinOn_bregmanProx _ 1 _ hX_comp hX_ne hψ_cont

/-- `C^1`-everywhere specialization of `exists_bregmanMirrorSeq_of_isCompact` when `ψ` is
Fréchet differentiable with continuous `fderiv` on all of `X`. -/
theorem exists_bregmanMirrorSeq_of_isCompact_c1
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : Set E} {pNorm qNorm ψ : E → ℝ} {η : ℝ}
    (hX_comp : IsCompact X)
    (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hψ_sc : TauCeti.IsStronglyConvexWrt X pNorm 1 ψ)
    (hψ_cont : ContinuousOn ψ X)
    (hψ_diff : ∀ z ∈ X, DifferentiableAt ℝ ψ z)
    (hfderiv_cont : ContinuousOn (fderiv ℝ ψ) X)
    (x₀ : E) (hx₀ : x₀ ∈ X) (u : ℕ → Ω → E)
    (hu_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (u k)) :
    let w : ℕ → Ω → E := fun k ω ↦ bregmanMirrorSeq X ψ η (fun i ↦ u i ω) x₀ k
    (∀ ω, w 0 ω = x₀) ∧
      (∀ k, StronglyMeasurable[ℱ k] (w k)) ∧
      (∀ k, MemLp (w k) 2 μ) ∧
      (∀ k ω, w k ω ∈ X) ∧
      (∀ k ω, DifferentiableAt ℝ ψ (w k ω)) ∧
      (∀ k ω, IsMinOn (bregmanProxObj ψ (innerSL ℝ (-η • u k ω)) 1 (w k ω)) X (w (k + 1) ω)) :=
  exists_bregmanMirrorSeq_of_isCompact hX_comp Subset.rfl hd hψ_sc hψ_cont hψ_diff hfderiv_cont
    (fun v y _ ↦ bregmanProx_mem v 1 y hX_comp ⟨x₀, hx₀⟩ hψ_cont) x₀ hx₀ u hu_meas

end CompactExistence

section Witnesses

private noncomputable def weightedL2 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (a * x 0 ^ 2 + b * x 1 ^ 2)

private lemma weightedL2_pair_helper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    TauCeti.IsDualNormPair (weightedL2 a b) (weightedL2 a⁻¹ b⁻¹) := by
  have hp0 : ∀ x, 0 ≤ weightedL2 a b x := fun _ ↦ Real.sqrt_nonneg _
  have hq0 : ∀ v, 0 ≤ weightedL2 a⁻¹ b⁻¹ v := fun _ ↦ Real.sqrt_nonneg _
  have hsmul : ∀ (a' b' : ℝ) (ha' : 0 < a') (hb' : 0 < b') (c : ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      weightedL2 a' b' (c • x) = |c| * weightedL2 a' b' x := by
    intro a' b' ha' hb' c x
    simp only [weightedL2, PiLp.smul_apply, smul_eq_mul]
    rw [show a' * (c * x 0) ^ 2 + b' * (c * x 1) ^ 2 = c ^ 2 * (a' * x 0 ^ 2 + b' * x 1 ^ 2)
      by ring, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hholder : ∀ x v : EuclideanSpace ℝ (Fin 2),
      ⟪x, v⟫_ℝ ≤ weightedL2 a b x * weightedL2 a⁻¹ b⁻¹ v := by
    intro x v
    have hinner : ⟪x, v⟫_ℝ = x 0 * v 0 + x 1 * v 1 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hinner, weightedL2, weightedL2, ← Real.sqrt_mul (by positivity)]
    have hcs : x 0 * v 0 + x 1 * v 1 ≤
        Real.sqrt ((a * x 0 ^ 2 + b * x 1 ^ 2) * (a⁻¹ * v 0 ^ 2 + b⁻¹ * v 1 ^ 2)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff : (a * x 0 ^ 2 + b * x 1 ^ 2) * (a⁻¹ * v 0 ^ 2 + b⁻¹ * v 1 ^ 2) -
          (x 0 * v 0 + x 1 * v 1) ^ 2 =
          (Real.sqrt (a * b⁻¹) * (x 0 * v 1) - Real.sqrt (a⁻¹ * b) * (x 1 * v 0)) ^ 2 := by
        have h1 : Real.sqrt (a * b⁻¹) ^ 2 = a * b⁻¹ := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (a⁻¹ * b) ^ 2 = a⁻¹ * b := Real.sq_sqrt (by positivity)
        have h12 : Real.sqrt (a * b⁻¹) * Real.sqrt (a⁻¹ * b) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : (a * b⁻¹) * (a⁻¹ * b) = 1 := by field_simp [ha.ne', hb.ne']
          rw [this, Real.sqrt_one]
        calc
          (a * x 0 ^ 2 + b * x 1 ^ 2) * (a⁻¹ * v 0 ^ 2 + b⁻¹ * v 1 ^ 2) -
              (x 0 * v 0 + x 1 * v 1) ^ 2 =
              (a * b⁻¹) * (x 0 * v 1) ^ 2 - 2 * 1 * (x 0 * v 1) * (x 1 * v 0) +
                (a⁻¹ * b) * (x 1 * v 0) ^ 2 := by
            field_simp [ha.ne', hb.ne']; ring
          _ = Real.sqrt (a * b⁻¹) ^ 2 * (x 0 * v 1) ^ 2 -
              2 * (Real.sqrt (a * b⁻¹) * Real.sqrt (a⁻¹ * b)) * (x 0 * v 1) * (x 1 * v 0) +
              Real.sqrt (a⁻¹ * b) ^ 2 * (x 1 * v 0) ^ 2 := by
            rw [h1, h2, h12]
          _ = (Real.sqrt (a * b⁻¹) * (x 0 * v 1) - Real.sqrt (a⁻¹ * b) * (x 1 * v 0)) ^ 2 := by
            ring
      linarith [sq_nonneg
        (Real.sqrt (a * b⁻¹) * (x 0 * v 1) - Real.sqrt (a⁻¹ * b) * (x 1 * v 0))]
    exact hcs
  have hatt : ∀ (a' b' : ℝ) (ha' : 0 < a') (hb' : 0 < b')
      (x : EuclideanSpace ℝ (Fin 2)),
      ∃ v : EuclideanSpace ℝ (Fin 2),
        weightedL2 a'⁻¹ b'⁻¹ v ≤ 1 ∧ ⟪x, v⟫_ℝ = weightedL2 a' b' x := by
    intro a' b' ha' hb' x
    by_cases hp : weightedL2 a' b' x = 0
    · exact ⟨0, by simp [weightedL2], by simp [hp]⟩
    · have hp_pos : 0 < weightedL2 a' b' x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hp)
      let s := weightedL2 a' b' x
      let v : EuclideanSpace ℝ (Fin 2) := !₂[(a' * x 0) / s, (b' * x 1) / s]
      refine ⟨v, ?_, ?_⟩
      · have hnorm_sq : a'⁻¹ * v 0 ^ 2 + b'⁻¹ * v 1 ^ 2 = 1 := by
          have hs_sq : s ^ 2 = a' * x 0 ^ 2 + b' * x 1 ^ 2 :=
            Real.sq_sqrt (by positivity)
          simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          calc
            a'⁻¹ * (a' * x 0 / s) ^ 2 + b'⁻¹ * (b' * x 1 / s) ^ 2 =
                (a' * x 0 ^ 2 + b' * x 1 ^ 2) / s ^ 2 := by
              field_simp [ha'.ne', hb'.ne', hp_pos.ne']
            _ = s ^ 2 / s ^ 2 := by rw [← hs_sq]
            _ = 1 := div_self (pow_ne_zero 2 hp_pos.ne')
        simp [weightedL2, hnorm_sq]
      · have hs_sq : s ^ 2 = a' * x 0 ^ 2 + b' * x 1 ^ 2 := Real.sq_sqrt (by positivity)
        have hinner : ⟪x, v⟫_ℝ = x 0 * v 0 + x 1 * v 1 := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
        rw [hinner]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc
          x 0 * (a' * x 0 / s) + x 1 * (b' * x 1 / s) =
              (a' * x 0 ^ 2 + b' * x 1 ^ 2) / s := by ring
          _ = s ^ 2 / s := by rw [← hs_sq]
          _ = s := by field_simp [hp_pos.ne']
  refine TauCeti.IsDualNormPair.of_exists_dual_eq hp0 hq0 (hsmul a b ha hb)
    (hsmul a⁻¹ b⁻¹ (inv_pos.mpr ha) (inv_pos.mpr hb)) hholder
    (hatt a b ha hb) fun v ↦ ?_
  obtain ⟨x, hx, heq⟩ := hatt a⁻¹ b⁻¹ (inv_pos.mpr ha) (inv_pos.mpr hb) v
  have h1 : ∀ z, weightedL2 a⁻¹⁻¹ b⁻¹⁻¹ z = weightedL2 a b z := fun z ↦ by
    simp [weightedL2, inv_inv]
  exact ⟨x, by simpa only [h1] using hx, by rwa [real_inner_comm]⟩

private noncomputable def witnessPNorm : EuclideanSpace ℝ (Fin 2) → ℝ :=
  weightedL2 (1 / 10) (9 / 10)

private noncomputable def witnessQNorm : EuclideanSpace ℝ (Fin 2) → ℝ :=
  weightedL2 (1 / 10)⁻¹ (9 / 10)⁻¹

private noncomputable def witnessPsi (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((1 / 10) * z 0 ^ 2 + (9 / 10) * z 1 ^ 2)

private noncomputable def witnessLin :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun z ↦ !₂[Real.sqrt (1 / 10) * z 0, Real.sqrt (9 / 10) * z 1]
    map_add' := fun u v ↦ by
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := fun c v ↦ by
      ext i
      fin_cases i <;> simp <;> ring }

private def witnessE0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

private def witnessU (_ : ℕ) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then witnessE0 else -witnessE0

private def witnessX (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (10 : ℝ) • witnessU 0 b

private lemma weightedL2_witness_spec :
    TauCeti.IsDualNormPair witnessPNorm witnessQNorm ∧
      TauCeti.IsStronglyConvexWrt Set.univ witnessPNorm 1 witnessPsi ∧
      (∀ b : Bool, bregmanDivergence witnessPsi (witnessX b) 0 = 5) ∧
      (∀ b : Bool, witnessQNorm (witnessU 0 b) ^ 2 = 10) ∧
      (∀ b : Bool, ‖witnessU 0 b‖ ^ 2 = 1) ∧
      ((1 / 2 : ℝ) • witnessU 0 true + (1 / 2 : ℝ) • witnessU 0 false = 0) ∧
      ((1 / 2 : ℝ) * ⟪witnessU 0 true, witnessX true⟫_ℝ +
          (1 / 2 : ℝ) * ⟪witnessU 0 false, witnessX false⟫_ℝ =
        ((1 / 2 : ℝ) * bregmanDivergence witnessPsi (witnessX true) 0 +
          (1 / 2 : ℝ) * bregmanDivergence witnessPsi (witnessX false) 0) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * witnessQNorm (witnessU 0 true) ^ 2 +
            (1 / 2 : ℝ) * witnessQNorm (witnessU 0 false) ^ 2)) := by
  have hd : TauCeti.IsDualNormPair witnessPNorm witnessQNorm :=
    weightedL2_pair_helper (1 / 10) (9 / 10) (by norm_num) (by norm_num)
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    witnessLin.toContinuousLinearMap
  have hT_norm : ∀ z : EuclideanSpace ℝ (Fin 2), ‖T z‖ = witnessPNorm z := by
    intro z
    rw [EuclideanSpace.norm_eq]
    have h0 : (T z) 0 = Real.sqrt (1 / 10) * z 0 := by
      simp [T, witnessLin, LinearMap.coe_toContinuousLinearMap']
    have h1 : (T z) 1 = Real.sqrt (9 / 10) * z 1 := by
      simp [T, witnessLin, LinearMap.coe_toContinuousLinearMap']
    rw [Fin.sum_univ_two, h0, h1]
    simp only [witnessPNorm, weightedL2, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  have hψ_eq : ∀ z, witnessPsi z = (1 / 2 : ℝ) * ‖T z‖ ^ 2 := fun z ↦ by
    rw [hT_norm]
    have hnn : 0 ≤ (1 / 10 : ℝ) * z 0 ^ 2 + (9 / 10) * z 1 ^ 2 := by positivity
    rw [witnessPsi, witnessPNorm, weightedL2, Real.sq_sqrt hnn]
  have hψ_sc : TauCeti.IsStronglyConvexWrt Set.univ witnessPNorm 1 witnessPsi := by
    have hhalf :=
      TauCeti.isStronglyConvexWrt_norm_iff.mpr
        (strongConvexOn_half_norm_sq (H := EuclideanSpace ℝ (Fin 2)) convex_univ)
    have hcomp := hhalf.comp_linearMap witnessLin
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h2 := hcomp.2 (mem_univ x) (mem_univ y) ha hb hab
    have hlin_norm : ∀ z : EuclideanSpace ℝ (Fin 2), ‖witnessLin z‖ = witnessPNorm z := by
      intro z
      simpa only [T, LinearMap.coe_toContinuousLinearMap'] using hT_norm z
    have hlin_psi : ∀ z : EuclideanSpace ℝ (Fin 2),
        (1 / 2 : ℝ) * ‖witnessLin z‖ ^ 2 = witnessPsi z := fun z ↦ by
      simpa only [T, LinearMap.coe_toContinuousLinearMap'] using (hψ_eq z).symm
    dsimp only at h2
    rw [hlin_psi (a • x + b • y), hlin_psi x, hlin_psi y, hlin_norm (x - y)] at h2
    exact h2
  have hdiff0 : HasFDerivAt witnessPsi (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    have hT0 : T 0 = 0 := map_zero T
    have heq_f : witnessPsi = fun z ↦ (1 / 2 : ℝ) * ‖T z‖ ^ 2 := funext hψ_eq
    have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) = (innerSL ℝ (T 0)).comp T := by
      ext v
      simp [hT0]
    rw [heq_f, h0]
    exact (hasFDerivAt_half_norm_sq (T 0)).comp 0 T.hasFDerivAt
  have hD : ∀ b : Bool, bregmanDivergence witnessPsi (witnessX b) 0 = 5 := fun b ↦ by
    rw [hdiff0.bregmanDivergence_eq]
    cases b <;>
      · simp [witnessPsi, witnessU, witnessX, witnessE0,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
  have hq : ∀ b : Bool, witnessQNorm (witnessU 0 b) ^ 2 = 10 := fun b ↦ by
    cases b <;>
      simp [witnessQNorm, weightedL2, witnessU, witnessE0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hnorm : ∀ b : Bool, ‖witnessU 0 b‖ ^ 2 = 1 := fun b ↦ by
    cases b <;>
      · simp [witnessU, witnessE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpos : ⟪witnessU 0 true, witnessX true⟫_ℝ = 10 := by
    simp [witnessU, witnessX, witnessE0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hneg : ⟪witnessU 0 false, witnessX false⟫_ℝ = 10 := by
    simp [witnessU, witnessX, witnessE0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  refine ⟨hd, hψ_sc, hD, hq, hnorm, ?_, ?_⟩
  · ext i
    simp [witnessU, witnessE0, smul_neg]
  · rw [hpos, hneg, hD true, hD false, hq true, hq false]
    norm_num

/-- **Nontrivial non-Euclidean Bregman–martingale witness**: on `EuclideanSpace ℝ (Fin 2)`
equipped with the weighted `ℓ_2` norm `pNorm x = √((1 / 10) x₀² + (9 / 10) x₁²)`, dual norm
`qNorm`, and potential `ψ x = (1 / 2) * pNorm x ^ 2`, there exists a mean-zero `1`-step
uniform-Bool martingale difference `u` and adaptive point `x` attaining equality
`10 = 5 + (1 / 2) * 10` in the dual-norm Bregman–martingale bound while strictly violating the
ambient Euclidean-norm RHS `5.5 < 10`. -/
theorem exists_nonEuclidean_bregman_martingale_witness :
    ∃ (pNorm qNorm ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (x : Bool → EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsDualNormPair pNorm qNorm ∧
      TauCeti.IsStronglyConvexWrt Set.univ pNorm 1 ψ ∧
      ((1 / 2 : ℝ) • u 0 true + (1 / 2 : ℝ) • u 0 false = 0) ∧
      (∀ b : Bool, bregmanDivergence ψ (x b) 0 = 5) ∧
      (∀ b : Bool, qNorm (u 0 b) ^ 2 = 10) ∧
      ((1 / 2 : ℝ) * ⟪u 0 true, x true⟫_ℝ + (1 / 2 : ℝ) * ⟪u 0 false, x false⟫_ℝ =
        ((1 / 2 : ℝ) * bregmanDivergence ψ (x true) 0 +
          (1 / 2 : ℝ) * bregmanDivergence ψ (x false) 0) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * qNorm (u 0 true) ^ 2 +
            (1 / 2 : ℝ) * qNorm (u 0 false) ^ 2)) ∧
      ((1 / 2 : ℝ) * ⟪u 0 true, x true⟫_ℝ + (1 / 2 : ℝ) * ⟪u 0 false, x false⟫_ℝ >
        ((1 / 2 : ℝ) * bregmanDivergence ψ (x true) 0 +
          (1 / 2 : ℝ) * bregmanDivergence ψ (x false) 0) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖u 0 true‖ ^ 2 +
            (1 / 2 : ℝ) * ‖u 0 false‖ ^ 2)) := by
  obtain ⟨hd, hψ_sc, hD, hq, hnorm, hmean, heq⟩ := weightedL2_witness_spec
  refine ⟨witnessPNorm, witnessQNorm, witnessPsi, witnessU, witnessX,
    hd, hψ_sc, hmean, hD, hq, heq, ?_⟩
  rw [hD true, hD false, hq true, hq false] at heq
  rw [hD true, hD false, hnorm true, hnorm false]
  linarith

/-- **Sharpness counterexample against replacing the dual norm with the ambient Euclidean norm**:
for the weighted `ℓ_2` potential `ψ(z) = (1 / 2) * ((1 / 10) z₀² + (9 / 10) z₁²)` on `ℝ²`
(`1`-strongly convex wrt `pNorm`), the uniform-Bool increment `u₁ = ±(1, 0)` and adaptive choice
`x = 10 • u₁` satisfy `E[⟪u₁, x⟫] = 10 > 5.5 = E[D_ψ(x, 0)] + (1 / 2) * E[‖u₁‖₂²]`. -/
theorem exists_bregman_martingale_euclidean_norm_counterexample :
    ∃ (pNorm qNorm ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (x : Bool → EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsDualNormPair pNorm qNorm ∧
      TauCeti.IsStronglyConvexWrt Set.univ pNorm 1 ψ ∧
      ((1 / 2 : ℝ) • u 0 true + (1 / 2 : ℝ) • u 0 false = 0) ∧
      ((1 / 2 : ℝ) * ⟪u 0 true, x true⟫_ℝ + (1 / 2 : ℝ) * ⟪u 0 false, x false⟫_ℝ >
        ((1 / 2 : ℝ) * bregmanDivergence ψ (x true) 0 +
          (1 / 2 : ℝ) * bregmanDivergence ψ (x false) 0) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖u 0 true‖ ^ 2 +
            (1 / 2 : ℝ) * ‖u 0 false‖ ^ 2)) := by
  obtain ⟨hd, hψ_sc, hD, hq, hnorm, hmean, heq⟩ := weightedL2_witness_spec
  refine ⟨witnessPNorm, witnessQNorm, witnessPsi, witnessU, witnessX, hd, hψ_sc, hmean, ?_⟩
  rw [hD true, hD false, hq true, hq false] at heq
  rw [hD true, hD false, hnorm true, hnorm false]
  linarith

end Witnesses

end Optimization
