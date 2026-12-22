module

public import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.OperatorTheory.SelfCommutatorTrace
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Voiculescu's Disk-Packing Self-Commutator Bound for Hyponormal Operators

Resolvent norm estimates outside spectral-complement disks and Voiculescu's direct-sum /
Krylov-subspace self-commutator estimate for hyponormal operators on complex Hilbert spaces.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.ContinuousLinearMap.isUnit_sub_and_norm_inv_lt_of_disjoint_spectrum`: for a hyponormal
  operator `T` and a closed disk `Metric.closedBall z r` (`0 < r`) disjoint from `spectrum ℂ T`,
  `T - z • 1` is invertible with `r * ‖(T - z • 1)⁻¹‖ < 1`.
* `PaperLib.ContinuousLinearMap.IsHyponormal.re_inner_selfCommutator_add_sum_sq_le`: for a
  hyponormal operator `T` with `‖T‖ ≤ R` (`0 < R`), a unit vector `e`, and pairwise disjoint closed
  disks `Metric.closedBall (z j) (r j) ⊆ Metric.ball 0 R \ spectrum ℂ T` (`0 < r j`),
  `RCLike.re ⟪(T.adjoint * T - T * T.adjoint) e, e⟫_ℂ + ∑ j, r j ^ 2 ≤ R ^ 2`.
* `PaperLib.ContinuousLinearMap.unilateralShift_voiculescu_packing_example`: non-vacuity witness on
  `lp.unilateralShift` with a non-empty disk packing (`m = 1`).

## References

* C. R. Putnam, *An inequality for the area of hyponormal spectra*, Math. Z. **116** (1970),
  323–330.
* D. Voiculescu, *A Hilbert space proof of Putnam's inequality*, in *Operator Algebras and
  Operator Theory*, Pitman Res. Notes Math. Ser. **271** (1992), 205–207.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section DiskGeometry

private lemma norm_add_radius_lt_of_closedBall_subset_ball {z : ℂ} {r R : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall z r ⊆ Metric.ball (0 : ℂ) R) : ‖z‖ + r < R := by
  by_cases hz : z = 0
  · subst hz
    have hball := hsub (show (r : ℂ) ∈ Metric.closedBall (0 : ℂ) r by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le])
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le] at hball
    simpa using hball
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let w : ℂ := ((1 + r / ‖z‖ : ℝ) : ℂ) * z
    have hw_mem : w ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : w - z = ((r / ‖z‖ : ℝ) : ℂ) * z := by dsimp [w]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr.le hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne']
    have hw_ball := hsub hw_mem
    rw [Metric.mem_ball, dist_zero_right] at hw_ball
    have hw_norm : ‖w‖ = ‖z‖ + r := by
      dsimp [w]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + r / ‖z‖),
        add_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
    linarith

private lemma radius_add_lt_norm_sub_of_disjoint_closedBall {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂)) :
    r₁ + r₂ < ‖z₁ - z₂‖ := by
  by_contra hle
  push Not at hle
  have hpos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hsumC : ((r₂ / (r₁ + r₂) : ℝ) : ℂ) + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (show (r₂ / (r₁ + r₂) : ℝ) + r₁ / (r₁ + r₂) = 1 by
      rw [← add_div, add_comm, div_self hpos.ne'])
  let w : ℂ := ((r₂ / (r₁ + r₂) : ℝ) : ℂ) * z₁ + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * z₂
  have hw₁ : w ∈ Metric.closedBall z₁ r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : w - z₁ = ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * (z₂ - z₁) := by
      calc w - z₁ = w - (((r₂ / (r₁ + r₂) : ℝ) : ℂ) + ((r₁ / (r₁ + r₂) : ℝ) : ℂ)) * z₁ := by
            rw [hsumC, one_mul]
        _ = ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * (z₂ - z₁) := by dsimp [w]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr₁.le hpos.le),
      norm_sub_rev]
    calc (r₁ / (r₁ + r₂)) * ‖z₁ - z₂‖ ≤ (r₁ / (r₁ + r₂)) * (r₁ + r₂) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hr₁.le hpos.le)
      _ = r₁ := div_mul_cancel₀ _ hpos.ne'
  have hw₂ : w ∈ Metric.closedBall z₂ r₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : w - z₂ = ((r₂ / (r₁ + r₂) : ℝ) : ℂ) * (z₁ - z₂) := by
      calc w - z₂ = w - (((r₂ / (r₁ + r₂) : ℝ) : ℂ) + ((r₁ / (r₁ + r₂) : ℝ) : ℂ)) * z₂ := by
            rw [hsumC, one_mul]
        _ = ((r₂ / (r₁ + r₂) : ℝ) : ℂ) * (z₁ - z₂) := by dsimp [w]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr₂.le hpos.le)]
    calc (r₂ / (r₁ + r₂)) * ‖z₁ - z₂‖ ≤ (r₂ / (r₁ + r₂)) * (r₁ + r₂) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hr₂.le hpos.le)
      _ = r₂ := div_mul_cancel₀ _ hpos.ne'
  exact Set.disjoint_left.mp hdisj hw₁ hw₂

end DiskGeometry

section ResolventBounds

private lemma norm_one_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
  norm_id_le

private lemma norm_inv_one_sub_le {A : Type*} [NormedRing A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1) {a : A} (ha : ‖a‖ < 1) :
    ‖(↑(isUnit_one_sub_of_norm_lt_one ha).unit⁻¹ : A)‖ ≤ (1 - ‖a‖)⁻¹ := by
  let u : Aˣ := (isUnit_one_sub_of_norm_lt_one ha).unit
  have hu_eq : (u : A) = 1 - a := (isUnit_one_sub_of_norm_lt_one ha).unit_spec
  let S : ℕ → A := fun n ↦ ∑ k ∈ Finset.range n, a ^ k
  have hS_id : ∀ n, (1 - a) * S n = 1 - a ^ n := fun n ↦ by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      simp only [S, Finset.sum_range_succ, mul_add]
      rw [ih]; simp [sub_mul, pow_succ']
  have hS_eq : ∀ n, S n = (↑u⁻¹ : A) - (↑u⁻¹ : A) * a ^ n := fun n ↦ by
    have hmul := congrArg ((↑u⁻¹ : A) * ·) (hS_id n)
    rw [← hu_eq, ← mul_assoc, Units.inv_mul, one_mul, mul_sub, mul_one] at hmul
    exact hmul
  have hS_tendsto : Tendsto S atTop (𝓝 (↑u⁻¹ : A)) := by
    have h1' : Tendsto (fun n : ℕ ↦ (↑u⁻¹ : A) - (↑u⁻¹ : A) * a ^ n) atTop
        (𝓝 ((↑u⁻¹ : A) - (↑u⁻¹ : A) * 0)) :=
      (tendsto_const_nhds (x := (↑u⁻¹ : A))).sub
        ((tendsto_const_nhds (x := (↑u⁻¹ : A))).mul
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha))
    simp only [mul_zero, sub_zero] at h1'
    exact h1'.congr fun n ↦ (hS_eq n).symm
  have hnorm_S_le : ∀ n, ‖S n‖ ≤ ∑ k ∈ Finset.range n, ‖a‖ ^ k := fun n ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      cases k with
      | zero => simpa using h1
      | succ k => exact norm_pow_le' a (Nat.succ_pos k))
  have hgeom : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ‖a‖ ^ k) atTop (𝓝 (1 - ‖a‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg a) ha).tendsto_sum_nat
  exact le_of_tendsto_of_tendsto hS_tendsto.norm hgeom (Eventually.of_forall hnorm_S_le)

private noncomputable abbrev Ell2 := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def e0Ell2 : Ell2 := lp.single 2 0 (1 : ℂ)

private lemma norm_e0Ell2 : ‖e0Ell2‖ = 1 := by simp [e0Ell2, lp.norm_single]

private lemma norm_unilateralShift_apply (x : Ell2) : ‖lp.unilateralShift x‖ = ‖x‖ := by
  have hsq : ‖lp.unilateralShift x‖ ^ 2 = ‖x‖ ^ 2 := by
    apply RCLike.ofReal_injective (K := ℂ)
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K, ← adjoint_inner_left,
      show lp.unilateralShift.adjoint (lp.unilateralShift x) =
        (lp.unilateralShift.adjoint * lp.unilateralShift) x from rfl,
      lp.adjoint_unilateralShift, lp.unilateralLeftShift_mul_unilateralShift]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_unilateralShift_le_one : ‖lp.unilateralShift‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by rw [norm_unilateralShift_apply, one_mul]

private lemma norm_unilateralShift_pow_apply (N : ℕ) (x : Ell2) :
    ‖(lp.unilateralShift ^ N) x‖ = ‖x‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ']
    change ‖lp.unilateralShift ((lp.unilateralShift ^ N) x)‖ = ‖x‖
    rw [norm_unilateralShift_apply, ih]

private lemma isHyponormal_lp_unilateralShift : lp.unilateralShift.IsHyponormal := by
  rw [isHyponormal_iff, ContinuousLinearMap.le_def, isPositive_iff']
  have hcomm : lp.unilateralShift.adjoint * lp.unilateralShift -
      lp.unilateralShift * lp.unilateralShift.adjoint = lp.zeroCoordProj := by
    rw [lp.adjoint_unilateralShift, lp.unilateralLeftShift_mul_unilateralShift,
      lp.one_sub_unilateralShift_mul_unilateralLeftShift]
  rw [hcomm]
  refine ⟨lp.isStarProjection_zeroCoordProj.isSelfAdjoint, fun x ↦ ?_⟩
  have hinner : ⟪lp.zeroCoordProj x, x⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    have hid : lp.zeroCoordProj * lp.zeroCoordProj = lp.zeroCoordProj :=
      lp.isStarProjection_zeroCoordProj.isIdempotentElem
    have hadj : lp.zeroCoordProj.adjoint = lp.zeroCoordProj :=
      lp.isStarProjection_zeroCoordProj.isSelfAdjoint.adjoint_eq
    calc ⟪lp.zeroCoordProj x, x⟫_ℂ = ⟪lp.zeroCoordProj (lp.zeroCoordProj x), x⟫_ℂ := by
          rw [show lp.zeroCoordProj (lp.zeroCoordProj x) =
            (lp.zeroCoordProj * lp.zeroCoordProj) x from rfl, hid]
      _ = ⟪lp.zeroCoordProj x, lp.zeroCoordProj x⟫_ℂ := by
          nth_rw 1 [← hadj]; rw [adjoint_inner_left]
      _ = ((‖lp.zeroCoordProj x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; exact inner_self_eq_norm_sq_to_K _
      _ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          have hz : lp.zeroCoordProj x = lp.single 2 0 (x 0) := by
            ext n; simp [lp.zeroCoordProj_apply, Pi.single_apply]
          rw [hz, lp.norm_single (by norm_num)]
  rw [hinner]
  exact_mod_cast sq_nonneg ‖x 0‖

private noncomputable def scaledShift (z : ℂ) (r : ℝ) : Ell2 →L[ℂ] Ell2 :=
  z • (1 : Ell2 →L[ℂ] Ell2) + (r : ℂ) • lp.unilateralShift

private lemma norm_scaledShift_le (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖scaledShift z r‖ ≤ ‖z‖ + r := by
  calc ‖scaledShift z r‖
      ≤ ‖z • (1 : Ell2 →L[ℂ] Ell2)‖ + ‖(r : ℂ) • lp.unilateralShift‖ := norm_add_le _ _
    _ = ‖z‖ * ‖(1 : Ell2 →L[ℂ] Ell2)‖ + ‖(r : ℂ)‖ * ‖lp.unilateralShift‖ := by
        rw [norm_smul, norm_smul]
    _ ≤ ‖z‖ * 1 + r * 1 := by
        gcongr
        · exact norm_one_clm_le
        · rw [Complex.norm_real, Real.norm_of_nonneg hr]
        · exact norm_unilateralShift_le_one
    _ = ‖z‖ + r := by ring

private lemma isHyponormal_scaledShift (z : ℂ) (r : ℝ) : (scaledShift z r).IsHyponormal := by
  have hmul : ((r : ℂ) • lp.unilateralShift).IsHyponormal := by
    rw [isHyponormal_iff_norm_adjoint_le]
    intro x
    rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      smul_apply, smul_apply, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((isHyponormal_iff_norm_adjoint_le lp.unilateralShift).mp isHyponormal_lp_unilateralShift x)
      (norm_nonneg _)
  have heq : scaledShift z r = (r : ℂ) • lp.unilateralShift + z • (1 : Ell2 →L[ℂ] Ell2) := by
    dsimp [scaledShift]; abel
  rw [heq]
  exact (isHyponormal_add_smul_iff _ z).mpr hmul

private lemma selfCommutator_scaledShift (z : ℂ) (r : ℝ) :
    (scaledShift z r).adjoint * scaledShift z r - scaledShift z r * (scaledShift z r).adjoint =
      ((r ^ 2 : ℝ) : ℂ) • lp.zeroCoordProj := by
  let c : ℂ := r
  have hc : star c = c := Complex.conj_ofReal r
  have hdef : scaledShift z r = z • (1 : Ell2 →L[ℂ] Ell2) + c • lp.unilateralShift := rfl
  have hadj : (scaledShift z r).adjoint =
      star z • (1 : Ell2 →L[ℂ] Ell2) + c • lp.unilateralShift.adjoint := by
    rw [hdef, map_add, ContinuousLinearMap.adjoint.map_smulₛₗ,
      ContinuousLinearMap.adjoint.map_smulₛₗ, starRingEnd_apply, starRingEnd_apply,
      hc, show (1 : Ell2 →L[ℂ] Ell2).adjoint = 1 from adjoint_id]
  have hcomm : lp.unilateralShift.adjoint * lp.unilateralShift -
      lp.unilateralShift * lp.unilateralShift.adjoint = lp.zeroCoordProj := by
    rw [lp.adjoint_unilateralShift, lp.unilateralLeftShift_mul_unilateralShift,
      lp.one_sub_unilateralShift_mul_unilateralLeftShift]
  have hL : (star z • (1 : Ell2 →L[ℂ] Ell2) + c • lp.unilateralShift.adjoint) *
      (z • (1 : Ell2 →L[ℂ] Ell2) + c • lp.unilateralShift) =
      (star z * z) • (1 : Ell2 →L[ℂ] Ell2) + (star z * c) • lp.unilateralShift +
        (c * z) • lp.unilateralShift.adjoint +
        (c * c) • (lp.unilateralShift.adjoint * lp.unilateralShift) := by
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, one_mul, mul_one]
    abel
  have hR : (z • (1 : Ell2 →L[ℂ] Ell2) + c • lp.unilateralShift) *
      (star z • (1 : Ell2 →L[ℂ] Ell2) + c • lp.unilateralShift.adjoint) =
      (star z * z) • (1 : Ell2 →L[ℂ] Ell2) + (star z * c) • lp.unilateralShift +
        (c * z) • lp.unilateralShift.adjoint +
        (c * c) • (lp.unilateralShift * lp.unilateralShift.adjoint) := by
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, one_mul, mul_one, mul_comm z (star z),
      mul_comm c (star z), mul_comm z c]
    abel
  rw [hadj, hdef, hL, hR, ← hcomm,
    show ((r ^ 2 : ℝ) : ℂ) = c * c by dsimp [c]; push_cast; ring, smul_sub]
  abel

private lemma re_inner_selfCommutator_scaledShift_e0 (z : ℂ) (r : ℝ) :
    RCLike.re ⟪((scaledShift z r).adjoint * scaledShift z r -
      scaledShift z r * (scaledShift z r).adjoint) e0Ell2, e0Ell2⟫_ℂ = r ^ 2 := by
  rw [selfCommutator_scaledShift, smul_apply]
  have hz0 : lp.zeroCoordProj e0Ell2 = e0Ell2 := by
    ext n; simp [e0Ell2, lp.zeroCoordProj_apply, Pi.single_apply]
  rw [hz0, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_e0Ell2]
  simp [Complex.conj_ofReal, -Complex.ofReal_pow]

private lemma isUnit_scaledShift_sub_and_norm_inv_le {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdist : r₁ + r₂ < ‖z₁ - z₂‖) :
    ∃ u : (Ell2 →L[ℂ] Ell2)ˣ,
      (u : Ell2 →L[ℂ] Ell2) = scaledShift z₁ r₁ - z₂ • 1 ∧
      ‖(r₂ : ℂ) • (↑u⁻¹ : Ell2 →L[ℂ] Ell2)‖ ≤ r₂ / (‖z₁ - z₂‖ - r₁) := by
  have hz_pos : 0 < ‖z₁ - z₂‖ := by linarith
  have hz_ne : z₁ - z₂ ≠ 0 := norm_pos_iff.mp hz_pos
  have hsub_pos : 0 < ‖z₁ - z₂‖ - r₁ := by linarith
  let c : ℂ := -(r₁ / (z₁ - z₂))
  let a : Ell2 →L[ℂ] Ell2 := c • lp.unilateralShift
  have ha_le : ‖a‖ ≤ r₁ / ‖z₁ - z₂‖ := by
    dsimp [a, c]
    rw [norm_smul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
    calc (r₁ / ‖z₁ - z₂‖) * ‖lp.unilateralShift‖
        ≤ (r₁ / ‖z₁ - z₂‖) * 1 :=
          mul_le_mul_of_nonneg_left norm_unilateralShift_le_one (div_nonneg hr₁.le hz_pos.le)
      _ = r₁ / ‖z₁ - z₂‖ := mul_one _
  have ha_lt : ‖a‖ < 1 := ha_le.trans_lt ((div_lt_one hz_pos).mpr (by linarith))
  let u₁ : (Ell2 →L[ℂ] Ell2)ˣ := (isUnit_one_sub_of_norm_lt_one ha_lt).unit
  have hu₁ : (u₁ : Ell2 →L[ℂ] Ell2) = 1 - a := (isUnit_one_sub_of_norm_lt_one ha_lt).unit_spec
  let u₂ : (Ell2 →L[ℂ] Ell2)ˣ :=
    { val := (z₁ - z₂) • (1 : Ell2 →L[ℂ] Ell2)
      inv := (z₁ - z₂)⁻¹ • (1 : Ell2 →L[ℂ] Ell2)
      val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hz_ne, one_mul, one_smul]
      inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hz_ne, one_mul, one_smul] }
  let u : (Ell2 →L[ℂ] Ell2)ˣ := u₂ * u₁
  refine ⟨u, ?_, ?_⟩
  · change ((z₁ - z₂) • (1 : Ell2 →L[ℂ] Ell2)) * (u₁ : Ell2 →L[ℂ] Ell2) = _
    rw [hu₁]
    dsimp [scaledShift, a, c]
    rw [smul_mul_assoc, one_mul, smul_sub, smul_smul, mul_neg, mul_div_cancel₀ _ hz_ne,
      neg_smul, sub_neg_eq_add, sub_smul]
    abel
  · have hinv : (↑u⁻¹ : Ell2 →L[ℂ] Ell2) = (z₁ - z₂)⁻¹ • (↑u₁⁻¹ : Ell2 →L[ℂ] Ell2) := by
      change (↑u₁⁻¹ : Ell2 →L[ℂ] Ell2) * ((z₁ - z₂)⁻¹ • (1 : Ell2 →L[ℂ] Ell2)) = _
      rw [mul_smul_comm, mul_one]
    have hnorm_u₁ : ‖(↑u₁⁻¹ : Ell2 →L[ℂ] Ell2)‖ ≤ (1 - r₁ / ‖z₁ - z₂‖)⁻¹ := by
      refine (norm_inv_one_sub_le norm_one_clm_le ha_lt).trans ?_
      have hpos' : 0 < 1 - r₁ / ‖z₁ - z₂‖ := by rw [sub_pos, div_lt_one hz_pos]; linarith
      exact inv_anti₀ hpos' (by linarith)
    rw [hinv, smul_smul, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂.le,
      norm_inv]
    calc r₂ * ‖z₁ - z₂‖⁻¹ * ‖(↑u₁⁻¹ : Ell2 →L[ℂ] Ell2)‖
        ≤ r₂ * ‖z₁ - z₂‖⁻¹ * (1 - r₁ / ‖z₁ - z₂‖)⁻¹ :=
          mul_le_mul_of_nonneg_left hnorm_u₁ (by positivity)
      _ = r₂ / (‖z₁ - z₂‖ - r₁) := by field_simp [hz_pos.ne', hsub_pos.ne']

/-- Resolvent norm bound for a hyponormal operator outside a closed disk disjoint from its
spectrum: if `T` is hyponormal, `0 < r`, and `Metric.closedBall z r` is disjoint from
`spectrum ℂ T`, then `T - z • 1` is invertible with `r * ‖(T - z • 1)⁻¹‖ < 1`. -/
theorem isUnit_sub_and_norm_inv_lt_of_disjoint_spectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : T.IsHyponormal) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hdisj : Disjoint (Metric.closedBall z r) (spectrum ℂ T)) :
    ∃ u : (H →L[ℂ] H)ˣ,
      (u : H →L[ℂ] H) = T - z • 1 ∧ r * ‖(↑u⁻¹ : H →L[ℂ] H)‖ < 1 := by
  have hz_not_mem : z ∉ spectrum ℂ T :=
    Set.disjoint_left.mp hdisj (Metric.mem_closedBall_self hr.le)
  have hu_unit : IsUnit (T - z • (1 : H →L[ℂ] H)) := by
    rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hz_not_mem
    have hneg : T - z • (1 : H →L[ℂ] H) = -(z • (1 : H →L[ℂ] H) - T) := by abel
    rw [hneg]
    exact hz_not_mem.neg
  let u : (H →L[ℂ] H)ˣ := hu_unit.unit
  have hu_eq : (u : H →L[ℂ] H) = T - z • 1 := hu_unit.unit_spec
  have hδ : ∃ δ : ℝ, r < δ ∧ ∀ μ ∈ spectrum ℂ T, δ ≤ ‖μ - z‖ := by
    by_cases hne : (spectrum ℂ T).Nonempty
    · obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ :=
        (spectrum.isCompact ℂ T).exists_isMinOn hne
          (continuous_id.sub continuous_const).norm.continuousOn
      have hμ₀_not : μ₀ ∉ Metric.closedBall z r := Set.disjoint_right.mp hdisj hμ₀_mem
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hμ₀_not
      exact ⟨‖μ₀ - z‖, hμ₀_not, fun μ hμ ↦ hμ₀_min hμ⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨r + 1, by linarith, fun μ hμ ↦ by simp [hne] at hμ⟩
  obtain ⟨δ, hrδ, hδ_le⟩ := hδ
  have hδ_pos : 0 < δ := hr.trans hrδ
  have hu_hyp : (u : H →L[ℂ] H).IsHyponormal := by
    rw [hu_eq]; exact (isHyponormal_sub_smul_iff T z).mpr hT
  have huinv_norm : ‖(↑u⁻¹ : H →L[ℂ] H)‖ = (spectralRadius ℂ (↑u⁻¹ : H →L[ℂ] H)).toReal :=
    ((isNormaloid_iff_spectralRadius_toReal_eq_norm _).mp
      hu_hyp.inv_units.isCompletelyNormaloid.isNormaloid).symm
  have hsr_le : spectralRadius ℂ (↑u⁻¹ : H →L[ℂ] H) ≤ ENNReal.ofReal δ⁻¹ := by
    rw [spectralRadius]
    refine iSup₂_le fun lam hlam ↦ ?_
    by_cases hlam0 : lam = 0
    · subst hlam0; simp
    · have hlam_spec : lam ∈ spectrum ℂ (↑u⁻¹ : H →L[ℂ] H) :=
        (mem_quasispectrum_iff.mp hlam).resolve_left hlam0
      have hinv_mem : lam⁻¹ ∈ spectrum ℂ (u : H →L[ℂ] H) := spectrum.inv₀_mem_iff.mpr hlam_spec
      have hshift_mem : lam⁻¹ + z ∈ spectrum ℂ T := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hinv_mem ⊢
        have heq : (lam⁻¹ + z) • (1 : H →L[ℂ] H) - T = lam⁻¹ • 1 - (u : H →L[ℂ] H) := by
          rw [hu_eq, add_smul]; abel
        rwa [heq]
      have hnorm_ge : δ ≤ ‖lam‖⁻¹ := by
        simpa [norm_inv] using hδ_le (lam⁻¹ + z) hshift_mem
      have hlam_le : ‖lam‖ ≤ δ⁻¹ :=
        (le_inv_comm₀ (norm_pos_iff.mpr hlam0) hδ_pos).mpr hnorm_ge
      calc (‖lam‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖lam‖ :=
            (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm
        _ ≤ ENNReal.ofReal δ⁻¹ := ENNReal.ofReal_le_ofReal hlam_le
  have hnorm_le : ‖(↑u⁻¹ : H →L[ℂ] H)‖ ≤ δ⁻¹ := by
    rw [huinv_norm]
    calc (spectralRadius ℂ (↑u⁻¹ : H →L[ℂ] H)).toReal
        ≤ (ENNReal.ofReal δ⁻¹).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsr_le
      _ = δ⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr hδ_pos.le)
  refine ⟨u, hu_eq, ?_⟩
  calc r * ‖(↑u⁻¹ : H →L[ℂ] H)‖ ≤ r * δ⁻¹ := mul_le_mul_of_nonneg_left hnorm_le hr.le
    _ < δ * δ⁻¹ := mul_lt_mul_of_pos_right hrδ (inv_pos.mpr hδ_pos)
    _ = 1 := mul_inv_cancel₀ hδ_pos.ne'

end ResolventBounds

section DirectSumOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable abbrev DirectSumSpace (H : Type*) (m : ℕ) :=
  WithLp 2 (H × PiLp 2 (fun _ : Fin m ↦ Ell2))

private lemma directSum_norm_bound {m : ℕ} (T : H →L[ℂ] H) (S : Fin m → Ell2 →L[ℂ] Ell2)
    {C : ℝ} (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) (hS : ∀ j, ‖S j‖ ≤ C) (x : DirectSumSpace H m) :
    ‖(WithLp.toLp 2 (T (WithLp.ofLp x).1,
        WithLp.toLp 2 fun j ↦ S j ((WithLp.ofLp x).2 j)) : DirectSumSpace H m)‖ ≤ C * ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 (T (WithLp.ofLp x).1,
      WithLp.toLp 2 fun j ↦ S j ((WithLp.ofLp x).2 j)) : DirectSumSpace H m)‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    change ‖T (WithLp.ofLp x).1‖ ^ 2 +
        ‖WithLp.toLp 2 (fun j ↦ S j ((WithLp.ofLp x).2 j))‖ ^ 2 ≤
      C ^ 2 * ‖(WithLp.ofLp x).1‖ ^ 2 + C ^ 2 * ‖(WithLp.ofLp x).2‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
    · calc ‖T (WithLp.ofLp x).1‖ ^ 2
          ≤ (‖T‖ * ‖(WithLp.ofLp x).1‖) ^ 2 := by gcongr; exact T.le_opNorm _
        _ ≤ (C * ‖(WithLp.ofLp x).1‖) ^ 2 := by gcongr
        _ = C ^ 2 * ‖(WithLp.ofLp x).1‖ ^ 2 := mul_pow _ _ _
    · calc ‖S j ((WithLp.ofLp x).2 j)‖ ^ 2
          ≤ (‖S j‖ * ‖(WithLp.ofLp x).2 j‖) ^ 2 := by gcongr; exact (S j).le_opNorm _
        _ ≤ (C * ‖(WithLp.ofLp x).2 j‖) ^ 2 := by gcongr; exact hS j
        _ = C ^ 2 * ‖(WithLp.ofLp x).2 j‖ ^ 2 := mul_pow _ _ _
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg x))

private noncomputable def directSumOp {m : ℕ} (T : H →L[ℂ] H) (S : Fin m → Ell2 →L[ℂ] Ell2) :
    DirectSumSpace H m →L[ℂ] DirectSumSpace H m :=
  let L : DirectSumSpace H m →ₗ[ℂ] DirectSumSpace H m :=
    { toFun := fun x ↦ WithLp.toLp 2 (T (WithLp.ofLp x).1,
        WithLp.toLp 2 fun j ↦ S j ((WithLp.ofLp x).2 j))
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext <;> simp }
  let C : ℝ := ‖T‖ + ∑ j : Fin m, ‖S j‖
  L.mkContinuous C fun x ↦
    directSum_norm_bound T S
      (add_nonneg (norm_nonneg T) (Finset.sum_nonneg fun j _ ↦ norm_nonneg (S j)))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ norm_nonneg (S j)))
      (fun j ↦ (Finset.single_le_sum (fun i _ ↦ norm_nonneg (S i)) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (norm_nonneg T)))
      x

private lemma directSumOp_apply {m : ℕ} (T : H →L[ℂ] H) (S : Fin m → Ell2 →L[ℂ] Ell2)
    (x : DirectSumSpace H m) :
    directSumOp T S x =
      WithLp.toLp 2 (T (WithLp.ofLp x).1, WithLp.toLp 2 fun j ↦ S j ((WithLp.ofLp x).2 j)) :=
  rfl

private lemma directSumOp_norm_le {m : ℕ} (T : H →L[ℂ] H) (S : Fin m → Ell2 →L[ℂ] Ell2)
    {R : ℝ} (hR : 0 ≤ R) (hT : ‖T‖ ≤ R) (hS : ∀ j, ‖S j‖ ≤ R) :
    ‖directSumOp T S‖ ≤ R :=
  opNorm_le_bound _ hR fun x ↦ directSum_norm_bound T S hR hT hS x

private lemma directSumOp_adjoint [CompleteSpace H] {m : ℕ} (T : H →L[ℂ] H)
    (S : Fin m → Ell2 →L[ℂ] Ell2) :
    (directSumOp T S).adjoint = directSumOp T.adjoint (fun j ↦ (S j).adjoint) := by
  ext1 x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right, directSumOp_apply, directSumOp_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    adjoint_inner_right]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (adjoint_inner_right (S j) _ _).symm

private lemma directSumOp_isHyponormal [CompleteSpace H] {m : ℕ} {T : H →L[ℂ] H}
    {S : Fin m → Ell2 →L[ℂ] Ell2}
    (hT : T.IsHyponormal) (hS : ∀ j, (S j).IsHyponormal) :
    (directSumOp T S).IsHyponormal := by
  rw [isHyponormal_iff_norm_adjoint_le]
  intro x
  rw [directSumOp_adjoint]
  have hsq : ‖directSumOp T.adjoint (fun j ↦ (S j).adjoint) x‖ ^ 2 ≤ ‖directSumOp T S x‖ ^ 2 := by
    rw [directSumOp_apply, directSumOp_apply,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖T.adjoint (WithLp.ofLp x).1‖ ^ 2 +
        ‖WithLp.toLp 2 (fun j ↦ (S j).adjoint ((WithLp.ofLp x).2 j))‖ ^ 2 ≤
      ‖T (WithLp.ofLp x).1‖ ^ 2 +
        ‖WithLp.toLp 2 (fun j ↦ S j ((WithLp.ofLp x).2 j))‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
    · exact pow_le_pow_left₀ (norm_nonneg _)
        ((isHyponormal_iff_norm_adjoint_le T).mp hT _) 2
    · exact pow_le_pow_left₀ (norm_nonneg _)
        ((isHyponormal_iff_norm_adjoint_le (S j)).mp (hS j) _) 2
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma directSumOp_one {m : ℕ} :
    directSumOp (1 : H →L[ℂ] H) (fun _ : Fin m ↦ (1 : Ell2 →L[ℂ] Ell2)) = 1 := by
  ext1 x; apply WithLp.ofLp_injective 2; ext <;> simp [directSumOp_apply]

private lemma directSumOp_mul {m : ℕ} (T₁ T₂ : H →L[ℂ] H)
    (S₁ S₂ : Fin m → Ell2 →L[ℂ] Ell2) :
    directSumOp T₁ S₁ * directSumOp T₂ S₂ =
      directSumOp (T₁ * T₂) (fun j ↦ S₁ j * S₂ j) := by
  ext1 x; apply WithLp.ofLp_injective 2; ext <;> simp [directSumOp_apply]

private lemma directSumOp_add {m : ℕ} (T₁ T₂ : H →L[ℂ] H)
    (S₁ S₂ : Fin m → Ell2 →L[ℂ] Ell2) :
    directSumOp T₁ S₁ + directSumOp T₂ S₂ =
      directSumOp (T₁ + T₂) (fun j ↦ S₁ j + S₂ j) := by
  ext1 x; apply WithLp.ofLp_injective 2; ext <;> simp [directSumOp_apply]

private lemma directSumOp_sub {m : ℕ} (T₁ T₂ : H →L[ℂ] H)
    (S₁ S₂ : Fin m → Ell2 →L[ℂ] Ell2) :
    directSumOp T₁ S₁ - directSumOp T₂ S₂ =
      directSumOp (T₁ - T₂) (fun j ↦ S₁ j - S₂ j) := by
  ext1 x; apply WithLp.ofLp_injective 2; ext <;> simp [directSumOp_apply]

private lemma directSumOp_smul {m : ℕ} (c : ℂ) (T : H →L[ℂ] H)
    (S : Fin m → Ell2 →L[ℂ] Ell2) :
    c • directSumOp T S = directSumOp (c • T) (fun j ↦ c • S j) := by
  ext1 x; apply WithLp.ofLp_injective 2; ext <;> simp [directSumOp_apply]

private lemma directSumOp_pow {m : ℕ} (T : H →L[ℂ] H) (S : Fin m → Ell2 →L[ℂ] Ell2) (n : ℕ) :
    directSumOp T S ^ n = directSumOp (T ^ n) (fun j ↦ S j ^ n) := by
  induction n with
  | zero => simpa using (directSumOp_one (H := H) (m := m)).symm
  | succ n ih => rw [pow_succ, ih, directSumOp_mul]; rfl

private lemma directSumOp_aeval {m : ℕ} (T : H →L[ℂ] H) (S : Fin m → Ell2 →L[ℂ] Ell2)
    (p : Polynomial ℂ) :
    Polynomial.aeval (directSumOp T S) p =
      directSumOp (Polynomial.aeval T p) (fun j ↦ Polynomial.aeval (S j) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, directSumOp_add]
    congr 1; ext j; rw [map_add]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      directSumOp_pow, directSumOp_smul]

private lemma aeval_mem_krylov {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (A : H' →L[ℂ] H') (v : H') {d : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ d) :
    Polynomial.aeval A p v ∈
      Submodule.span ℂ (Set.range fun k : Fin (d + 1) ↦ (A ^ (k : ℕ)) v) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp) A, sum_apply]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)

private lemma orthonormal_directSum_basis {m : ℕ} {e : H} (he : ‖e‖ = 1) :
    Orthonormal ℂ (fun i : Option (Fin m) ↦
      match i with
      | none => (WithLp.toLp 2 (e, 0) : DirectSumSpace H m)
      | some j => WithLp.toLp 2 (0, WithLp.toLp 2 (Pi.single j e0Ell2))) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (none | j) (none | l)
  · simp [inner_self_eq_norm_sq_to_K, he]
  · simp [WithLp.prod_inner_apply]
  · simp [WithLp.prod_inner_apply]
  · simp only [WithLp.prod_inner_apply, inner_zero_left, zero_add,
      PiLp.inner_apply, Option.some.injEq]
    split_ifs with hjl
    · subst hjl
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_same, inner_self_eq_norm_sq_to_K, norm_e0Ell2]
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne hjl]
      · simp [Pi.single_eq_of_ne hkj]

end DirectSumOperator

section CommutingListProducts

private lemma commute_coe_inv_left {A : Type*} [Monoid A] {u : Aˣ} {x : A}
    (h : Commute (u : A) x) : Commute (↑u⁻¹ : A) x := by
  change (↑u⁻¹ : A) * x = x * (↑u⁻¹ : A)
  calc (↑u⁻¹ : A) * x = (↑u⁻¹ : A) * x * ((u : A) * (↑u⁻¹ : A)) := by rw [Units.mul_inv, mul_one]
    _ = (↑u⁻¹ : A) * (x * (u : A)) * (↑u⁻¹ : A) := by simp only [mul_assoc]
    _ = (↑u⁻¹ : A) * ((u : A) * x) * (↑u⁻¹ : A) := by rw [h.eq]
    _ = ((↑u⁻¹ : A) * (u : A)) * x * (↑u⁻¹ : A) := by simp only [mul_assoc]
    _ = x * (↑u⁻¹ : A) := by rw [Units.inv_mul, one_mul]

private lemma commute_sub_smul_one {A : Type*} [Ring A] [Algebra ℂ A] (a : A) (c₁ c₂ : ℂ) :
    Commute (a - c₁ • (1 : A)) (a - c₂ • (1 : A)) := by
  change (a - c₁ • (1 : A)) * (a - c₂ • (1 : A)) = (a - c₂ • (1 : A)) * (a - c₁ • (1 : A))
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm c₁ c₂]
  abel

private lemma inv_c_smul_mul_c_smul_pow {A : Type*} [Ring A] [Algebra ℂ A]
    {c : ℂ} (hc : c ≠ 0) (u : Aˣ) (N : ℕ) :
    (c⁻¹ • (u : A)) ^ N * (c • (↑u⁻¹ : A)) ^ N = 1 := by
  have hcomm : Commute (c⁻¹ • (u : A)) (c • (↑u⁻¹ : A)) :=
    ((commute_coe_inv_left (Commute.refl (u : A))).symm.smul_left _).smul_right _
  rw [← hcomm.mul_pow, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.mul_inv, one_pow]

private lemma nodup_notMem_erase {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) {a : α} :
    a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rcases List.nodup_cons.mp h with ⟨hxt, ht⟩
    by_cases hxa : x = a
    · subst hxa; simpa using hxt
    · rw [List.erase_cons_tail (by simpa using hxa)]
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, ih ht⟩

private lemma list_prod_mul_list_prod_of_commute {A : Type*} [Monoid A] {ι : Type*}
    (L : List ι) (f g : ι → A) (hfg : ∀ i ∈ L, ∀ j ∈ L, Commute (f i) (g j)) :
    (L.map f).prod * (L.map g).prod = (L.map fun i ↦ f i * g i).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hcomm : Commute (t.map f).prod (g a) :=
      Commute.list_prod_left _ _ fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact hfg i (List.mem_cons_of_mem a hi) a List.mem_cons_self
    calc f a * (t.map f).prod * (g a * (t.map g).prod)
        = f a * ((t.map f).prod * g a) * (t.map g).prod := by simp only [mul_assoc]
      _ = f a * (g a * (t.map f).prod) * (t.map g).prod := by rw [hcomm.eq]
      _ = (f a * g a) * ((t.map f).prod * (t.map g).prod) := by simp only [mul_assoc]
      _ = (f a * g a) * (t.map fun i ↦ f i * g i).prod := by
          rw [ih fun i hi j hj ↦ hfg i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj)]

private lemma list_prod_perm_of_commute {A : Type*} [Monoid A] {ι : Type*}
    {L₁ L₂ : List ι} (hperm : L₁.Perm L₂) (f : ι → A)
    (hcomm : ∀ i ∈ L₁, ∀ j ∈ L₁, Commute (f i) (f j)) :
    (L₁.map f).prod = (L₂.map f).prod := by
  induction hperm with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih fun i hi j hj ↦ hcomm i (List.mem_cons_of_mem x hi) j (List.mem_cons_of_mem x hj)]
  | swap x y l =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [(hcomm y List.mem_cons_self x (List.mem_cons_of_mem y List.mem_cons_self)).eq]
  | trans h₁ _ ih₁ ih₂ =>
    refine (ih₁ hcomm).trans (ih₂ fun i hi j hj ↦ ?_)
    exact hcomm i (h₁.mem_iff.mpr hi) j (h₁.mem_iff.mpr hj)

private lemma list_prod_cancel_all {A : Type*} [Monoid A] {ι : Type*}
    (L : List ι) (f g : ι → A)
    (hfg : ∀ i ∈ L, ∀ j ∈ L, Commute (f i) (g j))
    (hmul : ∀ i ∈ L, f i * g i = 1) :
    (L.map f).prod * (L.map g).prod = 1 := by
  rw [list_prod_mul_list_prod_of_commute L f g hfg]
  refine List.prod_eq_one fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hmul i hi

private lemma list_prod_cancel_erase {A : Type*} [Monoid A] {ι : Type*} [DecidableEq ι]
    {L : List ι} {j₀ : ι} (hj₀ : j₀ ∈ L) (f g : ι → A)
    (hg : ∀ i ∈ L, ∀ j ∈ L, Commute (g i) (g j))
    (hfg : ∀ i ∈ L, ∀ j ∈ L, Commute (f i) (g j))
    (hmul : ∀ i ∈ L, f i * g i = 1) :
    ((L.erase j₀).map f).prod * (L.map g).prod = g j₀ := by
  have hperm : L.Perm (j₀ :: L.erase j₀) := List.perm_cons_erase hj₀
  rw [list_prod_perm_of_commute hperm g hg, List.map_cons, List.prod_cons]
  have hcomm : Commute ((L.erase j₀).map f).prod (g j₀) :=
    Commute.list_prod_left _ _ fun x hx ↦ by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact hfg l (List.mem_of_mem_erase hl) j₀ hj₀
  rw [← mul_assoc, hcomm.eq, mul_assoc,
    list_prod_cancel_all (L.erase j₀) f g
      (fun a ha b hb ↦ hfg a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb))
      (fun a ha ↦ hmul a (List.mem_of_mem_erase ha)),
    mul_one]

private lemma list_prod_all_mul_erase {A : Type*} [Monoid A] {ι : Type*} [DecidableEq ι]
    {L : List ι} (hnd : L.Nodup) {j : ι} (hj : j ∈ L) (f g : ι → A)
    (hf : ∀ a ∈ L, ∀ b ∈ L, Commute (f a) (f b))
    (hfg : ∀ a ∈ L, ∀ b ∈ L, Commute (f a) (g b))
    (hmul : ∀ a ∈ L, a ≠ j → f a * g a = 1) :
    (L.map f).prod * ((L.erase j).map g).prod = f j := by
  have hperm : L.Perm (j :: L.erase j) := List.perm_cons_erase hj
  rw [list_prod_perm_of_commute hperm f hf, List.map_cons, List.prod_cons, mul_assoc,
    list_prod_cancel_all (L.erase j) f g
      (fun a ha b hb ↦ hfg a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb))
      (fun a ha ↦ hmul a (List.mem_of_mem_erase ha) fun heq ↦ by
        subst heq; exact nodup_notMem_erase hnd ha),
    mul_one]

private lemma list_prod_cancel_erase_two {A : Type*} [Monoid A] {ι : Type*} [DecidableEq ι]
    {L : List ι} (hnd : L.Nodup) {j j₀ : ι} (hj : j ∈ L) (hj₀ : j₀ ∈ L) (hne : j ≠ j₀)
    (f g : ι → A)
    (hf : ∀ a ∈ L, ∀ b ∈ L, Commute (f a) (f b))
    (hg : ∀ a ∈ L, ∀ b ∈ L, Commute (g a) (g b))
    (hfg : ∀ a ∈ L, ∀ b ∈ L, Commute (f a) (g b))
    (hmul : ∀ a ∈ L, a ≠ j → f a * g a = 1) :
    ((L.erase j₀).map f).prod * ((L.erase j).map g).prod = g j₀ * f j := by
  have hj_mem : j ∈ L.erase j₀ := (List.mem_erase_of_ne hne).mpr hj
  have hj₀_mem : j₀ ∈ L.erase j := (List.mem_erase_of_ne hne.symm).mpr hj₀
  have hnd_j : (L.erase j).Nodup := hnd.erase j
  have hnd_j₀ : (L.erase j₀).Nodup := hnd.erase j₀
  have hperm_mid : ((L.erase j₀).erase j).Perm ((L.erase j).erase j₀) := by
    rw [List.perm_ext_iff_of_nodup (hnd_j₀.erase j) (hnd_j.erase j₀)]
    intro x
    by_cases hxj : x = j
    · subst hxj
      simp [nodup_notMem_erase hnd_j₀, mt List.mem_of_mem_erase (nodup_notMem_erase hnd)]
    · by_cases hxj₀ : x = j₀
      · subst hxj₀
        simp [nodup_notMem_erase hnd_j, mt List.mem_of_mem_erase (nodup_notMem_erase hnd)]
      · simp [List.mem_erase_of_ne hxj, List.mem_erase_of_ne hxj₀]
  let M : List ι := (L.erase j).erase j₀
  have hP1 : ((L.erase j₀).map f).prod = f j * (M.map f).prod := by
    have hp : (L.erase j₀).Perm (j :: M) :=
      (List.perm_cons_erase hj_mem).trans (List.Perm.cons j hperm_mid)
    rw [list_prod_perm_of_commute hp f
      (fun a ha b hb ↦ hf a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)),
      List.map_cons, List.prod_cons]
  have hP2 : ((L.erase j).map g).prod = g j₀ * (M.map g).prod := by
    have hp : (L.erase j).Perm (j₀ :: M) := List.perm_cons_erase hj₀_mem
    rw [list_prod_perm_of_commute hp g
      (fun a ha b hb ↦ hg a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)),
      List.map_cons, List.prod_cons]
  have hM_sub : ∀ a ∈ M, a ∈ L := fun a ha ↦ List.mem_of_mem_erase (List.mem_of_mem_erase ha)
  have hcomm1 : Commute (M.map f).prod (g j₀) :=
    Commute.list_prod_left _ _ fun x hx ↦ by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact hfg l (hM_sub l hl) j₀ hj₀
  have hcancel : (M.map f).prod * (M.map g).prod = 1 :=
    list_prod_cancel_all M f g (fun a ha b hb ↦ hfg a (hM_sub a ha) b (hM_sub b hb))
      (fun a ha ↦ hmul a (hM_sub a ha) fun heq ↦ by
        subst heq; exact nodup_notMem_erase hnd (List.mem_of_mem_erase ha))
  rw [hP1, hP2]
  calc (f j * (M.map f).prod) * (g j₀ * (M.map g).prod)
      = f j * (((M.map f).prod * g j₀) * (M.map g).prod) := by simp only [mul_assoc]
    _ = f j * ((g j₀ * (M.map f).prod) * (M.map g).prod) := by rw [hcomm1.eq]
    _ = (f j * g j₀) * ((M.map f).prod * (M.map g).prod) := by simp only [mul_assoc]
    _ = g j₀ * f j := by rw [hcancel, mul_one, (hfg j hj j₀ hj₀).eq]

private lemma natDegree_list_prod_le {ι : Type*} (L : List ι) (q : ι → Polynomial ℂ) {d : ℕ}
    (hd : ∀ i ∈ L, (q i).natDegree ≤ d) :
    (L.map q).prod.natDegree ≤ L.length * d := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc (q a * (t.map q).prod).natDegree
        ≤ (q a).natDegree + (t.map q).prod.natDegree := Polynomial.natDegree_mul_le
      _ ≤ d + t.length * d :=
          add_le_add (hd a List.mem_cons_self) (ih fun i hi ↦ hd i (List.mem_cons_of_mem a hi))
      _ = (t.length + 1) * d := by ring

private lemma aeval_poly_factor {A : Type*} [Ring A] [Algebra ℂ A]
    (a : A) (z : ℂ) (c : ℂ) (N : ℕ) :
    Polynomial.aeval a ((c⁻¹ • (Polynomial.X - Polynomial.C z)) ^ N) =
      (c⁻¹ • (a - z • (1 : A))) ^ N := by
  simp [Algebra.algebraMap_eq_smul_one]

private lemma norm_sub_starProjection_le {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (M : Submodule ℂ H') [M.HasOrthogonalProjection]
    (w : H') {u : H'} (hu : u ∈ M) :
    ‖w - M.starProjection w‖ ≤ ‖w - u‖ := by
  have horth : ⟪w - M.starProjection w, M.starProjection w - u⟫_ℂ = 0 :=
    M.starProjection_inner_eq_zero w _ (M.sub_mem (M.starProjection_apply_mem w) hu)
  have hsplit : w - u = (w - M.starProjection w) + (M.starProjection w - u) := by abel
  have hsq : ‖w - u‖ ^ 2 = ‖w - M.starProjection w‖ ^ 2 + ‖M.starProjection w - u‖ ^ 2 := by
    rw [hsplit]
    have hre : RCLike.re ⟪w - M.starProjection w, M.starProjection w - u⟫_ℂ = 0 := by
      rw [horth]; simp
    rw [norm_add_sq (𝕜 := ℂ), hre, mul_zero, add_zero]
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖M.starProjection w - u‖]) (norm_nonneg _)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end CommutingListProducts

section VoiculescuEstimate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma tendsto_starProjection_krylov_none
    {T : H →L[ℂ] H} {e : H} {m : ℕ} (z : Fin m → ℂ) (r : Fin m → ℝ)
    (hr_pos : ∀ j, 0 < r j)
    (uT : Fin m → (H →L[ℂ] H)ˣ) (huT_eq : ∀ j, (uT j : H →L[ℂ] H) = T - z j • 1)
    (uS : ∀ j l : Fin m, l ≠ j → (Ell2 →L[ℂ] Ell2)ˣ)
    (huS_eq : ∀ j l (hlj : l ≠ j),
      (uS j l hlj : Ell2 →L[ℂ] Ell2) = scaledShift (z j) (r j) - z l • 1)
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s ^ 2 < 1)
    (v : ℕ → DirectSumSpace H m)
    (hv : ∀ N, v N = WithLp.toLp 2 (
      ((List.finRange m).map (fun j ↦ ((r j : ℂ) • (↑(uT j)⁻¹ : H →L[ℂ] H)) ^ N)).prod e,
      WithLp.toLp 2 fun j ↦ (s ^ N : ℂ) •
        (((List.finRange m).erase j).map (fun l ↦
          if h : l = j then (1 : Ell2 →L[ℂ] Ell2)
          else ((r l : ℂ) • (↑(uS j l h)⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N)).prod e0Ell2))
    (M : ℕ → Submodule ℂ (DirectSumSpace H m)) [∀ N, (M N).HasOrthogonalProjection]
    (hM_mem : ∀ N (p : Polynomial ℂ), p.natDegree ≤ m * N →
      Polynomial.aeval (directSumOp T (fun j ↦ scaledShift (z j) (r j))) p (v N) ∈ M N) :
    Tendsto (fun N ↦ (M N).starProjection (WithLp.toLp 2 (e, 0))) atTop
      (𝓝 (WithLp.toLp 2 (e, 0))) := by
  classical
  let S : Fin m → Ell2 →L[ℂ] Ell2 := fun j ↦ scaledShift (z j) (r j)
  let Ttilde : DirectSumSpace H m →L[ℂ] DirectSumSpace H m := directSumOp T S
  let rC : Fin m → ℂ := fun j ↦ (r j : ℂ)
  let L_all : List (Fin m) := List.finRange m
  let gT : ℕ → Fin m → H →L[ℂ] H := fun N j ↦ (rC j • (↑(uT j)⁻¹ : H →L[ℂ] H)) ^ N
  let gS : ℕ → Fin m → Fin m → Ell2 →L[ℂ] Ell2 := fun N j l ↦
    if h : l = j then 1 else (rC l • (↑(uS j l h)⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N
  have hrC_ne : ∀ j, rC j ≠ 0 := fun j ↦ Complex.ofReal_ne_zero.mpr (hr_pos j).ne'
  have hL_nd : L_all.Nodup := List.nodup_finRange m
  let q : ℕ → Fin m → Polynomial ℂ := fun N j ↦
    ((rC j)⁻¹ • (Polynomial.X - Polynomial.C (z j))) ^ N
  have hq_deg : ∀ N j, (q N j).natDegree ≤ N := fun N j ↦
    Polynomial.natDegree_pow_le.trans (by
      have h1 : ((rC j)⁻¹ • (Polynomial.X - Polynomial.C (z j))).natDegree ≤ 1 :=
        (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
      simpa using Nat.mul_le_mul_left N h1)
  let Q : ℕ → Polynomial ℂ := fun N ↦ (L_all.map (q N)).prod
  have hQ_deg : ∀ N, (Q N).natDegree ≤ m * N := fun N ↦ by
    simpa [Q, L_all] using natDegree_list_prod_le L_all (q N) fun j _ ↦ hq_deg N j
  let fT : ℕ → Fin m → H →L[ℂ] H := fun N j ↦ ((rC j)⁻¹ • (T - z j • 1)) ^ N
  have hfTgT_comm : ∀ N j l, Commute (fT N j) (gT N l) := fun N j l ↦ by
    have h1 : Commute (↑(uT l) : H →L[ℂ] H) (T - z j • 1) := by
      rw [huT_eq]; exact commute_sub_smul_one T (z l) (z j)
    exact (((commute_coe_inv_left h1).symm.smul_left _).smul_right _).pow_pow N N
  have hfTgT_mul : ∀ N j, fT N j * gT N j = 1 := fun N j ↦ by
    dsimp [fT, gT]; rw [← huT_eq j]; exact inv_c_smul_mul_c_smul_pow (hrC_ne j) (uT j) N
  let fS : ℕ → Fin m → Fin m → Ell2 →L[ℂ] Ell2 := fun N j l ↦
    ((rC l)⁻¹ • (S j - z l • 1)) ^ N
  have hfS_self : ∀ N j, fS N j j = lp.unilateralShift ^ N := fun N j ↦ by
    have hsub : S j - z j • (1 : Ell2 →L[ℂ] Ell2) = rC j • lp.unilateralShift := by
      dsimp [S, scaledShift, rC]; abel
    dsimp [fS]
    rw [hsub, smul_smul, inv_mul_cancel₀ (hrC_ne j), one_smul]
  have hfS_comm : ∀ N j l₁ l₂, Commute (fS N j l₁) (fS N j l₂) := fun N j l₁ l₂ ↦
    (((commute_sub_smul_one (S j) (z l₁) (z l₂)).smul_left _).smul_right _).pow_pow N N
  have hfSgS_comm : ∀ N j l₁ l₂, Commute (fS N j l₁) (gS N j l₂) := fun N j l₁ l₂ ↦ by
    dsimp [gS]
    split_ifs with h₂
    · exact Commute.one_right _
    · have h1 : Commute (↑(uS j l₂ h₂) : Ell2 →L[ℂ] Ell2) (S j - z l₁ • 1) := by
        rw [huS_eq]; exact commute_sub_smul_one (S j) (z l₂) (z l₁)
      exact (((commute_coe_inv_left h1).symm.smul_left _).smul_right _).pow_pow N N
  have hfSgS_mul : ∀ N j l, l ≠ j → fS N j l * gS N j l = 1 := fun N j l hlj ↦ by
    dsimp [fS, gS]
    rw [dite_eq_right hlj, ← huS_eq j l hlj]
    exact inv_c_smul_mul_c_smul_pow (hrC_ne l) (uS j l hlj) N
  let w0 : DirectSumSpace H m := WithLp.toLp 2 (e, 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N,
      ‖(M N).starProjection w0 - w0‖ ≤ Real.sqrt ((m : ℝ) * (s ^ 2) ^ N) := by
    intro N
    let u : DirectSumSpace H m := Polynomial.aeval Ttilde (Q N) (v N)
    have hu_mem : u ∈ M N := hM_mem N (Q N) (hQ_deg N)
    have hu_H : (WithLp.ofLp u).1 = e := by
      dsimp [u, Ttilde, Q]
      rw [hv N, directSumOp_aeval, directSumOp_apply, WithLp.ofLp_toLp]
      change Polynomial.aeval T ((L_all.map (q N)).prod) ((L_all.map (gT N)).prod e) = e
      rw [map_list_prod, List.map_map,
        show L_all.map (Polynomial.aeval T ∘ q N) = L_all.map (fT N) from
          List.map_congr_left fun j _ ↦ aeval_poly_factor T (z j) (rC j) N]
      change ((L_all.map (fT N)).prod * (L_all.map (gT N)).prod) e = e
      rw [list_prod_cancel_all L_all (fT N) (gT N)
        (fun a _ b _ ↦ hfTgT_comm N a b) (fun a _ ↦ hfTgT_mul N a)]
      rfl
    have hu_K : ∀ j : Fin m,
        (WithLp.ofLp u).2 j = (s ^ N : ℂ) • (lp.unilateralShift ^ N) e0Ell2 := by
      intro j
      dsimp [u, Ttilde, Q]
      rw [hv N, directSumOp_aeval, directSumOp_apply, WithLp.ofLp_toLp]
      change Polynomial.aeval (S j) ((L_all.map (q N)).prod)
        ((s ^ N : ℂ) • ((L_all.erase j).map (gS N j)).prod e0Ell2) = _
      rw [map_smul, map_list_prod, List.map_map,
        show L_all.map (Polynomial.aeval (S j) ∘ q N) = L_all.map (fS N j) from
          List.map_congr_left fun l _ ↦ aeval_poly_factor (S j) (z l) (rC l) N]
      congr 1
      change ((L_all.map (fS N j)).prod * ((L_all.erase j).map (gS N j)).prod) e0Ell2 = _
      rw [list_prod_all_mul_erase hL_nd (List.mem_finRange j) (fS N j) (gS N j)
        (fun a _ b _ ↦ hfS_comm N j a b) (fun a _ b _ ↦ hfSgS_comm N j a b)
        (fun a _ ha ↦ hfSgS_mul N j a ha), hfS_self]
    have hdist_sq : ‖w0 - u‖ ^ 2 = (m : ℝ) * (s ^ 2) ^ N := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h1 : (w0 - u).fst = 0 := by
        change (WithLp.ofLp w0).1 - (WithLp.ofLp u).1 = 0
        rw [hu_H]; simp [w0]
      have h2 : ∀ j : Fin m, (w0 - u).snd j =
          -((s ^ N : ℂ) • (lp.unilateralShift ^ N) e0Ell2) := fun j ↦ by
        change (WithLp.ofLp w0).2 j - (WithLp.ofLp u).2 j = _
        rw [hu_K j]; simp [w0]
      rw [h1, norm_zero, zero_pow two_ne_zero, zero_add, PiLp.norm_sq_eq_of_L2]
      simp only [h2, norm_neg, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, norm_unilateralShift_pow_apply, norm_e0Ell2, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← pow_mul, mul_comm N 2, pow_mul]
    calc ‖(M N).starProjection w0 - w0‖
        = ‖w0 - (M N).starProjection w0‖ := norm_sub_rev _ _
      _ ≤ ‖w0 - u‖ := norm_sub_starProjection_le (M N) w0 hu_mem
      _ = Real.sqrt (‖w0 - u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt ((m : ℝ) * (s ^ 2) ^ N) := by rw [hdist_sq]
  have hlim : Tendsto (fun N ↦ Real.sqrt ((m : ℝ) * (s ^ 2) ^ N)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (s ^ 2) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg s) hs_lt
    have hmul : Tendsto (fun N : ℕ ↦ (m : ℝ) * (s ^ 2) ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hmul
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

private lemma tendsto_starProjection_krylov_some
    {T : H →L[ℂ] H} {e : H} (he : ‖e‖ = 1) {m : ℕ} (z : Fin m → ℂ) (r : Fin m → ℝ)
    (hr_pos : ∀ j, 0 < r j)
    (hdist_lt : ∀ j l, j ≠ l → r j + r l < ‖z j - z l‖)
    (uT : Fin m → (H →L[ℂ] H)ˣ) (huT_eq : ∀ j, (uT j : H →L[ℂ] H) = T - z j • 1)
    (uS : ∀ j l : Fin m, l ≠ j → (Ell2 →L[ℂ] Ell2)ˣ)
    (huS_eq : ∀ j l (hlj : l ≠ j),
      (uS j l hlj : Ell2 →L[ℂ] Ell2) = scaledShift (z j) (r j) - z l • 1)
    (huS_le : ∀ j l (hlj : l ≠ j),
      ‖(r l : ℂ) • (↑(uS j l hlj)⁻¹ : Ell2 →L[ℂ] Ell2)‖ ≤ r l / (‖z j - z l‖ - r j))
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s ^ 2 < 1)
    (hρ_bound : ∀ j : Fin m, r j * ‖(↑(uT j)⁻¹ : H →L[ℂ] H)‖ ≤ s ^ 2)
    (v : ℕ → DirectSumSpace H m)
    (hv : ∀ N, v N = WithLp.toLp 2 (
      ((List.finRange m).map (fun j ↦ ((r j : ℂ) • (↑(uT j)⁻¹ : H →L[ℂ] H)) ^ N)).prod e,
      WithLp.toLp 2 fun j ↦ (s ^ N : ℂ) •
        (((List.finRange m).erase j).map (fun l ↦
          if h : l = j then (1 : Ell2 →L[ℂ] Ell2)
          else ((r l : ℂ) • (↑(uS j l h)⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N)).prod e0Ell2))
    (M : ℕ → Submodule ℂ (DirectSumSpace H m)) [∀ N, (M N).HasOrthogonalProjection]
    (hM_mem : ∀ N (p : Polynomial ℂ), p.natDegree ≤ m * N →
      Polynomial.aeval (directSumOp T (fun j ↦ scaledShift (z j) (r j))) p (v N) ∈ M N)
    (j₀ : Fin m) :
    Tendsto (fun N ↦ (M N).starProjection
        (WithLp.toLp 2 (0, WithLp.toLp 2 (Pi.single j₀ e0Ell2)))) atTop
      (𝓝 (WithLp.toLp 2 (0, WithLp.toLp 2 (Pi.single j₀ e0Ell2)))) := by
  classical
  let S : Fin m → Ell2 →L[ℂ] Ell2 := fun j ↦ scaledShift (z j) (r j)
  let Ttilde : DirectSumSpace H m →L[ℂ] DirectSumSpace H m := directSumOp T S
  let rC : Fin m → ℂ := fun j ↦ (r j : ℂ)
  let L_all : List (Fin m) := List.finRange m
  let gT : ℕ → Fin m → H →L[ℂ] H := fun N j ↦ (rC j • (↑(uT j)⁻¹ : H →L[ℂ] H)) ^ N
  let gS : ℕ → Fin m → Fin m → Ell2 →L[ℂ] Ell2 := fun N j l ↦
    if h : l = j then 1 else (rC l • (↑(uS j l h)⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N
  let wj : DirectSumSpace H m := WithLp.toLp 2 (0, WithLp.toLp 2 (Pi.single j₀ e0Ell2))
  have hrC_ne : ∀ j, rC j ≠ 0 := fun j ↦ Complex.ofReal_ne_zero.mpr (hr_pos j).ne'
  have hL_nd : L_all.Nodup := List.nodup_finRange m
  let q : ℕ → Fin m → Polynomial ℂ := fun N j ↦
    ((rC j)⁻¹ • (Polynomial.X - Polynomial.C (z j))) ^ N
  have hq_deg : ∀ N j, (q N j).natDegree ≤ N := fun N j ↦
    Polynomial.natDegree_pow_le.trans (by
      have h1 : ((rC j)⁻¹ • (Polynomial.X - Polynomial.C (z j))).natDegree ≤ 1 :=
        (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
      simpa using Nat.mul_le_mul_left N h1)
  let Q_ne : ℕ → Polynomial ℂ := fun N ↦ ((L_all.erase j₀).map (q N)).prod
  have hQ_ne_deg : ∀ N, (Q_ne N).natDegree ≤ m * N := fun N ↦
    (natDegree_list_prod_le (L_all.erase j₀) (q N) fun j _ ↦ hq_deg N j).trans
      (Nat.mul_le_mul_right N (List.length_erase_le.trans (by simp [L_all])))
  let fT : ℕ → Fin m → H →L[ℂ] H := fun N j ↦ ((rC j)⁻¹ • (T - z j • 1)) ^ N
  have hgT_comm : ∀ N j l, Commute (gT N j) (gT N l) := fun N j l ↦ by
    have h1 : Commute (↑(uT j) : H →L[ℂ] H) (↑(uT l) : H →L[ℂ] H) := by
      rw [huT_eq, huT_eq]; exact commute_sub_smul_one T (z j) (z l)
    have h2 := (commute_coe_inv_left (commute_coe_inv_left h1).symm).symm
    exact ((h2.smul_left _).smul_right _).pow_pow N N
  have hfTgT_comm : ∀ N j l, Commute (fT N j) (gT N l) := fun N j l ↦ by
    have h1 : Commute (↑(uT l) : H →L[ℂ] H) (T - z j • 1) := by
      rw [huT_eq]; exact commute_sub_smul_one T (z l) (z j)
    exact (((commute_coe_inv_left h1).symm.smul_left _).smul_right _).pow_pow N N
  have hfTgT_mul : ∀ N j, fT N j * gT N j = 1 := fun N j ↦ by
    dsimp [fT, gT]; rw [← huT_eq j]; exact inv_c_smul_mul_c_smul_pow (hrC_ne j) (uT j) N
  let fS : ℕ → Fin m → Fin m → Ell2 →L[ℂ] Ell2 := fun N j l ↦
    ((rC l)⁻¹ • (S j - z l • 1)) ^ N
  have hfS_self : ∀ N j, fS N j j = lp.unilateralShift ^ N := fun N j ↦ by
    have hsub : S j - z j • (1 : Ell2 →L[ℂ] Ell2) = rC j • lp.unilateralShift := by
      dsimp [S, scaledShift, rC]; abel
    dsimp [fS]
    rw [hsub, smul_smul, inv_mul_cancel₀ (hrC_ne j), one_smul]
  have hfS_comm : ∀ N j l₁ l₂, Commute (fS N j l₁) (fS N j l₂) := fun N j l₁ l₂ ↦
    (((commute_sub_smul_one (S j) (z l₁) (z l₂)).smul_left _).smul_right _).pow_pow N N
  have hgS_comm : ∀ N j l₁ l₂, Commute (gS N j l₁) (gS N j l₂) := fun N j l₁ l₂ ↦ by
    dsimp [gS]
    split_ifs with h₁ h₂ h₂
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · have h1 : Commute (↑(uS j l₁ h₁) : Ell2 →L[ℂ] Ell2) (↑(uS j l₂ h₂) : Ell2 →L[ℂ] Ell2) := by
        rw [huS_eq, huS_eq]; exact commute_sub_smul_one (S j) (z l₁) (z l₂)
      have h2 := (commute_coe_inv_left (commute_coe_inv_left h1).symm).symm
      exact ((h2.smul_left _).smul_right _).pow_pow N N
  have hfSgS_comm : ∀ N j l₁ l₂, Commute (fS N j l₁) (gS N j l₂) := fun N j l₁ l₂ ↦ by
    dsimp [gS]
    split_ifs with h₂
    · exact Commute.one_right _
    · have h1 : Commute (↑(uS j l₂ h₂) : Ell2 →L[ℂ] Ell2) (S j - z l₁ • 1) := by
        rw [huS_eq]; exact commute_sub_smul_one (S j) (z l₂) (z l₁)
      exact (((commute_coe_inv_left h1).symm.smul_left _).smul_right _).pow_pow N N
  have hfSgS_mul : ∀ N j l, l ≠ j → fS N j l * gS N j l = 1 := fun N j l hlj ↦ by
    dsimp [fS, gS]
    rw [dite_eq_right hlj, ← huS_eq j l hlj]
    exact inv_c_smul_mul_c_smul_pow (hrC_ne l) (uS j l hlj) N
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let cTerm : Fin m → ℝ := fun j ↦ if j = j₀ then 0 else r j₀ / (‖z j - z j₀‖ - r j)
  have hcTerm_nonneg : ∀ j, 0 ≤ cTerm j := fun j ↦ by
    dsimp [cTerm]
    split_ifs with hjj
    · exact le_refl 0
    · have hgt := hdist_lt j j₀ hjj
      exact div_nonneg (hr_pos j₀).le (by linarith [hr_pos j₀])
  have hcTerm_lt : ∀ j, cTerm j < 1 := fun j ↦ by
    dsimp [cTerm]
    split_ifs with hjj
    · norm_num
    · have hgt := hdist_lt j j₀ hjj
      exact (div_lt_one (by linarith [hr_pos j₀])).mpr (by linarith)
  have hbound : ∀ N, ‖(M N).starProjection wj - wj‖ ≤
      Real.sqrt ((s ^ 2) ^ N + ∑ j : Fin m, (cTerm j ^ 2) ^ N) := by
    intro N
    let u : DirectSumSpace H m :=
      ((s ^ N : ℂ)⁻¹) • Polynomial.aeval Ttilde (Q_ne N) (v N)
    have hu_mem : u ∈ M N := (M N).smul_mem _ (hM_mem N (Q_ne N) (hQ_ne_deg N))
    have hu_H : (WithLp.ofLp u).1 = ((s ^ N : ℂ)⁻¹) • gT N j₀ e := by
      dsimp [u, Ttilde, Q_ne]
      rw [hv N, directSumOp_aeval, directSumOp_apply]
      change ((s ^ N : ℂ)⁻¹) •
        Polynomial.aeval T (((L_all.erase j₀).map (q N)).prod) ((L_all.map (gT N)).prod e) = _
      congr 1
      rw [map_list_prod, List.map_map,
        show (L_all.erase j₀).map (Polynomial.aeval T ∘ q N) = (L_all.erase j₀).map (fT N) from
          List.map_congr_left fun l _ ↦ aeval_poly_factor T (z l) (rC l) N]
      change (((L_all.erase j₀).map (fT N)).prod * (L_all.map (gT N)).prod) e = gT N j₀ e
      rw [list_prod_cancel_erase (List.mem_finRange j₀) (fT N) (gT N)
        (fun a _ b _ ↦ hgT_comm N a b) (fun a _ b _ ↦ hfTgT_comm N a b)
        (fun a _ ↦ hfTgT_mul N a)]
    have hu_K : ∀ j : Fin m, (WithLp.ofLp u).2 j =
        if j = j₀ then e0Ell2 else gS N j j₀ ((lp.unilateralShift ^ N) e0Ell2) := by
      intro j
      have hsN_ne : (s ^ N : ℂ) ≠ 0 :=
        pow_ne_zero N (Complex.ofReal_ne_zero.mpr hs_pos.ne')
      dsimp [u, Ttilde, Q_ne]
      rw [hv N, directSumOp_aeval, directSumOp_apply]
      change ((s ^ N : ℂ)⁻¹) • Polynomial.aeval (S j) (((L_all.erase j₀).map (q N)).prod)
        ((s ^ N : ℂ) • ((L_all.erase j).map (gS N j)).prod e0Ell2) = _
      rw [map_smul, smul_smul, inv_mul_cancel₀ hsN_ne, one_smul, map_list_prod, List.map_map,
        show (L_all.erase j₀).map (Polynomial.aeval (S j) ∘ q N) =
            (L_all.erase j₀).map (fS N j) from
          List.map_congr_left fun l _ ↦ aeval_poly_factor (S j) (z l) (rC l) N]
      change (((L_all.erase j₀).map (fS N j)).prod * ((L_all.erase j).map (gS N j)).prod) e0Ell2 = _
      split_ifs with hjj
      · subst hjj
        rw [list_prod_cancel_all (L_all.erase j) (fS N j) (gS N j)
          (fun a _ b _ ↦ hfSgS_comm N j a b)
          (fun a ha ↦ hfSgS_mul N j a fun heq ↦ by
            subst heq; exact nodup_notMem_erase hL_nd ha)]
        rfl
      · rw [list_prod_cancel_erase_two hL_nd (List.mem_finRange j) (List.mem_finRange j₀) hjj
          (fS N j) (gS N j) (fun a _ b _ ↦ hfS_comm N j a b) (fun a _ b _ ↦ hgS_comm N j a b)
          (fun a _ b _ ↦ hfSgS_comm N j a b) (fun a _ ha ↦ hfSgS_mul N j a ha), hfS_self]
        rfl
    have hH_norm : ‖(wj - u).fst‖ ^ 2 ≤ (s ^ 2) ^ N := by
      have h1 : (wj - u).fst = -(WithLp.ofLp u).1 := by
        change (WithLp.ofLp wj).1 - (WithLp.ofLp u).1 = _; simp [wj]
      rw [h1, norm_neg, hu_H, norm_smul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le]
      have hnorm_gT : ‖gT N j₀ e‖ ≤ (s ^ 2) ^ N := by
        dsimp [gT]
        calc ‖((rC j₀ • (↑(uT j₀)⁻¹ : H →L[ℂ] H)) ^ N) e‖
            ≤ ‖(rC j₀ • (↑(uT j₀)⁻¹ : H →L[ℂ] H)) ^ N‖ * ‖e‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (r j₀ * ‖(↑(uT j₀)⁻¹ : H →L[ℂ] H)‖) ^ N * 1 := by
              rw [he]
              gcongr
              cases N with
              | zero => simpa using (norm_one_clm_le (E := H))
              | succ k =>
                refine (norm_pow_le' _ (Nat.succ_pos k)).trans ?_
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hr_pos j₀).le]
          _ ≤ (s ^ 2) ^ N * 1 := by
              rw [mul_one, mul_one]
              exact pow_le_pow_left₀ (mul_nonneg (hr_pos j₀).le (norm_nonneg _))
                (hρ_bound j₀) N
          _ = (s ^ 2) ^ N := mul_one _
      have hle1 : (s ^ N)⁻¹ * ‖gT N j₀ e‖ ≤ s ^ N := by
        calc (s ^ N)⁻¹ * ‖gT N j₀ e‖ ≤ (s ^ N)⁻¹ * (s ^ 2) ^ N :=
              mul_le_mul_of_nonneg_left hnorm_gT (by positivity)
          _ = s ^ N := by
              rw [← pow_mul, mul_comm 2 N, pow_mul, sq, ← mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero N hs_pos.ne'), one_mul]
      calc ((s ^ N)⁻¹ * ‖gT N j₀ e‖) ^ 2 ≤ (s ^ N) ^ 2 := by gcongr
        _ = (s ^ 2) ^ N := by rw [← pow_mul, mul_comm N 2, pow_mul]
    have hK_norm : ∀ j : Fin m, ‖(wj - u).snd j‖ ^ 2 ≤ (cTerm j ^ 2) ^ N := by
      intro j
      have h1 : (wj - u).snd j =
          Pi.single (M := fun _ : Fin m ↦ Ell2) j₀ e0Ell2 j - (WithLp.ofLp u).2 j := by
        change (WithLp.ofLp wj).2 j - (WithLp.ofLp u).2 j = _; simp [wj]
      rw [h1, hu_K j]
      by_cases hjj : j = j₀
      · subst hjj; simp [cTerm]
      · rw [ite_eq_right hjj, Pi.single_eq_of_ne hjj, zero_sub, norm_neg]
        dsimp [gS, cTerm]
        rw [dite_eq_right (Ne.symm hjj), ite_eq_right hjj]
        have hnorm_gS : ‖((rC j₀ • (↑(uS j j₀ (Ne.symm hjj))⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N)
            ((lp.unilateralShift ^ N) e0Ell2)‖ ≤ (r j₀ / (‖z j - z j₀‖ - r j)) ^ N := by
          calc ‖((rC j₀ • (↑(uS j j₀ (Ne.symm hjj))⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N)
                ((lp.unilateralShift ^ N) e0Ell2)‖
              ≤ ‖(rC j₀ • (↑(uS j j₀ (Ne.symm hjj))⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N‖ *
                  ‖(lp.unilateralShift ^ N) e0Ell2‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (r j₀ / (‖z j - z j₀‖ - r j)) ^ N * 1 := by
                rw [norm_unilateralShift_pow_apply, norm_e0Ell2]
                gcongr
                cases N with
                | zero => simp
                | succ k =>
                  exact (norm_pow_le' _ (Nat.succ_pos k)).trans
                    (pow_le_pow_left₀ (norm_nonneg _) (huS_le j j₀ (Ne.symm hjj)) _)
            _ = (r j₀ / (‖z j - z j₀‖ - r j)) ^ N := mul_one _
        calc ‖((rC j₀ • (↑(uS j j₀ (Ne.symm hjj))⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N)
              ((lp.unilateralShift ^ N) e0Ell2)‖ ^ 2
            ≤ ((r j₀ / (‖z j - z j₀‖ - r j)) ^ N) ^ 2 := by gcongr
          _ = ((r j₀ / (‖z j - z j₀‖ - r j)) ^ 2) ^ N := by
              rw [← pow_mul, mul_comm N 2, pow_mul]
    have hdist_sq : ‖wj - u‖ ^ 2 ≤ (s ^ 2) ^ N + ∑ j : Fin m, (cTerm j ^ 2) ^ N := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact add_le_add hH_norm (Finset.sum_le_sum fun j _ ↦ hK_norm j)
    calc ‖(M N).starProjection wj - wj‖
        = ‖wj - (M N).starProjection wj‖ := norm_sub_rev _ _
      _ ≤ ‖wj - u‖ := norm_sub_starProjection_le (M N) wj hu_mem
      _ = Real.sqrt (‖wj - u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((s ^ 2) ^ N + ∑ j : Fin m, (cTerm j ^ 2) ^ N) :=
          Real.sqrt_le_sqrt hdist_sq
  have hlim : Tendsto (fun N ↦ Real.sqrt ((s ^ 2) ^ N + ∑ j : Fin m, (cTerm j ^ 2) ^ N))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (s ^ 2) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg s) hs_lt
    have h2 : Tendsto (fun N : ℕ ↦ ∑ j : Fin m, (cTerm j ^ 2) ^ N) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum_real (Finset.univ : Finset (Fin m)) fun j _ ↦
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (cTerm j))
          (by nlinarith [hcTerm_nonneg j, hcTerm_lt j])
    have hadd : Tendsto (fun N : ℕ ↦ (s ^ 2) ^ N + ∑ j : Fin m, (cTerm j ^ 2) ^ N) atTop (𝓝 0) :=
      by simpa only [add_zero] using h1.add h2
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hadd
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

/-- **Voiculescu's Disk-Packing Self-Commutator Bound** for hyponormal operators: if `T` is
hyponormal on a complex Hilbert space with `‖T‖ ≤ R` (`0 < R`), `e` is a unit vector, and
`Metric.closedBall (z j) (r j)` (`0 < r j`) are finitely many pairwise disjoint closed disks
contained in `Metric.ball 0 R \ spectrum ℂ T`, then
`RCLike.re ⟪(T.adjoint * T - T * T.adjoint) e, e⟫_ℂ + ∑ j, r j ^ 2 ≤ R ^ 2`. -/
theorem IsHyponormal.re_inner_selfCommutator_add_sum_sq_le {T : H →L[ℂ] H} (hT : T.IsHyponormal)
    {e : H} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (hTR : ‖T‖ ≤ R)
    {m : ℕ} (z : Fin m → ℂ) (r : Fin m → ℝ)
    (hr_pos : ∀ j, 0 < r j)
    (hball : ∀ j, Metric.closedBall (z j) (r j) ⊆ Metric.ball (0 : ℂ) R \ spectrum ℂ T)
    (hdisj : Pairwise (Disjoint on fun j ↦ Metric.closedBall (z j) (r j))) :
    RCLike.re ⟪(T.adjoint * T - T * T.adjoint) e, e⟫_ℂ + ∑ j : Fin m, r j ^ 2 ≤ R ^ 2 := by
  classical
  have hspec_disj : ∀ j, Disjoint (Metric.closedBall (z j) (r j)) (spectrum ℂ T) := fun j ↦
    Set.disjoint_left.mpr fun w hw hspec ↦ (hball j hw).2 hspec
  have hzr_lt : ∀ j, ‖z j‖ + r j < R := fun j ↦
    norm_add_radius_lt_of_closedBall_subset_ball (hr_pos j) ((hball j).trans sdiff_subset)
  have hdist_lt : ∀ j l, j ≠ l → r j + r l < ‖z j - z l‖ := fun j l hjl ↦
    radius_add_lt_norm_sub_of_disjoint_closedBall (hr_pos j) (hr_pos l) (hdisj hjl)
  choose uT huT_eq huT_lt using fun j ↦
    isUnit_sub_and_norm_inv_lt_of_disjoint_spectrum hT (hr_pos j) (hspec_disj j)
  let S : Fin m → Ell2 →L[ℂ] Ell2 := fun j ↦ scaledShift (z j) (r j)
  choose uS huS_eq huS_le using fun (j l : Fin m) (hlj : l ≠ j) ↦
    isUnit_scaledShift_sub_and_norm_inv_le (hr_pos j) (hr_pos l) (hdist_lt j l hlj.symm)
  let Ttilde : DirectSumSpace H m →L[ℂ] DirectSumSpace H m := directSumOp T S
  have hTtilde_hyp : Ttilde.IsHyponormal :=
    directSumOp_isHyponormal hT fun j ↦ isHyponormal_scaledShift (z j) (r j)
  have hTtilde_norm : ‖Ttilde‖ ≤ R :=
    directSumOp_norm_le T S hR.le hTR fun j ↦
      (norm_scaledShift_le (z j) (hr_pos j).le).trans (hzr_lt j).le
  have hρ_exists : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ j : Fin m, r j * ‖(↑(uT j)⁻¹ : H →L[ℂ] H)‖ ≤ ρ := by
    let vals : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin m ↦
      r j * ‖(↑(uT j)⁻¹ : H →L[ℂ] H)‖)
    have hne : vals.Nonempty := Finset.insert_nonempty _ _
    refine ⟨vals.max' hne, lt_of_lt_of_le (by norm_num)
      (Finset.le_max' vals _ (Finset.mem_insert_self _ _)), ?_, fun j ↦
        Finset.le_max' vals _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))⟩
    refine (Finset.max'_lt_iff vals hne).mpr fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
      exact huT_lt j
  obtain ⟨ρ, hρ_pos, hρ_lt, hρ_bound⟩ := hρ_exists
  let s : ℝ := Real.sqrt ρ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hρ_pos
  have hs_sq : s ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  let w : Option (Fin m) → DirectSumSpace H m := fun i ↦
    match i with
    | none => WithLp.toLp 2 (e, 0)
    | some j => WithLp.toLp 2 (0, WithLp.toLp 2 (Pi.single j e0Ell2))
  have hw : Orthonormal ℂ w := orthonormal_directSum_basis he
  let v : ℕ → DirectSumSpace H m := fun N ↦
    WithLp.toLp 2 (
      ((List.finRange m).map (fun j ↦ ((r j : ℂ) • (↑(uT j)⁻¹ : H →L[ℂ] H)) ^ N)).prod e,
      WithLp.toLp 2 fun j ↦ (s ^ N : ℂ) •
        (((List.finRange m).erase j).map (fun l ↦
          if h : l = j then (1 : Ell2 →L[ℂ] Ell2)
          else ((r l : ℂ) • (↑(uS j l h)⁻¹ : Ell2 →L[ℂ] Ell2)) ^ N)).prod e0Ell2)
  let M : ℕ → Submodule ℂ (DirectSumSpace H m) := fun N ↦
    Submodule.span ℂ (Set.range fun k : Fin (m * N + 1) ↦ (Ttilde ^ (k : ℕ)) (v N))
  have : ∀ N, (M N).HasOrthogonalProjection := fun N ↦ by
    have : FiniteDimensional ℂ (M N) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have : CompleteSpace (M N) := FiniteDimensional.completeSpace ℂ (M N)
    exact Submodule.HasOrthogonalProjection.ofCompleteSpace (M N)
  have hM_mem : ∀ N (p : Polynomial ℂ), p.natDegree ≤ m * N →
      Polynomial.aeval Ttilde p (v N) ∈ M N := fun N _ hp ↦
    aeval_mem_krylov Ttilde (v N) hp
  have hproj : ∀ i : Option (Fin m),
      Tendsto (fun N ↦ (M N).starProjection (w i)) atTop (𝓝 (w i)) := fun i ↦ by
    cases i with
    | none =>
      exact tendsto_starProjection_krylov_none z r hr_pos uT huT_eq uS huS_eq hs_pos
        (by rw [hs_sq]; exact hρ_lt) v (fun _ ↦ rfl) M hM_mem
    | some j₀ =>
      exact tendsto_starProjection_krylov_some he z r hr_pos hdist_lt uT huT_eq uS huS_eq huS_le
        hs_pos (by rw [hs_sq]; exact hρ_lt) (by rw [hs_sq]; exact hρ_bound)
        v (fun _ ↦ rfl) M hM_mem j₀
  let Dtilde : DirectSumSpace H m →L[ℂ] DirectSumSpace H m :=
    Ttilde.adjoint * Ttilde - Ttilde * Ttilde.adjoint
  have hsum_tendsto :
      Tendsto (fun N ↦ ∑ i : Option (Fin m),
          RCLike.re ⟪Dtilde ((M N).starProjection (w i)), (M N).starProjection (w i)⟫_ℂ)
        atTop (𝓝 (∑ i : Option (Fin m), RCLike.re ⟪Dtilde (w i), w i⟫_ℂ)) :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦
      ((Complex.continuous_re.comp (Dtilde.continuous.inner continuous_id)).tendsto (w i)).comp
        (hproj i)
  have hlim_le : ∑ i : Option (Fin m), RCLike.re ⟪Dtilde (w i), w i⟫_ℂ ≤ R ^ 2 :=
    le_of_tendsto hsum_tendsto (Eventually.of_forall fun N ↦
      (IsHyponormal.sum_re_inner_selfCommutator_starProjection_krylov_le hTtilde_hyp
        (v N) (m * N) (M := M N) rfl hw).trans (pow_le_pow_left₀ (norm_nonneg _) hTtilde_norm 2))
  have hDtilde_eq : Dtilde = directSumOp (T.adjoint * T - T * T.adjoint)
      (fun j ↦ (S j).adjoint * S j - S j * (S j).adjoint) := by
    dsimp [Dtilde, Ttilde]
    rw [directSumOp_adjoint, directSumOp_mul, directSumOp_mul, directSumOp_sub]
  have hsum_eval : ∑ i : Option (Fin m), RCLike.re ⟪Dtilde (w i), w i⟫_ℂ =
      RCLike.re ⟪(T.adjoint * T - T * T.adjoint) e, e⟫_ℂ + ∑ j : Fin m, r j ^ 2 := by
    rw [Fintype.sum_option, hDtilde_eq]
    congr 1
    · simp [w, directSumOp_apply, WithLp.prod_inner_apply]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, directSumOp_apply, WithLp.prod_inner_apply, map_zero, inner_zero_left,
        zero_add, PiLp.inner_apply, RCLike.re_eq_complex_re]
      rw [Complex.re_sum, Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same]
        exact re_inner_selfCommutator_scaledShift_e0 (z j) (r j)
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
  linarith

end VoiculescuEstimate

section Witness

/-- Non-vacuity witness for `IsHyponormal.re_inner_selfCommutator_add_sum_sq_le` and
`isUnit_sub_and_norm_inv_lt_of_disjoint_spectrum`: the unilateral shift on `ℓ²(ℕ)` together with
the single disk `Metric.closedBall (2 : ℂ) (1 / 2) ⊆ Metric.ball 0 3 \ spectrum ℂ unilateralShift`
satisfies all hypotheses simultaneously. -/
theorem unilateralShift_voiculescu_packing_example :
    ∃ (e : lp (fun _ : ℕ ↦ ℂ) 2) (z : Fin 1 → ℂ) (r : Fin 1 → ℝ),
      lp.unilateralShift.IsHyponormal ∧
      ‖e‖ = 1 ∧
      ‖lp.unilateralShift‖ ≤ (3 : ℝ) ∧
      (∀ j, 0 < r j) ∧
      (∀ j, Metric.closedBall (z j) (r j) ⊆
        Metric.ball (0 : ℂ) 3 \ spectrum ℂ lp.unilateralShift) ∧
      Pairwise (Disjoint on fun j ↦ Metric.closedBall (z j) (r j)) := by
  refine ⟨e0Ell2, fun _ ↦ (2 : ℂ), fun _ ↦ (1 / 2 : ℝ),
    isHyponormal_lp_unilateralShift, norm_e0Ell2,
    norm_unilateralShift_le_one.trans (by norm_num),
    fun _ ↦ by norm_num, ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  intro _ w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖w‖ ≤ ‖w - 2‖ + ‖(2 : ℂ)‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - 2) (2 : ℂ)
    linarith
  · intro hspec
    have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
      ⟨⟨e0Ell2, 0, fun h0 ↦ by simpa [norm_e0Ell2] using congrArg norm h0⟩⟩
    have hle : ‖w‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hspec).trans norm_unilateralShift_le_one
    have hrev : ‖(2 : ℂ)‖ - ‖w‖ ≤ ‖w - 2‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le (2 : ℂ) w
    linarith

end Witness

end PaperLib.ContinuousLinearMap
