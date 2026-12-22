module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Root Sets of Power Series with Constrained Coefficients

This module develops the basic theory of root sets of power series with constrained coefficients on
the open unit disc `Metric.ball (0 : ℂ) 1`, together with Bousch's outer annulus theorem for the
ternary alphabet `{-1, 0, 1}`.

## Main declarations

* `ConstrainedPowerSeries.sigmaSet`, `ConstrainedPowerSeries.unitSigmaSet`,
  `ConstrainedPowerSeries.polySigmaSet`: constrained power series, unit-leading power series, and
  polynomial root sets on the open unit disc.
* `ConstrainedPowerSeries.summable_powerSeries_of_isBounded`,
  `ConstrainedPowerSeries.differentiableOn_tsum_pow_of_isBounded`,
  `ConstrainedPowerSeries.norm_tsum_pow_sub_partialSum_le`: absolute convergence, holomorphy, and
  uniform tail bounds for bounded-coefficient power series.
* `ConstrainedPowerSeries.sigmaSet_smul_eq`, `ConstrainedPowerSeries.neg_mem_sigmaSet_iff`,
  `ConstrainedPowerSeries.conj_mem_sigmaSet_iff`,
  `ConstrainedPowerSeries.polySigmaSet_subset_sigmaSet`: scaling, negation, conjugation, and
  periodic polynomial embedding invariances.
* `ConstrainedPowerSeries.exists_eventually_root_partialSum_of_tsum_eq_zero`,
  `ConstrainedPowerSeries.isCompact_sigmaSet_inter_closedBall`,
  `ConstrainedPowerSeries.isCompact_unitSigmaSet_inter_closedBall`,
  `ConstrainedPowerSeries.sigmaSet_eq_ball_inter_closure_polySigmaSet`: Hurwitz approximation by
  polynomial partial sums, compactness on closed subdiscs, relative closedness in the unit disc,
  and Hurwitz polynomial closure for finite alphabets.
* `ConstrainedPowerSeries.ternaryAlphabet`,
  `ConstrainedPowerSeries.bousch_ternary_annulus_subset_unitSigmaSet`: Bousch's outer annulus
  theorem showing
  `{z : ℂ | (Real.sqrt 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ unitSigmaSet ({-1, 0, 1} : Set ℂ)`.

## References

* Jacob Kewarth, *On the Rigidity of the Roots of Power Series with Constrained Coefficients*,
  arXiv:2505.18317 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Pointwise

namespace ConstrainedPowerSeries

section RootSets

/-- The constrained power series root set $\Sigma_S \subseteq \mathbb{D}$ consisting of all
`z ∈ Metric.ball (0 : ℂ) 1` at which some convergent power series `∑' j, p j * z ^ j` with
coefficients `p j ∈ S` and `p 0 ≠ 0` vanishes. -/
def sigmaSet (S : Set ℂ) : Set ℂ :=
  {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧ p 0 ≠ 0 ∧
    Summable (fun j ↦ p j * z ^ j) ∧ ∑' j, p j * z ^ j = 0}

/-- Definitional equation for `ConstrainedPowerSeries.sigmaSet`. -/
theorem sigmaSet_def (S : Set ℂ) :
    sigmaSet S = {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧
      p 0 ≠ 0 ∧ Summable (fun j ↦ p j * z ^ j) ∧ ∑' j, p j * z ^ j = 0} :=
  rfl

/-- Membership characterization for `ConstrainedPowerSeries.sigmaSet`. -/
theorem mem_sigmaSet {S : Set ℂ} {z : ℂ} :
    z ∈ sigmaSet S ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧
      p 0 ≠ 0 ∧ Summable (fun j ↦ p j * z ^ j) ∧ ∑' j, p j * z ^ j = 0 :=
  Iff.rfl

/-- The unit-leading constrained power series root set $\Sigma_S^1 \subseteq \mathbb{D}$
consisting of all `z ∈ Metric.ball (0 : ℂ) 1` at which some convergent power series
`∑' j, p j * z ^ j` with coefficients `p j ∈ S` and `p 0 = 1` vanishes. -/
def unitSigmaSet (S : Set ℂ) : Set ℂ :=
  {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧ p 0 = 1 ∧
    Summable (fun j ↦ p j * z ^ j) ∧ ∑' j, p j * z ^ j = 0}

/-- Definitional equation for `ConstrainedPowerSeries.unitSigmaSet`. -/
theorem unitSigmaSet_def (S : Set ℂ) :
    unitSigmaSet S = {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧
      p 0 = 1 ∧ Summable (fun j ↦ p j * z ^ j) ∧ ∑' j, p j * z ^ j = 0} :=
  rfl

/-- Membership characterization for `ConstrainedPowerSeries.unitSigmaSet`. -/
theorem mem_unitSigmaSet {S : Set ℂ} {z : ℂ} :
    z ∈ unitSigmaSet S ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧
      p 0 = 1 ∧ Summable (fun j ↦ p j * z ^ j) ∧ ∑' j, p j * z ^ j = 0 :=
  Iff.rfl

/-- The constrained polynomial root set $\Sigma_S^{(\mathrm{fin})} \subseteq \mathbb{D}$
consisting of all `z ∈ Metric.ball (0 : ℂ) 1` at which some polynomial
`∑ j ∈ Finset.range (n + 1), p j * z ^ j` with `p j ∈ S` (`j ≤ n`) and `p 0 ≠ 0` vanishes. -/
def polySigmaSet (S : Set ℂ) : Set ℂ :=
  {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ (n : ℕ) (p : ℕ → ℂ), (∀ j ≤ n, p j ∈ S) ∧
    p 0 ≠ 0 ∧ ∑ j ∈ Finset.range (n + 1), p j * z ^ j = 0}

/-- Definitional equation for `ConstrainedPowerSeries.polySigmaSet`. -/
theorem polySigmaSet_def (S : Set ℂ) :
    polySigmaSet S = {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ (n : ℕ) (p : ℕ → ℂ),
      (∀ j ≤ n, p j ∈ S) ∧ p 0 ≠ 0 ∧ ∑ j ∈ Finset.range (n + 1), p j * z ^ j = 0} :=
  rfl

/-- Membership characterization for `ConstrainedPowerSeries.polySigmaSet`. -/
theorem mem_polySigmaSet {S : Set ℂ} {z : ℂ} :
    z ∈ polySigmaSet S ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ (n : ℕ) (p : ℕ → ℂ),
      (∀ j ≤ n, p j ∈ S) ∧ p 0 ≠ 0 ∧ ∑ j ∈ Finset.range (n + 1), p j * z ^ j = 0 :=
  Iff.rfl

end RootSets

section BoundedSeries

/-- Every sequence with norms bounded by a constant `M` yields an absolutely summable power series
on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_norm_powerSeries_of_norm_le {p : ℕ → ℂ} {M : ℝ} (hM : ∀ j, ‖p j‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun j ↦ ‖p j * z ^ j‖) := by
  have hgeom : Summable (fun j : ℕ ↦ M * ‖z‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hM j) (pow_nonneg (norm_nonneg z) j)

/-- Every sequence with norms bounded by a constant `M` yields a summable power series on
`Metric.ball (0 : ℂ) 1`. -/
theorem summable_powerSeries_of_norm_le {p : ℕ → ℂ} {M : ℝ} (hM : ∀ j, ‖p j‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun j ↦ p j * z ^ j) :=
  (summable_norm_powerSeries_of_norm_le hM hz).of_norm

/-- Extract a uniform nonnegative norm bound from `Bornology.IsBounded S`. -/
theorem exists_nonneg_norm_le_of_isBounded {S : Set ℂ} (hS : Bornology.IsBounded S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ S, ‖s‖ ≤ M := by
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hS
  refine ⟨max r 0, le_max_right r 0, fun s hs ↦ ?_⟩
  exact (mem_closedBall_zero_iff.mp (hr hs)).trans (le_max_left r 0)

/-- When `S` is bounded, every coefficient sequence `p : ℕ → ℂ` with values in `S` gives an
absolutely summable power series inside `Metric.ball (0 : ℂ) 1`. -/
theorem summable_powerSeries_of_isBounded {S : Set ℂ} (hS : Bornology.IsBounded S)
    {p : ℕ → ℂ} (hp : ∀ j, p j ∈ S) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j ↦ p j * z ^ j) := by
  obtain ⟨M, -, hM⟩ := exists_nonneg_norm_le_of_isBounded hS
  exact summable_powerSeries_of_norm_le (fun j ↦ hM _ (hp j)) hz

/-- Simplified membership characterization for `sigmaSet S` when `S` is bounded. -/
theorem mem_sigmaSet_iff_of_isBounded {S : Set ℂ} (hS : Bornology.IsBounded S) {z : ℂ} :
    z ∈ sigmaSet S ↔ ‖z‖ < 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧ p 0 ≠ 0 ∧
      ∑' j, p j * z ^ j = 0 := by
  simp only [mem_sigmaSet, mem_ball_zero_iff]
  refine ⟨fun ⟨hz, p, hp, hp0, _, hsum⟩ ↦ ⟨hz, p, hp, hp0, hsum⟩,
    fun ⟨hz, p, hp, hp0, hsum⟩ ↦ ⟨hz, p, hp, hp0,
      summable_powerSeries_of_isBounded hS hp hz, hsum⟩⟩

/-- Simplified membership characterization for `unitSigmaSet S` when `S` is bounded. -/
theorem mem_unitSigmaSet_iff_of_isBounded {S : Set ℂ} (hS : Bornology.IsBounded S) {z : ℂ} :
    z ∈ unitSigmaSet S ↔ ‖z‖ < 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧ p 0 = 1 ∧
      ∑' j, p j * z ^ j = 0 := by
  simp only [mem_unitSigmaSet, mem_ball_zero_iff]
  refine ⟨fun ⟨hz, p, hp, hp0, _, hsum⟩ ↦ ⟨hz, p, hp, hp0, hsum⟩,
    fun ⟨hz, p, hp, hp0, hsum⟩ ↦ ⟨hz, p, hp, hp0,
      summable_powerSeries_of_isBounded hS hp hz, hsum⟩⟩

/-- Value of a power series at `0` equals its constant coefficient `p 0`. -/
@[scoped simp]
theorem tsum_pow_at_zero (p : ℕ → ℂ) : (∑' j, p j * (0 : ℂ) ^ j) = p 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

/-- Uniform tail estimate for power series with uniformly bounded coefficients: if `∀ j, ‖p j‖ ≤ M`,
`0 ≤ M`, `‖z‖ ≤ R`, and `R < 1`, then
`‖(∑' j, p j * z ^ j) - ∑ j ∈ Finset.range (n + 1), p j * z ^ j‖ ≤ M * R ^ (n + 1) / (1 - R)`. -/
theorem norm_tsum_pow_sub_partialSum_le {p : ℕ → ℂ} {M R : ℝ}
    (hM : ∀ j, ‖p j‖ ≤ M) (hM0 : 0 ≤ M) {z : ℂ} (hzR : ‖z‖ ≤ R) (hR : R < 1) (n : ℕ) :
    ‖(∑' j, p j * z ^ j) - ∑ j ∈ Finset.range (n + 1), p j * z ^ j‖ ≤
      M * R ^ (n + 1) / (1 - R) := by
  have hz1 : ‖z‖ < 1 := hzR.trans_lt hR
  have hsum : Summable (fun j ↦ p j * z ^ j) := summable_powerSeries_of_norm_le hM hz1
  have hle : ∀ j, ‖p j * z ^ j‖ ≤ M * R ^ j := fun j ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hM j) (pow_le_pow_left₀ (norm_nonneg z) hzR j)
      (pow_nonneg (norm_nonneg z) j) hM0
  rw [norm_sub_rev]
  exact norm_sub_le_of_geometric_bound_of_hasSum hR hle hsum.hasSum (n + 1)

/-- Partial sums of a uniformly bounded power series converge uniformly on every closed subdisc
`Metric.closedBall (0 : ℂ) R` (`R < 1`). -/
theorem tendstoUniformlyOn_partialSum_of_norm_le {p : ℕ → ℂ} {M R : ℝ}
    (hM : ∀ j, ‖p j‖ ≤ M) (hR : R < 1) :
    TendstoUniformlyOn (fun N z ↦ ∑ j ∈ Finset.range N, p j * z ^ j)
      (fun z ↦ ∑' j, p j * z ^ j) atTop (Metric.closedBall (0 : ℂ) R) := by
  rcases lt_or_ge R 0 with hRneg | hR0
  · rw [Metric.closedBall_eq_empty.mpr hRneg]
    exact tendstoUniformlyOn_empty
  have hgeom : Summable (fun j : ℕ ↦ M * R ^ j) :=
    (summable_geometric_of_lt_one hR0 hR).mul_left M
  refine tendstoUniformlyOn_tsum_nat hgeom fun j z hz ↦ ?_
  rw [norm_mul, norm_pow]
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hM0 : 0 ≤ M := (norm_nonneg (p 0)).trans (hM 0)
  exact mul_le_mul (hM j) (pow_le_pow_left₀ (norm_nonneg z) hzR j)
    (pow_nonneg (norm_nonneg z) j) hM0

/-- A power series with bounded coefficients defines a holomorphic function on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_tsum_pow_of_norm_le {p : ℕ → ℂ} {M : ℝ} (hM : ∀ j, ‖p j‖ ≤ M) :
    DifferentiableOn ℂ (fun z ↦ ∑' j, p j * z ^ j) (Metric.ball (0 : ℂ) 1) := by
  refine TendstoLocallyUniformlyOn.differentiableOn
    (F := fun N z ↦ ∑ j ∈ Finset.range N, p j * z ^ j) (φ := (atTop : Filter ℕ)) ?_ ?_
    isOpen_ball
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hK hKc ↦ ?_
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀, hzmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      have hzmax_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hK hz₀)
      refine (tendstoUniformlyOn_partialSum_of_norm_le hM hzmax_lt).mono fun z hz ↦ ?_
      exact mem_closedBall_zero_iff.mpr (hzmax hz)
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      exact tendstoUniformlyOn_empty
  · refine Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun j _ ↦ ?_
    exact ((differentiable_id.pow j).const_mul (p j)).differentiableOn

/-- A power series with coefficients in a bounded set `S` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_tsum_pow_of_isBounded {S : Set ℂ} (hS : Bornology.IsBounded S)
    {p : ℕ → ℂ} (hp : ∀ j, p j ∈ S) :
    DifferentiableOn ℂ (fun z ↦ ∑' j, p j * z ^ j) (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨M, -, hM⟩ := exists_nonneg_norm_le_of_isBounded hS
  exact differentiableOn_tsum_pow_of_norm_le fun j ↦ hM _ (hp j)

end BoundedSeries

section BasicClosure

/-- `sigmaSet S` is contained in the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem sigmaSet_subset_ball (S : Set ℂ) : sigmaSet S ⊆ Metric.ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

/-- `unitSigmaSet S` is contained in `sigmaSet S`. -/
theorem unitSigmaSet_subset_sigmaSet (S : Set ℂ) : unitSigmaSet S ⊆ sigmaSet S := by
  rintro z ⟨hz, p, hp, hp0, hsum, hroot⟩
  exact ⟨hz, p, hp, hp0 ▸ one_ne_zero, hsum, hroot⟩

/-- `0` never belongs to `sigmaSet S`. -/
theorem zero_notMem_sigmaSet (S : Set ℂ) : (0 : ℂ) ∉ sigmaSet S := by
  rintro ⟨_, p, _, hp0, _, hsum⟩
  rw [tsum_pow_at_zero] at hsum
  exact hp0 hsum

/-- `0` never belongs to `unitSigmaSet S`. -/
theorem zero_notMem_unitSigmaSet (S : Set ℂ) : (0 : ℂ) ∉ unitSigmaSet S :=
  fun h ↦ zero_notMem_sigmaSet S (unitSigmaSet_subset_sigmaSet S h)

/-- `0` never belongs to `polySigmaSet S`. -/
theorem zero_notMem_polySigmaSet (S : Set ℂ) : (0 : ℂ) ∉ polySigmaSet S := by
  rintro ⟨_, n, p, _, hp0, hsum⟩
  have hval : ∑ j ∈ Finset.range (n + 1), p j * (0 : ℂ) ^ j = p 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [zero_pow hj0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
  rw [hval] at hsum
  exact hp0 hsum

/-- Monotonicity of `sigmaSet` in the coefficient alphabet. -/
theorem sigmaSet_mono {S T : Set ℂ} (hST : S ⊆ T) : sigmaSet S ⊆ sigmaSet T := by
  rintro z ⟨hz, p, hp, hp0, hsum, hroot⟩
  exact ⟨hz, p, fun j ↦ hST (hp j), hp0, hsum, hroot⟩

/-- Monotonicity of `unitSigmaSet` in the coefficient alphabet. -/
theorem unitSigmaSet_mono {S T : Set ℂ} (hST : S ⊆ T) : unitSigmaSet S ⊆ unitSigmaSet T := by
  rintro z ⟨hz, p, hp, hp0, hsum, hroot⟩
  exact ⟨hz, p, fun j ↦ hST (hp j), hp0, hsum, hroot⟩

/-- Monotonicity of `polySigmaSet` in the coefficient alphabet. -/
theorem polySigmaSet_mono {S T : Set ℂ} (hST : S ⊆ T) : polySigmaSet S ⊆ polySigmaSet T := by
  rintro z ⟨hz, n, p, hp, hp0, hroot⟩
  exact ⟨hz, n, p, fun j hj ↦ hST (hp j hj), hp0, hroot⟩

/-- Scaling the coefficient alphabet by a nonzero complex scalar preserves `sigmaSet`. -/
theorem sigmaSet_image_mul_eq (S : Set ℂ) {c : ℂ} (hc : c ≠ 0) :
    sigmaSet ((c * ·) '' S) = sigmaSet S := by
  ext z
  simp only [mem_sigmaSet]
  constructor
  · rintro ⟨hz, p, hp, hp0, hsum, hroot⟩
    choose q hqmem hqeq using hp
    refine ⟨hz, q, hqmem, ?_, ?_, ?_⟩
    · intro hq0
      apply hp0
      have h0 := hqeq 0
      dsimp only at h0
      rw [← h0, hq0, mul_zero]
    · have hmul : (fun j ↦ q j * z ^ j) = fun j ↦ c⁻¹ * (p j * z ^ j) := by
        ext j
        have hj := hqeq j
        dsimp only at hj
        rw [← hj, mul_assoc, inv_mul_cancel_left₀ hc]
      rw [hmul]
      exact hsum.mul_left c⁻¹
    · have hmul : (fun j ↦ q j * z ^ j) = fun j ↦ c⁻¹ * (p j * z ^ j) := by
        ext j
        have hj := hqeq j
        dsimp only at hj
        rw [← hj, mul_assoc, inv_mul_cancel_left₀ hc]
      rw [hmul, tsum_mul_left, hroot, mul_zero]
  · rintro ⟨hz, p, hp, hp0, hsum, hroot⟩
    refine ⟨hz, fun j ↦ c * p j, fun j ↦ ⟨p j, hp j, rfl⟩, mul_ne_zero hc hp0, ?_, ?_⟩
    · simpa only [mul_assoc] using hsum.mul_left c
    · simp only [mul_assoc, tsum_mul_left, hroot, mul_zero]

/-- Pointwise scalar multiplication of `S` by a nonzero scalar preserves `sigmaSet`. -/
theorem sigmaSet_smul_eq (S : Set ℂ) {c : ℂ} (hc : c ≠ 0) : sigmaSet (c • S) = sigmaSet S := by
  simpa only [← Set.image_smul, smul_eq_mul] using sigmaSet_image_mul_eq S hc

/-- Scaling the coefficient alphabet by a nonzero complex scalar preserves `polySigmaSet`. -/
theorem polySigmaSet_image_mul_eq (S : Set ℂ) {c : ℂ} (hc : c ≠ 0) :
    polySigmaSet ((c * ·) '' S) = polySigmaSet S := by
  ext z
  simp only [mem_polySigmaSet]
  constructor
  · rintro ⟨hz, n, p, hp, hp0, hroot⟩
    have hq : ∀ j ≤ n, ∃ q ∈ S, c * q = p j := fun j hj ↦ hp j hj
    choose! q hqmem hqeq using hq
    refine ⟨hz, n, fun j ↦ if j ≤ n then q j else 0, fun j hj ↦ ?_, ?_, ?_⟩
    · simp only [hj, ↓reduceIte]
      exact hqmem j hj
    · have h0 : 0 ≤ n := Nat.zero_le n
      simp only [h0, ↓reduceIte]
      intro hq0
      apply hp0
      rw [← hqeq 0 h0, hq0, mul_zero]
    · have hsum_eq :
          ∑ j ∈ Finset.range (n + 1), (if j ≤ n then q j else 0) * z ^ j =
            c⁻¹ * ∑ j ∈ Finset.range (n + 1), p j * z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [hjn, ↓reduceIte]
        rw [← hqeq j hjn, mul_assoc, inv_mul_cancel_left₀ hc]
      rw [hsum_eq, hroot, mul_zero]
  · rintro ⟨hz, n, p, hp, hp0, hroot⟩
    refine ⟨hz, n, fun j ↦ c * p j, fun j hj ↦ ⟨p j, hp j hj, rfl⟩,
      mul_ne_zero hc hp0, ?_⟩
    have hsum_eq :
        ∑ j ∈ Finset.range (n + 1), (c * p j) * z ^ j =
          c * ∑ j ∈ Finset.range (n + 1), p j * z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_eq, hroot, mul_zero]

/-- If `S = -S` and a convergent series with coefficients in `S` has leading coefficient
`p 0 ∈ ({-1, 1} : Set ℂ)`, then its zero lies in `unitSigmaSet S`. -/
theorem mem_unitSigmaSet_of_lead_pm_one {S : Set ℂ} (hneg : -S = S) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) {p : ℕ → ℂ} (hp : ∀ j, p j ∈ S)
    (hp0 : p 0 ∈ ({-1, 1} : Set ℂ)) (hsum : Summable (fun j ↦ p j * z ^ j))
    (hroot : ∑' j, p j * z ^ j = 0) : z ∈ unitSigmaSet S := by
  have hmem : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by
    rw [← hneg]
    exact Set.neg_mem_neg.mpr hs
  rcases hp0 with h0 | h0
  · refine ⟨hz, fun j ↦ -(p j), fun j ↦ hmem _ (hp j), ?_, ?_, ?_⟩
    · simp [h0]
    · simpa only [neg_mul] using hsum.neg
    · simp only [neg_mul, tsum_neg, hroot, neg_zero]
  · exact ⟨hz, p, hp, h0, hsum, hroot⟩

private lemma neg_one_pow_mul_neg_pow (c w : ℂ) (j : ℕ) :
    ((-1 : ℂ) ^ j * c) * (-w) ^ j = c * w ^ j := by
  rw [neg_pow w j]
  calc ((-1 : ℂ) ^ j * c) * ((-1 : ℂ) ^ j * w ^ j)
      = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (c * w ^ j) := by ring
    _ = ((-1 * -1 : ℂ) ^ j) * (c * w ^ j) := by rw [← mul_pow]
    _ = c * w ^ j := by norm_num

private lemma neg_one_pow_mul_mem {S : Set ℂ} (hneg : -S = S) {c : ℂ} (hc : c ∈ S) (j : ℕ) :
    (-1 : ℂ) ^ j * c ∈ S := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simpa only [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] using hc
  · have hnc : -c ∈ S := by
      rw [← hneg]
      exact Set.neg_mem_neg.mpr hc
    simpa only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul] using hnc

/-- If `-S = S`, then `sigmaSet S` is invariant under negation `z ↦ -z`. -/
theorem neg_mem_sigmaSet_iff {S : Set ℂ} (hneg : -S = S) {z : ℂ} :
    -z ∈ sigmaSet S ↔ z ∈ sigmaSet S := by
  have aux : ∀ w : ℂ, w ∈ sigmaSet S → -w ∈ sigmaSet S := by
    rintro w ⟨hw, p, hp, hp0, hsum, hroot⟩
    have heq : (fun j ↦ ((-1 : ℂ) ^ j * p j) * (-w) ^ j) = fun j ↦ p j * w ^ j :=
      funext fun j ↦ neg_one_pow_mul_neg_pow (p j) w j
    refine ⟨by simpa only [mem_ball_zero_iff, norm_neg] using hw,
      fun j ↦ (-1 : ℂ) ^ j * p j, fun j ↦ neg_one_pow_mul_mem hneg (hp j) j,
      by simpa only [pow_zero, one_mul] using hp0, heq ▸ hsum, heq ▸ hroot⟩
  exact ⟨fun h ↦ by simpa only [neg_neg] using aux (-z) h, aux z⟩

/-- If `-S = S`, then `unitSigmaSet S` is invariant under negation `z ↦ -z`. -/
theorem neg_mem_unitSigmaSet_iff {S : Set ℂ} (hneg : -S = S) {z : ℂ} :
    -z ∈ unitSigmaSet S ↔ z ∈ unitSigmaSet S := by
  have aux : ∀ w : ℂ, w ∈ unitSigmaSet S → -w ∈ unitSigmaSet S := by
    rintro w ⟨hw, p, hp, hp0, hsum, hroot⟩
    have heq : (fun j ↦ ((-1 : ℂ) ^ j * p j) * (-w) ^ j) = fun j ↦ p j * w ^ j :=
      funext fun j ↦ neg_one_pow_mul_neg_pow (p j) w j
    refine ⟨by simpa only [mem_ball_zero_iff, norm_neg] using hw,
      fun j ↦ (-1 : ℂ) ^ j * p j, fun j ↦ neg_one_pow_mul_mem hneg (hp j) j,
      by simpa only [pow_zero, one_mul] using hp0, heq ▸ hsum, heq ▸ hroot⟩
  exact ⟨fun h ↦ by simpa only [neg_neg] using aux (-z) h, aux z⟩

/-- If `-S = S`, then `polySigmaSet S` is invariant under negation `z ↦ -z`. -/
theorem neg_mem_polySigmaSet_iff {S : Set ℂ} (hneg : -S = S) {z : ℂ} :
    -z ∈ polySigmaSet S ↔ z ∈ polySigmaSet S := by
  have aux : ∀ w : ℂ, w ∈ polySigmaSet S → -w ∈ polySigmaSet S := by
    rintro w ⟨hw, n, p, hp, hp0, hroot⟩
    refine ⟨by simpa only [mem_ball_zero_iff, norm_neg] using hw,
      n, fun j ↦ (-1 : ℂ) ^ j * p j, fun j hj ↦ neg_one_pow_mul_mem hneg (hp j hj) j,
      by simpa only [pow_zero, one_mul] using hp0, ?_⟩
    have hsum : ∑ j ∈ Finset.range (n + 1), ((-1 : ℂ) ^ j * p j) * (-w) ^ j =
        ∑ j ∈ Finset.range (n + 1), p j * w ^ j :=
      Finset.sum_congr rfl fun j _ ↦ neg_one_pow_mul_neg_pow (p j) w j
    rw [hsum, hroot]
  exact ⟨fun h ↦ by simpa only [neg_neg] using aux (-z) h, aux z⟩

/-- Complex conjugation commutes with real-coefficient power series. -/
theorem tsum_ofReal_mul_conj (p : ℕ → ℝ) (z : ℂ) :
    (∑' j, (p j : ℂ) * (starRingEnd ℂ z) ^ j) = starRingEnd ℂ (∑' j, (p j : ℂ) * z ^ j) := by
  have hconj : (fun j ↦ (p j : ℂ) * (starRingEnd ℂ z) ^ j) =
      fun j ↦ star ((p j : ℂ) * z ^ j) := by
    ext j
    rw [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal]
  rw [hconj, ← tsum_star, Complex.star_def]

/-- If `∀ s ∈ S, starRingEnd ℂ s = s`, then `sigmaSet S` is invariant under complex conjugation. -/
theorem conj_mem_sigmaSet_iff {S : Set ℂ} (hreal : ∀ s ∈ S, starRingEnd ℂ s = s) {z : ℂ} :
    starRingEnd ℂ z ∈ sigmaSet S ↔ z ∈ sigmaSet S := by
  have aux : ∀ w : ℂ, w ∈ sigmaSet S → starRingEnd ℂ w ∈ sigmaSet S := by
    rintro w ⟨hw, p, hp, hp0, hsum, hroot⟩
    have hconj : (fun j ↦ p j * (starRingEnd ℂ w) ^ j) = fun j ↦ star (p j * w ^ j) := by
      ext j
      rw [Complex.star_def, map_mul, map_pow, hreal _ (hp j)]
    refine ⟨by simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw,
      p, hp, hp0, hconj ▸ hsum.star, ?_⟩
    rw [hconj, ← tsum_star, hroot, star_zero]
  exact ⟨fun h ↦ by simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply,
    Complex.conj_conj] using aux (starRingEnd ℂ z) h, aux z⟩

/-- If `∀ s ∈ S, starRingEnd ℂ s = s`, then `unitSigmaSet S` is invariant under complex
conjugation. -/
theorem conj_mem_unitSigmaSet_iff {S : Set ℂ} (hreal : ∀ s ∈ S, starRingEnd ℂ s = s) {z : ℂ} :
    starRingEnd ℂ z ∈ unitSigmaSet S ↔ z ∈ unitSigmaSet S := by
  have aux : ∀ w : ℂ, w ∈ unitSigmaSet S → starRingEnd ℂ w ∈ unitSigmaSet S := by
    rintro w ⟨hw, p, hp, hp0, hsum, hroot⟩
    have hconj : (fun j ↦ p j * (starRingEnd ℂ w) ^ j) = fun j ↦ star (p j * w ^ j) := by
      ext j
      rw [Complex.star_def, map_mul, map_pow, hreal _ (hp j)]
    refine ⟨by simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw,
      p, hp, hp0, hconj ▸ hsum.star, ?_⟩
    rw [hconj, ← tsum_star, hroot, star_zero]
  exact ⟨fun h ↦ by simpa only [Complex.conj_conj] using aux (starRingEnd ℂ z) h, aux z⟩

/-- If `∀ s ∈ S, starRingEnd ℂ s = s`, then `polySigmaSet S` is invariant under complex
conjugation. -/
theorem conj_mem_polySigmaSet_iff {S : Set ℂ} (hreal : ∀ s ∈ S, starRingEnd ℂ s = s) {z : ℂ} :
    starRingEnd ℂ z ∈ polySigmaSet S ↔ z ∈ polySigmaSet S := by
  have aux : ∀ w : ℂ, w ∈ polySigmaSet S → starRingEnd ℂ w ∈ polySigmaSet S := by
    rintro w ⟨hw, n, p, hp, hp0, hroot⟩
    refine ⟨by simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw,
      n, p, hp, hp0, ?_⟩
    have hconj :
        ∑ j ∈ Finset.range (n + 1), p j * (starRingEnd ℂ w) ^ j =
          starRingEnd ℂ (∑ j ∈ Finset.range (n + 1), p j * w ^ j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_mul, map_pow, hreal _ (hp j hjn)]
    rw [hconj, hroot, map_zero]
  exact ⟨fun h ↦ by simpa only [Complex.conj_conj] using aux (starRingEnd ℂ z) h, aux z⟩

/-- For a real alphabet `S₀ : Set ℝ`, `sigmaSet (Complex.ofReal '' S₀)` is invariant under complex
conjugation. -/
theorem conj_mem_sigmaSet_ofReal_iff (S₀ : Set ℝ) {z : ℂ} :
    starRingEnd ℂ z ∈ sigmaSet (Complex.ofReal '' S₀) ↔ z ∈ sigmaSet (Complex.ofReal '' S₀) :=
  conj_mem_sigmaSet_iff fun _ h ↦ by
    obtain ⟨s, _, hs⟩ := h
    exact hs ▸ Complex.conj_ofReal s

/-- Helper: periodic repetition of a finite coefficient block sums to `(1 - z ^ (n + 1))⁻¹` times
the polynomial sum inside `Metric.ball (0 : ℂ) 1`. -/
private theorem hasSum_periodic_pow {n : ℕ} (p : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ p (k % (n + 1)) * z ^ k)
      ((∑ r ∈ Finset.range (n + 1), p r * z ^ r) * (1 - z ^ (n + 1))⁻¹) := by
  have hzpow : ‖z ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero n)
  have hgeom : HasSum (fun m : ℕ ↦ (∑ r ∈ Finset.range (n + 1), p r * z ^ r) *
      (z ^ (n + 1)) ^ m)
      ((∑ r ∈ Finset.range (n + 1), p r * z ^ r) * (1 - z ^ (n + 1))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hzpow).mul_left _
  have hnorm : Summable (fun m : ℕ ↦ ‖z ^ (n + 1)‖ ^ m) :=
    summable_geometric_of_lt_one (norm_nonneg _) hzpow
  have hprod_sum : Summable (fun p' : (m : ℕ) × Fin (n + 1) ↦
      ‖p (p'.2 : ℕ) * z ^ (p'.1 * (n + 1) + (p'.2 : ℕ))‖) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Fin (n + 1), ‖p (r : ℕ) * z ^ (r : ℕ)‖ ≤ C := by
      refine ⟨∑ r : Fin (n + 1), ‖p (r : ℕ) * z ^ (r : ℕ)‖,
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun r ↦ ?_⟩
      exact Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ ‖p (i : ℕ) * z ^ (i : ℕ)‖)
        (fun i _ ↦ norm_nonneg _) (Finset.mem_univ r)
    obtain ⟨C, -, hCr⟩ := hC
    refine (hnorm.mul_left ((n + 1 : ℝ) * C)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    rw [tsum_fintype]
    calc ∑ r : Fin (n + 1), ‖p (r : ℕ) * z ^ (m * (n + 1) + (r : ℕ))‖
        = ∑ r : Fin (n + 1), ‖z ^ (n + 1)‖ ^ m * ‖p (r : ℕ) * z ^ (r : ℕ)‖ := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [pow_add, mul_comm (z ^ (m * (n + 1))), ← mul_assoc, norm_mul, norm_pow,
              mul_comm m (n + 1), pow_mul, norm_pow, mul_comm]
      _ ≤ ∑ _r : Fin (n + 1), ‖z ^ (n + 1)‖ ^ m * C := by
            gcongr with r
            exact hCr r
      _ = (n + 1 : ℝ) * C * ‖z ^ (n + 1)‖ ^ m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            ring
  have hfib : ∀ m : ℕ, HasSum (fun r : Fin (n + 1) ↦ p (r : ℕ) * z ^ (m * (n + 1) + (r : ℕ)))
      ((∑ r ∈ Finset.range (n + 1), p r * z ^ r) * (z ^ (n + 1)) ^ m) := by
    intro m
    convert hasSum_fintype (fun r : Fin (n + 1) ↦ p (r : ℕ) * z ^ (m * (n + 1) + (r : ℕ))) using 1
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ p r * z ^ r), Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add z (m * (n + 1)) (r : ℕ), mul_comm m (n + 1), pow_mul]
    ring
  have hpair : HasSum (fun p' : (m : ℕ) × Fin (n + 1) ↦
      p (p'.2 : ℕ) * z ^ (p'.1 * (n + 1) + (p'.2 : ℕ)))
      ((∑ r ∈ Finset.range (n + 1), p r * z ^ r) * (1 - z ^ (n + 1))⁻¹) :=
    HasSum.of_sigma (fun m ↦ hfib m) hgeom hprod_sum.of_norm.hasSum.cauchySeq
  have hpair_prod : HasSum (fun p' : ℕ × Fin (n + 1) ↦
      p (p'.2 : ℕ) * z ^ (p'.1 * (n + 1) + (p'.2 : ℕ)))
      ((∑ r ∈ Finset.range (n + 1), p r * z ^ r) * (1 - z ^ (n + 1))⁻¹) :=
    (Equiv.sigmaEquivProd ℕ (Fin (n + 1))).symm.hasSum_iff.mpr hpair
  have hequiv := (Nat.divModEquiv (n + 1)).hasSum_iff.mpr hpair_prod
  refine hequiv.congr_fun fun k ↦ ?_
  change p (k % (n + 1)) * z ^ k =
    p ((Fin.ofNat (n + 1) k : Fin (n + 1)) : ℕ) *
      z ^ ((k / (n + 1)) * (n + 1) + ((Fin.ofNat (n + 1) k : Fin (n + 1)) : ℕ))
  rw [Fin.val_ofNat, Nat.div_add_mod']

/-- Every root of a constrained polynomial `∑ j ∈ Finset.range (n + 1), p j * z ^ j = 0` in
`Metric.ball (0 : ℂ) 1` with `p 0 = 1` lies in `unitSigmaSet S` via periodic extension. -/
theorem mem_unitSigmaSet_of_poly_eq_zero {S : Set ℂ} {n : ℕ} {p : ℕ → ℂ} {z : ℂ}
    (hz : ‖z‖ < 1) (hp : ∀ j ≤ n, p j ∈ S) (hp0 : p 0 = 1)
    (hroot : ∑ j ∈ Finset.range (n + 1), p j * z ^ j = 0) : z ∈ unitSigmaSet S := by
  refine ⟨mem_ball_zero_iff.mpr hz, fun k ↦ p (k % (n + 1)), fun k ↦ ?_, ?_, ?_, ?_⟩
  · exact hp _ (Nat.lt_succ_iff.mp (Nat.mod_lt k (Nat.succ_pos n)))
  · simpa only [Nat.zero_mod] using hp0
  · exact (hasSum_periodic_pow p hz).summable
  · rw [(hasSum_periodic_pow p hz).tsum_eq, hroot, zero_mul]

/-- Every constrained polynomial root in `Metric.ball (0 : ℂ) 1` belongs to `sigmaSet S`. -/
theorem polySigmaSet_subset_sigmaSet (S : Set ℂ) : polySigmaSet S ⊆ sigmaSet S := by
  rintro z ⟨hz, n, p, hp, hp0, hroot⟩
  have hsum := hasSum_periodic_pow (n := n) p (mem_ball_zero_iff.mp hz)
  refine ⟨hz, fun k ↦ p (k % (n + 1)), fun k ↦ ?_, ?_, hsum.summable, ?_⟩
  · exact hp _ (Nat.lt_succ_iff.mp (Nat.mod_lt k (Nat.succ_pos n)))
  · simpa only [Nat.zero_mod] using hp0
  · rw [hsum.tsum_eq, hroot, zero_mul]

end BasicClosure

section HurwitzClosure

/-- **Hurwitz approximation by partial sums.** If `z ∈ Metric.ball (0 : ℂ) 1` is a root of a
convergent power series `∑' j, p j * z ^ j = 0` whose coefficients lie in a bounded set `S` and
satisfy `p 0 ≠ 0`, then for every `ε > 0`, sufficiently large truncations
`∑ j ∈ Finset.range (N + 1), p j * w ^ j` possess a root
`w ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball z ε`. -/
theorem exists_eventually_root_partialSum_of_tsum_eq_zero {S : Set ℂ} (hS : Bornology.IsBounded S)
    {p : ℕ → ℂ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hroot : ∑' j, p j * z ^ j = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∃ w ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball z ε,
      ∑ j ∈ Finset.range (N + 1), p j * w ^ j = 0 := by
  obtain ⟨M, -, hM⟩ := exists_nonneg_norm_le_of_isBounded hS
  have hpM : ∀ j, ‖p j‖ ≤ M := fun j ↦ hM _ (hp j)
  have hconv : TendstoLocallyUniformlyOn (fun N w ↦ ∑ j ∈ Finset.range (N + 1), p j * w ^ j)
      (fun w ↦ ∑' j, p j * w ^ j) atTop (Metric.ball (0 : ℂ) 1) := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hK hKc ↦ ?_
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀, hzmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      have hzmax_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hK hz₀)
      have htunif : TendstoUniformlyOn (fun N w ↦ ∑ j ∈ Finset.range N, p j * w ^ j)
          (fun w ↦ ∑' j, p j * w ^ j) atTop K :=
        (tendstoUniformlyOn_partialSum_of_norm_le hpM hzmax_lt).mono fun w hw ↦
          mem_closedBall_zero_iff.mpr (hzmax hw)
      exact (htunif.tendstoUniformlyOnFilter.mono_left (tendsto_add_atTop_nat 1)).tendstoUniformlyOn
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      exact tendstoUniformlyOn_empty
  have hdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ
      (fun w ↦ ∑ j ∈ Finset.range (N + 1), p j * w ^ j) (Metric.ball (0 : ℂ) 1) :=
    Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun j _ ↦
      ((differentiable_id.pow j).const_mul (p j)).differentiableOn
  have hnc : ¬∀ w ∈ Metric.ball (0 : ℂ) 1, (∑' j, p j * w ^ j) = 0 := by
    intro hall
    have h0 := hall 0 (mem_ball_self zero_lt_one)
    rw [tsum_pow_at_zero] at h0
    exact hp0 h0
  exact TauCeti.hurwitz_eventually_exists_eq_zero isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    hdiff hconv hz hroot hnc hε

/-- **Uniform convergence along subsequences of bounded coefficient sequences.** If `S` is compact
and `pSeq : ℕ → ℕ → ℂ` satisfies `∀ k j, pSeq k j ∈ S`, then there exist a strictly increasing
index map `φ : ℕ → ℕ` and a limit coefficient sequence `q : ℕ → ℂ` in `S` such that the power
series `∑' j, pSeq (φ k) j * z ^ j` converge locally uniformly on `Metric.ball (0 : ℂ) 1` to
`∑' j, q j * z ^ j`. -/
private theorem exists_subseq_tendstoLocallyUniformlyOn_of_isCompact {S : Set ℂ}
    (hS : IsCompact S) (pSeq : ℕ → ℕ → ℂ) (hpSeq : ∀ k j, pSeq k j ∈ S) :
    ∃ (φ : ℕ → ℕ) (q : ℕ → ℂ), StrictMono φ ∧ (∀ j, q j ∈ S) ∧
      TendstoLocallyUniformlyOn (fun k z ↦ ∑' j, pSeq (φ k) j * z ^ j)
        (fun z ↦ ∑' j, q j * z ^ j) atTop (Metric.ball (0 : ℂ) 1) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let seqS : ℕ → (ℕ → S) := fun k j ↦ ⟨pSeq k j, hpSeq k j⟩
  obtain ⟨qS, φ, hφmono, hφlim⟩ := CompactSpace.tendsto_subseq seqS
  let q : ℕ → ℂ := fun j ↦ (qS j : ℂ)
  have hqmem : ∀ j, q j ∈ S := fun j ↦ (qS j).property
  have hcoord : ∀ j, Tendsto (fun k ↦ pSeq (φ k) j) atTop (𝓝 (q j)) := fun j ↦ by
    have h1 := ((continuous_apply j).tendsto qS).comp hφlim
    exact (continuous_subtypeVal.tendsto (qS j)).comp h1
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_le_of_isBounded hS.isBounded
  have hMseq : ∀ k j, ‖pSeq k j‖ ≤ M := fun k j ↦ hM _ (hpSeq k j)
  have hMq : ∀ j, ‖q j‖ ≤ M := fun j ↦ hM _ (hqmem j)
  refine ⟨φ, q, hφmono, hqmem, ?_⟩
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hK hKc ↦ ?_
  by_cases hKne : K.Nonempty
  · obtain ⟨z₀, hz₀, hzmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
    set R : ℝ := ‖z₀‖
    have hR0 : 0 ≤ R := norm_nonneg z₀
    have hR1 : R < 1 := mem_ball_zero_iff.mp (hK hz₀)
    have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ hzmax hz
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    have htail_lim : Tendsto (fun N : ℕ ↦ 2 * M * R ^ (N + 1) / (1 - R)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (2 * M * R / (1 - R)) * R ^ N) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1)
      refine h0.congr fun N ↦ ?_
      rw [pow_succ]
      ring
    obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).exists
    have hfin_lim : ∀ j ≤ N,
        ∀ᶠ k in atTop, ‖pSeq (φ k) j - q j‖ < ε / (2 * ((N : ℝ) + 1)) := fun j _ ↦ by
      have hpos : 0 < ε / (2 * ((N : ℝ) + 1)) := by positivity
      exact Metric.tendsto_nhds.mp (hcoord j) _ hpos |>.mono fun k hk ↦ by
        simpa only [dist_eq_norm] using hk
    have hall : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (N + 1),
        ‖pSeq (φ k) j - q j‖ < ε / (2 * ((N : ℝ) + 1)) := by
      rw [Finset.eventually_all]
      intro j hj
      exact hfin_lim j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    refine hall.mono fun k hk z hz ↦ ?_
    have hzR : ‖z‖ ≤ R := hKR z hz
    have hz1 : ‖z‖ < 1 := hzR.trans_lt hR1
    have hdiff_split :
        (∑' j, q j * z ^ j) - (∑' j, pSeq (φ k) j * z ^ j) =
          ((∑' j, q j * z ^ j) - ∑ j ∈ Finset.range (N + 1), q j * z ^ j) -
            ((∑' j, pSeq (φ k) j * z ^ j) - ∑ j ∈ Finset.range (N + 1), pSeq (φ k) j * z ^ j) +
            ∑ j ∈ Finset.range (N + 1), (q j - pSeq (φ k) j) * z ^ j := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have htail1 :
        ‖(∑' j, q j * z ^ j) - ∑ j ∈ Finset.range (N + 1), q j * z ^ j‖ ≤
          M * R ^ (N + 1) / (1 - R) :=
      norm_tsum_pow_sub_partialSum_le hMq hM0 hzR hR1 N
    have htail2 :
        ‖(∑' j, pSeq (φ k) j * z ^ j) - ∑ j ∈ Finset.range (N + 1), pSeq (φ k) j * z ^ j‖ ≤
          M * R ^ (N + 1) / (1 - R) :=
      norm_tsum_pow_sub_partialSum_le (hMseq (φ k)) hM0 hzR hR1 N
    have hfin_bound :
        ‖∑ j ∈ Finset.range (N + 1), (q j - pSeq (φ k) j) * z ^ j‖ < ε / 2 := by
      have hterm : ∀ j ∈ Finset.range (N + 1),
          ‖(q j - pSeq (φ k) j) * z ^ j‖ < ε / (2 * ((N : ℝ) + 1)) := by
        intro j hj
        rw [norm_mul, norm_pow, norm_sub_rev]
        have hpow1 : ‖z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hpow1) (hk j hj)
      calc ‖∑ j ∈ Finset.range (N + 1), (q j - pSeq (φ k) j) * z ^ j‖
          ≤ ∑ j ∈ Finset.range (N + 1), ‖(q j - pSeq (φ k) j) * z ^ j‖ := norm_sum_le _ _
        _ < ∑ _j ∈ Finset.range (N + 1), ε / (2 * ((N : ℝ) + 1)) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ hterm
        _ = ε / 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            field_simp
    have htails :
        ‖((∑' j, q j * z ^ j) - ∑ j ∈ Finset.range (N + 1), q j * z ^ j) -
          ((∑' j, pSeq (φ k) j * z ^ j) - ∑ j ∈ Finset.range (N + 1), pSeq (φ k) j * z ^ j)‖ <
          ε / 2 := by
      have h2 :
          M * R ^ (N + 1) / (1 - R) + M * R ^ (N + 1) / (1 - R) =
            2 * M * R ^ (N + 1) / (1 - R) := by ring
      calc ‖((∑' j, q j * z ^ j) - ∑ j ∈ Finset.range (N + 1), q j * z ^ j) -
              ((∑' j, pSeq (φ k) j * z ^ j) - ∑ j ∈ Finset.range (N + 1), pSeq (φ k) j * z ^ j)‖
          ≤ ‖(∑' j, q j * z ^ j) - ∑ j ∈ Finset.range (N + 1), q j * z ^ j‖ +
            ‖(∑' j, pSeq (φ k) j * z ^ j) - ∑ j ∈ Finset.range (N + 1), pSeq (φ k) j * z ^ j‖ :=
              norm_sub_le _ _
        _ ≤ M * R ^ (N + 1) / (1 - R) + M * R ^ (N + 1) / (1 - R) := add_le_add htail1 htail2
        _ = 2 * M * R ^ (N + 1) / (1 - R) := h2
        _ < ε / 2 := hN
    rw [dist_eq_norm, hdiff_split]
    calc ‖((∑' j, q j * z ^ j) - ∑ j ∈ Finset.range (N + 1), q j * z ^ j) -
            ((∑' j, pSeq (φ k) j * z ^ j) - ∑ j ∈ Finset.range (N + 1), pSeq (φ k) j * z ^ j) +
            ∑ j ∈ Finset.range (N + 1), (q j - pSeq (φ k) j) * z ^ j‖
        ≤ ‖((∑' j, q j * z ^ j) - ∑ j ∈ Finset.range (N + 1), q j * z ^ j) -
            ((∑' j, pSeq (φ k) j * z ^ j) - ∑ j ∈ Finset.range (N + 1), pSeq (φ k) j * z ^ j)‖ +
            ‖∑ j ∈ Finset.range (N + 1), (q j - pSeq (φ k) j) * z ^ j‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add htails hfin_bound
      _ = ε := add_halves ε
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

/-- Auxiliary compactness theorem on `Metric.closedBall (0 : ℂ) r` (`r < 1`) when the leading
coefficients lie in a closed set `L ⊆ S` avoiding `0`. -/
private theorem isCompact_sigmaSet_inter_closedBall_aux {S L : Set ℂ} (hS : IsCompact S)
    (hLclosed : IsClosed L) (hL0 : (0 : ℂ) ∉ L) {r : ℝ} (hr : r < 1) :
    IsCompact ({z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧ p 0 ∈ L ∧
      Summable (fun j ↦ p j * z ^ j) ∧ ∑' j, p j * z ^ j = 0} ∩ Metric.closedBall (0 : ℂ) r) := by
  refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset ?_ Set.inter_subset_right
  refine IsSeqClosed.isClosed ?_
  intro zSeq z hzSeq hzlim
  have hz_closed : z ∈ Metric.closedBall (0 : ℂ) r :=
    isClosed_closedBall.mem_of_tendsto hzlim (Eventually.of_forall fun k ↦ (hzSeq k).2)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr hz_closed
  have hchoose : ∀ k, ∃ p : ℕ → ℂ, (∀ j, p j ∈ S) ∧ p 0 ∈ L ∧
      Summable (fun j ↦ p j * (zSeq k) ^ j) ∧ ∑' j, p j * (zSeq k) ^ j = 0 :=
    fun k ↦ (hzSeq k).1.2
  choose pSeq hpSeq hp0Seq _ hrootSeq using hchoose
  obtain ⟨φ, q, hφmono, hqmem, hconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_isCompact hS pSeq hpSeq
  have hq0L : q 0 ∈ L := by
    have hp0_lim : Tendsto (fun k ↦ pSeq (φ k) 0) atTop (𝓝 (q 0)) := by
      have ht := hconv.tendsto_at (mem_ball_self zero_lt_one)
      simpa only [tsum_pow_at_zero] using ht
    exact hLclosed.mem_of_tendsto hp0_lim (Eventually.of_forall fun k ↦ hp0Seq (φ k))
  have hq0ne : q 0 ≠ 0 := fun h0 ↦ hL0 (h0 ▸ hq0L)
  have hqsum : Summable (fun j ↦ q j * z ^ j) :=
    summable_powerSeries_of_isBounded hS.isBounded hqmem (mem_ball_zero_iff.mp hz_ball)
  have hqroot : ∑' j, q j * z ^ j = 0 := by
    let g : ℂ → ℂ := fun w ↦ ∑' j, q j * w ^ j
    have hg_cont : ContinuousAt g z :=
      (differentiableOn_tsum_pow_of_isBounded hS.isBounded hqmem).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hz_ball)
    have hzφ_lim : Tendsto (zSeq ∘ φ) atTop (𝓝 z) := hzlim.comp hφmono.tendsto_atTop
    have hK_cpt : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
    have hunif : TendstoUniformlyOn (fun k w ↦ ∑' j, pSeq (φ k) j * w ^ j) g atTop
        (Metric.closedBall (0 : ℂ) r) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv _
        (closedBall_subset_ball hr) hK_cpt
    have hfk_eq : ∀ k, (∑' j, pSeq (φ k) j * (zSeq (φ k)) ^ j) = 0 := fun k ↦ hrootSeq (φ k)
    have hzφ_mem : ∀ k, zSeq (φ k) ∈ Metric.closedBall (0 : ℂ) r := fun k ↦ (hzSeq (φ k)).2
    have heval_lim : Tendsto (fun k ↦ ∑' j, pSeq (φ k) j * (zSeq (φ k)) ^ j) atTop (𝓝 (g z)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have h1 : ∀ᶠ k in atTop, dist (g (zSeq (φ k))) (g z) < ε / 2 :=
        Metric.tendsto_nhds.mp (hg_cont.tendsto.comp hzφ_lim) (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ k in atTop,
          dist (g (zSeq (φ k))) (∑' j, pSeq (φ k) j * (zSeq (φ k)) ^ j) < ε / 2 :=
        (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)).mono fun k hk ↦
          hk (zSeq (φ k)) (hzφ_mem k)
      filter_upwards [h1, h2] with k hk1 hk2
      calc dist (∑' j, pSeq (φ k) j * (zSeq (φ k)) ^ j) (g z)
          ≤ dist (∑' j, pSeq (φ k) j * (zSeq (φ k)) ^ j) (g (zSeq (φ k))) +
              dist (g (zSeq (φ k))) (g z) := dist_triangle _ _ _
        _ = dist (g (zSeq (φ k))) (∑' j, pSeq (φ k) j * (zSeq (φ k)) ^ j) +
              dist (g (zSeq (φ k))) (g z) := by
            rw [dist_comm (∑' j, pSeq (φ k) j * (zSeq (φ k)) ^ j) (g (zSeq (φ k)))]
        _ < ε / 2 + ε / 2 := add_lt_add hk2 hk1
        _ = ε := add_halves ε
    have hzero_lim : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 (g z)) :=
      heval_lim.congr (fun k ↦ hfk_eq k)
    exact tendsto_nhds_unique (b := (0 : ℂ)) hzero_lim tendsto_const_nhds
  exact ⟨⟨hz_ball, q, hqmem, hq0L, hqsum, hqroot⟩, hz_closed⟩

/-- **Compactness on closed subdiscs.** If `S : Set ℂ` is compact with `(0 : ℂ) ∉ S` and `r < 1`,
then `sigmaSet S ∩ Metric.closedBall (0 : ℂ) r` is compact. -/
theorem isCompact_sigmaSet_inter_closedBall {S : Set ℂ} (hS : IsCompact S) (h0 : (0 : ℂ) ∉ S)
    {r : ℝ} (hr : r < 1) : IsCompact (sigmaSet S ∩ Metric.closedBall (0 : ℂ) r) := by
  have hcomp := isCompact_sigmaSet_inter_closedBall_aux hS hS.isClosed h0 hr
  convert hcomp using 2
  ext z
  simp only [mem_sigmaSet, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  refine and_congr_left fun _ ↦ ⟨fun _ ↦ hp 0, fun _ h0p ↦ h0 (h0p ▸ hp 0)⟩

/-- **Compactness of `unitSigmaSet` on closed subdiscs.** If `S : Set ℂ` is compact and `r < 1`,
then `unitSigmaSet S ∩ Metric.closedBall (0 : ℂ) r` is compact (even when `0 ∈ S`). -/
theorem isCompact_unitSigmaSet_inter_closedBall {S : Set ℂ} (hS : IsCompact S) {r : ℝ}
    (hr : r < 1) : IsCompact (unitSigmaSet S ∩ Metric.closedBall (0 : ℂ) r) := by
  have hcomp := isCompact_sigmaSet_inter_closedBall_aux hS (L := {(1 : ℂ)}) isClosed_singleton
    (by simp) hr
  convert hcomp using 2
  ext z
  simp only [mem_unitSigmaSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]

private lemma closure_inter_ball_eq_of_isCompact_inter {A : Set ℂ}
    (hA_sub : A ⊆ Metric.ball (0 : ℂ) 1)
    (hA_cpt : ∀ r : ℝ, r < 1 → IsCompact (A ∩ Metric.closedBall (0 : ℂ) r)) :
    closure A ∩ Metric.ball (0 : ℂ) 1 = A := by
  refine Subset.antisymm ?_ (subset_inter subset_closure hA_sub)
  rintro z ⟨hzcl, hzball⟩
  obtain ⟨r, hzr, hr1⟩ := exists_between (mem_ball_zero_iff.mp hzball)
  have hclosed : IsClosed (A ∩ Metric.closedBall (0 : ℂ) r) := (hA_cpt r hr1).isClosed
  have hz_cl_r : z ∈ closure (A ∩ Metric.closedBall (0 : ℂ) r) := by
    rw [Metric.mem_closure_iff] at hzcl ⊢
    intro ε hε
    obtain ⟨w, hwA, hdw⟩ := hzcl (min ε (r - ‖z‖)) (lt_min hε (sub_pos.mpr hzr))
    refine ⟨w, ⟨hwA, mem_closedBall_zero_iff.mpr ?_⟩, lt_of_lt_of_le hdw (min_le_left _ _)⟩
    have hnorm : ‖w - z‖ < r - ‖z‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_lt_of_le hdw (min_le_right _ _)
    have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
      simpa only [add_sub_cancel] using norm_add_le z (w - z)
    linarith
  exact (hclosed.closure_subset hz_cl_r).1

/-- **Relative closedness in the unit disc.** If `S : Set ℂ` is compact with `(0 : ℂ) ∉ S`,
then `sigmaSet S` is closed in `Metric.ball (0 : ℂ) 1`, i.e.,
`closure (sigmaSet S) ∩ Metric.ball (0 : ℂ) 1 = sigmaSet S`. -/
theorem closure_sigmaSet_inter_ball_eq {S : Set ℂ} (hS : IsCompact S) (h0 : (0 : ℂ) ∉ S) :
    closure (sigmaSet S) ∩ Metric.ball (0 : ℂ) 1 = sigmaSet S :=
  closure_inter_ball_eq_of_isCompact_inter (sigmaSet_subset_ball S) fun _ hr ↦
    isCompact_sigmaSet_inter_closedBall hS h0 hr

/-- **Relative closedness of `unitSigmaSet` in the unit disc.** If `S : Set ℂ` is compact, then
`closure (unitSigmaSet S) ∩ Metric.ball (0 : ℂ) 1 = unitSigmaSet S`. -/
theorem closure_unitSigmaSet_inter_ball_eq {S : Set ℂ} (hS : IsCompact S) :
    closure (unitSigmaSet S) ∩ Metric.ball (0 : ℂ) 1 = unitSigmaSet S :=
  closure_inter_ball_eq_of_isCompact_inter (fun _ h ↦ h.1) fun _ hr ↦
    isCompact_unitSigmaSet_inter_closedBall hS hr

/-- **Compactness on closed subdiscs for finite alphabets.** If `S : Set ℂ` is finite and `r < 1`,
then `sigmaSet S ∩ Metric.closedBall (0 : ℂ) r` is compact (even when `0 ∈ S`). -/
theorem isCompact_sigmaSet_inter_closedBall_of_finite {S : Set ℂ} (hS : S.Finite)
    {r : ℝ} (hr : r < 1) : IsCompact (sigmaSet S ∩ Metric.closedBall (0 : ℂ) r) := by
  have hcomp := isCompact_sigmaSet_inter_closedBall_aux hS.isCompact
    (L := S \ {(0 : ℂ)}) (hS.subset Set.sdiff_subset).isClosed (by simp) hr
  convert hcomp using 2
  ext z
  simp only [mem_sigmaSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  refine and_congr_right fun _ ↦ exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  exact and_congr_left fun _ ↦ ⟨fun h0 ↦ ⟨hp 0, h0⟩, fun h ↦ h.2⟩

/-- **Relative closedness in the unit disc for finite alphabets.** If `S : Set ℂ` is finite,
then `closure (sigmaSet S) ∩ Metric.ball (0 : ℂ) 1 = sigmaSet S`. -/
theorem closure_sigmaSet_inter_ball_eq_of_finite {S : Set ℂ} (hS : S.Finite) :
    closure (sigmaSet S) ∩ Metric.ball (0 : ℂ) 1 = sigmaSet S :=
  closure_inter_ball_eq_of_isCompact_inter (sigmaSet_subset_ball S) fun _ hr ↦
    isCompact_sigmaSet_inter_closedBall_of_finite hS hr

private lemma sigmaSet_eq_ball_inter_closure_polySigmaSet_aux {S : Set ℂ} (hS : S.Finite)
    (hcl : closure (sigmaSet S) ∩ Metric.ball (0 : ℂ) 1 = sigmaSet S) :
    sigmaSet S = Metric.ball (0 : ℂ) 1 ∩ closure (polySigmaSet S) := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    refine ⟨hz.1, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    rcases hz with ⟨hzball, p, hp, hp0, _, hroot⟩
    have hev := exists_eventually_root_partialSum_of_tsum_eq_zero hS.isBounded hp hp0 hzball
      hroot hε
    obtain ⟨N, w, ⟨hwball, hwz⟩, hwroot⟩ := hev.exists
    refine ⟨w, ⟨hwball, N, p, fun j _ ↦ hp j, hp0, hwroot⟩, ?_⟩
    simpa only [dist_comm] using mem_ball.mp hwz
  · rintro z ⟨hzball, hzcl⟩
    have hzcl' : z ∈ closure (sigmaSet S) := closure_mono (polySigmaSet_subset_sigmaSet S) hzcl
    rw [← hcl]
    exact ⟨hzcl', hzball⟩

/-- **Hurwitz polynomial closure for finite alphabets.** If `S : Set ℂ` is finite with
`(0 : ℂ) ∉ S`, then `sigmaSet S = Metric.ball (0 : ℂ) 1 ∩ closure (polySigmaSet S)`. -/
theorem sigmaSet_eq_ball_inter_closure_polySigmaSet {S : Set ℂ} (hS : S.Finite)
    (h0 : (0 : ℂ) ∉ S) : sigmaSet S = Metric.ball (0 : ℂ) 1 ∩ closure (polySigmaSet S) :=
  sigmaSet_eq_ball_inter_closure_polySigmaSet_aux hS
    (closure_sigmaSet_inter_ball_eq hS.isCompact h0)

/-- **Hurwitz polynomial closure for finite alphabets (allowing `0 ∈ S`).** If `S : Set ℂ` is
finite, then `sigmaSet S = Metric.ball (0 : ℂ) 1 ∩ closure (polySigmaSet S)`. -/
theorem sigmaSet_eq_ball_inter_closure_polySigmaSet_of_finite {S : Set ℂ} (hS : S.Finite) :
    sigmaSet S = Metric.ball (0 : ℂ) 1 ∩ closure (polySigmaSet S) :=
  sigmaSet_eq_ball_inter_closure_polySigmaSet_aux hS
    (closure_sigmaSet_inter_ball_eq_of_finite hS)

end HurwitzClosure

section BouschAnnulus

/-- The canonical ternary coefficient alphabet `{-1, 0, 1} : Set ℂ`. -/
def ternaryAlphabet : Set ℂ :=
  {-1, 0, 1}

/-- Definitional equation for `ConstrainedPowerSeries.ternaryAlphabet`. -/
theorem ternaryAlphabet_def : ternaryAlphabet = ({-1, 0, 1} : Set ℂ) := rfl

/-- Membership characterization for `ConstrainedPowerSeries.ternaryAlphabet`. -/
@[simp, grind =]
theorem mem_ternaryAlphabet {c : ℂ} :
    c ∈ ternaryAlphabet ↔ c = -1 ∨ c = 0 ∨ c = 1 :=
  Iff.rfl

/-- `ternaryAlphabet` is symmetric under negation. -/
theorem neg_ternaryAlphabet : -ternaryAlphabet = ternaryAlphabet := by
  ext c
  simp only [Set.mem_neg, mem_ternaryAlphabet]
  constructor
  · rintro (h | h | h)
    · right; right; linear_combination -h
    · right; left; linear_combination -h
    · left; linear_combination -h
  · rintro (h | h | h)
    · right; right; linear_combination -h
    · right; left; linear_combination -h
    · left; linear_combination -h

/-- `ternaryAlphabet` is compact. -/
theorem isCompact_ternaryAlphabet : IsCompact ternaryAlphabet := by
  have hfin : ternaryAlphabet.Finite := by
    rw [ternaryAlphabet_def]
    exact ((Set.finite_singleton (1 : ℂ)).insert 0).insert (-1)
  exact hfin.isCompact

/-- A sequence of binary digits `b : ℕ → Bool` viewed in `{0, 1} ⊆ ℂ` via `if b j then 1 else 0`. -/
private def binaryDigit (b : Bool) : ℂ :=
  if b then 1 else 0

/-- Evaluation map `Φ_z(b) = ∑' j, (if b j then 1 else 0) * z ^ j` on `ℕ → Bool`. -/
private noncomputable def binaryEval (z : ℂ) (b : ℕ → Bool) : ℂ :=
  ∑' j : ℕ, binaryDigit (b j) * z ^ j

private lemma norm_binaryDigit_le_one (b : Bool) : ‖binaryDigit b‖ ≤ 1 := by
  cases b <;> simp [binaryDigit]

private lemma summable_binaryEval {z : ℂ} (hz : ‖z‖ < 1) (b : ℕ → Bool) :
    Summable (fun j : ℕ ↦ binaryDigit (b j) * z ^ j) :=
  summable_powerSeries_of_norm_le (fun j ↦ norm_binaryDigit_le_one (b j)) hz

private lemma continuous_binaryEval {z : ℂ} (hz : ‖z‖ < 1) : Continuous (binaryEval z) := by
  refine continuous_iff_continuousAt.mpr fun b₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have htail_lim : Tendsto (fun N : ℕ ↦ 2 * (1 : ℝ) * ‖z‖ ^ (N + 1) / (1 - ‖z‖)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (2 * ‖z‖ / (1 - ‖z‖)) * ‖z‖ ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)
    refine h0.congr fun N ↦ ?_
    rw [pow_succ]
    ring
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds hε)).exists
  have hopen : IsOpen {b : ℕ → Bool | ∀ j ≤ N, b j = b₀ j} := by
    have heq : {b : ℕ → Bool | ∀ j ≤ N, b j = b₀ j} =
        ⋂ j ∈ Finset.range (N + 1), {b : ℕ → Bool | b j = b₀ j} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [heq]
    refine isOpen_biInter_finset fun j _ ↦ ?_
    exact (isOpen_discrete ({b₀ j} : Set Bool)).preimage (f := fun b : ℕ → Bool ↦ b j)
      (continuous_apply j)
  have hmem : {b : ℕ → Bool | ∀ j ≤ N, b j = b₀ j} ∈ 𝓝 b₀ :=
    hopen.mem_nhds fun j _ ↦ rfl
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨{b : ℕ → Bool | ∀ j ≤ N, b j = b₀ j}, hmem, fun b hb ↦ ?_⟩
  have hpart : ∑ j ∈ Finset.range (N + 1), binaryDigit (b j) * z ^ j =
      ∑ j ∈ Finset.range (N + 1), binaryDigit (b₀ j) * z ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hdiff : binaryEval z b - binaryEval z b₀ =
      ((∑' j, binaryDigit (b j) * z ^ j) -
        ∑ j ∈ Finset.range (N + 1), binaryDigit (b j) * z ^ j) -
      ((∑' j, binaryDigit (b₀ j) * z ^ j) -
        ∑ j ∈ Finset.range (N + 1), binaryDigit (b₀ j) * z ^ j) := by
    rw [binaryEval, binaryEval, hpart]
    ring
  rw [dist_zero_right, norm_norm, hdiff]
  have ht1 := norm_tsum_pow_sub_partialSum_le (fun j ↦ norm_binaryDigit_le_one (b j))
    zero_le_one (le_rfl : ‖z‖ ≤ ‖z‖) hz N
  have ht2 := norm_tsum_pow_sub_partialSum_le (fun j ↦ norm_binaryDigit_le_one (b₀ j))
    zero_le_one (le_rfl : ‖z‖ ≤ ‖z‖) hz N
  calc ‖((∑' j, binaryDigit (b j) * z ^ j) -
            ∑ j ∈ Finset.range (N + 1), binaryDigit (b j) * z ^ j) -
          ((∑' j, binaryDigit (b₀ j) * z ^ j) -
            ∑ j ∈ Finset.range (N + 1), binaryDigit (b₀ j) * z ^ j)‖
      ≤ ‖(∑' j, binaryDigit (b j) * z ^ j) -
            ∑ j ∈ Finset.range (N + 1), binaryDigit (b j) * z ^ j‖ +
          ‖(∑' j, binaryDigit (b₀ j) * z ^ j) -
            ∑ j ∈ Finset.range (N + 1), binaryDigit (b₀ j) * z ^ j‖ := norm_sub_le _ _
    _ ≤ 1 * ‖z‖ ^ (N + 1) / (1 - ‖z‖) + 1 * ‖z‖ ^ (N + 1) / (1 - ‖z‖) := add_le_add ht1 ht2
    _ = 2 * (1 : ℝ) * ‖z‖ ^ (N + 1) / (1 - ‖z‖) := by ring
    _ < ε := hN

/-- Helper: non-injectivity of `binaryEval z` on `ℕ → Bool` whenever `(Real.sqrt 2)⁻¹ < ‖z‖ < 1`. -/
private theorem not_injective_binaryEval {z : ℂ} (hzlo : (Real.sqrt 2)⁻¹ < ‖z‖)
    (hzhi : ‖z‖ < 1) : ¬ Function.Injective (binaryEval z) := by
  intro hinj
  have hzpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) hzlo
  have hzsq : 1 < 2 * ‖z‖ ^ 2 := by
    have h0 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
    have hlt : ((Real.sqrt 2)⁻¹) ^ 2 < ‖z‖ ^ 2 := sq_lt_sq' (by linarith) hzlo
    rw [inv_pow, Real.sq_sqrt (by norm_num)] at hlt
    linarith
  let C0 : Set (ℕ → Bool) := {b | b 0 = false}
  let C1 : Set (ℕ → Bool) := {b | b 0 = true}
  have hC0_cpt : IsCompact C0 := (isClosed_singleton.preimage (continuous_apply 0)).isCompact
  have hC1_cpt : IsCompact C1 := (isClosed_singleton.preimage (continuous_apply 0)).isCompact
  have hK0_cpt : IsCompact (binaryEval z '' C0) := hC0_cpt.image (continuous_binaryEval hzhi)
  have hK1_cpt : IsCompact (binaryEval z '' C1) := hC1_cpt.image (continuous_binaryEval hzhi)
  have hdisj : Disjoint (binaryEval z '' C0) (binaryEval z '' C1) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨b0, hb0, rfl⟩ _ ⟨b1, hb1, rfl⟩ heq
    have hbb : b0 = b1 := hinj heq
    rw [hbb] at hb0
    simp only [C0, C1, Set.mem_ofPred_eq] at hb0 hb1
    rw [hb0] at hb1
    exact Bool.false_ne_true hb1
  have hprod_ne : ((binaryEval z '' C0) ×ˢ (binaryEval z '' C1)).Nonempty :=
    Set.Nonempty.prod ⟨_, mem_image_of_mem _ (show (fun _ : ℕ ↦ false) ∈ C0 from rfl)⟩
      ⟨_, mem_image_of_mem _ (show (fun _ : ℕ ↦ true) ∈ C1 from rfl)⟩
  obtain ⟨⟨w0, w1⟩, ⟨hw0, hw1⟩, hmin⟩ :=
    (hK0_cpt.prod hK1_cpt).exists_isMinOn hprod_ne continuous_dist.continuousOn
  set δ : ℝ := dist w0 w1
  have hδpos : 0 < δ := dist_pos.mpr (Set.disjoint_iff_forall_ne.mp hdisj hw0 hw1)
  have hδle : ∀ b0 ∈ C0, ∀ b1 ∈ C1, δ ≤ dist (binaryEval z b0) (binaryEval z b1) :=
    fun b0 hb0 b1 hb1 ↦ hmin (Set.mk_mem_prod (mem_image_of_mem _ hb0) (mem_image_of_mem _ hb1))
  set B : ℝ := (1 - ‖z‖)⁻¹
  have hBpos : 0 < B := inv_pos.mpr (sub_pos.mpr hzhi)
  have hB_bound : ∀ b : ℕ → Bool, ‖binaryEval z b‖ ≤ B := fun b ↦ by
    have hnorm_sum : Summable (fun j : ℕ ↦ ‖binaryDigit (b j) * z ^ j‖) :=
      summable_norm_powerSeries_of_norm_le (fun j ↦ norm_binaryDigit_le_one (b j)) hzhi
    calc ‖binaryEval z b‖
        ≤ ∑' j : ℕ, ‖binaryDigit (b j) * z ^ j‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' j : ℕ, ‖z‖ ^ j := by
          refine hnorm_sum.tsum_le_tsum (fun j ↦ ?_)
            (summable_geometric_of_lt_one (norm_nonneg z) hzhi)
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) j)
            (norm_binaryDigit_le_one (b j))
      _ = B := tsum_geometric_of_lt_one (norm_nonneg z) hzhi
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hzsq).eventually_gt_atTop ((4 * B / δ + 1) ^ 2)).exists
  let extWord : (Fin N → Bool) → (ℕ → Bool) := fun u j ↦ if hj : j < N then u ⟨j, hj⟩ else false
  have hpair_dist : ∀ u v : Fin N → Bool, u ≠ v →
      δ * ‖z‖ ^ N ≤ dist (binaryEval z (extWord u)) (binaryEval z (extWord v)) := by
    intro u v huv
    have hex_diff : ∃ k : ℕ, ∃ hk : k < N, u ⟨k, hk⟩ ≠ v ⟨k, hk⟩ := by
      by_contra hnone
      push Not at hnone
      apply huv
      ext ⟨k, hk⟩
      exact hnone k hk
    let k0 : ℕ := Nat.find hex_diff
    obtain ⟨hk0_lt, hk0_ne⟩ := Nat.find_spec hex_diff
    have hk0_min : ∀ j < k0, extWord u j = extWord v j := fun j hj ↦ by
      have hj_lt : j < N := hj.trans hk0_lt
      dsimp only [extWord]
      simp only [hj_lt, ↓reduceDIte]
      by_contra hne
      exact Nat.find_min hex_diff hj ⟨hj_lt, hne⟩
    have hdiff_eval : binaryEval z (extWord u) - binaryEval z (extWord v) =
        z ^ k0 * (binaryEval z (fun j ↦ extWord u (j + k0)) -
          binaryEval z (fun j ↦ extWord v (j + k0))) := by
      have hsum_u := summable_binaryEval hzhi (extWord u)
      have hsum_v := summable_binaryEval hzhi (extWord v)
      have hsum_uv : Summable (fun j : ℕ ↦
          (binaryDigit (extWord u j) - binaryDigit (extWord v j)) * z ^ j) :=
        (hsum_u.sub hsum_v).congr fun j ↦ by ring
      have hsub : binaryEval z (extWord u) - binaryEval z (extWord v) =
          ∑' j : ℕ, (binaryDigit (extWord u j) - binaryDigit (extWord v j)) * z ^ j := by
        rw [binaryEval, binaryEval, ← hsum_u.tsum_sub hsum_v]
        exact tsum_congr fun j ↦ by ring
      have hhead :
          ∑ j ∈ Finset.range k0,
            (binaryDigit (extWord u j) - binaryDigit (extWord v j)) * z ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [hk0_min j (Finset.mem_range.mp hj), sub_self, zero_mul]
      have hshift := hsum_uv.sum_add_tsum_nat_add k0
      rw [hhead, zero_add] at hshift
      rw [hsub, ← hshift]
      have hsu_shift := summable_binaryEval hzhi (fun j ↦ extWord u (j + k0))
      have hsv_shift := summable_binaryEval hzhi (fun j ↦ extWord v (j + k0))
      calc ∑' m : ℕ, (binaryDigit (extWord u (m + k0)) - binaryDigit (extWord v (m + k0))) *
              z ^ (m + k0)
          = ∑' m : ℕ, z ^ k0 * (binaryDigit (extWord u (m + k0)) * z ^ m -
              binaryDigit (extWord v (m + k0)) * z ^ m) := by
              refine tsum_congr fun m ↦ ?_
              rw [pow_add]
              ring
        _ = z ^ k0 * ∑' m : ℕ, (binaryDigit (extWord u (m + k0)) * z ^ m -
              binaryDigit (extWord v (m + k0)) * z ^ m) := tsum_mul_left
        _ = z ^ k0 * (binaryEval z (fun j ↦ extWord u (j + k0)) -
              binaryEval z (fun j ↦ extWord v (j + k0))) := by
              rw [hsu_shift.tsum_sub hsv_shift, binaryEval, binaryEval]
    let su : ℕ → Bool := fun j ↦ extWord u (j + k0)
    let sv : ℕ → Bool := fun j ↦ extWord v (j + k0)
    have hsu0 : su 0 = u ⟨k0, hk0_lt⟩ := by
      dsimp only [su, extWord]
      rw [zero_add]
      split_ifs with h
      · rfl
      · exact absurd hk0_lt h
    have hsv0 : sv 0 = v ⟨k0, hk0_lt⟩ := by
      dsimp only [sv, extWord]
      rw [zero_add]
      split_ifs with h
      · rfl
      · exact absurd hk0_lt h
    have hδ_shift : δ ≤ dist (binaryEval z su) (binaryEval z sv) := by
      cases hbu : u ⟨k0, hk0_lt⟩ <;> cases hbv : v ⟨k0, hk0_lt⟩
      · exact absurd (hbu.trans hbv.symm) hk0_ne
      · exact hδle su (by simp [C0, hsu0, hbu]) sv (by simp [C1, hsv0, hbv])
      · rw [dist_comm]
        exact hδle sv (by simp [C0, hsv0, hbv]) su (by simp [C1, hsu0, hbu])
      · exact absurd (hbu.trans hbv.symm) hk0_ne
    have hpow_ge : ‖z‖ ^ N ≤ ‖z‖ ^ k0 :=
      pow_le_pow_of_le_one (norm_nonneg z) hzhi.le hk0_lt.le
    rw [dist_eq_norm, hdiff_eval, norm_mul, norm_pow, ← dist_eq_norm]
    calc δ * ‖z‖ ^ N ≤ δ * ‖z‖ ^ k0 := mul_le_mul_of_nonneg_left hpow_ge hδpos.le
      _ = ‖z‖ ^ k0 * δ := mul_comm _ _
      _ ≤ ‖z‖ ^ k0 * dist (binaryEval z su) (binaryEval z sv) :=
          mul_le_mul_of_nonneg_left hδ_shift (pow_nonneg (norm_nonneg z) k0)
  let hN_step : ℝ := δ * ‖z‖ ^ N / 2
  have hhN_pos : 0 < hN_step := by positivity
  let M_grid : ℕ := Nat.floor (2 * B / hN_step) + 1
  let grid : (Fin N → Bool) → Fin M_grid × Fin M_grid := fun u ↦
    let rx := (binaryEval z (extWord u)).re + B
    let ry := (binaryEval z (extWord u)).im + B
    (⟨min (Nat.floor (rx / hN_step)) (M_grid - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.succ_pos _) zero_lt_one)⟩,
     ⟨min (Nat.floor (ry / hN_step)) (M_grid - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.succ_pos _) zero_lt_one)⟩)
  have hre_range : ∀ u : Fin N → Bool,
      0 ≤ ((binaryEval z (extWord u)).re + B) / hN_step ∧
        ((binaryEval z (extWord u)).re + B) / hN_step ≤ 2 * B / hN_step := fun u ↦ by
    have hre_abs : |(binaryEval z (extWord u)).re| ≤ B :=
      (Complex.abs_re_le_norm _).trans (hB_bound (extWord u))
    have hre_bounds := abs_le.mp hre_abs
    exact ⟨div_nonneg (by linarith) hhN_pos.le,
      div_le_div_of_nonneg_right (by linarith) hhN_pos.le⟩
  have him_range : ∀ u : Fin N → Bool,
      0 ≤ ((binaryEval z (extWord u)).im + B) / hN_step ∧
        ((binaryEval z (extWord u)).im + B) / hN_step ≤ 2 * B / hN_step := fun u ↦ by
    have him_abs : |(binaryEval z (extWord u)).im| ≤ B :=
      (Complex.abs_im_le_norm _).trans (hB_bound (extWord u))
    have him_bounds := abs_le.mp him_abs
    exact ⟨div_nonneg (by linarith) hhN_pos.le,
      div_le_div_of_nonneg_right (by linarith) hhN_pos.le⟩
  have hfloor_lt : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * B / hN_step → Nat.floor x < M_grid := fun _ _ hxhi ↦
    Nat.lt_succ_of_le (Nat.floor_mono hxhi)
  have hgrid_inj : Function.Injective grid := by
    intro u v huv
    by_contra hne
    have hdist_ge := hpair_dist u v hne
    have hfst : (grid u).1.val = (grid v).1.val := congrArg (fun p ↦ p.1.val) huv
    have hsnd : (grid u).2.val = (grid v).2.val := congrArg (fun p ↦ p.2.val) huv
    have hxu_eq : Nat.floor (((binaryEval z (extWord u)).re + B) / hN_step) =
        Nat.floor (((binaryEval z (extWord v)).re + B) / hN_step) := by
      dsimp only [grid] at hfst
      have h1 := Nat.le_sub_one_of_lt (hfloor_lt _ (hre_range u).1 (hre_range u).2)
      have h2 := Nat.le_sub_one_of_lt (hfloor_lt _ (hre_range v).1 (hre_range v).2)
      rwa [min_eq_left h1, min_eq_left h2] at hfst
    have hyu_eq : Nat.floor (((binaryEval z (extWord u)).im + B) / hN_step) =
        Nat.floor (((binaryEval z (extWord v)).im + B) / hN_step) := by
      dsimp only [grid] at hsnd
      have h1 := Nat.le_sub_one_of_lt (hfloor_lt _ (him_range u).1 (him_range u).2)
      have h2 := Nat.le_sub_one_of_lt (hfloor_lt _ (him_range v).1 (him_range v).2)
      rwa [min_eq_left h1, min_eq_left h2] at hsnd
    have hre_diff : |(binaryEval z (extWord u) - binaryEval z (extWord v)).re| < hN_step := by
      set n0 := Nat.floor (((binaryEval z (extWord u)).re + B) / hN_step)
      have h1 : (n0 : ℝ) ≤ ((binaryEval z (extWord u)).re + B) / hN_step :=
        Nat.floor_le (hre_range u).1
      have h2 : ((binaryEval z (extWord u)).re + B) / hN_step < (n0 : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h3 : (n0 : ℝ) ≤ ((binaryEval z (extWord v)).re + B) / hN_step :=
        hxu_eq ▸ Nat.floor_le (hre_range v).1
      have h4 : ((binaryEval z (extWord v)).re + B) / hN_step < (n0 : ℝ) + 1 :=
        hxu_eq ▸ Nat.lt_floor_add_one _
      have hdiff_div : |(((binaryEval z (extWord u)).re + B) / hN_step) -
          (((binaryEval z (extWord v)).re + B) / hN_step)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have hnorm_div : |((binaryEval z (extWord u) - binaryEval z (extWord v)).re)| / hN_step =
          |(((binaryEval z (extWord u)).re + B) / hN_step) -
            (((binaryEval z (extWord v)).re + B) / hN_step)| := by
        rw [Complex.sub_re, ← abs_of_pos hhN_pos, ← abs_div]
        congr 1
        rw [abs_of_pos hhN_pos]
        ring
      rw [← div_lt_one hhN_pos, hnorm_div]
      exact hdiff_div
    have him_diff : |(binaryEval z (extWord u) - binaryEval z (extWord v)).im| < hN_step := by
      set n0 := Nat.floor (((binaryEval z (extWord u)).im + B) / hN_step)
      have h1 : (n0 : ℝ) ≤ ((binaryEval z (extWord u)).im + B) / hN_step :=
        Nat.floor_le (him_range u).1
      have h2 : ((binaryEval z (extWord u)).im + B) / hN_step < (n0 : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h3 : (n0 : ℝ) ≤ ((binaryEval z (extWord v)).im + B) / hN_step :=
        hyu_eq ▸ Nat.floor_le (him_range v).1
      have h4 : ((binaryEval z (extWord v)).im + B) / hN_step < (n0 : ℝ) + 1 :=
        hyu_eq ▸ Nat.lt_floor_add_one _
      have hdiff_div : |(((binaryEval z (extWord u)).im + B) / hN_step) -
          (((binaryEval z (extWord v)).im + B) / hN_step)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have hnorm_div : |((binaryEval z (extWord u) - binaryEval z (extWord v)).im)| / hN_step =
          |(((binaryEval z (extWord u)).im + B) / hN_step) -
            (((binaryEval z (extWord v)).im + B) / hN_step)| := by
        rw [Complex.sub_im, ← abs_of_pos hhN_pos, ← abs_div]
        congr 1
        rw [abs_of_pos hhN_pos]
        ring
      rw [← div_lt_one hhN_pos, hnorm_div]
      exact hdiff_div
    have hdist_lt : dist (binaryEval z (extWord u)) (binaryEval z (extWord v)) < δ * ‖z‖ ^ N := by
      rw [dist_eq_norm]
      calc ‖binaryEval z (extWord u) - binaryEval z (extWord v)‖
          ≤ |(binaryEval z (extWord u) - binaryEval z (extWord v)).re| +
              |(binaryEval z (extWord u) - binaryEval z (extWord v)).im| :=
              Complex.norm_le_abs_re_add_abs_im _
        _ < hN_step + hN_step := add_lt_add hre_diff him_diff
        _ = δ * ‖z‖ ^ N := by dsimp only [hN_step]; ring
    linarith
  have hcard_le : (2 : ℕ) ^ N ≤ M_grid ^ 2 := by
    have hle := Fintype.card_le_of_injective grid hgrid_inj
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
      sq] using hle
  have hcard_real : ((2 : ℝ) ^ N) ≤ (M_grid : ℝ) ^ 2 := by exact_mod_cast hcard_le
  have hM_le : (M_grid : ℝ) ≤ 2 * B / hN_step + 1 := by
    dsimp only [M_grid]
    have hfl := Nat.floor_le (div_nonneg (by positivity) hhN_pos.le : 0 ≤ 2 * B / hN_step)
    push_cast
    linarith
  have h2B_eq : 2 * B / hN_step = 4 * B / (δ * ‖z‖ ^ N) := by
    dsimp only [hN_step]
    ring
  have hpow_zpos : 0 < ‖z‖ ^ N := pow_pos hzpos N
  have hbound : (2 * ‖z‖ ^ 2) ^ N ≤ (4 * B / δ + 1) ^ 2 := by
    have h1 : (2 * ‖z‖ ^ 2) ^ N = (2 : ℝ) ^ N * (‖z‖ ^ N) ^ 2 := by ring
    have h2 : (M_grid : ℝ) * ‖z‖ ^ N ≤ 4 * B / δ + 1 := by
      calc (M_grid : ℝ) * ‖z‖ ^ N
          ≤ (4 * B / (δ * ‖z‖ ^ N) + 1) * ‖z‖ ^ N := by
              gcongr
              linarith [hM_le, h2B_eq]
        _ = 4 * B / δ + ‖z‖ ^ N := by field_simp [hpow_zpos.ne', hδpos.ne']
        _ ≤ 4 * B / δ + 1 := by
              gcongr
              exact pow_le_one₀ (norm_nonneg z) hzhi.le
    calc (2 * ‖z‖ ^ 2) ^ N
        = (2 : ℝ) ^ N * (‖z‖ ^ N) ^ 2 := h1
      _ ≤ (M_grid : ℝ) ^ 2 * (‖z‖ ^ N) ^ 2 := by gcongr
      _ = ((M_grid : ℝ) * ‖z‖ ^ N) ^ 2 := by ring
      _ ≤ (4 * B / δ + 1) ^ 2 := by
          gcongr
  linarith

/-- **Bousch's outer annulus theorem for `{-1, 0, 1}`.** Every complex number `z` with
`(Real.sqrt 2)⁻¹ ≤ ‖z‖` and `‖z‖ < 1` is a root in `Metric.ball (0 : ℂ) 1` of a power series
with coefficients in `{-1, 0, 1}` and constant coefficient `1`. -/
theorem bousch_ternary_annulus_subset_unitSigmaSet :
    {z : ℂ | (Real.sqrt 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ unitSigmaSet ternaryAlphabet := by
  have hinner : {z : ℂ | (Real.sqrt 2)⁻¹ < ‖z‖ ∧ ‖z‖ < 1} ⊆ unitSigmaSet ternaryAlphabet := by
    rintro z ⟨hzlo, hzhi⟩
    have hzpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) hzlo
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
    have hnot_inj := not_injective_binaryEval hzlo hzhi
    rw [Function.not_injective_iff] at hnot_inj
    obtain ⟨b, b', hbb'_eq, hbb'_ne⟩ := hnot_inj
    have hex_diff : ∃ k : ℕ, b k ≠ b' k := by
      by_contra hnone
      push Not at hnone
      exact hbb'_ne (funext hnone)
    let k0 : ℕ := Nat.find hex_diff
    have hk0_ne : b k0 ≠ b' k0 := Nat.find_spec hex_diff
    have hk0_min : ∀ j < k0, b j = b' j := fun j hj ↦
      by_contra fun hne ↦ Nat.find_min hex_diff hj hne
    have hsum_diff : Summable (fun j : ℕ ↦ (binaryDigit (b j) - binaryDigit (b' j)) * z ^ j) :=
      ((summable_binaryEval hzhi b).sub (summable_binaryEval hzhi b')).congr fun j ↦ by ring
    have htsum_diff_zero :
        (∑' j : ℕ, (binaryDigit (b j) - binaryDigit (b' j)) * z ^ j) = 0 := by
      have hsub : (∑' j : ℕ, (binaryDigit (b j) - binaryDigit (b' j)) * z ^ j) =
          binaryEval z b - binaryEval z b' := by
        rw [binaryEval, binaryEval, ← (summable_binaryEval hzhi b).tsum_sub
          (summable_binaryEval hzhi b')]
        exact tsum_congr fun j ↦ by ring
      rw [hsub, hbb'_eq, sub_self]
    have hsum_shift :
        Summable (fun m : ℕ ↦
          (binaryDigit (b (m + k0)) - binaryDigit (b' (m + k0))) * z ^ (m + k0)) :=
      (summable_nat_add_iff k0).mpr hsum_diff
    have hhead_zero :
        ∑ j ∈ Finset.range k0, (binaryDigit (b j) - binaryDigit (b' j)) * z ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hk0_min j (Finset.mem_range.mp hj), sub_self, zero_mul]
    have htsum_shift_zero :
        (∑' m : ℕ, (binaryDigit (b (m + k0)) - binaryDigit (b' (m + k0))) * z ^ (m + k0)) = 0 := by
      have h := hsum_diff.sum_add_tsum_nat_add k0
      rw [hhead_zero, zero_add, htsum_diff_zero] at h
      exact h
    let d0 : ℂ := binaryDigit (b k0) - binaryDigit (b' k0)
    have hd0_cases : d0 = 1 ∨ d0 = -1 := by
      cases hb0 : b k0 <;> cases hb0' : b' k0
      · exact absurd (hb0.trans hb0'.symm) hk0_ne
      · right; simp [d0, binaryDigit, hb0, hb0']
      · left; simp [d0, binaryDigit, hb0, hb0']
      · exact absurd (hb0.trans hb0'.symm) hk0_ne
    have hd0_ne : d0 ≠ 0 := by
      rcases hd0_cases with h | h <;> simp [h]
    let p : ℕ → ℂ := fun m ↦ (binaryDigit (b (m + k0)) - binaryDigit (b' (m + k0))) / d0
    have hp_mem : ∀ m : ℕ, p m ∈ ternaryAlphabet := by
      intro m
      dsimp only [p]
      cases b (m + k0) <;> cases b' (m + k0) <;> rcases hd0_cases with hd | hd <;>
        simp [binaryDigit, hd]
    have hp0 : p 0 = 1 := by
      dsimp only [p, d0]
      rw [zero_add, div_self hd0_ne]
    have hfactor : ∀ m : ℕ, p m * z ^ m = (d0 * z ^ k0)⁻¹ *
        ((binaryDigit (b (m + k0)) - binaryDigit (b' (m + k0))) * z ^ (m + k0)) := by
      intro m
      dsimp only [p]
      rw [pow_add, add_comm m k0]
      field_simp [hd0_ne, pow_ne_zero k0 hzne]
    have hpsum : Summable (fun m : ℕ ↦ p m * z ^ m) :=
      (hsum_shift.mul_left (d0 * z ^ k0)⁻¹).congr fun m ↦ (hfactor m).symm
    have hproot : (∑' m : ℕ, p m * z ^ m) = 0 := by
      have hcongr : (fun m : ℕ ↦ p m * z ^ m) = fun m ↦ (d0 * z ^ k0)⁻¹ *
          ((binaryDigit (b (m + k0)) - binaryDigit (b' (m + k0))) * z ^ (m + k0)) :=
        funext hfactor
      rw [hcongr, tsum_mul_left, htsum_shift_zero, mul_zero]
    exact ⟨mem_ball_zero_iff.mpr hzhi, p, hp_mem, hp0, hpsum, hproot⟩
  intro z hz
  rcases eq_or_lt_of_le hz.1 with hzeq | hzlt
  · have hcl : z ∈ closure (unitSigmaSet ternaryAlphabet) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hznorm : ‖z‖ = (Real.sqrt 2)⁻¹ := hzeq.symm
      have hzpos : 0 < ‖z‖ := hznorm.symm ▸ inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
      have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hzlt1 : ‖z‖ < 1 := hznorm ▸ inv_lt_one_of_one_lt₀ hsqrt_gt1
      obtain ⟨t, ht1, ht_hi⟩ := exists_between (lt_min ((one_lt_inv₀ hzpos).mpr hzlt1)
        (by linarith [div_pos hε hzpos] : 1 < 1 + ε / ‖z‖))
      have ht_inv : t < ‖z‖⁻¹ := lt_of_lt_of_le ht_hi (min_le_left _ _)
      have ht_eps : t < 1 + ε / ‖z‖ := lt_of_lt_of_le ht_hi (min_le_right _ _)
      have ht0 : 0 ≤ t := le_trans zero_le_one ht1.le
      refine ⟨(t : ℂ) * z, hinner ⟨?_, ?_⟩, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        calc (Real.sqrt 2)⁻¹ = 1 * ‖z‖ := by rw [one_mul, hznorm]
          _ < t * ‖z‖ := mul_lt_mul_of_pos_right ht1 hzpos
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        exact (mul_lt_mul_of_pos_right ht_inv hzpos).trans_eq (inv_mul_cancel₀ hzpos.ne')
      · rw [dist_comm, dist_eq_norm]
        have hdiff : (t : ℂ) * z - z = ((t - 1 : ℝ) : ℂ) * z := by push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le)]
        calc (t - 1) * ‖z‖ < (ε / ‖z‖) * ‖z‖ := mul_lt_mul_of_pos_right (by linarith) hzpos
          _ = ε := div_mul_cancel₀ ε hzpos.ne'
    rw [← closure_unitSigmaSet_inter_ball_eq isCompact_ternaryAlphabet]
    exact ⟨hcl, mem_ball_zero_iff.mpr hz.2⟩
  · exact hinner ⟨hzlt, hz.2⟩

end BouschAnnulus

end ConstrainedPowerSeries
