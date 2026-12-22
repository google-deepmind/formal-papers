module

public import PaperLib.Analysis.Normed.Rosenthal
public import PaperLib.Analysis.LocallyConvex.WeakAngelic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.Normed.WeakStarBlocks
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Reflexive

/-!
# Odell--Rosenthal--Haydon Sequential Bidual Criterion and Bourgain--Diestel Theorem

This module proves the Odell--Rosenthal--Haydon double-dual sequential convergence theorem for
weakly Cauchy sequences in Banach spaces not containing `ℓ¹` under standard Lean axioms (via the
Bourgain--Haydon weak-$*$ convex-block convergence theorem in
`PaperLib.Analysis.Normed.WeakStarBlocks`), deduces the Bourgain--Diestel limited weak
compactness theorem via Rosenthal's `ℓ¹` theorem and weak angelicity, and proves reflexive and `c₀`
base cases together with hypothesis-sharpness counterexamples under standard Lean axioms:

1. **Sequential weak-$*$ evaluation and limited sets (`NormedSpace.IsLimitedSet`)**:
   norm-boundedness of weakly Cauchy sequences (`WeakSpace.IsWeaklyCauchySeq.isBounded_range`),
   iterated weak-$*$/weak vanishing along weakly convergent sequences
   (`WeakSpace.eventually_norm_apply_lt_of_tendsto_toWeakSpace`), norm-boundedness of weak-$*$-null
   sequences on Banach spaces (`StrongDual.isBounded_range_of_tendsto_toWeakDual_zero`), and
   limited subsets (`NormedSpace.IsLimitedSet`, `NormedSpace.IsLimitedSet.isBounded`).
2. **Odell--Rosenthal--Haydon sequential weak convergence theorem and Bourgain--Diestel
   corollaries**: `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq`, its
   unbounded-`χ` variant `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq'`,
   the full equivalence `NormedSpace.exists_tendsto_toWeakSpace_iff_of_not_isEllOneSeq`, and the
   Bourgain--Diestel limited weak compactness theorem
   (`NormedSpace.isRelSeqCompact_toWeakSpace_of_not_isEllOneSeq`,
   `NormedSpace.isCompact_closure_toWeakSpace_of_not_isEllOneSeq`,
   `NormedSpace.IsLimitedSet.isCompact_closure_toWeakSpace`).
3. **Reflexive and `c₀` direct proofs under standard Lean axioms**:
   - *Reflexive spaces*: `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_surjective` and
     `NormedSpace.not_isEllOneSeq_of_surjective_inclusionInDoubleDual` when
     `Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)`.
   - *Non-reflexive Banach space `C₀(ℕ, 𝕜)` without `ℓ¹`*:
     `ZeroAtInftyContinuousMap.not_isEllOneSeq` and
     `ZeroAtInftyContinuousMap.tendsto_toWeakSpace_of_isWeaklyCauchySeq`.
4. **Unmarked hypothesis-sharpness counterexamples under standard Lean axioms**:
   - *Necessity of weak-$*$-null vanishing*: on `C₀(ℕ, ℝ)`, the partial sums
     `ZeroAtInftyContinuousMap.partialSumOne ℝ` form a weakly Cauchy sequence in a complete Banach
     space containing no `ℓ¹`-sequence, yet fail the weak-$*$-null vanishing hypothesis and admit
     no weak limit (`ZeroAtInftyContinuousMap.bourgainDiestel_counterexample_c0_real`).
   - *Necessity of `[CompleteSpace E]`*: on the incomplete finitely-supported subspace
     `TauCeti.finiteSupportL2 ℝ` of `ℓ²(ℕ, ℝ)`, no `ℓ¹`-sequence exists and the dyadic partial
     sums `lp.dyadicPartialSum` satisfy both weak Cauchyness and bounded weak-$*$-null vanishing,
     yet admit no weak limit (`lp.bourgainDiestel_counterexample_incomplete_lp_two_real`).

## Main definitions

- `NormedSpace.IsLimitedSet`: limited subsets of a normed space.
- `ZeroAtInftyContinuousMap.partialSumOne`: partial sums in `C₀(ℕ, 𝕜)` used in the weak-$*$-null
  sharpness counterexample.
- `lp.dyadicPartialSum`: dyadic partial sums in `TauCeti.finiteSupportL2 ℝ` used in the
  completeness sharpness counterexample.

## Main results

- `WeakSpace.IsWeaklyCauchySeq.isBounded_range`,
  `WeakSpace.eventually_norm_apply_lt_of_tendsto_toWeakSpace`
- `StrongDual.isBounded_range_of_tendsto_toWeakDual_zero`
- `NormedSpace.IsLimitedSet.isBounded`
- `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq`,
  `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq'`,
  `NormedSpace.exists_tendsto_toWeakSpace_iff_of_not_isEllOneSeq`,
  `NormedSpace.isRelSeqCompact_toWeakSpace_of_not_isEllOneSeq`,
  `NormedSpace.isCompact_closure_toWeakSpace_of_not_isEllOneSeq`,
  `NormedSpace.IsLimitedSet.isRelSeqCompact_toWeakSpace`,
  `NormedSpace.IsLimitedSet.isCompact_closure_toWeakSpace`
- `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_surjective`,
  `NormedSpace.not_isEllOneSeq_of_surjective_inclusionInDoubleDual`
- `ZeroAtInftyContinuousMap.not_isEllOneSeq`,
  `ZeroAtInftyContinuousMap.tendsto_toWeakSpace_of_isWeaklyCauchySeq`,
  `ZeroAtInftyContinuousMap.isWeaklyCauchySeq_partialSumOne`,
  `ZeroAtInftyContinuousMap.not_exists_tendsto_toWeakSpace_partialSumOne`,
  `ZeroAtInftyContinuousMap.bourgainDiestel_counterexample_c0_real`
- `lp.not_isEllOneSeq_finiteSupportL2`,
  `lp.isWeaklyCauchySeq_dyadicPartialSum`, `lp.eventually_norm_apply_dyadicPartialSum_lt`,
  `lp.not_exists_tendsto_toWeakSpace_dyadicPartialSum`,
  `lp.bourgainDiestel_counterexample_incomplete_lp_two_real`

## References

* Jean Bourgain and Joe Diestel, *Limited operators and strict cosingularity*, Mathematische
  Nachrichten, vol. 119, no. 1, 1984, pp. 55–58, doi:10.1002/mana.19841190105.
* Joseph Diestel, *Sequences and Series in Banach Spaces*, Graduate Texts in Mathematics, vol. 92,
  Springer, 1984, doi:10.1007/978-1-4612-5200-9.
* Marián Fabian, Petr Habala, Petr Hájek, Vicente Montesinos, and Václav Zizler, *Banach Space
  Theory*, CMS Books in Mathematics, Springer, 2010, doi:10.1007/978-1-4419-7515-7.
* Fernando Albiac and Nigel J. Kalton, *Topics in Banach Space Theory*, Graduate Texts in
  Mathematics, vol. 233, Springer, 2016, doi:10.1007/978-3-319-31557-7.
* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

public section

open Bornology Filter Finset Function Metric Set TopologicalSpace Topology
open scoped BigOperators ENNReal NNReal ZeroAtInfty

/-! ### 1. Weakly Cauchy Sequences, Weak-$*$-Null Sequences, and Limited Sets -/

private lemma isBounded_range_of_cauchySeq_metric {α : Type*} [PseudoMetricSpace α] {u : ℕ → α}
    (hu : CauchySeq u) : IsBounded (range u) := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hsub : range u ⊆ (u '' (Finset.range N : Set ℕ)) ∪ Metric.ball (u N) 1 := by
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩
    · exact Or.inr (Metric.mem_ball.mpr (hN n (Nat.le_of_not_lt hn) N le_rfl))
  exact (((Finset.range N).finite_toSet.image u).isBounded.union Metric.isBounded_ball).subset hsub

namespace WeakSpace

section Preliminary

variable {𝕜 E : Type*} [RCLike 𝕜]

/-- Every weakly Cauchy sequence in a real or complex seminormed space is norm-bounded. -/
theorem IsWeaklyCauchySeq.isBounded_range [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : ℕ → E} (hx : IsWeaklyCauchySeq 𝕜 x) : IsBounded (range x) :=
  TauCeti.isBounded_range_of_forall_cauchySeq hx

/-- Along any weakly convergent sequence `x n → z` in a topological vector space over `𝕜 ∈ {ℝ, ℂ}`
and any weak-$*$-null sequence `χ m → 0` in `StrongDual 𝕜 E`, the evaluations `‖χ m (x n)‖` are
eventually smaller than `ε` in the iterated order `∀ᶠ m in atTop, ∀ᶠ n in atTop`. -/
theorem eventually_norm_apply_lt_of_tendsto_toWeakSpace [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {x : ℕ → E} {z : E}
    (hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E z)))
    {χ : ℕ → StrongDual 𝕜 E}
    (hχ : Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (x n)‖ < ε := by
  have hχz : Tendsto (fun m ↦ χ m z) atTop (𝓝 0) :=
    ((WeakDual.continuous_eval continuous_id z).tendsto 0).comp hχ
  filter_upwards [(Metric.tendsto_nhds.mp hχz) (ε / 2) (half_pos hε)] with m hm
  rw [dist_zero_right] at hm
  have hxn : Tendsto (fun n ↦ χ m (x n)) atTop (𝓝 (χ m z)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx (χ m)
  filter_upwards [(Metric.tendsto_nhds.mp hxn) (ε / 2) (half_pos hε)] with n hn
  rw [dist_eq_norm] at hn
  calc ‖χ m (x n)‖ = ‖(χ m (x n) - χ m z) + χ m z‖ := by ring_nf
    _ ≤ ‖χ m (x n) - χ m z‖ + ‖χ m z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn hm
    _ = ε := add_halves ε

end Preliminary

end WeakSpace

namespace StrongDual

/-- In a complete real or complex seminormed space, every weak-$*$-null sequence in `StrongDual 𝕜 E`
is operator-norm bounded by the Banach--Steinhaus theorem. -/
theorem isBounded_range_of_tendsto_toWeakDual_zero {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {χ : ℕ → StrongDual 𝕜 E}
    (hχ : Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0)) :
    IsBounded (range χ) := by
  have hpt (y : E) : ∃ C : ℝ, ∀ m : ℕ, ‖χ m y‖ ≤ C := by
    have hy : Tendsto (fun m ↦ χ m y) atTop (𝓝 0) :=
      ((WeakDual.continuous_eval continuous_id y).tendsto 0).comp hχ
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (isBounded_range_of_cauchySeq_metric hy.cauchySeq)
    exact ⟨C, fun m ↦ hC _ (mem_range_self m)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := χ) hpt
  exact isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨m, rfl⟩; exact hC m⟩

end StrongDual

namespace NormedSpace

section LimitedSet

/-- A subset `A` of a real or complex seminormed space `E` is *limited* if every weak-$*$-null
sequence `χ : ℕ → StrongDual 𝕜 E` converges uniformly to `0` on `A`. -/
@[expose] def IsLimitedSet (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A : Set E) : Prop :=
  ∀ χ : ℕ → StrongDual 𝕜 E,
    Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a ∈ A, ‖χ m a‖ < ε

/-- Explicit equational unfolding of `NormedSpace.IsLimitedSet`. -/
lemma isLimitedSet_def (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A : Set E) :
    IsLimitedSet 𝕜 A =
      (∀ χ : ℕ → StrongDual 𝕜 E,
        Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a ∈ A, ‖χ m a‖ < ε) :=
  rfl

/-- Logical characterization of `NormedSpace.IsLimitedSet`. -/
@[simp, grind =]
theorem isLimitedSet_iff {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A : Set E} :
    IsLimitedSet 𝕜 A ↔
      ∀ χ : ℕ → StrongDual 𝕜 E,
        Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a ∈ A, ‖χ m a‖ < ε :=
  Iff.rfl

/-- Every subset of a limited set is limited. -/
theorem IsLimitedSet.mono {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A B : Set E} (hB : IsLimitedSet 𝕜 B) (hAB : A ⊆ B) : IsLimitedSet 𝕜 A :=
  fun χ hχ ε hε ↦ (hB χ hχ ε hε).mono fun _ hm a ha ↦ hm a (hAB ha)

/-- Every limited subset of a real or complex normed space is norm-bounded (without completeness
assumptions on `E`). -/
theorem IsLimitedSet.isBounded {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A : Set E} (hA : IsLimitedSet 𝕜 A) : IsBounded A := by
  classical
  by_contra hnot
  rw [isBounded_iff_forall_norm_le] at hnot
  push Not at hnot
  choose a ha hnorm using fun m : ℕ ↦ hnot (((m : ℝ) + 1) ^ 2)
  have hnorm_ne (m : ℕ) : ‖a m‖ ≠ 0 := by
    have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    linarith [hnorm m]
  choose φ hφ_norm hφ_eval using fun m : ℕ ↦ exists_dual_vector 𝕜 (a m) (hnorm_ne m)
  let χ (m : ℕ) : StrongDual 𝕜 E := ((((m : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • φ m
  have hχ_norm (m : ℕ) : ‖χ m‖ = ((m : ℝ) + 1)⁻¹ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hm_pos), hφ_norm m, mul_one]
  have hχ_wstar : Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) := by
    refine ((IsInducing.induced _).tendsto_nhds_iff.trans tendsto_pi_nhds).mpr fun y ↦ ?_
    change Tendsto (fun m ↦ χ m y) atTop (𝓝 0)
    refine squeeze_zero_norm' (a := fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * ‖y‖) ?_
      (by simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖y‖)
    exact Eventually.of_forall fun m ↦ by
      simpa [hχ_norm m, one_div] using (χ m).le_opNorm y
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hA χ hχ_wstar 1 zero_lt_one)
  have hlt : ‖χ M (a M)‖ < 1 := hM M le_rfl (a M) (ha M)
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have heval_norm : ‖χ M (a M)‖ = ((M : ℝ) + 1)⁻¹ * ‖a M‖ := by
    change ‖((((M : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • φ M (a M)‖ = _
    rw [hφ_eval M, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hM_pos), abs_of_nonneg (norm_nonneg _)]
  have hgt : (M : ℝ) + 1 < ‖χ M (a M)‖ := by
    rw [heval_norm]
    calc (M : ℝ) + 1 = ((M : ℝ) + 1)⁻¹ * (((M : ℝ) + 1) ^ 2) := by field_simp
      _ < ((M : ℝ) + 1)⁻¹ * ‖a M‖ := mul_lt_mul_of_pos_left (hnorm M) (inv_pos.mpr hM_pos)
  linarith

end LimitedSet

/-! ### 2. Odell--Rosenthal--Haydon Theorem and Bourgain--Diestel Theorem -/

private lemma exists_dual_vanish_init_and_re_ge {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {Φ : StrongDual 𝕜 (StrongDual 𝕜 Y)} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ y : Y, δ ≤ ‖Φ - inclusionInDoubleDual 𝕜 Y y‖) (x : ℕ → Y) (m : ℕ) :
    ∃ ψ : StrongDual 𝕜 Y, ‖ψ‖ ≤ 1 ∧ (∀ k ≤ m, ψ (x k) = 0) ∧ δ / 2 ≤ RCLike.re (Φ ψ) := by
  have hex₀ : ∃ ψ₀ : StrongDual 𝕜 Y, ‖ψ₀‖ ≤ 1 ∧ (∀ k ≤ m, ψ₀ (x k) = 0) ∧ δ / 2 ≤ ‖Φ ψ₀‖ := by
    by_contra hnot
    push Not at hnot
    let V : Submodule 𝕜 (StrongDual 𝕜 Y) :=
      { carrier := {ψ | ∀ k ≤ m, ψ (x k) = 0}
        add_mem' := fun {ψ₁ ψ₂} h₁ h₂ k hk ↦ by simp [h₁ k hk, h₂ k hk]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c {ψ} h k hk ↦ by simp [h k hk] }
    have hnormV : ‖Φ.comp V.subtypeL‖ ≤ δ / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      by_cases hv : ‖(v : StrongDual 𝕜 Y)‖ = 0
      · have hv0 : (v : StrongDual 𝕜 Y) = 0 := norm_eq_zero.mp hv
        have : v = 0 := Subtype.ext hv0
        simp [this]
      · have hvpos : 0 < ‖(v : StrongDual 𝕜 Y)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
        let w : StrongDual 𝕜 Y := ((‖(v : StrongDual 𝕜 Y)‖⁻¹ : ℝ) : 𝕜) • (v : StrongDual 𝕜 Y)
        have hw_norm : ‖w‖ ≤ 1 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hvpos),
            inv_mul_cancel₀ (ne_of_gt hvpos)]
        have hw_van : ∀ k ≤ m, w (x k) = 0 := fun k hk ↦ by
          change ((‖(v : StrongDual 𝕜 Y)‖⁻¹ : ℝ) : 𝕜) * (v : StrongDual 𝕜 Y) (x k) = 0
          rw [v.property k hk, mul_zero]
        have hlt : ‖Φ w‖ < δ / 2 := hnot w hw_norm hw_van
        have heq : ‖Φ w‖ = ‖(v : StrongDual 𝕜 Y)‖⁻¹ * ‖Φ (v : StrongDual 𝕜 Y)‖ := by
          change ‖Φ (((‖(v : StrongDual 𝕜 Y)‖⁻¹ : ℝ) : 𝕜) • (v : StrongDual 𝕜 Y))‖ = _
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hvpos)]
        have hmul : ‖Φ (v : StrongDual 𝕜 Y)‖ < δ / 2 * ‖(v : StrongDual 𝕜 Y)‖ := by
          calc ‖Φ (v : StrongDual 𝕜 Y)‖
              = ‖(v : StrongDual 𝕜 Y)‖ * (‖(v : StrongDual 𝕜 Y)‖⁻¹ * ‖Φ (v : StrongDual 𝕜 Y)‖) := by
                  field_simp
            _ = ‖(v : StrongDual 𝕜 Y)‖ * ‖Φ w‖ := by rw [heq]
            _ < ‖(v : StrongDual 𝕜 Y)‖ * (δ / 2) := mul_lt_mul_of_pos_left hlt hvpos
            _ = δ / 2 * ‖(v : StrongDual 𝕜 Y)‖ := mul_comm _ _
        exact le_of_lt (by simpa [Submodule.norm_coe] using hmul)
    obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := exists_extension_norm_eq V (Φ.comp V.subtypeL)
    let Λ : StrongDual 𝕜 Y →ₗ[𝕜] 𝕜 := (Φ - Ψ).toLinearMap
    let T : StrongDual 𝕜 Y →ₗ[𝕜] (Fin (m + 1) → 𝕜) :=
      { toFun := fun ψ k ↦ ψ (x k)
        map_add' := fun ψ₁ ψ₂ ↦ funext fun k ↦ rfl
        map_smul' := fun c ψ ↦ funext fun k ↦ rfl }
    have hker : LinearMap.ker T ≤ LinearMap.ker Λ := fun ψ hψ ↦ by
      have hψV : ψ ∈ V := fun k hk ↦ by
        have := congrFun (LinearMap.mem_ker.mp hψ) ⟨k, Nat.lt_succ_of_le hk⟩
        exact this
      have hagree : Ψ ψ = Φ ψ := hΨ_ext ⟨ψ, hψV⟩
      rw [LinearMap.mem_ker]
      change Φ ψ - Ψ ψ = 0
      rw [hagree, sub_self]
    let Λq : (LinearMap.range T) →ₗ[𝕜] 𝕜 :=
      (Submodule.liftQ (LinearMap.ker T) Λ hker).comp
        (LinearMap.quotKerEquivRange T).symm.toLinearMap
    obtain ⟨μ, hμ⟩ := LinearMap.exists_extend Λq
    have hμT (ψ : StrongDual 𝕜 Y) : μ (T ψ) = Λ ψ := by
      have h1 : μ (T ψ) = Λq ⟨T ψ, LinearMap.mem_range_self T ψ⟩ :=
        congrArg (fun f : (LinearMap.range T) →ₗ[𝕜] 𝕜 ↦ f ⟨T ψ, LinearMap.mem_range_self T ψ⟩) hμ
      rw [h1]
      change Submodule.liftQ (LinearMap.ker T) Λ hker
        ((LinearMap.quotKerEquivRange T).symm ⟨T ψ, LinearMap.mem_range_self T ψ⟩) = Λ ψ
      have hq : (LinearMap.quotKerEquivRange T).symm ⟨T ψ, LinearMap.mem_range_self T ψ⟩ =
          Submodule.Quotient.mk ψ := by
        apply (LinearMap.quotKerEquivRange T).injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [hq, Submodule.liftQ_apply]
    let z : Y := ∑ k : Fin (m + 1), μ (Pi.single k 1) • x k
    have hdiff : Φ - inclusionInDoubleDual 𝕜 Y z = Ψ := by
      ext ψ
      have hTsum : T ψ = ∑ k : Fin (m + 1), ψ (x k) • Pi.single k (1 : 𝕜) := by
        ext j
        simp [T, Finset.sum_apply, Pi.single_apply]
      have hΛz : Λ ψ = inclusionInDoubleDual 𝕜 Y z ψ := by
        rw [← hμT ψ, hTsum, map_sum]
        change ∑ k : Fin (m + 1), μ (ψ (x k) • Pi.single k 1) = ψ z
        simp only [map_smul, smul_eq_mul, z, map_sum, mul_comm]
      have hsub : Φ ψ - Ψ ψ = inclusionInDoubleDual 𝕜 Y z ψ := hΛz
      change Φ ψ - inclusionInDoubleDual 𝕜 Y z ψ = Ψ ψ
      exact sub_eq_of_eq_add (by rw [← hsub]; ring)
    have hle : δ ≤ ‖Ψ‖ := hdiff ▸ hdist z
    linarith [hΨ_norm.trans_le hnormV]
  obtain ⟨ψ₀, hψ₀_norm, hψ₀_van, hψ₀_ge⟩ := hex₀
  have hΦ_pos : 0 < ‖Φ ψ₀‖ := lt_of_lt_of_le (half_pos hδ) hψ₀_ge
  have hΦ_ne : Φ ψ₀ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hΦ_pos)
  let u : 𝕜 := ((‖Φ ψ₀‖ : ℝ) : 𝕜) / Φ ψ₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hΦ_pos, div_self (ne_of_gt hΦ_pos)]
  refine ⟨u • ψ₀, ?_, fun k hk ↦ ?_, ?_⟩
  · rw [norm_smul, hu_norm, one_mul]
    exact hψ₀_norm
  · change u * ψ₀ (x k) = 0
    rw [hψ₀_van k hk, mul_zero]
  · have hΦu : Φ (u • ψ₀) = ((‖Φ ψ₀‖ : ℝ) : 𝕜) := by
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ hΦ_ne
    rw [hΦu, RCLike.ofReal_re]
    exact hψ₀_ge

private lemma le_of_mem_strictBlocks {I : ℕ → Finset ℕ} (hne : ∀ k, (I k).Nonempty)
    (hstrict : ∀ k, ∀ m₁ ∈ I k, ∀ m₂ ∈ I (k + 1), m₁ < m₂) :
    ∀ k, ∀ m ∈ I k, k ≤ m := by
  intro k
  induction k with
  | zero => intro m _; exact Nat.zero_le m
  | succ k ih =>
      intro m hm
      obtain ⟨m₁, hm₁⟩ := hne k
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih m₁ hm₁) (hstrict k m₁ hm₁ m hm))

/-- **Odell--Rosenthal--Haydon Sequential Bidual Convergence Theorem** (Odell--Rosenthal 1975,
*Israel J. Math.* 20, 375--384; Haydon 1976, *Math. Proc. Cambridge Philos. Soc.* 80, 269--276,
Thm. 3.3; Bourgain--Diestel 1984, *Math. Nachr.* 119, 55--58): in a Banach space `E` over
`𝕜 ∈ {ℝ, ℂ}` containing no `ℓ¹`-sequence, every weakly Cauchy sequence `x : ℕ → E` whose
evaluations along every norm-bounded weak-$*$-null sequence `χ : ℕ → StrongDual 𝕜 E` satisfy
`∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (x n)‖ < ε` for each `ε > 0` converges weakly in `E`. -/
theorem tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq.{u, v}
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E]
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y)
    {x : ℕ → E} (hcauchy : WeakSpace.IsWeaklyCauchySeq 𝕜 x)
    (hseq : ∀ χ : ℕ → StrongDual 𝕜 E, Bornology.IsBounded (Set.range χ) →
      Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (x n)‖ < ε) :
    ∃ z : E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E z)) := by
  let Y : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have : CompleteSpace Y := isClosed_closure.completeSpace_coe
  let xY : ℕ → Y := fun n ↦
    ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  have hcauchyY : WeakSpace.IsWeaklyCauchySeq 𝕜 xY := fun ψ ↦ by
    obtain ⟨φ, hφ, _⟩ := exists_extension_norm_eq Y ψ
    have hfun : (fun n ↦ ψ (xY n)) = fun n ↦ φ (x n) := funext fun n ↦ (hφ (xY n)).symm
    rw [hfun]
    exact hcauchy φ
  obtain ⟨M, _, hMxY⟩ := hcauchyY.isBounded_range.exists_pos_norm_le
  have hconvY (ψ : StrongDual 𝕜 Y) : ∃ c : 𝕜, Tendsto (fun n ↦ ψ (xY n)) atTop (𝓝 c) :=
    cauchySeq_tendsto_of_complete (hcauchyY ψ)
  choose L hL using hconvY
  let ΦY₀ : StrongDual 𝕜 Y →ₗ[𝕜] 𝕜 :=
    { toFun := L
      map_add' := fun ψ₁ ψ₂ ↦ tendsto_nhds_unique (hL (ψ₁ + ψ₂)) ((hL ψ₁).add (hL ψ₂))
      map_smul' := fun c ψ ↦ tendsto_nhds_unique (hL (c • ψ)) ((hL ψ).const_smul c) }
  let ΦY : StrongDual 𝕜 (StrongDual 𝕜 Y) := ΦY₀.mkContinuous M fun ψ ↦
    le_of_tendsto' (hL ψ).norm fun n ↦ by
      calc ‖ψ (xY n)‖ ≤ ‖ψ‖ * ‖xY n‖ := ψ.le_opNorm (xY n)
        _ ≤ ‖ψ‖ * M := mul_le_mul_of_nonneg_left (hMxY _ (mem_range_self n)) (norm_nonneg ψ)
        _ = M * ‖ψ‖ := mul_comm _ _
  by_cases hmem : ΦY ∈ Set.range (inclusionInDoubleDual 𝕜 Y)
  · obtain ⟨z, hz⟩ := hmem
    refine ⟨(z : E), TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ ?_⟩
    let ψ : StrongDual 𝕜 Y := φ.comp Y.subtypeL
    have hΦz : ΦY ψ = φ (z : E) :=
      congrArg (fun Ψ : StrongDual 𝕜 (StrongDual 𝕜 Y) ↦ Ψ ψ) hz.symm
    exact hΦz ▸ hL ψ
  · exfalso
    have hclosed : IsClosed (Set.range (inclusionInDoubleDual 𝕜 Y)) := by
      have hrange : Set.range (inclusionInDoubleDual 𝕜 Y) =
          Set.range (inclusionInDoubleDualLi (E := ↥Y) 𝕜) := rfl
      rw [hrange]
      exact (inclusionInDoubleDualLi (E := ↥Y) 𝕜).isometry.isClosedEmbedding.isClosed_range
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl ΦY hmem
    have hdist (y : Y) : δ ≤ ‖ΦY - inclusionInDoubleDual 𝕜 Y y‖ := by
      by_contra hlt
      push Not at hlt
      have hmem_ball : inclusionInDoubleDual 𝕜 Y y ∈ Metric.ball ΦY δ := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact hlt
      exact hball hmem_ball ⟨y, rfl⟩
    choose ψ hψ_norm hψ_van hψ_re using
      fun m : ℕ ↦ exists_dual_vanish_init_and_re_ge hδ hdist xY m
    have hex (m : ℕ) : ∃ fm : StrongDual 𝕜 E, (∀ y : Y, fm y = ψ m y) ∧ ‖fm‖ = ‖ψ m‖ :=
      exists_extension_norm_eq Y (ψ m)
    choose f hf_ext hf_norm using hex
    have hf_le (m : ℕ) : ‖f m‖ ≤ 1 := (hf_norm m).trans_le (hψ_norm m)
    have hf_bdd : IsBounded (range f) :=
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨m, rfl⟩; exact hf_le m⟩
    have hf_span_van (u : E) (hu : u ∈ Submodule.span 𝕜 (Set.range x)) :
        ∃ M₀ : ℕ, ∀ m ≥ M₀, f m u = 0 := by
      induction hu using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨k, rfl⟩ := hy
          refine ⟨k, fun m hm ↦ ?_⟩
          have : f m (xY k : E) = ψ m (xY k) := hf_ext m (xY k)
          exact this.trans (hψ_van m k hm)
      | zero => exact ⟨0, fun m _ ↦ map_zero (f m)⟩
      | add u₁ u₂ _ _ ih₁ ih₂ =>
          obtain ⟨M₁, hM₁⟩ := ih₁
          obtain ⟨M₂, hM₂⟩ := ih₂
          exact ⟨max M₁ M₂, fun m hm ↦ by
            rw [map_add, hM₁ m (le_of_max_le_left hm), hM₂ m (le_of_max_le_right hm), add_zero]⟩
      | smul c u _ ih =>
          obtain ⟨M₁, hM₁⟩ := ih
          exact ⟨M₁, fun m hm ↦ by rw [map_smul, hM₁ m hm, smul_zero]⟩
    have hf_tendsto_Y (y : Y) : Tendsto (fun m ↦ f m (y : E)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨u, hu_span, hu_dist⟩ := Metric.mem_closure_iff.mp y.property (ε / 2) (half_pos hε)
      obtain ⟨M₀, hM₀⟩ := hf_span_van u hu_span
      refine eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩
      rw [dist_zero_right]
      have hsub : f m (y : E) = f m ((y : E) - u) := by rw [map_sub, hM₀ m hm, sub_zero]
      rw [hsub]
      calc ‖f m ((y : E) - u)‖ ≤ ‖f m‖ * ‖(y : E) - u‖ := (f m).le_opNorm _
        _ ≤ 1 * ‖(y : E) - u‖ := mul_le_mul_of_nonneg_right (hf_le m) (norm_nonneg _)
        _ = dist (y : E) u := by rw [one_mul, dist_eq_norm]
        _ < ε / 2 := hu_dist
        _ < ε := half_lt_self hε
    obtain ⟨I, w, g, hIne, hwpos, hwsum, hIstrict, hg_tend⟩ :=
      PaperLib.NormedSpace.exists_convexBlock_tendsto_toWeakDual_of_not_isEllOneSeq hno hf_bdd
    let gk (k : ℕ) : StrongDual 𝕜 E := ∑ m ∈ I k, ((w k m : ℝ) : 𝕜) • f m
    have hgk_norm (k : ℕ) : ‖gk k‖ ≤ 1 := by
      calc ‖gk k‖ ≤ ∑ m ∈ I k, ‖((w k m : ℝ) : 𝕜) • f m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ I k, w k m := Finset.sum_le_sum fun m hm ↦ by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hwpos k m hm)]
            exact mul_le_of_le_one_right (le_of_lt (hwpos k m hm)) (hf_le m)
        _ = 1 := hwsum k
    have hg_zero_Y (y : Y) : g (y : E) = 0 := by
      have hg_eval : Tendsto (fun k ↦ gk k (y : E)) atTop (𝓝 (g (y : E))) :=
        ((WeakDual.continuous_eval continuous_id (y : E)).tendsto
          (StrongDual.toWeakDual g)).comp hg_tend
      have hgk_zero : Tendsto (fun k ↦ gk k (y : E)) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (hf_tendsto_Y y)) ε hε)
        refine eventually_atTop.mpr ⟨M₀, fun k hk ↦ ?_⟩
        rw [dist_zero_right]
        have heval : gk k (y : E) = ∑ m ∈ I k, ((w k m : ℝ) : 𝕜) * f m (y : E) := by
          simp [gk, RCLike.real_smul_eq_coe_mul]
        rw [heval]
        calc ‖∑ m ∈ I k, ((w k m : ℝ) : 𝕜) * f m (y : E)‖
            ≤ ∑ m ∈ I k, ‖((w k m : ℝ) : 𝕜) * f m (y : E)‖ := norm_sum_le _ _
          _ < ∑ m ∈ I k, w k m * ε := Finset.sum_lt_sum_of_nonempty (hIne k) fun m hm ↦ by
              rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hwpos k m hm)]
              have hmM : M₀ ≤ m := hk.trans (le_of_mem_strictBlocks hIne hIstrict k m hm)
              exact mul_lt_mul_of_pos_left (by simpa [dist_zero_right] using hM₀ m hmM)
                (hwpos k m hm)
          _ = ε := by rw [← Finset.sum_mul, hwsum k, one_mul]
      exact tendsto_nhds_unique hg_eval hgk_zero
    let χ (k : ℕ) : StrongDual 𝕜 E := gk k - g
    have hχ_bdd : IsBounded (range χ) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1 + ‖g‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hsub_le : ‖gk k - g‖ ≤ ‖gk k‖ + ‖g‖ := norm_sub_le _ _
      linarith [hgk_norm k]
    have hχ_wstar : Tendsto (fun k ↦ StrongDual.toWeakDual (χ k)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ StrongDual.toWeakDual (gk k) - StrongDual.toWeakDual g) atTop
          (𝓝 (StrongDual.toWeakDual g - StrongDual.toWeakDual g)) :=
        hg_tend.sub tendsto_const_nhds
      simpa only [χ, map_sub, sub_self] using hsub
    have hχ_lim (k : ℕ) :
        Tendsto (fun n ↦ RCLike.re (χ k (x n))) atTop
          (𝓝 (∑ m ∈ I k, w k m * RCLike.re (ΦY (ψ m)))) := by
      have hfn (m : ℕ) : Tendsto (fun n ↦ RCLike.re (f m (x n))) atTop
          (𝓝 (RCLike.re (ΦY (ψ m)))) := by
        have h1 (n : ℕ) : f m (x n) = ψ m (xY n) := hf_ext m (xY n)
        have hΦL : ΦY (ψ m) = L (ψ m) := rfl
        rw [hΦL]
        exact (RCLike.continuous_re.continuousAt.tendsto.comp (hL (ψ m))).congr fun n ↦
          congrArg RCLike.re (h1 n).symm
      have hsum_t : Tendsto (fun n ↦ ∑ m ∈ I k, w k m * RCLike.re (f m (x n))) atTop
          (𝓝 (∑ m ∈ I k, w k m * RCLike.re (ΦY (ψ m)))) := by
        refine Finset.induction_on (I k) (by simp) fun a s ha ih ↦ ?_
        simpa [Finset.sum_insert ha] using ((hfn a).const_mul (w k a)).add ih
      refine hsum_t.congr fun n ↦ ?_
      have hgxn : g (x n) = 0 := hg_zero_Y (xY n)
      simp only [χ, gk, sub_apply, hgxn, sub_zero, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, smul_eq_mul, map_sum, RCLike.re_ofReal_mul]
    have hχ_ge (k : ℕ) : δ / 2 ≤ ∑ m ∈ I k, w k m * RCLike.re (ΦY (ψ m)) := by
      calc δ / 2 = (∑ m ∈ I k, w k m) * (δ / 2) := by rw [hwsum k, one_mul]
        _ = ∑ m ∈ I k, w k m * (δ / 2) := Finset.sum_mul _ _ _
        _ ≤ ∑ m ∈ I k, w k m * RCLike.re (ΦY (ψ m)) := Finset.sum_le_sum fun m hm ↦
            mul_le_mul_of_nonneg_left (hψ_re m) (le_of_lt (hwpos k m hm))
    have hev_lt := hseq χ hχ_bdd hχ_wstar (δ / 4) (by positivity)
    obtain ⟨k, hk⟩ := hev_lt.exists
    have hev_gt : ∀ᶠ n in atTop, δ / 4 < ‖χ k (x n)‖ := by
      have hlt_lim : δ / 4 < ∑ m ∈ I k, w k m * RCLike.re (ΦY (ψ m)) := by
        linarith [hχ_ge k]
      filter_upwards [(hχ_lim k).eventually (lt_mem_nhds hlt_lim)] with n hn
      exact lt_of_lt_of_le hn (RCLike.re_le_norm _)
    obtain ⟨n, hn_lt, hn_gt⟩ := (hk.and hev_gt).exists
    linarith

section BourgainDiestelCorollaries

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Variant of `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq` omitting
the norm-boundedness hypothesis on the weak-$*$-null sequence `χ`. -/
theorem tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq'
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y)
    {x : ℕ → E} (hcauchy : WeakSpace.IsWeaklyCauchySeq 𝕜 x)
    (hseq : ∀ χ : ℕ → StrongDual 𝕜 E,
      Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (x n)‖ < ε) :
    ∃ z : E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E z)) :=
  tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq hno hcauchy
    fun χ _ hχ ↦ hseq χ hχ

/-- In a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}` containing no `ℓ¹`-sequence, a sequence `x : ℕ → E`
converges weakly in `E` if and only if it is weakly Cauchy and its bidual limit vanishes along
every weak-$*$-null sequence in `StrongDual 𝕜 E`. -/
theorem exists_tendsto_toWeakSpace_iff_of_not_isEllOneSeq
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y) {x : ℕ → E} :
    (∃ z : E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E z))) ↔
      WeakSpace.IsWeaklyCauchySeq 𝕜 x ∧
        ∀ χ : ℕ → StrongDual 𝕜 E,
          Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (x n)‖ < ε :=
  ⟨fun ⟨_, hz⟩ ↦ ⟨WeakSpace.IsWeaklyCauchySeq.of_tendsto_toWeakSpace hz,
      fun _ hχ _ hε ↦ WeakSpace.eventually_norm_apply_lt_of_tendsto_toWeakSpace hz hχ hε⟩,
    fun ⟨hc, hs⟩ ↦ tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq' hno hc hs⟩

/-- **Bourgain--Diestel relative weak sequential compactness**: in a Banach space `E` over
`𝕜 ∈ {ℝ, ℂ}` containing no `ℓ¹`-sequence, every bounded subset `A ⊆ E` on which weak-$*$-null
sequences in `StrongDual 𝕜 E` converge uniformly to `0` is relatively sequentially compact in
`WeakSpace 𝕜 E`. -/
theorem isRelSeqCompact_toWeakSpace_of_not_isEllOneSeq
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y) {A : Set E} (hs : IsBounded A)
    (hlim : ∀ χ : ℕ → StrongDual 𝕜 E,
      Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a ∈ A, ‖χ m a‖ < ε) :
    IsRelSeqCompact (toWeakSpace 𝕜 E '' A) := by
  intro u hu
  choose a haA hau using hu
  have ha_bdd : IsBounded (range a) := hs.subset (range_subset_iff.mpr haA)
  obtain ⟨φ, hφ, hor⟩ := exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq (𝕜 := 𝕜) ha_bdd
  have hcauchy : WeakSpace.IsWeaklyCauchySeq 𝕜 (a ∘ φ) :=
    hor.resolve_right (hno (a ∘ φ))
  obtain ⟨z, hz⟩ := tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq' hno hcauchy
    fun χ hχ ε hε ↦ (hlim χ hχ ε hε).mono fun m hm ↦ Eventually.of_forall fun k ↦ hm _ (haA (φ k))
  exact ⟨toWeakSpace 𝕜 E z, φ, hφ, hz.congr fun k ↦ hau (φ k)⟩

/-- **Bourgain--Diestel Limited Weak Compactness Theorem** (Bourgain--Diestel 1984, *Math. Nachr.*
119, 55--58): in a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}` containing no `ℓ¹`-sequence, every bounded
subset `A ⊆ E` on which weak-$*$-null sequences in `StrongDual 𝕜 E` converge uniformly to `0` has
compact closure in `WeakSpace 𝕜 E`. -/
theorem isCompact_closure_toWeakSpace_of_not_isEllOneSeq
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y) {A : Set E} (hs : IsBounded A)
    (hlim : ∀ χ : ℕ → StrongDual 𝕜 E,
      Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ a ∈ A, ‖χ m a‖ < ε) :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) :=
  isRelCompact_iff.mp <| ((WeakSpace.isRelCompact_tfae (toWeakSpace 𝕜 E '' A)).out 3 1).mp <|
    isRelSeqCompact_toWeakSpace_of_not_isEllOneSeq hno hs hlim

/-- Every limited subset of a Banach space containing no `ℓ¹`-sequence is relatively sequentially
compact in `WeakSpace 𝕜 E`. -/
theorem IsLimitedSet.isRelSeqCompact_toWeakSpace {A : Set E} (hA : IsLimitedSet 𝕜 A)
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y) :
    IsRelSeqCompact (toWeakSpace 𝕜 E '' A) :=
  isRelSeqCompact_toWeakSpace_of_not_isEllOneSeq hno hA.isBounded hA

/-- Every limited subset of a Banach space containing no `ℓ¹`-sequence has compact closure in
`WeakSpace 𝕜 E`. -/
theorem IsLimitedSet.isCompact_closure_toWeakSpace {A : Set E} (hA : IsLimitedSet 𝕜 A)
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y) :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) :=
  isCompact_closure_toWeakSpace_of_not_isEllOneSeq hno hA.isBounded hA

end BourgainDiestelCorollaries

/-! ### 3. Unmarked Base Case 1: Reflexive Spaces (Under Standard Lean Axioms) -/

section ReflexiveBaseCase

/-- In any real or complex seminormed space whose canonical evaluation
`NormedSpace.inclusionInDoubleDual 𝕜 E` is surjective (in particular, in every reflexive Banach
space), every weakly Cauchy sequence converges weakly in `E`. -/
theorem tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_surjective {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hsurj : Surjective (inclusionInDoubleDual 𝕜 E)) {x : ℕ → E}
    (hcauchy : WeakSpace.IsWeaklyCauchySeq 𝕜 x) :
    ∃ z : E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E z)) := by
  obtain ⟨M, _, hMx⟩ := hcauchy.isBounded_range.exists_pos_norm_le
  have hconv (φ : StrongDual 𝕜 E) : ∃ c : 𝕜, Tendsto (fun n ↦ φ (x n)) atTop (𝓝 c) :=
    cauchySeq_tendsto_of_complete (hcauchy φ)
  choose L hL using hconv
  let Φ₀ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜 :=
    { toFun := L
      map_add' := fun φ ψ ↦ tendsto_nhds_unique (hL (φ + ψ)) ((hL φ).add (hL ψ))
      map_smul' := fun c φ ↦ tendsto_nhds_unique (hL (c • φ)) ((hL φ).const_smul c) }
  let Φ : StrongDual 𝕜 (StrongDual 𝕜 E) := Φ₀.mkContinuous M fun φ ↦
    le_of_tendsto' (hL φ).norm fun n ↦ by
      calc ‖φ (x n)‖ ≤ ‖φ‖ * ‖x n‖ := φ.le_opNorm (x n)
        _ ≤ ‖φ‖ * M := mul_le_mul_of_nonneg_left (hMx _ (mem_range_self n)) (norm_nonneg φ)
        _ = M * ‖φ‖ := mul_comm _ _
  obtain ⟨z, hz⟩ := hsurj Φ
  refine ⟨z, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ ?_⟩
  have hΦz : Φ φ = φ z := congrArg (fun Ψ : StrongDual 𝕜 (StrongDual 𝕜 E) ↦ Ψ φ) hz.symm
  exact hΦz ▸ hL φ

/-- Every `ℓ¹`-sequence in a real or complex normed space is norm-bounded. -/
private lemma isBounded_range_of_isEllOneSeq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {y : ℕ → E} (hy : lp.IsEllOneSeq 𝕜 y) : IsBounded (range y) := by
  obtain ⟨S, e, he⟩ := hy
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (range y)).topologicalClosure
  refine isBounded_iff_forall_norm_le.mpr ⟨‖(e.symm : S →L[𝕜] Z)‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  let yn : Z := ⟨y n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  have h1 : ‖(e yn : lp (fun _ : ℕ ↦ 𝕜) 1)‖ = 1 := by
    rw [he n, lp.norm_single zero_lt_one, norm_one]
  calc ‖y n‖ = ‖yn‖ := (Submodule.norm_coe yn).symm
    _ = ‖e.symm (e yn)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖(e.symm : S →L[𝕜] Z)‖ * ‖e yn‖ := (e.symm : S →L[𝕜] Z).le_opNorm (e yn)
    _ = ‖(e.symm : S →L[𝕜] Z)‖ := by rw [← Submodule.norm_coe, h1, mul_one]

/-- No normed space `E` over `𝕜 ∈ {ℝ, ℂ}` with surjective `NormedSpace.inclusionInDoubleDual 𝕜 E`
contains an `ℓ¹`-sequence. -/
theorem not_isEllOneSeq_of_surjective_inclusionInDoubleDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hsurj : Surjective (inclusionInDoubleDual 𝕜 E)) (y : ℕ → E) :
    ¬ lp.IsEllOneSeq 𝕜 y := by
  intro hy
  have hcomp : IsCompact (closure (toWeakSpace 𝕜 E '' range y)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hsurj (isBounded_range_of_isEllOneSeq hy)
  have hseq : IsRelSeqCompact (toWeakSpace 𝕜 E '' range y) :=
    ((WeakSpace.isRelCompact_tfae (toWeakSpace 𝕜 E '' range y)).out 1 3).mp
      (isRelCompact_iff.mpr hcomp)
  obtain ⟨w, φ, hφ, hlim⟩ := hseq (fun n ↦ toWeakSpace 𝕜 E (y n))
    (fun n ↦ mem_image_of_mem _ (mem_range_self n))
  have hw : toWeakSpace 𝕜 E ((toWeakSpace 𝕜 E).symm w) = w :=
    (toWeakSpace 𝕜 E).apply_symm_apply w
  have hwc : WeakSpace.IsWeaklyCauchySeq 𝕜 (y ∘ φ) :=
    WeakSpace.IsWeaklyCauchySeq.of_tendsto_toWeakSpace
      (a := (toWeakSpace 𝕜 E).symm w) (hw.symm ▸ hlim)
  exact hy.not_isWeaklyCauchySeq_comp_strictMono hφ hwc

end ReflexiveBaseCase

end NormedSpace

/-! ### 4. Unmarked Base Case 2 and Sharpness Counterexample 1 on `C₀(ℕ, 𝕜)` -/

namespace ZeroAtInftyContinuousMap

section SeparableRCLike

private lemma separableSpace_rclike (𝕜 : Type*) [RCLike 𝕜] : SeparableSpace 𝕜 := by
  let qMap (p : ℚ × ℚ) : 𝕜 := (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
  refine ⟨⟨range qMap, countable_range qMap, Metric.dense_iff.mpr fun w ε hε ↦ ?_⟩⟩
  obtain ⟨a, ha₁, ha₂⟩ :=
    exists_rat_btwn (show RCLike.re w - ε / 2 < RCLike.re w + ε / 2 by linarith)
  obtain ⟨b, hb₁, hb₂⟩ :=
    exists_rat_btwn (show RCLike.im w - ε / 2 < RCLike.im w + ε / 2 by linarith)
  refine ⟨qMap (a, b), ?_, ⟨(a, b), rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : qMap (a, b) - w =
      (((a : ℝ) - RCLike.re w : ℝ) : 𝕜) + (((b : ℝ) - RCLike.im w : ℝ) : 𝕜) * RCLike.I := by
    calc qMap (a, b) - w
        = ((a : 𝕜) + (b : 𝕜) * RCLike.I) -
            ((RCLike.re w : 𝕜) + (RCLike.im w : 𝕜) * RCLike.I) := by rw [RCLike.re_add_im]
      _ = (((a : ℝ) - RCLike.re w : ℝ) : 𝕜) +
            (((b : ℝ) - RCLike.im w : ℝ) : 𝕜) * RCLike.I := by
          simp only [RCLike.ofReal_sub, RCLike.ofReal_ratCast]; ring
  have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  calc ‖qMap (a, b) - w‖
      ≤ ‖(((a : ℝ) - RCLike.re w : ℝ) : 𝕜)‖ +
          ‖(((b : ℝ) - RCLike.im w : ℝ) : 𝕜) * RCLike.I‖ := hdiff ▸ norm_add_le _ _
    _ ≤ |(a : ℝ) - RCLike.re w| + |(b : ℝ) - RCLike.im w| := by
        rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hI_le
    _ < ε / 2 + ε / 2 := add_lt_add (abs_lt.mpr ⟨by linarith, by linarith⟩)
        (abs_lt.mpr ⟨by linarith, by linarith⟩)
    _ = ε := add_halves ε

end SeparableRCLike

section C0BaseCaseAndCounterexample

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The Banach space `C₀(ℕ, 𝕜)` contains no `ℓ¹`-sequence: its strong dual is isometric to the
separable space `ℓ¹(ℕ, 𝕜)`, whereas an `ℓ¹`-sequence would admit uncountably many uniformly
separated Hahn--Banach extensions indexed by `Set ℕ`. -/
theorem not_isEllOneSeq (y : ℕ → C₀(ℕ, 𝕜)) : ¬ lp.IsEllOneSeq 𝕜 y := by
  classical
  intro hy
  have hsep_k : SeparableSpace 𝕜 := separableSpace_rclike 𝕜
  have hsep_l1 : SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) 1) := lp.separableSpace ENNReal.one_ne_top
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (lp (fun _ : ℕ ↦ 𝕜) 1)
  have hsep_dual : SeparableSpace (StrongDual 𝕜 C₀(ℕ, 𝕜)) :=
    ⟨⟨dualEquiv 𝕜 ℕ '' D, hDc.image _,
      (dualEquiv 𝕜 ℕ).surjective.denseRange.dense_image (dualEquiv 𝕜 ℕ).continuous hDd⟩⟩
  obtain ⟨M, hM, hMy⟩ := (NormedSpace.isBounded_range_of_isEllOneSeq hy).exists_pos_norm_le
  obtain ⟨S, e, he⟩ := hy
  let Z : Submodule 𝕜 C₀(ℕ, 𝕜) := (Submodule.span 𝕜 (range y)).topologicalClosure
  let indVec (A : Set ℕ) : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ⟨fun n ↦ if n ∈ A then 1 else 0,
      memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; dsimp; split_ifs <;> simp⟩⟩
  have hex (A : Set ℕ) : ∃ φ : StrongDual 𝕜 C₀(ℕ, 𝕜),
      ∀ n : ℕ, φ (y n) = if n ∈ A then 1 else 0 := by
    let ψ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
      lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top (indVec A)
    obtain ⟨φ, hφ_ext, -⟩ := exists_extension_norm_eq Z
      ((ψ.comp S.subtypeL).comp e.toContinuousLinearMap)
    refine ⟨φ, fun n ↦ ?_⟩
    have hyn : y n ∈ Z :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
    change φ (⟨y n, hyn⟩ : Z) = _
    rw [hφ_ext]
    change ψ (e ⟨y n, hyn⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) = _
    rw [he n]
    simp [ψ, indVec]
  choose φ hφ using hex
  let r : ℝ := 1 / (2 * M)
  have hr : 0 < r := by positivity
  let B (A : Set ℕ) : Set (StrongDual 𝕜 C₀(ℕ, 𝕜)) := Metric.ball (φ A) r
  have hdisj : Pairwise (Disjoint on B) := fun A₁ A₂ hne ↦
    Set.disjoint_left.mpr fun ξ hξ₁ hξ₂ ↦ by
      have hex_n : ∃ n : ℕ, (if n ∈ A₁ then (1 : 𝕜) else 0) ≠ (if n ∈ A₂ then 1 else 0) := by
        by_contra hnot
        push Not at hnot
        refine hne (Set.ext fun n ↦ ⟨fun hn1 ↦ ?_, fun hn2 ↦ ?_⟩)
        · by_contra hn2
          have h10 := hnot n
          simp [hn1, hn2] at h10
        · by_contra hn1
          have h10 := hnot n
          simp [hn1, hn2] at h10
      obtain ⟨n, hn_ne⟩ := hex_n
      have hval : ‖(φ A₁ - φ A₂) (y n)‖ = 1 := by
        change ‖φ A₁ (y n) - φ A₂ (y n)‖ = 1
        rw [hφ A₁ n, hφ A₂ n]
        by_cases h1 : n ∈ A₁ <;> by_cases h2 : n ∈ A₂
        · exact False.elim (hn_ne (by simp [h1, h2]))
        · simp [h1, h2]
        · simp [h1, h2]
        · exact False.elim (hn_ne (by simp [h1, h2]))
      have hle : 1 ≤ ‖φ A₁ - φ A₂‖ * M := by
        calc (1 : ℝ) = ‖(φ A₁ - φ A₂) (y n)‖ := hval.symm
          _ ≤ ‖φ A₁ - φ A₂‖ * ‖y n‖ := (φ A₁ - φ A₂).le_opNorm (y n)
          _ ≤ ‖φ A₁ - φ A₂‖ * M :=
              mul_le_mul_of_nonneg_left (hMy _ (mem_range_self n)) (norm_nonneg _)
      have hsep : 2 * r ≤ dist (φ A₁) (φ A₂) := by
        rw [dist_eq_norm]
        calc 2 * r = 1 / M := by dsimp [r]; ring
          _ ≤ ‖φ A₁ - φ A₂‖ := (div_le_iff₀ hM).mpr hle
      have hlt : dist (φ A₁) (φ A₂) < 2 * r := by
        calc dist (φ A₁) (φ A₂) ≤ dist (φ A₁) ξ + dist ξ (φ A₂) := dist_triangle _ ξ _
          _ < r + r := add_lt_add (Metric.mem_ball'.mp hξ₁) (Metric.mem_ball.mp hξ₂)
          _ = 2 * r := (two_mul r).symm
      linarith
  have hcnt : Countable (Set ℕ) := hdisj.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr hr)
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  obtain ⟨n, hn⟩ := hg {k : ℕ | k ∉ g k}
  by_cases hmem : n ∈ g n
  · exact (congrArg (n ∈ ·) hn ▸ hmem) hmem
  · exact hmem (congrArg (n ∈ ·) hn ▸ hmem)

/-- Direct proof under standard Lean axioms of the Odell--Rosenthal--Haydon sequential weak
convergence theorem on the non-reflexive Banach space `C₀(ℕ, 𝕜)`: every weakly Cauchy sequence
`x : ℕ → C₀(ℕ, 𝕜)` satisfying bounded weak-$*$-null iterated vanishing converges weakly in
`C₀(ℕ, 𝕜)`. -/
theorem tendsto_toWeakSpace_of_isWeaklyCauchySeq {x : ℕ → C₀(ℕ, 𝕜)}
    (hcauchy : WeakSpace.IsWeaklyCauchySeq 𝕜 x)
    (hseq : ∀ χ : ℕ → StrongDual 𝕜 C₀(ℕ, 𝕜), IsBounded (range χ) →
      Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (x n)‖ < ε) :
    ∃ z : C₀(ℕ, 𝕜), Tendsto (fun n ↦ toWeakSpace 𝕜 C₀(ℕ, 𝕜) (x n)) atTop
      (𝓝 (toWeakSpace 𝕜 C₀(ℕ, 𝕜) z)) := by
  obtain ⟨M, hM, hMx⟩ := hcauchy.isBounded_range.exists_pos_norm_le
  let δ (m : ℕ) : StrongDual 𝕜 C₀(ℕ, 𝕜) := evalCLM 𝕜 m
  have hcoord (m : ℕ) : ∃ c : 𝕜, Tendsto (fun n ↦ x n m) atTop (𝓝 c) := by
    simpa only [δ, evalCLM_apply] using cauchySeq_tendsto_of_complete (hcauchy (δ m))
  choose zFun hzFun using hcoord
  have hδ_bdd : IsBounded (range δ) := isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨m, rfl⟩
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      simpa [δ, one_mul] using norm_coe_le_norm f m⟩
  have hδ_wstar : Tendsto (fun m ↦ StrongDual.toWeakDual (δ m)) atTop (𝓝 0) := by
    simpa [δ, Nat.cofinite_eq_atTop] using tendsto_toWeakDual_evalCLM_cofinite 𝕜 (I := ℕ)
  have hz_cof : Tendsto zFun cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hseq δ hδ_bdd hδ_wstar (ε / 2) (half_pos hε)] with m hm
    rw [dist_zero_right]
    have hle : ‖zFun m‖ ≤ ε / 2 :=
      le_of_tendsto (hzFun m).norm (hm.mono fun n hn ↦ by simpa [δ] using hn.le)
    linarith
  let z : C₀(ℕ, 𝕜) := mkOfDiscrete zFun hz_cof
  have hz_norm : ‖z‖ ≤ M := (norm_le hM.le).mpr fun m ↦ by
    rw [coe_mkOfDiscrete]
    exact le_of_tendsto' (hzFun m).norm fun n ↦
      (norm_coe_le_norm (x n) m).trans (hMx _ (mem_range_self n))
  refine ⟨z, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun Λ ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a (k : ℕ) : ℝ := ‖Λ (single k 1)‖
  have ha : Summable a := summable_norm_apply_single_one Λ
  have ha_lim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 (∑' k, a k)) :=
    ha.hasSum.tendsto_sum_nat
  have h4M : 0 < 4 * M := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ha_lim) (ε / (4 * M))
    (div_pos hε h4M))
  have htail_lt : ∑' k, a k - ∑ k ∈ Finset.range N, a k < ε / (4 * M) := by
    have h := hN N le_rfl
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  let S : Set ℕ := (Finset.range N : Set ℕ)
  let Λtail : StrongDual 𝕜 C₀(ℕ, 𝕜) := Λ.comp (indicatorCLM 𝕜 Sᶜ)
  have hΛtail_single (k : ℕ) : ‖Λtail (single k 1)‖ = if k ∈ Finset.range N then 0 else a k := by
    by_cases hk : k ∈ Finset.range N
    · have h0 : indicatorCLM 𝕜 Sᶜ (single k (1 : 𝕜)) = 0 := by
        ext j
        by_cases hj : j = k
        · subst hj
          simp [S, Finset.mem_range.mp hk]
        · simp [S, hj]
      simp [Λtail, h0, hk]
    · have h1 : indicatorCLM 𝕜 Sᶜ (single k (1 : 𝕜)) = single k 1 :=
        indicatorCLM_eq_self fun j hj ↦ by
          have hjk : j ≠ k := fun heq ↦ hk (heq ▸ Finset.mem_coe.mp (not_not.mp hj))
          simp [single_apply, hjk]
      simp [Λtail, h1, hk, a]
  have hΛtail_norm : ‖Λtail‖ = ∑' k, a k - ∑ k ∈ Finset.range N, a k := by
    rw [norm_eq_tsum_norm_apply_single_one Λtail]
    simp_rw [hΛtail_single]
    have hsum1 : HasSum (fun k ↦ if k ∈ Finset.range N then a k else 0)
        (∑ k ∈ Finset.range N, a k) := by
      have hs : HasSum (fun k ↦ if k ∈ Finset.range N then a k else 0)
          (∑ k ∈ Finset.range N, if k ∈ Finset.range N then a k else 0) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp [hk]
      have hfeq : (∑ k ∈ Finset.range N, if k ∈ Finset.range N then a k else 0) =
          ∑ k ∈ Finset.range N, a k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      exact hfeq ▸ hs
    have hsum2 : Summable (fun k ↦ if k ∈ Finset.range N then 0 else a k) :=
      ha.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
        (fun k ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
    have htot := (hsum1.add hsum2.hasSum).unique (by
      convert ha.hasSum using 1
      ext k
      by_cases hk : k ∈ Finset.range N <;> simp [hk])
    linarith
  have hfin_lim : Tendsto (fun n ↦ Λ (indicatorCLM 𝕜 S (x n - z))) atTop (𝓝 0) := by
    have heq (n : ℕ) : Λ (indicatorCLM 𝕜 S (x n - z)) =
        ∑ k ∈ Finset.range N, (x n k - zFun k) • Λ (single k 1) := by
      rw [indicatorCLM_finset_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change Λ (single k ((x n - z) k)) = _
      rw [← smul_single_one, map_smul]
      simp [z]
    simp_rw [heq]
    have hsum_tend : ∀ m : ℕ,
        Tendsto (fun n ↦ ∑ k ∈ Finset.range m, (x n k - zFun k) • Λ (single k 1)) atTop (𝓝 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hterm : Tendsto (fun n ↦ (x n m - zFun m) • Λ (single m 1)) atTop (𝓝 0) := by
          simpa using ((hzFun m).sub_const (zFun m)).smul_const (Λ (single m 1))
        simp_rw [Finset.sum_range_succ]
        simpa using ih.add hterm
    exact hsum_tend N
  filter_upwards [(Metric.tendsto_nhds.mp hfin_lim) (ε / 2) (half_pos hε)] with n hn
  rw [dist_zero_right] at hn
  rw [dist_eq_norm, ← map_sub]
  have hsplit : x n - z = indicatorCLM 𝕜 S (x n - z) + indicatorCLM 𝕜 Sᶜ (x n - z) := by
    simpa using congrArg (· (x n - z)) (indicatorCLM_add_indicatorCLM_compl (R := 𝕜) S).symm
  have hdiff_norm : ‖x n - z‖ ≤ 2 * M := by
    calc ‖x n - z‖ ≤ ‖x n‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hMx _ (mem_range_self n)) hz_norm
      _ = 2 * M := (two_mul M).symm
  have htail_est : ‖Λtail (x n - z)‖ < ε / 2 := by
    calc ‖Λtail (x n - z)‖ ≤ ‖Λtail‖ * ‖x n - z‖ := Λtail.le_opNorm _
      _ ≤ ‖Λtail‖ * (2 * M) := mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _)
      _ < (ε / (4 * M)) * (2 * M) := by
          rw [hΛtail_norm]
          exact mul_lt_mul_of_pos_right htail_lt (by positivity)
      _ = ε / 2 := by field_simp; ring
  calc ‖Λ (x n - z)‖ = ‖Λ (indicatorCLM 𝕜 S (x n - z)) + Λtail (x n - z)‖ := by
        conv_lhs => rw [hsplit, map_add]
        rfl
    _ ≤ ‖Λ (indicatorCLM 𝕜 S (x n - z))‖ + ‖Λtail (x n - z)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn htail_est
    _ = ε := add_halves ε

variable (𝕜) in
/-- The `n`-th unit block `∑ k ∈ Finset.range (n + 1), single k 1` in `C₀(ℕ, 𝕜)`, which is weakly
Cauchy yet fails to converge weakly in `C₀(ℕ, 𝕜)`. -/
@[expose] noncomputable def partialSumOne (n : ℕ) : C₀(ℕ, 𝕜) :=
  ∑ k ∈ Finset.range (n + 1), single k 1

/-- Explicit equational unfolding of `ZeroAtInftyContinuousMap.partialSumOne`. -/
lemma partialSumOne_def (n : ℕ) :
    partialSumOne 𝕜 n = ∑ k ∈ Finset.range (n + 1), single k (1 : 𝕜) :=
  rfl

/-- Coordinate evaluation of `ZeroAtInftyContinuousMap.partialSumOne`. -/
@[simp, grind =]
theorem partialSumOne_apply (n k : ℕ) :
    partialSumOne 𝕜 n k = if k ≤ n then (1 : 𝕜) else 0 := by
  have h := sum_single_apply (fun _ : ℕ ↦ (1 : 𝕜)) (Finset.range (n + 1)) k
  simpa only [partialSumOne, Finset.mem_range, Nat.lt_succ_iff] using h

/-- The sequence `ZeroAtInftyContinuousMap.partialSumOne 𝕜` is weakly Cauchy in `C₀(ℕ, 𝕜)`. -/
theorem isWeaklyCauchySeq_partialSumOne : WeakSpace.IsWeaklyCauchySeq 𝕜 (partialSumOne 𝕜) := by
  intro Λ
  have hsum : Summable (fun k : ℕ ↦ Λ (single k 1)) :=
    (summable_norm_apply_single_one Λ).of_norm
  have hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), Λ (single k 1)) atTop
      (𝓝 (∑' k, Λ (single k 1))) :=
    (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
  simpa only [partialSumOne, map_sum] using hlim.cauchySeq

/-- The sequence `ZeroAtInftyContinuousMap.partialSumOne 𝕜` admits no weak limit in `C₀(ℕ, 𝕜)`. -/
theorem not_exists_tendsto_toWeakSpace_partialSumOne :
    ¬ ∃ z : C₀(ℕ, 𝕜), Tendsto (fun n ↦ toWeakSpace 𝕜 C₀(ℕ, 𝕜) (partialSumOne 𝕜 n)) atTop
      (𝓝 (toWeakSpace 𝕜 C₀(ℕ, 𝕜) z)) := by
  rintro ⟨z, hz⟩
  have hzk (k : ℕ) : z k = 1 := by
    have hev0 : Tendsto (fun n ↦ partialSumOne 𝕜 n k) atTop (𝓝 (z k)) := by
      simpa only [evalCLM_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz (evalCLM 𝕜 k)
    have hev' : Tendsto (fun n ↦ partialSumOne 𝕜 (n + k) k) atTop (𝓝 (z k)) :=
      (hev0.comp (tendsto_add_atTop_nat k)).congr fun _ ↦ rfl
    have hconst : (fun n : ℕ ↦ partialSumOne 𝕜 (n + k) k) = fun _ ↦ (1 : 𝕜) := by
      ext n
      simp
    exact tendsto_nhds_unique hev' (hconst ▸ tendsto_const_nhds)
  have hlim : Tendsto (⇑z) atTop (𝓝 (0 : 𝕜)) := by
    simpa [Nat.cofinite_eq_atTop] using z.tendsto_cofinite
  have hconst_z : (⇑z : ℕ → 𝕜) = fun _ ↦ (1 : 𝕜) := funext hzk
  have h10 : (1 : 𝕜) = 0 := tendsto_nhds_unique (hconst_z ▸ tendsto_const_nhds) hlim
  exact one_ne_zero h10

/-- **Hypothesis-sharpness counterexample 1 (necessity of weak-$*$-null vanishing)**: on the
nontrivial, complete, non-reflexive Banach space `C₀(ℕ, ℝ)`, no `ℓ¹`-sequence exists and
`partialSumOne ℝ` is weakly Cauchy, yet `partialSumOne ℝ` fails the bounded weak-$*$-null vanishing
condition and admits no weak limit in `C₀(ℕ, ℝ)`. -/
theorem bourgainDiestel_counterexample_c0_real :
    Nontrivial C₀(ℕ, ℝ) ∧
      CompleteSpace C₀(ℕ, ℝ) ∧
      ¬ Surjective (NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)) ∧
      (∀ y : ℕ → C₀(ℕ, ℝ), ¬ lp.IsEllOneSeq ℝ y) ∧
      WeakSpace.IsWeaklyCauchySeq ℝ (partialSumOne ℝ) ∧
      ¬ (∀ χ : ℕ → StrongDual ℝ C₀(ℕ, ℝ), IsBounded (range χ) →
          Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (partialSumOne ℝ n)‖ < ε) ∧
      ¬ ∃ z : C₀(ℕ, ℝ), Tendsto (fun n ↦ toWeakSpace ℝ C₀(ℕ, ℝ) (partialSumOne ℝ n)) atTop
        (𝓝 (toWeakSpace ℝ C₀(ℕ, ℝ) z)) :=
  ⟨⟨single 0 1, 0, fun h ↦ by simpa using congrArg (fun f : C₀(ℕ, ℝ) ↦ f 0) h⟩,
    inferInstance,
    not_surjective_inclusionInDoubleDual,
    not_isEllOneSeq,
    isWeaklyCauchySeq_partialSumOne,
    fun hseq ↦ not_exists_tendsto_toWeakSpace_partialSumOne
      (tendsto_toWeakSpace_of_isWeaklyCauchySeq isWeaklyCauchySeq_partialSumOne hseq),
    not_exists_tendsto_toWeakSpace_partialSumOne⟩

end C0BaseCaseAndCounterexample

end ZeroAtInftyContinuousMap

/-! ### 5. Unmarked Sharpness Counterexample 2: Necessity of Completeness (`S ≤ ℓ²(ℕ, ℝ)`) -/

namespace lp

section IncompleteCounterexample

private lemma single_mem_finiteSupportL2 (k : ℕ) (c : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 k c ∈ TauCeti.finiteSupportL2 ℝ := by
  rw [TauCeti.mem_finiteSupportL2_iff]
  refine (Set.finite_singleton k).subset fun j hj ↦ ?_
  by_contra hne
  rw [Set.mem_singleton_iff] at hne
  exact Function.mem_support.mp hj (by simp [lp.single_apply, hne])

private noncomputable def dyadicLimit : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k,
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <| by
      have hgeom : Summable (fun k : ℕ ↦ ((4 : ℝ)⁻¹) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine hgeom.congr fun k ↦ ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (4 : ℝ)⁻¹ ^ k = ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) ^ k := by norm_num
        _ = (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ k := mul_pow _ _ k
        _ = ((2 : ℝ)⁻¹ ^ k) ^ 2 := (sq _).symm⟩

/-- The `n`-th dyadic partial sum `∑ k ∈ Finset.range (n + 1), (2 : ℝ)⁻¹ ^ k • lp.single 2 k 1`
viewed in `TauCeti.finiteSupportL2 ℝ`. -/
@[expose] noncomputable def dyadicPartialSum (n : ℕ) : TauCeti.finiteSupportL2 ℝ :=
  ⟨∑ k ∈ Finset.range (n + 1), ((2 : ℝ)⁻¹ ^ k) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1,
    (TauCeti.finiteSupportL2 ℝ).sum_mem fun k _ ↦
      (TauCeti.finiteSupportL2 ℝ).smul_mem _ (by
        rw [TauCeti.mem_finiteSupportL2_iff]
        refine (Set.finite_singleton k).subset fun j hj ↦ ?_
        by_contra hne
        rw [Set.mem_singleton_iff] at hne
        exact Function.mem_support.mp hj (by simp [lp.single_apply, hne]))⟩

/-- Explicit equational characterization of `lp.dyadicPartialSum` via ambient coercion. -/
lemma dyadicPartialSum_def (n : ℕ) :
    (dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) =
      ∑ k ∈ Finset.range (n + 1), ((2 : ℝ)⁻¹ ^ k) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 :=
  rfl

/-- Ambient coercion of `lp.dyadicPartialSum`. -/
@[simp, grind =]
theorem coe_dyadicPartialSum (n : ℕ) :
    (dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) =
      ∑ k ∈ Finset.range (n + 1), ((2 : ℝ)⁻¹ ^ k) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 :=
  rfl

private lemma tendsto_coe_dyadicPartialSum :
    Tendsto (fun n ↦ (dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2)) atTop (𝓝 dyadicLimit) := by
  have hsum : HasSum (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ k) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1)
      dyadicLimit := by
    simpa only [← lp.single_smul, smul_eq_mul, mul_one, dyadicLimit, lp.coe_mk] using
      lp.hasSum_single (p := 2) (by norm_num) dyadicLimit
  exact (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl

private lemma cauchySeq_dyadicPartialSum : CauchySeq dyadicPartialSum := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp tendsto_coe_dyadicPartialSum.cauchySeq ε hε
  exact ⟨N, fun m hm n hn ↦ by simpa only [Subtype.dist_eq] using hN m hm n hn⟩

/-- The normed subspace `TauCeti.finiteSupportL2 𝕜` of `ℓ²(ℕ, 𝕜)` contains no `ℓ¹`-sequence. -/
theorem not_isEllOneSeq_finiteSupportL2 {𝕜 : Type*} [RCLike 𝕜]
    (y : ℕ → TauCeti.finiteSupportL2 𝕜) : ¬ IsEllOneSeq 𝕜 y := by
  intro hy
  obtain ⟨δ, hδ, hlow⟩ := hy.exists_lower_bound
  have hbdd_S : IsBounded (range y) := NormedSpace.isBounded_range_of_isEllOneSeq hy
  have hbdd_lp : IsBounded (range fun n ↦ (y n : lp (fun _ : ℕ ↦ 𝕜) 2)) := by
    have himg := (TauCeti.finiteSupportL2 𝕜).subtypeL.lipschitzWith.isBounded_image hbdd_S
    rwa [← range_comp] at himg
  have hy_lp : IsEllOneSeq 𝕜 (fun n ↦ (y n : lp (fun _ : ℕ ↦ 𝕜) 2)) := by
    rw [isEllOneSeq_iff_exists_lower_bound hbdd_lp]
    refine ⟨δ, hδ, fun s a ↦ ?_⟩
    have hcoe : (↑(∑ n ∈ s, a n • y n) : lp (fun _ : ℕ ↦ 𝕜) 2) =
        ∑ n ∈ s, a n • (y n : lp (fun _ : ℕ ↦ 𝕜) 2) := by
      simp
    rw [← hcoe, Submodule.norm_coe]
    exact hlow s a
  have hsurj : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)
  exact NormedSpace.not_isEllOneSeq_of_surjective_inclusionInDoubleDual hsurj _ hy_lp

/-- The sequence `lp.dyadicPartialSum` is weakly Cauchy in `TauCeti.finiteSupportL2 ℝ`. -/
theorem isWeaklyCauchySeq_dyadicPartialSum :
    WeakSpace.IsWeaklyCauchySeq ℝ dyadicPartialSum :=
  fun φ ↦ φ.uniformContinuous.comp_cauchySeq cauchySeq_dyadicPartialSum

/-- The sequence `lp.dyadicPartialSum` satisfies the bounded weak-$*$-null iterated vanishing
condition on `TauCeti.finiteSupportL2 ℝ`. -/
theorem eventually_norm_apply_dyadicPartialSum_lt
    {χ : ℕ → StrongDual ℝ (TauCeti.finiteSupportL2 ℝ)} (hbdd : IsBounded (range χ))
    (hwstar : Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (dyadicPartialSum n)‖ < ε := by
  obtain ⟨C, hC, hCχ⟩ := hbdd.exists_pos_norm_le
  have hex (m : ℕ) : ∃ ξ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ s : TauCeti.finiteSupportL2 ℝ, ξ s = χ m s) ∧ ‖ξ‖ = ‖χ m‖ := by
    obtain ⟨ξ, hξ, hnorm⟩ := exists_extension_norm_eq (TauCeti.finiteSupportL2 ℝ) (χ m)
    exact ⟨ξ, hξ, hnorm⟩
  choose ξ hξ_ext hξ_norm using hex
  have h4C : 0 < 4 * C := by positivity
  obtain ⟨s₀, hs₀_dist, hs₀_mem⟩ := Metric.dense_iff.mp (TauCeti.dense_finiteSupportL2 ℝ)
    dyadicLimit (ε / (4 * C)) (div_pos hε h4C)
  let s : TauCeti.finiteSupportL2 ℝ := ⟨s₀, hs₀_mem⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hs₀_dist
  have hχs : Tendsto (fun m ↦ χ m s) atTop (𝓝 0) :=
    ((WeakDual.continuous_eval continuous_id s).tendsto 0).comp hwstar
  have hn_ev : ∀ᶠ n in atTop, ‖(dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) - dyadicLimit‖ <
      ε / (4 * C) := by
    filter_upwards [(Metric.tendsto_nhds.mp tendsto_coe_dyadicPartialSum) (ε / (4 * C))
      (div_pos hε h4C)] with n hn
    rwa [dist_eq_norm] at hn
  filter_upwards [(Metric.tendsto_nhds.mp hχs) (ε / 4) (by positivity)] with m hm
  rw [dist_zero_right] at hm
  have hξC : ‖ξ m‖ ≤ C := (hξ_norm m).trans_le (hCχ _ (mem_range_self m))
  refine hn_ev.mono fun n hn ↦ ?_
  have hdecomp : χ m (dyadicPartialSum n) =
      ξ m ((dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) - dyadicLimit) +
        ξ m (dyadicLimit - s₀) + χ m s := by
    rw [← hξ_ext m (dyadicPartialSum n), ← hξ_ext m s]
    change ξ m (dyadicPartialSum n : _) = _ + _ + ξ m s₀
    rw [← map_add, ← map_add]
    congr 1
    abel
  have h1 : ‖ξ m ((dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) - dyadicLimit)‖ < ε / 4 := by
    calc ‖ξ m ((dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) - dyadicLimit)‖
        ≤ ‖ξ m‖ * ‖(dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) - dyadicLimit‖ :=
          (ξ m).le_opNorm _
      _ ≤ C * ‖(dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) - dyadicLimit‖ :=
          mul_le_mul_of_nonneg_right hξC (norm_nonneg _)
      _ < C * (ε / (4 * C)) := mul_lt_mul_of_pos_left hn hC
      _ = ε / 4 := by field_simp
  have h2 : ‖ξ m (dyadicLimit - s₀)‖ < ε / 4 := by
    calc ‖ξ m (dyadicLimit - s₀)‖ ≤ ‖ξ m‖ * ‖dyadicLimit - s₀‖ := (ξ m).le_opNorm _
      _ ≤ C * ‖dyadicLimit - s₀‖ := mul_le_mul_of_nonneg_right hξC (norm_nonneg _)
      _ < C * (ε / (4 * C)) := mul_lt_mul_of_pos_left hs₀_dist hC
      _ = ε / 4 := by field_simp
  calc ‖χ m (dyadicPartialSum n)‖
      ≤ ‖ξ m ((dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) - dyadicLimit) +
          ξ m (dyadicLimit - s₀)‖ + ‖χ m s‖ := hdecomp ▸ norm_add_le _ _
    _ ≤ ‖ξ m ((dyadicPartialSum n : lp (fun _ : ℕ ↦ ℝ) 2) - dyadicLimit)‖ +
          ‖ξ m (dyadicLimit - s₀)‖ + ‖χ m s‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 4 + ε / 4 + ε / 4 := add_lt_add (add_lt_add h1 h2) hm
    _ < ε := by linarith

/-- The sequence `lp.dyadicPartialSum` admits no weak limit in `TauCeti.finiteSupportL2 ℝ`. -/
theorem not_exists_tendsto_toWeakSpace_dyadicPartialSum :
    ¬ ∃ z : TauCeti.finiteSupportL2 ℝ,
      Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.finiteSupportL2 ℝ) (dyadicPartialSum n)) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.finiteSupportL2 ℝ) z)) := by
  rintro ⟨z, hz⟩
  have hzk (k : ℕ) : (z : lp (fun _ : ℕ ↦ ℝ) 2) k = (2 : ℝ)⁻¹ ^ k := by
    let δk : StrongDual ℝ (TauCeti.finiteSupportL2 ℝ) :=
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).comp (TauCeti.finiteSupportL2 ℝ).subtypeL
    have hev : Tendsto (fun n ↦ δk (dyadicPartialSum n)) atTop (𝓝 (δk z)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz δk
    have hev' : Tendsto (fun n ↦ δk (dyadicPartialSum (n + k))) atTop (𝓝 (δk z)) :=
      hev.comp (tendsto_add_atTop_nat k)
    have hconst (n : ℕ) : δk (dyadicPartialSum (n + k)) = (2 : ℝ)⁻¹ ^ k := by
      change (∑ j ∈ Finset.range (n + k + 1),
        ((2 : ℝ)⁻¹ ^ j) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j 1) k = _
      have hk_mem : k ∈ Finset.range (n + k + 1) := Finset.mem_range.mpr (by omega)
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [lp.single_apply, hjk.symm]
      · intro hk_not
        exact False.elim (hk_not hk_mem)
    exact tendsto_nhds_unique hev' (by simpa only [hconst] using tendsto_const_nhds)
  have hzfin : (Function.support ((z : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ)).Finite :=
    (TauCeti.mem_finiteSupportL2_iff ℝ _).mp z.property
  have hsupp : (Set.univ : Set ℕ) ⊆ Function.support ((z : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) :=
    fun k _ ↦ by
      rw [Function.mem_support, hzk k]
      positivity
  exact Set.infinite_univ (hzfin.subset hsupp)

/-- **Hypothesis-sharpness counterexample 2 (necessity of `[CompleteSpace E]`)**: on the nontrivial
incomplete normed subspace `TauCeti.finiteSupportL2 ℝ` of `ℓ²(ℕ, ℝ)`, no `ℓ¹`-sequence exists and
`lp.dyadicPartialSum` satisfies both `WeakSpace.IsWeaklyCauchySeq` and bounded weak-$*$-null
iterated vanishing, yet admits no weak limit in `TauCeti.finiteSupportL2 ℝ`. -/
theorem bourgainDiestel_counterexample_incomplete_lp_two_real :
    Nontrivial (TauCeti.finiteSupportL2 ℝ) ∧
      ¬ CompleteSpace (TauCeti.finiteSupportL2 ℝ) ∧
      (∀ y : ℕ → TauCeti.finiteSupportL2 ℝ, ¬ IsEllOneSeq ℝ y) ∧
      WeakSpace.IsWeaklyCauchySeq ℝ dyadicPartialSum ∧
      (∀ χ : ℕ → StrongDual ℝ (TauCeti.finiteSupportL2 ℝ), IsBounded (range χ) →
        Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖χ m (dyadicPartialSum n)‖ < ε) ∧
      ¬ ∃ z : TauCeti.finiteSupportL2 ℝ,
        Tendsto (fun n ↦ toWeakSpace ℝ (TauCeti.finiteSupportL2 ℝ) (dyadicPartialSum n)) atTop
          (𝓝 (toWeakSpace ℝ (TauCeti.finiteSupportL2 ℝ) z)) :=
  ⟨⟨⟨lp.single 2 0 1, single_mem_finiteSupportL2 0 1⟩, 0, fun h ↦ by
      have h0 := congrArg (fun u : TauCeti.finiteSupportL2 ℝ ↦ (u : lp (fun _ : ℕ ↦ ℝ) 2) 0) h
      simp at h0⟩,
    TauCeti.not_completeSpace_finiteSupportL2 ℝ,
    not_isEllOneSeq_finiteSupportL2,
    isWeaklyCauchySeq_dyadicPartialSum,
    fun _ hbdd hwstar _ hε ↦ eventually_norm_apply_dyadicPartialSum_lt hbdd hwstar hε,
    not_exists_tendsto_toWeakSpace_dyadicPartialSum⟩

end IncompleteCounterexample

end lp
