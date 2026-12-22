module

public import PaperLib.NumericalAnalysis.TimeIntegration.SolutionSplitting.FrameSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.SolutionSplitting.OperatorSchemes

import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Diagonal and Alternating-Triangular Solution Splitting Schemes

Unconditional energy stability, canonical Samarskii reductions, block-decoupled and triangular
step solvability, two- and three-level canonical error comparison bounds, and sharpness witnesses
for solution-splitting time-stepping schemes on direct-sum Hilbert spaces `PiLp 2 Hα`.

## Main declarations

* `PaperLib.NumericalAnalysis.SolutionSplitting.twoLevelCanonical_diff_step`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.twoLevelCanonical_diff_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelCanonical_diff_step`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelCanonical_diff_energy_bound`:
  two-level and three-level canonical error-difference step identities and cumulative energy error
  estimates under matching forcing.
* `PaperLib.NumericalAnalysis.SolutionSplitting.IsTwoLevelDiagSplitStep`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelDiagSplitStep_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelDiagSplitStep_iff`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelDiagSplitStep_iff_canonical`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.nonneg_twoLevelDiagRegularizer`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelDiagSplitStep_iff_forall_component`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isUnit_one_add_smul_diagBlock`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.existsUnique_twoLevelDiagSplit_step`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.twoLevelDiagSplit_step_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.twoLevelDiagSplit_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.twoLevelDiagSplit_synthesized_energy_bound`:
  two-level explicit-implicit block-diagonal solution splitting scheme, canonical reduction,
  componentwise decoupling, unique solvability, and unconditional stability for
  `(Fintype.card ι : ℝ) / 2 ≤ σ`.
* `PaperLib.NumericalAnalysis.SolutionSplitting.IsAltTriFactorizedStep`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isAltTriFactorizedStep_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isAltTriFactorizedStep_iff`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.IsAltTriHalfStepSystem`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isAltTriHalfStepSystem_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isAltTriHalfStepSystem_iff`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isAltTriHalfStepSystem_iff_factorized`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isAltTriFactorizedStep_iff_exists_halfStep`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isAltTriFactorizedStep_iff_canonical`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.nonneg_altTriRegularizer`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isUnit_one_add_half_smul_lowerTriBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isUnit_one_add_half_smul_upperTriBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.existsUnique_altTriFactorized_step`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.altTriFactorized_step_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.altTriFactorized_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.altTriFactorized_synthesized_energy_bound`:
  alternating-triangular factorized scheme, Peaceman–Rachford half-step equivalence, triangular
  factor invertibility, and parameter-free unconditional stability.
* `PaperLib.NumericalAnalysis.SolutionSplitting.IsThreeLevelDiagSplitStep`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelDiagSplitStep_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelDiagSplitStep_iff`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelDiagSplitStep_iff_canonical`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.nonneg_threeLevelDiagRegularizer`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelDiagSplitStep_iff_forall_component`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.existsUnique_threeLevelDiagSplit_step`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelDiagSplit_canonical_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelDiagSplit_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelDiagSplit_synthesized_energy_bound`:
  three-level explicit-implicit block-diagonal solution splitting scheme, canonical reduction,
  componentwise decoupling, unique solvability, and unconditional stability for
  `(Fintype.card ι : ℝ) / 4 ≤ σ`.
* `PaperLib.NumericalAnalysis.SolutionSplitting.exists_twoLevelDiagSplit_energy_growth`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.exists_threeLevelDiagSplit_energy_growth`:
  concrete exponential instability witnesses on `Fin p` (`p ≥ 1`) for `σ < (p : ℝ) / 2`
  (two-level) and `σ < (p : ℝ) / 4` (three-level).

## References

* P. N. Vabishchevich, *Additive Operator-Difference Schemes: Splitting Schemes*, Walter de
  Gruyter, Berlin, 2013, doi:10.1515/9783110321463.
* P. Vabishchevich, *On a new class of additive (splitting) operator-difference schemes*,
  Math. Comp. **81** (2011), no. 277, 267–276, doi:10.1090/s0025-5718-2011-02492-0.
* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, Springer-Verlag,
  Berlin, 1997, doi:10.1007/978-3-662-03359-3.
* Petr N. Vabishchevich, *Subdomain solution decomposition method for nonstationary problems*,
  arXiv:2206.12143 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.NumericalAnalysis.SolutionSplitting

section Helpers

private lemma existsUnique_of_isUnit_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E →L[ℝ] E} (hM : IsUnit M) {P : E → Prop} (rhs : E)
    (hequiv : ∀ y : E, P y ↔ M y = rhs) : ∃! y : E, P y := by
  obtain ⟨u, rfl⟩ := hM
  refine ⟨((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) rhs, (hequiv _).mpr ?_, fun y hy ↦ ?_⟩
  · change ((u * u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) rhs = rhs
    simp
  · have hy' := (hequiv y).mp hy
    calc y = ((u⁻¹ * u : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) y := by simp
      _ = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ((u : E →L[ℝ] E) y) := rfl
      _ = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) rhs := by rw [hy']

private lemma inner_liftedBlockOp_right {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
    [∀ α, CompleteSpace (Hα α)] (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v y : PiLp 2 Hα) :
    ⟪v, liftedBlockOp R A y⟫_ℝ = ⟪frameSynthesis R v, A (frameSynthesis R y)⟫_ℝ := by
  rw [real_inner_comm, inner_liftedBlockOp, real_inner_comm]

private lemma isPositive_diagComp {ι : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
    [∀ α, CompleteSpace (Hα α)] {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A) (α : ι) :
    ((R α).comp (A.comp (R α).adjoint)).IsPositive := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪R α (A ((R α).adjoint x)), y⟫_ℝ = ⟪x, R α (A ((R α).adjoint y))⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right (R α),
      ← ContinuousLinearMap.adjoint_inner_left (R α)]
    exact hApos.isSymmetric.apply_clm _ _
  · change 0 ≤ ⟪R α (A ((R α).adjoint x)), x⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right (R α)]
    exact hApos.inner_nonneg_left _

end Helpers

/-! ### 1. Canonical Two- and Three-Level Error Comparison Identities -/

section ErrorComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Difference identity between two two-level Samarskii canonical steps `(A, D)` and `(A, C)`
sharing the same source `φ`: the difference `z_k = w_k - y_k` satisfies the unregularized
canonical step `(A, 0)` driven by the regularizer discrepancy
`τ • D ((1 / τ) • (y₁ - y₀)) - τ • C ((1 / τ) • (w₁ - w₀))`. -/
theorem twoLevelCanonical_diff_step {A D C : H →L[ℝ] H} {τ : ℝ} {y₀ y₁ w₀ w₁ φ : H}
    (hy : IsTwoLevelCanonicalStep A D τ y₀ y₁ φ)
    (hw : IsTwoLevelCanonicalStep A C τ w₀ w₁ φ) :
    IsTwoLevelCanonicalStep A 0 τ (w₀ - y₀) (w₁ - y₁)
      (τ • D ((1 / τ) • (y₁ - y₀)) - τ • C ((1 / τ) • (w₁ - w₀))) := by
  rw [isTwoLevelCanonicalStep_iff, ← sub_eq_zero] at hy hw ⊢
  have hdiff : (w₁ - y₁) - (w₀ - y₀) = (w₁ - w₀) - (y₁ - y₀) := by abel
  have hsum : (w₁ - y₁) + (w₀ - y₀) = (w₁ + w₀) - (y₁ + y₀) := by abel
  rw [hdiff, hsum]
  simp only [add_apply, one_apply_eq_self, smul_apply, smul_zero, add_zero] at hy hw ⊢
  rw [smul_sub (1 / τ), smul_sub (1 / 2 : ℝ), map_sub A]
  calc (1 / τ) • (w₁ - w₀) - (1 / τ) • (y₁ - y₀) +
        (A ((1 / 2 : ℝ) • (w₁ + w₀)) - A ((1 / 2 : ℝ) • (y₁ + y₀))) -
        (τ • D ((1 / τ) • (y₁ - y₀)) - τ • C ((1 / τ) • (w₁ - w₀)))
      = ((1 / τ) • (w₁ - w₀) + τ • C ((1 / τ) • (w₁ - w₀)) +
          A ((1 / 2 : ℝ) • (w₁ + w₀)) - φ) -
        ((1 / τ) • (y₁ - y₀) + τ • D ((1 / τ) • (y₁ - y₀)) +
          A ((1 / 2 : ℝ) • (y₁ + y₀)) - φ) := by abel
    _ = 0 := by rw [hw, hy, sub_zero]

/-- Cumulative `A`-energy error bound between two two-level Samarskii canonical trajectories
with matching initial states `w 0 = y 0` and matching forcing `φ`. -/
theorem twoLevelCanonical_diff_energy_bound {A D C : H →L[ℝ] H} (hA : A.IsSymmetric) {τ : ℝ}
    (hτ : 0 < τ) {y w φ : ℕ → H} (n : ℕ) (hinit : w 0 = y 0)
    (hy : ∀ k ≤ n, IsTwoLevelCanonicalStep A D τ (y k) (y (k + 1)) (φ k))
    (hw : ∀ k ≤ n, IsTwoLevelCanonicalStep A C τ (w k) (w (k + 1)) (φ k)) :
    ⟪w (n + 1) - y (n + 1), A (w (n + 1) - y (n + 1))⟫_ℝ ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1),
        τ * ‖τ • D ((1 / τ) • (y (k + 1) - y k)) - τ • C ((1 / τ) • (w (k + 1) - w k))‖ ^ 2 := by
  let z : ℕ → H := fun k ↦ w k - y k
  let ψ : ℕ → H := fun k ↦
    τ • D ((1 / τ) • (y (k + 1) - y k)) - τ • C ((1 / τ) • (w (k + 1) - w k))
  have hz0 : z 0 = 0 := sub_eq_zero.mpr hinit
  have hbound := twoLevelCanonical_energy_bound hA (le_rfl : 0 ≤ (0 : H →L[ℝ] H)) hτ n
    (y := z) (φ := ψ) fun k hk ↦ twoLevelCanonical_diff_step (hy k hk) (hw k hk)
  simpa only [z, ψ, hz0, map_zero, inner_zero_right, zero_add] using hbound

/-- Difference identity between an unregularized three-level canonical step `(A, 0)` and a
regularized three-level canonical step `(A, C)` sharing the same source `φ`. -/
theorem threeLevelCanonical_diff_step {A C : H →L[ℝ] H} {τ : ℝ} {y₀ y₁ y₂ w₀ w₁ w₂ φ : H}
    (hy : IsThreeLevelCanonicalStep A 0 τ y₀ y₁ y₂ φ)
    (hw : IsThreeLevelCanonicalStep A C τ w₀ w₁ w₂ φ) :
    IsThreeLevelCanonicalStep A 0 τ (w₀ - y₀) (w₁ - y₁) (w₂ - y₂)
      (-C ((1 / τ) • (threeLevelDiffQuot τ w₁ w₂ - threeLevelDiffQuot τ w₀ w₁))) := by
  rw [isThreeLevelCanonicalStep_iff, ← sub_eq_zero] at hy hw ⊢
  have hr_sub : ∀ a₀ a₁ b₀ b₁ : H,
      threeLevelDiffQuot τ (a₀ - b₀) (a₁ - b₁) =
        threeLevelDiffQuot τ a₀ a₁ - threeLevelDiffQuot τ b₀ b₁ := fun a₀ a₁ b₀ b₁ ↦ by
    rw [threeLevelDiffQuot_def, threeLevelDiffQuot_def, threeLevelDiffQuot_def, ← smul_sub]
    congr 1; abel
  have hs_sub : ∀ a₀ a₁ b₀ b₁ : H,
      threeLevelAvg (a₀ - b₀) (a₁ - b₁) =
        threeLevelAvg a₀ a₁ - threeLevelAvg b₀ b₁ := fun a₀ a₁ b₀ b₁ ↦ by
    rw [threeLevelAvg_def, threeLevelAvg_def, threeLevelAvg_def, ← smul_sub]
    congr 1; abel
  rw [hr_sub, hr_sub, hs_sub, hs_sub]
  simp only [zero_apply, add_zero] at hy ⊢
  set rw₂ := threeLevelDiffQuot τ w₁ w₂
  set rw₁ := threeLevelDiffQuot τ w₀ w₁
  set ry₂ := threeLevelDiffQuot τ y₁ y₂
  set ry₁ := threeLevelDiffQuot τ y₀ y₁
  set sw₂ := threeLevelAvg w₁ w₂
  set sw₁ := threeLevelAvg w₀ w₁
  set sy₂ := threeLevelAvg y₁ y₂
  set sy₁ := threeLevelAvg y₀ y₁
  have hr_comb : (rw₂ - ry₂) + (rw₁ - ry₁) = (rw₂ + rw₁) - (ry₂ + ry₁) := by abel
  have hs_comb : (sw₂ - sy₂) + (sw₁ - sy₁) = (sw₂ + sw₁) - (sy₂ + sy₁) := by abel
  rw [hr_comb, hs_comb, smul_sub, smul_sub, map_sub]
  calc (1 / 2 : ℝ) • (rw₂ + rw₁) - (1 / 2 : ℝ) • (ry₂ + ry₁) +
        (A ((1 / 2 : ℝ) • (sw₂ + sw₁)) - A ((1 / 2 : ℝ) • (sy₂ + sy₁))) -
        -C ((1 / τ) • (rw₂ - rw₁))
      = ((1 / 2 : ℝ) • (rw₂ + rw₁) + C ((1 / τ) • (rw₂ - rw₁)) +
          A ((1 / 2 : ℝ) • (sw₂ + sw₁)) - φ) -
        ((1 / 2 : ℝ) • (ry₂ + ry₁) + A ((1 / 2 : ℝ) • (sy₂ + sy₁)) - φ) := by abel
    _ = 0 := by rw [hw, hy, sub_zero]

/-- Cumulative midpoint-average `A`-energy error bound between an unregularized three-level
canonical trajectory `(A, 0)` and a regularized three-level canonical trajectory `(A, C)` with
matching starting values `w 0 = y 0`, `w 1 = y 1` and matching forcing `φ`. -/
theorem threeLevelCanonical_diff_energy_bound {A C : H →L[ℝ] H} (hA : A.IsSymmetric) {τ : ℝ}
    (hτ : 0 < τ) {y w φ : ℕ → H} (n : ℕ) (hinit0 : w 0 = y 0) (hinit1 : w 1 = y 1)
    (hy : ∀ k, 1 ≤ k → k ≤ n →
      IsThreeLevelCanonicalStep A 0 τ (y (k - 1)) (y k) (y (k + 1)) (φ k))
    (hw : ∀ k, 1 ≤ k → k ≤ n →
      IsThreeLevelCanonicalStep A C τ (w (k - 1)) (w k) (w (k + 1)) (φ k)) :
    ⟪threeLevelAvg (w n - y n) (w (n + 1) - y (n + 1)),
        A (threeLevelAvg (w n - y n) (w (n + 1) - y (n + 1)))⟫_ℝ ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        τ * ‖C ((1 / τ) •
          (threeLevelDiffQuot τ (w k) (w (k + 1)) -
            threeLevelDiffQuot τ (w (k - 1)) (w k)))‖ ^ 2 := by
  let z : ℕ → H := fun k ↦ w k - y k
  let ψ : ℕ → H := fun k ↦
    -C ((1 / τ) •
      (threeLevelDiffQuot τ (w k) (w (k + 1)) - threeLevelDiffQuot τ (w (k - 1)) (w k)))
  have hz0 : z 0 = 0 := sub_eq_zero.mpr hinit0
  have hz1 : z 1 = 0 := sub_eq_zero.mpr hinit1
  have hD0 : ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by simp
  have hbound := threeLevelCanonical_energy_bound hA hD0 hτ n (y := z) (φ := ψ) fun k hk1 hkn ↦
    threeLevelCanonical_diff_step (hy k hk1 hkn) (hw k hk1 hkn)
  simpa only [z, ψ, hz0, hz1, threeLevelDiffQuot_self, threeLevelAvg_self, zero_apply, map_zero,
    inner_zero_right, zero_add, norm_neg] using hbound

end ErrorComparison

/-! ### 2. Two-Level Diagonal Solution Splitting Scheme -/

section TwoLevelDiagSplit

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Two-level explicit-implicit block-diagonal solution splitting step on `PiLp 2 Hα`:
`(1 / τ) • (w₁ - w₀) + diagBlockOp R A (σ • w₁ + (1 - σ) • w₀) +
  (liftedBlockOp R A - diagBlockOp R A) w₀ = φ`. -/
def IsTwoLevelDiagSplitStep (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (w₀ w₁ φ : PiLp 2 Hα) : Prop :=
  (1 / τ) • (w₁ - w₀) + diagBlockOp R A (σ • w₁ + (1 - σ) • w₀) +
    (liftedBlockOp R A - diagBlockOp R A) w₀ = φ

theorem isTwoLevelDiagSplitStep_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (w₀ w₁ φ : PiLp 2 Hα) :
    IsTwoLevelDiagSplitStep R A σ τ w₀ w₁ φ =
      ((1 / τ) • (w₁ - w₀) + diagBlockOp R A (σ • w₁ + (1 - σ) • w₀) +
        (liftedBlockOp R A - diagBlockOp R A) w₀ = φ) := by rfl

@[grind =]
theorem isTwoLevelDiagSplitStep_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (w₀ w₁ φ : PiLp 2 Hα) :
    IsTwoLevelDiagSplitStep R A σ τ w₀ w₁ φ ↔
      (1 / τ) • (w₁ - w₀) + diagBlockOp R A (σ • w₁ + (1 - σ) • w₀) +
        (liftedBlockOp R A - diagBlockOp R A) w₀ = φ := by rfl

/-- Equivalence between the two-level diagonal splitting step and the Samarskii canonical step on
`PiLp 2 Hα` with operator `liftedBlockOp R A` and regularizer
`σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A`, for `τ ≠ 0`. -/
theorem isTwoLevelDiagSplitStep_iff_canonical (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (w₀ w₁ φ : PiLp 2 Hα) :
    IsTwoLevelDiagSplitStep R A σ τ w₀ w₁ φ ↔
      IsTwoLevelCanonicalStep (liftedBlockOp R A)
        (σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A) τ w₀ w₁ φ := by
  rw [isTwoLevelDiagSplitStep_iff, isTwoLevelCanonicalStep_iff]
  have heq :
      (1 + τ • (σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A)) ((1 / τ) • (w₁ - w₀)) +
        liftedBlockOp R A ((1 / 2 : ℝ) • (w₁ + w₀)) =
      (1 / τ) • (w₁ - w₀) + diagBlockOp R A (σ • w₁ + (1 - σ) • w₀) +
        (liftedBlockOp R A - diagBlockOp R A) w₀ := by
    simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, map_add, map_sub, map_smul,
      smul_add, smul_sub, smul_smul]
    have hτ1 : 1 / τ * (τ * σ) = σ := by field_simp [hτ]
    have hτ2 : 1 / τ * (τ * (1 / 2)) = 1 / 2 := by field_simp [hτ]
    rw [hτ1, hτ2]
    module
  rw [heq]

/-- Positivity of the two-level diagonal splitting regularizer
`σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A` whenever `0 ≤ A` and
`(Fintype.card ι : ℝ) / 2 ≤ σ`. -/
theorem nonneg_twoLevelDiagRegularizer (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ : ℝ} (hσ : (Fintype.card ι : ℝ) / 2 ≤ σ) :
    0 ≤ σ • diagBlockOp R A - (1 / 2 : ℝ) • liftedBlockOp R A := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hDpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_diagBlockOp (R := R) hA)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨?_, fun v ↦ ?_⟩
  · exact ((diagBlockOp_isSymmetric hApos.isSymmetric).smul RCLike.conj_to_real).sub
      ((liftedBlockOp_isSymmetric hApos.isSymmetric).smul RCLike.conj_to_real)
  · simp only [sub_apply, smul_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      sub_nonneg]
    have hdom := liftedBlockOp_le_card_smul_diagBlockOp R hA v
    have hdiag_nn : 0 ≤ ⟪diagBlockOp R A v, v⟫_ℝ := hDpos.inner_nonneg_left v
    nlinarith

/-- Componentwise block-decoupled characterization of `IsTwoLevelDiagSplitStep` for `τ ≠ 0`. -/
theorem isTwoLevelDiagSplitStep_iff_forall_component (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (w₀ w₁ φ : PiLp 2 Hα) :
    IsTwoLevelDiagSplitStep R A σ τ w₀ w₁ φ ↔
      ∀ α, (1 + (σ * τ) • (R α).comp (A.comp (R α).adjoint)) (w₁ α) =
        w₀ α - τ • ((liftedBlockOp R A w₀) α - σ • R α (A ((R α).adjoint (w₀ α)))) +
          τ • φ α := by
  rw [isTwoLevelDiagSplitStep_iff, PiLp.ext_iff]
  refine forall_congr' fun α ↦ ?_
  rw [← sub_eq_zero,
    ← sub_eq_zero (a := (1 + (σ * τ) • (R α).comp (A.comp (R α).adjoint)) (w₁ α))]
  have hinv_ne : (1 / τ : ℝ) ≠ 0 := one_div_ne_zero hτ
  have hrel :
      ((1 / τ) • (w₁ - w₀) + diagBlockOp R A (σ • w₁ + (1 - σ) • w₀) +
          (liftedBlockOp R A - diagBlockOp R A) w₀) α - φ α =
        (1 / τ) • ((1 + (σ * τ) • (R α).comp (A.comp (R α).adjoint)) (w₁ α) -
          (w₀ α - τ • ((liftedBlockOp R A w₀) α - σ • R α (A ((R α).adjoint (w₀ α)))) +
            τ • φ α)) := by
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, sub_apply, add_apply,
      one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply, diagBlockOp_apply, map_add,
      map_smul, smul_add, smul_sub, smul_smul]
    have hτ1 : 1 / τ * (σ * τ) = σ := by field_simp [hτ]
    have hτ2 : 1 / τ * τ = 1 := by field_simp [hτ]
    have hτ3 : 1 / τ * (τ * σ) = σ := by field_simp [hτ]
    rw [hτ1, hτ2, hτ3]
    module
  rw [hrel, smul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hinv_ne)]

omit [Fintype ι] in
/-- Invertibility of each local block `1 + c • (R α ∘L A ∘L (R α).adjoint)` on `Hα α` whenever
`0 ≤ A` and `0 ≤ c`. -/
theorem isUnit_one_add_smul_diagBlock (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {c : ℝ} (hc : 0 ≤ c) (α : ι) :
    IsUnit (1 + c • (R α).comp (A.comp (R α).adjoint)) :=
  ((isPositive_diagComp hA α).smul_of_nonneg hc).isUnit_one_add

/-- Unconditional unique solvability of one step of the two-level diagonal splitting scheme for
`0 ≤ A`, `0 ≤ σ`, and `0 < τ`. -/
theorem existsUnique_twoLevelDiagSplit_step (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (w₀ φ : PiLp 2 Hα) :
    ∃! w₁ : PiLp 2 Hα, IsTwoLevelDiagSplitStep R A σ τ w₀ w₁ φ := by
  have hDpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_diagBlockOp (R := R) hA)
  have hunit : IsUnit (1 + (σ * τ) • diagBlockOp R A) :=
    (hDpos.smul_of_nonneg (mul_nonneg hσ hτ.le)).isUnit_one_add
  let rhs : PiLp 2 Hα :=
    w₀ - τ • (liftedBlockOp R A w₀ - σ • diagBlockOp R A w₀) + τ • φ
  have hinv_ne : (1 / τ : ℝ) ≠ 0 := one_div_ne_zero hτ.ne'
  refine existsUnique_of_isUnit_apply hunit rhs fun w₁ ↦ ?_
  rw [isTwoLevelDiagSplitStep_iff, ← sub_eq_zero,
    ← sub_eq_zero (a := (1 + (σ * τ) • diagBlockOp R A) w₁)]
  have hrel :
      (1 / τ) • (w₁ - w₀) + diagBlockOp R A (σ • w₁ + (1 - σ) • w₀) +
          (liftedBlockOp R A - diagBlockOp R A) w₀ - φ =
        (1 / τ) • ((1 + (σ * τ) • diagBlockOp R A) w₁ - rhs) := by
    dsimp only [rhs]
    simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, map_add, map_smul, smul_add,
      smul_sub, smul_smul]
    have hτ1 : 1 / τ * (σ * τ) = σ := by field_simp [hτ.ne']
    have hτ2 : 1 / τ * τ = 1 := by field_simp [hτ.ne']
    have hτ3 : 1 / τ * (τ * σ) = σ := by field_simp [hτ.ne']
    rw [hτ1, hτ2, hτ3]
    module
  rw [hrel, smul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hinv_ne)]

/-- Single-step energy stability estimate for the two-level diagonal splitting scheme when
`0 ≤ A`, `(Fintype.card ι : ℝ) / 2 ≤ σ`, and `0 < τ`. -/
theorem twoLevelDiagSplit_step_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : (Fintype.card ι : ℝ) / 2 ≤ σ) (hτ : 0 < τ) {w₀ w₁ φ : PiLp 2 Hα}
    (hstep : IsTwoLevelDiagSplitStep R A σ τ w₀ w₁ φ) :
    ⟪w₁, liftedBlockOp R A w₁⟫_ℝ ≤
      ⟪w₀, liftedBlockOp R A w₀⟫_ℝ + (1 / 2 : ℝ) * τ * ‖φ‖ ^ 2 := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  exact twoLevelCanonical_step_bound (liftedBlockOp_isSymmetric hApos.isSymmetric)
    (nonneg_twoLevelDiagRegularizer R hA hσ) hτ
    ((isTwoLevelDiagSplitStep_iff_canonical R A σ hτ.ne' w₀ w₁ φ).mp hstep)

/-- Cumulative energy stability estimate over `n + 1` steps for the two-level diagonal splitting
scheme when `0 ≤ A`, `(Fintype.card ι : ℝ) / 2 ≤ σ`, and `0 < τ`. -/
theorem twoLevelDiagSplit_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : (Fintype.card ι : ℝ) / 2 ≤ σ) (hτ : 0 < τ) {w φ : ℕ → PiLp 2 Hα} (n : ℕ)
    (hstep : ∀ k ≤ n, IsTwoLevelDiagSplitStep R A σ τ (w k) (w (k + 1)) (φ k)) :
    ⟪w (n + 1), liftedBlockOp R A (w (n + 1))⟫_ℝ ≤
      ⟪w 0, liftedBlockOp R A (w 0)⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ ^ 2 := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  exact twoLevelCanonical_energy_bound (liftedBlockOp_isSymmetric hApos.isSymmetric)
    (nonneg_twoLevelDiagRegularizer R hA hσ) hτ n fun k hk ↦
      (isTwoLevelDiagSplitStep_iff_canonical R A σ hτ.ne' _ _ _).mp (hstep k hk)

/-- Synthesized-solution `A`-energy bound for the two-level diagonal splitting scheme on a tight
operator frame when `w 0 = (frameSynthesis R).adjoint v₀` and
`φ k = (frameSynthesis R).adjoint (φ_H k)`. -/
theorem twoLevelDiagSplit_synthesized_energy_bound {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) {σ τ : ℝ} (hσ : (Fintype.card ι : ℝ) / 2 ≤ σ) (hτ : 0 < τ)
    {w φ : ℕ → PiLp 2 Hα} {v₀ : H} {φ_H : ℕ → H} (n : ℕ)
    (hstep : ∀ k ≤ n, IsTwoLevelDiagSplitStep R A σ τ (w k) (w (k + 1)) (φ k))
    (hw0 : w 0 = (frameSynthesis R).adjoint v₀)
    (hφ : ∀ k ≤ n, φ k = (frameSynthesis R).adjoint (φ_H k)) :
    ⟪frameSynthesis R (w (n + 1)), A (frameSynthesis R (w (n + 1)))⟫_ℝ ≤
      ⟪v₀, A v₀⟫_ℝ + (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * ‖φ_H k‖ ^ 2 := by
  have hbound := twoLevelDiagSplit_energy_bound hA hσ hτ n hstep
  rw [inner_liftedBlockOp_right, inner_liftedBlockOp_right, hw0] at hbound
  have hv0 : frameSynthesis R ((frameSynthesis R).adjoint v₀) = v₀ :=
    DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) v₀
  have hsum : ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ ^ 2 =
      ∑ k ∈ Finset.range (n + 1), τ * ‖φ_H k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hφ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), frameSynthesis_adjoint_norm hR]
  rwa [hv0, hsum] at hbound

end TwoLevelDiagSplit

/-! ### 3. Alternating-Triangular (Peaceman–Rachford) Solution Splitting Scheme -/

section AltTriSplit

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Factorized alternating-triangular splitting step on `PiLp 2 Hα`:
`((1 + (τ / 2) • lowerTriBlockOp R A).comp (1 + (τ / 2) • upperTriBlockOp R A))
  ((1 / τ) • (w₁ - w₀)) + liftedBlockOp R A w₀ = φ`. -/
def IsAltTriFactorizedStep (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w₀ w₁ φ : PiLp 2 Hα) : Prop :=
  ((1 + (τ / 2) • lowerTriBlockOp R A).comp (1 + (τ / 2) • upperTriBlockOp R A))
    ((1 / τ) • (w₁ - w₀)) + liftedBlockOp R A w₀ = φ

theorem isAltTriFactorizedStep_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w₀ w₁ φ : PiLp 2 Hα) :
    IsAltTriFactorizedStep R A τ w₀ w₁ φ =
      (((1 + (τ / 2) • lowerTriBlockOp R A).comp (1 + (τ / 2) • upperTriBlockOp R A))
        ((1 / τ) • (w₁ - w₀)) + liftedBlockOp R A w₀ = φ) := by rfl

@[grind =]
theorem isAltTriFactorizedStep_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w₀ w₁ φ : PiLp 2 Hα) :
    IsAltTriFactorizedStep R A τ w₀ w₁ φ ↔
      ((1 + (τ / 2) • lowerTriBlockOp R A).comp (1 + (τ / 2) • upperTriBlockOp R A))
        ((1 / τ) • (w₁ - w₀)) + liftedBlockOp R A w₀ = φ := by rfl

/-- Peaceman–Rachford two-half-step alternating-triangular system on `PiLp 2 Hα` with intermediate
state `whalf`. -/
def IsAltTriHalfStepSystem (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w₀ whalf w₁ φ : PiLp 2 Hα) : Prop :=
  ((1 / (τ / 2)) • (whalf - w₀) + lowerTriBlockOp R A whalf + upperTriBlockOp R A w₀ = φ) ∧
    ((1 / (τ / 2)) • (w₁ - whalf) + lowerTriBlockOp R A whalf + upperTriBlockOp R A w₁ = φ)

theorem isAltTriHalfStepSystem_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w₀ whalf w₁ φ : PiLp 2 Hα) :
    IsAltTriHalfStepSystem R A τ w₀ whalf w₁ φ =
      (((1 / (τ / 2)) • (whalf - w₀) + lowerTriBlockOp R A whalf + upperTriBlockOp R A w₀ = φ) ∧
        ((1 / (τ / 2)) • (w₁ - whalf) + lowerTriBlockOp R A whalf +
          upperTriBlockOp R A w₁ = φ)) := by rfl

@[grind =]
theorem isAltTriHalfStepSystem_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (w₀ whalf w₁ φ : PiLp 2 Hα) :
    IsAltTriHalfStepSystem R A τ w₀ whalf w₁ φ ↔
      ((1 / (τ / 2)) • (whalf - w₀) + lowerTriBlockOp R A whalf + upperTriBlockOp R A w₀ = φ) ∧
        ((1 / (τ / 2)) • (w₁ - whalf) + lowerTriBlockOp R A whalf +
          upperTriBlockOp R A w₁ = φ) := by rfl

/-- Exact equivalence between the Peaceman–Rachford half-step system and the factorized
alternating-triangular step together with the explicit intermediate-state formula
`whalf = w₀ + (1 / 2 : ℝ) • (1 + (τ / 2) • upperTriBlockOp R A) (w₁ - w₀)`, for `τ ≠ 0`. -/
theorem isAltTriHalfStepSystem_iff_factorized (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    {τ : ℝ} (hτ : τ ≠ 0) (w₀ whalf w₁ φ : PiLp 2 Hα) :
    IsAltTriHalfStepSystem R A τ w₀ whalf w₁ φ ↔
      IsAltTriFactorizedStep R A τ w₀ w₁ φ ∧
        whalf = w₀ + (1 / 2 : ℝ) • (1 + (τ / 2) • upperTriBlockOp R A) (w₁ - w₀) := by
  rw [isAltTriHalfStepSystem_iff, isAltTriFactorizedStep_iff]
  set A₁ := lowerTriBlockOp R A
  set A₂ := upperTriBlockOp R A
  let whalf_star : PiLp 2 Hα := w₀ + (1 / 2 : ℝ) • (1 + (τ / 2) • A₂) (w₁ - w₀)
  let L₁ : PiLp 2 Hα → PiLp 2 Hα := fun u ↦ (1 / (τ / 2)) • (u - w₀) + A₁ u + A₂ w₀
  let L₂ : PiLp 2 Hα → PiLp 2 Hα := fun u ↦ (1 / (τ / 2)) • (w₁ - u) + A₁ u + A₂ w₁
  have hL_diff : ∀ u : PiLp 2 Hα, (τ / 4) • (L₂ u - L₁ u) = whalf_star - u := fun u ↦ by
    dsimp only [L₁, L₂, whalf_star]
    simp only [add_apply, one_apply_eq_self, smul_apply, map_sub, smul_add, smul_sub, smul_smul]
    have hτ1 : τ / 4 * (1 / (τ / 2)) = 1 / 2 := by field_simp [hτ]; ring
    have hτ2 : 1 / 2 * (τ / 2) = τ / 4 := by ring
    rw [hτ1, hτ2]
    module
  have hL_avg : (1 / 2 : ℝ) • (L₁ whalf_star + L₂ whalf_star) =
      ((1 + (τ / 2) • A₁).comp (1 + (τ / 2) • A₂)) ((1 / τ) • (w₁ - w₀)) +
        liftedBlockOp R A w₀ := by
    dsimp only [L₁, L₂, whalf_star]
    rw [← lowerTriBlockOp_add_upperTriBlockOp R A]
    change (1 / 2 : ℝ) •
        (((1 / (τ / 2)) • ((w₀ + (1 / 2 : ℝ) • (1 + (τ / 2) • A₂) (w₁ - w₀)) - w₀) +
            A₁ (w₀ + (1 / 2 : ℝ) • (1 + (τ / 2) • A₂) (w₁ - w₀)) + A₂ w₀) +
          ((1 / (τ / 2)) • (w₁ - (w₀ + (1 / 2 : ℝ) • (1 + (τ / 2) • A₂) (w₁ - w₀))) +
            A₁ (w₀ + (1 / 2 : ℝ) • (1 + (τ / 2) • A₂) (w₁ - w₀)) + A₂ w₁)) =
      ((1 + (τ / 2) • A₁).comp (1 + (τ / 2) • A₂)) ((1 / τ) • (w₁ - w₀)) + (A₁ + A₂) w₀
    simp only [ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, smul_apply, map_add,
      map_sub, map_smul, smul_add, smul_sub, smul_smul]
    have hτ1 : (1 / 2 : ℝ) * (1 / (τ / 2)) = 1 / τ := by field_simp [hτ]
    have hτ2 : 1 / 2 * (1 / (τ / 2) * (1 / 2)) = 1 / (2 * τ) := by field_simp [hτ]
    have hτ3 : 1 / 2 * (1 / (τ / 2) * (1 / 2 * (τ / 2))) = 1 / 4 := by field_simp [hτ]; ring
    have hτ4 : 1 / τ * (τ / 2) = 1 / 2 := by field_simp [hτ]
    have hτ5 : 1 / τ * (τ / 2 * (τ / 2)) = τ / 4 := by field_simp [hτ]; ring
    rw [hτ1, hτ2, hτ3, hτ4, hτ5]
    module
  change L₁ whalf = φ ∧ L₂ whalf = φ ↔
    ((1 + (τ / 2) • A₁).comp (1 + (τ / 2) • A₂)) ((1 / τ) • (w₁ - w₀)) +
        liftedBlockOp R A w₀ = φ ∧
      whalf = whalf_star
  constructor
  · rintro ⟨h1, h2⟩
    have hwh : whalf = whalf_star := by
      have hd := hL_diff whalf
      rw [h1, h2, sub_self, smul_zero] at hd
      exact (sub_eq_zero.mp hd.symm).symm
    refine ⟨?_, hwh⟩
    rw [← hL_avg, ← hwh, h1, h2, ← two_smul ℝ φ, smul_smul]
    norm_num
  · rintro ⟨hfac, rfl⟩
    have h_eq : L₂ whalf_star = L₁ whalf_star := by
      have hd := hL_diff whalf_star
      rw [sub_self] at hd
      have hτ4 : τ / 4 ≠ 0 := div_ne_zero hτ (by norm_num)
      exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left hτ4)
    have h1 : L₁ whalf_star = φ := by
      have havg := hL_avg
      rw [hfac, h_eq, ← two_smul ℝ (L₁ whalf_star), smul_smul] at havg
      norm_num at havg
      exact havg
    exact ⟨h1, h_eq.trans h1⟩

/-- Existential Peaceman–Rachford half-step characterization of `IsAltTriFactorizedStep` for
`τ ≠ 0`. -/
theorem isAltTriFactorizedStep_iff_exists_halfStep (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    {τ : ℝ} (hτ : τ ≠ 0) (w₀ w₁ φ : PiLp 2 Hα) :
    IsAltTriFactorizedStep R A τ w₀ w₁ φ ↔
      ∃ whalf, IsAltTriHalfStepSystem R A τ w₀ whalf w₁ φ := by
  simp_rw [isAltTriHalfStepSystem_iff_factorized R A hτ]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

/-- Equivalence between the factorized alternating-triangular step and the Samarskii canonical
two-level step with operator `liftedBlockOp R A` and regularizer
`(τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A)`, for `τ ≠ 0`. -/
theorem isAltTriFactorizedStep_iff_canonical (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    {τ : ℝ} (hτ : τ ≠ 0) (w₀ w₁ φ : PiLp 2 Hα) :
    IsAltTriFactorizedStep R A τ w₀ w₁ φ ↔
      IsTwoLevelCanonicalStep (liftedBlockOp R A)
        ((τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A)) τ w₀ w₁ φ := by
  rw [isAltTriFactorizedStep_iff, isTwoLevelCanonicalStep_iff]
  have heq :
      ((1 + (τ / 2) • lowerTriBlockOp R A).comp (1 + (τ / 2) • upperTriBlockOp R A))
          ((1 / τ) • (w₁ - w₀)) +
        liftedBlockOp R A w₀ =
      (1 + τ • ((τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A)))
          ((1 / τ) • (w₁ - w₀)) +
        liftedBlockOp R A ((1 / 2 : ℝ) • (w₁ + w₀)) := by
    rw [← lowerTriBlockOp_add_upperTriBlockOp R A]
    simp only [ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, smul_apply, map_add,
      map_sub, map_smul, smul_add, smul_sub, smul_smul]
    have hτ1 : 1 / τ * (τ / 2) = 1 / 2 := by field_simp [hτ]
    have hτ2 : 1 / τ * (τ / 2 * (τ / 2)) = τ / 4 := by field_simp [hτ]; ring
    have hτ3 : 1 / τ * (τ * (τ / 4)) = τ / 4 := by field_simp [hτ]
    rw [hτ1, hτ2, hτ3]
    module
  rw [heq]

/-- Positivity of the alternating-triangular canonical regularizer
`(τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A)` when `A` is symmetric and `0 ≤ τ`. -/
theorem nonneg_altTriRegularizer (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ (τ / 4) • (lowerTriBlockOp R A ∘L upperTriBlockOp R A) := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (nonneg_lowerTriBlockOp_comp_upperTriBlockOp (R := R) hA)
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (hpos.smul_of_nonneg (div_nonneg hτ (by norm_num)))

/-- Invertibility of the lower triangular factor `1 + (τ / 2) • lowerTriBlockOp R A` on
`PiLp 2 Hα` when `0 ≤ A` and `0 ≤ τ`. -/
theorem isUnit_one_add_half_smul_lowerTriBlockOp (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsUnit (1 + (τ / 2) • lowerTriBlockOp R A) := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hLpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_liftedBlockOp (R := R) hA)
  refine ContinuousLinearMap.isUnit_of_coercive _ one_pos fun v ↦ ?_
  rw [RCLike.re_to_real, add_apply, one_apply_eq_self, smul_apply, inner_add_left,
    real_inner_self_eq_norm_sq, inner_smul_left, RCLike.conj_to_real]
  have hquad := two_mul_inner_lowerTriBlockOp R hApos.isSymmetric v
  have hnn : 0 ≤ ⟪liftedBlockOp R A v, v⟫_ℝ := hLpos.inner_nonneg_left v
  nlinarith

/-- Invertibility of the upper triangular factor `1 + (τ / 2) • upperTriBlockOp R A` on
`PiLp 2 Hα` when `0 ≤ A` and `0 ≤ τ`. -/
theorem isUnit_one_add_half_smul_upperTriBlockOp (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsUnit (1 + (τ / 2) • upperTriBlockOp R A) := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hLpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_liftedBlockOp (R := R) hA)
  refine ContinuousLinearMap.isUnit_of_coercive _ one_pos fun v ↦ ?_
  rw [RCLike.re_to_real, add_apply, one_apply_eq_self, smul_apply, inner_add_left,
    real_inner_self_eq_norm_sq, inner_smul_left, RCLike.conj_to_real]
  have hquad := two_mul_inner_upperTriBlockOp R hApos.isSymmetric v
  have hnn : 0 ≤ ⟪liftedBlockOp R A v, v⟫_ℝ := hLpos.inner_nonneg_left v
  nlinarith

/-- Unconditional unique solvability of one step of the factorized alternating-triangular scheme
when `0 ≤ A` and `0 < τ`. -/
theorem existsUnique_altTriFactorized_step (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 < τ) (w₀ φ : PiLp 2 Hα) :
    ∃! w₁ : PiLp 2 Hα, IsAltTriFactorizedStep R A τ w₀ w₁ φ := by
  let M : PiLp 2 Hα →L[ℝ] PiLp 2 Hα :=
    (1 + (τ / 2) • lowerTriBlockOp R A).comp (1 + (τ / 2) • upperTriBlockOp R A)
  have hM : IsUnit M :=
    (isUnit_one_add_half_smul_lowerTriBlockOp R hA hτ.le).mul
      (isUnit_one_add_half_smul_upperTriBlockOp R hA hτ.le)
  let rhs : PiLp 2 Hα := M w₀ + τ • (φ - liftedBlockOp R A w₀)
  have hinv_ne : (1 / τ : ℝ) ≠ 0 := one_div_ne_zero hτ.ne'
  refine existsUnique_of_isUnit_apply hM rhs fun w₁ ↦ ?_
  rw [isAltTriFactorizedStep_iff, ← sub_eq_zero, ← sub_eq_zero (a := M w₁)]
  change M ((1 / τ) • (w₁ - w₀)) + liftedBlockOp R A w₀ - φ = 0 ↔ M w₁ - rhs = 0
  have hrel : M ((1 / τ) • (w₁ - w₀)) + liftedBlockOp R A w₀ - φ =
      (1 / τ) • (M w₁ - rhs) := by
    dsimp only [rhs]
    simp only [map_smul, map_sub, smul_add, smul_sub, smul_smul]
    have hτ1 : 1 / τ * τ = 1 := by field_simp [hτ.ne']
    rw [hτ1]
    module
  rw [hrel, smul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hinv_ne)]

/-- Single-step parameter-free unconditional energy bound for the factorized
alternating-triangular scheme when `0 ≤ A` and `0 < τ`. -/
theorem altTriFactorized_step_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {τ : ℝ} (hτ : 0 < τ) {w₀ w₁ φ : PiLp 2 Hα}
    (hstep : IsAltTriFactorizedStep R A τ w₀ w₁ φ) :
    ⟪w₁, liftedBlockOp R A w₁⟫_ℝ ≤
      ⟪w₀, liftedBlockOp R A w₀⟫_ℝ + (1 / 2 : ℝ) * τ * ‖φ‖ ^ 2 := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  exact twoLevelCanonical_step_bound (liftedBlockOp_isSymmetric hApos.isSymmetric)
    (nonneg_altTriRegularizer R hApos.isSymmetric hτ.le) hτ
    ((isAltTriFactorizedStep_iff_canonical R A hτ.ne' w₀ w₁ φ).mp hstep)

/-- Cumulative parameter-free unconditional energy bound over `n + 1` steps for the factorized
alternating-triangular scheme when `0 ≤ A` and `0 < τ`. -/
theorem altTriFactorized_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {τ : ℝ} (hτ : 0 < τ) {w φ : ℕ → PiLp 2 Hα} (n : ℕ)
    (hstep : ∀ k ≤ n, IsAltTriFactorizedStep R A τ (w k) (w (k + 1)) (φ k)) :
    ⟪w (n + 1), liftedBlockOp R A (w (n + 1))⟫_ℝ ≤
      ⟪w 0, liftedBlockOp R A (w 0)⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ ^ 2 := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  exact twoLevelCanonical_energy_bound (liftedBlockOp_isSymmetric hApos.isSymmetric)
    (nonneg_altTriRegularizer R hApos.isSymmetric hτ.le) hτ n fun k hk ↦
      (isAltTriFactorizedStep_iff_canonical R A hτ.ne' _ _ _).mp (hstep k hk)

/-- Synthesized-solution `A`-energy bound for the factorized alternating-triangular scheme on a
tight operator frame when `w 0 = (frameSynthesis R).adjoint v₀` and
`φ k = (frameSynthesis R).adjoint (φ_H k)`. -/
theorem altTriFactorized_synthesized_energy_bound {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 < τ) {w φ : ℕ → PiLp 2 Hα} {v₀ : H}
    {φ_H : ℕ → H} (n : ℕ)
    (hstep : ∀ k ≤ n, IsAltTriFactorizedStep R A τ (w k) (w (k + 1)) (φ k))
    (hw0 : w 0 = (frameSynthesis R).adjoint v₀)
    (hφ : ∀ k ≤ n, φ k = (frameSynthesis R).adjoint (φ_H k)) :
    ⟪frameSynthesis R (w (n + 1)), A (frameSynthesis R (w (n + 1)))⟫_ℝ ≤
      ⟪v₀, A v₀⟫_ℝ + (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * ‖φ_H k‖ ^ 2 := by
  have hbound := altTriFactorized_energy_bound hA hτ n hstep
  rw [inner_liftedBlockOp_right, inner_liftedBlockOp_right, hw0] at hbound
  have hv0 : frameSynthesis R ((frameSynthesis R).adjoint v₀) = v₀ :=
    DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) v₀
  have hsum : ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ ^ 2 =
      ∑ k ∈ Finset.range (n + 1), τ * ‖φ_H k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hφ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), frameSynthesis_adjoint_norm hR]
  rwa [hv0, hsum] at hbound

end AltTriSplit

/-! ### 4. Three-Level Diagonal Solution Splitting Scheme -/

section ThreeLevelDiagSplit

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Three-level explicit-implicit block-diagonal solution splitting step on `PiLp 2 Hα`:
`(1 / (2 * τ)) • (w₂ - w₀) + diagBlockOp R A (σ • w₂ + (1 - 2 * σ) • w₁ + σ • w₀) +
  (liftedBlockOp R A - diagBlockOp R A) w₁ = φ`. -/
def IsThreeLevelDiagSplitStep (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (w₀ w₁ w₂ φ : PiLp 2 Hα) : Prop :=
  (1 / (2 * τ)) • (w₂ - w₀) + diagBlockOp R A (σ • w₂ + (1 - 2 * σ) • w₁ + σ • w₀) +
    (liftedBlockOp R A - diagBlockOp R A) w₁ = φ

theorem isThreeLevelDiagSplitStep_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (w₀ w₁ w₂ φ : PiLp 2 Hα) :
    IsThreeLevelDiagSplitStep R A σ τ w₀ w₁ w₂ φ =
      ((1 / (2 * τ)) • (w₂ - w₀) + diagBlockOp R A (σ • w₂ + (1 - 2 * σ) • w₁ + σ • w₀) +
        (liftedBlockOp R A - diagBlockOp R A) w₁ = φ) := by rfl

@[grind =]
theorem isThreeLevelDiagSplitStep_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (w₀ w₁ w₂ φ : PiLp 2 Hα) :
    IsThreeLevelDiagSplitStep R A σ τ w₀ w₁ w₂ φ ↔
      (1 / (2 * τ)) • (w₂ - w₀) + diagBlockOp R A (σ • w₂ + (1 - 2 * σ) • w₁ + σ • w₀) +
        (liftedBlockOp R A - diagBlockOp R A) w₁ = φ := by rfl

/-- Equivalence between the three-level diagonal splitting step and the Samarskii canonical
three-level step on `PiLp 2 Hα` with operator `liftedBlockOp R A` and regularizer
`(τ ^ 2) • (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A)`, for `τ ≠ 0`. -/
theorem isThreeLevelDiagSplitStep_iff_canonical (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (w₀ w₁ w₂ φ : PiLp 2 Hα) :
    IsThreeLevelDiagSplitStep R A σ τ w₀ w₁ w₂ φ ↔
      IsThreeLevelCanonicalStep (liftedBlockOp R A)
        ((τ ^ 2) • (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A)) τ w₀ w₁ w₂ φ := by
  rw [isThreeLevelDiagSplitStep_iff, isThreeLevelCanonicalStep_iff, threeLevelDiffQuot_def,
    threeLevelDiffQuot_def, threeLevelAvg_def, threeLevelAvg_def]
  have heq :
      (1 / 2 : ℝ) • ((1 / τ) • (w₂ - w₁) + (1 / τ) • (w₁ - w₀)) +
        ((τ ^ 2) • (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A))
          ((1 / τ) • ((1 / τ) • (w₂ - w₁) - (1 / τ) • (w₁ - w₀))) +
        liftedBlockOp R A ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (w₂ + w₁) + (1 / 2 : ℝ) • (w₁ + w₀))) =
      (1 / (2 * τ)) • (w₂ - w₀) + diagBlockOp R A (σ • w₂ + (1 - 2 * σ) • w₁ + σ • w₀) +
        (liftedBlockOp R A - diagBlockOp R A) w₁ := by
    simp only [sub_apply, smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    have hτ1 : (1 / 2 : ℝ) * (1 / τ) = 1 / (2 * τ) := by ring
    have hτ2 : 1 / τ * (1 / τ) * (τ ^ 2 * σ) = σ := by field_simp [hτ]
    have hτ3 : 1 / τ * (1 / τ) * (τ ^ 2 * (1 / 4)) = 1 / 4 := by field_simp [hτ]
    rw [hτ1, hτ2, hτ3]
    module
  rw [heq]

private lemma nonneg_threeLevelDiagCore (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ : ℝ} (hσ : (Fintype.card ι : ℝ) / 4 ≤ σ) :
    0 ≤ σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hDpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_diagBlockOp (R := R) hA)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨?_, fun v ↦ ?_⟩
  · exact ((diagBlockOp_isSymmetric hApos.isSymmetric).smul RCLike.conj_to_real).sub
      ((liftedBlockOp_isSymmetric hApos.isSymmetric).smul RCLike.conj_to_real)
  · simp only [sub_apply, smul_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      sub_nonneg]
    have hdom := liftedBlockOp_le_card_smul_diagBlockOp R hA v
    have hdiag_nn : 0 ≤ ⟪diagBlockOp R A v, v⟫_ℝ := hDpos.inner_nonneg_left v
    nlinarith

/-- Positivity of the three-level diagonal splitting regularizer
`(τ ^ 2) • (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A)` whenever `0 ≤ A` and
`(Fintype.card ι : ℝ) / 4 ≤ σ`. -/
theorem nonneg_threeLevelDiagRegularizer (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ : ℝ} (hσ : (Fintype.card ι : ℝ) / 4 ≤ σ) (τ : ℝ) :
    0 ≤ (τ ^ 2) • (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_threeLevelDiagCore R hA hσ)
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (hpos.smul_of_nonneg (sq_nonneg τ))

/-- Componentwise block-decoupled characterization of `IsThreeLevelDiagSplitStep` for `τ ≠ 0`. -/
theorem isThreeLevelDiagSplitStep_iff_forall_component (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (w₀ w₁ w₂ φ : PiLp 2 Hα) :
    IsThreeLevelDiagSplitStep R A σ τ w₀ w₁ w₂ φ ↔
      ∀ α, (1 + (2 * σ * τ) • (R α).comp (A.comp (R α).adjoint)) (w₂ α) =
        w₀ α -
          (2 * τ) •
            ((liftedBlockOp R A w₁) α - (2 * σ) • R α (A ((R α).adjoint (w₁ α))) +
              σ • R α (A ((R α).adjoint (w₀ α)))) +
          (2 * τ) • φ α := by
  rw [isThreeLevelDiagSplitStep_iff, PiLp.ext_iff]
  refine forall_congr' fun α ↦ ?_
  rw [← sub_eq_zero,
    ← sub_eq_zero (a := (1 + (2 * σ * τ) • (R α).comp (A.comp (R α).adjoint)) (w₂ α))]
  have hinv_ne : (1 / (2 * τ) : ℝ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hτ)
  have hrel :
      ((1 / (2 * τ)) • (w₂ - w₀) + diagBlockOp R A (σ • w₂ + (1 - 2 * σ) • w₁ + σ • w₀) +
          (liftedBlockOp R A - diagBlockOp R A) w₁) α - φ α =
        (1 / (2 * τ)) •
          ((1 + (2 * σ * τ) • (R α).comp (A.comp (R α).adjoint)) (w₂ α) -
            (w₀ α -
              (2 * τ) •
                ((liftedBlockOp R A w₁) α - (2 * σ) • R α (A ((R α).adjoint (w₁ α))) +
                  σ • R α (A ((R α).adjoint (w₀ α)))) +
              (2 * τ) • φ α)) := by
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, sub_apply, add_apply,
      one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply, diagBlockOp_apply, map_add,
      map_smul, smul_add, smul_sub, smul_smul]
    have hτ1 : 1 / (2 * τ) * (2 * σ * τ) = σ := by field_simp [hτ]
    have hτ2 : 1 / (2 * τ) * (2 * τ) = 1 := by field_simp [hτ]
    have hτ3 : 1 / (2 * τ) * (2 * τ * (2 * σ)) = 2 * σ := by field_simp [hτ]
    have hτ4 : 1 / (2 * τ) * (2 * τ * σ) = σ := by field_simp [hτ]
    rw [hτ1, hτ2, hτ3, hτ4]
    module
  rw [hrel, smul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hinv_ne)]

/-- Unconditional unique solvability of one step of the three-level diagonal splitting scheme for
`0 ≤ A`, `0 ≤ σ`, and `0 < τ`. -/
theorem existsUnique_threeLevelDiagSplit_step (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (w₀ w₁ φ : PiLp 2 Hα) :
    ∃! w₂ : PiLp 2 Hα, IsThreeLevelDiagSplitStep R A σ τ w₀ w₁ w₂ φ := by
  have hDpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_diagBlockOp (R := R) hA)
  have hunit : IsUnit (1 + (2 * σ * τ) • diagBlockOp R A) :=
    (hDpos.smul_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ) hτ.le)).isUnit_one_add
  let rhs : PiLp 2 Hα :=
    w₀ - (2 * τ) • (liftedBlockOp R A w₁ - (2 * σ) • diagBlockOp R A w₁ +
      σ • diagBlockOp R A w₀) + (2 * τ) • φ
  have hinv_ne : (1 / (2 * τ) : ℝ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hτ.ne')
  refine existsUnique_of_isUnit_apply hunit rhs fun w₂ ↦ ?_
  rw [isThreeLevelDiagSplitStep_iff, ← sub_eq_zero,
    ← sub_eq_zero (a := (1 + (2 * σ * τ) • diagBlockOp R A) w₂)]
  have hrel :
      (1 / (2 * τ)) • (w₂ - w₀) + diagBlockOp R A (σ • w₂ + (1 - 2 * σ) • w₁ + σ • w₀) +
          (liftedBlockOp R A - diagBlockOp R A) w₁ - φ =
        (1 / (2 * τ)) • ((1 + (2 * σ * τ) • diagBlockOp R A) w₂ - rhs) := by
    dsimp only [rhs]
    simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, map_add, map_smul, smul_add,
      smul_sub, smul_smul]
    have hτ1 : 1 / (2 * τ) * (2 * σ * τ) = σ := by field_simp [hτ.ne']
    have hτ2 : 1 / (2 * τ) * (2 * τ) = 1 := by field_simp [hτ.ne']
    have hτ3 : 1 / (2 * τ) * (2 * τ * (2 * σ)) = 2 * σ := by field_simp [hτ.ne']
    have hτ4 : 1 / (2 * τ) * (2 * τ * σ) = σ := by field_simp [hτ.ne']
    rw [hτ1, hτ2, hτ3, hτ4]
    module
  rw [hrel, smul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hinv_ne)]

/-- Telescoping canonical-energy bound for the three-level diagonal splitting scheme when `A` is
symmetric, `0 < τ`, and `σ : ℝ` is arbitrary. -/
theorem threeLevelDiagSplit_canonical_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) {w φ : ℕ → PiLp 2 Hα} (n : ℕ)
    (hstep : ∀ k, 1 ≤ k → k ≤ n →
      IsThreeLevelDiagSplitStep R A σ τ (w (k - 1)) (w k) (w (k + 1)) (φ k)) :
    ⟪w (n + 1) - w n,
          (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) (w (n + 1) - w n)⟫_ℝ +
        ⟪threeLevelAvg (w n) (w (n + 1)),
          liftedBlockOp R A (threeLevelAvg (w n) (w (n + 1)))⟫_ℝ ≤
      ⟪w 1 - w 0, (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) (w 1 - w 0)⟫_ℝ +
        ⟪threeLevelAvg (w 0) (w 1), liftedBlockOp R A (threeLevelAvg (w 0) (w 1))⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, τ * ‖φ k‖ ^ 2 := by
  let Q : PiLp 2 Hα →L[ℝ] PiLp 2 Hα := σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A
  have hQsymm : (Q : PiLp 2 Hα →ₗ[ℝ] PiLp 2 Hα).IsSymmetric :=
    ((diagBlockOp_isSymmetric hA).smul RCLike.conj_to_real).sub
      ((liftedBlockOp_isSymmetric hA).smul RCLike.conj_to_real)
  have hDsymm :
      (((τ ^ 2) • Q : PiLp 2 Hα →L[ℝ] PiLp 2 Hα) : PiLp 2 Hα →ₗ[ℝ] PiLp 2 Hα).IsSymmetric :=
    hQsymm.smul RCLike.conj_to_real
  have hcan := threeLevelCanonical_energy_bound (liftedBlockOp_isSymmetric hA) hDsymm hτ n
    fun k hk1 hkn ↦ (isThreeLevelDiagSplitStep_iff_canonical R A σ hτ.ne' _ _ _ _).mp
      (hstep k hk1 hkn)
  have hterm : ∀ u₀ u₁ : PiLp 2 Hα,
      ⟪threeLevelDiffQuot τ u₀ u₁, ((τ ^ 2) • Q) (threeLevelDiffQuot τ u₀ u₁)⟫_ℝ =
        ⟪u₁ - u₀, Q (u₁ - u₀)⟫_ℝ := fun u₀ u₁ ↦ by
    rw [threeLevelDiffQuot_def, smul_apply, map_smul, inner_smul_left, inner_smul_right,
      inner_smul_right, RCLike.conj_to_real]
    have hτ' : 1 / τ * (τ ^ 2 * (1 / τ * ⟪u₁ - u₀, Q (u₁ - u₀)⟫_ℝ)) =
        ⟪u₁ - u₀, Q (u₁ - u₀)⟫_ℝ := by field_simp [hτ.ne']
    exact hτ'
  rw [hterm, hterm] at hcan
  exact hcan

/-- Telescoping midpoint-average energy stability bound for the three-level diagonal splitting
scheme when `0 ≤ A`, `(Fintype.card ι : ℝ) / 4 ≤ σ`, and `0 < τ`. -/
theorem threeLevelDiagSplit_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : (Fintype.card ι : ℝ) / 4 ≤ σ) (hτ : 0 < τ) {w φ : ℕ → PiLp 2 Hα} (n : ℕ)
    (hstep : ∀ k, 1 ≤ k → k ≤ n →
      IsThreeLevelDiagSplitStep R A σ τ (w (k - 1)) (w k) (w (k + 1)) (φ k)) :
    ⟪threeLevelAvg (w n) (w (n + 1)),
        liftedBlockOp R A (threeLevelAvg (w n) (w (n + 1)))⟫_ℝ ≤
      ⟪w 1 - w 0, (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) (w 1 - w 0)⟫_ℝ +
        ⟪threeLevelAvg (w 0) (w 1), liftedBlockOp R A (threeLevelAvg (w 0) (w 1))⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, τ * ‖φ k‖ ^ 2 := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hQpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_threeLevelDiagCore R hA hσ)
  have hnn : 0 ≤ ⟪w (n + 1) - w n,
      (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) (w (n + 1) - w n)⟫_ℝ :=
    hQpos.re_inner_nonneg_right _
  linarith [threeLevelDiagSplit_canonical_energy_bound hApos.isSymmetric σ hτ n hstep]

/-- Synthesized-solution midpoint-average `A`-energy bound for the three-level diagonal splitting
scheme on a tight operator frame when `φ k = (frameSynthesis R).adjoint (φ_H k)`. -/
theorem threeLevelDiagSplit_synthesized_energy_bound {R : ∀ α, H →L[ℝ] Hα α}
    (hR : IsTightFrame R) {A : H →L[ℝ] H} (hA : 0 ≤ A) {σ τ : ℝ}
    (hσ : (Fintype.card ι : ℝ) / 4 ≤ σ) (hτ : 0 < τ) {w φ : ℕ → PiLp 2 Hα} {φ_H : ℕ → H}
    (n : ℕ)
    (hstep : ∀ k, 1 ≤ k → k ≤ n →
      IsThreeLevelDiagSplitStep R A σ τ (w (k - 1)) (w k) (w (k + 1)) (φ k))
    (hφ : ∀ k, 1 ≤ k → k ≤ n → φ k = (frameSynthesis R).adjoint (φ_H k)) :
    ⟪frameSynthesis R (threeLevelAvg (w n) (w (n + 1))),
        A (frameSynthesis R (threeLevelAvg (w n) (w (n + 1))))⟫_ℝ ≤
      ⟪w 1 - w 0, (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) (w 1 - w 0)⟫_ℝ +
        ⟪frameSynthesis R (threeLevelAvg (w 0) (w 1)),
          A (frameSynthesis R (threeLevelAvg (w 0) (w 1)))⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, τ * ‖φ_H k‖ ^ 2 := by
  have hbound := threeLevelDiagSplit_energy_bound hA hσ hτ n hstep
  rw [inner_liftedBlockOp_right, inner_liftedBlockOp_right] at hbound
  have hsum : ∑ k ∈ Finset.Icc 1 n, τ * ‖φ k‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, τ * ‖φ_H k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    rw [hφ k hk1 hkn, frameSynthesis_adjoint_norm hR]
  rwa [hsum] at hbound

end ThreeLevelDiagSplit

/-! ### 5. Sharpness Witnesses for `σ ≥ p / 2` and `σ ≥ p / 4` -/

section SharpnessWitnesses

private def constFrame (p : ℕ) : Fin p → (ℝ →L[ℝ] ℝ) :=
  fun _ ↦ (1 / Real.sqrt p) • (1 : ℝ →L[ℝ] ℝ)

private def onesVec (p : ℕ) : PiLp 2 (fun _ : Fin p ↦ ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm fun _ ↦ 1

private lemma constFrame_adjoint (p : ℕ) (α : Fin p) :
    (constFrame p α).adjoint = constFrame p α := by
  dsimp only [constFrame]
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_trivial, star_one]

private lemma isTightFrame_constFrame (p : ℕ) [NeZero p] : IsTightFrame (constFrame p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsq : (1 / Real.sqrt p) * (1 / Real.sqrt p) = 1 / (p : ℝ) := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hp.le]
  rw [isTightFrame_iff]
  simp_rw [constFrame_adjoint]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [sum_apply, one_apply_eq_self]
  simp only [constFrame, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
    smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (p : ℝ) * (1 / Real.sqrt p * (1 / Real.sqrt p * u))
      = ((p : ℝ) * ((1 / Real.sqrt p) * (1 / Real.sqrt p))) * u := by ring
    _ = ((p : ℝ) * (1 / (p : ℝ))) * u := by rw [hsq]
    _ = u := by field_simp [hp.ne']

private lemma diagBlockOp_constFrame_apply (p : ℕ)
    (v : PiLp 2 (fun _ : Fin p ↦ ℝ)) :
    diagBlockOp (constFrame p) 1 v = (1 / (p : ℝ)) • v := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsq : (1 / Real.sqrt p) * (1 / Real.sqrt p) = 1 / (p : ℝ) := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hp]
  ext α
  rw [diagBlockOp_apply, constFrame_adjoint, PiLp.smul_apply]
  simp only [constFrame, one_apply_eq_self, smul_apply, smul_eq_mul]
  linear_combination v α * hsq

private lemma liftedBlockOp_constFrame_onesVec (p : ℕ) [NeZero p] :
    liftedBlockOp (constFrame p) 1 (onesVec p) = onesVec p := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsq : (p : ℝ) * (1 / Real.sqrt p * (1 / Real.sqrt p)) = 1 := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hp.le]
    exact mul_one_div_cancel hp.ne'
  ext α
  rw [liftedBlockOp_component]
  simp_rw [constFrame_adjoint]
  simp only [constFrame, onesVec, PiLp.continuousLinearEquiv_symm_apply, one_apply_eq_self,
    smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact hsq

private lemma inner_onesVec_self (p : ℕ) : ⟪onesVec p, onesVec p⟫_ℝ = (p : ℝ) := by
  rw [PiLp.inner_apply]
  simp [onesVec]

private lemma inner_onesVec_liftedBlockOp (p : ℕ) [NeZero p] (c : ℝ) :
    ⟪c • onesVec p, liftedBlockOp (constFrame p) 1 (c • onesVec p)⟫_ℝ = c ^ 2 * (p : ℝ) := by
  rw [map_smul, liftedBlockOp_constFrame_onesVec, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_onesVec_self]
  ring

private lemma isUnit_smul_one_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) : IsUnit (a • (1 : E →L[ℝ] E)) := by
  refine ⟨⟨a • (1 : E →L[ℝ] E), a⁻¹ • (1 : E →L[ℝ] E), ?_, ?_⟩, rfl⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    change a • (a⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    change a⁻¹ • (a • x) = x
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]

private lemma one_add_mul_ne_zero_of_ge {a τ : ℝ} (hτ : 0 < τ) (hle : 2 / |a| ≤ τ) :
    1 + a * τ ≠ 0 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have h2 : 2 ≤ |a| * τ := (div_le_iff₀' (abs_pos.mpr ha0)).mp hle
    have h3 : |a * τ| = |a| * τ := by rw [abs_mul, abs_of_pos hτ]
    intro hzero
    have h4 : |a * τ| = 1 := by
      have hneg : a * τ = -1 := by linarith
      rw [hneg, abs_neg, abs_one]
    linarith

/-- **Sharpness witness for `σ ≥ p / 2` (two-level diagonal splitting)**: for every `p ≥ 1`
(`[NeZero p]`) and every `σ < (p : ℝ) / 2`, on `H = ℝ` with `A = 1` and the constant tight frame
`R α u = (1 / √p) • u` on `Fin p`, there exist a step size `τ > 0` with invertible diagonal step
operator `1 + (σ * τ) • diagBlockOp R 1`, an amplification factor `γ` with `1 < |γ|`, and a
homogeneous trajectory `w : ℕ → PiLp 2 (fun _ : Fin p ↦ ℝ)` (`φ = 0`) whose lifted `A`-energy
starts strictly positive and grows geometrically as `(γ ^ 2) ^ k`. -/
theorem exists_twoLevelDiagSplit_energy_growth (p : ℕ) [NeZero p] {σ : ℝ}
    (hσ : σ < (p : ℝ) / 2) :
    ∃ (R : Fin p → (ℝ →L[ℝ] ℝ)) (τ γ : ℝ) (w : ℕ → PiLp 2 (fun _ : Fin p ↦ ℝ)),
      IsTightFrame R ∧
        0 < τ ∧
        IsUnit (1 + (σ * τ) • diagBlockOp R 1) ∧
        ¬ (0 ≤ σ • diagBlockOp R 1 - (1 / 2 : ℝ) • liftedBlockOp R 1) ∧
        (∀ k, IsTwoLevelDiagSplitStep R 1 σ τ (w k) (w (k + 1)) 0) ∧
        0 < ⟪w 0, liftedBlockOp R 1 (w 0)⟫_ℝ ∧
        1 < |γ| ∧
        ∀ k, ⟪w k, liftedBlockOp R 1 (w k)⟫_ℝ =
          (γ ^ 2) ^ k * ⟪w 0, liftedBlockOp R 1 (w 0)⟫_ℝ := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  let σ' : ℝ := σ / (p : ℝ)
  have hσ' : σ' < 1 / 2 := by
    dsimp only [σ']
    rw [div_lt_div_iff₀ hp two_pos]
    linarith
  have h12σ' : 0 < 1 - 2 * σ' := by linarith
  let τ : ℝ := max (3 / (1 - 2 * σ')) (2 / |σ'|)
  have hτ : 0 < τ := lt_of_lt_of_le (div_pos (by norm_num) h12σ') (le_max_left _ _)
  have hden : 1 + σ' * τ ≠ 0 := one_add_mul_ne_zero_of_ge hτ (le_trans (le_max_right _ _) le_rfl)
  have hτ3 : 3 ≤ (1 - 2 * σ') * τ := (div_le_iff₀' h12σ').mp (le_max_left _ _)
  let γ : ℝ := (1 - (1 - σ') * τ) / (1 + σ' * τ)
  let R := constFrame p
  let e := onesVec p
  let w : ℕ → PiLp 2 (fun _ : Fin p ↦ ℝ) := fun k ↦ (γ ^ k) • e
  have hdiag_eq : diagBlockOp R 1 = (1 / (p : ℝ)) • (1 : PiLp 2 _ →L[ℝ] PiLp 2 _) := by
    ext v α
    simp [R, diagBlockOp_constFrame_apply]
  have hunit : IsUnit (1 + (σ * τ) • diagBlockOp R 1) := by
    have hop : (1 : PiLp 2 (fun _ : Fin p ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin p ↦ ℝ)) +
        (σ * τ) • diagBlockOp R 1 = (1 + σ' * τ) • 1 := by
      rw [hdiag_eq, smul_smul]
      ext v α
      simp only [add_apply, smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      dsimp only [σ']
      field_simp [hp.ne']
    rw [hop]
    exact isUnit_smul_one_of_ne_zero hden
  have hnot_nonneg : ¬ (0 ≤ σ • diagBlockOp R 1 - (1 / 2 : ℝ) • liftedBlockOp R 1) :=
    fun hreg ↦ by
      have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hreg).re_inner_nonneg_right e
      rw [RCLike.re_to_real, sub_apply, smul_apply, smul_apply, hdiag_eq, smul_apply,
        one_apply_eq_self] at hre
      dsimp only [R, e] at hre
      rw [liftedBlockOp_constFrame_onesVec, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_onesVec_self] at hre
      have hval : σ * (1 / (p : ℝ) * (p : ℝ)) - 1 / 2 * (p : ℝ) = σ - (p : ℝ) / 2 := by
        field_simp [hp.ne']
      linarith
  have hγ_sq : 1 < γ ^ 2 := by
    have hdiff : γ ^ 2 - 1 = τ * ((1 - 2 * σ') * τ - 2) / (1 + σ' * τ) ^ 2 := by
      dsimp only [γ]
      field_simp [hden]
      ring
    have hpos : 0 < γ ^ 2 - 1 := by
      rw [hdiff]
      exact div_pos (mul_pos hτ (by linarith)) (sq_pos_of_ne_zero hden)
    linarith
  have hγ_abs : 1 < |γ| := by
    have habs_sq : (1 : ℝ) ^ 2 < |γ| ^ 2 := by rw [one_pow, sq_abs]; exact hγ_sq
    exact (sq_lt_sq₀ zero_le_one (abs_nonneg γ)).mp habs_sq
  have hstep_scalar :
      (1 / τ) * (γ - 1) + (1 / (p : ℝ)) * (σ * γ + (1 - σ)) + (1 - 1 / (p : ℝ)) = 0 := by
    have hnum : (1 + σ' * τ) * γ = 1 - (1 - σ') * τ := mul_div_cancel₀ _ hden
    apply mul_left_cancel₀ hτ.ne'
    apply mul_left_cancel₀ hp.ne'
    have hexp :
        (p : ℝ) * (τ * ((1 / τ) * (γ - 1) + (1 / (p : ℝ)) * (σ * γ + (1 - σ)) +
          (1 - 1 / (p : ℝ)))) =
        (p : ℝ) * ((1 + σ' * τ) * γ - (1 - (1 - σ') * τ)) := by
      dsimp only [σ']
      field_simp [hτ.ne', hp.ne']
      ring
    rw [hexp, hnum, sub_self, mul_zero, mul_zero, mul_zero]
  refine ⟨R, τ, γ, w, isTightFrame_constFrame p, hτ, hunit, hnot_nonneg, fun k ↦ ?_, ?_, hγ_abs,
    fun k ↦ ?_⟩
  · rw [isTwoLevelDiagSplitStep_iff]
    dsimp only [w, R, e]
    rw [pow_succ, sub_apply, map_smul, liftedBlockOp_constFrame_onesVec]
    ext α
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      diagBlockOp_constFrame_apply, onesVec, PiLp.continuousLinearEquiv_symm_apply, smul_eq_mul,
      mul_one]
    linear_combination γ ^ k * hstep_scalar
  · dsimp only [w, R, e]
    rw [pow_zero, inner_onesVec_liftedBlockOp, one_pow, one_mul]
    exact hp
  · dsimp only [w, R, e]
    rw [inner_onesVec_liftedBlockOp, pow_zero, inner_onesVec_liftedBlockOp, one_pow, one_mul,
      pow_right_comm]

/-- **Sharpness witness for `σ ≥ p / 4` (three-level diagonal splitting)**: for every `p ≥ 1`
(`[NeZero p]`) and every `σ < (p : ℝ) / 4`, on `H = ℝ` with `A = 1` and the constant tight frame
`R α u = (1 / √p) • u` on `Fin p`, there exist a step size `τ > 0` with invertible diagonal step
operator `1 + (2 * σ * τ) • diagBlockOp R 1`, a characteristic root `lam < -1`, and a homogeneous
trajectory `w : ℕ → PiLp 2 (fun _ : Fin p ↦ ℝ)` (`φ = 0`) whose midpoint-average lifted `A`-energy
starts strictly positive and grows geometrically as `(lam ^ 2) ^ k`. -/
theorem exists_threeLevelDiagSplit_energy_growth (p : ℕ) [NeZero p] {σ : ℝ}
    (hσ : σ < (p : ℝ) / 4) :
    ∃ (R : Fin p → (ℝ →L[ℝ] ℝ)) (τ lam : ℝ) (w : ℕ → PiLp 2 (fun _ : Fin p ↦ ℝ)),
      IsTightFrame R ∧
        0 < τ ∧
        IsUnit (1 + (2 * σ * τ) • diagBlockOp R 1) ∧
        ¬ (0 ≤ (τ ^ 2) • (σ • diagBlockOp R 1 - (1 / 4 : ℝ) • liftedBlockOp R 1)) ∧
        (∀ k, IsThreeLevelDiagSplitStep R 1 σ τ (w k) (w (k + 1)) (w (k + 2)) 0) ∧
        0 < ⟪threeLevelAvg (w 0) (w 1), liftedBlockOp R 1 (threeLevelAvg (w 0) (w 1))⟫_ℝ ∧
        lam < -1 ∧
        ∀ k,
          ⟪threeLevelAvg (w k) (w (k + 1)), liftedBlockOp R 1 (threeLevelAvg (w k) (w (k + 1)))⟫_ℝ =
            (lam ^ 2) ^ k *
              ⟪threeLevelAvg (w 0) (w 1), liftedBlockOp R 1 (threeLevelAvg (w 0) (w 1))⟫_ℝ := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  let σ' : ℝ := σ / (p : ℝ)
  have hσ' : σ' < 1 / 4 := by
    dsimp only [σ']
    rw [div_lt_div_iff₀ hp (by norm_num)]
    linarith
  have h14σ' : 0 < 1 - 4 * σ' := by linarith
  let τ : ℝ := 1 / (1 + 4 * |σ'|)
  have hden_τ : 0 < 1 + 4 * |σ'| := by positivity
  have hτ : 0 < τ := div_pos one_pos hden_τ
  let a : ℝ := 1 + 2 * σ' * τ
  let b : ℝ := 2 * τ * (1 - 2 * σ')
  let c : ℝ := 2 * σ' * τ - 1
  have ha_pos : 0 < a := by
    have habs : -|σ'| ≤ σ' := neg_abs_le σ'
    have h1 : -2 * |σ'| * τ ≤ 2 * σ' * τ := by nlinarith
    have h2 : 2 * |σ'| * τ ≤ 1 / 2 := by
      dsimp only [τ]
      rw [mul_one_div, div_le_div_iff₀ hden_τ two_pos]
      linarith [abs_nonneg σ']
    dsimp only [a]
    linarith
  let Δ : ℝ := 4 + 4 * (1 - 4 * σ') * τ ^ 2
  have hΔ_eq : b ^ 2 - 4 * a * c = Δ := by
    dsimp only [a, b, c, Δ]
    ring
  have hΔ_pos : 0 < Δ := by positivity
  let s : ℝ := Real.sqrt Δ
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  let lam : ℝ := (-b - s) / (2 * a)
  have hroot : a * lam ^ 2 + b * lam + c = 0 := by
    have ha2 : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha_pos.ne'
    have ha2_sq : (2 * a) ^ 2 ≠ 0 := pow_ne_zero 2 ha2
    apply mul_left_cancel₀ ha2_sq
    have hexp : (2 * a) ^ 2 * (a * lam ^ 2 + b * lam + c) =
        a * (s ^ 2 - (b ^ 2 - 4 * a * c)) := by
      dsimp only [lam]
      field_simp [ha2]
      ring
    rw [hexp, hs_sq, hΔ_eq, sub_self, mul_zero, mul_zero]
  have hlam_lt : lam < -1 := by
    have hsq_lt : (2 * a - b) ^ 2 < s ^ 2 := by
      have hdiff : s ^ 2 - (2 * a - b) ^ 2 = 8 * a * (1 - 4 * σ') * τ := by
        rw [hs_sq, ← hΔ_eq]
        dsimp only [a, b, c]
        ring
      have hpos : 0 < 8 * a * (1 - 4 * σ') * τ := by positivity
      exact sub_pos.mp (hdiff.symm ▸ hpos)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg Δ
    have hlt_s : 2 * a - b < s := by nlinarith
    dsimp only [lam]
    rw [div_lt_iff₀ (mul_pos two_pos ha_pos)]
    linarith
  let R := constFrame p
  let e := onesVec p
  let w : ℕ → PiLp 2 (fun _ : Fin p ↦ ℝ) := fun k ↦ (lam ^ k) • e
  have hdiag_eq : diagBlockOp R 1 = (1 / (p : ℝ)) • (1 : PiLp 2 _ →L[ℝ] PiLp 2 _) := by
    ext v α
    simp [R, diagBlockOp_constFrame_apply]
  have hunit : IsUnit (1 + (2 * σ * τ) • diagBlockOp R 1) := by
    have hop : (1 : PiLp 2 (fun _ : Fin p ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin p ↦ ℝ)) +
        (2 * σ * τ) • diagBlockOp R 1 = a • 1 := by
      rw [hdiag_eq, smul_smul]
      ext v α
      simp only [add_apply, smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      dsimp only [a, σ']
      field_simp [hp.ne']
    rw [hop]
    exact isUnit_smul_one_of_ne_zero ha_pos.ne'
  have hnot_nonneg :
      ¬ (0 ≤ (τ ^ 2) • (σ • diagBlockOp R 1 - (1 / 4 : ℝ) • liftedBlockOp R 1)) :=
    fun hreg ↦ by
      have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hreg).re_inner_nonneg_right e
      rw [RCLike.re_to_real, smul_apply, sub_apply, smul_apply, smul_apply, hdiag_eq, smul_apply,
        one_apply_eq_self] at hre
      dsimp only [R, e] at hre
      rw [liftedBlockOp_constFrame_onesVec, inner_smul_right, inner_sub_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_onesVec_self] at hre
      have hval : τ ^ 2 * (σ * (1 / (p : ℝ) * (p : ℝ)) - 1 / 4 * (p : ℝ)) =
          τ ^ 2 * (σ - (p : ℝ) / 4) := by
        field_simp [hp.ne']
      have hneg : τ ^ 2 * (σ - (p : ℝ) / 4) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hτ) (by linarith)
      linarith
  have havg_eq : ∀ k : ℕ, threeLevelAvg (w k) (w (k + 1)) = (lam ^ k * ((lam + 1) / 2)) • e :=
    fun k ↦ by
      dsimp only [w]
      rw [threeLevelAvg_def, pow_succ]
      module
  have hstep_scalar :
      (1 / (2 * τ)) * (lam ^ 2 - 1) +
        (1 / (p : ℝ)) * (σ * lam ^ 2 + (1 - 2 * σ) * lam + σ) +
        (lam - (1 / (p : ℝ)) * lam) = 0 := by
    have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ.ne'
    apply mul_left_cancel₀ h2τ
    apply mul_left_cancel₀ hp.ne'
    have hexp :
        (p : ℝ) * ((2 * τ) * ((1 / (2 * τ)) * (lam ^ 2 - 1) +
          (1 / (p : ℝ)) * (σ * lam ^ 2 + (1 - 2 * σ) * lam + σ) +
          (lam - (1 / (p : ℝ)) * lam))) =
        (p : ℝ) * (a * lam ^ 2 + b * lam + c) := by
      dsimp only [a, b, c, σ']
      field_simp [hτ.ne', hp.ne']
      ring
    rw [hexp, hroot, mul_zero, mul_zero, mul_zero]
  refine ⟨R, τ, lam, w, isTightFrame_constFrame p, hτ, hunit, hnot_nonneg, fun k ↦ ?_, ?_,
    hlam_lt, fun k ↦ ?_⟩
  · rw [isThreeLevelDiagSplitStep_iff]
    dsimp only [w, R, e]
    have hk2 : lam ^ (k + 2) = lam ^ k * lam ^ 2 := by ring
    have hk1 : lam ^ (k + 1) = lam ^ k * lam := by ring
    rw [hk2, hk1, sub_apply, map_smul, liftedBlockOp_constFrame_onesVec]
    ext α
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      diagBlockOp_constFrame_apply, onesVec, PiLp.continuousLinearEquiv_symm_apply, smul_eq_mul,
      mul_one]
    linear_combination lam ^ k * hstep_scalar
  · rw [havg_eq 0, pow_zero, one_mul]
    dsimp only [R, e]
    rw [inner_onesVec_liftedBlockOp]
    have hne : (lam + 1) / 2 ≠ 0 := div_ne_zero (by linarith) two_ne_zero
    exact mul_pos (sq_pos_of_ne_zero hne) hp
  · rw [havg_eq k, havg_eq 0, pow_zero, one_mul]
    dsimp only [R, e]
    rw [inner_onesVec_liftedBlockOp, inner_onesVec_liftedBlockOp, mul_pow, pow_right_comm,
      mul_assoc]

end SharpnessWitnesses

end PaperLib.NumericalAnalysis.SolutionSplitting
