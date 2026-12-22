module

public import PaperLib.Probability.IncreasingSubsequence.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Variational Equivalence and $C_b^1$ Extension for Planar LIS Densities

Standard Lean axioms analytic foundations establishing all three parts of the Deuschel–Zeitouni
regularity and
variational equivalence lemma for $C_b^1$ bounded-below probability densities on $[0, 1]^2$:

1. **Automatic $C_b^1([0, 1]^2)$ boundedness and Lipschitz continuity**: every density satisfying
   `ProbabilityTheory.IsCb1PosSquareDensity` is bounded on $[0, 1]^2$, has bounded Fréchet
   derivative within $[0, 1]^2$, and is globally Lipschitz on $[0, 1]^2$
   (`ProbabilityTheory.IsCb1PosSquareDensity.exists_abs_le`,
   `ProbabilityTheory.IsCb1PosSquareDensity.exists_norm_fderivWithin_le`,
   `ProbabilityTheory.IsCb1PosSquareDensity.exists_lipschitzOnWith`).
2. **Global $C^1(\mathbb{R})$ extension of paths**: every $C^1$ coordinatewise non-decreasing path
   $\psi : [0, 1] \to \mathbb{R}^2$ joining $(0, 0)$ to $(1, 1)$
   (`ProbabilityTheory.IsC1OnUnitIntervalSquarePath`) extends via affine tangent rays
   (`ProbabilityTheory.extendSquarePath`) to a globally $C^1(\mathbb{R})$ admissible path
   (`ProbabilityTheory.contDiff_extendSquarePath`), yielding exact equality of
   `ProbabilityTheory.variationalSquareLISConst` with the supremum over $C^1([0, 1])$ paths
   (`ProbabilityTheory.variationalSquareLISConst_eq_sSup_c1On`).
3. **Equivalence with Lipschitz and arbitrary monotone curves**: using double-Steklov smoothing of
   coordinatewise clamped monotone paths and Fatou's lemma, every monotone path
   $\gamma : [0, 1] \to [0, 1]^2$ from $(0, 0)$ to $(1, 1)$
   (`ProbabilityTheory.IsMonotoneSquarePath`) has variational score
   `ProbabilityTheory.monotonePathVariationalScore` bounded above by
   `ProbabilityTheory.variationalSquareLISConst`
   (`ProbabilityTheory.IsCb1PosSquareDensity.monotonePathVariationalScore_le`), establishing
   equality of the variational suprema over $C^1$, Lipschitz
   (`ProbabilityTheory.IsLipschitzSquarePath`), and arbitrary monotone paths
   (`ProbabilityTheory.IsCb1PosSquareDensity.variationalSquareLISConst_eq_sSup_lipschitz`,
   `ProbabilityTheory.IsCb1PosSquareDensity.variationalSquareLISConst_eq_sSup_monotone`),
   illustrated on discontinuous jump (`ProbabilityTheory.jumpSquarePath`), piecewise-linear
   corner (`ProbabilityTheory.cornerSquarePath`), and diagonal benchmark paths.

## Main declarations

- `ProbabilityTheory.IsCb1PosSquareDensity.exists_abs_le`,
  `ProbabilityTheory.IsCb1PosSquareDensity.exists_norm_fderivWithin_le`,
  `ProbabilityTheory.IsCb1PosSquareDensity.exists_lipschitzOnWith`.
- `ProbabilityTheory.IsC1OnUnitIntervalSquarePath`, `ProbabilityTheory.extendSquarePath`,
  `ProbabilityTheory.contDiff_extendSquarePath`, `ProbabilityTheory.deriv_fst_extendSquarePath`,
  `ProbabilityTheory.deriv_snd_extendSquarePath`,
  `ProbabilityTheory.IsC1OnUnitIntervalSquarePath.isAdmissibleSquarePath_extendSquarePath`,
  `ProbabilityTheory.variationalSquareLISConst_eq_sSup_c1On`.
- `ProbabilityTheory.IsMonotoneSquarePath`, `ProbabilityTheory.IsLipschitzSquarePath`,
  `ProbabilityTheory.monotonePathVariationalScore`,
  `ProbabilityTheory.IsCb1PosSquareDensity.monotonePathVariationalScore_le`,
  `ProbabilityTheory.IsCb1PosSquareDensity.variationalSquareLISConst_eq_sSup_lipschitz`,
  `ProbabilityTheory.IsCb1PosSquareDensity.variationalSquareLISConst_eq_sSup_monotone`,
  `ProbabilityTheory.jumpSquarePath`, `ProbabilityTheory.cornerSquarePath`.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory
section Cb1Bounds
private lemma uniqueDiffOn_closedUnitSquare : UniqueDiffOn ℝ closedUnitSquare :=
  closedUnitSquare_def ▸ (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)

private lemma convex_closedUnitSquare : Convex ℝ closedUnitSquare :=
  closedUnitSquare_def ▸ (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

/-- Every $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$ is bounded in absolute
value on $[0, 1]^2$. -/
theorem IsCb1PosSquareDensity.exists_abs_le {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) :
    ∃ M ≥ 0, ∀ p ∈ closedUnitSquare, |ρ p| ≤ M := by
  obtain ⟨p₀, -, hp₀_max⟩ := isCompact_closedUnitSquare.exists_isMaxOn ⟨(0, 0), by simp⟩
    (continuous_abs.comp_continuousOn hρ.continuousOn)
  exact ⟨|ρ p₀|, abs_nonneg _, fun p hp ↦ hp₀_max hp⟩

/-- Every $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$ has bounded Fréchet
derivative within $[0, 1]^2$. -/
theorem IsCb1PosSquareDensity.exists_norm_fderivWithin_le {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    ∃ M' ≥ 0, ∀ p ∈ closedUnitSquare, ‖fderivWithin ℝ ρ closedUnitSquare p‖ ≤ M' := by
  obtain ⟨p₀, -, hp₀_max⟩ := isCompact_closedUnitSquare.exists_isMaxOn ⟨(0, 0), by simp⟩
    (continuous_norm.comp_continuousOn
      (hρ.contDiffOn.continuousOn_fderivWithin uniqueDiffOn_closedUnitSquare le_rfl))
  exact ⟨‖fderivWithin ℝ ρ closedUnitSquare p₀‖, norm_nonneg _, fun p hp ↦ hp₀_max hp⟩

/-- Every $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$ is Lipschitz on
$[0, 1]^2$. -/
theorem IsCb1PosSquareDensity.exists_lipschitzOnWith {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) : ∃ K : NNReal, LipschitzOnWith K ρ closedUnitSquare := by
  obtain ⟨M', hM'0, hM'⟩ := hρ.exists_norm_fderivWithin_le
  exact ⟨⟨M', hM'0⟩, convex_closedUnitSquare.lipschitzOnWith_of_nnNorm_fderivWithin_le
    (hρ.contDiffOn.differentiableOn one_ne_zero) fun p hp ↦ NNReal.coe_le_coe.mp (hM' p hp)⟩
end Cb1Bounds

section C1Extension
/-- A path $\psi : \mathbb{R} \to \mathbb{R}^2$ is a $C^1([0, 1])$ monotone square path if it is
$C^1$ on $[0, 1]$, satisfies $\psi(0) = (0, 0)$ and $\psi(1) = (1, 1)$, and has non-decreasing
coordinates on $[0, 1]$. -/
def IsC1OnUnitIntervalSquarePath (ψ : ℝ → ℝ × ℝ) : Prop :=
  ContDiffOn ℝ 1 ψ (Icc 0 1) ∧ ψ 0 = (0, 0) ∧ ψ 1 = (1, 1) ∧
    MonotoneOn (fun t ↦ (ψ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (ψ t).2) (Icc 0 1)

lemma isC1OnUnitIntervalSquarePath_def (ψ : ℝ → ℝ × ℝ) :
    IsC1OnUnitIntervalSquarePath ψ ↔ ContDiffOn ℝ 1 ψ (Icc 0 1) ∧ ψ 0 = (0, 0) ∧ ψ 1 = (1, 1) ∧
      MonotoneOn (fun t ↦ (ψ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (ψ t).2) (Icc 0 1) := Iff.rfl

@[simp, grind =]
lemma isC1OnUnitIntervalSquarePath_iff (ψ : ℝ → ℝ × ℝ) :
    IsC1OnUnitIntervalSquarePath ψ ↔ ContDiffOn ℝ 1 ψ (Icc 0 1) ∧ ψ 0 = (0, 0) ∧ ψ 1 = (1, 1) ∧
      MonotoneOn (fun t ↦ (ψ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (ψ t).2) (Icc 0 1) := Iff.rfl

/-- Canonical affine-tangent extension of a path $\psi : [0, 1] \to \mathbb{R}^2$ to
$\mathbb{R}$. -/
noncomputable def extendSquarePath (ψ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if t < 0 then ψ 0 + t • derivWithin ψ (Icc 0 1) 0
  else if t ≤ 1 then ψ t
  else ψ 1 + (t - 1) • derivWithin ψ (Icc 0 1) 1

lemma extendSquarePath_def (ψ : ℝ → ℝ × ℝ) (t : ℝ) :
    extendSquarePath ψ t = if t < 0 then ψ 0 + t • derivWithin ψ (Icc 0 1) 0
      else if t ≤ 1 then ψ t else ψ 1 + (t - 1) • derivWithin ψ (Icc 0 1) 1 := rfl

@[simp]
lemma extendSquarePath_of_mem_Icc (ψ : ℝ → ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    extendSquarePath ψ t = ψ t := by
  rw [extendSquarePath_def]; split_ifs with hlt hle
  · exact (not_lt_of_ge ht.1 hlt).elim
  · rfl
  · exact (hle ht.2).elim

private lemma extendSquarePath_eq_left_of_le (ψ : ℝ → ℝ × ℝ) {t : ℝ} (ht : t ≤ 0) :
    extendSquarePath ψ t = ψ 0 + t • derivWithin ψ (Icc 0 1) 0 := by
  rw [extendSquarePath_def]; split_ifs with hlt hle
  · rfl
  · simp [le_antisymm ht (not_lt.mp hlt)]
  · exact (hle (ht.trans zero_le_one)).elim

private lemma extendSquarePath_eq_right_of_le (ψ : ℝ → ℝ × ℝ) {t : ℝ} (ht : 1 ≤ t) :
    extendSquarePath ψ t = ψ 1 + (t - 1) • derivWithin ψ (Icc 0 1) 1 := by
  rw [extendSquarePath_def]; split_ifs with hlt hle
  · exact (not_lt_of_ge (zero_le_one.trans ht) hlt).elim
  · simp [le_antisymm hle ht]
  · rfl

private lemma hasDerivAt_ray (p v : ℝ × ℝ) (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p + (s - a) • v) v t := by
  simpa using (((hasDerivAt_id t).sub_const a).smul_const v).const_add p

private noncomputable def extendDerivModel (ψ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  derivWithin ψ (Icc 0 1) (projIcc (0 : ℝ) 1 zero_le_one t)

private lemma hasDerivAt_extendSquarePath {ψ : ℝ → ℝ × ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 1))
    (t : ℝ) : HasDerivAt (extendSquarePath ψ) (extendDerivModel ψ t) t := by
  have hd_w : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (derivWithin ψ (Icc 0 1) s) (Icc 0 1) s :=
    fun s hs ↦ (hψ.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  by_cases ht0 : t < 0
  · have hlin : HasDerivAt (fun s : ℝ ↦ ψ 0 + s • derivWithin ψ (Icc 0 1) 0)
        (derivWithin ψ (Icc 0 1) 0) t := by simpa using hasDerivAt_ray (ψ 0) _ 0 t
    have hm : extendDerivModel ψ t = derivWithin ψ (Icc 0 1) 0 := by
      simp [extendDerivModel, projIcc_of_le_left zero_le_one ht0.le]
    exact hm ▸ hlin.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht0)
      fun s hs ↦ extendSquarePath_eq_left_of_le ψ (le_of_lt hs))
  · by_cases ht1 : 1 < t
    · have hm : extendDerivModel ψ t = derivWithin ψ (Icc 0 1) 1 := by
        simp [extendDerivModel, projIcc_of_right_le zero_le_one ht1.le]
      exact hm ▸ (hasDerivAt_ray (ψ 1) _ 1 t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht1)
          fun s hs ↦ extendSquarePath_eq_right_of_le ψ (le_of_lt hs))
    · have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp ht0, not_lt.mp ht1⟩
      have hm : extendDerivModel ψ t = derivWithin ψ (Icc 0 1) t := by
        simp [extendDerivModel, projIcc_of_mem zero_le_one ht_icc]
      rw [hm]
      rcases eq_or_lt_of_le ht_icc.1 with rfl | ht_pos
      · have hl : HasDerivWithinAt (extendSquarePath ψ) (derivWithin ψ (Icc 0 1) 0) (Iic 0) 0 :=
          (by simpa using (hasDerivAt_ray (ψ 0) _ 0 0).hasDerivWithinAt :
            HasDerivWithinAt (fun s : ℝ ↦ ψ 0 + s • derivWithin ψ (Icc 0 1) 0) _ (Iic 0) 0).congr
            (fun s hs ↦ extendSquarePath_eq_left_of_le ψ hs) (by simp)
        have hr : HasDerivWithinAt (extendSquarePath ψ) (derivWithin ψ (Icc 0 1) 0) (Ici 0) 0 :=
          ((hd_w 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE zero_lt_one)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Icc_mem_nhdsGE zero_lt_one)
              fun s hs ↦ extendSquarePath_of_mem_Icc ψ hs) (by simp)
        simpa using hl.union hr
      · rcases eq_or_lt_of_le ht_icc.2 with rfl | ht_lt
        · have hl : HasDerivWithinAt (extendSquarePath ψ) (derivWithin ψ (Icc 0 1) 1) (Iic 1) 1 :=
            ((hd_w 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsLE zero_lt_one)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Icc_mem_nhdsLE zero_lt_one)
                fun s hs ↦ extendSquarePath_of_mem_Icc ψ hs) (by simp)
          have hr : HasDerivWithinAt (extendSquarePath ψ) (derivWithin ψ (Icc 0 1) 1) (Ici 1) 1 :=
            (hasDerivAt_ray (ψ 1) _ 1 1).hasDerivWithinAt.congr
              (fun s hs ↦ extendSquarePath_eq_right_of_le ψ hs) (by simp)
          simpa using hl.union hr
        · exact ((hd_w t ht_icc).hasDerivAt (Icc_mem_nhds ht_pos ht_lt)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Icc_mem_nhds ht_pos ht_lt)
              fun s hs ↦ extendSquarePath_of_mem_Icc ψ hs)

/-- If $\psi : \mathbb{R} \to \mathbb{R}^2$ is $C^1$ on $[0, 1]$, then its affine-tangent
extension `extendSquarePath ψ` is globally $C^1$ on $\mathbb{R}$. -/
theorem contDiff_extendSquarePath {ψ : ℝ → ℝ × ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 1)) :
    ContDiff ℝ 1 (extendSquarePath ψ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_extendSquarePath hψ t).differentiableAt, ?_⟩
  rw [show deriv (extendSquarePath ψ) = extendDerivModel ψ from
    funext fun t ↦ (hasDerivAt_extendSquarePath hψ t).deriv]
  exact (continuousOn_iff_continuous_domRestrict.mp
    (hψ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).comp continuous_projIcc

private lemma deriv_coord_extendSquarePath_aux {ψ : ℝ → ℝ × ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun s ↦ (extendSquarePath ψ s).1) t = derivWithin (fun s ↦ (ψ s).1) (Icc 0 1) t ∧
      deriv (fun s ↦ (extendSquarePath ψ s).2) t = derivWithin (fun s ↦ (ψ s).2) (Icc 0 1) t := by
  have hhas : HasDerivAt (extendSquarePath ψ) (derivWithin ψ (Icc 0 1) t) t := by
    simpa [extendDerivModel, projIcc_of_mem zero_le_one ht] using hasDerivAt_extendSquarePath hψ t
  have hdiff := (hψ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hhas).deriv.trans
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        hdiff).derivWithin hu).symm,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hhas).deriv.trans
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        hdiff).derivWithin hu).symm⟩

/-- On $[0, 1]$, the $x$-derivative of `extendSquarePath ψ` agrees with the restricted derivative
of $s \mapsto (\psi\,s)_1$ on $[0, 1]$. -/
theorem deriv_fst_extendSquarePath {ψ : ℝ → ℝ × ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun s ↦ (extendSquarePath ψ s).1) t = derivWithin (fun s ↦ (ψ s).1) (Icc 0 1) t :=
  (deriv_coord_extendSquarePath_aux hψ ht).1

/-- On $[0, 1]$, the $y$-derivative of `extendSquarePath ψ` agrees with the restricted derivative
of $s \mapsto (\psi\,s)_2$ on $[0, 1]$. -/
theorem deriv_snd_extendSquarePath {ψ : ℝ → ℝ × ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun s ↦ (extendSquarePath ψ s).2) t = derivWithin (fun s ↦ (ψ s).2) (Icc 0 1) t :=
  (deriv_coord_extendSquarePath_aux hψ ht).2

/-- Every $C^1([0, 1])$ monotone square path extends via `extendSquarePath` to an admissible
$C^1(\mathbb{R})$ square path. -/
theorem IsC1OnUnitIntervalSquarePath.isAdmissibleSquarePath_extendSquarePath {ψ : ℝ → ℝ × ℝ}
    (hψ : IsC1OnUnitIntervalSquarePath ψ) : IsAdmissibleSquarePath (extendSquarePath ψ) := by
  rw [isC1OnUnitIntervalSquarePath_iff] at hψ
  exact (isAdmissibleSquarePath_iff _).mpr ⟨contDiff_extendSquarePath hψ.1, by simp [hψ.2.1],
    by simp [hψ.2.2.1], hψ.2.2.2.1.congr fun t ht ↦ by simp [extendSquarePath_of_mem_Icc ψ ht],
    hψ.2.2.2.2.congr fun t ht ↦ by simp [extendSquarePath_of_mem_Icc ψ ht]⟩

/-- The variational constant $K_\rho$ coincides with the supremum over paths in
`IsC1OnUnitIntervalSquarePath`. -/
theorem variationalSquareLISConst_eq_sSup_c1On (ρ : ℝ × ℝ → ℝ) :
    variationalSquareLISConst ρ = sSup {v : ℝ | ∃ ψ : ℝ → ℝ × ℝ, IsC1OnUnitIntervalSquarePath ψ ∧
      v = 2 * ∫ t in (0 : ℝ)..1, Real.sqrt (ρ (ψ t) * derivWithin (fun s ↦ (ψ s).1) (Icc 0 1) t *
        derivWithin (fun s ↦ (ψ s).2) (Icc 0 1) t)} := by
  rw [variationalSquareLISConst_def]; congr 1; ext v; simp only [mem_ofPred]
  refine ⟨fun ⟨φ, hφ, hv⟩ ↦ ?_, fun ⟨ψ, hψ, hv⟩ ↦ ?_⟩
  · rw [isAdmissibleSquarePath_iff] at hφ
    refine ⟨φ, (isC1OnUnitIntervalSquarePath_iff φ).mpr
      ⟨hφ.1.contDiffOn, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2⟩, hv.trans (congrArg (2 * ·) ?_)⟩
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    rw [((hφ.1.fst.differentiable one_ne_zero) t).derivWithin hu,
      ((hφ.1.snd.differentiable one_ne_zero) t).derivWithin hu]
  · have hψc := ((isC1OnUnitIntervalSquarePath_iff ψ).mp hψ).1
    refine ⟨extendSquarePath ψ, hψ.isAdmissibleSquarePath_extendSquarePath,
      hv.trans (congrArg (2 * ·) (intervalIntegral.integral_congr fun t ht ↦ ?_))⟩
    rw [uIcc_of_le zero_le_one] at ht
    rw [extendSquarePath_of_mem_Icc ψ ht, deriv_fst_extendSquarePath hψc ht,
      deriv_snd_extendSquarePath hψc ht]
end C1Extension

section MonotoneAndLipschitzEquivalence

/-- An arbitrary (not necessarily continuous) coordinatewise non-decreasing path
$\gamma : \mathbb{R} \to \mathbb{R}^2$ from $\gamma(0) = (0, 0)$ to $\gamma(1) = (1, 1)$. -/
def IsMonotoneSquarePath (γ : ℝ → ℝ × ℝ) : Prop :=
  γ 0 = (0, 0) ∧ γ 1 = (1, 1) ∧
    MonotoneOn (fun t ↦ (γ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (γ t).2) (Icc 0 1)

lemma isMonotoneSquarePath_def (γ : ℝ → ℝ × ℝ) :
    IsMonotoneSquarePath γ ↔ γ 0 = (0, 0) ∧ γ 1 = (1, 1) ∧
      MonotoneOn (fun t ↦ (γ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (γ t).2) (Icc 0 1) := Iff.rfl

@[simp, grind =]
lemma isMonotoneSquarePath_iff (γ : ℝ → ℝ × ℝ) :
    IsMonotoneSquarePath γ ↔ γ 0 = (0, 0) ∧ γ 1 = (1, 1) ∧
      MonotoneOn (fun t ↦ (γ t).1) (Icc 0 1) ∧ MonotoneOn (fun t ↦ (γ t).2) (Icc 0 1) := Iff.rfl

lemma IsMonotoneSquarePath.mem_closedUnitSquare {γ : ℝ → ℝ × ℝ} (hγ : IsMonotoneSquarePath γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ closedUnitSquare := by
  rw [isMonotoneSquarePath_iff] at hγ
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  rw [ProbabilityTheory.mem_closedUnitSquare]
  exact ⟨⟨by simpa [hγ.1] using hγ.2.2.1 h0_mem ht ht.1,
      by simpa [hγ.2.1] using hγ.2.2.1 ht h1_mem ht.2⟩,
    ⟨by simpa [hγ.1] using hγ.2.2.2 h0_mem ht ht.1,
      by simpa [hγ.2.1] using hγ.2.2.2 ht h1_mem ht.2⟩⟩

lemma IsAdmissibleSquarePath.isMonotoneSquarePath {φ : ℝ → ℝ × ℝ}
    (hφ : IsAdmissibleSquarePath φ) : IsMonotoneSquarePath φ :=
  let h := (isAdmissibleSquarePath_iff φ).mp hφ; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A Lipschitz coordinatewise non-decreasing square path joining $(0, 0)$ to $(1, 1)$ on
$[0, 1]$. -/
def IsLipschitzSquarePath (γ : ℝ → ℝ × ℝ) : Prop :=
  IsMonotoneSquarePath γ ∧ ∃ K : NNReal, LipschitzOnWith K γ (Icc 0 1)

lemma isLipschitzSquarePath_def (γ : ℝ → ℝ × ℝ) :
    IsLipschitzSquarePath γ ↔
      IsMonotoneSquarePath γ ∧ ∃ K : NNReal, LipschitzOnWith K γ (Icc 0 1) := Iff.rfl

@[simp, grind =]
lemma isLipschitzSquarePath_iff (γ : ℝ → ℝ × ℝ) :
    IsLipschitzSquarePath γ ↔
      IsMonotoneSquarePath γ ∧ ∃ K : NNReal, LipschitzOnWith K γ (Icc 0 1) := Iff.rfl

lemma IsLipschitzSquarePath.isMonotoneSquarePath {γ : ℝ → ℝ × ℝ}
    (hγ : IsLipschitzSquarePath γ) : IsMonotoneSquarePath γ := hγ.1

lemma IsAdmissibleSquarePath.isLipschitzSquarePath {φ : ℝ → ℝ × ℝ}
    (hφ : IsAdmissibleSquarePath φ) : IsLipschitzSquarePath φ := by
  have hc1 : ContDiff ℝ 1 φ := (isAdmissibleSquarePath_iff φ |>.mp hφ).1
  obtain ⟨t₀, -, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp (hc1.continuous_fderiv one_ne_zero)).continuousOn
  exact ⟨hφ.isMonotoneSquarePath, ⟨‖fderiv ℝ φ t₀‖, norm_nonneg _⟩,
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun t _ ↦ (hc1.differentiable one_ne_zero) t) fun t ht ↦ NNReal.coe_le_coe.mp (ht₀_max ht)⟩

/-- The Deuschel–Zeitouni variational score
$I_\rho(\gamma) = 2 \int_0^1 \sqrt{\rho(\gamma(t))\,\gamma_1'(t)\,\gamma_2'(t)}\,dt$
evaluated on any monotone square path $\gamma$ using its almost everywhere defined derivatives. -/
noncomputable def monotonePathVariationalScore (ρ : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1,
    Real.sqrt (ρ (γ t) * deriv (fun s ↦ (γ s).1) t * deriv (fun s ↦ (γ s).2) t)

lemma monotonePathVariationalScore_def (ρ : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) :
    monotonePathVariationalScore ρ γ = 2 * ∫ t in (0 : ℝ)..1,
      Real.sqrt (ρ (γ t) * deriv (fun s ↦ (γ s).1) t * deriv (fun s ↦ (γ s).2) t) := rfl

private noncomputable def clampUnitInterval (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (projIcc (0 : ℝ) 1 zero_le_one t)

private lemma clampUnitInterval_eq_of_mem (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    clampUnitInterval f t = f t := by simp [clampUnitInterval, projIcc_of_mem zero_le_one ht]

private lemma clampUnitInterval_of_le_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) {t : ℝ} (ht : t ≤ 0) :
    clampUnitInterval f t = 0 := by simp [clampUnitInterval, projIcc_of_le_left zero_le_one ht, hf0]

private lemma clampUnitInterval_of_one_le {f : ℝ → ℝ} (hf1 : f 1 = 1) {t : ℝ} (ht : 1 ≤ t) :
    clampUnitInterval f t = 1 := by
  simp [clampUnitInterval, projIcc_of_right_le zero_le_one ht, hf1]

private lemma monotone_clampUnitInterval {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) :
    Monotone (clampUnitInterval f) :=
  fun _ _ h ↦ hf (projIcc (0 : ℝ) 1 zero_le_one _).property (projIcc
      (0 : ℝ) 1 zero_le_one _).property
    (Subtype.coe_le_coe.mpr (monotone_projIcc zero_le_one h))

private lemma clampUnitInterval_mem_Icc {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hf : MonotoneOn f (Icc 0 1)) (t : ℝ) : clampUnitInterval f t ∈ Icc (0 : ℝ) 1 := by
  have hp := (projIcc (0 : ℝ) 1 zero_le_one t).property
  exact ⟨by simpa [clampUnitInterval, hf0] using hf (left_mem_Icc.mpr zero_le_one) hp hp.1,
    by simpa [clampUnitInterval, hf1] using hf hp (right_mem_Icc.mpr zero_le_one) hp.2⟩

private lemma deriv_clampUnitInterval_eq_of_mem_Ioo (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (clampUnitInterval f) t = deriv f t :=
  EqOn.deriv (fun _ hs ↦ clampUnitInterval_eq_of_mem f (Ioo_subset_Icc_self hs)) isOpen_Ioo ht

private lemma intervalIntegrable_sqrt_monotone {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ)
    {M : ℝ} (hM : ∀ p ∈ closedUnitSquare, ρ p ≤ M) {γ : ℝ → ℝ × ℝ}
    (hγ : IsMonotoneSquarePath γ) :
    IntervalIntegrable
      (fun t ↦ Real.sqrt (ρ (γ t) * deriv (fun s ↦ (γ s).1) t * deriv (fun s ↦ (γ s).2) t))
      volume 0 1 ∧
    monotonePathVariationalScore ρ γ ≤ 2 * Real.sqrt M := by
  classical
  have hγ_mem := fun {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) ↦ hγ.mem_closedUnitSquare ht
  rw [isMonotoneSquarePath_iff] at hγ
  have hM0 : 0 ≤ M := (hρ.nonneg_on (by simp)).trans (hM (0, 0) (by simp))
  let γ₁ : ℝ → ℝ := fun s ↦ (γ s).1
  let γ₂ : ℝ → ℝ := fun s ↦ (γ s).2
  let e₁ := clampUnitInterval γ₁
  let e₂ := clampUnitInterval γ₂
  have hm₁ : Monotone e₁ := monotone_clampUnitInterval hγ.2.2.1
  have hm₂ : Monotone e₂ := monotone_clampUnitInterval hγ.2.2.2
  have hmem_sq : ∀ t : ℝ, (e₁ t, e₂ t) ∈ closedUnitSquare := fun t ↦ by
    rw [mem_closedUnitSquare]
    exact ⟨clampUnitInterval_mem_Icc (congrArg Prod.fst hγ.1) (congrArg Prod.fst hγ.2.1)
        hγ.2.2.1 t,
      clampUnitInterval_mem_Icc (congrArg Prod.snd hγ.1) (congrArg Prod.snd hγ.2.1) hγ.2.2.2 t⟩
  have hmeas_ρ : Measurable (fun t : ℝ ↦ ρ (e₁ t, e₂ t)) := by
    have hpc : Measurable (closedUnitSquare.piecewise ρ (fun _ ↦ 0)) :=
      hρ.continuousOn.measurable_piecewise continuous_zero.continuousOn
        measurableSet_closedUnitSquare
    have hcomp : Measurable (fun t : ℝ ↦ closedUnitSquare.piecewise ρ (fun _ ↦ 0) (e₁ t, e₂ t)) :=
      hpc.comp (hm₁.measurable.prodMk hm₂.measurable)
    have hfun_eq : (fun t : ℝ ↦ ρ (e₁ t, e₂ t)) =
        fun t : ℝ ↦ closedUnitSquare.piecewise ρ (fun _ ↦ 0) (e₁ t, e₂ t) := by
      funext t; simp [Set.piecewise, hmem_sq t]
    exact hfun_eq ▸ hcomp
  have hint_d₁ : IntervalIntegrable (deriv γ₁) volume 0 1 :=
    (by simpa [uIcc_of_le zero_le_one] using hγ.2.2.1 :
      MonotoneOn γ₁ (uIcc 0 1)).intervalIntegrable_deriv
  have hint_d₂ : IntervalIntegrable (deriv γ₂) volume 0 1 :=
    (by simpa [uIcc_of_le zero_le_one] using hγ.2.2.2 :
      MonotoneOn γ₂ (uIcc 0 1)).intervalIntegrable_deriv
  have hmeas_lhs : AEStronglyMeasurable
      (fun t ↦ Real.sqrt (ρ (γ t) * deriv γ₁ t * deriv γ₂ t))
      (volume.restrict (uIoc 0 1)) := by
    have hae_prod : AEMeasurable
        (fun t ↦ ρ (e₁ t, e₂ t) * deriv γ₁ t * deriv γ₂ t)
        (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact (hmeas_ρ.aemeasurable.mul hint_d₁.1.aestronglyMeasurable.aemeasurable).mul
        hint_d₂.1.aestronglyMeasurable.aemeasurable
    have hmeas_ext : AEStronglyMeasurable
        (fun t ↦ Real.sqrt (ρ (e₁ t, e₂ t) * deriv γ₁ t * deriv γ₂ t))
        (volume.restrict (uIoc 0 1)) :=
      (Real.continuous_sqrt.measurable.comp_aemeasurable hae_prod).aestronglyMeasurable
    refine hmeas_ext.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    simp [e₁, e₂, clampUnitInterval_eq_of_mem _ (Ioc_subset_Icc_self ht), γ₁, γ₂]
  have hbound : ∀ᵐ t ∂(volume.restrict (uIoc 0 1)),
      ‖Real.sqrt (ρ (γ t) * deriv γ₁ t * deriv γ₂ t)‖ ≤
        Real.sqrt M / 2 * (deriv γ₁ t + deriv γ₂ t) := by
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
      ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hp₁ : 0 ≤ deriv γ₁ t := by
      rw [← derivWithin_of_mem_nhds hnhds]; exact hγ.2.2.1.derivWithin_nonneg
    have hp₂ : 0 ≤ deriv γ₂ t := by
      rw [← derivWithin_of_mem_nhds hnhds]; exact hγ.2.2.2.derivWithin_nonneg
    have hamgm : 2 * Real.sqrt (deriv γ₁ t * deriv γ₂ t) ≤ deriv γ₁ t + deriv γ₂ t := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hp₁ hp₂)]
      nlinarith [sq_nonneg (deriv γ₁ t - deriv γ₂ t)]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (ρ (γ t) * deriv γ₁ t * deriv γ₂ t)
        ≤ Real.sqrt (M * (deriv γ₁ t * deriv γ₂ t)) := Real.sqrt_le_sqrt (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM _ (hγ_mem (Ioo_subset_Icc_self ht)))
            (mul_nonneg hp₁ hp₂))
      _ = Real.sqrt M * Real.sqrt (deriv γ₁ t * deriv γ₂ t) := Real.sqrt_mul hM0 _
      _ ≤ Real.sqrt M / 2 * (deriv γ₁ t + deriv γ₂ t) := by
          linarith [mul_le_mul_of_nonneg_left hamgm (Real.sqrt_nonneg M)]
  have hint_rhs : IntervalIntegrable (fun t ↦ Real.sqrt M / 2 * (deriv γ₁ t + deriv γ₂ t))
      volume 0 1 := (hint_d₁.add hint_d₂).const_mul _
  have hint_lhs : IntervalIntegrable
      (fun t ↦ Real.sqrt (ρ (γ t) * deriv γ₁ t * deriv γ₂ t)) volume 0 1 := by
    rw [intervalIntegrable_iff] at hint_rhs ⊢
    exact hint_rhs.mono' hmeas_lhs hbound
  refine ⟨hint_lhs, ?_⟩
  have hle_int : ∫ t in (0 : ℝ)..1, Real.sqrt (ρ (γ t) * deriv γ₁ t * deriv γ₂ t) ≤
      ∫ t in (0 : ℝ)..1, Real.sqrt M / 2 * (deriv γ₁ t + deriv γ₂ t) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lhs hint_rhs ?_
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
      ae_restrict_iff' measurableSet_Ioo] at hbound
    exact hbound.mono fun t h ht ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).symm ▸ h ht
  have hd_le : ∀ (f : ℝ → ℝ), f 0 = 0 → f 1 = 1 → MonotoneOn f (Icc 0 1) →
      ∫ t in (0 : ℝ)..1, deriv f t ≤ 1 := fun f hf0 hf1 hmf ↦ by
    have hm_int := (by simpa [uIcc_of_le zero_le_one] using hmf :
      MonotoneOn f (uIcc 0 1)).intervalIntegral_deriv_mem_uIcc
    have hdiff_eq : f 1 - f 0 = 1 := by simp [hf0, hf1]
    rw [hdiff_eq, uIcc_of_le zero_le_one] at hm_int
    exact hm_int.2
  have hd₁_le := hd_le γ₁ (congrArg Prod.fst hγ.1) (congrArg Prod.fst hγ.2.1) hγ.2.2.1
  have hd₂_le := hd_le γ₂ (congrArg Prod.snd hγ.1) (congrArg Prod.snd hγ.2.1) hγ.2.2.2
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_d₁ hint_d₂] at hle_int
  rw [monotonePathVariationalScore_def]
  nlinarith [Real.sqrt_nonneg M]

private noncomputable def steklovAvg (f : ℝ → ℝ) (h t : ℝ) : ℝ := h⁻¹ * ∫ s in t..(t + h), f s

private noncomputable def doubleSteklovAvg (f : ℝ → ℝ) (h t : ℝ) : ℝ :=
  steklovAvg (steklovAvg f h) h t

private lemma steklovAvg_eq_integral_zero_h (f : ℝ → ℝ) (h t : ℝ) :
    steklovAvg f h t = h⁻¹ * ∫ u in (0 : ℝ)..h, f (t + u) := by
  rw [steklovAvg, intervalIntegral.integral_comp_add_left, add_zero]

private lemma monotone_steklovAvg {f : ℝ → ℝ} (hf : Monotone f) {h : ℝ} (hh : 0 < h) :
    Monotone (steklovAvg f h) := fun t₁ t₂ hle ↦ by
  rw [steklovAvg_eq_integral_zero_h, steklovAvg_eq_integral_zero_h]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hh.le
    (((hf.comp (monotone_id.const_add t₁)).monotoneOn _).intervalIntegrable)
    (((hf.comp (monotone_id.const_add t₂)).monotoneOn _).intervalIntegrable)
    fun u _ ↦ hf (by linarith)) (inv_nonneg.mpr hh.le)

private lemma steklovAvg_mem_Icc {f : ℝ → ℝ} (hf : Monotone f) (hmem : ∀ s, f s ∈ Icc (0 : ℝ) 1)
    {h : ℝ} (hh : 0 < h) (t : ℝ) : steklovAvg f h t ∈ Icc (0 : ℝ) 1 := by
  have hint : IntervalIntegrable f volume t (t + h) := (hf.monotoneOn _).intervalIntegrable
  have h0 : 0 ≤ ∫ s in t..(t + h), f s := by
    simpa using intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
      fun s _ ↦ (hmem s).1
  have h1 : ∫ s in t..(t + h), f s ≤ h := by
    simpa using intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
      fun s _ ↦ (hmem s).2
  exact ⟨mul_nonneg (inv_nonneg.mpr hh.le) h0,
    (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)).trans_eq (inv_mul_cancel₀ hh.ne')⟩

private lemma steklovAvg_eq_zero_of_le {f : ℝ → ℝ} {a h t : ℝ} (hh : 0 < h)
    (hf0 : ∀ s ≤ a, f s = 0) (ht : t ≤ a - h) : steklovAvg f h t = 0 := by
  have hint : ∫ s in t..(t + h), f s = ∫ _ in t..(t + h), (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by linarith)] at hs; exact hf0 s (by linarith [hs.2])
  rw [steklovAvg, hint, intervalIntegral.integral_zero, mul_zero]

private lemma steklovAvg_eq_one_of_le {f : ℝ → ℝ} {b h t : ℝ} (hh : 0 < h)
    (hf1 : ∀ s ≥ b, f s = 1) (ht : b ≤ t) : steklovAvg f h t = 1 := by
  have hint : ∫ s in t..(t + h), f s = ∫ _ in t..(t + h), (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by linarith)] at hs; exact hf1 s (by linarith [hs.1])
  rw [steklovAvg, hint, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_one,
    inv_mul_cancel₀ hh.ne']

private lemma continuous_steklovAvg {f : ℝ → ℝ} (hf : Monotone f)
    (hmem : ∀ s, f s ∈ Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 < h) : Continuous (steklovAvg f h) := by
  have hF_mono := monotone_steklovAvg hf hh
  have hbound : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      steklovAvg f h t₂ - steklovAvg f h t₁ ≤ h⁻¹ * (t₂ - t₁) := fun t₁ t₂ hle ↦ by
    have hi₁ : IntervalIntegrable f volume t₁ (t₁ + h) := (hf.monotoneOn _).intervalIntegrable
    have hi₂ : IntervalIntegrable f volume (t₁ + h) (t₂ + h) := (hf.monotoneOn _).intervalIntegrable
    have hi₃ : IntervalIntegrable f volume t₁ t₂ := (hf.monotoneOn _).intervalIntegrable
    have hi₄ : IntervalIntegrable f volume t₂ (t₂ + h) := (hf.monotoneOn _).intervalIntegrable
    have hsplit : (∫ s in t₁..(t₁ + h), f s) + (∫ s in (t₁ + h)..(t₂ + h), f s) =
        (∫ s in t₁..t₂, f s) + (∫ s in t₂..(t₂ + h), f s) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
        intervalIntegral.integral_add_adjacent_intervals hi₃ hi₄]
    have hle1 : ∫ s in (t₁ + h)..(t₂ + h), f s ≤ t₂ - t₁ := by
      simpa [sub_eq_add_neg, add_assoc] using intervalIntegral.integral_mono_on (by linarith) hi₂
        intervalIntegrable_const fun s _ ↦ (hmem s).2
    have hge0 : 0 ≤ ∫ s in t₁..t₂, f s := by
      simpa using intervalIntegral.integral_mono_on hle intervalIntegrable_const hi₃
        fun s _ ↦ (hmem s).1
    rw [steklovAvg, steklovAvg, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hh.le)
  refine ((lipschitzWith_iff_dist_le_mul (K := ⟨h⁻¹, inv_nonneg.mpr hh.le⟩)).mpr
    fun t₁ t₂ ↦ ?_).continuous
  rcases le_total t₁ t₂ with hle | hle
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hF_mono hle)),
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]; exact hbound t₁ t₂ hle
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hF_mono hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]; exact hbound t₂ t₁ hle

private lemma hasDerivAt_doubleSteklovAvg {f : ℝ → ℝ} (hf : Monotone f)
    (hmem : ∀ s, f s ∈ Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasDerivAt (doubleSteklovAvg f h) (h⁻¹ * (steklovAvg f h (t + h) - steklovAvg f h t)) t := by
  let F := steklovAvg f h
  have hF_cont : Continuous F := continuous_steklovAvg hf hmem hh
  have h₁ : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..(u + h), F s) (F (t + h)) t := by
    simpa [Function.comp_def] using (hF_cont.integral_hasStrictDerivAt 0 (t + h)).hasDerivAt.comp t
      ((hasDerivAt_id t).add_const h)
  refine ((h₁.sub (hF_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul
    h⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [intervalIntegral.integral_interval_sub_left
    (hF_cont.intervalIntegrable 0 (u + h)) (hF_cont.intervalIntegrable 0 u)]; rfl

private lemma contDiff_doubleSteklovAvg {f : ℝ → ℝ} (hf : Monotone f)
    (hmem : ∀ s, f s ∈ Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ 1 (doubleSteklovAvg f h) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_doubleSteklovAvg hf hmem hh t).differentiableAt, ?_⟩
  have hF_cont : Continuous (steklovAvg f h) := continuous_steklovAvg hf hmem hh
  rw [show deriv (doubleSteklovAvg f h) = fun t ↦ h⁻¹ * (steklovAvg f h (t + h) - steklovAvg f h t)
    from funext fun t ↦ (hasDerivAt_doubleSteklovAvg hf hmem hh t).deriv]
  exact continuous_const.mul ((hF_cont.comp (continuous_id.add continuous_const)).sub hF_cont)

private lemma deriv_doubleSteklovAvg_eq_integral {f : ℝ → ℝ} (hf : Monotone f)
    (hmem : ∀ s, f s ∈ Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    deriv (doubleSteklovAvg f h) t =
      h⁻¹ * (h⁻¹ * ∫ u in (0 : ℝ)..h, (f (t + h + u) - f (t + u))) := by
  rw [(hasDerivAt_doubleSteklovAvg hf hmem hh t).deriv,
    steklovAvg_eq_integral_zero_h, steklovAvg_eq_integral_zero_h, ← mul_sub]
  exact congrArg (fun x ↦ h⁻¹ * (h⁻¹ * x)) (intervalIntegral.integral_sub
    (f := fun u ↦ f (t + h + u)) (g := fun u ↦ f (t + u))
    ((hf.comp (monotone_id.const_add (t + h))).monotoneOn _ |>.intervalIntegrable)
    ((hf.comp (monotone_id.const_add t)).monotoneOn _ |>.intervalIntegrable)).symm

private lemma avg_sub_const_abs_le {g : ℝ → ℝ} {a h c C : ℝ} (hh : 0 < h)
    (hg : IntervalIntegrable g volume a (a + h)) (hb : ∀ s ∈ Ioc a (a + h), |g s - c| ≤ C) :
    |h⁻¹ * (∫ s in a..(a + h), g s) - c| ≤ C := by
  have hsub : h⁻¹ * (∫ s in a..(a + h), g s) - c = h⁻¹ * ∫ s in a..(a + h), (g s - c) := by
    rw [intervalIntegral.integral_sub (f := g) (g := fun _ ↦ c) hg intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hh.ne', one_mul]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + h) (C := C)
    (f := fun s ↦ g s - c) fun s hs ↦ by
      rw [uIoc_of_le (by linarith)] at hs; simpa [Real.norm_eq_abs] using hb s hs
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh] at hle
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hh)]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)).trans_eq (by field_simp [hh.ne'])

private lemma tendsto_doubleSteklovAvg_of_hasDerivAt {f : ℝ → ℝ} (hf : Monotone f)
    (hmem : ∀ s, f s ∈ Icc (0 : ℝ) 1) {t g : ℝ} (hderiv : HasDerivAt f g t) :
    Tendsto (fun n : ℕ ↦ doubleSteklovAvg f (n + 1 : ℝ)⁻¹ t) atTop (𝓝 (f t)) ∧
      Tendsto (fun n : ℕ ↦ deriv (doubleSteklovAvg f (n + 1 : ℝ)⁻¹) t) atTop (𝓝 g) := by
  have h_eps : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      |doubleSteklovAvg f h t - f t| < ε ∧ |deriv (doubleSteklovAvg f h) t - g| < ε := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, hcont_bound⟩ := Metric.continuousAt_iff.mp hderiv.continuousAt (ε / 2)
      (by positivity)
    have hlo : (fun y ↦ f y - f t - (y - t) * g) =o[𝓝 t] (fun y ↦ y - t) := by
      simpa [smul_eq_mul] using hasDerivAt_iff_isLittleO.mp hderiv
    obtain ⟨δ₂, hδ₂, hderiv_bound⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hlo) (show (0 : ℝ) < ε / 6 by positivity))
    refine ⟨min δ₁ δ₂ / 2, by positivity, fun h hh ↦ ?_⟩
    have hh_pos : 0 < h := hh.1
    have h2_1 : 2 * h < δ₁ := lt_of_lt_of_le (by linarith [hh.2]) (min_le_left _ _)
    have h2_2 : 2 * h < δ₂ := lt_of_lt_of_le (by linarith [hh.2]) (min_le_right _ _)
    have hF_cont : Continuous (steklovAvg f h) := continuous_steklovAvg hf hmem hh_pos
    refine ⟨?_, ?_⟩
    · have hF_close : ∀ s ∈ Icc t (t + h), |steklovAvg f h s - f t| ≤ ε / 2 := fun s hs ↦ by
        have hg_le : |h⁻¹ * (∫ u in (0 : ℝ)..(0 + h), f (s + u)) - f t| ≤ ε / 2 := by
          refine avg_sub_const_abs_le (a := 0) (g := fun u ↦ f (s + u)) hh_pos
            (by simpa [Function.comp_def] using
              ((hf.comp (monotone_id.const_add s)).monotoneOn (uIcc 0 h)).intervalIntegrable)
            fun u hu ↦ ?_
          rw [zero_add] at hu
          have hdist : dist (s + u) t < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1, hu.1])]; linarith [hs.2, hu.2]
          simpa [Real.dist_eq] using (hcont_bound hdist).le
        simpa [steklovAvg_eq_integral_zero_h] using hg_le
      exact (avg_sub_const_abs_le (a := t) hh_pos (hF_cont.intervalIntegrable t (t + h))
        fun s hs ↦ hF_close s (Ioc_subset_Icc_self hs)).trans_lt (half_lt_self hε)
    · have havg_le : |h⁻¹ * (∫ u in (0 : ℝ)..(0 + h), (f (t + h + u) - f (t + u))) - g * h| ≤
          ε / 2 * h := by
        refine avg_sub_const_abs_le (a := 0) (g := fun u ↦ f (t + h + u) - f (t + u)) hh_pos
          (by simpa [Function.comp_def] using
            (((hf.comp (monotone_id.const_add (t + h))).monotoneOn
              (uIcc 0 h)).intervalIntegrable.sub
              ((hf.comp (monotone_id.const_add t)).monotoneOn (uIcc 0 h)).intervalIntegrable))
          fun u hu ↦ ?_
        rw [zero_add] at hu
        have hd₁ : dist (t + u) t < δ₂ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu.1.le]; linarith [hu.2]
        have hd₂ : dist (t + h + u) t < δ₂ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
        have hb₁ := hderiv_bound hd₁; have hb₂ := hderiv_bound hd₂
        simp only [Real.norm_eq_abs, add_sub_cancel_left, show t + h + u - t = h + u by ring,
          abs_of_nonneg hu.1.le, abs_of_nonneg (by linarith [hu.1] : 0 ≤ h + u)] at hb₁ hb₂
        have htri : |f (t + h + u) - f (t + u) - g * h| ≤
            |f (t + h + u) - f t - (h + u) * g| + |f (t + u) - f t - u * g| := by
          rw [show f (t + h + u) - f (t + u) - g * h =
            (f (t + h + u) - f t - (h + u) * g) - (f (t + u) - f t - u * g) by ring]
          exact abs_sub _ _
        exact (htri.trans (add_le_add hb₂ hb₁)).trans (by nlinarith [hu.2, hε])
      rw [zero_add] at havg_le
      have hD_eq : deriv (doubleSteklovAvg f h) t - g =
          h⁻¹ * (h⁻¹ * (∫ u in (0 : ℝ)..h, (f (t + h + u) - f (t + u))) - g * h) := by
        rw [deriv_doubleSteklovAvg_eq_integral hf hmem hh_pos t, mul_sub]; field_simp [hh_pos.ne']
      rw [hD_eq, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
      exact ((mul_le_mul_of_nonneg_left havg_le (inv_nonneg.mpr hh_pos.le)).trans_eq
        (by field_simp [hh_pos.ne'])).trans_lt (half_lt_self hε)
  have htend_seq : ∀ {F : ℝ → ℝ} {L : ℝ},
      (∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, |F h - L| < ε) →
      Tendsto (fun n : ℕ ↦ F (n + 1 : ℝ)⁻¹) atTop (𝓝 L) := fun hF ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hF ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [Real.dist_eq] using hbound (n + 1 : ℝ)⁻¹ ⟨by positivity,
      ((inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_eq
        (one_div _).symm).trans_lt hN⟩
  exact ⟨htend_seq fun ε hε ↦ let ⟨δ, hδ, hb⟩ := h_eps ε hε; ⟨δ, hδ, fun h hh ↦ (hb h hh).1⟩,
    htend_seq fun ε hε ↦ let ⟨δ, hδ, hb⟩ := h_eps ε hε; ⟨δ, hδ, fun h hh ↦ (hb h hh).2⟩⟩

private lemma doubleSteklovAvg_score_le_variationalSquareLISConst {ρ : ℝ × ℝ → ℝ}
    (hbdd : BddAbove {v : ℝ | ∃ φ : ℝ → ℝ × ℝ, IsAdmissibleSquarePath φ ∧
      v = 2 * ∫ t in (0 : ℝ)..1,
        Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)})
    {e₁ e₂ : ℝ → ℝ} {h : ℝ} (hm₁ : Monotone e₁) (hm₂ : Monotone e₂)
    (hmem₁ : ∀ s, e₁ s ∈ Icc (0 : ℝ) 1) (hmem₂ : ∀ s, e₂ s ∈ Icc (0 : ℝ) 1)
    (he₁_0 : ∀ r ≤ 0, e₁ r = 0) (he₂_0 : ∀ r ≤ 0, e₂ r = 0)
    (he₁_1 : ∀ r ≥ 1, e₁ r = 1) (he₂_1 : ∀ r ≥ 1, e₂ r = 1)
    (hcontF : Continuous fun t ↦ Real.sqrt (ρ (doubleSteklovAvg e₁ h t, doubleSteklovAvg e₂ h t) *
      deriv (doubleSteklovAvg e₁ h) t * deriv (doubleSteklovAvg e₂ h) t)) (hh : 0 < h) :
    2 * ∫ t in (0 : ℝ)..1, Real.sqrt (ρ (doubleSteklovAvg e₁ h t, doubleSteklovAvg e₂ h t) *
      deriv (doubleSteklovAvg e₁ h) t * deriv (doubleSteklovAvg e₂ h) t) ≤
      variationalSquareLISConst ρ := by
  let g₁ := doubleSteklovAvg e₁ h; let g₂ := doubleSteklovAvg e₂ h
  let F : ℝ → ℝ := fun t ↦ Real.sqrt (ρ (g₁ t, g₂ t) * deriv g₁ t * deriv g₂ t)
  let c : ℝ := 1 + 2 * h; have hc_pos : 0 < c := by positivity
  let a : ℝ := -2 * h; let φ : ℝ → ℝ × ℝ := fun u ↦ (g₁ (a + c * u), g₂ (a + c * u))
  have hc₁ : ContDiff ℝ 1 g₁ := contDiff_doubleSteklovAvg hm₁ hmem₁ hh
  have hc₂ : ContDiff ℝ 1 g₂ := contDiff_doubleSteklovAvg hm₂ hmem₂ hh
  have hmg₁ : Monotone g₁ := monotone_steklovAvg (monotone_steklovAvg hm₁ hh) hh
  have hmg₂ : Monotone g₂ := monotone_steklovAvg (monotone_steklovAvg hm₂ hh) hh
  have hg₀ : ∀ {e : ℝ → ℝ}, (∀ r ≤ 0, e r = 0) → doubleSteklovAvg e h a = 0 := fun he ↦
    steklovAvg_eq_zero_of_le (a := -h) hh
      (fun s hs ↦ steklovAvg_eq_zero_of_le (a := 0) hh he (by linarith)) (by linarith)
  have hg₁ : ∀ {e : ℝ → ℝ}, (∀ r ≥ 1, e r = 1) → doubleSteklovAvg e h 1 = 1 := fun he ↦
    steklovAvg_eq_one_of_le (b := 1) hh
      (fun s hs ↦ steklovAvg_eq_one_of_le (b := 1) hh he hs) le_rfl
  have hlin_cd : ContDiff ℝ 1 (fun u : ℝ ↦ a + c * u) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (((hasDerivAt_id u).const_mul c).const_add a).differentiableAt, ?_⟩
    rw [show deriv (fun u : ℝ ↦ a + c * u) = fun _ ↦ c from funext fun u ↦
      (((hasDerivAt_id u).const_mul c).const_add a).deriv.trans (mul_one c)]
    exact continuous_const
  have hφ_adm : IsAdmissibleSquarePath φ := by
    rw [isAdmissibleSquarePath_iff]
    refine ⟨(hc₁.comp hlin_cd).prodMk (hc₂.comp hlin_cd),
      by simp [φ, g₁, g₂, hg₀ he₁_0, hg₀ he₂_0], ?_,
      fun _ _ _ _ hu ↦ hmg₁ (by nlinarith), fun _ _ _ _ hu ↦ hmg₂ (by nlinarith)⟩
    have hac : a + c = 1 := by simp [a, c]
    simp [φ, hac, g₁, g₂, hg₁ he₁_1, hg₁ he₂_1]
  have hd_comp : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g →
      ∀ u : ℝ, deriv (fun s ↦ g (a + c * s)) u = c * deriv g (a + c * u) := fun hcg u ↦ by
    simpa [Function.comp_def, mul_comm] using
      (((hcg.differentiable one_ne_zero) (a + c * u)).hasDerivAt.comp u
        ((hasDerivAt_id u).const_mul c |>.const_add a)).deriv
  have hscore_eq : (2 * ∫ u in (0 : ℝ)..1,
      Real.sqrt (ρ (φ u) * deriv (fun s ↦ (φ s).1) u * deriv (fun s ↦ (φ s).2) u)) =
      2 * ∫ t in a..1, F t := by
    have hsub_int : ∫ u in (0 : ℝ)..1,
        Real.sqrt (ρ (φ u) * deriv (fun s ↦ (φ s).1) u * deriv (fun s ↦ (φ s).2) u) =
        c * ∫ u in (0 : ℝ)..1, F (c * u + a) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show (fun s ↦ (φ s).1) = fun s ↦ g₁ (a + c * s) from rfl,
        show (fun s ↦ (φ s).2) = fun s ↦ g₂ (a + c * s) from rfl, hd_comp hc₁ u, hd_comp hc₂ u]
      have hcomm : a + c * u = c * u + a := add_comm a (c * u)
      have hsq : ρ (g₁ (c * u + a), g₂ (c * u + a)) * (c * deriv g₁ (c * u + a)) *
          (c * deriv g₂ (c * u + a)) = c ^ 2 * (ρ (g₁ (c * u + a), g₂ (c * u + a)) *
            deriv g₁ (c * u + a) * deriv g₂ (c * u + a)) := by ring
      simp only [φ, hcomm]; rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
    rw [hsub_int, ← smul_eq_mul (a := c), intervalIntegral.smul_integral_comp_mul_add]; simp [a, c]
  have hint_a0 : IntervalIntegrable F volume a 0 := hcontF.intervalIntegrable a 0
  have hint_01 : IntervalIntegrable F volume 0 1 := hcontF.intervalIntegrable 0 1
  have hnonneg : 0 ≤ ∫ t in a..0, F t :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.sqrt_nonneg _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a0 hint_01
  have hle_sup : (2 * ∫ u in (0 : ℝ)..1,
      Real.sqrt (ρ (φ u) * deriv (fun s ↦ (φ s).1) u * deriv (fun s ↦ (φ s).2) u)) ≤
      variationalSquareLISConst ρ :=
    variationalSquareLISConst_def ρ ▸ le_csSup hbdd ⟨φ, hφ_adm, rfl⟩
  linarith

/-- For every $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$ and every arbitrary
monotone square path $\gamma \in \mathcal{M}$, the variational score
`monotonePathVariationalScore ρ γ` is bounded above by `variationalSquareLISConst ρ`. -/
theorem IsCb1PosSquareDensity.monotonePathVariationalScore_le
    {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) {γ : ℝ → ℝ × ℝ}
    (hγ : IsMonotoneSquarePath γ) :
    monotonePathVariationalScore ρ γ ≤ variationalSquareLISConst ρ := by
  obtain ⟨M, -, hM⟩ := hρ.exists_abs_le
  have hM' : ∀ p ∈ closedUnitSquare, ρ p ≤ M := fun p hp ↦ (le_abs_self _).trans (hM p hp)
  have hbdd : BddAbove {v : ℝ | ∃ φ : ℝ → ℝ × ℝ, IsAdmissibleSquarePath φ ∧
      v = 2 * ∫ t in (0 : ℝ)..1,
        Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)} :=
    ⟨2 * Real.sqrt M, fun _ ⟨φ, hφ, hv⟩ ↦
      hv ▸ (intervalIntegrable_sqrt_monotone hρ hM' hφ.isMonotoneSquarePath).2⟩
  have hint_γ := (intervalIntegrable_sqrt_monotone hρ hM' hγ).1
  have hγ_mem := fun {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) ↦ hγ.mem_closedUnitSquare ht
  rw [isMonotoneSquarePath_iff] at hγ
  let e₁ := clampUnitInterval (fun s ↦ (γ s).1); let e₂ := clampUnitInterval (fun s ↦ (γ s).2)
  have hm₁ : Monotone e₁ := monotone_clampUnitInterval hγ.2.2.1
  have hm₂ : Monotone e₂ := monotone_clampUnitInterval hγ.2.2.2
  have hmem₁ := clampUnitInterval_mem_Icc (congrArg Prod.fst hγ.1) (congrArg Prod.fst hγ.2.1)
    hγ.2.2.1
  have hmem₂ := clampUnitInterval_mem_Icc (congrArg Prod.snd hγ.1) (congrArg Prod.snd hγ.2.1)
    hγ.2.2.2
  let G₁ : ℕ → ℝ → ℝ := fun n t ↦ doubleSteklovAvg e₁ (n + 1 : ℝ)⁻¹ t
  let G₂ : ℕ → ℝ → ℝ := fun n t ↦ doubleSteklovAvg e₂ (n + 1 : ℝ)⁻¹ t
  let F : ℕ → ℝ → ℝ := fun n t ↦ Real.sqrt (ρ (G₁ n t, G₂ n t) * deriv (G₁ n) t * deriv (G₂ n) t)
  have hmem_sq_n : ∀ n t, (G₁ n t, G₂ n t) ∈ closedUnitSquare := fun n t ↦ by
    have hh : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    exact mem_closedUnitSquare.mpr ⟨steklovAvg_mem_Icc (monotone_steklovAvg hm₁ hh)
        (fun s ↦ steklovAvg_mem_Icc hm₁ hmem₁ hh s) hh t,
      steklovAvg_mem_Icc (monotone_steklovAvg hm₂ hh)
        (fun s ↦ steklovAvg_mem_Icc hm₂ hmem₂ hh s) hh t⟩
  have hF_cont : ∀ n, Continuous (F n) := fun n ↦ by
    have hh : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hc₁ := contDiff_doubleSteklovAvg hm₁ hmem₁ hh
    have hc₂ := contDiff_doubleSteklovAvg hm₂ hmem₂ hh
    exact Real.continuous_sqrt.comp (((hρ.continuousOn.comp_continuous
      (hc₁.continuous.prodMk hc₂.continuous) (hmem_sq_n n)).mul
      hc₁.continuous_deriv_one).mul hc₂.continuous_deriv_one)
  have hF_bound : ∀ n : ℕ, 2 * ∫ t in (0 : ℝ)..1, F n t ≤ variationalSquareLISConst ρ := fun n ↦
    doubleSteklovAvg_score_le_variationalSquareLISConst hbdd hm₁ hm₂ hmem₁ hmem₂
      (fun _ hr ↦ clampUnitInterval_of_le_zero (congrArg Prod.fst hγ.1) hr)
      (fun _ hr ↦ clampUnitInterval_of_le_zero (congrArg Prod.snd hγ.1) hr)
      (fun _ hr ↦ clampUnitInterval_of_one_le (congrArg Prod.fst hγ.2.1) hr)
      (fun _ hr ↦ clampUnitInterval_of_one_le (congrArg Prod.snd hγ.2.1) hr)
      (hF_cont n) (by positivity)
  have hconv : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (F n t)) atTop (𝓝 (ENNReal.ofReal
        (Real.sqrt (ρ (γ t) * deriv (fun s ↦ (γ s).1) t * deriv (fun s ↦ (γ s).2) t)))) := by
    rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hm₁.ae_hasDerivAt, hm₂.ae_hasDerivAt] with t hde₁ hde₂ ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have h1 := tendsto_doubleSteklovAvg_of_hasDerivAt hm₁ hmem₁ hde₁
    have h2 := tendsto_doubleSteklovAvg_of_hasDerivAt hm₂ hmem₂ hde₂
    have he₁_t : e₁ t = (γ t).1 := clampUnitInterval_eq_of_mem _ ht_icc
    have he₂_t : e₂ t = (γ t).2 := clampUnitInterval_eq_of_mem _ ht_icc
    have hde₁_t := hde₁.deriv.symm.trans (deriv_clampUnitInterval_eq_of_mem_Ioo _ ht)
    have hde₂_t := hde₂.deriv.symm.trans (deriv_clampUnitInterval_eq_of_mem_Ioo _ ht)
    have hG_tend : Tendsto (fun n : ℕ ↦ (G₁ n t, G₂ n t)) atTop (𝓝 (γ t)) := by
      rw [show γ t = ((γ t).1, (γ t).2) from (Prod.eta (γ t)).symm]
      exact (he₁_t ▸ h1.1).prodMk_nhds (he₂_t ▸ h2.1)
    have hρ_tend : Tendsto (fun n : ℕ ↦ ρ (G₁ n t, G₂ n t)) atTop (𝓝 (ρ (γ t))) :=
      (hρ.continuousOn.continuousWithinAt (hγ_mem ht_icc)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hG_tend
          (Filter.Eventually.of_forall fun n ↦ hmem_sq_n n t))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((hρ_tend.mul (hde₁_t ▸ h1.2)).mul (hde₂_t ▸ h2.2)))
  have hfatou : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal
      (Real.sqrt (ρ (γ t) * deriv (fun s ↦ (γ s).1) t * deriv (fun s ↦ (γ s).2) t)) ≤
      ENNReal.ofReal (variationalSquareLISConst ρ / 2) := by
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal
          (Real.sqrt (ρ (γ t) * deriv (fun s ↦ (γ s).1) t * deriv (fun s ↦ (γ s).2) t))
        = ∫⁻ t in Ioc (0 : ℝ) 1, liminf (fun n : ℕ ↦ ENNReal.ofReal (F n t)) atTop :=
          lintegral_congr_ae (hconv.mono fun _ ht ↦ ht.liminf_eq.symm)
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (F n t)) atTop :=
          lintegral_liminf_le fun n ↦ ENNReal.continuous_ofReal.measurable.comp
            (hF_cont n).measurable
      _ ≤ ENNReal.ofReal (variationalSquareLISConst ρ / 2) := by
          refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
              zero_le_one).mp ((hF_cont n).intervalIntegrable 0 1))
              (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
            ← intervalIntegral.integral_of_le zero_le_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [hF_bound n])
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_γ)
    (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
    ← intervalIntegral.integral_of_le zero_le_one,
    ENNReal.ofReal_le_ofReal_iff (div_nonneg hρ.variationalSquareLISConst_pos.le zero_le_two)]
    at hfatou
  rw [monotonePathVariationalScore_def]; linarith

private lemma variationalSquareLISConst_le_sSup_of_subset {ρ : ℝ × ℝ → ℝ}
    {P : (ℝ → ℝ × ℝ) → Prop} (hsub : ∀ φ, IsAdmissibleSquarePath φ → P φ)
    (hbdd : BddAbove {v : ℝ | ∃ γ : ℝ → ℝ × ℝ, P γ ∧ v = monotonePathVariationalScore ρ γ}) :
    variationalSquareLISConst ρ ≤
      sSup {v : ℝ | ∃ γ : ℝ → ℝ × ℝ, P γ ∧ v = monotonePathVariationalScore ρ γ} := by
  rw [variationalSquareLISConst_def]
  exact csSup_le ⟨_, ⟨fun t ↦ (t, t), isAdmissibleSquarePath_diag, rfl⟩⟩ fun _ ⟨φ, hφ, hv⟩ ↦
    hv ▸ le_csSup hbdd ⟨φ, hsub φ hφ, rfl⟩

/-- The variational constant $K_\rho$ equals the supremum of `monotonePathVariationalScore ρ`
over all Lipschitz coordinatewise non-decreasing square paths connecting $(0, 0)$ to $(1, 1)$. -/
theorem IsCb1PosSquareDensity.variationalSquareLISConst_eq_sSup_lipschitz {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    variationalSquareLISConst ρ = sSup {v : ℝ | ∃ γ : ℝ → ℝ × ℝ, IsLipschitzSquarePath γ ∧
      v = monotonePathVariationalScore ρ γ} :=
  le_antisymm (variationalSquareLISConst_le_sSup_of_subset (fun _ hφ ↦ hφ.isLipschitzSquarePath)
    ⟨variationalSquareLISConst ρ, fun _ ⟨_, hγ, hv⟩ ↦
      hv ▸ hρ.monotonePathVariationalScore_le hγ.isMonotoneSquarePath⟩)
    (csSup_le ⟨_, ⟨fun t ↦ (t, t), isAdmissibleSquarePath_diag.isLipschitzSquarePath, rfl⟩⟩
      fun _ ⟨_, hγ, hv⟩ ↦ hv ▸ hρ.monotonePathVariationalScore_le hγ.isMonotoneSquarePath)

/-- The variational constant $K_\rho$ equals the supremum of `monotonePathVariationalScore ρ`
over all arbitrary (possibly discontinuous) monotone square paths connecting $(0, 0)$ to
$(1, 1)$. -/
theorem IsCb1PosSquareDensity.variationalSquareLISConst_eq_sSup_monotone {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    variationalSquareLISConst ρ = sSup {v : ℝ | ∃ γ : ℝ → ℝ × ℝ, IsMonotoneSquarePath γ ∧
      v = monotonePathVariationalScore ρ γ} :=
  le_antisymm (variationalSquareLISConst_le_sSup_of_subset (fun _ hφ ↦ hφ.isMonotoneSquarePath)
    ⟨variationalSquareLISConst ρ, fun _ ⟨_, hγ, hv⟩ ↦ hv ▸ hρ.monotonePathVariationalScore_le hγ⟩)
    (csSup_le ⟨_, ⟨fun t ↦ (t, t), isAdmissibleSquarePath_diag.isMonotoneSquarePath, rfl⟩⟩
      fun _ ⟨_, hγ, hv⟩ ↦ hv ▸ hρ.monotonePathVariationalScore_le hγ)

end MonotoneAndLipschitzEquivalence

section BenchmarkWitnesses

/-- Discontinuous jump square path jumping immediately from $(0, 0)$ at $t = 0$ to $(1, 1)$ for
all $t > 0$. -/
noncomputable def jumpSquarePath (t : ℝ) : ℝ × ℝ := if t ≤ 0 then (0, 0) else (1, 1)

lemma jumpSquarePath_def (t : ℝ) : jumpSquarePath t = if t ≤ 0 then (0, 0) else (1, 1) := rfl

/-- `jumpSquarePath` is a coordinatewise non-decreasing square path from $(0, 0)$ to $(1, 1)$. -/
theorem isMonotoneSquarePath_jumpSquarePath : IsMonotoneSquarePath jumpSquarePath := by
  rw [isMonotoneSquarePath_iff]
  refine ⟨by simp [jumpSquarePath], by simp [jumpSquarePath], ?_, ?_⟩ <;>
    (intro a _ b _ hab; by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [jumpSquarePath, ha, hb]; linarith)

@[simp]
theorem monotonePathVariationalScore_jumpSquarePath (ρ : ℝ × ℝ → ℝ) :
    monotonePathVariationalScore ρ jumpSquarePath = 0 := by
  rw [monotonePathVariationalScore_def]
  have hzero : ∫ t in (0 : ℝ)..1, Real.sqrt (ρ (jumpSquarePath t) *
      deriv (fun s ↦ (jumpSquarePath s).1) t * deriv (fun s ↦ (jumpSquarePath s).2) t) =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    have hev : (fun s ↦ (jumpSquarePath s).1) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        simp [jumpSquarePath, not_le_of_gt hs.1]
    simp [hev.deriv_eq]
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

/-- Sharpness witness: the discontinuous jump path `jumpSquarePath` belongs to
`IsMonotoneSquarePath` and has strictly smaller variational score than
`variationalSquareLISConst ρ` for every $C_b^1$ bounded-below positive density $\rho$. -/
theorem IsCb1PosSquareDensity.monotonePathVariationalScore_jumpSquarePath_lt {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    monotonePathVariationalScore ρ jumpSquarePath < variationalSquareLISConst ρ := by
  rw [monotonePathVariationalScore_jumpSquarePath]; exact hρ.variationalSquareLISConst_pos

/-- Piecewise-linear L-shaped Lipschitz square path traversing $(0, 0) \to (1, 0) \to (1, 1)$ at
speed $2$. -/
noncomputable def cornerSquarePath (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 2 then (2 * t, 0) else (1, 2 * t - 1)

lemma cornerSquarePath_def (t : ℝ) :
    cornerSquarePath t = if t ≤ 1 / 2 then (2 * t, 0) else (1, 2 * t - 1) := rfl

private lemma cornerSquarePath_eq_min_max (t : ℝ) :
    cornerSquarePath t = (min (2 * t) 1, max 0 (2 * t - 1)) := by
  rw [cornerSquarePath_def]; split_ifs with h
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- `cornerSquarePath` is a Lipschitz coordinatewise non-decreasing square path on $[0, 1]$. -/
theorem isLipschitzSquarePath_cornerSquarePath : IsLipschitzSquarePath cornerSquarePath := by
  rw [isLipschitzSquarePath_iff, isMonotoneSquarePath_iff]
  refine ⟨⟨by norm_num [cornerSquarePath], by norm_num [cornerSquarePath],
    fun a _ b _ hab ↦ by
      simp only [cornerSquarePath_eq_min_max]; exact min_le_min (by linarith) le_rfl,
    fun a _ b _ hab ↦ by
      simp only [cornerSquarePath_eq_min_max]; exact max_le_max le_rfl (by linarith)⟩,
    2, (lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_).lipschitzOnWith⟩
  rw [cornerSquarePath_eq_min_max a, cornerSquarePath_eq_min_max b, Prod.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq]; norm_cast
  have h2ab : |2 * a - 2 * b| = 2 * |a - b| := by rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  exact max_le ((abs_min_sub_min_le_max _ _ _ _).trans (by simp [h2ab]))
    ((abs_max_sub_max_le_max _ _ _ _).trans (by simp [h2ab]))

@[simp]
theorem monotonePathVariationalScore_cornerSquarePath (ρ : ℝ × ℝ → ℝ) :
    monotonePathVariationalScore ρ cornerSquarePath = 0 := by
  rw [monotonePathVariationalScore_def]
  have hzero : ∫ t in (0 : ℝ)..1, Real.sqrt (ρ (cornerSquarePath t) *
      deriv (fun s ↦ (cornerSquarePath s).1) t * deriv (fun s ↦ (cornerSquarePath s).2) t) =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (show volume {t : ℝ | t = 1 / 2 ∨ t = 0 ∨ t = 1} = 0 from
      measure_mono_null (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> simp)
        (measure_union_null (measure_union_null (measure_singleton (1 / 2))
          (measure_singleton 0)) (measure_singleton 1)))] with t ht ht_mem
    rw [uIoc_of_le zero_le_one] at ht_mem
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 fun h ↦ ht (Or.inr (Or.inr h))⟩
    rcases lt_or_gt_of_ne (fun h ↦ ht (Or.inl h)) with hlt | hgt
    · have hev : (fun s ↦ (cornerSquarePath s).2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht_ioo.1 hlt) fun s hs ↦ by
          dsimp only; rw [cornerSquarePath_def]; split_ifs with h
          · rfl
          · exact (h hs.2.le).elim
      simp [hev.deriv_eq]
    · have hev : (fun s ↦ (cornerSquarePath s).1) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hgt ht_ioo.2) fun s hs ↦ by
          dsimp only; rw [cornerSquarePath_def]; split_ifs with h
          · exact (not_le_of_gt hs.1 h).elim
          · rfl
      simp [hev.deriv_eq]
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

/-- Benchmark witness: the piecewise-linear L-shaped Lipschitz path `cornerSquarePath` is a
non-$C^1$ path in `IsLipschitzSquarePath` whose variational score vanishes and is strictly below
`variationalSquareLISConst ρ` for every $C_b^1$ bounded-below positive density $\rho$. -/
theorem IsCb1PosSquareDensity.monotonePathVariationalScore_cornerSquarePath_lt {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    monotonePathVariationalScore ρ cornerSquarePath < variationalSquareLISConst ρ := by
  rw [monotonePathVariationalScore_cornerSquarePath]; exact hρ.variationalSquareLISConst_pos

/-- Positive benchmark witness: for the unit density $\rho \equiv 1$, the diagonal path attains the
exact maximum score `monotonePathVariationalScore (fun _ ↦ 1) (fun t ↦ (t, t)) = 2`. -/
theorem monotonePathVariationalScore_diag_one :
    monotonePathVariationalScore (fun _ ↦ 1) (fun t : ℝ ↦ (t, t)) = 2 := by
  simp [monotonePathVariationalScore_def]
end BenchmarkWitnesses
end ProbabilityTheory
