/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FirstInstability
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.HyperbolicLinear

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hyperbolic Equilibria, Euclidean Indirect Lyapunov Wrappers, and Orthant Invariance

This module complements `PaperLib.Analysis.ODE.FirstInstability` with hyperbolic
equilibrium compatibility APIs, Euclidean matrix-Jacobian indirect Lyapunov specializations, and
the Horváth–Smith nonnegative-orthant positive invariance theorem for autonomous ODEs
`x'(t) = f(x(t))`:

1. **Hyperbolic equilibria and coordinate-operator bridge**:
   `Matrix.isSpectrallyHyperbolic_toContinuousLinearMap_mulVecLin_iff` and
   `ODE.IsHyperbolicEquilibrium`, with equivalence-invariance, matrix-Jacobian (`ι → ℝ`), and
   Euclidean-Jacobian (`EuclideanSpace ℝ ι`) characterizations.
2. **Euclidean matrix-Jacobian indirect Lyapunov specializations**:
   direct specializations of `PaperLib.ODE.isLyapunovStable_of_hasFDerivAt_isHurwitzStable`,
   `PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable`,
   `PaperLib.ODE.not_isLyapunovStable_of_hasFDerivAt_exists_re_pos`, and
   `PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_exists_re_pos` to `EuclideanSpace ℝ ι` with
   `Matrix.toEuclideanCLM (𝕜 := ℝ) M`.
3. **Orthant positive invariance (Horváth–Smith theorem and condition `(C1)`)**:
   for a continuous vector field with local forward uniqueness from points of `nonnegOrthant ι`
   (or `Set.Ici 0` in `ι → ℝ`) that points inward on boundary faces (`y i = 0 → 0 ≤ f y i`),
   every local or global forward solution starting in the nonnegative orthant stays there.
   Specializations are proved for `LocallyLipschitzOn univ f` and condition `(C1)`
   (`∃ α : ℝ, ∀ y ≥ 0, ∀ i, 0 ≤ f y i + α * y i`).
4. **Non-vacuity and sharpness witnesses**:
   explicit 2D nonlinear Hurwitz-and-inward, hyperbolic saddle, non-hyperbolic unstable, and
   non-invariance sharpness witnesses.

## Main declarations

* `Matrix.isSpectrallyHyperbolic_toContinuousLinearMap_mulVecLin_iff`.
* `ODE.IsHyperbolicEquilibrium`, `ODE.isHyperbolicEquilibrium_def`,
  `ODE.isHyperbolicEquilibrium_iff`, `ODE.isHyperbolicEquilibrium_of_hasFDerivAt`,
  `ODE.isHyperbolicEquilibrium_of_hasFDerivAt_isHurwitzStable`,
  `ODE.isHyperbolicEquilibrium_conj_iff`, `ODE.isHyperbolicEquilibrium_matrix_iff`,
  `ODE.isHyperbolicEquilibrium_euclidean_iff`.
* `ODE.isLyapunovStable_euclidean_of_hasFDerivAt_matrix_isHurwitzStable`,
  `ODE.isLocallyAsymptoticallyStable_euclidean_of_hasFDerivAt_matrix_isHurwitzStable`,
  `ODE.not_isLyapunovStable_euclidean_of_hasFDerivAt_matrix_exists_re_pos`,
  `ODE.not_isLyapunovStable_euclidean_of_contDiffAt_matrix_exists_re_pos`.
* `ODE.mem_nonnegOrthant_of_inward_of_unique`,
  `ODE.isPositivelyInvariant_nonnegOrthant_of_inward_of_unique`,
  `ODE.mem_nonnegOrthant_of_inward_locallyLipschitz`,
  `ODE.isPositivelyInvariant_nonnegOrthant_of_inward_locallyLipschitz`,
  `ODE.isPositivelyInvariant_nonnegOrthant_of_conditionC1_locallyLipschitz`,
  `ODE.mem_piNonneg_of_inward_of_unique`,
  `ODE.isPositivelyInvariant_piNonneg_of_inward_of_unique`,
  `ODE.mem_piNonneg_of_inward_locallyLipschitz`,
  `ODE.isPositivelyInvariant_piNonneg_of_inward_locallyLipschitz`,
  `ODE.isPositivelyInvariant_piNonneg_of_conditionC1_locallyLipschitz`.
* `ODE.indirectLyapunov_hurwitz_inward_witness`,
  `ODE.indirectLyapunov_unstable_witnesses`,
  `ODE.not_isPositivelyInvariant_nonnegOrthant_witness`.

## References

* Manh Tuan Hoang, *A generalized nonstandard finite difference method for a class of autonomous
  dynamical systems and its applications*, arXiv:2311.15641 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal

/-! ### 1. Matrix Spectral Hyperbolicity Bridge and Hyperbolic Equilibria -/

namespace Matrix

/-- A real square matrix `M` is spectrally hyperbolic if and only if its induced continuous linear
operator `LinearMap.toContinuousLinearMap M.mulVecLin` on `ι → ℝ` is spectrally hyperbolic. -/
@[simp]
theorem isSpectrallyHyperbolic_toContinuousLinearMap_mulVecLin_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (LinearMap.toContinuousLinearMap M.mulVecLin :
      (ι → ℝ) →L[ℝ] (ι → ℝ)).IsSpectrallyHyperbolic ↔ M.IsSpectrallyHyperbolic := by
  simp only [ContinuousLinearMap.isSpectrallyHyperbolic_iff, isSpectrallyHyperbolic_iff,
    charpoly_toContinuousLinearMap_mulVecLin]

end Matrix

namespace ODE

section HyperbolicEquilibrium

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An equilibrium `x₀ : E` of `f : E → E` is **hyperbolic** if `f x₀ = 0` and `f` admits a
spectrally hyperbolic Fréchet derivative `A : E →L[ℝ] E` at `x₀`. -/
def IsHyperbolicEquilibrium (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧ ∃ A : E →L[ℝ] E, HasFDerivAt f A x₀ ∧ A.IsSpectrallyHyperbolic

/-- Definitional expansion of `ODE.IsHyperbolicEquilibrium`. -/
theorem isHyperbolicEquilibrium_def (f : E → E) (x₀ : E) :
    IsHyperbolicEquilibrium f x₀ =
      (f x₀ = 0 ∧ ∃ A : E →L[ℝ] E, HasFDerivAt f A x₀ ∧ A.IsSpectrallyHyperbolic) := by rfl

/-- Characterization of `ODE.IsHyperbolicEquilibrium`. -/
@[simp, grind =]
theorem isHyperbolicEquilibrium_iff {f : E → E} {x₀ : E} :
    IsHyperbolicEquilibrium f x₀ ↔
      f x₀ = 0 ∧ ∃ A : E →L[ℝ] E, HasFDerivAt f A x₀ ∧ A.IsSpectrallyHyperbolic := by
  exact Iff.rfl

/-- Constructor for `ODE.IsHyperbolicEquilibrium` from an explicit Fréchet derivative. -/
theorem isHyperbolicEquilibrium_of_hasFDerivAt {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f A x₀) (hA : A.IsSpectrallyHyperbolic) :
    IsHyperbolicEquilibrium f x₀ :=
  ⟨hf0, A, hf', hA⟩

/-- Every equilibrium with a Hurwitz-stable Fréchet derivative is hyperbolic. -/
theorem isHyperbolicEquilibrium_of_hasFDerivAt_isHurwitzStable {f : E → E} {x₀ : E}
    {A : E →L[ℝ] E} (hf0 : f x₀ = 0) (hf' : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsHyperbolicEquilibrium f x₀ :=
  ⟨hf0, A, hf', hA.isSpectrallyHyperbolic⟩

private lemma isHyperbolicEquilibrium_conj_of (e : E ≃L[ℝ] F) {f : E → E} {x₀ : E}
    (hf : IsHyperbolicEquilibrium f x₀) :
    IsHyperbolicEquilibrium (fun y ↦ e (f (e.symm y))) (e x₀) := by
  rcases hf with ⟨hf0, A, hf', hA⟩
  refine ⟨by simp [hf0], (e : E →L[ℝ] F).comp (A.comp (e.symm : F →L[ℝ] E)), ?_, ?_⟩
  · have hf'' : HasFDerivAt f A (e.symm (e x₀)) := by simpa using hf'
    exact (e : E →L[ℝ] F).hasFDerivAt.comp (e x₀)
      (hf''.comp (e x₀) (e.symm : F →L[ℝ] E).hasFDerivAt)
  · rw [ContinuousLinearMap.isSpectrallyHyperbolic_iff] at hA ⊢
    intro z hz
    rw [ContinuousLinearMap.charpoly_conj] at hz
    exact hA z hz

/-- Hyperbolic equilibria are invariant under conjugation by a continuous linear equivalence
`e : E ≃L[ℝ] F`. -/
theorem isHyperbolicEquilibrium_conj_iff (e : E ≃L[ℝ] F) (f : E → E) (x₀ : E) :
    IsHyperbolicEquilibrium (fun y ↦ e (f (e.symm y))) (e x₀) ↔
      IsHyperbolicEquilibrium f x₀ :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using isHyperbolicEquilibrium_conj_of e.symm h,
   isHyperbolicEquilibrium_conj_of e⟩

/-- Matrix-Jacobian characterization of hyperbolic equilibria on `ι → ℝ`. -/
theorem isHyperbolicEquilibrium_matrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀) :
    IsHyperbolicEquilibrium f x₀ ↔ M.IsSpectrallyHyperbolic := by
  refine ⟨fun ⟨_, A, hA', hA⟩ ↦ ?_, fun hM ↦ ?_⟩
  · obtain rfl : A = LinearMap.toContinuousLinearMap M.mulVecLin := hA'.unique hf'
    exact (Matrix.isSpectrallyHyperbolic_toContinuousLinearMap_mulVecLin_iff M).mp hA
  · exact ⟨hf0, LinearMap.toContinuousLinearMap M.mulVecLin, hf',
      (Matrix.isSpectrallyHyperbolic_toContinuousLinearMap_mulVecLin_iff M).mpr hM⟩

/-- Matrix-Jacobian characterization of hyperbolic equilibria on `EuclideanSpace ℝ ι`. -/
theorem isHyperbolicEquilibrium_euclidean_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀) :
    IsHyperbolicEquilibrium f x₀ ↔ M.IsSpectrallyHyperbolic := by
  refine ⟨fun ⟨_, A, hA', hA⟩ ↦ ?_, fun hM ↦ ?_⟩
  · obtain rfl : A = Matrix.toEuclideanCLM (𝕜 := ℝ) M := hA'.unique hf'
    exact (Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff M).mp hA
  · exact ⟨hf0, Matrix.toEuclideanCLM (𝕜 := ℝ) M, hf',
      (Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff M).mpr hM⟩

end HyperbolicEquilibrium

/-! ### 2. Euclidean Matrix-Jacobian Indirect Lyapunov Specializations -/

section EuclideanIndirectLyapunov

/-- **Matrix-Jacobian Lyapunov stability theorem on `EuclideanSpace ℝ ι`**: if `f x₀ = 0` and
`HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀` with `M.IsHurwitzStable`, then `x₀` is
Lyapunov stable. -/
theorem isLyapunovStable_euclidean_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀)
    (hM : M.IsHurwitzStable) :
    IsLyapunovStable f x₀ :=
  PaperLib.ODE.isLyapunovStable_of_hasFDerivAt_isHurwitzStable hf0 hf'
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr hM)

/-- **Matrix-Jacobian local asymptotic stability theorem on `EuclideanSpace ℝ ι`**: if `f x₀ = 0`
and `HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀` with `M.IsHurwitzStable`, then `x₀` is
locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_euclidean_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀)
    (hM : M.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable f x₀ :=
  PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable hf0 hf'
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr hM)

/-- **Matrix-Jacobian Chetaev instability theorem on `EuclideanSpace ℝ ι` (locally Lipschitz
form)**: if `f x₀ = 0`, `f` is locally Lipschitz near `x₀`,
`HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀`, and `M.charpoly` has a complex root `z` with
`0 < z.re`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_euclidean_of_hasFDerivAt_matrix_exists_re_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀)
    (heig : ∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  PaperLib.ODE.not_isLyapunovStable_of_hasFDerivAt_exists_re_pos hf0 hlip hf' <| by
    simpa only [Matrix.charpoly_toEuclideanCLM] using heig

/-- **Matrix-Jacobian Chetaev instability theorem on `EuclideanSpace ℝ ι` (`C¹` form)**: if
`f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`, `HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀`, and
`M.charpoly` has a complex root `z` with `0 < z.re`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_euclidean_of_contDiffAt_matrix_exists_re_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀)
    (heig : ∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_exists_re_pos hf0 hf_c1 hf' <| by
    simpa only [Matrix.charpoly_toEuclideanCLM] using heig

end EuclideanIndirectLyapunov

/-! ### 3. Orthant Positive Invariance (Horváth–Smith Theorem and Condition `(C1)`) -/

section OrthantInvariance

private noncomputable def clampPos {ι : Type*} (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ max (z i) 0)

private lemma continuous_clampPos {ι : Type*} :
    Continuous (clampPos (ι := ι)) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).max continuous_const)

private lemma clampPos_mem_nonnegOrthant {ι : Type*} (z : EuclideanSpace ℝ ι) :
    clampPos z ∈ nonnegOrthant ι :=
  fun _ ↦ le_max_right _ _

private lemma clampPos_eq_self_of_mem {ι : Type*} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ nonnegOrthant ι) : clampPos z = z := by
  ext i
  exact max_eq_left (hz i)

/-- **Horváth–Smith orthant positive invariance theorem (local uniqueness form on
`EuclideanSpace ℝ ι`)**: if `f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is continuous, admits
forward uniqueness of local solutions starting in `nonnegOrthant ι`, and points inward on
coordinate faces (`y ∈ nonnegOrthant ι → y i = 0 → 0 ≤ f y i`), then every local forward
solution starting in `nonnegOrthant ι` stays in `nonnegOrthant ι`. -/
theorem mem_nonnegOrthant_of_inward_of_unique {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_cont : Continuous f)
    (hf_uniq : ∀ z₀ ∈ nonnegOrthant ι, ∀ τ ≥ 0, ∀ u v : ℝ → EuclideanSpace ℝ ι,
      IsLocalForwardODESol f univ z₀ τ u → IsLocalForwardODESol f univ z₀ τ v →
      EqOn u v (Icc 0 τ))
    (hf_inward : ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ f y i)
    {y₀ : EuclideanSpace ℝ ι} {T : ℝ} {y : ℝ → EuclideanSpace ℝ ι}
    (hy₀ : y₀ ∈ nonnegOrthant ι) (hy : IsLocalForwardODESol f univ y₀ T y) :
    ∀ t ∈ Icc 0 T, y t ∈ nonnegOrthant ι := by
  by_contra hnot; push Not at hnot
  obtain ⟨t_bad, ht_bad, hbad⟩ := hnot
  let S : Set ℝ := {s ∈ Icc 0 T | ∀ r ∈ Icc 0 s, y r ∈ nonnegOrthant ι}
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hy.nonneg⟩, fun r hr ↦ by
    have : r = 0 := le_antisymm hr.2 hr.1
    rw [this, hy.apply_zero]; exact hy₀⟩
  let tstar : ℝ := sSup S
  have htstar_mem_Icc : tstar ∈ Icc 0 T :=
    ⟨le_csSup ⟨T, fun _ hs ↦ hs.1.2⟩ h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ hs ↦ hs.1.2⟩
  have hy_pre : ∀ r ∈ Ico 0 tstar, y r ∈ nonnegOrthant ι := fun r hr ↦ by
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hr.2
    exact hs.2 r ⟨hr.1, hrs.le⟩
  have hytstar : y tstar ∈ nonnegOrthant ι := by
    rcases eq_or_lt_of_le htstar_mem_Icc.1 with h0 | hpos
    · rw [← h0, hy.apply_zero]; exact hy₀
    · have hcont_at : ContinuousWithinAt y (Ico 0 tstar) tstar :=
        (hy.continuousOn tstar htstar_mem_Icc).mono fun r hr ↦
          ⟨hr.1, hr.2.le.trans htstar_mem_Icc.2⟩
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      exact (isClosed_nonnegOrthant ι).mem_of_tendsto hcont_at
        (eventually_nhdsWithin_of_forall fun r hr ↦ hy_pre r hr)
  have htstar_lt : tstar < T := by
    refine lt_of_le_of_ne htstar_mem_Icc.2 fun heq ↦ hbad ?_
    rcases eq_or_lt_of_le ht_bad.2 with htb | htb
    · rwa [htb, ← heq]
    · exact hy_pre t_bad ⟨ht_bad.1, heq ▸ htb⟩
  let ftilde : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ z ↦ f (clampPos z)
  have hftilde_cont : Continuous (Function.uncurry ftilde) :=
    (hf_cont.comp continuous_clampPos).comp continuous_snd
  obtain ⟨L₀, hL₀⟩ := ((isCompact_closedBall (y tstar) 1).image
    (hf_cont.comp continuous_clampPos)).isBounded.subset_closedBall 0
  let L : ℝ := max L₀ 1
  have hL : 0 < L := by positivity
  let δ : ℝ := min (T - tstar) (1 / L)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr htstar_lt) (div_pos one_pos hL)
  have hmul : L * max (δ - 0) (0 - 0) ≤ 1 := by
    rw [sub_zero, sub_self, max_eq_left hδ_pos.le]
    calc L * δ ≤ L * (1 / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
      _ = 1 := mul_div_cancel₀ 1 hL.ne'
  obtain ⟨w, hw_cont, hw0, _, hw_deriv⟩ :=
    exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (f := ftilde) (tmin := 0) (tmax := δ) (t₀ := 0) (a := 1) (L := L)
      ⟨le_rfl, hδ_pos.le⟩ zero_le_one hL.le hmul hftilde_cont.continuousOn
      fun _ _ z hz ↦ by
        have hz' := hL₀ ⟨z, hz, rfl⟩
        dsimp only [ftilde, Function.comp_apply] at hz' ⊢
        rw [Metric.mem_closedBall, dist_zero_right] at hz'
        exact hz'.trans (le_max_left L₀ 1)
  have hw_nonneg : ∀ t ∈ Icc 0 δ, w t ∈ nonnegOrthant ι := by
    intro t₁ ht₁ i
    by_contra hneg; push Not at hneg
    let Sw : Set ℝ := {s ∈ Icc 0 t₁ | 0 ≤ w s i}
    have hw_i_cont : ContinuousOn (fun s ↦ w s i) (Icc 0 t₁) :=
      (EuclideanSpace.proj i).continuous.comp_continuousOn
        (hw_cont.continuousOn.mono (Icc_subset_Icc_right ht₁.2))
    have hSw_closed : IsClosed Sw :=
      hw_i_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let sstar : ℝ := sSup Sw
    have hmem : sstar ∈ Sw :=
      hSw_closed.csSup_mem ⟨0, ⟨le_rfl, ht₁.1⟩, (hw0 ▸ hytstar) i⟩ ⟨t₁, fun _ hs ↦ hs.1.2⟩
    have hlt : sstar < t₁ := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
    have hneg_after : ∀ s ∈ Ioc sstar t₁, w s i < 0 := fun s hs ↦ by
      by_contra hge; push Not at hge
      exact (not_le_of_gt hs.1)
        (le_csSup (s := Sw) ⟨t₁, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
    have hmono : MonotoneOn (fun s ↦ w s i) (Icc sstar t₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ f (clampPos (w s)) i)
        (convex_Icc sstar t₁) (hw_i_cont.mono (Icc_subset_Icc_left hmem.1.1))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hs_Icc : s ∈ Icc 0 δ := ⟨hmem.1.1.trans hs.1.le, hs.2.le.trans ht₁.2⟩
        have hd_w : HasDerivAt w (f (clampPos (w s))) s := by
          have hIoo : s ∈ Ioo 0 δ := ⟨lt_of_le_of_lt hmem.1.1 hs.1, lt_of_lt_of_le hs.2 ht₁.2⟩
          exact (hw_deriv s hs_Icc).hasDerivAt (Icc_mem_nhds hIoo.1 hIoo.2)
        have hd_i : HasDerivAt (fun r ↦ w r i) (f (clampPos (w s)) i) s := by
          simpa only [Function.comp_def, PiLp.proj_apply] using
            (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
              s hd_w
        exact hd_i.hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hws_neg : w s i < 0 := hneg_after s ⟨hs.1, hs.2.le⟩
        have hclamp_zero : clampPos (w s) i = 0 := max_eq_right hws_neg.le
        exact hf_inward (clampPos (w s)) (clampPos_mem_nonnegOrthant _) i hclamp_zero
    have hle := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    linarith [hmem.2]
  have hw_sol : IsLocalForwardODESol f univ (y tstar) δ w :=
    ⟨hδ_pos.le, hw0, fun _ _ ↦ mem_univ _, fun t ht ↦ by
      have hd := hw_deriv t ht
      dsimp only [ftilde] at hd
      rwa [clampPos_eq_self_of_mem (hw_nonneg t ht)] at hd⟩
  have hy_shift : IsLocalForwardODESol f univ (y tstar) δ (fun t ↦ y (t + tstar)) :=
    (hy.shift htstar_mem_Icc).restrict_Icc hδ_pos.le (min_le_left _ _)
  have heq_on : EqOn (fun t ↦ y (t + tstar)) w (Icc 0 δ) :=
    hf_uniq (y tstar) hytstar δ hδ_pos.le _ _ hy_shift hw_sol
  have hnext_mem : tstar + δ ∈ S := by
    refine ⟨⟨by linarith [htstar_mem_Icc.1, hδ_pos.le],
      by linarith [min_le_left (T - tstar) (1 / L)]⟩, fun r hr ↦ ?_⟩
    rcases le_or_gt r tstar with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hytstar
      · exact hy_pre r ⟨hr.1, hlt⟩
    · have hrs : r - tstar ∈ Icc 0 δ := ⟨by linarith, by linarith [hr.2]⟩
      have heq_r : y r = w (r - tstar) := by
        simpa [sub_add_cancel] using heq_on hrs
      rw [heq_r]
      exact hw_nonneg (r - tstar) hrs
  have hle_sSup := le_csSup (s := S) ⟨T, fun _ hs ↦ hs.1.2⟩ hnext_mem
  linarith

/-- **Horváth–Smith orthant positive invariance theorem (global positive invariance form on
`EuclideanSpace ℝ ι`)**. -/
theorem isPositivelyInvariant_nonnegOrthant_of_inward_of_unique {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_cont : Continuous f)
    (hf_uniq : ∀ z₀ ∈ nonnegOrthant ι, ∀ τ ≥ 0, ∀ u v : ℝ → EuclideanSpace ℝ ι,
      IsLocalForwardODESol f univ z₀ τ u → IsLocalForwardODESol f univ z₀ τ v →
      EqOn u v (Icc 0 τ))
    (hf_inward : ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ f y i) :
    IsPositivelyInvariant f (nonnegOrthant ι) := fun _ hx hx0 t ht ↦
  mem_nonnegOrthant_of_inward_of_unique hf_cont hf_uniq hf_inward hx0
    (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Horváth–Smith orthant positive invariance (locally Lipschitz local form on
`EuclideanSpace ℝ ι`)**. -/
theorem mem_nonnegOrthant_of_inward_locallyLipschitz {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_lip : LocallyLipschitzOn univ f)
    (hf_inward : ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ f y i)
    {y₀ : EuclideanSpace ℝ ι} {T : ℝ} {y : ℝ → EuclideanSpace ℝ ι}
    (hy₀ : y₀ ∈ nonnegOrthant ι) (hy : IsLocalForwardODESol f univ y₀ T y) :
    ∀ t ∈ Icc 0 T, y t ∈ nonnegOrthant ι :=
  mem_nonnegOrthant_of_inward_of_unique (continuousOn_univ.mp hf_lip.continuousOn)
    (fun _ _ _ _ _ _ hu hv ↦ eqOn_Icc_of_locallyLipschitzOn hf_lip hu hv) hf_inward hy₀ hy

/-- **Horváth–Smith orthant positive invariance (locally Lipschitz global form on
`EuclideanSpace ℝ ι`)**. -/
theorem isPositivelyInvariant_nonnegOrthant_of_inward_locallyLipschitz {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_lip : LocallyLipschitzOn univ f)
    (hf_inward : ∀ y ∈ nonnegOrthant ι, ∀ i, y i = 0 → 0 ≤ f y i) :
    IsPositivelyInvariant f (nonnegOrthant ι) := fun _ hx hx0 t ht ↦
  mem_nonnegOrthant_of_inward_locallyLipschitz hf_lip hf_inward hx0
    (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Positive invariance of the nonnegative orthant under condition `(C1)`**: if `f` is locally
Lipschitz on `EuclideanSpace ℝ ι` and satisfies `∃ α : ℝ, ∀ y ∈ nonnegOrthant ι, ∀ i,
0 ≤ f y i + α * y i`, then `nonnegOrthant ι` is positively invariant for `f`. -/
theorem isPositivelyInvariant_nonnegOrthant_of_conditionC1_locallyLipschitz {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_lip : LocallyLipschitzOn univ f)
    (hc1 : ∃ α : ℝ, ∀ y ∈ nonnegOrthant ι, ∀ i, 0 ≤ f y i + α * y i) :
    IsPositivelyInvariant f (nonnegOrthant ι) := by
  obtain ⟨α, hα⟩ := hc1
  refine isPositivelyInvariant_nonnegOrthant_of_inward_locallyLipschitz hf_lip fun y hy i hyi ↦ ?_
  simpa only [hyi, mul_zero, add_zero] using hα y hy i

/-- **Horváth–Smith orthant positive invariance theorem (local uniqueness form on `ι → ℝ`)**:
for continuous `f : (ι → ℝ) → (ι → ℝ)` with local forward uniqueness from `Set.Ici (0 : ι → ℝ)`
and boundary inwardness `y ∈ Set.Ici 0 → y i = 0 → 0 ≤ f y i`, every local forward solution
starting in `Set.Ici 0` remains in `Set.Ici 0`. -/
theorem mem_piNonneg_of_inward_of_unique {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf_cont : Continuous f)
    (hf_uniq : ∀ z₀ ∈ Set.Ici (0 : ι → ℝ), ∀ τ ≥ 0, ∀ u v : ℝ → ι → ℝ,
      IsLocalForwardODESol f univ z₀ τ u → IsLocalForwardODESol f univ z₀ τ v →
      EqOn u v (Icc 0 τ))
    (hf_inward : ∀ y ∈ Set.Ici (0 : ι → ℝ), ∀ i, y i = 0 → 0 ≤ f y i)
    {y₀ : ι → ℝ} {T : ℝ} {y : ℝ → ι → ℝ}
    (hy₀ : y₀ ∈ Set.Ici (0 : ι → ℝ)) (hy : IsLocalForwardODESol f univ y₀ T y) :
    ∀ t ∈ Icc 0 T, y t ∈ Set.Ici (0 : ι → ℝ) := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ e.symm (f (e z))
  have hg_cont : Continuous g := e.symm.continuous.comp (hf_cont.comp e.continuous)
  have hg_uniq : ∀ z₀ ∈ nonnegOrthant ι, ∀ τ ≥ 0, ∀ u v : ℝ → EuclideanSpace ℝ ι,
      IsLocalForwardODESol g univ z₀ τ u → IsLocalForwardODESol g univ z₀ τ v →
      EqOn u v (Icc 0 τ) := fun z₀ hz₀ τ hτ u v hu hv t ht ↦ by
    have hu' : IsLocalForwardODESol f univ (e z₀) τ (fun s ↦ e (u s)) :=
      ⟨hu.nonneg, by simp [hu.apply_zero], fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, g,
          ContinuousLinearEquiv.apply_symm_apply] using
          (e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
            (hu.hasDerivWithinAt hs)⟩
    have hv' : IsLocalForwardODESol f univ (e z₀) τ (fun s ↦ e (v s)) :=
      ⟨hv.nonneg, by simp [hv.apply_zero], fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, g,
          ContinuousLinearEquiv.apply_symm_apply] using
          (e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
            (hv.hasDerivWithinAt hs)⟩
    have hz₀' : e z₀ ∈ Set.Ici (0 : ι → ℝ) := fun i ↦ hz₀ i
    exact e.injective (hf_uniq (e z₀) hz₀' τ hτ _ _ hu' hv' ht)
  have hg_inward : ∀ z ∈ nonnegOrthant ι, ∀ i, z i = 0 → 0 ≤ g z i := fun z hz i hzi ↦
    hf_inward (e z) (fun j ↦ hz j) i hzi
  have hy' : IsLocalForwardODESol g univ (e.symm y₀) T (fun s ↦ e.symm (y s)) :=
    ⟨hy.nonneg, by simp [hy.apply_zero], fun _ _ ↦ mem_univ _, fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, g,
        ContinuousLinearEquiv.apply_symm_apply] using
        (e.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt.comp_hasDerivWithinAt s
          (hy.hasDerivWithinAt hs)⟩
  have hmem := mem_nonnegOrthant_of_inward_of_unique hg_cont hg_uniq hg_inward
    (fun i ↦ hy₀ i) hy'
  intro t ht i
  exact hmem t ht i

/-- **Horváth–Smith orthant positive invariance theorem (global positive invariance form on
`ι → ℝ`)**. -/
theorem isPositivelyInvariant_piNonneg_of_inward_of_unique {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf_cont : Continuous f)
    (hf_uniq : ∀ z₀ ∈ Set.Ici (0 : ι → ℝ), ∀ τ ≥ 0, ∀ u v : ℝ → ι → ℝ,
      IsLocalForwardODESol f univ z₀ τ u → IsLocalForwardODESol f univ z₀ τ v →
      EqOn u v (Icc 0 τ))
    (hf_inward : ∀ y ∈ Set.Ici (0 : ι → ℝ), ∀ i, y i = 0 → 0 ≤ f y i) :
    IsPositivelyInvariant f (Set.Ici (0 : ι → ℝ)) := fun _ hx hx0 t ht ↦
  mem_piNonneg_of_inward_of_unique hf_cont hf_uniq hf_inward hx0
    (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Horváth–Smith orthant positive invariance (locally Lipschitz local form on `ι → ℝ`)**. -/
theorem mem_piNonneg_of_inward_locallyLipschitz {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf_lip : LocallyLipschitzOn univ f)
    (hf_inward : ∀ y ∈ Set.Ici (0 : ι → ℝ), ∀ i, y i = 0 → 0 ≤ f y i)
    {y₀ : ι → ℝ} {T : ℝ} {y : ℝ → ι → ℝ}
    (hy₀ : y₀ ∈ Set.Ici (0 : ι → ℝ)) (hy : IsLocalForwardODESol f univ y₀ T y) :
    ∀ t ∈ Icc 0 T, y t ∈ Set.Ici (0 : ι → ℝ) :=
  mem_piNonneg_of_inward_of_unique (continuousOn_univ.mp hf_lip.continuousOn)
    (fun _ _ _ _ _ _ hu hv ↦ eqOn_Icc_of_locallyLipschitzOn hf_lip hu hv) hf_inward hy₀ hy

/-- **Horváth–Smith orthant positive invariance (locally Lipschitz global form on `ι → ℝ`)**. -/
theorem isPositivelyInvariant_piNonneg_of_inward_locallyLipschitz {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf_lip : LocallyLipschitzOn univ f)
    (hf_inward : ∀ y ∈ Set.Ici (0 : ι → ℝ), ∀ i, y i = 0 → 0 ≤ f y i) :
    IsPositivelyInvariant f (Set.Ici (0 : ι → ℝ)) := fun _ hx hx0 t ht ↦
  mem_piNonneg_of_inward_locallyLipschitz hf_lip hf_inward hx0
    (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Positive invariance of `Set.Ici (0 : ι → ℝ)` under condition `(C1)`**. -/
theorem isPositivelyInvariant_piNonneg_of_conditionC1_locallyLipschitz {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf_lip : LocallyLipschitzOn univ f)
    (hc1 : ∃ α : ℝ, ∀ y ∈ Set.Ici (0 : ι → ℝ), ∀ i, 0 ≤ f y i + α * y i) :
    IsPositivelyInvariant f (Set.Ici (0 : ι → ℝ)) := by
  obtain ⟨α, hα⟩ := hc1
  refine isPositivelyInvariant_piNonneg_of_inward_locallyLipschitz hf_lip fun y hy i hyi ↦ ?_
  simpa only [hyi, mul_zero, add_zero] using hα y hy i

end OrthantInvariance

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma aeval_charpoly_diag_finTwo (a b : ℝ) (z : ℂ) :
    Polynomial.aeval z (Matrix.of ![![a, (0 : ℝ)], ![0, b]]).charpoly =
      (z - (a : ℂ)) * (z - (b : ℂ)) := by
  have haeval :
      Polynomial.aeval z (Matrix.of ![![a, (0 : ℝ)], ![0, b]]).charpoly =
        ((Matrix.of ![![a, (0 : ℝ)], ![0, b]]).map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.scalar_apply]

private lemma contDiff_euclidean_finTwo {φ₀ φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₀ : ContDiff ℝ 1 φ₀) (h₁ : ContDiff ℝ 1 φ₁) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![φ₀ u, φ₁ u] : EuclideanSpace ℝ (Fin 2))) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have hpi : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) ↦ ![φ₀ u, φ₁ u]) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff.comp hpi

private lemma hasFDerivAt_euclidean_finTwo {φ₀ φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (h₀ : HasFDerivAt φ₀ L₀ x₀) (h₁ : HasFDerivAt φ₁ L₁ x₀)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₀ : ∀ v, L₀ v = M 0 0 * v 0 + M 0 1 * v 1)
    (hM₁ : ∀ v, L₁ v = M 1 0 * v 0 + M 1 1 * v 1) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![φ₀ u, φ₁ u] : EuclideanSpace ℝ (Fin 2)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M) x₀ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let Lpi : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then L₀ else L₁
  have hpi : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ![φ₀ u, φ₁ u]) Lpi x₀ := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa [Lpi] using h₀
    · simpa [Lpi] using h₁
  have hclm : (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp Lpi =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    ext i; fin_cases i
    · simp [e, Lpi, hM₀ v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [e, Lpi, hM₁ v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← hclm]
  exact (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp x₀ hpi

/-- **Positive 2D Hurwitz-and-inward nonlinear witness**: the planar system
`f(x, y) = (-x + y^2, -2y)` on `EuclideanSpace ℝ (Fin 2)` has a hyperbolic equilibrium at `0` with
Hurwitz-stable linearization `diag(-1, -2)`, is locally asymptotically stable at `0`, and leaves
`nonnegOrthant (Fin 2)` positively invariant. -/
theorem indirectLyapunov_hurwitz_inward_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![-(u 0) + u 1 ^ 2, -2 * u 1]
    IsHyperbolicEquilibrium f 0 ∧ IsLocallyAsymptoticallyStable f 0 ∧
      IsPositivelyInvariant f (nonnegOrthant (Fin 2)) := by
  intro f
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, -2]]
  have hM : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    rw [aeval_charpoly_diag_finTwo (-1) (-2) z, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> norm_num
  have h₀ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ -(u 0) + u 1 ^ 2)
      (-(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
    have hp₀ := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := (0 : EuclideanSpace ℝ (Fin 2)))
    have hp₁ := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := (0 : EuclideanSpace ℝ (Fin 2)))
    refine (hp₀.fun_neg.fun_add (hp₁.pow 2)).congr_fderiv ?_
    ext v; simp
  have h₁ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ -2 * u 1)
      ((-2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
    have hp₁ := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := (0 : EuclideanSpace ℝ (Fin 2)))
    simpa using hp₁.const_mul (-2 : ℝ)
  have hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) M) 0 :=
    hasFDerivAt_euclidean_finTwo h₀ h₁
      (fun v ↦ by simp [M]) (fun v ↦ by simp [M])
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hf_c1 : ContDiff ℝ 1 f := by
    have hp₀ : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp₁ : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact contDiff_euclidean_finTwo (hp₀.neg.add (hp₁.pow 2)) (contDiff_const.mul hp₁)
  have hf_lip : LocallyLipschitzOn univ f := fun x _ ↦
    let ⟨K, U, hU, hK⟩ := (hf_c1.contDiffAt (x := x)).exists_lipschitzOnWith
    ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  refine ⟨isHyperbolicEquilibrium_of_hasFDerivAt_isHurwitzStable hf0 hf'
      ((Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr hM),
    isLocallyAsymptoticallyStable_euclidean_of_hasFDerivAt_matrix_isHurwitzStable hf0 hf' hM,
    isPositivelyInvariant_nonnegOrthant_of_inward_locallyLipschitz hf_lip fun y hy i hi ↦ ?_⟩
  fin_cases i
  · change y 0 = 0 at hi
    change -(y 0) + y 1 ^ 2 ≥ 0
    rw [hi]; positivity
  · change y 1 = 0 at hi
    change -2 * y 1 ≥ 0
    rw [hi]; norm_num

/-- **Unstable 2D witnesses (hyperbolic saddle vs. non-hyperbolic zero-eigenvalue source)**:
1. `g₁(x, y) = (x, -y + x^2)` has a hyperbolic equilibrium at `0` with eigenvalues `1, -1` and is
   not Lyapunov stable by Chetaev's theorem;
2. `g₂(x, y) = (x, -y^3)` has linearization `diag(1, 0)` (not hyperbolic due to the zero
   eigenvalue) yet is still not Lyapunov stable because of the positive eigenvalue `1`. -/
theorem indirectLyapunov_unstable_witnesses :
    let g₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u 0, -(u 1) + u 0 ^ 2]
    let g₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u 0, -(u 1 ^ 3)]
    (IsHyperbolicEquilibrium g₁ 0 ∧ ¬ IsLyapunovStable g₁ 0) ∧
      (¬ IsHyperbolicEquilibrium g₂ 0 ∧ ¬ IsLyapunovStable g₂ 0) := by
  intro g₁ g₂
  have hp₀_c1 : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp₁_c1 : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp₀_d := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := (0 : EuclideanSpace ℝ (Fin 2)))
  have hp₁_d := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := (0 : EuclideanSpace ℝ (Fin 2)))
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, -1]]
  have hg₁_d2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ -(u 1) + u 0 ^ 2)
      (-(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
    refine (hp₁_d.fun_neg.fun_add (hp₀_d.pow 2)).congr_fderiv ?_
    ext v; simp
  have hg₁_fderiv : HasFDerivAt g₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁) 0 :=
    hasFDerivAt_euclidean_finTwo hp₀_d hg₁_d2
      (fun v ↦ by simp [M₁]) (fun v ↦ by simp [M₁])
  have hg₁_0 : g₁ 0 = 0 := by ext i; fin_cases i <;> simp [g₁]
  have hg₁_c1 : ContDiffAt ℝ 1 g₁ 0 :=
    (contDiff_euclidean_finTwo hp₀_c1 (hp₁_c1.neg.add (hp₀_c1.pow 2))).contDiffAt
  have hM₁_hyp : M₁.IsSpectrallyHyperbolic := by
    rw [Matrix.isSpectrallyHyperbolic_iff]
    intro z hz
    rw [aeval_charpoly_diag_finTwo 1 (-1) z, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> norm_num
  have hM₁_pos : ∃ z : ℂ, Polynomial.aeval z M₁.charpoly = 0 ∧ 0 < z.re :=
    ⟨1, by rw [aeval_charpoly_diag_finTwo 1 (-1) 1]; norm_num, by norm_num⟩
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  have hg₂_fderiv : HasFDerivAt g₂ (Matrix.toEuclideanCLM (𝕜 := ℝ) M₂) 0 := by
    have hcube : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ -(u 1 ^ 3))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      refine (hp₁_d.pow 3).fun_neg.congr_fderiv ?_
      ext v; simp
    exact hasFDerivAt_euclidean_finTwo hp₀_d hcube
      (fun v ↦ by simp [M₂]) (fun v ↦ by simp [M₂])
  have hg₂_0 : g₂ 0 = 0 := by ext i; fin_cases i <;> simp [g₂]
  have hg₂_c1 : ContDiffAt ℝ 1 g₂ 0 :=
    (contDiff_euclidean_finTwo hp₀_c1 (hp₁_c1.pow 3).neg).contDiffAt
  have hM₂_not_hyp : ¬ M₂.IsSpectrallyHyperbolic := fun h ↦ by
    rw [Matrix.isSpectrallyHyperbolic_iff] at h
    have h0 := h 0 (by rw [aeval_charpoly_diag_finTwo 1 0 0]; simp)
    simp at h0
  have hM₂_pos : ∃ z : ℂ, Polynomial.aeval z M₂.charpoly = 0 ∧ 0 < z.re :=
    ⟨1, by rw [aeval_charpoly_diag_finTwo 1 0 1]; norm_num, by norm_num⟩
  refine ⟨⟨(isHyperbolicEquilibrium_euclidean_iff hg₁_0 hg₁_fderiv).mpr hM₁_hyp,
      not_isLyapunovStable_euclidean_of_contDiffAt_matrix_exists_re_pos
        hg₁_0 hg₁_c1 hg₁_fderiv hM₁_pos⟩,
    ⟨fun h ↦ hM₂_not_hyp ((isHyperbolicEquilibrium_euclidean_iff hg₂_0 hg₂_fderiv).mp h),
      not_isLyapunovStable_euclidean_of_contDiffAt_matrix_exists_re_pos
        hg₂_0 hg₂_c1 hg₂_fderiv hM₂_pos⟩⟩

/-- **Sharpness witness for inwardness / `(C1)` orthant invariance**: the linear affine field
`h(x, y) = (-x - 1, -y)` violates `(C1)` (and boundary inwardness at `(0, 0)`) and drives the
trajectory `t ↦ (e^{-t} - 1, 0)` out of `nonnegOrthant (Fin 2)` for all `t > 0`. -/
theorem not_isPositivelyInvariant_nonnegOrthant_witness :
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![-(u 0) - 1, -(u 1)]
    (∀ α : ℝ, ¬ ∀ y ∈ nonnegOrthant (Fin 2), ∀ i, 0 ≤ h y i + α * y i) ∧
      ¬ IsPositivelyInvariant h (nonnegOrthant (Fin 2)) := by
  intro h
  refine ⟨fun α hc1 ↦ ?_, fun hinv ↦ ?_⟩
  · have h0 := hc1 0 (zero_mem_nonnegOrthant (Fin 2)) 0
    simp only [h, PiLp.zero_apply, neg_zero, zero_sub, Matrix.cons_val_zero, mul_zero,
      add_zero] at h0
    linarith
  · let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.exp (-t) - 1, 0]
    have hx0 : x 0 ∈ nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> simp [x]
    have hx_sol : IsGlobalForwardODESol h univ (x 0) x :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
        let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
        have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.exp (-s) - 1, (0 : ℝ)])
            ![-Real.exp (-t), 0] t := by
          rw [hasDerivAt_pi]
          intro i; fin_cases i
          · simpa using ((hasDerivAt_id t).neg.exp.sub_const (1 : ℝ)).congr_deriv (by simp)
          · simpa using hasDerivAt_const t (0 : ℝ)
        have hd := (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt
          t hpi
        refine hd.hasDerivWithinAt.congr_deriv ?_
        ext i; fin_cases i
        · simp [x, h, e]
        · simp [x, h, e]⟩
    have hx1 := hinv x hx_sol hx0 1 zero_le_one 0
    have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [x, Matrix.cons_val_zero] at hx1
    linarith

end Witnesses

end ODE

end
