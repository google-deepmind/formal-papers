module

public import PaperLib.Analysis.Distribution.TemperedSupport
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Smooth Functions, Distributions, and Single-Layer Functionals on the Unit Sphere

This module develops the locally convex space `SphereTestFunction E` (`𝓓(S^{d-1})`) of smooth
complex-valued functions on `Metric.sphere (0 : E) 1`, its dual `SphereDistribution E`
(`𝓓'(S^{d-1})`), single-layer tempered distributions `TemperedDistribution.IsSingleLayer`, radial
Hadamard factorization, quadratic/logarithmic division characterizations, and smooth log quotients.

## Main declarations

* `sphereCutoff`, `IsSphereCutoff`: canonical radial annulus cutoff around `Metric.sphere 0 1` and
  general cutoff predicate.
* `sphereRadialExtend`, `SphereTestFunction`, `sphereTestSeminorm`, `SphereTestFunction.extendCLM`,
  `SchwartzMap.restrictToSphereCLM`, `SphereTestFunction.extendWithCLM`: smooth radial extension,
  the locally convex space `𝓓(S^{d-1})`, topological embedding into `𝓢(E, ℂ)`, and cutoff
  independence.
* `SphereDistribution`, `SphereDistribution.toTemperedDistribution`,
  `TemperedDistribution.IsSingleLayer`: sphere distributions, injective pushforward to `𝓢'(E, ℂ)`,
  and equivalence criteria for single-layer distributions.
* `radialQuotient`, `Real.subOneDivLog`, `Real.invLogSubInvSubOne`: smooth radial Hadamard quotient
  away from `0` and smooth logarithmic quotients on `(0, ∞)` and `[0, ∞)`.
* `TemperedDistribution.isSingleLayer_iff_smulLeftCLM_normSq_sub_one_eq_zero`,
  `SchwartzMap.logNormSqCutoffMul`,
  `TemperedDistribution.isSingleLayer_iff_forall_logNormSqCutoffMul_eq_zero`,
  `TemperedDistribution.isSingleLayer_integral_ball_radialProj`: division characterizations,
  weighted radial-projection ball integrals, and non-vacuity/sharpness witnesses.

## References

* David Lee, *Fundamental Solutions of the Logarithmic Laplacian: An Approach via the Division
  Problem*, arXiv:2506.20121 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### Smooth radial annulus cutoff around the unit sphere -/

section Cutoff

/-- Canonical 1D smooth bump around `1` with inner radius `1 / 4` and outer radius `1 / 2`. -/
def sphereBump1D : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Canonical smooth radial cutoff supported in `{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 / 2}` and equal
to `1` on `{ξ | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}`, in particular equal to `1` on `Metric.sphere 0 1`. -/
def sphereCutoff (E : Type*) [NormedAddCommGroup E] (ξ : E) : ℝ := sphereBump1D ‖ξ‖

/-- Definitional unfolding of `sphereCutoff`. -/
theorem sphereCutoff_def (E : Type*) [NormedAddCommGroup E] (ξ : E) :
    sphereCutoff E ξ = sphereBump1D ‖ξ‖ := rfl

section NormedAddCommGroup
variable {E : Type*} [NormedAddCommGroup E]

/-- `sphereCutoff E` is pointwise nonnegative. -/
theorem sphereCutoff_nonneg (ξ : E) : 0 ≤ sphereCutoff E ξ := sphereBump1D.nonneg

/-- `sphereCutoff E` is bounded above by `1`. -/
theorem sphereCutoff_le_one (ξ : E) : sphereCutoff E ξ ≤ 1 := sphereBump1D.le_one

/-- `sphereCutoff E` depends only on the norm `‖ξ‖`. -/
theorem sphereCutoff_eq_of_norm_eq {ξ η : E} (h : ‖ξ‖ = ‖η‖) :
    sphereCutoff E ξ = sphereCutoff E η := by simp [sphereCutoff_def, h]

/-- `sphereCutoff E ξ = 1` whenever `‖ξ‖ ∈ [3 / 4, 5 / 4]`. -/
theorem sphereCutoff_eq_one_of_norm_mem_Icc {ξ : E} (h₁ : 3 / 4 ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 5 / 4) :
    sphereCutoff E ξ = 1 :=
  sphereBump1D.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;>
      linarith [show sphereBump1D.rIn = 1 / 4 by rfl])

@[simp, grind =]
theorem sphereCutoff_eq_one_of_norm_eq_one {ξ : E} (hξ : ‖ξ‖ = 1) : sphereCutoff E ξ = 1 :=
  sphereCutoff_eq_one_of_norm_mem_Icc (by linarith) (by linarith)

/-- `sphereCutoff E` equals `1` at every point on `Metric.sphere (0 : E) 1`. -/
theorem sphereCutoff_eq_one_of_mem_sphere {ξ : E} (hξ : ξ ∈ Metric.sphere (0 : E) 1) :
    sphereCutoff E ξ = 1 := sphereCutoff_eq_one_of_norm_eq_one (by simpa using hξ)

/-- `sphereCutoff E` vanishes inside `Metric.closedBall (0 : E) (1 / 2)`. -/
theorem sphereCutoff_eq_zero_of_norm_le {ξ : E} (hξ : ‖ξ‖ ≤ 1 / 2) : sphereCutoff E ξ = 0 :=
  sphereBump1D.zero_of_le_dist (by
    rw [Real.dist_eq, show sphereBump1D.rOut = 1 / 2 by rfl, abs_of_nonpos (by linarith)]; linarith)

/-- `sphereCutoff E` vanishes on `{ξ : E | 3 / 2 ≤ ‖ξ‖}`. -/
theorem sphereCutoff_eq_zero_of_le_norm {ξ : E} (hξ : 3 / 2 ≤ ‖ξ‖) : sphereCutoff E ξ = 0 :=
  sphereBump1D.zero_of_le_dist (by
    rw [Real.dist_eq, show sphereBump1D.rOut = 1 / 2 by rfl, abs_of_nonneg (by linarith)]; linarith)

/-- The topological support of `sphereCutoff E` lies in `{ξ : E | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 / 2}`. -/
theorem tsupport_sphereCutoff_subset_annulus :
    tsupport (sphereCutoff E) ⊆ {ξ : E | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 / 2} := by
  refine closure_minimal (fun ξ hξ ↦ ?_) ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  by_contra hnot; rw [Set.mem_ofPred_eq, not_and_or, not_le, not_le] at hnot
  exact hnot.elim (fun h1 ↦ hξ (sphereCutoff_eq_zero_of_norm_le h1.le))
    fun h2 ↦ hξ (sphereCutoff_eq_zero_of_le_norm h2.le)

/-- The topological support of `sphereCutoff E` lies in `Metric.ball 0 2 \ {0}`. -/
theorem tsupport_sphereCutoff_subset : tsupport (sphereCutoff E) ⊆ Metric.ball (0 : E) 2 \ {0} :=
  tsupport_sphereCutoff_subset_annulus.trans fun _ hξ ↦
    ⟨mem_ball_zero_iff.mpr (by linarith [hξ.2]),
      fun h0 ↦ by rw [Set.mem_singleton_iff] at h0; subst h0; norm_num at hξ⟩
end NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `sphereCutoff E` is infinitely differentiable everywhere on `E`. -/
@[fun_prop]
theorem contDiff_sphereCutoff : ContDiff ℝ ∞ (sphereCutoff E) := by
  rw [contDiff_iff_contDiffAt]; intro ξ
  by_cases hξ : ξ = 0
  · subst hξ; exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) fun _ hη ↦
        sphereCutoff_eq_zero_of_norm_le (mem_ball_zero_iff.mp hη).le
  · exact (sphereBump1D.contDiffAt (n := ⊤)).comp ξ (contDiffAt_norm ℝ hξ)

/-- `sphereCutoff E` has compact support when `E` is finite-dimensional. -/
theorem hasCompactSupport_sphereCutoff [FiniteDimensional ℝ E] :
    HasCompactSupport (sphereCutoff E) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (3 / 2)) fun _ hξ ↦
    mem_closedBall_zero_iff.mpr (subset_closure.trans tsupport_sphereCutoff_subset_annulus hξ).2

/-- Predicate characterizing smooth compactly supported cutoffs on `E` supported in
`Metric.ball 0 2 \ {0}` and equal to `1` on `Metric.sphere 0 1`. -/
def IsSphereCutoff (Λ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ Λ ∧ HasCompactSupport Λ ∧ tsupport Λ ⊆ Metric.ball 0 2 \ {0} ∧
    ∀ ξ ∈ Metric.sphere (0 : E) 1, Λ ξ = 1

/-- Definitional unfolding of `IsSphereCutoff`. -/
theorem isSphereCutoff_def (Λ : E → ℝ) :
    IsSphereCutoff Λ ↔ ContDiff ℝ ∞ Λ ∧ HasCompactSupport Λ ∧
      tsupport Λ ⊆ Metric.ball 0 2 \ {0} ∧ ∀ ξ ∈ Metric.sphere (0 : E) 1, Λ ξ = 1 := Iff.rfl

@[simp, grind =]
theorem isSphereCutoff_iff (Λ : E → ℝ) :
    IsSphereCutoff Λ ↔ ContDiff ℝ ∞ Λ ∧ HasCompactSupport Λ ∧
      tsupport Λ ⊆ Metric.ball 0 2 \ {0} ∧ ∀ ξ ∈ Metric.sphere (0 : E) 1, Λ ξ = 1 := Iff.rfl

/-- `sphereCutoff E` satisfies `IsSphereCutoff` whenever `E` is finite-dimensional. -/
theorem isSphereCutoff_sphereCutoff [FiniteDimensional ℝ E] : IsSphereCutoff (sphereCutoff E) :=
  ⟨contDiff_sphereCutoff, hasCompactSupport_sphereCutoff, tsupport_sphereCutoff_subset,
    fun _ hξ ↦ sphereCutoff_eq_one_of_mem_sphere hξ⟩
end Cutoff

/-! ### Smooth radial extension and sphere test functions -/

section RadialExtend
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection `ξ ↦ ‖ξ‖⁻¹ • ξ` onto `Metric.sphere 0 1` (equal to `0` at `0`). -/
def radialProj (ξ : E) : E := ‖ξ‖⁻¹ • ξ

/-- For any nonzero `ξ : E`, `radialProj ξ` lies on the unit sphere `Metric.sphere (0 : E) 1`. -/
theorem radialProj_mem_sphere {ξ : E} (hξ : ξ ≠ 0) : radialProj ξ ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, radialProj, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]

/-- `radialProj` fixes every point on `Metric.sphere (0 : E) 1`. -/
theorem radialProj_of_mem_sphere {ξ : E} (hξ : ξ ∈ Metric.sphere (0 : E) 1) : radialProj ξ = ξ := by
  rw [Metric.mem_sphere, dist_zero_right] at hξ; simp [radialProj, hξ]

/-- `radialProj` is infinitely differentiable away from `0`. -/
theorem contDiffOn_radialProj : ContDiffOn ℝ ∞ (radialProj (E := E)) ({0}ᶜ) := fun _ hξ ↦
  (((contDiffAt_norm ℝ hξ).inv (norm_ne_zero_iff.mpr hξ)).smul contDiffAt_id).contDiffWithinAt

/-- Radial extension of `τ : Metric.sphere (0 : E) 1 → ℂ` via cutoff `Λ : E → ℝ`, vanishing at `0`
and equal to `(Λ ξ : ℂ) * τ ⟨‖ξ‖⁻¹ • ξ, _⟩` for `ξ ≠ 0`. -/
def sphereRadialExtend (Λ : E → ℝ) (τ : Metric.sphere (0 : E) 1 → ℂ) (ξ : E) : ℂ :=
  (Λ ξ : ℂ) * Function.extend Subtype.val τ (0 : E → ℂ) (‖ξ‖⁻¹ • ξ)

/-- Definitional unfolding of `sphereRadialExtend`. -/
theorem sphereRadialExtend_def (Λ : E → ℝ) (τ : Metric.sphere (0 : E) 1 → ℂ) (ξ : E) :
    sphereRadialExtend Λ τ ξ =
      (Λ ξ : ℂ) * Function.extend Subtype.val τ (0 : E → ℂ) (‖ξ‖⁻¹ • ξ) := rfl

@[simp, grind =]
theorem sphereRadialExtend_zero (Λ : E → ℝ) (τ : Metric.sphere (0 : E) 1 → ℂ) :
    sphereRadialExtend Λ τ 0 = 0 := by
  rw [sphereRadialExtend_def, norm_zero, smul_zero,
    Function.extend_apply' τ (0 : E → ℂ) 0 (by simp)]; simp

@[simp]
theorem sphereRadialExtend_of_ne (Λ : E → ℝ) (τ : Metric.sphere (0 : E) 1 → ℂ) {ξ : E}
    (hξ : ξ ≠ 0) :
    sphereRadialExtend Λ τ ξ = (Λ ξ : ℂ) * τ ⟨‖ξ‖⁻¹ • ξ, radialProj_mem_sphere hξ⟩ := by
  rw [sphereRadialExtend_def]; congr 1
  exact Subtype.val_injective.extend_apply τ (0 : E → ℂ) ⟨‖ξ‖⁻¹ • ξ, radialProj_mem_sphere hξ⟩

/-- On `Metric.sphere (0 : E) 1`, `sphereRadialExtend Λ τ` equals `τ` whenever `Λ = 1` there. -/
theorem sphereRadialExtend_of_mem_sphere {Λ : E → ℝ} (hΛ : ∀ ξ ∈ Metric.sphere (0 : E) 1, Λ ξ = 1)
    (τ : Metric.sphere (0 : E) 1 → ℂ) {ξ : E} (hξ : ξ ∈ Metric.sphere (0 : E) 1) :
    sphereRadialExtend Λ τ ξ = τ ⟨ξ, hξ⟩ := by
  have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
  simpa [hne, hΛ ξ hξ] using congrArg τ (Subtype.ext (radialProj_of_mem_sphere hξ))

/-- Additivity of `sphereRadialExtend Λ` in the spherical function `τ`. -/
theorem sphereRadialExtend_add (Λ : E → ℝ) (τ₁ τ₂ : Metric.sphere (0 : E) 1 → ℂ) (ξ : E) :
    sphereRadialExtend Λ (τ₁ + τ₂) ξ = sphereRadialExtend Λ τ₁ ξ + sphereRadialExtend Λ τ₂ ξ := by
  by_cases hξ : ξ = 0 <;> simp [hξ, mul_add]

/-- `ℂ`-homogeneity of `sphereRadialExtend Λ` in the spherical function `τ`. -/
theorem sphereRadialExtend_smul (Λ : E → ℝ) (c : ℂ) (τ : Metric.sphere (0 : E) 1 → ℂ) (ξ : E) :
    sphereRadialExtend Λ (c • τ) ξ = c * sphereRadialExtend Λ τ ξ := by
  by_cases hξ : ξ = 0 <;> simp [hξ, mul_left_comm]

/-- `sphereRadialExtend Λ` maps the zero function on the sphere to `0`. -/
theorem sphereRadialExtend_zero_fun (Λ : E → ℝ) (ξ : E) :
    sphereRadialExtend Λ (0 : Metric.sphere (0 : E) 1 → ℂ) ξ = 0 := by
  by_cases hξ : ξ = 0 <;> simp [hξ]

/-- The topological support of `sphereRadialExtend Λ τ` is contained in `tsupport Λ`. -/
theorem tsupport_sphereRadialExtend_subset (Λ : E → ℝ) (τ : Metric.sphere (0 : E) 1 → ℂ) :
    tsupport (sphereRadialExtend Λ τ) ⊆ tsupport Λ := by
  refine closure_minimal (fun ξ hξ ↦ subset_closure fun hΛ0 ↦ hξ ?_) isClosed_closure
  by_cases h0 : ξ = 0 <;> simp [h0, hΛ0]

/-- `sphereRadialExtend Λ τ` has compact support whenever `Λ` has compact support. -/
theorem hasCompactSupport_sphereRadialExtend {Λ : E → ℝ} (hΛ : HasCompactSupport Λ)
    (τ : Metric.sphere (0 : E) 1 → ℂ) : HasCompactSupport (sphereRadialExtend Λ τ) :=
  hΛ.mono' (subset_closure.trans (tsupport_sphereRadialExtend_subset Λ τ))

private theorem sphereRadialExtend_eq_smul_comp_radialProj {Λ Λ₀ : E → ℝ}
    (hΛ₀ : ∀ ξ ∈ Metric.sphere (0 : E) 1, Λ₀ ξ = 1) (τ : Metric.sphere (0 : E) 1 → ℂ) (ξ : E) :
    sphereRadialExtend Λ τ ξ = (Λ ξ : ℂ) * sphereRadialExtend Λ₀ τ (radialProj ξ) := by
  by_cases hξ : ξ = 0
  · simp [hξ, radialProj]
  · rw [sphereRadialExtend_of_ne Λ τ hξ,
      sphereRadialExtend_of_mem_sphere hΛ₀ τ (radialProj_mem_sphere hξ)]; rfl

private theorem contDiff_smul_comp_radialProj {Λ : E → ℝ} (hΛ : ContDiff ℝ ∞ Λ)
    (hΛ_supp : tsupport Λ ⊆ Metric.ball (0 : E) 2 \ {0}) {g : E → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun ξ : E ↦ (Λ ξ : ℂ) * g (radialProj ξ)) := by
  rw [contDiff_iff_contDiffAt]; intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isClosed_closure.isOpen_compl.mem_nhds fun h ↦ (hΛ_supp h).2 rfl)
      fun η hη ↦ by simp [image_eq_zero_of_notMem_tsupport hη])
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hΛ.contDiffAt).mul
      (hg.contDiffAt.comp ξ (contDiffOn_radialProj.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)))

private theorem exists_bound_on_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, f x ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨x₀, -, hx₀⟩ := hK.exists_isMaxOn hne hf
    exact ⟨max 0 (f x₀), le_max_left _ _, fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)⟩

private theorem exists_bound_iteratedFDeriv_smul_comp_radialProj
    {Λ : E → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (hΛ_comp : HasCompactSupport Λ)
    (hΛ_supp : tsupport Λ ⊆ Metric.ball (0 : E) 2 \ {0}) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : E → ℂ}, ContDiff ℝ ∞ g → ∀ {M : ℝ}, 0 ≤ M →
      (∀ i ≤ m, ∀ η ∈ Metric.sphere (0 : E) 1, ‖iteratedFDeriv ℝ i g η‖ ≤ M) →
      ∀ ξ : E, ‖iteratedFDeriv ℝ m (fun η : E ↦ (Λ η : ℂ) * g (radialProj η)) ξ‖ ≤ C * M := by
  have hΛC : ContDiff ℝ ∞ (fun η : E ↦ (Λ η : ℂ)) := Complex.ofRealCLM.contDiff.comp hΛ
  choose B hB_nonneg hB using fun j : ℕ ↦ exists_bound_on_compact hΛ_comp
    ((hΛC.continuous_iteratedFDeriv (hm := mod_cast le_top) :
      Continuous (iteratedFDeriv ℝ j _)).norm.continuousOn)
  choose Dj _ hDj using fun j : ℕ ↦ exists_bound_on_compact hΛ_comp
    (((contDiffOn_radialProj.continuousOn_iteratedFDerivWithin (m := j)
      (mod_cast le_top) isOpen_compl_singleton.uniqueDiffOn).norm).mono fun _ hξ ↦ (hΛ_supp hξ).2)
  let S : Finset ℝ := insert 1 ((Finset.Icc 1 m).image Dj)
  let D : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hD1 : 1 ≤ D := Finset.le_max' S 1 (Finset.mem_insert_self _ _)
  let C : ℝ := ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℝ) * B j * (((m - j).factorial : ℝ) * D ^ (m - j))
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by have := hB_nonneg j; positivity
  refine ⟨C, hC0, fun {g} hg {M} hM0 hM ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ tsupport Λ
  · have hξ0 : ξ ∈ ({0}ᶜ : Set E) := (hΛ_supp hξ).2
    rw [← iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton hξ0]
    refine (norm_iteratedFDerivWithin_mul_le hΛC.contDiffOn
      (hg.contDiffOn.comp contDiffOn_radialProj (Set.mapsTo_univ _ _))
      isOpen_compl_singleton.uniqueDiffOn hξ0 (mod_cast le_top)).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : ‖iteratedFDerivWithin ℝ j (fun η : E ↦ (Λ η : ℂ)) ({0}ᶜ) ξ‖ ≤ B j := by
      rw [iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton hξ0]; exact hB j ξ hξ
    have h2 : ‖iteratedFDerivWithin ℝ (m - j) (g ∘ radialProj) ({0}ᶜ) ξ‖ ≤
        ((m - j).factorial : ℝ) * M * D ^ (m - j) := by
      refine norm_iteratedFDerivWithin_comp_le hg.contDiffOn contDiffOn_radialProj (by simp)
        uniqueDiffOn_univ isOpen_compl_singleton.uniqueDiffOn (Set.mapsTo_univ _ _) hξ0
        (fun i hi ↦ ?_) fun i hi1 him ↦ ((hDj i ξ hξ).trans
          (Finset.le_max' S (Dj i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Dj
            (Finset.mem_Icc.mpr ⟨hi1, him.trans (Nat.sub_le m j)⟩))))).trans
            (le_self_pow₀ hD1 (Nat.ne_of_gt hi1))
      rw [iteratedFDerivWithin_univ]
      exact hM i (hi.trans (Nat.sub_le m j)) _ (radialProj_mem_sphere hξ0)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j))).trans_eq (by ring)
  · have hzero : (fun η : E ↦ (Λ η : ℂ) * g (radialProj η)) =ᶠ[𝓝 ξ] 0 :=
      Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hξ) fun η hη ↦ by
        simp [image_eq_zero_of_notMem_tsupport hη]
    rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds]
    cases m <;> simp [mul_nonneg hC0 hM0]

end RadialExtend

section SphereTestFunction

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The space `𝓓(S^{d-1})` of smooth complex-valued functions on the unit sphere
`Metric.sphere (0 : E) 1`, defined as those functions whose radial extension with the canonical
annulus cutoff `sphereCutoff E` is infinitely differentiable on `E`. -/
structure SphereTestFunction where
  /-- The underlying function on the unit sphere `Metric.sphere (0 : E) 1`. Use coercion instead. -/
  protected toFun : Metric.sphere (0 : E) 1 → ℂ
  /-- Smoothness of the canonical radial extension on `E`. -/
  protected smooth' : ContDiff ℝ ∞ (sphereRadialExtend (sphereCutoff E) toFun)

end SphereTestFunction

namespace SphereTestFunction
section Basic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Function-like coercion from `SphereTestFunction E` to `Metric.sphere (0 : E) 1 → ℂ`. -/
instance instFunLike : FunLike (SphereTestFunction E) (Metric.sphere (0 : E) 1) ℂ where
  coe τ := τ.toFun
  coe_injective τ₁ τ₂ h := by cases τ₁; cases τ₂; congr

@[ext]
theorem ext {τ₁ τ₂ : SphereTestFunction E} (h : ∀ ξ : Metric.sphere (0 : E) 1, τ₁ ξ = τ₂ ξ) :
    τ₁ = τ₂ := DFunLike.ext τ₁ τ₂ h

/-- Smoothness of the canonical radial extension of `τ : SphereTestFunction E`. -/
@[fun_prop]
theorem contDiff_sphereRadialExtend (τ : SphereTestFunction E) :
    ContDiff ℝ ∞ (sphereRadialExtend (sphereCutoff E) τ) := τ.smooth'

/-- Every `τ : SphereTestFunction E` is continuous on the unit sphere. -/
@[continuity, fun_prop]
protected theorem continuous (τ : SphereTestFunction E) : Continuous τ :=
  (τ.contDiff_sphereRadialExtend.continuous.comp continuous_subtypeVal).congr fun ⟨_, hξ⟩ ↦
    sphereRadialExtend_of_mem_sphere (fun _ ↦ sphereCutoff_eq_one_of_mem_sphere) τ hξ

/-- Continuous-map-class instance for `SphereTestFunction E`. -/
instance instContinuousMapClass :
    ContinuousMapClass (SphereTestFunction E) (Metric.sphere (0 : E) 1) ℂ :=
  ⟨SphereTestFunction.continuous⟩

/-- Zero element of `SphereTestFunction E`. -/
instance instZero : Zero (SphereTestFunction E) := ⟨⟨0, by
  convert contDiff_const (c := (0 : ℂ)) using 1; ext ξ; exact sphereRadialExtend_zero_fun _ ξ⟩⟩

/-- Default `0` element of `SphereTestFunction E`. -/
instance instInhabited : Inhabited (SphereTestFunction E) := ⟨0⟩

/-- Pointwise evaluation of `0 : SphereTestFunction E`. -/
instance instIsZeroApply : IsZeroApply (SphereTestFunction E) where

/-- Pointwise addition on `SphereTestFunction E`. -/
instance instAdd : Add (SphereTestFunction E) := ⟨fun τ₁ τ₂ ↦ ⟨τ₁ + τ₂, by
  convert τ₁.contDiff_sphereRadialExtend.add τ₂.contDiff_sphereRadialExtend using 1
  ext ξ; exact sphereRadialExtend_add _ _ _ ξ⟩⟩

/-- Pointwise evaluation of addition on `SphereTestFunction E`. -/
instance instIsAddApply : IsAddApply (SphereTestFunction E) where

/-- Pointwise negation on `SphereTestFunction E`. -/
instance instNeg : Neg (SphereTestFunction E) := ⟨fun τ ↦ ⟨-τ, by
  convert τ.contDiff_sphereRadialExtend.neg using 1
  ext ξ; by_cases hξ : ξ = 0 <;> simp [hξ]⟩⟩

/-- Pointwise evaluation of negation on `SphereTestFunction E`. -/
instance instIsNegApply : IsNegApply (SphereTestFunction E) where

/-- Pointwise subtraction on `SphereTestFunction E`. -/
instance instSub : Sub (SphereTestFunction E) := ⟨fun τ₁ τ₂ ↦ ⟨τ₁ - τ₂, by
  convert τ₁.contDiff_sphereRadialExtend.sub τ₂.contDiff_sphereRadialExtend using 1
  ext ξ; by_cases hξ : ξ = 0 <;> simp [hξ, mul_sub]⟩⟩

/-- Pointwise evaluation of subtraction on `SphereTestFunction E`. -/
instance instIsSubApply : IsSubApply (SphereTestFunction E) where

/-- Pointwise `ℕ`-scalar multiplication on `SphereTestFunction E`. -/
instance instNSMul : SMul ℕ (SphereTestFunction E) := ⟨fun n τ ↦ ⟨n • ⇑τ, by
  convert τ.contDiff_sphereRadialExtend.const_smul n using 1
  ext ξ; by_cases hξ : ξ = 0 <;> simp [hξ, nsmul_eq_mul, mul_left_comm]⟩⟩

/-- Pointwise evaluation of `ℕ`-scalar multiplication on `SphereTestFunction E`. -/
instance instIsNSMulApply : IsSMulApply ℕ (SphereTestFunction E) where

/-- Pointwise `ℤ`-scalar multiplication on `SphereTestFunction E`. -/
instance instZSMul : SMul ℤ (SphereTestFunction E) := ⟨fun n τ ↦ ⟨n • ⇑τ, by
  convert τ.contDiff_sphereRadialExtend.const_smul n using 1
  ext ξ; by_cases hξ : ξ = 0 <;> simp [hξ, zsmul_eq_mul, mul_left_comm]⟩⟩

/-- Pointwise evaluation of `ℤ`-scalar multiplication on `SphereTestFunction E`. -/
instance instIsZSMulApply : IsSMulApply ℤ (SphereTestFunction E) where

/-- Additive commutative group structure on `SphereTestFunction E`. -/
instance instAddCommGroup : AddCommGroup (SphereTestFunction E) :=
  fast_instance% FunLike.addCommGroup

/-- Pointwise `𝕜`-scalar multiplication on `SphereTestFunction E`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [SMulCommClass 𝕜 ℂ ℂ] : SMul 𝕜 (SphereTestFunction E) := ⟨fun c τ ↦ ⟨c • ⇑τ, by
  convert τ.contDiff_sphereRadialExtend.const_smul c using 1
  ext ξ; by_cases hξ : ξ = 0 <;> simp [hξ, mul_smul_comm]⟩⟩

/-- Pointwise evaluation of `𝕜`-scalar multiplication on `SphereTestFunction E`. -/
instance instIsSMulApply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [SMulCommClass 𝕜 ℂ ℂ] : IsSMulApply 𝕜 (SphereTestFunction E) where

/-- `𝕜`-module structure on `SphereTestFunction E`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [SMulCommClass 𝕜 ℂ ℂ] : Module 𝕜 (SphereTestFunction E) := fast_instance% FunLike.module

/-- Compatibility of `ℝ`- and `ℂ`-scalar multiplication on `SphereTestFunction E`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (SphereTestFunction E) := FunLike.isScalarTower

/-- Commutativity of `ℝ`- and `ℂ`-scalar multiplication on `SphereTestFunction E`. -/
instance instSMulCommClass : SMulCommClass ℝ ℂ (SphereTestFunction E) := FunLike.smulCommClass

private theorem schwartz_seminorm_le_two_pow_of_tsupport_ball
    {f : 𝓢(E, ℂ)} (hf : tsupport (f : E → ℂ) ⊆ Metric.ball (0 : E) 2) (k m : ℕ) :
    SchwartzMap.seminorm ℂ k m f ≤ 2 ^ k * SchwartzMap.seminorm ℂ 0 m f := by
  refine SchwartzMap.seminorm_le_bound ℂ k m f (by positivity) fun ξ ↦ ?_
  by_cases hξ : ξ ∈ Metric.ball (0 : E) 2
  · refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hξ).le k)
      (by simpa using f.le_seminorm ℂ 0 m ξ) (norm_nonneg _) (by positivity)
  · have h0 : iteratedFDeriv ℝ m (f : E → ℂ) ξ = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hf (tsupport_iteratedFDeriv_subset m hm))
    rw [h0, norm_zero, mul_zero]; exact mul_nonneg (by positivity) (apply_nonneg _ _)

end Basic

section SeminormsAndTopology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def extendSchwartz (τ : SphereTestFunction E) : 𝓢(E, ℂ) :=
  (hasCompactSupport_sphereRadialExtend hasCompactSupport_sphereCutoff τ).toSchwartzMap
    τ.contDiff_sphereRadialExtend

@[simp]
private theorem extendSchwartz_apply (τ : SphereTestFunction E) (ξ : E) :
    extendSchwartz τ ξ = sphereRadialExtend (sphereCutoff E) τ ξ :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private theorem tsupport_extendSchwartz_subset (τ : SphereTestFunction E) :
    tsupport (extendSchwartz τ : E → ℂ) ⊆ Metric.ball (0 : E) 2 \ {0} :=
  (tsupport_sphereRadialExtend_subset (sphereCutoff E) τ).trans tsupport_sphereCutoff_subset

private theorem norm_iteratedFDeriv_extendSchwartz_le_seminorm (τ : SphereTestFunction E)
    (m : ℕ) (ξ : E) :
    ‖iteratedFDeriv ℝ m (sphereRadialExtend (sphereCutoff E) τ) ξ‖ ≤
      SchwartzMap.seminorm ℂ 0 m (extendSchwartz τ) := by
  simpa [funext (extendSchwartz_apply τ)] using (extendSchwartz τ).le_seminorm ℂ 0 m ξ

private theorem biSup_ball_norm_iteratedFDeriv_eq_seminorm (τ : SphereTestFunction E) (m : ℕ) :
    (⨆ ξ ∈ Metric.ball (0 : E) 2,
      ‖iteratedFDeriv ℝ m (sphereRadialExtend (sphereCutoff E) τ) ξ‖) =
      SchwartzMap.seminorm ℂ 0 m (extendSchwartz τ) := by
  have hS := norm_iteratedFDeriv_extendSchwartz_le_seminorm τ m
  have hcoe : (extendSchwartz τ : E → ℂ) = _ := funext (extendSchwartz_apply τ)
  have hb : BddAbove (Set.range fun ξ ↦ ⨆ (_ : ξ ∈ Metric.ball (0 : E) 2),
      ‖iteratedFDeriv ℝ m (sphereRadialExtend (sphereCutoff E) τ) ξ‖) :=
    ⟨SchwartzMap.seminorm ℂ 0 m (extendSchwartz τ), by
      rintro _ ⟨ξ, rfl⟩; by_cases hξ : ξ ∈ Metric.ball 0 2 <;> simp [hξ, hS ξ, apply_nonneg]⟩
  have hnonneg : 0 ≤ ⨆ ξ ∈ Metric.ball (0 : E) 2,
      ‖iteratedFDeriv ℝ m (sphereRadialExtend (sphereCutoff E) τ) ξ‖ :=
    (norm_nonneg _).trans (by simpa [Metric.mem_ball_self two_pos] using le_ciSup hb 0)
  refine le_antisymm
    (ciSup_le fun ξ ↦ by by_cases hξ : ξ ∈ Metric.ball (0 : E) 2 <;> simp [hξ, hS ξ, apply_nonneg])
    (SchwartzMap.seminorm_le_bound ℂ 0 m _ hnonneg fun ξ ↦ ?_)
  simp only [pow_zero, one_mul, hcoe]
  by_cases hξ : ξ ∈ Metric.ball (0 : E) 2
  · simpa [hξ] using le_ciSup hb ξ
  · rw [← hcoe, image_eq_zero_of_notMem_tsupport fun hm ↦
      hξ (tsupport_extendSchwartz_subset τ (tsupport_iteratedFDeriv_subset m hm)).1, norm_zero]
    exact hnonneg

/-- The `m`-th `C^m` supremum seminorm on `SphereTestFunction E`, given by
`⨆ ξ ∈ Metric.ball 0 2, ‖iteratedFDeriv ℝ m (sphereRadialExtend (sphereCutoff E) τ) ξ‖`. -/
def sphereTestSeminorm : SeminormFamily ℂ (SphereTestFunction E) ℕ := fun m ↦
  (SchwartzMap.seminorm ℂ 0 m).comp ({
    toFun := fun τ ↦ (hasCompactSupport_sphereRadialExtend hasCompactSupport_sphereCutoff
      τ).toSchwartzMap τ.contDiff_sphereRadialExtend
    map_add' := fun _ _ ↦ SchwartzMap.ext (sphereRadialExtend_add (sphereCutoff E) _ _)
    map_smul' := fun _ _ ↦ SchwartzMap.ext fun _ ↦ by
      simp [HasCompactSupport.toSchwartzMap_toFun, sphereRadialExtend_smul] } :
    SphereTestFunction E →ₗ[ℂ] 𝓢(E, ℂ))

@[simp, grind =]
theorem sphereTestSeminorm_apply (m : ℕ) (τ : SphereTestFunction E) :
    sphereTestSeminorm m τ = ⨆ ξ ∈ Metric.ball (0 : E) 2,
      ‖iteratedFDeriv ℝ m (sphereRadialExtend (sphereCutoff E) τ) ξ‖ :=
  (biSup_ball_norm_iteratedFDeriv_eq_seminorm τ m).symm

private theorem sphereTestSeminorm_eq_seminorm_extendSchwartz (m : ℕ) (τ : SphereTestFunction E) :
    sphereTestSeminorm m τ = SchwartzMap.seminorm ℂ 0 m (extendSchwartz τ) := rfl

/-- Pointwise bound `‖τ ⟨ξ, hξ⟩‖ ≤ sphereTestSeminorm 0 τ` on `Metric.sphere (0 : E) 1`. -/
theorem norm_apply_le_sphereTestSeminorm (τ : SphereTestFunction E)
    {ξ : E} (hξ : ξ ∈ Metric.sphere (0 : E) 1) : ‖τ ⟨ξ, hξ⟩‖ ≤ sphereTestSeminorm 0 τ := by
  simpa [sphereRadialExtend_of_mem_sphere (fun _ ↦ sphereCutoff_eq_one_of_mem_sphere) τ hξ,
    ← sphereTestSeminorm_eq_seminorm_extendSchwartz] using (extendSchwartz τ).norm_le_seminorm ℂ ξ

/-- The locally convex topology on `SphereTestFunction E` induced by `sphereTestSeminorm`. -/
instance instTopologicalSpace : TopologicalSpace (SphereTestFunction E) :=
  (sphereTestSeminorm (E := E)).moduleFilterBasis.topology'

/-- The topology on `SphereTestFunction E` is generated by `sphereTestSeminorm`. -/
theorem withSeminorms_sphereTestSeminorm : WithSeminorms (sphereTestSeminorm (E := E)) := ⟨rfl⟩

/-- The topology on `SphereTestFunction E` is also generated by the `ℝ`-restricted seminorms. -/
theorem withSeminorms_sphereTestSeminorm_real :
    WithSeminorms (fun m ↦ (sphereTestSeminorm (E := E) m).restrictScalars ℝ) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  exact (SeminormFamily.withSeminorms_iff_nhds_eq_iInf
    (sphereTestSeminorm (E := E))).mp withSeminorms_sphereTestSeminorm

/-- Topological additive group structure on `SphereTestFunction E`. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SphereTestFunction E) :=
  (sphereTestSeminorm (E := E)).addGroupFilterBasis.isTopologicalAddGroup

/-- Uniform space structure on `SphereTestFunction E`. -/
instance instUniformSpace : UniformSpace (SphereTestFunction E) :=
  fast_instance% (sphereTestSeminorm (E := E)).addGroupFilterBasis.uniformSpace

/-- Uniform additive group structure on `SphereTestFunction E`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (SphereTestFunction E) :=
  (sphereTestSeminorm (E := E)).addGroupFilterBasis.isUniformAddGroup

/-- Continuity of `ℂ`-scalar multiplication on `SphereTestFunction E`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (SphereTestFunction E) :=
  (sphereTestSeminorm (E := E)).moduleFilterBasis.continuousSMul

/-- Continuity of `ℝ`-scalar multiplication on `SphereTestFunction E`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (SphereTestFunction E) := by
  rw [withSeminorms_sphereTestSeminorm_real.withSeminorms_eq]
  exact (SeminormFamily.moduleFilterBasis _).continuousSMul

/-- Real locally convex space structure on `SphereTestFunction E`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SphereTestFunction E) :=
  WithSeminorms.toLocallyConvexSpace (withSeminorms_sphereTestSeminorm_real (E := E))

/-- `T₁` separation on `SphereTestFunction E`. -/
instance instT1Space : T1Space (SphereTestFunction E) := by
  refine WithSeminorms.T1_of_separating withSeminorms_sphereTestSeminorm fun τ hτ ↦ ?_
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Metric.sphere (0 : E) 1, τ ξ ≠ 0 := by
    by_contra h; push Not at h; exact hτ (SphereTestFunction.ext h)
  exact ⟨0, ne_of_gt (lt_of_lt_of_le (norm_pos_iff.mpr hξ)
    (norm_apply_le_sphereTestSeminorm τ ξ.property))⟩

/-- Hausdorff (`T₂`) separation on `SphereTestFunction E`. -/
instance instT2Space : T2Space (SphereTestFunction E) := inferInstance

end SeminormsAndTopology
end SphereTestFunction

namespace SchwartzMap
section RestrictToSphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sphereRadialExtend_restrict (φ : 𝓢(E, ℂ)) :
    sphereRadialExtend (sphereCutoff E) (fun ξ : Metric.sphere (0 : E) 1 ↦ φ ξ.val) =
      fun ξ : E ↦ (sphereCutoff E ξ : ℂ) * φ (radialProj ξ) := by
  ext ξ; by_cases hξ : ξ = 0
  · subst hξ; simp [sphereCutoff_eq_zero_of_norm_le (by norm_num : ‖(0 : E)‖ ≤ 1 / 2)]
  · simp [hξ, radialProj]

variable [FiniteDimensional ℝ E]

/-- Continuous `ℂ`-linear restriction map `𝓢(E, ℂ) →L[ℂ] SphereTestFunction E`. -/
def restrictToSphereCLM : 𝓢(E, ℂ) →L[ℂ] SphereTestFunction E :=
  let L : 𝓢(E, ℂ) →ₗ[ℂ] SphereTestFunction E :=
    { toFun := fun φ ↦ ⟨fun ξ ↦ φ ξ.val, by
        rw [sphereRadialExtend_restrict]
        exact contDiff_smul_comp_radialProj contDiff_sphereCutoff tsupport_sphereCutoff_subset
          (φ.smooth ⊤)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E ℂ)
        (SphereTestFunction.withSeminorms_sphereTestSeminorm (E := E)) L fun m ↦ ?_
      obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_smul_comp_radialProj (E := E)
        contDiff_sphereCutoff hasCompactSupport_sphereCutoff tsupport_sphereCutoff_subset m
      let s : Finset (ℕ × ℕ) := (Finset.range (m + 1)).image (fun i ↦ (0, i))
      refine ⟨s, ⟨C, hC0⟩, fun φ ↦ ?_⟩
      change SphereTestFunction.sphereTestSeminorm m (L φ) ≤
        C * (s.sup (schwartzSeminormFamily ℂ E ℂ)) φ
      rw [SphereTestFunction.sphereTestSeminorm_eq_seminorm_extendSchwartz]
      refine SchwartzMap.seminorm_le_bound ℂ 0 m _ (mul_nonneg hC0 (apply_nonneg _ _)) fun ξ ↦ ?_
      have hcoe : ((L φ).extendSchwartz : E → ℂ) =
          fun η : E ↦ (sphereCutoff E η : ℂ) * φ (radialProj η) :=
        (funext (SphereTestFunction.extendSchwartz_apply (L φ))).trans
          (sphereRadialExtend_restrict φ)
      simp only [pow_zero, one_mul, hcoe]
      refine hC (φ.smooth ⊤) (apply_nonneg _ _) (fun i him η _ ↦ ?_) ξ
      exact (by simpa using φ.le_seminorm ℂ 0 i η :
        ‖iteratedFDeriv ℝ i (φ : E → ℂ) η‖ ≤ schwartzSeminormFamily ℂ E ℂ (0, i) φ).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ)
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)) φ) }

@[simp, grind =]
theorem restrictToSphereCLM_apply (φ : 𝓢(E, ℂ)) (ξ : Metric.sphere (0 : E) 1) :
    restrictToSphereCLM φ ξ = φ ξ.val := rfl

end RestrictToSphere
end SchwartzMap

namespace SphereTestFunction
section CutoffIndependence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Cutoff independence of `SphereTestFunction E`.** For any smooth compactly supported cutoff `Λ`
satisfying `IsSphereCutoff Λ`, `τ : Metric.sphere (0 : E) 1 → ℂ` has smooth radial extension with
`sphereCutoff E` if and only if it has smooth radial extension with `Λ`. -/
theorem contDiff_sphereRadialExtend_iff_of_isSphereCutoff {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ)
    (τ : Metric.sphere (0 : E) 1 → ℂ) :
    ContDiff ℝ ∞ (sphereRadialExtend Λ τ) ↔
      ContDiff ℝ ∞ (sphereRadialExtend (sphereCutoff E) τ) :=
  ⟨fun hτ ↦ (funext (sphereRadialExtend_eq_smul_comp_radialProj hΛ.2.2.2 τ)) ▸
      contDiff_smul_comp_radialProj contDiff_sphereCutoff tsupport_sphereCutoff_subset hτ,
    fun hτ ↦ (funext (sphereRadialExtend_eq_smul_comp_radialProj
      (fun _ ↦ sphereCutoff_eq_one_of_mem_sphere) τ)) ▸
      contDiff_smul_comp_radialProj hΛ.1 hΛ.2.2.1 hτ⟩

variable [FiniteDimensional ℝ E]

/-- Continuous `ℂ`-linear radial extension `SphereTestFunction E →L[ℂ] 𝓢(E, ℂ)` with respect to
an arbitrary cutoff `Λ` satisfying `IsSphereCutoff Λ`. -/
def extendWithCLM {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) : SphereTestFunction E →L[ℂ] 𝓢(E, ℂ) :=
  let L : SphereTestFunction E →ₗ[ℂ] 𝓢(E, ℂ) :=
    { toFun := fun τ ↦ (hasCompactSupport_sphereRadialExtend hΛ.2.1 τ).toSchwartzMap
        ((contDiff_sphereRadialExtend_iff_of_isSphereCutoff hΛ τ).mpr τ.contDiff_sphereRadialExtend)
      map_add' := fun _ _ ↦ SchwartzMap.ext (sphereRadialExtend_add Λ _ _)
      map_smul' := fun _ _ ↦ SchwartzMap.ext fun _ ↦ by
        simp [HasCompactSupport.toSchwartzMap_toFun, sphereRadialExtend_smul] }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded
        (withSeminorms_sphereTestSeminorm (E := E)) (schwartz_withSeminorms ℂ E ℂ) L fun ⟨k, m⟩ ↦ ?_
      obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_smul_comp_radialProj (E := E)
        hΛ.1 hΛ.2.1 hΛ.2.2.1 m
      refine ⟨Finset.range (m + 1), ⟨2 ^ k * C, by positivity⟩, fun τ ↦ ?_⟩
      have hcoe0 : (L τ : E → ℂ) = sphereRadialExtend Λ τ :=
        funext ((hasCompactSupport_sphereRadialExtend hΛ.2.1 τ).toSchwartzMap_toFun _)
      have hsub : tsupport (L τ : E → ℂ) ⊆ Metric.ball (0 : E) 2 := fun _ hmem ↦
        (hΛ.2.2.1 (tsupport_sphereRadialExtend_subset Λ τ (hcoe0 ▸ hmem))).1
      refine (schwartz_seminorm_le_two_pow_of_tsupport_ball hsub k m).trans ?_
      change 2 ^ k * SchwartzMap.seminorm ℂ 0 m (L τ) ≤
        (2 ^ k * C) * ((Finset.range (m + 1)).sup (sphereTestSeminorm (E := E))) τ
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left
        (SchwartzMap.seminorm_le_bound ℂ 0 m (L τ) (mul_nonneg hC0 (apply_nonneg _ _)) fun ξ ↦ ?_)
        (by positivity)
      have hcoe : (L τ : E → ℂ) =
          fun η : E ↦ (Λ η : ℂ) * sphereRadialExtend (sphereCutoff E) τ (radialProj η) :=
        hcoe0.trans (funext (sphereRadialExtend_eq_smul_comp_radialProj
          (fun _ ↦ sphereCutoff_eq_one_of_mem_sphere) τ))
      simp only [pow_zero, one_mul, hcoe]
      refine hC τ.contDiff_sphereRadialExtend (apply_nonneg _ _) (fun i _ η _ ↦ ?_) ξ
      exact (norm_iteratedFDeriv_extendSchwartz_le_seminorm τ i η).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := sphereTestSeminorm (E := E))
          (Finset.mem_range.mpr (by omega))) τ) }

@[simp, grind =]
theorem extendWithCLM_apply {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ)
    (τ : SphereTestFunction E) (ξ : E) :
    extendWithCLM hΛ τ ξ = sphereRadialExtend Λ τ ξ :=
  (hasCompactSupport_sphereRadialExtend hΛ.2.1 τ).toSchwartzMap_toFun
    ((contDiff_sphereRadialExtend_iff_of_isSphereCutoff hΛ τ).mpr τ.contDiff_sphereRadialExtend) ξ

@[simp]
theorem restrictToSphereCLM_extendWithCLM {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ)
    (τ : SphereTestFunction E) : SchwartzMap.restrictToSphereCLM (extendWithCLM hΛ τ) = τ :=
  ext fun ξ ↦ by simp [sphereRadialExtend_of_mem_sphere hΛ.2.2.2 τ ξ.property]

/-- For every cutoff `Λ` satisfying `IsSphereCutoff Λ`, `extendWithCLM hΛ` is a topological
embedding into `𝓢(E, ℂ)`. -/
theorem isEmbedding_extendWithCLM {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) :
    Topology.IsEmbedding (extendWithCLM (E := E) hΛ) :=
  Function.LeftInverse.isEmbedding (restrictToSphereCLM_extendWithCLM hΛ)
    SchwartzMap.restrictToSphereCLM.continuous (extendWithCLM hΛ).continuous

/-- `extendWithCLM hΛ` is a topologically inducing map into `𝓢(E, ℂ)`. -/
theorem isInducing_extendWithCLM {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) :
    Topology.IsInducing (extendWithCLM (E := E) hΛ) := (isEmbedding_extendWithCLM hΛ).isInducing

/-- Continuous `ℂ`-linear radial extension `SphereTestFunction E →L[ℂ] 𝓢(E, ℂ)` using the
canonical annulus cutoff `sphereCutoff E`. -/
def extendCLM : SphereTestFunction E →L[ℂ] 𝓢(E, ℂ) := extendWithCLM isSphereCutoff_sphereCutoff

@[simp, grind =]
theorem extendCLM_apply (τ : SphereTestFunction E) (ξ : E) :
    extendCLM τ ξ = sphereRadialExtend (sphereCutoff E) τ ξ :=
  extendWithCLM_apply isSphereCutoff_sphereCutoff τ ξ

/-- The topological support of `extendCLM τ` lies in `{ξ : E | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 / 2}`. -/
theorem tsupport_extendCLM_subset_annulus (τ : SphereTestFunction E) :
    tsupport (extendCLM τ : E → ℂ) ⊆ {ξ : E | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 / 2} :=
  (funext (extendCLM_apply τ)) ▸ (tsupport_sphereRadialExtend_subset (sphereCutoff E) τ).trans
    tsupport_sphereCutoff_subset_annulus

/-- The topological support of `extendCLM τ` lies in `Metric.ball (0 : E) 2 \ {0}`. -/
theorem tsupport_extendCLM_subset (τ : SphereTestFunction E) :
    tsupport (extendCLM τ : E → ℂ) ⊆ Metric.ball (0 : E) 2 \ {0} :=
  (funext (extendCLM_apply τ)) ▸ (tsupport_sphereRadialExtend_subset (sphereCutoff E) τ).trans
    tsupport_sphereCutoff_subset

/-- `sphereTestSeminorm m τ` equals `SchwartzMap.seminorm ℂ 0 m (extendCLM τ)`. -/
theorem sphereTestSeminorm_eq_seminorm_extendCLM (m : ℕ) (τ : SphereTestFunction E) :
    sphereTestSeminorm m τ = SchwartzMap.seminorm ℂ 0 m (extendCLM τ) := rfl

@[simp]
theorem restrictToSphereCLM_extendCLM (τ : SphereTestFunction E) :
    SchwartzMap.restrictToSphereCLM (extendCLM τ) = τ :=
  restrictToSphereCLM_extendWithCLM isSphereCutoff_sphereCutoff τ

/-- On `{ξ : E | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4}`, `extendCLM (restrictToSphereCLM φ)` agrees with
`φ (‖ξ‖⁻¹ • ξ)`. -/
theorem extendCLM_restrictToSphereCLM_apply_of_norm_mem_Icc (φ : 𝓢(E, ℂ)) {ξ : E}
    (h₁ : 3 / 4 ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 5 / 4) :
    extendCLM (SchwartzMap.restrictToSphereCLM φ) ξ = φ (‖ξ‖⁻¹ • ξ) := by
  have hne : ξ ≠ 0 := fun h0 ↦ by subst h0; norm_num at h₁
  rw [extendCLM_apply, sphereRadialExtend_of_ne (sphereCutoff E) _ hne,
    sphereCutoff_eq_one_of_norm_mem_Icc h₁ h₂, Complex.ofReal_one, one_mul,
    SchwartzMap.restrictToSphereCLM_apply]

/-- On `Metric.sphere (0 : E) 1`, `extendCLM (restrictToSphereCLM φ)` agrees with `φ`. -/
theorem extendCLM_restrictToSphereCLM_apply_of_mem_sphere (φ : 𝓢(E, ℂ)) {ξ : E}
    (hξ : ξ ∈ Metric.sphere (0 : E) 1) : extendCLM (SchwartzMap.restrictToSphereCLM φ) ξ = φ ξ := by
  rw [Metric.mem_sphere, dist_zero_right] at hξ
  rw [extendCLM_restrictToSphereCLM_apply_of_norm_mem_Icc φ (by linarith) (by linarith),
    hξ, inv_one, one_smul]

/-- `SphereTestFunction.extendCLM` is a topological embedding into `𝓢(E, ℂ)`. -/
theorem isEmbedding_extendCLM : Topology.IsEmbedding (extendCLM (E := E)) :=
  isEmbedding_extendWithCLM isSphereCutoff_sphereCutoff

/-- `SphereTestFunction.extendCLM` is a topologically inducing map into `𝓢(E, ℂ)`. -/
theorem isInducing_extendCLM : Topology.IsInducing (extendCLM (E := E)) :=
  isInducing_extendWithCLM isSphereCutoff_sphereCutoff

/-- The `m`-th `C^m` seminorm on `SphereTestFunction E` formed using any cutoff `Λ` satisfying
`IsSphereCutoff Λ`. -/
def sphereTestSeminormWith {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) :
    SeminormFamily ℂ (SphereTestFunction E) ℕ := fun m ↦
  (SchwartzMap.seminorm ℂ 0 m).comp (extendWithCLM hΛ).toLinearMap

/-- Evaluation of `sphereTestSeminormWith hΛ m τ` via `SchwartzMap.seminorm ℂ 0 m`. -/
theorem sphereTestSeminormWith_apply {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) (m : ℕ)
    (τ : SphereTestFunction E) :
    sphereTestSeminormWith hΛ m τ = SchwartzMap.seminorm ℂ 0 m (extendWithCLM hΛ τ) :=
  Seminorm.comp_apply _ _ _

/-- **Topological cutoff independence**: for any `Λ` satisfying `IsSphereCutoff Λ`, the family
`sphereTestSeminormWith hΛ` generates the topology of `SphereTestFunction E`. -/
theorem withSeminorms_sphereTestSeminormWith {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) :
    WithSeminorms (sphereTestSeminormWith (E := E) hΛ) := by
  have hind := (isInducing_extendWithCLM hΛ).withSeminorms (schwartz_withSeminorms ℂ E ℂ)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hind ⊢; rw [hind]
  refine le_antisymm (le_iInf fun m ↦ iInf_le (fun p : ℕ × ℕ ↦ Filter.comap
      ((schwartzSeminormFamily ℂ E ℂ).comp (extendWithCLM hΛ).toLinearMap p) (𝓝 0)) (0, m))
    (le_iInf fun ⟨k, m⟩ ↦ iInf_le_of_le m (Filter.le_def.mpr fun s hs ↦ ?_))
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp ht
  refine Filter.mem_comap.mpr
    ⟨Metric.ball 0 (ε / 2 ^ k), Metric.ball_mem_nhds 0 (div_pos hε (by positivity)),
      fun τ hτ ↦ hts (hsub ?_)⟩
  rw [Set.mem_preimage, mem_ball_zero_iff, Real.norm_of_nonneg (apply_nonneg _ _)] at hτ
  rw [mem_ball_zero_iff, Real.norm_of_nonneg (apply_nonneg _ _)]
  have hsub_ball : tsupport (extendWithCLM hΛ τ : E → ℂ) ⊆ Metric.ball (0 : E) 2 := fun _ hmem ↦
    (hΛ.2.2.1 (tsupport_sphereRadialExtend_subset Λ τ (funext (extendWithCLM_apply hΛ τ) ▸ hmem))).1
  exact (sphereTestSeminormWith_apply hΛ m τ ▸
    schwartz_seminorm_le_two_pow_of_tsupport_ball hsub_ball k m).trans_lt
    ((lt_div_iff₀' (by positivity)).mp hτ)
end CutoffIndependence
end SphereTestFunction

/-! ### Distributions on the unit sphere and single-layer tempered distributions -/

section SphereDistribution
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The space `𝓓'(S^{d-1})` of distributions on `Metric.sphere (0 : E) 1`, defined as continuous
`ℂ`-linear functionals on `SphereTestFunction E`. -/
abbrev SphereDistribution := SphereTestFunction E →L[ℂ] ℂ
end SphereDistribution

namespace SphereDistribution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pushforward `ℂ`-linear map `SphereDistribution E →ₗ[ℂ] 𝓢'(E, ℂ)` pairing a spherical
distribution with the spherical restriction `SchwartzMap.restrictToSphereCLM φ`. -/
def toTemperedDistribution : SphereDistribution E →ₗ[ℂ] 𝓢'(E, ℂ) where
  toFun T :=
    ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (T.comp SchwartzMap.restrictToSphereCLM)
  map_add' _ _ := by ext φ; rfl
  map_smul' _ _ := by ext φ; rfl

@[simp, grind =]
theorem toTemperedDistribution_apply (T : SphereDistribution E) (φ : 𝓢(E, ℂ)) :
    T.toTemperedDistribution φ = T (SchwartzMap.restrictToSphereCLM φ) := rfl

/-- `SphereDistribution.toTemperedDistribution` is injective on `SphereDistribution E`. -/
theorem toTemperedDistribution_injective : Function.Injective (toTemperedDistribution (E := E)) :=
  fun _ _ h ↦ ContinuousLinearMap.ext fun τ ↦ by
    simpa using congrArg (fun S : 𝓢'(E, ℂ) ↦ S (SphereTestFunction.extendCLM τ)) h

/-- Every pushed-forward sphere distribution has distributional support contained in
`Metric.sphere (0 : E) 1`. -/
theorem dsupport_toTemperedDistribution_subset (T : SphereDistribution E) :
    Distribution.dsupport T.toTemperedDistribution ⊆ Metric.sphere (0 : E) 1 := by
  have hvan : Distribution.IsVanishingOn T.toTemperedDistribution (Metric.sphere (0 : E) 1)ᶜ :=
    fun φ hφ ↦ by
      rw [toTemperedDistribution_apply, show SchwartzMap.restrictToSphereCLM φ = 0 from
        SphereTestFunction.ext fun ⟨ξ, hξ⟩ ↦ by
          rw [SchwartzMap.restrictToSphereCLM_apply]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hφ hm hξ, map_zero]
  simpa using ((Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _
    isClosed_sphere.isOpen_compl).mp hvan).symm.subset_compl_left
end SphereDistribution

namespace TemperedDistribution
section SingleLayer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Predicate characterizing single-layer tempered distributions on `E`: `T ∈ 𝓢'(E, ℂ)` belongs to
`SL(S^{d-1})` iff it factors through `SchwartzMap.restrictToSphereCLM`. -/
def IsSingleLayer (T : 𝓢'(E, ℂ)) : Prop :=
  ∃ S : SphereDistribution E, ∀ φ : 𝓢(E, ℂ), T φ = S (SchwartzMap.restrictToSphereCLM φ)

/-- Definitional unfolding of `TemperedDistribution.IsSingleLayer`. -/
theorem isSingleLayer_def (T : 𝓢'(E, ℂ)) : T.IsSingleLayer ↔
    ∃ S : SphereDistribution E, ∀ φ : 𝓢(E, ℂ), T φ = S (SchwartzMap.restrictToSphereCLM φ) :=
  Iff.rfl

@[simp, grind =]
theorem isSingleLayer_iff (T : 𝓢'(E, ℂ)) : T.IsSingleLayer ↔
    ∃ S : SphereDistribution E, ∀ φ : 𝓢(E, ℂ), T φ = S (SchwartzMap.restrictToSphereCLM φ) :=
  Iff.rfl

/-- Every pushed-forward sphere distribution `T.toTemperedDistribution` is single-layer. -/
theorem _root_.SphereDistribution.isSingleLayer_toTemperedDistribution (T : SphereDistribution E) :
    T.toTemperedDistribution.IsSingleLayer := ⟨T, fun _ ↦ rfl⟩

/-- Cutoff-independent version of `isSingleLayer_iff_eq_extendCLM` for any `Λ` satisfying
`IsSphereCutoff Λ`. -/
theorem isSingleLayer_iff_eq_extendWithCLM (T : 𝓢'(E, ℂ)) {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) :
    T.IsSingleLayer ↔
      ∀ φ : 𝓢(E, ℂ),
        T φ = T (SphereTestFunction.extendWithCLM hΛ (SchwartzMap.restrictToSphereCLM φ)) :=
  ⟨fun ⟨S, hS⟩ φ ↦ by
    rw [hS φ, hS (SphereTestFunction.extendWithCLM hΛ (SchwartzMap.restrictToSphereCLM φ)),
      SphereTestFunction.restrictToSphereCLM_extendWithCLM],
    fun h ↦ ⟨(T : 𝓢(E, ℂ) →L[ℂ] ℂ).comp (SphereTestFunction.extendWithCLM hΛ), h⟩⟩

/-- A tempered distribution is single-layer on `S^{d-1}` if and only if it is invariant under
replacing `φ` by `extendCLM (restrictToSphereCLM φ)`. -/
theorem isSingleLayer_iff_eq_extendCLM (T : 𝓢'(E, ℂ)) :
    T.IsSingleLayer ↔
      ∀ φ : 𝓢(E, ℂ), T φ = T (SphereTestFunction.extendCLM (SchwartzMap.restrictToSphereCLM φ)) :=
  T.isSingleLayer_iff_eq_extendWithCLM isSphereCutoff_sphereCutoff

/-- A tempered distribution is single-layer on `S^{d-1}` if and only if it vanishes on every
Schwartz function vanishing pointwise on `Metric.sphere (0 : E) 1`. -/
theorem isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere (T : 𝓢'(E, ℂ)) :
    T.IsSingleLayer ↔ ∀ φ : 𝓢(E, ℂ), (∀ ξ ∈ Metric.sphere (0 : E) 1, φ ξ = 0) → T φ = 0 :=
  ⟨fun ⟨S, hS⟩ φ hφ ↦ by
    rw [hS φ, show SchwartzMap.restrictToSphereCLM φ = 0 from
      SphereTestFunction.ext fun ⟨ξ, hξ⟩ ↦ hφ ξ hξ, map_zero],
    fun h ↦ (isSingleLayer_iff_eq_extendCLM T).mpr fun φ ↦ sub_eq_zero.mp <| map_sub T _ _ ▸
      h _ fun ξ hξ ↦ by
        simp [SphereTestFunction.extendCLM_restrictToSphereCLM_apply_of_mem_sphere φ hξ]⟩

/-- A tempered distribution is single-layer if and only if its support lies in `Metric.sphere 0 1`
and it vanishes on every Schwartz function vanishing pointwise on `Metric.sphere 0 1`. -/
theorem isSingleLayer_iff_dsupport_subset_and_forall_eq_zero (T : 𝓢'(E, ℂ)) :
    T.IsSingleLayer ↔
      Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1 ∧
        ∀ φ : 𝓢(E, ℂ), (∀ ξ ∈ Metric.sphere (0 : E) 1, φ ξ = 0) → T φ = 0 :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨(show T = S.toTemperedDistribution by ext φ; exact hS φ) ▸
      S.dsupport_toTemperedDistribution_subset,
    (isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere T).mp ⟨S, hS⟩⟩,
    fun h ↦ (isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere T).mpr h.2⟩

/-- Equivalence with the classical test-function characterization on `𝓓((⊤ : Opens E), ℝ)`. -/
theorem isSingleLayer_iff_toDistribution (T : 𝓢'(E, ℂ)) :
    T.IsSingleLayer ↔
      ∃ S : SphereDistribution E, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        toDistribution (⊤ : Opens E) T φ = S (SchwartzMap.restrictToSphereCLM
          (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ))) :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨S, fun φ ↦ (toDistribution_apply T φ).trans (hS _)⟩,
    fun ⟨S, hS⟩ ↦ ⟨S, fun φ ↦ by
      rw [toDistribution_injective (by ext ψ; rw [hS ψ, toDistribution_apply]; rfl :
        toDistribution (⊤ : Opens E) T = toDistribution (⊤ : Opens E) S.toTemperedDistribution)]
      rfl⟩⟩

end SingleLayer
end TemperedDistribution

/-! ### Radial Hadamard factorization and smooth logarithmic quotients -/

section RadialHadamard
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial Hadamard quotient of a Schwartz function `ψ : 𝓢(E, ℂ)` away from `0`:
`∫ t in 0..1, fderiv ℝ ψ ((1 - t) • radialProj ξ + t • ξ) (radialProj ξ)`. -/
def radialQuotient (ψ : 𝓢(E, ℂ)) (ξ : E) : ℂ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (ψ : E → ℂ) ((1 - t) • radialProj ξ + t • ξ) (radialProj ξ)

/-- Definitional unfolding of `radialQuotient`. -/
theorem radialQuotient_def (ψ : 𝓢(E, ℂ)) (ξ : E) :
    radialQuotient ψ ξ =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (ψ : E → ℂ) ((1 - t) • radialProj ξ + t • ξ) (radialProj ξ) := rfl

/-- **Radial Hadamard factorization**: for any `ψ : 𝓢(E, ℂ)` and `ξ ≠ 0`,
`ψ ξ - ψ (radialProj ξ) = ((‖ξ‖ - 1 : ℝ) : ℂ) * radialQuotient ψ ξ`. -/
theorem sub_radialProj_eq_norm_sub_one_mul_radialQuotient (ψ : 𝓢(E, ℂ)) {ξ : E} (hξ : ξ ≠ 0) :
    ψ ξ - ψ (radialProj ξ) = ((‖ξ‖ - 1 : ℝ) : ℂ) * radialQuotient ψ ξ := by
  let γ : ℝ → E := fun t ↦ (1 - t) • radialProj ξ + t • ξ
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (ξ - radialProj ξ) t := fun t ↦ by
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const
      (radialProj ξ)).add ((hasDerivAt_id t).smul_const ξ) using 1
    · ext s; simp [γ]
    · simp [sub_eq_add_neg, add_comm]
  have hv : ξ - radialProj ξ = (‖ξ‖ - 1) • radialProj ξ := by
    rw [radialProj, smul_smul, sub_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ),
      one_mul, sub_smul, one_smul]
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ ψ (γ s)) t =
      ((‖ξ‖ - 1 : ℝ) : ℂ) * fderiv ℝ (ψ : E → ℂ) (γ t) (radialProj ξ) := fun t ↦
    (((ψ.smooth ⊤).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t)).deriv.trans (by rw [hv, map_smul, Complex.real_smul])
  have hγc : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hftc := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1) (fun s : ℝ ↦ ψ (γ s))
    (funext hderiv) (fun t _ ↦ ((ψ.smooth ⊤).differentiable (by simp) (γ t)).comp t
      (hγ_deriv t).differentiableAt)
    (continuous_const.mul ((((ψ.smooth ⊤).continuous_fderiv (by simp)).comp hγc).clm_apply
      continuous_const)).continuousOn
  rw [intervalIntegral.integral_const_mul, show γ 1 = ξ by simp [γ],
    show γ 0 = radialProj ξ by simp [γ]] at hftc
  exact hftc.symm

/-- `radialQuotient ψ` is infinitely differentiable on `{0}ᶜ`. -/
theorem contDiffOn_radialQuotient (ψ : 𝓢(E, ℂ)) : ContDiffOn ℝ ∞ (radialQuotient ψ) ({0}ᶜ) := by
  let S : Set (E × ℝ) := ({0}ᶜ : Set E) ×ˢ Set.uIcc (0 : ℝ) 1
  have hr : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ radialProj p.1) S :=
    contDiffOn_radialProj.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
  have hγ : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ (1 - p.2) • radialProj p.1 + p.2 • p.1) S :=
    ((contDiff_const.sub contDiff_snd).contDiffOn.smul hr).add
      (contDiff_snd.contDiffOn.smul contDiff_fst.contDiffOn)
  have hker : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun (ξ : E) (t : ℝ) ↦
      fderiv ℝ (ψ : E → ℂ) ((1 - t) • radialProj ξ + t • ξ) (radialProj ξ)) S :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℂ)).contDiff.contDiffOn.comp
      ((((ψ.smooth ⊤).fderiv_right (by simp)).contDiffOn.comp hγ (Set.mapsTo_univ _ _)).prodMk hr)
      (Set.mapsTo_univ _ _)).of_le (by simp)
  exact hker.parametric_intervalIntegral isOpen_compl_singleton

end RadialHadamard

namespace Real

/-- Smooth extension of `(r - 1) / Real.log r` across `r = 1`, taking the value `1` at `r = 1`. -/
def subOneDivLog (r : ℝ) : ℝ := if r = 1 then 1 else (r - 1) / Real.log r

@[simp]
theorem subOneDivLog_one : subOneDivLog 1 = 1 := by simp [subOneDivLog]

/-- Away from `r = 1`, `Real.subOneDivLog r` equals `(r - 1) / Real.log r`. -/
theorem subOneDivLog_of_ne {r : ℝ} (hr : r ≠ 1) : subOneDivLog r = (r - 1) / Real.log r := by
  simp [subOneDivLog, hr]

/-- For every `r > 0`, `Real.log r * Real.subOneDivLog r = r - 1`. -/
theorem log_mul_subOneDivLog {r : ℝ} (hr : 0 < r) : Real.log r * subOneDivLog r = r - 1 := by
  by_cases h1 : r = 1
  · subst h1; simp
  · rw [subOneDivLog_of_ne h1, mul_div_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one hr h1)]

private noncomputable def complexLogSlope : ℂ → ℂ := dslope Complex.log 1

private noncomputable def complexLogSlope₂ : ℂ → ℂ := dslope complexLogSlope 1

private theorem differentiableOn_complexLogSlope :
    DifferentiableOn ℂ complexLogSlope Complex.slitPlane :=
  (Complex.differentiableOn_dslope
    (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)).mpr
    fun _ hz ↦ (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt

private theorem contDiffOn_re_of_differentiableOn_slitPlane {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Complex.slitPlane) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ (f (r : ℂ)).re) (Set.Ioi 0) :=
  (Complex.reCLM.contDiff.comp_contDiffOn
    (((hf.analyticOnNhd Complex.isOpen_slitPlane).contDiffOn
      Complex.isOpen_slitPlane.uniqueDiffOn).restrict_scalars ℝ)).comp
    Complex.ofRealCLM.contDiff.contDiffOn fun _ (hr : 0 < _) ↦ Or.inl hr

private theorem complexLogSlope_one : complexLogSlope 1 = 1 := by
  simpa [complexLogSlope, dslope_same] using
    (Complex.hasDerivAt_log Complex.one_mem_slitPlane).deriv

private theorem complexLogSlope_ofReal {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    complexLogSlope (r : ℂ) = ((Real.log r / (r - 1) : ℝ) : ℂ) := by
  rw [complexLogSlope, dslope_of_ne _ (by exact_mod_cast hr1 : (r : ℂ) ≠ 1), slope_def_module,
    Complex.log_one, sub_zero, ← Complex.ofReal_log hr.le]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, smul_eq_mul]; ring

private theorem complexLogSlope₂_one : complexLogSlope₂ 1 = -(1 / 2 : ℂ) := by
  have h1 := Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have ha := (differentiableOn_complexLogSlope.analyticOnNhd Complex.isOpen_slitPlane) 1
    Complex.one_mem_slitPlane
  have hmul_eq : (fun z : ℂ ↦ (z - 1) * complexLogSlope z) =ᶠ[𝓝 1] Complex.log :=
    Filter.eventually_of_mem h1 fun z _ ↦ by
      simpa [complexLogSlope, smul_eq_mul] using sub_smul_dslope Complex.log 1 z
  have hd_eq : (fun z : ℂ ↦ complexLogSlope z + (z - 1) * deriv complexLogSlope z) =ᶠ[𝓝 1]
      Inv.inv := by
    filter_upwards [hmul_eq.eventuallyEq_nhds, eventually_mem_nhds_iff.mpr h1] with z hz hzs
    have hzm : z ∈ Complex.slitPlane := mem_of_mem_nhds hzs
    simpa [one_mul] using (((hasDerivAt_id z).sub_const 1).mul
      ((differentiableOn_complexLogSlope z hzm).differentiableAt hzs).hasDerivAt).deriv.symm.trans
      (hz.deriv_eq.trans (Complex.hasDerivAt_log hzm).deriv)
  have h2eq := ((ha.differentiableAt.hasDerivAt.add (((hasDerivAt_id (1 : ℂ)).sub_const 1).mul
    ha.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hd_eq.symm).unique
    (by simpa using hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0))
  simp only [id_eq, sub_self, zero_mul, add_zero] at h2eq
  rw [complexLogSlope₂, dslope_same]; linear_combination h2eq / 2

private theorem complexLogSlope_re_ne_zero {r : ℝ} (hr : 0 < r) :
    (complexLogSlope (r : ℂ)).re ≠ 0 := by
  by_cases h1 : r = 1
  · subst h1; simp [complexLogSlope_one]
  · rw [complexLogSlope_ofReal hr h1, Complex.ofReal_re]
    exact div_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hr h1) (sub_ne_zero.mpr h1)

/-- `Real.subOneDivLog` is infinitely differentiable on `Set.Ioi 0`. -/
theorem contDiffOn_subOneDivLog : ContDiffOn ℝ ∞ subOneDivLog (Set.Ioi 0) := by
  refine ((contDiffOn_re_of_differentiableOn_slitPlane differentiableOn_complexLogSlope).inv
    fun _ hr ↦ complexLogSlope_re_ne_zero hr).congr fun r (hr : 0 < r) ↦ ?_
  by_cases h1 : r = 1
  · subst h1; simp [complexLogSlope_one]
  · rw [subOneDivLog_of_ne h1, Pi.inv_apply, complexLogSlope_ofReal hr h1,
      Complex.ofReal_re, inv_div]

/-- Smooth extension of `(Real.log u)⁻¹ - (u - 1)⁻¹` across `u = 1` (value `1 / 2` at `1`). -/
def invLogSubInvSubOne (u : ℝ) : ℝ := if u = 1 then 1 / 2 else (Real.log u)⁻¹ - (u - 1)⁻¹

@[simp]
theorem invLogSubInvSubOne_one : invLogSubInvSubOne 1 = 1 / 2 := by simp [invLogSubInvSubOne]

@[simp]
theorem invLogSubInvSubOne_zero : invLogSubInvSubOne 0 = 1 := by simp [invLogSubInvSubOne]

/-- Away from `u = 1`, `Real.invLogSubInvSubOne u` equals `(Real.log u)⁻¹ - (u - 1)⁻¹`. -/
theorem invLogSubInvSubOne_of_ne {u : ℝ} (hu : u ≠ 1) :
    invLogSubInvSubOne u = (Real.log u)⁻¹ - (u - 1)⁻¹ := by simp [invLogSubInvSubOne, hu]

private theorem complexLogSlope₂_ofReal {u : ℝ} (hu : 0 < u) (hu1 : u ≠ 1) :
    complexLogSlope₂ (u : ℂ) = (((Real.log u / (u - 1) - 1) / (u - 1) : ℝ) : ℂ) := by
  rw [complexLogSlope₂, dslope_of_ne _ (by exact_mod_cast hu1 : (u : ℂ) ≠ 1), slope_def_module,
    complexLogSlope_one, complexLogSlope_ofReal hu hu1]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, smul_eq_mul]; ring

/-- `Real.invLogSubInvSubOne` is infinitely differentiable on `Set.Ioi 0`. -/
theorem contDiffOn_invLogSubInvSubOne : ContDiffOn ℝ ∞ invLogSubInvSubOne (Set.Ioi 0) := by
  have hDiff₂ : DifferentiableOn ℂ complexLogSlope₂ Complex.slitPlane :=
    (Complex.differentiableOn_dslope
      (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)).mpr
      differentiableOn_complexLogSlope
  refine ((contDiffOn_re_of_differentiableOn_slitPlane hDiff₂).neg.div
    (contDiffOn_re_of_differentiableOn_slitPlane differentiableOn_complexLogSlope)
    fun _ hu ↦ complexLogSlope_re_ne_zero hu).congr fun u (hu : 0 < u) ↦ ?_
  by_cases h1 : u = 1
  · subst h1; simp [complexLogSlope_one, complexLogSlope₂_one]
  · dsimp only [Pi.div_apply, Pi.neg_apply]
    rw [invLogSubInvSubOne_of_ne h1, complexLogSlope₂_ofReal hu h1,
      complexLogSlope_ofReal hu h1, Complex.ofReal_re, Complex.ofReal_re]
    field_simp [Real.log_ne_zero_of_pos_of_ne_one hu h1, sub_ne_zero.mpr h1]; ring

/-- `Real.invLogSubInvSubOne` extends continuously to `[0, ∞)` with value `1` at `0`. -/
theorem continuousOn_invLogSubInvSubOne_Ici : ContinuousOn invLogSubInvSubOne (Set.Ici 0) := by
  intro u hu
  rcases eq_or_lt_of_le (hu : 0 ≤ u) with rfl | hu_pos
  · have ht1 : Filter.Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
    have h0 : ContinuousAt (fun x : ℝ ↦ (x - 1)⁻¹) 0 :=
      (continuousAt_id.sub continuousAt_const).inv₀ (by norm_num)
    have ht2 : Filter.Tendsto (fun x : ℝ ↦ (x - 1)⁻¹) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    exact continuousWithinAt_Ioi_iff_Ici.mp <| by
      simpa [ContinuousWithinAt] using (ht1.sub ht2).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ hx ↦
          (invLogSubInvSubOne_of_ne hx.2.ne).symm)
  · exact (contDiffOn_invLogSubInvSubOne.continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hu_pos)).continuousWithinAt

/-- The radial remainder function `ξ ↦ Real.invLogSubInvSubOne (‖ξ‖ ^ 2)` is continuous
everywhere on `E` (including at `ξ = 0`, where it takes value `1`). -/
theorem continuous_invLogSubInvSubOne_norm_sq {E : Type*} [NormedAddCommGroup E] :
    Continuous (fun ξ : E ↦ invLogSubInvSubOne (‖ξ‖ ^ 2)) :=
  continuousOn_invLogSubInvSubOne_Ici.comp_continuous (continuous_norm.pow 2) fun _ ↦ sq_nonneg _

/-- Boundedness of `Real.invLogSubInvSubOne` on `[0, 4]` (and hence on `(0, 4]`). -/
theorem exists_bound_invLogSubInvSubOne_Icc :
    ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 4, |invLogSubInvSubOne u| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    (continuousOn_invLogSubInvSubOne_Ici.mono Set.Icc_subset_Ici_self)).isBounded.subset_closedBall
    (0 : ℝ)
  exact ⟨C, fun u hu ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨u, hu, rfl⟩⟩

end Real

/-! ### Division characterizations of single-layer distributions and radial ball functionals -/

section DivisionCharacterizations

private theorem hasTemperateGrowth_normSq_sub_one
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Function.HasTemperateGrowth (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp
    ((Function.hasTemperateGrowth_norm_sq E).sub (Function.HasTemperateGrowth.const 1))

private theorem hasTemperateGrowth_log_add_bump {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    Function.HasTemperateGrowth (fun ξ : E ↦ Real.log (‖ξ‖ ^ 2 +
      (⟨r / 4, r / 2, by positivity, by linarith⟩ : ContDiffBump (0 : E)) ξ)) := by
  let b : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hf : (fun ξ : E ↦ ‖ξ‖ ^ 2 + b ξ).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_norm_sq E).add (b.hasCompactSupport.hasTemperateGrowth b.contDiff)
  let δ : ℝ := min 1 ((r / 4) ^ 2)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hrange : Set.range (fun ξ : E ↦ ‖ξ‖ ^ 2 + b ξ) ⊆ Set.Ioi (δ / 2) := by
    rintro _ ⟨ξ, rfl⟩; refine (half_lt_self hδ).trans_le ?_
    by_cases hξ : ‖ξ‖ ≤ r / 4
    · dsimp; rw [show b ξ = 1 from b.one_of_mem_closedBall (by simpa using hξ)]
      exact (min_le_left _ _).trans (by linarith [sq_nonneg ‖ξ‖])
    · exact (min_le_right _ _).trans (le_add_of_le_of_nonneg (by nlinarith) b.nonneg)
  refine hf.comp' hrange isOpen_Ioi.uniqueDiffOn
    (Real.contDiffOn_log.mono fun _ hx ↦ (lt_trans (half_pos hδ) hx).ne') fun N ↦ ?_
  let Ssum : ℝ := ∑ m ∈ Finset.range N, (m.factorial : ℝ) * ((δ / 2)⁻¹) ^ (m + 1)
  let C : ℝ := max (1 + |Real.log (δ / 2)|) Ssum
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨1, C, hC0, fun n hn x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_trans (half_pos hδ) hx
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn
      (Real.contDiffAt_log.mpr hx_pos.ne') hx]
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, Real.norm_eq_abs, pow_one]
    by_cases hx1 : x ≤ 1
    · have hnp := Real.log_nonpos hx_pos.le hx1
      have hle := Real.log_le_log (half_pos hδ) hx.le
      have habs : |Real.log x| ≤ |Real.log (δ / 2)| := by
        rw [abs_of_nonpos hnp, abs_of_nonpos (hle.trans hnp)]; linarith
      exact (habs.trans (by linarith [le_max_left (1 + |Real.log (δ / 2)|) Ssum])).trans
        (le_mul_of_one_le_right hC0 (by linarith [abs_nonneg x]))
    · rw [abs_of_nonneg (Real.log_nonneg (not_le.mp hx1).le)]
      exact (by linarith [Real.log_le_sub_one_of_pos hx_pos, le_abs_self x] :
        Real.log x ≤ 1 + |x|).trans
        (le_mul_of_one_le_left (by positivity)
          (by linarith [le_max_left (1 + |Real.log (δ / 2)|) Ssum, abs_nonneg (Real.log (δ / 2))]))
  | succ m =>
    rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv]
    simp only [pow_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast]
    have hsum : (m.factorial : ℝ) * ((δ / 2)⁻¹) ^ (m + 1) ≤ Ssum :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (k.factorial : ℝ) * ((δ / 2)⁻¹) ^ (k + 1))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_le_iff.mp hn))
    rw [show x ^ (-(1 : ℤ) - (m : ℤ)) = (x⁻¹) ^ (m + 1) by
      rw [show -(1 : ℤ) - (m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow],
      abs_of_nonneg (by positivity)]
    exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (half_pos hδ) hx.le) _) (Nat.cast_nonneg _)).trans
      (hsum.trans (le_max_right (1 + |Real.log (δ / 2)|) Ssum))).trans
      (le_mul_of_one_le_right hC0 (by linarith [abs_nonneg x]))

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Multiply a Schwartz function `χ` whose topological support avoids `0` by `log (‖ξ‖ ^ 2)`. -/
def logNormSqCutoffMul (χ : 𝓢(E, ℂ)) (hχ : (0 : E) ∉ tsupport (χ : E → ℂ)) : 𝓢(E, ℂ) :=
  let r : ℝ := Classical.choose (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hχ)
  have hr : 0 < r :=
    (Classical.choose_spec (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hχ)).1
  let b : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  _root_.SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (Real.log (‖ξ‖ ^ 2 + b ξ) : ℂ)) χ

@[simp, grind =]
theorem logNormSqCutoffMul_apply (χ : 𝓢(E, ℂ)) (hχ : (0 : E) ∉ tsupport (χ : E → ℂ)) (ξ : E) :
    logNormSqCutoffMul χ hχ ξ = ((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ) * χ ξ := by
  let hspec := Classical.choose_spec (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hχ)
  let r := Classical.choose (Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hχ)
  let b : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by linarith [hspec.1], by linarith [hspec.1]⟩
  have hg : Function.HasTemperateGrowth (fun η : E ↦ (Real.log (‖η‖ ^ 2 + b η) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_log_add_bump hspec.1)
  rw [logNormSqCutoffMul, _root_.SchwartzMap.smulLeftCLM_apply_apply hg]
  by_cases hball : ξ ∈ Metric.ball (0 : E) r
  · simp [image_eq_zero_of_notMem_tsupport (hspec.2 hball)]
  · rw [b.zero_of_le_dist (x := ξ)
      (by rw [dist_zero_right]; change r / 2 ≤ ‖ξ‖; linarith [mem_ball_zero_iff.not.mp hball])]
    simp

end SchwartzMap

namespace TemperedDistribution

section Division

private theorem annulus_mem_nhdsSet_of_subset_sphere {E : Type*} [NormedAddCommGroup E]
    {s : Set E} (hs : s ⊆ Metric.sphere (0 : E) 1) :
    {ξ : E | 3 / 4 < ‖ξ‖ ∧ ‖ξ‖ < 5 / 4} ∈ 𝓝ˢ s :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).mem_nhdsSet.mpr <| hs.trans fun ξ hξ ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hξ; exact ⟨by dsimp; linarith, by dsimp; linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def sphereCutoffMulSchwartz {F : E → ℂ} (hF : ContDiffOn ℝ ∞ F ({0}ᶜ)) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun ξ : E ↦ (sphereCutoff E ξ : ℂ) * F ξ)
    (hasCompactSupport_sphereCutoff.mono fun _ hξ h0 ↦ hξ (by simp [h0]))
    (contDiff_iff_contDiffAt.mpr fun ξ ↦ by
      by_cases hξ : ξ = 0
      · subst hξ; exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
            fun _ hη ↦ by simp [sphereCutoff_eq_zero_of_norm_le (mem_ball_zero_iff.mp hη).le])
      · exact ((Complex.ofRealCLM.contDiff.comp contDiff_sphereCutoff).contDiffAt.mul
          (hF.contDiffAt (isOpen_compl_singleton.mem_nhds hξ))))

@[simp]
private theorem sphereCutoffMulSchwartz_apply {F : E → ℂ} (hF : ContDiffOn ℝ ∞ F ({0}ᶜ)) (ξ : E) :
    sphereCutoffMulSchwartz hF ξ = (sphereCutoff E ξ : ℂ) * F ξ :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private theorem zero_notMem_tsupport_sphereCutoffMulSchwartz {F : E → ℂ}
    (hF : ContDiffOn ℝ ∞ F ({0}ᶜ)) :
    (0 : E) ∉ tsupport (sphereCutoffMulSchwartz hF : E → ℂ) := by
  have hsub : tsupport (sphereCutoffMulSchwartz hF : E → ℂ) ⊆ tsupport (sphereCutoff E) :=
    closure_minimal (fun _ hξ ↦ subset_closure fun hc0 ↦ hξ (by simp [hc0])) isClosed_closure
  exact fun h0 ↦ (tsupport_sphereCutoff_subset (hsub h0)).2 rfl

/-- **Quadratic division characterization of single-layer distributions on the sphere**:
a tempered distribution `u : 𝓢'(E, ℂ)` is single-layer on `S^{d-1}` if and only if
multiplication by `ξ ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ)` annihilates `u`. -/
theorem isSingleLayer_iff_smulLeftCLM_normSq_sub_one_eq_zero (u : 𝓢'(E, ℂ)) :
    u.IsSingleLayer ↔
      smulLeftCLM ℂ (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ)) u = 0 := by
  let g : E → ℂ := fun ξ ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := hasTemperateGrowth_normSq_sub_one E
  have hg_ne : ∀ {ξ : E}, ‖ξ‖ ≠ 1 → g ξ ≠ 0 := fun {ξ} hξ h0 ↦
    hξ (by nlinarith [Complex.ofReal_eq_zero.mp h0, norm_nonneg ξ])
  constructor
  · intro hu; ext φ; rw [smulLeftCLM_apply_apply, zero_apply]
    refine (isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere u).mp hu _ fun ξ hξ ↦ ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, Metric.mem_sphere, dist_zero_right] at *
    simp [g, hξ]
  · intro hu
    have hmult : ∀ ψ : 𝓢(E, ℂ), u (SchwartzMap.smulLeftCLM ℂ g ψ) = 0 := fun ψ ↦ by
      have h := congrArg (fun S : 𝓢'(E, ℂ) ↦ S ψ) hu
      rwa [smulLeftCLM_apply_apply, zero_apply] at h
    have hsupp : Distribution.dsupport u ⊆ Metric.sphere (0 : E) 1 := by
      have hvan : Distribution.IsVanishingOn u (Metric.sphere (0 : E) 1)ᶜ := by
        rw [isVanishingOn_iff_toDistribution]; intro φ hφ
        let χFun : E → ℂ := fun ξ ↦ if ‖ξ‖ = 1 then 0 else (g ξ)⁻¹ * (φ ξ : ℂ)
        have hχ_smooth : ContDiff ℝ ∞ χFun := contDiff_iff_contDiffAt.mpr fun ξ ↦ by
          by_cases hξ : ‖ξ‖ = 1
          · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (Filter.eventually_of_mem
              (isClosed_closure.isOpen_compl.mem_nhds fun hm ↦ hφ hm (by simpa using hξ))
              fun η hη ↦ by
                dsimp only [χFun]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hη])
          · exact ((hg.1.contDiffAt.inv (hg_ne hξ)).mul
              (Complex.ofRealCLM.contDiff.comp φ.contDiff).contDiffAt).congr_of_eventuallyEq
              (Filter.eventually_of_mem
                ((isClosed_sphere (x := (0 : E)) (ε := 1)).isOpen_compl.mem_nhds
                  (by simpa using hξ)) fun η hη ↦ by simp [χFun, show ‖η‖ ≠ 1 by simpa using hη])
        have hχ_comp : HasCompactSupport χFun :=
          φ.hasCompactSupport.mono fun _ hξ h0 ↦ hξ (by simp [χFun, h0])
        let χ : 𝓢(E, ℂ) := hχ_comp.toSchwartzMap hχ_smooth
        have hmul_eq :
            SchwartzMap.smulLeftCLM ℂ g χ =
              TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM φ) := by
          ext ξ
          rw [SchwartzMap.smulLeftCLM_apply_apply hg, HasCompactSupport.toSchwartzMap_toFun,
            TestFunction.toSchwartzMapCLM_apply, TestFunction.postcompCLM_apply]
          by_cases hξ : ‖ξ‖ = 1
          · simp [g, χFun, hξ, image_eq_zero_of_notMem_tsupport fun hm ↦ hφ hm (by simpa using hξ)]
          · simp [χFun, hξ, smul_eq_mul, mul_inv_cancel_left₀ (hg_ne hξ)]
        rw [toDistribution_apply, ← hmul_eq, hmult χ]
      simpa using ((Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _
        isClosed_sphere.isOpen_compl).mp hvan).symm.subset_compl_left
    refine (isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere u).mpr fun φ hφ ↦ ?_
    have hF : ContDiffOn ℝ ∞ (fun ξ : E ↦ ((‖ξ‖ + 1 : ℝ) : ℂ)⁻¹ * radialQuotient φ ξ) ({0}ᶜ) :=
      fun ξ hξ ↦ by
        have h1 : ContDiffAt ℝ ∞ (fun η : E ↦ ((‖η‖ + 1 : ℝ) : ℂ)) ξ :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp ξ ((contDiffAt_norm ℝ hξ).add contDiffAt_const)
        exact ((h1.inv (by exact_mod_cast (by positivity : ‖ξ‖ + 1 ≠ 0))).mul
          ((contDiffOn_radialQuotient φ).contDiffAt
            (isOpen_compl_singleton.mem_nhds hξ))).contDiffWithinAt
    let χ₁ := sphereCutoffMulSchwartz hF
    have hev : (φ : E → ℂ) =ᶠ[𝓝ˢ (Distribution.dsupport u)]
        (SchwartzMap.smulLeftCLM ℂ g χ₁ : E → ℂ) := by
      refine Filter.eventuallyEq_of_mem (annulus_mem_nhdsSet_of_subset_sphere hsupp) fun ξ hξ ↦ ?_
      have hξ0 : ξ ≠ 0 := fun h0 ↦ by subst h0; norm_num at hξ
      rw [SchwartzMap.smulLeftCLM_apply_apply hg]
      have hsub := sub_radialProj_eq_norm_sub_one_mul_radialQuotient φ hξ0
      rw [hφ _ (radialProj_mem_sphere hξ0), sub_zero] at hsub
      have hdiv : ((‖ξ‖ + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : ‖ξ‖ + 1 ≠ 0)
      rw [hsub, show ((‖ξ‖ - 1 : ℝ) : ℂ) * radialQuotient φ ξ =
          g ξ * (((‖ξ‖ + 1 : ℝ) : ℂ)⁻¹ * radialQuotient φ ξ) by
        simp only [g]; field_simp [hdiv]; push_cast; ring]
      simp [χ₁, sphereCutoff_eq_one_of_norm_mem_Icc hξ.1.le hξ.2.le]
    rw [apply_eq_apply_of_eventuallyEq hev, hmult χ₁]

/-- **Logarithmic division characterization of single-layer distributions on the sphere**:
if `Distribution.dsupport u ⊆ Metric.sphere (0 : E) 1`, then `u` is single-layer if and only if
`u` annihilates `log (‖ξ‖ ^ 2) * χ ξ` for every Schwartz function `χ` supported away from `0`. -/
theorem isSingleLayer_iff_forall_logNormSqCutoffMul_eq_zero {u : 𝓢'(E, ℂ)}
    (hu : Distribution.dsupport u ⊆ Metric.sphere (0 : E) 1) :
    u.IsSingleLayer ↔
      ∀ (χ : 𝓢(E, ℂ)) (hχ : (0 : E) ∉ tsupport (χ : E → ℂ)),
        u (SchwartzMap.logNormSqCutoffMul χ hχ) = 0 := by
  constructor
  · intro hsl χ hχ
    refine (isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere u).mp hsl _ fun ξ hξ ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hξ; simp [hξ]
  · intro hlog
    rw [isSingleLayer_iff_smulLeftCLM_normSq_sub_one_eq_zero]
    have hg := hasTemperateGrowth_normSq_sub_one E
    ext φ; rw [smulLeftCLM_apply_apply, zero_apply]
    have hF : ContDiffOn ℝ ∞ (fun ξ : E ↦ (Real.subOneDivLog (‖ξ‖ ^ 2) : ℂ) * φ ξ) ({0}ᶜ) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiffOn_subOneDivLog.comp (Function.hasTemperateGrowth_norm_sq E).1.contDiffOn
          fun _ hξ ↦ sq_pos_of_pos (norm_pos_iff.mpr hξ))).mul (φ.smooth ⊤).contDiffOn
    let χ := sphereCutoffMulSchwartz hF
    have hχ0 := zero_notMem_tsupport_sphereCutoffMulSchwartz hF
    have hev : (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ)) φ : E → ℂ)
        =ᶠ[𝓝ˢ (Distribution.dsupport u)] (SchwartzMap.logNormSqCutoffMul χ hχ0 : E → ℂ) := by
      refine Filter.eventuallyEq_of_mem (annulus_mem_nhdsSet_of_subset_sphere hu) fun ξ hξ ↦ ?_
      rw [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.logNormSqCutoffMul_apply,
        ← Real.log_mul_subOneDivLog (by nlinarith [hξ.1] : 0 < ‖ξ‖ ^ 2), smul_eq_mul]
      simp [χ, sphereCutoff_eq_one_of_norm_mem_Icc hξ.1.le hξ.2.le]; ring
    rw [apply_eq_apply_of_eventuallyEq hev, hlog χ hχ0]

private theorem norm_extendCLM_radialProj_le (τ : SphereTestFunction E) (ξ : E) :
    ‖SphereTestFunction.extendCLM τ (radialProj ξ)‖ ≤
      SphereTestFunction.sphereTestSeminorm 0 τ := by
  by_cases hξ : ξ = 0
  · rw [hξ, radialProj, smul_zero, SphereTestFunction.extendCLM_apply,
      sphereRadialExtend_zero, norm_zero]
    exact apply_nonneg _ _
  · simpa [sphereRadialExtend_of_mem_sphere (fun _ ↦ sphereCutoff_eq_one_of_mem_sphere) τ
      (radialProj_mem_sphere hξ)] using
      SphereTestFunction.norm_apply_le_sphereTestSeminorm τ (radialProj_mem_sphere hξ)

variable [MeasurableSpace E] [BorelSpace E]

/-- Sphere distribution associated to an integrable weight `w` on `Metric.ball (0 : E) 2`,
acting on `τ : SphereTestFunction E` by
`∫ ξ in Metric.ball (0 : E) 2, w ξ * SphereTestFunction.extendCLM τ (radialProj ξ)`. -/
def _root_.SphereDistribution.ofRadialBallWeight (w : E → ℂ)
    (hw : IntegrableOn w (Metric.ball (0 : E) 2) volume) : SphereDistribution E :=
  let f (τ : SphereTestFunction E) (ξ : E) : ℂ :=
    w ξ * SphereTestFunction.extendCLM τ (radialProj ξ)
  have hf : ∀ τ, IntegrableOn (f τ) (Metric.ball (0 : E) 2) volume := fun τ ↦ by
    exact (hw.norm.mul_const (SphereTestFunction.sphereTestSeminorm 0 τ)).mono'
      (hw.1.mul (((SphereTestFunction.extendCLM τ).continuous.measurable.comp
        (continuous_norm.measurable.inv.smul measurable_id)).aestronglyMeasurable))
      (ae_of_all _ fun ξ ↦ (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (norm_extendCLM_radialProj_le τ ξ) (norm_nonneg _)))
  let L : SphereTestFunction E →ₗ[ℂ] ℂ :=
    { toFun := fun τ ↦ ∫ ξ in Metric.ball (0 : E) 2, f τ ξ
      map_add' := fun τ₁ τ₂ ↦ by
        rw [show f (τ₁ + τ₂) = fun ξ ↦ f τ₁ ξ + f τ₂ ξ by
          ext ξ; dsimp only [f]; rw [map_add]; simp [mul_add], integral_add (hf τ₁) (hf τ₂)]
      map_smul' := fun c τ ↦ by
        simp [show f (c • τ) = fun ξ ↦ c * f τ ξ by
          ext ξ; dsimp only [f]; rw [map_smul]; simp [mul_left_comm], integral_const_mul] }
  { toLinearMap := L
    cont := by
      exact WithSeminorms.continuous_of_isBounded
        (SphereTestFunction.withSeminorms_sphereTestSeminorm (E := E)) (norm_withSeminorms ℂ ℂ) L
        fun _ ↦ ⟨{0}, ⟨∫ ξ in Metric.ball (0 : E) 2, ‖w ξ‖,
          integral_nonneg fun _ ↦ norm_nonneg _⟩, fun τ ↦ by
          rw [Finset.sup_singleton]
          exact (norm_integral_le_integral_norm (f τ)).trans <|
            (integral_mono (hf τ).norm (hw.norm.mul_const _) fun ξ ↦ (norm_mul _ _).trans_le
              (mul_le_mul_of_nonneg_left (norm_extendCLM_radialProj_le τ ξ)
                (norm_nonneg _))).trans_eq (integral_mul_const _ _)⟩ }

/-- **Single-layer property of weighted radial ball integrals**: for any `[Nontrivial E]` and
integrable weight `w` on `Metric.ball (0 : E) 2`, a tempered distribution `T` given by
`φ ↦ ∫ ξ in Metric.ball 0 2, w ξ * φ (radialProj ξ)` is a single-layer distribution on
`S^{d-1}`. -/
theorem isSingleLayer_integral_ball_radialProj [Nontrivial E] {w : E → ℂ}
    (hw : IntegrableOn w (Metric.ball (0 : E) 2) volume) {T : 𝓢'(E, ℂ)}
    (hT : ∀ φ : 𝓢(E, ℂ), T φ = ∫ ξ in Metric.ball (0 : E) 2, w ξ * φ (radialProj ξ)) :
    T.IsSingleLayer :=
  ⟨SphereDistribution.ofRadialBallWeight w hw, fun φ ↦ (hT φ).trans <|
    setIntegral_congr_ae measurableSet_ball ((by rw [ae_iff]; simp :
      ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0).mono fun ξ hne _ ↦ by
      dsimp; rw [SphereTestFunction.extendCLM_restrictToSphereCLM_apply_of_mem_sphere φ
        (radialProj_mem_sphere hne)])⟩

end Division

end TemperedDistribution

end DivisionCharacterizations

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Whenever `E` is nontrivial, `SphereTestFunction E` is nontrivial. -/
instance SphereTestFunction.instNontrivial [Nontrivial E] : Nontrivial (SphereTestFunction E) := by
  let τ : SphereTestFunction E := ⟨1, by
    convert Complex.ofRealCLM.contDiff.comp (contDiff_sphereCutoff (E := E)) using 1
    ext ξ; by_cases hξ : ξ = 0 <;>
      simp [hξ, sphereCutoff_eq_zero_of_norm_le (by norm_num : ‖(0 : E)‖ ≤ 1 / 2)]⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨⟨τ, 0, fun h ↦ one_ne_zero <|
    congrArg (fun f : SphereTestFunction E ↦ f ⟨radialProj x, radialProj_mem_sphere hx⟩) h⟩⟩

namespace TemperedDistribution

private def unitBump (e : E) : ContDiffBump e := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def bumpSchwartz (e : E) : 𝓢(E, ℂ) :=
  ((unitBump e).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (unitBump e).contDiff)

private theorem bumpSchwartz_eq_one_of_mem_ball {e ξ : E} (hξ : ξ ∈ Metric.ball e (1 / 2)) :
    bumpSchwartz e ξ = 1 :=
  (HasCompactSupport.toSchwartzMap_toFun _ _ ξ).trans <| by
    simp [(unitBump e).one_of_mem_closedBall (Metric.ball_subset_closedBall hξ)]

/-- Any Dirac delta supported at a point `e ∈ Metric.sphere (0 : E) 1` is a single-layer
distribution on `S^{d-1}`. -/
theorem isSingleLayer_delta_of_mem_sphere {e : E} (he : e ∈ Metric.sphere (0 : E) 1) :
    (delta e).IsSingleLayer :=
  (isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere _).mpr fun _ hφ ↦ hφ e he

/-- Positive non-vacuity witness: whenever `[Nontrivial E]`, there exists a nonzero single-layer
tempered distribution on `E`. -/
theorem exists_isSingleLayer_ne_zero [Nontrivial E] :
    ∃ T : 𝓢'(E, ℂ), T.IsSingleLayer ∧ T ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨delta (radialProj x), isSingleLayer_delta_of_mem_sphere (radialProj_mem_sphere hx),
    fun h0 ↦ one_ne_zero (α := ℂ) ?_⟩
  simpa [bumpSchwartz_eq_one_of_mem_ball (Metric.mem_ball_self (by norm_num))] using
    congrArg (fun S : 𝓢'(E, ℂ) ↦ S (bumpSchwartz (radialProj x))) h0

/-- The distributional support of any directional derivative `∂_{v} (delta e)` with
`e ∈ Metric.sphere (0 : E) 1` is contained in `Metric.sphere (0 : E) 1`. -/
theorem dsupport_lineDerivOp_delta_subset_sphere {e : E} (he : e ∈ Metric.sphere (0 : E) 1)
    (v : E) :
    Distribution.dsupport (∂_{v} (delta e) : 𝓢'(E, ℂ)) ⊆ Metric.sphere (0 : E) 1 :=
  (Distribution.TemperedDistribution.dsupport_lineDerivOp_subset v).trans
    ((Distribution.TemperedDistribution.dsupport_delta e).subset.trans (by simpa using he))

/-- **Sharpness witness**: for `e ∈ Metric.sphere (0 : E) 1`, the radial derivative
`∂_{e} (delta e)` has distributional support contained in `Metric.sphere (0 : E) 1`, yet is
NOT a single-layer distribution on `S^{d-1}`. -/
theorem not_isSingleLayer_lineDerivOp_delta {e : E} (he : e ∈ Metric.sphere (0 : E) 1) :
    ¬ (∂_{e} (delta e) : 𝓢'(E, ℂ)).IsSingleLayer := by
  intro hsl
  let g : E → ℂ := fun ξ ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := hasTemperateGrowth_normSq_sub_one E
  let φ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ g (bumpSchwartz e)
  have hzero : (∂_{e} (delta e) : 𝓢'(E, ℂ)) φ = 0 :=
    (isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere _).mp hsl φ fun ξ hξ ↦ by
      rw [SchwartzMap.smulLeftCLM_apply_apply hg, Metric.mem_sphere, dist_zero_right] at *
      simp [g, hξ]
  have hev : (φ : E → ℂ) =ᶠ[𝓝 e] g := by
    filter_upwards [Metric.ball_mem_nhds e (by norm_num : (0 : ℝ) < 1 / 2)] with ξ hξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, bumpSchwartz_eq_one_of_mem_ball hξ, smul_eq_mul,
      mul_one]
  have hg_fd : HasFDerivAt g (Complex.ofRealCLM.comp (2 • innerSL ℝ e)) e :=
    Complex.ofRealCLM.hasFDerivAt.comp e (((hasStrictFDerivAt_norm_sq e).hasFDerivAt).sub_const 1)
  have hval : (∂_{e} (delta e) : 𝓢'(E, ℂ)) φ = -2 := by
    rw [lineDerivOp_apply_apply, map_neg, delta_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      hev.fderiv_eq, hg_fd.fderiv]
    rw [Metric.mem_sphere, dist_zero_right] at he; simp [innerSL_apply_apply, he]
  rw [hzero] at hval; norm_num at hval

end TemperedDistribution

end Witnesses
