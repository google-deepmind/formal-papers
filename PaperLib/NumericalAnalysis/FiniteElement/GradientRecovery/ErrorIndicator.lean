module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.TensorLagrange

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Recovery-Based A Posteriori Error Indicators, Superconvergence, and Asymptotic Exactness

Develops the abstract Hilbert–Sobolev analysis of gradient-recovery a posteriori error indicators
(Zienkiewicz–Zhu / Polynomial-Preserving Recovery type) for `H^1(Ω)` finite element approximations
on open subsets `Ω ⊆ ℝ^d` and Cartesian hyperrectangle partitions `openBox a b`:

1. **Local & global recovery error indicators**: elementwise `L^2(K)` indicator
   `localErrorIndicator`, global `L^2(Ω)` indicator `globalErrorIndicator`, broken Cartesian mesh
   decomposition `globalErrorIndicator_sq_eq_sum_meshCell` and
   `globalErrorIndicator_eq_sqrt_sum_meshCell`, true `H^1` gradient error `gradientErrorNorm`,
   recovered gradient error `recoveredGradientErrorNorm`, and `effectivityIndex`.
2. **Superconvergence, two-sided reliability–efficiency & asymptotic exactness**: abstract
   superconvergence-from-supercloseness (`superconvergence_of_supercloseness`), two-sided error
   sandwich (`errorIndicator_two_sided_sandwich`,
   `abs_globalErrorIndicator_sub_gradientErrorNorm_le`,
   `errorIndicator_reliability_efficiency_of_ratio`), quantitative asymptotic exactness
   (`asymptotic_exactness_of_superconvergence`, `asymptotic_exactness_of_superconvergence_pow`),
   and filter convergence of the effectivity index to `1`
   (`tendsto_effectivityIndex_one_of_superconvergence`).

## References

* Ferhat Sindy, Annalisa Buffa, Marco Picasso, *A Recovery-Based Error Indicator for Finite
  Difference Methods*, arXiv:2601.11308 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FiniteElement

/-! ### 1. Local and Global Recovery-Based Error Indicators -/

section Indicators

private lemma memLp_sub_iteratedGradient_restrict {d : ℕ}
    {K Ω : Opens (EuclideanSpace ℝ (Fin d))} (hK : K ≤ Ω)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    MemLp (fun x ↦ g x - TauCeti.Wkp.iteratedGradient 0 u_h x) 2
      (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hmem : MemLp (fun x ↦ g x - TauCeti.Wkp.iteratedGradient 0 u_h x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp g).sub (Lp.memLp (TauCeti.Wkp.iteratedGradient 0 u_h))
  simpa [Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hK)] using
    hmem.restrict (K : Set (EuclideanSpace ℝ (Fin d)))

/-- Local recovery-based `L^2(K)` error indicator `‖g - ∇u_h‖_{L^2(K)}` on an open subdomain
`K ≤ Ω` for a recovered gradient field `g ∈ L^2(Ω; ℝ^d)` and `u_h ∈ W^{1, 2}(Ω)`. -/
noncomputable def localErrorIndicator {d : ℕ} {K Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (_hK : K ≤ Ω)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) : ℝ :=
  (eLpNorm (fun x ↦ g x - TauCeti.Wkp.iteratedGradient 0 u_h x) 2
    (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))).toReal

theorem localErrorIndicator_def {d : ℕ} {K Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hK : K ≤ Ω)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    localErrorIndicator hK g u_h =
      (eLpNorm (fun x ↦ g x - TauCeti.Wkp.iteratedGradient 0 u_h x) 2
        (volume.restrict (K : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  rfl

@[simp]
theorem localErrorIndicator_nonneg {d : ℕ} {K Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hK : K ≤ Ω)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    0 ≤ localErrorIndicator hK g u_h := by
  rw [localErrorIndicator_def]
  exact ENNReal.toReal_nonneg

/-- On the full domain `K = Ω`, `localErrorIndicator` coincides with the `L^2(Ω)` norm
`‖g - ∇u_h‖`. -/
theorem localErrorIndicator_self_eq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    localErrorIndicator (le_rfl : Ω ≤ Ω) g u_h =
      ‖g - TauCeti.Wkp.iteratedGradient 0 u_h‖ := by
  rw [localErrorIndicator_def, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae (Lp.coeFn_sub g (TauCeti.Wkp.iteratedGradient 0 u_h)).symm

/-- Integral representation of the squared local recovery error indicator over `K ≤ Ω`. -/
theorem localErrorIndicator_sq_eq_setIntegral {d : ℕ}
    {K Ω : Opens (EuclideanSpace ℝ (Fin d))} (hK : K ≤ Ω)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    localErrorIndicator hK g u_h ^ 2 =
      ∫ x in (K : Set (EuclideanSpace ℝ (Fin d))),
        ‖g x - TauCeti.Wkp.iteratedGradient 0 u_h x‖ ^ 2 := by
  have hmem := memLp_sub_iteratedGradient_restrict hK g u_h
  rw [localErrorIndicator_def,
    ← Lp.norm_toLp (fun x ↦ g x - TauCeti.Wkp.iteratedGradient 0 u_h x) hmem,
    MemLp.norm_toLp_sq]

/-- Domain monotonicity of the local error indicator under `K₁ ≤ K₂ ≤ Ω`. -/
theorem localErrorIndicator_mono {d : ℕ}
    {K₁ K₂ Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hK₁ : K₁ ≤ Ω) (hK₂ : K₂ ≤ Ω) (h₁₂ : K₁ ≤ K₂)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    localErrorIndicator hK₁ g u_h ≤ localErrorIndicator hK₂ g u_h := by
  rw [localErrorIndicator_def, localErrorIndicator_def]
  exact ENNReal.toReal_mono (memLp_sub_iteratedGradient_restrict hK₂ g u_h).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr h₁₂) le_rfl))

/-- The local error indicator on `K ≤ Ω` vanishes if and only if `g` agrees almost everywhere on
`K` with the weak gradient `∇u_h`. -/
theorem localErrorIndicator_eq_zero_iff {d : ℕ}
    {K Ω : Opens (EuclideanSpace ℝ (Fin d))} (hK : K ≤ Ω)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    localErrorIndicator hK g u_h = 0 ↔
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (K : Set (EuclideanSpace ℝ (Fin d)))]
          TauCeti.Wkp.iteratedGradient 0 u_h := by
  have hmem := memLp_sub_iteratedGradient_restrict hK g u_h
  rw [localErrorIndicator_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left hmem.eLpNorm_ne_top, eLpNorm_eq_zero_iff two_ne_zero]
  exact ⟨fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mp hx,
    fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mpr hx⟩

/-- Global recovery-based `L^2(Ω)` error indicator `‖g - ∇u_h‖_{L^2(Ω)}`. -/
noncomputable def globalErrorIndicator {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) : ℝ :=
  ‖g - TauCeti.Wkp.iteratedGradient 0 u_h‖

theorem globalErrorIndicator_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    globalErrorIndicator Ω g u_h = ‖g - TauCeti.Wkp.iteratedGradient 0 u_h‖ := by
  rfl

@[simp]
theorem globalErrorIndicator_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    0 ≤ globalErrorIndicator Ω g u_h := by
  rw [globalErrorIndicator_def]
  exact norm_nonneg _

theorem globalErrorIndicator_eq_localErrorIndicator_self {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    globalErrorIndicator Ω g u_h = localErrorIndicator (le_rfl : Ω ≤ Ω) g u_h := by
  rw [globalErrorIndicator_def, localErrorIndicator_self_eq]

theorem localErrorIndicator_le_globalErrorIndicator {d : ℕ}
    {K Ω : Opens (EuclideanSpace ℝ (Fin d))} (hK : K ≤ Ω)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    localErrorIndicator hK g u_h ≤ globalErrorIndicator Ω g u_h := by
  rw [globalErrorIndicator_eq_localErrorIndicator_self]
  exact localErrorIndicator_mono hK le_rfl hK g u_h

theorem globalErrorIndicator_sq_eq_setIntegral {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    globalErrorIndicator Ω g u_h ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖g x - TauCeti.Wkp.iteratedGradient 0 u_h x‖ ^ 2 := by
  rw [globalErrorIndicator_eq_localErrorIndicator_self, localErrorIndicator_sq_eq_setIntegral]

theorem globalErrorIndicator_eq_zero_iff {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume Ω 2 1) :
    globalErrorIndicator Ω g u_h = 0 ↔ g = TauCeti.Wkp.iteratedGradient 0 u_h := by
  rw [globalErrorIndicator_def, norm_eq_zero, sub_eq_zero]

/-- Squared global recovery error indicator splits additively across a Cartesian hyperrectangle
partition `{meshCell a b M α}`. -/
theorem globalErrorIndicator_sq_eq_sum_meshCell {d : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume (openBox a b) 2 1) :
    globalErrorIndicator (openBox a b) g u_h ^ 2 =
      ∑ α : CartesianCellIdx M,
        localErrorIndicator (meshCell_le hab α) g u_h ^ 2 := by
  have hint : IntegrableOn
      (fun x ↦ ‖g x - TauCeti.Wkp.iteratedGradient 0 u_h x‖ ^ 2)
      (openBox a b : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (memLp_sub_iteratedGradient_restrict (le_rfl : openBox a b ≤ openBox a b) g u_h)
      |>.integrable_norm_pow two_ne_zero
  rw [globalErrorIndicator_sq_eq_setIntegral, setIntegral_openBox_eq_sum_meshCell hab hM hint]
  exact Finset.sum_congr rfl fun α _ ↦
    (localErrorIndicator_sq_eq_setIntegral (meshCell_le hab α) g u_h).symm

/-- Global recovery error indicator as the Euclidean root-sum-of-squares of elementwise local
error indicators across `{meshCell a b M α}`. -/
theorem globalErrorIndicator_eq_sqrt_sum_meshCell {d : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume (openBox a b) 2 1) :
    globalErrorIndicator (openBox a b) g u_h =
      √(∑ α : CartesianCellIdx M,
        localErrorIndicator (meshCell_le hab α) g u_h ^ 2) := by
  rw [← globalErrorIndicator_sq_eq_sum_meshCell hab hM g u_h,
    Real.sqrt_sq (globalErrorIndicator_nonneg _ _ _)]

/-- True `H^1(Ω)` gradient error seminorm `|u - u_h|_{H^1(Ω)}` between `u, u_h ∈ W^{1, 2}(Ω)`. -/
noncomputable def gradientErrorNorm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u u_h : TauCeti.Wkp volume Ω 2 1) : ℝ :=
  sobolevSeminorm Ω 1 1 le_rfl (u - u_h)

theorem gradientErrorNorm_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u u_h : TauCeti.Wkp volume Ω 2 1) :
    gradientErrorNorm Ω u u_h = sobolevSeminorm Ω 1 1 le_rfl (u - u_h) := by
  rfl

@[simp]
theorem gradientErrorNorm_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u u_h : TauCeti.Wkp volume Ω 2 1) :
    0 ≤ gradientErrorNorm Ω u u_h := by
  rw [gradientErrorNorm_def]
  exact sobolevSeminorm_nonneg Ω 1 1 le_rfl (u - u_h)

private lemma iteratedGradient_zero_sub {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : TauCeti.Wkp volume Ω 2 1) :
    TauCeti.Wkp.iteratedGradient 0 (u - v) =
      TauCeti.Wkp.iteratedGradient 0 u - TauCeti.Wkp.iteratedGradient 0 v := by
  simp only [← TauCeti.Wkp.iteratedGradientL_apply, map_sub]

/-- The `H^1(Ω)` gradient error norm equals `‖∇u - ∇u_h‖_{L^2(Ω)}`. -/
theorem gradientErrorNorm_eq_norm_sub {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u u_h : TauCeti.Wkp volume Ω 2 1) :
    gradientErrorNorm Ω u u_h =
      ‖TauCeti.Wkp.iteratedGradient 0 u - TauCeti.Wkp.iteratedGradient 0 u_h‖ := by
  rw [gradientErrorNorm_def, sobolevSeminorm_succ_order Ω 0 1 le_rfl (u - u_h),
    lowerOrderN_self, iteratedGradient_zero_sub]

@[simp]
theorem gradientErrorNorm_self {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.Wkp volume Ω 2 1) :
    gradientErrorNorm Ω u u = 0 := by
  rw [gradientErrorNorm_eq_norm_sub, sub_self, norm_zero]

theorem gradientErrorNorm_comm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : TauCeti.Wkp volume Ω 2 1) :
    gradientErrorNorm Ω u v = gradientErrorNorm Ω v u := by
  rw [gradientErrorNorm_def, gradientErrorNorm_def]
  exact sobolevSeminorm_sub_comm Ω 1 1 le_rfl u v

theorem gradientErrorNorm_le_add {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v w : TauCeti.Wkp volume Ω 2 1) :
    gradientErrorNorm Ω u w ≤ gradientErrorNorm Ω u v + gradientErrorNorm Ω v w := by
  simpa only [gradientErrorNorm_eq_norm_sub] using
    norm_sub_le_norm_sub_add_norm_sub (TauCeti.Wkp.iteratedGradient 0 u)
      (TauCeti.Wkp.iteratedGradient 0 v) (TauCeti.Wkp.iteratedGradient 0 w)

/-- Broken Cartesian mesh decomposition of the squared `H^1` gradient error norm. -/
theorem gradientErrorNorm_sq_eq_sum_meshCell {d : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k)
    (u u_h : TauCeti.Wkp volume (openBox a b) 2 1) :
    gradientErrorNorm (openBox a b) u u_h ^ 2 =
      ∑ α : CartesianCellIdx M,
        gradientErrorNorm (meshCell a b M α)
          (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 u)
          (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 u_h) ^ 2 := by
  rw [gradientErrorNorm_def, sobolevSeminorm_sq_eq_sum_meshCell hab hM 1 1 le_rfl (u - u_h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_sub, ← gradientErrorNorm_def]

/-- `L^2(Ω)` error `‖∇u - g‖_{L^2(Ω)}` of a recovered gradient field `g` against the exact weak
gradient `∇u`. -/
noncomputable def recoveredGradientErrorNorm {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.Wkp volume Ω 2 1)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  ‖TauCeti.Wkp.iteratedGradient 0 u - g‖

theorem recoveredGradientErrorNorm_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.Wkp volume Ω 2 1)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    recoveredGradientErrorNorm Ω u g = ‖TauCeti.Wkp.iteratedGradient 0 u - g‖ := by
  rfl

@[simp]
theorem recoveredGradientErrorNorm_nonneg {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.Wkp volume Ω 2 1)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ recoveredGradientErrorNorm Ω u g := by
  rw [recoveredGradientErrorNorm_def]
  exact norm_nonneg _

theorem recoveredGradientErrorNorm_self {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.Wkp volume Ω 2 1) :
    recoveredGradientErrorNorm Ω u (TauCeti.Wkp.iteratedGradient 0 u) = 0 := by
  rw [recoveredGradientErrorNorm_def, sub_self, norm_zero]

@[simp]
theorem recoveredGradientErrorNorm_gradient_self {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.Wkp volume Ω 2 1) :
    recoveredGradientErrorNorm Ω u (TauCeti.W1p.gradient u) = 0 := by
  rw [← TauCeti.Wkp.iteratedGradient_zero, recoveredGradientErrorNorm_self]

/-- Triangle inequality splitting `‖∇u - g_h‖ ≤ ‖∇u - g_I‖ + ‖g_I - g_h‖` into recovery
consistency and discrete perturbation terms. -/
theorem recoveredGradientErrorNorm_le_add {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.Wkp volume Ω 2 1)
    (g_I g_h : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    recoveredGradientErrorNorm Ω u g_h ≤
      recoveredGradientErrorNorm Ω u g_I + ‖g_I - g_h‖ := by
  simpa only [recoveredGradientErrorNorm_def] using
    norm_sub_le_norm_sub_add_norm_sub (TauCeti.Wkp.iteratedGradient 0 u) g_I g_h

theorem recoveredGradientErrorNorm_le_globalErrorIndicator_add_gradientErrorNorm {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u u_h : TauCeti.Wkp volume Ω 2 1)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    recoveredGradientErrorNorm Ω u g ≤
      globalErrorIndicator Ω g u_h + gradientErrorNorm Ω u u_h := by
  rw [recoveredGradientErrorNorm_def, globalErrorIndicator_def, gradientErrorNorm_eq_norm_sub,
    add_comm, norm_sub_rev g (TauCeti.Wkp.iteratedGradient 0 u_h)]
  exact norm_sub_le_norm_sub_add_norm_sub (TauCeti.Wkp.iteratedGradient 0 u)
    (TauCeti.Wkp.iteratedGradient 0 u_h) g

/-- Effectivity index `η / err` comparing an a posteriori error estimator `η` to the true error
`err`. -/
noncomputable def effectivityIndex (η err : ℝ) : ℝ :=
  η / err

theorem effectivityIndex_def (η err : ℝ) :
    effectivityIndex η err = η / err := by
  rfl

theorem effectivityIndex_nonneg {η err : ℝ} (hη : 0 ≤ η) (herr : 0 ≤ err) :
    0 ≤ effectivityIndex η err := by
  rw [effectivityIndex_def]
  exact div_nonneg hη herr

@[simp]
theorem effectivityIndex_zero_left (err : ℝ) :
    effectivityIndex 0 err = 0 := by
  rw [effectivityIndex_def, zero_div]

@[simp]
theorem effectivityIndex_zero_right (η : ℝ) :
    effectivityIndex η 0 = 0 := by
  rw [effectivityIndex_def, div_zero]

theorem effectivityIndex_self {err : ℝ} (herr : err ≠ 0) :
    effectivityIndex err err = 1 := by
  rw [effectivityIndex_def, div_self herr]

end Indicators

/-! ### 2. Superconvergence, Two-Sided Sandwich, and Asymptotic Exactness -/

section SuperconvergenceAndExactness

/-- Abstract superconvergence from supercloseness: combining order-`h^{r+1}` recovery consistency
on an interpolant gradient `g_I = G_h u_I`, `H^1`-boundedness
`‖g_I - g_h‖ ≤ C_bdd |u_I - u_h|_{H^1}`, and order-`h^{r+ρ}` supercloseness
`|u_I - u_h|_{H^1} ≤ C_sc h^{r+ρ}` yields order-`h^{r+ρ}` recovered gradient superconvergence on
meshes with `0 < h ≤ H₀` and `ρ ≤ 1`. -/
theorem superconvergence_of_supercloseness {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u u_I u_h : TauCeti.Wkp volume Ω 2 1}
    {g_I g_h : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {r : ℕ} {h H₀ ρ C_cons C_bdd C_sc : ℝ}
    (hh : 0 < h) (hH₀ : h ≤ H₀) (hρ1 : ρ ≤ 1) (hC_bdd : 0 ≤ C_bdd)
    (hcons : recoveredGradientErrorNorm Ω u g_I ≤ C_cons * h ^ (r + 1))
    (hbdd : ‖g_I - g_h‖ ≤ C_bdd * sobolevSeminorm Ω 1 1 le_rfl (u_I - u_h))
    (hsc : sobolevSeminorm Ω 1 1 le_rfl (u_I - u_h) ≤ C_sc * h ^ ((r : ℝ) + ρ)) :
    recoveredGradientErrorNorm Ω u g_h ≤
      (C_cons * H₀ ^ (1 - ρ) + C_bdd * C_sc) * h ^ ((r : ℝ) + ρ) := by
  have hC_cons : 0 ≤ C_cons :=
    nonneg_of_mul_nonneg_left ((recoveredGradientErrorNorm_nonneg Ω u g_I).trans hcons)
      (pow_pos hh (r + 1))
  have hpow_split : h ^ (r + 1) = h ^ (1 - ρ) * h ^ ((r : ℝ) + ρ) := by
    rw [← Real.rpow_natCast h (r + 1), ← Real.rpow_add hh]
    congr 1; push_cast; ring
  have hpow_le : h ^ (1 - ρ) ≤ H₀ ^ (1 - ρ) :=
    Real.rpow_le_rpow hh.le hH₀ (sub_nonneg.mpr hρ1)
  have hterm1 : recoveredGradientErrorNorm Ω u g_I ≤
      C_cons * H₀ ^ (1 - ρ) * h ^ ((r : ℝ) + ρ) := by
    refine hcons.trans ?_
    rw [hpow_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le hC_cons) (Real.rpow_nonneg hh.le _)
  have hterm2 : ‖g_I - g_h‖ ≤ C_bdd * C_sc * h ^ ((r : ℝ) + ρ) := by
    refine hbdd.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsc hC_bdd
  calc recoveredGradientErrorNorm Ω u g_h
      ≤ recoveredGradientErrorNorm Ω u g_I + ‖g_I - g_h‖ :=
        recoveredGradientErrorNorm_le_add Ω u g_I g_h
    _ ≤ C_cons * H₀ ^ (1 - ρ) * h ^ ((r : ℝ) + ρ) +
          C_bdd * C_sc * h ^ ((r : ℝ) + ρ) := add_le_add hterm1 hterm2
    _ = (C_cons * H₀ ^ (1 - ρ) + C_bdd * C_sc) * h ^ ((r : ℝ) + ρ) := by ring

/-- Specialization of `superconvergence_of_supercloseness` to normalized mesh sizes `0 < h ≤ 1`,
where `H₀ = 1` simplifies the constant to `C_cons + C_bdd * C_sc`. -/
theorem superconvergence_of_supercloseness_le_one {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u u_I u_h : TauCeti.Wkp volume Ω 2 1}
    {g_I g_h : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {r : ℕ} {h ρ C_cons C_bdd C_sc : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hρ1 : ρ ≤ 1) (hC_bdd : 0 ≤ C_bdd)
    (hcons : recoveredGradientErrorNorm Ω u g_I ≤ C_cons * h ^ (r + 1))
    (hbdd : ‖g_I - g_h‖ ≤ C_bdd * sobolevSeminorm Ω 1 1 le_rfl (u_I - u_h))
    (hsc : sobolevSeminorm Ω 1 1 le_rfl (u_I - u_h) ≤ C_sc * h ^ ((r : ℝ) + ρ)) :
    recoveredGradientErrorNorm Ω u g_h ≤
      (C_cons + C_bdd * C_sc) * h ^ ((r : ℝ) + ρ) := by
  have h := superconvergence_of_supercloseness hh hh1 hρ1 hC_bdd hcons hbdd hsc
  rwa [Real.one_rpow, mul_one] at h

/-- Full-order (`ρ = 1`) specialization of superconvergence from supercloseness: no upper bound
`H₀` on `h` is needed when supercloseness holds at the full order `h^{r+1}`. -/
theorem superconvergence_of_supercloseness_full_order {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u u_I u_h : TauCeti.Wkp volume Ω 2 1}
    {g_I g_h : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {r : ℕ} {h C_cons C_bdd C_sc : ℝ}
    (hC_bdd : 0 ≤ C_bdd)
    (hcons : recoveredGradientErrorNorm Ω u g_I ≤ C_cons * h ^ (r + 1))
    (hbdd : ‖g_I - g_h‖ ≤ C_bdd * sobolevSeminorm Ω 1 1 le_rfl (u_I - u_h))
    (hsc : sobolevSeminorm Ω 1 1 le_rfl (u_I - u_h) ≤ C_sc * h ^ (r + 1)) :
    recoveredGradientErrorNorm Ω u g_h ≤ (C_cons + C_bdd * C_sc) * h ^ (r + 1) := by
  calc recoveredGradientErrorNorm Ω u g_h
      ≤ recoveredGradientErrorNorm Ω u g_I + ‖g_I - g_h‖ :=
        recoveredGradientErrorNorm_le_add Ω u g_I g_h
    _ ≤ C_cons * h ^ (r + 1) + C_bdd * (C_sc * h ^ (r + 1)) :=
        add_le_add hcons (hbdd.trans (mul_le_mul_of_nonneg_left hsc hC_bdd))
    _ = (C_cons + C_bdd * C_sc) * h ^ (r + 1) := by ring

/-- Two-sided a posteriori error sandwich bounding `gradientErrorNorm Ω u u_h` above and below by
`globalErrorIndicator Ω g u_h ± recoveredGradientErrorNorm Ω u g`. -/
theorem errorIndicator_two_sided_sandwich {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u u_h : TauCeti.Wkp volume Ω 2 1)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    -recoveredGradientErrorNorm Ω u g + globalErrorIndicator Ω g u_h ≤
        gradientErrorNorm Ω u u_h ∧
      gradientErrorNorm Ω u u_h ≤
        recoveredGradientErrorNorm Ω u g + globalErrorIndicator Ω g u_h := by
  rw [recoveredGradientErrorNorm_def, globalErrorIndicator_def, gradientErrorNorm_eq_norm_sub]
  constructor
  · have h1 := norm_sub_le_norm_sub_add_norm_sub g
      (TauCeti.Wkp.iteratedGradient 0 u) (TauCeti.Wkp.iteratedGradient 0 u_h)
    rw [norm_sub_rev g (TauCeti.Wkp.iteratedGradient 0 u)] at h1
    linarith
  · exact norm_sub_le_norm_sub_add_norm_sub (TauCeti.Wkp.iteratedGradient 0 u) g
      (TauCeti.Wkp.iteratedGradient 0 u_h)

/-- Reverse-triangle estimate bounding the discrepancy between the global recovery error indicator
and the true `H^1` gradient error by the recovered gradient error `‖∇u - g‖_{L^2(Ω)}`. -/
theorem abs_globalErrorIndicator_sub_gradientErrorNorm_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u u_h : TauCeti.Wkp volume Ω 2 1)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    |globalErrorIndicator Ω g u_h - gradientErrorNorm Ω u u_h| ≤
      recoveredGradientErrorNorm Ω u g := by
  obtain ⟨hlow, hupp⟩ := errorIndicator_two_sided_sandwich Ω u u_h g
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit reliability and efficiency bounds under relative recovery accuracy
`‖∇u - g‖ ≤ θ |u - u_h|_{H^1}`: `(1 - θ) |u - u_h|_{H^1} ≤ η ≤ (1 + θ) |u - u_h|_{H^1}`. -/
theorem errorIndicator_reliability_efficiency_of_ratio {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u u_h : TauCeti.Wkp volume Ω 2 1}
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {θ : ℝ}
    (hθ : recoveredGradientErrorNorm Ω u g ≤ θ * gradientErrorNorm Ω u u_h) :
    (1 - θ) * gradientErrorNorm Ω u u_h ≤ globalErrorIndicator Ω g u_h ∧
      globalErrorIndicator Ω g u_h ≤ (1 + θ) * gradientErrorNorm Ω u u_h := by
  obtain ⟨hlow, hupp⟩ := abs_le.mp (abs_globalErrorIndicator_sub_gradientErrorNorm_le Ω u u_h g)
  constructor <;> linarith

/-- Quantitative asymptotic exactness of the recovery-based error indicator: if the true gradient
error satisfies the lower bound `C₁ h^r ≤ |u - u_h|_{H^1(Ω)}` (`C₁ > 0, h > 0`) and the recovered
gradient superconverges at rate `C_sup h^{r+ρ}`, then the effectivity index satisfies
`|θ_h - 1| ≤ (C_sup / C₁) h^ρ`. -/
theorem asymptotic_exactness_of_superconvergence {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u u_h : TauCeti.Wkp volume Ω 2 1}
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {r : ℕ} {C₁ C_sup h ρ : ℝ}
    (hC₁ : 0 < C₁) (hh : 0 < h)
    (hlow : C₁ * h ^ (r : ℝ) ≤ gradientErrorNorm Ω u u_h)
    (hsup : recoveredGradientErrorNorm Ω u g ≤ C_sup * h ^ ((r : ℝ) + ρ)) :
    |effectivityIndex (globalErrorIndicator Ω g u_h) (gradientErrorNorm Ω u u_h) - 1| ≤
      (C_sup / C₁) * h ^ ρ := by
  have hhr_pos : 0 < h ^ (r : ℝ) := Real.rpow_pos_of_pos hh (r : ℝ)
  have hden_pos : 0 < C₁ * h ^ (r : ℝ) := mul_pos hC₁ hhr_pos
  have herr_pos : 0 < gradientErrorNorm Ω u u_h := hden_pos.trans_le hlow
  have habs_le : |globalErrorIndicator Ω g u_h - gradientErrorNorm Ω u u_h| ≤
      C_sup * h ^ ((r : ℝ) + ρ) :=
    (abs_globalErrorIndicator_sub_gradientErrorNorm_le Ω u u_h g).trans hsup
  rw [effectivityIndex_def, div_sub_one herr_pos.ne', abs_div, abs_of_pos herr_pos]
  calc |globalErrorIndicator Ω g u_h - gradientErrorNorm Ω u u_h| / gradientErrorNorm Ω u u_h
      ≤ (C_sup * h ^ ((r : ℝ) + ρ)) / (C₁ * h ^ (r : ℝ)) :=
        div_le_div₀ ((abs_nonneg _).trans habs_le) habs_le hden_pos hlow
    _ = (C_sup / C₁) * h ^ ρ := by
        rw [Real.rpow_add hh (r : ℝ) ρ]
        field_simp [hC₁.ne', hhr_pos.ne']

/-- Natural-power variant of `asymptotic_exactness_of_superconvergence` using `C₁ * h ^ r`
(`r : ℕ`) directly in the gradient-error lower bound. -/
theorem asymptotic_exactness_of_superconvergence_pow {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u u_h : TauCeti.Wkp volume Ω 2 1}
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {r : ℕ} {C₁ C_sup h ρ : ℝ}
    (hC₁ : 0 < C₁) (hh : 0 < h)
    (hlow : C₁ * h ^ r ≤ gradientErrorNorm Ω u u_h)
    (hsup : recoveredGradientErrorNorm Ω u g ≤ C_sup * h ^ ((r : ℝ) + ρ)) :
    |effectivityIndex (globalErrorIndicator Ω g u_h) (gradientErrorNorm Ω u u_h) - 1| ≤
      (C_sup / C₁) * h ^ ρ :=
  asymptotic_exactness_of_superconvergence hC₁ hh (by rwa [Real.rpow_natCast]) hsup

/-- Filter-limit asymptotic exactness (`θ_h → 1` as `h → 0⁺`): along any mesh family indexed by
`ι` with `h i > 0`, `h i → 0`, uniform lower-order saturation
`C₁ (h i)^r ≤ |u - u_h i|_{H^1}`, and superconvergence `‖∇u - g_h i‖ ≤ C_sup (h i)^{r+ρ}` with
`ρ > 0`, the effectivity index converges to `1`. -/
theorem tendsto_effectivityIndex_one_of_superconvergence {ι : Type*} {l : Filter ι}
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : TauCeti.Wkp volume Ω 2 1}
    {u_h : ι → TauCeti.Wkp volume Ω 2 1}
    {g_h : ι → Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {r : ℕ} {C₁ C_sup ρ : ℝ} {h : ι → ℝ}
    (hC₁ : 0 < C₁) (hρ : 0 < ρ)
    (hh_pos : ∀ᶠ i in l, 0 < h i) (hh_lim : Tendsto h l (𝓝 0))
    (hlow : ∀ᶠ i in l, C₁ * (h i) ^ (r : ℝ) ≤ gradientErrorNorm Ω u (u_h i))
    (hsup : ∀ᶠ i in l,
      recoveredGradientErrorNorm Ω u (g_h i) ≤ C_sup * (h i) ^ ((r : ℝ) + ρ)) :
    Tendsto (fun i ↦
      effectivityIndex (globalErrorIndicator Ω (g_h i) (u_h i))
        (gradientErrorNorm Ω u (u_h i))) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrpow : Tendsto (fun i ↦ (C_sup / C₁) * (h i) ^ ρ) l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ (h i) ^ ρ) l (𝓝 ((0 : ℝ) ^ ρ)) :=
      (Real.continuousAt_rpow_const 0 ρ (Or.inr hρ.le)).tendsto.comp hh_lim
    rw [Real.zero_rpow hρ.ne'] at h0
    simpa only [mul_zero] using h0.const_mul (C_sup / C₁)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
  filter_upwards [hh_pos, hlow, hsup] with i hhi hlowi hsupi
  rw [Real.norm_eq_abs]
  exact asymptotic_exactness_of_superconvergence hC₁ hhi hlowi hsupi

end SuperconvergenceAndExactness

end FiniteElement
end
