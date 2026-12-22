module

public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Probability.Copula.GeneralSklar
public import PaperLib.Statistics.Dependence.Chatterjee
public import PaperLib.Statistics.Dependence.CopulaFunctionals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Markov Product of Bivariate Copulas and the $\Psi$ Transformation

This module develops the Darsow–Nguyen–Olsen **Markov product** (star product) `C.markovProd D` of
two bivariate copulas `C` and `D`, together with Fuglede's symmetric dependence transformation
`C.psi := C.swap.markovProd C`, and establishes its bridge to Spearman's footrule and Chatterjee's
regression dependence coefficient:

1. **Copula Partial Integrability and Order**: interval integrability of horizontal partial
   derivatives `C.firstPartial` and their pointwise products, boundary evaluations at `v = 0` and
   `v = 1`, and almost-everywhere monotonicity `C.firstPartial u v₁ ≤ C.firstPartial u v₂` for
   `v₁ ≤ v₂` from two-increasingness.
2. **Markov Product (`C * D`)**: the copula `(C.markovProd D)(u, v) = ∫₀¹ ∂₂ C(u, t) ∂₁ D(t, v) dt`
   (Darsow–Nguyen–Olsen 1992, Theorem 2.1), transpose covariance
   `(C.markovProd D).swap = D.swap.markovProd C.swap`, identity laws for `Copula.frechetUpper`,
   zero laws for `Copula.indep`, and closed-form actions of `Copula.frechetLower`.
3. **Transformation `Ψ(C) = C^⊤ * C` and Spearman's Footrule**: symmetry of `C.psi`, closed-form
   evaluations on `indep`, `frechetUpper`, `frechetLower`, and `fgm`, Fuglede's diagonal dominance
   inequality `u² ≤ C.psi.diagSection u` (Fuglede 2024, Corollary 1), Spearman's footrule
   `C.spearmanFootrule = 6 ∫₀¹ C(u, u) du - 2`, and the identity
   `C.detteSiburgStoimenov = C.psi.spearmanFootrule`.

## Main declarations

* `ProbabilityTheory.Copula.intervalIntegrable_firstPartial`,
  `ProbabilityTheory.Copula.intervalIntegrable_firstPartial_mul`,
  `ProbabilityTheory.Copula.firstPartial_zero_right`,
  `ProbabilityTheory.Copula.firstPartial_one_right_of_mem_Ioo`,
  `ProbabilityTheory.Copula.firstPartial_le_firstPartial_of_le`: interval integrability, boundary
  values, and a.e. monotonicity of horizontal copula partials.
* `ProbabilityTheory.Copula.markovProd`, `ProbabilityTheory.Copula.markovProd_apply`,
  `ProbabilityTheory.Copula.swap_markovProd`: the Markov product copula and transpose law.
* `ProbabilityTheory.Copula.markovProd_indep_left`,
  `ProbabilityTheory.Copula.markovProd_indep_right`,
  `ProbabilityTheory.Copula.markovProd_frechetUpper_left`,
  `ProbabilityTheory.Copula.markovProd_frechetUpper_right`,
  `ProbabilityTheory.Copula.markovProd_frechetLower_left`,
  `ProbabilityTheory.Copula.markovProd_frechetLower_right`: action of `indep`, `frechetUpper`,
  and `frechetLower` under the Markov product.
* `ProbabilityTheory.Copula.psi`, `ProbabilityTheory.Copula.psi_def`,
  `ProbabilityTheory.Copula.psi_apply`, `ProbabilityTheory.Copula.isSymmetric_psi`,
  `ProbabilityTheory.Copula.psi_indep`, `ProbabilityTheory.Copula.psi_frechetUpper`,
  `ProbabilityTheory.Copula.psi_frechetLower`, `ProbabilityTheory.Copula.psi_fgm`,
  `ProbabilityTheory.Copula.sq_le_diagSection_psi`,
  `ProbabilityTheory.Copula.exists_psi_ne_indep_ne_frechetUpper`: the `Ψ` transformation and
  diagonal dominance.
* `ProbabilityTheory.Copula.detteSiburgStoimenov_eq_spearmanFootrule_psi`: identity between
  Chatterjee/Dette–Siburg–Stoimenov dependence and Spearman's footrule via `Ψ`.

## References

* Roman Drnovšek, Damjana Kokol Bukovšek, Nik Stopar, *On diagonal sections of Markov products
  of copulas*, arXiv:2610.13846 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

private lemma setIntegral_Icc_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, f x) = ∫ x in (0 : ℝ)..1, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_subtypeVal.map_eq,
    unitInterval.measurableEmbedding_subtypeVal.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, setIntegral_Icc_eq_intervalIntegral]

private lemma ae_union_Ioo_eq_Ioc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (Set.Ioo (0 : ℝ) c ∪ Set.Ioo c 1 : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := by
  have h1 : (Set.Ioo (0 : ℝ) c : Set ℝ) =ᵐ[volume] Set.Icc (0 : ℝ) c := Ioo_ae_eq_Icc
  have h2 : (Set.Ioo c 1 : Set ℝ) =ᵐ[volume] Set.Ioc c 1 := Ioo_ae_eq_Ioc
  have h3 : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := Ioc_ae_eq_Icc.symm
  exact ((h1.union h2).trans (by rw [Icc_union_Ioc_eq_Icc hc0 hc1])).trans h3

namespace Copula

private lemma measurable_firstPartial_left (C : Copula) (v : ℝ) :
    Measurable (fun u ↦ C.firstPartial u v) :=
  C.measurable_uncurry_firstPartial.comp (measurable_id.prodMk measurable_const)

/-- Every horizontal copula partial derivative `u ↦ C.firstPartial u v` is interval integrable on
every compact interval `a..b`. -/
theorem intervalIntegrable_firstPartial (C : Copula) (a b v : ℝ) :
    IntervalIntegrable (fun u ↦ C.firstPartial u v) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hle : volume (Set.Ioc a b) < ∞ := by simp [Real.volume_Ioc]
  refine Integrable.mono' (integrableOn_const (hs := hle.ne) (C := 1))
    (C.measurable_firstPartial_left v).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [C.firstPartial_nonneg u v], C.firstPartial_le_one u v⟩

/-- The product `u ↦ C₁.firstPartial u v₁ * C₂.firstPartial u v₂` of two horizontal copula partial
derivatives is interval integrable on every compact interval `a..b`. -/
theorem intervalIntegrable_firstPartial_mul (C₁ C₂ : Copula) (a b v₁ v₂ : ℝ) :
    IntervalIntegrable (fun u ↦ C₁.firstPartial u v₁ * C₂.firstPartial u v₂) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hle : volume (Set.Ioc a b) < ∞ := by simp [Real.volume_Ioc]
  have hm : Measurable (fun u ↦ C₁.firstPartial u v₁ * C₂.firstPartial u v₂) :=
    (C₁.measurable_firstPartial_left v₁).mul (C₂.measurable_firstPartial_left v₂)
  refine Integrable.mono' (integrableOn_const (hs := hle.ne) (C := 1)) hm.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (C₁.firstPartial_nonneg u v₁)
    (C₂.firstPartial_nonneg u v₂))]
  exact (mul_le_mul_of_nonneg_left (C₂.firstPartial_le_one u v₂)
    (C₁.firstPartial_nonneg u v₁)).trans (by simpa using C₁.firstPartial_le_one u v₁)

/-- Groundedness of the horizontal partial derivative at `v = 0`. -/
theorem firstPartial_zero_right (C : Copula) (u : ℝ) : C.firstPartial u 0 = 0 := by
  have hzero : (fun s : ℝ ↦ C.cdf s 0) = fun _ ↦ 0 := funext fun s ↦ C.cdf_of_nonpos_right s le_rfl
  rw [firstPartial_apply, hzero, deriv_const]

/-- For interior `u ∈ (0, 1)`, the horizontal partial derivative at `v = 1` equals `1`. -/
theorem firstPartial_one_right_of_mem_Ioo (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    C.firstPartial u 1 = 1 := by
  have hev : (fun s : ℝ ↦ C.cdf s 1) =ᶠ[𝓝 u] id := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    rw [C.cdf_of_one_le_right s le_rfl, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hs)]
    rfl
  rw [firstPartial_apply]
  exact ((hasDerivAt_id u).congr_of_eventuallyEq hev).deriv

private lemma monotone_cdf_left_aux (C : Copula) (v : ℝ) : Monotone (fun s ↦ C.cdf s v) := by
  intro s₁ s₂ hs
  dsimp only
  rw [cdf_def, cdf_def]
  exact C.mono_left (monotone_projIcc zero_le_one hs) _

private lemma cdf_eq_apply_projIcc (C : Copula) (s : ℝ) (v : unitInterval) :
    C.cdf s v = C (Set.projIcc 0 1 zero_le_one s) v := by
  rw [cdf_def]
  congr 1
  exact Subtype.ext (by simp [Set.projIcc_of_mem zero_le_one v.property])

/-- Monotonicity of horizontal copula partials in the second argument almost everywhere: if
`v₁ ≤ v₂` in `unitInterval`, then `C.firstPartial u v₁ ≤ C.firstPartial u v₂` for Lebesgue-a.e.
`u : ℝ`. -/
theorem firstPartial_le_firstPartial_of_le (C : Copula) {v₁ v₂ : unitInterval} (hv : v₁ ≤ v₂) :
    ∀ᵐ u ∂volume, C.firstPartial u v₁ ≤ C.firstPartial u v₂ := by
  have h1 : ∀ᵐ u ∂volume, DifferentiableAt ℝ (fun s ↦ C.cdf s v₁) u :=
    (C.monotone_cdf_left_aux v₁).ae_differentiableAt
  have h2 : ∀ᵐ u ∂volume, DifferentiableAt ℝ (fun s ↦ C.cdf s v₂) u :=
    (C.monotone_cdf_left_aux v₂).ae_differentiableAt
  have hmono : Monotone (fun s : ℝ ↦ C.cdf s v₂ - C.cdf s v₁) := by
    intro s₁ s₂ hs
    dsimp only
    have hrect := C.rectVol_nonneg (monotone_projIcc zero_le_one hs) hv
    rw [rectVol_def, ← C.cdf_eq_apply_projIcc s₂ v₂, ← C.cdf_eq_apply_projIcc s₂ v₁,
      ← C.cdf_eq_apply_projIcc s₁ v₂, ← C.cdf_eq_apply_projIcc s₁ v₁] at hrect
    linarith
  filter_upwards [h1, h2] with u hu1 hu2
  have hsub : HasDerivAt (fun s : ℝ ↦ C.cdf s v₂ - C.cdf s v₁)
      (C.firstPartial u v₂ - C.firstPartial u v₁) u := by
    rw [firstPartial_apply, firstPartial_apply]
    exact hu2.hasDerivAt.fun_sub hu1.hasDerivAt
  have hn : 0 ≤ deriv (fun s : ℝ ↦ C.cdf s v₂ - C.cdf s v₁) u := hmono.deriv_nonneg
  rw [hsub.deriv] at hn
  linarith

private lemma firstPartial_swap_one_left_ae (C : Copula) (u : unitInterval) :
    (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u) = u := by
  rw [C.swap.intervalIntegral_firstPartial_eq_sub 0 1 u,
    C.swap.cdf_of_one_le_left le_rfl u, C.swap.cdf_of_nonpos_left le_rfl u, sub_zero,
    Set.projIcc_val]

/-- The **Markov product** `(C * D)(u, v) = ∫₀¹ ∂₂ C(u, t) ∂₁ D(t, v) dt` of two bivariate
copulas `C` and `D` (Darsow–Nguyen–Olsen 1992, Theorem 2.1), realized via `C.swap.firstPartial`
and `D.firstPartial`. -/
def markovProd (C D : Copula) : Copula where
  toFun u v := ∫ t in (0 : ℝ)..1, C.swap.firstPartial t (u : ℝ) * D.firstPartial t (v : ℝ)
  zero_right' u := by
    simp only [Icc.coe_zero, firstPartial_zero_right, mul_zero, intervalIntegral.integral_zero]
  zero_left' v := by
    simp only [Icc.coe_zero, firstPartial_zero_right, zero_mul, intervalIntegral.integral_zero]
  one_right' u := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ C.swap.firstPartial t u * D.firstPartial t (1 : unitInterval))
        (fun t : ℝ ↦ C.swap.firstPartial t u) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      rw [Icc.coe_one, D.firstPartial_one_right_of_mem_Ioo ht, mul_one]
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        C.swap.firstPartial t u * D.firstPartial t (1 : unitInterval) =
          C.swap.firstPartial t u := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hcongr)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le zero_le_one, firstPartial_swap_one_left_ae]
  one_left' v := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ C.swap.firstPartial t (1 : unitInterval) * D.firstPartial t v)
        (fun t : ℝ ↦ D.firstPartial t v) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      rw [Icc.coe_one, C.swap.firstPartial_one_right_of_mem_Ioo ht, one_mul]
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        C.swap.firstPartial t (1 : unitInterval) * D.firstPartial t v = D.firstPartial t v := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hcongr)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le zero_le_one, D.intervalIntegral_firstPartial_eq_sub 0 1 v,
      D.cdf_of_one_le_left le_rfl v, D.cdf_of_nonpos_left le_rfl v, sub_zero, Set.projIcc_val]
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have hi22 := C.swap.intervalIntegrable_firstPartial_mul D 0 1 u₂ v₂
    have hi21 := C.swap.intervalIntegrable_firstPartial_mul D 0 1 u₂ v₁
    have hi12 := C.swap.intervalIntegrable_firstPartial_mul D 0 1 u₁ v₂
    have hi11 := C.swap.intervalIntegrable_firstPartial_mul D 0 1 u₁ v₁
    have halg : (fun t : ℝ ↦
        (C.swap.firstPartial t u₂ * D.firstPartial t v₂ -
          C.swap.firstPartial t u₂ * D.firstPartial t v₁) -
        (C.swap.firstPartial t u₁ * D.firstPartial t v₂ -
          C.swap.firstPartial t u₁ * D.firstPartial t v₁)) =
        fun t ↦ (C.swap.firstPartial t u₂ - C.swap.firstPartial t u₁) *
          (D.firstPartial t v₂ - D.firstPartial t v₁) := funext fun _ ↦ by ring
    have heq :
        (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₂ * D.firstPartial t v₂) -
          (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₂ * D.firstPartial t v₁) -
          (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₁ * D.firstPartial t v₂) +
          (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₁ * D.firstPartial t v₁) =
        ∫ t in (0 : ℝ)..1, (C.swap.firstPartial t u₂ - C.swap.firstPartial t u₁) *
          (D.firstPartial t v₂ - D.firstPartial t v₁) := by
      have s1 := intervalIntegral.integral_sub hi22 hi21
      have s2 := intervalIntegral.integral_sub hi12 hi11
      have s12 := intervalIntegral.integral_sub (hi22.sub hi21) (hi12.sub hi11)
      rw [show (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₂ * D.firstPartial t v₂) -
          (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₂ * D.firstPartial t v₁) -
          (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₁ * D.firstPartial t v₂) +
          (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₁ * D.firstPartial t v₁) =
        ((∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₂ * D.firstPartial t v₂) -
          (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₂ * D.firstPartial t v₁)) -
        ((∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₁ * D.firstPartial t v₂) -
          (∫ t in (0 : ℝ)..1, C.swap.firstPartial t u₁ * D.firstPartial t v₁)) by ring]
      rw [← s1, ← s2, ← s12, halg]
    rw [heq, intervalIntegral.integral_of_le zero_le_one]
    refine integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
    have hC := C.swap.firstPartial_le_firstPartial_of_le hu
    have hD := D.firstPartial_le_firstPartial_of_le hv
    filter_upwards [hC, hD] with t htC htD _
    exact mul_nonneg (sub_nonneg.mpr htC) (sub_nonneg.mpr htD)

/-- Pointwise evaluation of `Copula.markovProd`. -/
theorem markovProd_apply (C D : Copula) (u v : unitInterval) :
    C.markovProd D u v =
      ∫ t in (0 : ℝ)..1, C.swap.firstPartial t (u : ℝ) * D.firstPartial t (v : ℝ) := by
  rw [← Copula.toFun_eq_coe]; rfl

/-- Transpose covariance of the Markov product: `(C * D)^⊤ = D^⊤ * C^⊤`. -/
theorem swap_markovProd (C D : Copula) :
    (C.markovProd D).swap = D.swap.markovProd C.swap := by
  ext u v
  simp only [swap_apply, markovProd_apply, swap_swap]
  congr 1; ext t; ring

private lemma firstPartial_indep_of_mem_Ioo {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : indep.firstPartial u v = v := by
  have hev : (fun s : ℝ ↦ indep.cdf s v) =ᶠ[𝓝 u] fun s ↦ s * v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    rw [cdf_of_mem_Icc indep (Set.Ioo_subset_Icc_self hs) hv, indep_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ s * v) v u := by
    simpa [one_mul] using (hasDerivAt_id u).mul_const v
  rw [firstPartial_apply]
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma firstPartial_frechetUpper_of_lt {u v : ℝ} (hu0 : 0 < u) (huv : u < v)
    (hv1 : v < 1) : frechetUpper.firstPartial u v = 1 := by
  have hev : (fun s : ℝ ↦ frechetUpper.cdf s v) =ᶠ[𝓝 u] fun s ↦ s := by
    filter_upwards [Ioo_mem_nhds hu0 huv] with s hs
    rw [cdf_of_mem_Icc frechetUpper ⟨hs.1.le, (hs.2.trans hv1).le⟩ ⟨(hu0.trans huv).le, hv1.le⟩,
      frechetUpper_apply, min_eq_left hs.2.le]
  rw [firstPartial_apply]
  exact ((hasDerivAt_id u).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_frechetUpper_of_gt {u v : ℝ} (hv0 : 0 < v) (hvu : v < u)
    (hu1 : u < 1) : frechetUpper.firstPartial u v = 0 := by
  have hev : (fun s : ℝ ↦ frechetUpper.cdf s v) =ᶠ[𝓝 u] fun _ ↦ v := by
    filter_upwards [Ioo_mem_nhds hvu hu1] with s hs
    rw [cdf_of_mem_Icc frechetUpper ⟨(hv0.trans hs.1).le, hs.2.le⟩ ⟨hv0.le, (hvu.trans hu1).le⟩,
      frechetUpper_apply, min_eq_right hs.1.le]
  rw [firstPartial_apply]
  exact ((hasDerivAt_const u v).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_frechetLower_of_lt {u v : ℝ} (hu0 : 0 < u) (huv : u < 1 - v)
    (hv0 : 0 < v) : frechetLower.firstPartial u v = 0 := by
  have hv1 : v < 1 := by linarith
  have hev : (fun s : ℝ ↦ frechetLower.cdf s v) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hu0 huv] with s hs
    rw [cdf_of_mem_Icc frechetLower ⟨hs.1.le, by linarith [hs.2]⟩ ⟨hv0.le, hv1.le⟩,
      frechetLower_apply, max_eq_right (by linarith [hs.2])]
  rw [firstPartial_apply]
  exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_frechetLower_of_gt {u v : ℝ} (hv1 : v < 1) (huv : 1 - v < u)
    (hu1 : u < 1) : frechetLower.firstPartial u v = 1 := by
  have hv0 : 0 < v := by linarith
  have hev : (fun s : ℝ ↦ frechetLower.cdf s v) =ᶠ[𝓝 u] fun s ↦ s + (v - 1) := by
    filter_upwards [Ioo_mem_nhds huv hu1] with s hs
    rw [cdf_of_mem_Icc frechetLower ⟨by linarith [hs.1], hs.2.le⟩ ⟨hv0.le, hv1.le⟩,
      frechetLower_apply, max_eq_left (by linarith [hs.1])]
    ring
  rw [firstPartial_apply]
  exact (((hasDerivAt_id u).add_const (v - 1)).congr_of_eventuallyEq hev).deriv

/-- Left zero law for `Copula.indep` under the Markov product: `Π * D = Π`. -/
@[simp] theorem markovProd_indep_left (D : Copula) :
    Copula.indep.markovProd D = Copula.indep := by
  ext u v
  rw [markovProd_apply, swap_indep, indep_apply, intervalIntegral.integral_of_le zero_le_one]
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      indep.firstPartial t u * D.firstPartial t v = (u : ℝ) * D.firstPartial t v := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
    rw [firstPartial_indep_of_mem_Ioo ht ⟨unitInterval.nonneg u, unitInterval.le_one u⟩]
  rw [integral_congr_ae hae, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    D.intervalIntegral_firstPartial_eq_sub 0 1 v, D.cdf_of_one_le_left le_rfl v,
    D.cdf_of_nonpos_left le_rfl v, sub_zero, Set.projIcc_val]

/-- Right zero law for `Copula.indep` under the Markov product: `C * Π = Π`. -/
@[simp] theorem markovProd_indep_right (C : Copula) :
    C.markovProd Copula.indep = Copula.indep := by
  have h := congrArg swap (markovProd_indep_left C.swap)
  rw [swap_markovProd, swap_indep, swap_swap] at h
  exact h

/-- Left identity law for `Copula.frechetUpper` under the Markov product: `M * D = D`. -/
@[simp] theorem markovProd_frechetUpper_left (D : Copula) :
    Copula.frechetUpper.markovProd D = D := by
  ext u v
  rw [markovProd_apply, swap_frechetUpper]
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu0
  · have hu' : u = 0 := Subtype.ext hu0.symm
    subst hu'
    simp only [Icc.coe_zero, firstPartial_zero_right, zero_mul, intervalIntegral.integral_zero,
      D.zero_left]
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have hu' : u = 1 := Subtype.ext hu1
    subst hu'
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ frechetUpper.firstPartial t (1 : unitInterval) * D.firstPartial t v)
        (fun t : ℝ ↦ D.firstPartial t v) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      rw [Icc.coe_one, frechetUpper.firstPartial_one_right_of_mem_Ioo ht, one_mul]
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        frechetUpper.firstPartial t (1 : unitInterval) * D.firstPartial t v =
          D.firstPartial t v := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hcongr)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le zero_le_one, D.intervalIntegral_firstPartial_eq_sub 0 1 v,
      D.cdf_of_one_le_left le_rfl v, D.cdf_of_nonpos_left le_rfl v, sub_zero, Set.projIcc_val,
      D.one_left]
  · rw [intervalIntegral.integral_of_le zero_le_one]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) u) (Set.Ioo (u : ℝ) 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2.1).false
    have hint : IntegrableOn (fun t : ℝ ↦ frechetUpper.firstPartial t u * D.firstPartial t v)
        (Set.Ioo (0 : ℝ) u ∪ Set.Ioo (u : ℝ) 1) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set (ae_union_Ioo_eq_Ioc hu0.le hu1.le)]
      exact (frechetUpper.intervalIntegrable_firstPartial_mul D 0 1 u v).1
    rw [← setIntegral_congr_set (ae_union_Ioo_eq_Ioc hu0.le hu1.le),
      setIntegral_union hdisj measurableSet_Ioo hint.left_of_union hint.right_of_union]
    have hc1 : Set.EqOn (fun t : ℝ ↦ frechetUpper.firstPartial t u * D.firstPartial t v)
        (fun t : ℝ ↦ D.firstPartial t v) (Set.Ioo (0 : ℝ) u) := fun t ht ↦ by
      dsimp only; rw [firstPartial_frechetUpper_of_lt ht.1 ht.2 hu1, one_mul]
    have hc2 : Set.EqOn (fun t : ℝ ↦ frechetUpper.firstPartial t u * D.firstPartial t v)
        (fun _ ↦ 0) (Set.Ioo (u : ℝ) 1) := fun t ht ↦ by
      dsimp only; rw [firstPartial_frechetUpper_of_gt hu0 ht.1 ht.2, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hc1, setIntegral_congr_fun measurableSet_Ioo hc2,
      integral_zero, add_zero, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hu0.le, D.intervalIntegral_firstPartial_eq_sub 0 u v,
      D.cdf_of_nonpos_left le_rfl v, sub_zero, D.cdf_coe]

/-- Right identity law for `Copula.frechetUpper` under the Markov product: `C * M = C`. -/
@[simp] theorem markovProd_frechetUpper_right (C : Copula) :
    C.markovProd Copula.frechetUpper = C := by
  have h := congrArg swap (markovProd_frechetUpper_left C.swap)
  rw [swap_markovProd, swap_frechetUpper, swap_swap] at h
  exact h

/-- Left action of `Copula.frechetLower`: `(W * D)(u, v) = v - D(1 - u, v)`. -/
theorem markovProd_frechetLower_left (D : Copula) (u v : unitInterval) :
    Copula.frechetLower.markovProd D u v = (v : ℝ) - D (unitInterval.symm u) v := by
  rw [markovProd_apply, swap_frechetLower]
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu0
  · have hu' : u = 0 := Subtype.ext hu0.symm
    subst hu'
    simp only [Icc.coe_zero, firstPartial_zero_right, zero_mul, intervalIntegral.integral_zero,
      unitInterval.symm_zero, D.one_left, sub_self]
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have hu' : u = 1 := Subtype.ext hu1
    subst hu'
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ frechetLower.firstPartial t (1 : unitInterval) * D.firstPartial t v)
        (fun t : ℝ ↦ D.firstPartial t v) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      rw [Icc.coe_one, frechetLower.firstPartial_one_right_of_mem_Ioo ht, one_mul]
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        frechetLower.firstPartial t (1 : unitInterval) * D.firstPartial t v =
          D.firstPartial t v := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hcongr)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le zero_le_one, D.intervalIntegral_firstPartial_eq_sub 0 1 v,
      D.cdf_of_one_le_left le_rfl v, D.cdf_of_nonpos_left le_rfl v, sub_zero, Set.projIcc_val,
      unitInterval.symm_one, D.zero_left, sub_zero]
  · have hw0 : 0 ≤ 1 - (u : ℝ) := by linarith
    have hw1 : 1 - (u : ℝ) ≤ 1 := by linarith
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - u)) (Set.Ioo (1 - (u : ℝ)) 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2.1).false
    have hint : IntegrableOn (fun t : ℝ ↦ frechetLower.firstPartial t u * D.firstPartial t v)
        (Set.Ioo (0 : ℝ) (1 - u) ∪ Set.Ioo (1 - (u : ℝ)) 1) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set (ae_union_Ioo_eq_Ioc hw0 hw1)]
      exact (frechetLower.intervalIntegrable_firstPartial_mul D 0 1 u v).1
    rw [← setIntegral_congr_set (ae_union_Ioo_eq_Ioc hw0 hw1),
      setIntegral_union hdisj measurableSet_Ioo hint.left_of_union hint.right_of_union]
    have hc1 : Set.EqOn (fun t : ℝ ↦ frechetLower.firstPartial t u * D.firstPartial t v)
        (fun _ ↦ 0) (Set.Ioo (0 : ℝ) (1 - u)) := fun t ht ↦ by
      dsimp only; rw [firstPartial_frechetLower_of_lt ht.1 ht.2 hu0, zero_mul]
    have hc2 : Set.EqOn (fun t : ℝ ↦ frechetLower.firstPartial t u * D.firstPartial t v)
        (fun t : ℝ ↦ D.firstPartial t v) (Set.Ioo (1 - (u : ℝ)) 1) := fun t ht ↦ by
      dsimp only; rw [firstPartial_frechetLower_of_gt hu1 ht.1 ht.2, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hc1, setIntegral_congr_fun measurableSet_Ioo hc2,
      integral_zero, zero_add, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hw1,
      D.intervalIntegral_firstPartial_eq_sub (1 - (u : ℝ)) 1 v,
      D.cdf_of_one_le_left le_rfl v, Set.projIcc_val,
      show (1 - (u : ℝ)) = (unitInterval.symm u : ℝ) by rw [unitInterval.coe_symm_eq],
      D.cdf_coe]

/-- Right action of `Copula.frechetLower`: `(C * W)(u, v) = u - C(u, 1 - v)`. -/
theorem markovProd_frechetLower_right (C : Copula) (u v : unitInterval) :
    C.markovProd Copula.frechetLower u v = (u : ℝ) - C u (unitInterval.symm v) := by
  have h := congrArg (fun E : Copula ↦ E v u) (swap_markovProd C Copula.frechetLower)
  rw [swap_apply] at h
  rw [h, swap_frechetLower, markovProd_frechetLower_left, swap_apply]

/-! ### 2. The Symmetric Transformation `Ψ(C) = C^⊤ * C` and Spearman's Footrule -/

/-- The **Markov-square transformation** `Ψ(C) = C^⊤ * C` of a bivariate copula `C`
(Fuglede 2024), given pointwise by `Ψ(C)(u, v) = ∫₀¹ ∂₁ C(t, u) ∂₁ C(t, v) dt`. -/
def psi (C : Copula) : Copula := C.swap.markovProd C

/-- Definitional unfolding of `ProbabilityTheory.Copula.psi`. -/
theorem psi_def (C : Copula) : C.psi = C.swap.markovProd C := (rfl)

/-- Pointwise integral formula for `Copula.psi`:
`C.psi u v = ∫ t in (0 : ℝ)..1, C.firstPartial t u * C.firstPartial t v`. -/
theorem psi_apply (C : Copula) (u v : unitInterval) :
    C.psi u v = ∫ t in (0 : ℝ)..1, C.firstPartial t (u : ℝ) * C.firstPartial t (v : ℝ) := by
  rw [psi_def, markovProd_apply, swap_swap]

/-- `C.psi` is always a symmetric (exchangeable) bivariate copula. -/
theorem isSymmetric_psi (C : Copula) : C.psi.IsSymmetric := by
  rw [isSymmetric_iff_swap_eq, psi_def, swap_markovProd, swap_swap]

/-- Fixed point at independence: `Ψ(Π) = Π`. -/
@[simp] theorem psi_indep : Copula.indep.psi = Copula.indep := by
  rw [psi_def, swap_indep, markovProd_indep_left]

/-- Fixed point at upper Fréchet bound: `Ψ(M) = M`. -/
@[simp] theorem psi_frechetUpper : Copula.frechetUpper.psi = Copula.frechetUpper := by
  rw [psi_def, swap_frechetUpper, markovProd_frechetUpper_left]

/-- Action on the lower Fréchet bound: `Ψ(W) = M`. -/
@[simp] theorem psi_frechetLower : Copula.frechetLower.psi = Copula.frechetUpper := by
  ext u v
  rw [psi_def, swap_frechetLower, markovProd_frechetLower_left, frechetLower_apply,
    frechetUpper_apply, unitInterval.coe_symm_eq]
  rcases le_total (u : ℝ) v with huv | huv
  · rw [min_eq_left huv, max_eq_left (by linarith)]; ring
  · rw [min_eq_right huv, max_eq_right (by linarith)]; ring

/-- Closed-form action on the Farlie–Gumbel–Morgenstern family:
`Ψ(C_θ^{FGM}) = C_{θ² / 3}^{FGM}` for every `θ ∈ [-1, 1]`. -/
theorem psi_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Copula.fgm θ hθ).psi =
      Copula.fgm (θ ^ 2 / 3) (Set.mem_Icc.mpr
        ⟨by nlinarith [sq_nonneg θ], by rw [Set.mem_Icc] at hθ; nlinarith [hθ.1, hθ.2]⟩) := by
  ext u v
  have hθsq : θ ^ 2 / 3 ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc.mpr
    ⟨by nlinarith [sq_nonneg θ], by rw [Set.mem_Icc] at hθ; nlinarith [hθ.1, hθ.2]⟩
  rw [psi_apply, Copula.fgm_apply (θ ^ 2 / 3) hθsq u v,
    intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  let a : ℝ := θ * (u : ℝ) * (1 - u)
  let b : ℝ := θ * (v : ℝ) * (1 - v)
  have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (fgm θ hθ).firstPartial t (u : ℝ) * (fgm θ hθ).firstPartial t (v : ℝ) =
        ((u : ℝ) + a * (1 - 2 * t)) * ((v : ℝ) + b * (1 - 2 * t)) := by
    intro t ht
    have hpu : (fgm θ hθ).firstPartial t u = (u : ℝ) + a * (1 - 2 * t) := by
      have hev : (fun s : ℝ ↦ (fgm θ hθ).cdf s u) =ᶠ[𝓝 t]
          fun s ↦ s * u + a * (s - s ^ 2) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [cdf_of_mem_Icc (fgm θ hθ)
            (Set.Ioo_subset_Icc_self hs) ⟨u.property.1, u.property.2⟩, fgm_apply]
        dsimp only [a]; ring
      have hd_quad : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t := by
        simpa [pow_one] using (hasDerivAt_id t).fun_sub (hasDerivAt_pow 2 t)
      have hd : HasDerivAt (fun s : ℝ ↦ s * u + a * (s - s ^ 2)) ((u : ℝ) + a * (1 - 2 * t)) t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const (u : ℝ)).fun_add (hd_quad.const_mul a)
      rw [firstPartial_apply]
      exact (hd.congr_of_eventuallyEq hev).deriv
    have hpv : (fgm θ hθ).firstPartial t v = (v : ℝ) + b * (1 - 2 * t) := by
      have hev : (fun s : ℝ ↦ (fgm θ hθ).cdf s v) =ᶠ[𝓝 t]
          fun s ↦ s * v + b * (s - s ^ 2) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [cdf_of_mem_Icc (fgm θ hθ)
            (Set.Ioo_subset_Icc_self hs) ⟨v.property.1, v.property.2⟩, fgm_apply]
        dsimp only [b]; ring
      have hd_quad : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t := by
        simpa [pow_one] using (hasDerivAt_id t).fun_sub (hasDerivAt_pow 2 t)
      have hd : HasDerivAt (fun s : ℝ ↦ s * v + b * (s - s ^ 2)) ((v : ℝ) + b * (1 - 2 * t)) t := by
        simpa [one_mul] using ((hasDerivAt_id t).mul_const (v : ℝ)).fun_add (hd_quad.const_mul b)
      rw [firstPartial_apply]
      exact (hd.congr_of_eventuallyEq hev).deriv
    rw [hpu, hpv]
  rw [setIntegral_congr_fun measurableSet_Ioo hder, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hd_antideriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (u : ℝ) * v * s + ((u : ℝ) * b + a * v) * (s - s ^ 2) -
          a * b * (1 - 2 * s) ^ 3 / 6)
        (((u : ℝ) + a * (1 - 2 * t)) * ((v : ℝ) + b * (1 - 2 * t))) t := by
    intro t _
    have hs1 : HasDerivAt (fun s : ℝ ↦ (u : ℝ) * v * s) ((u : ℝ) * v) t := by
      simpa using (hasDerivAt_id t).const_mul ((u : ℝ) * v)
    have hs2 : HasDerivAt (fun s : ℝ ↦ ((u : ℝ) * b + a * v) * (s - s ^ 2))
        (((u : ℝ) * b + a * v) * (1 - 2 * t)) t := by
      simpa [pow_one] using
        ((hasDerivAt_id t).fun_sub (hasDerivAt_pow 2 t)).const_mul ((u : ℝ) * b + a * v)
    have hs3 : HasDerivAt (fun s : ℝ ↦ a * b * (1 - 2 * s) ^ 3 / 6)
        (-a * b * (1 - 2 * t) ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)
      have hpow : HasDerivAt (fun s : ℝ ↦ (1 - 2 * s) ^ 3) (3 * (1 - 2 * t) ^ 2 * (-2)) t := by
        simpa [Function.comp_def] using (hasDerivAt_pow 3 (1 - 2 * t)).comp t hlin
      convert (hpow.const_mul (a * b)).div_const 6 using 1; ring
    convert (hs1.fun_add hs2).fun_sub hs3 using 1; ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ ((u : ℝ) + a * (1 - 2 * t)) * ((v : ℝ) + b * (1 - 2 * t))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_antideriv hint]
  dsimp only [a, b]
  ring

/-- **Fuglede's diagonal dominance inequality** (Fuglede 2024, Corollary 1): for every bivariate
copula `C` and `u ∈ [0, 1]`, `u² ≤ Ψ(C)(u, u)`. -/
theorem sq_le_diagSection_psi (C : Copula) (u : unitInterval) :
    (u : ℝ) ^ 2 ≤ C.psi.diagSection u := by
  rw [diagSection_apply, psi_apply, intervalIntegral.integral_of_le zero_le_one]
  have h1 : IntegrableOn (fun t : ℝ ↦ (C.firstPartial t u) ^ 2) (Set.Ioc 0 1) volume := by
    simpa only [sq] using (C.intervalIntegrable_firstPartial_mul C 0 1 u u).1
  have h2 : IntegrableOn (fun t : ℝ ↦ 2 * (u : ℝ) * C.firstPartial t u) (Set.Ioc 0 1) volume :=
    (C.intervalIntegrable_firstPartial 0 1 u).1.const_mul (2 * (u : ℝ))
  have hle : volume (Set.Ioc (0 : ℝ) 1) < ∞ := by simp [Real.volume_Ioc]
  have h3 : IntegrableOn (fun _ : ℝ ↦ (u : ℝ) ^ 2) (Set.Ioc 0 1) volume :=
    integrableOn_const (hs := hle.ne)
  have hnn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (C.firstPartial t u - (u : ℝ)) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun t : ℝ ↦ (C.firstPartial t u - (u : ℝ)) ^ 2) =
      fun t ↦ ((C.firstPartial t u) ^ 2 - 2 * (u : ℝ) * C.firstPartial t u) + (u : ℝ) ^ 2 :=
    funext fun _ ↦ by ring
  have hint_sub : Integrable (fun t : ℝ ↦ (C.firstPartial t u) ^ 2 -
      2 * (u : ℝ) * C.firstPartial t u) (volume.restrict (Set.Ioc 0 1)) := h1.sub h2
  have h_add : (∫ t in Set.Ioc (0 : ℝ) 1,
      ((C.firstPartial t u) ^ 2 - 2 * (u : ℝ) * C.firstPartial t u) + (u : ℝ) ^ 2) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (C.firstPartial t u) ^ 2 - 2 * (u : ℝ) * C.firstPartial t u) +
      ∫ _ in Set.Ioc (0 : ℝ) 1, (u : ℝ) ^ 2 :=
    integral_add hint_sub h3
  have h_sub : (∫ t in Set.Ioc (0 : ℝ) 1,
      (C.firstPartial t u) ^ 2 - 2 * (u : ℝ) * C.firstPartial t u) =
      (∫ t in Set.Ioc (0 : ℝ) 1, (C.firstPartial t u) ^ 2) -
      ∫ t in Set.Ioc (0 : ℝ) 1, 2 * (u : ℝ) * C.firstPartial t u :=
    integral_sub h1 h2
  have h_lin : (∫ t in Set.Ioc (0 : ℝ) 1, 2 * (u : ℝ) * C.firstPartial t u) = 2 * (u : ℝ) ^ 2 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      C.intervalIntegral_firstPartial_eq_sub 0 1 u, C.cdf_of_one_le_left le_rfl u,
      C.cdf_of_nonpos_left le_rfl u, sub_zero, Set.projIcc_val]
    ring
  have h_const : (∫ _ in Set.Ioc (0 : ℝ) 1, (u : ℝ) ^ 2) = (u : ℝ) ^ 2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  rw [hexp, h_add, h_sub, h_lin, h_const] at hnn
  have hsq : (fun t : ℝ ↦ C.firstPartial t u * C.firstPartial t u) =
      fun t ↦ (C.firstPartial t u) ^ 2 := funext fun _ ↦ (sq _).symm
  rw [hsq]
  linarith

/-- Non-degeneracy witness: `Ψ(C_1^{FGM})` lies strictly between `Π` and `M` (hence is neither
`indep` nor `frechetUpper`). -/
theorem exists_psi_ne_indep_ne_frechetUpper :
    ∃ C : Copula, C.psi ≠ Copula.indep ∧ C.psi ≠ Copula.frechetUpper := by
  let h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨Copula.fgm 1 h1, ?_, ?_⟩
  · intro heq
    have hpt := congrArg (fun E : Copula ↦
      E ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩) heq
    rw [psi_fgm 1 h1, fgm_apply, indep_apply] at hpt
    norm_num at hpt
  · intro heq
    have hpt := congrArg (fun E : Copula ↦
      E ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩) heq
    rw [psi_fgm 1 h1, fgm_apply, frechetUpper_apply] at hpt
    norm_num at hpt

/-- **Fuglede's footrule–Markov-square identity** (Fuglede 2024, Theorem 4): for every bivariate
copula `C`, Chatterjee/Dette–Siburg–Stoimenov dependence equals Spearman's footrule of `Ψ(C)`. -/
theorem detteSiburgStoimenov_eq_spearmanFootrule_psi (C : Copula) :
    C.detteSiburgStoimenov = C.psi.spearmanFootrule := by
  rw [detteSiburgStoimenov_def, spearmanFootrule_def,
    firstPartialSqIntegral_eq_iteratedIntegral_symm]
  have hdiag : (fun u : unitInterval ↦ (C.psi u u : ℝ)) =
      fun u : unitInterval ↦ (fun x : ℝ ↦ ∫ t in Set.Icc (0 : ℝ) 1, (C.firstPartial t x) ^ 2)
        (u : ℝ) := by
    ext u
    rw [psi_apply, ← setIntegral_Icc_eq_intervalIntegral]
    congr 1; ext t; rw [sq]
  rw [hdiag, integral_unitInterval_eq_setIntegral
    (fun x : ℝ ↦ ∫ t in Set.Icc (0 : ℝ) 1, (C.firstPartial t x) ^ 2)]

end Copula

end ProbabilityTheory
