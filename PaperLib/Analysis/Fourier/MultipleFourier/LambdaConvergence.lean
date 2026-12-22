module

public import PaperLib.Analysis.BoundedVariation.LambdaVariation.Basic
public import PaperLib.Analysis.Fourier.MultipleFourier.DirichletPairing
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.BoundedVariation.LambdaVariation.HarmonicContinuity
import PaperLib.Analysis.BoundedVariation.LambdaVariation.PlanarMixedContinuity
import PaperLib.Analysis.BoundedVariation.LambdaVariation.PlanarSliceContinuity
import PaperLib.Analysis.Fourier.MultipleFourier.BoxDecomposition

/-!
# Pringsheim Convergence of Multiple Fourier Series for $\Lambda$-Variation Classes

This module defines the multidimensional rectangular trigonometric Fourier partial sums,
regular points, orthant limits, classes of convergence on $T^d = [0, 2\pi]^d$, and establishes
the classical harmonic-variation convergence theorems under standard Lean axioms:

* `bakhvalov_cvH_isClassOfConvergence` (Bakhvalov, *Mat. Sb.* **193** (2002), no. 12, Thm. 2):
  $CV_H$ is a class of convergence on $T^d$ for every $d \ge 1$ (proved unconditionally via
  `BoxDecomposition`).
* `waterman_bvH_one_isClassOfConvergence` (Waterman, *Studia Math.* **44** (1972), no. 1, Thm. 3):
  $BV_H$ is a class of convergence on $T^1$ (proved unconditionally via `bvh_one_eq_cvh_one` and
  `bakhvalov_cvH_isClassOfConvergence`).
* `dragoshanskii_bvH_subset_cvH_two` (Dragoshanskiĭ, *Mat. Sb.* **194** (2003), no. 7, Thm. 1):
  $BV_H = CV_H$ in dimension $d = 2$ (proved unconditionally via
  `tendsto_shiftedIndexSetVariation_singleton_of_mem_bvH_two` and
  `tendsto_shiftedIndexSetVariation_pair_of_slice_tendsto`).

It also derives the combined Waterman–Sahakian theorem
(`waterman_sahakian_bvH_isClassOfConvergence`) for $d \in \{1, 2\}$, together with base and
sharpness theorems (`isClassOfConvergence_const`, `exists_nonconst_mem_torusClass_cvH`,
`not_isClassOfConvergence_cvH_without_torusHyp`).

## References

* Ushangi Goginava, Artur Sahakian, *On the convergence of multiple Fourier series of functions
  of bounded partial generalized variation*, arXiv:1210.4440 (2012) (source licensed under CC BY
  3.0).
-/

public section
noncomputable section

namespace MultipleFourier

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation
open scoped ENNReal

/-- The rectangular partial sum $S_{N_1, \ldots, N_d}(f; x)$ of the $d$-dimensional trigonometric
Fourier series of $f$ on $T^d = [0, 2\pi]^d$. -/
def rectFourierPartialSum {d : ℕ} (N : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / Real.pi ^ d) *
    ∫ t in torusCube d, f (x + t) * ∏ s : Fin d, dirichletKernel (N s) (t s)

theorem rectFourierPartialSum_def {d : ℕ} (N : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    rectFourierPartialSum N f x =
      (1 / Real.pi ^ d) *
        ∫ t in torusCube d, f (x + t) * ∏ s : Fin d, dirichletKernel (N s) (t s) := by
  rfl

/-- Membership in $C(T^d)$: $f : \mathbb{R}^d \to \mathbb{R}$ is continuous and coordinatewise
$2\pi$-periodic. -/
def IsContinuousPeriodic {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  Continuous f ∧ IsCoordPeriodic f

@[simp]
theorem isContinuousPeriodic_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    IsContinuousPeriodic f ↔ Continuous f ∧ IsCoordPeriodic f := by
  rfl

theorem IsContinuousPeriodic.isTorusFunction {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsContinuousPeriodic f) : IsTorusFunction f :=
  isTorusFunction_iff.mpr ⟨hf.1.measurable, hf.2⟩

/-- The uniform norm $\|f\|_C := \sup_{x \in T^d} |f(x)|$ on $T^d = [0, 2\pi]^d$. -/
def supNormTorus {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' torusCube d)

theorem supNormTorus_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    supNormTorus f = sSup ((fun x ↦ |f x|) '' torusCube d) := by
  rfl

/-- The norm $\|f\|_{PBV_\Lambda} := \|f\|_C + PV_\Lambda(f)$ on $C(T^d) \cap PBV_\Lambda$. -/
def pbvNorm {d : ℕ} (Λ : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  supNormTorus f + (partialVariationIso d Λ f).toReal

theorem pbvNorm_def {d : ℕ} (Λ : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    pbvNorm Λ f = supNormTorus f + (partialVariationIso d Λ f).toReal := by
  rfl

/-- The positive orthant filter $(t^1, \ldots, t^d) \downarrow 0$ on $\mathbb{R}^d$. -/
def posOrthantFilter (d : ℕ) : Filter (Fin d → ℝ) :=
  Filter.pi fun _ ↦ 𝓝[>] (0 : ℝ)

instance instPosOrthantFilterNeBot (d : ℕ) : (posOrthantFilter d).NeBot := by
  unfold posOrthantFilter
  infer_instance

/-- Existence of the orthant limit $f(x^1 \pm 0, \ldots, x^d \pm 0) = L$ for sign choice
$\varepsilon : \mathrm{Fin}\, d \to \mathrm{Bool}$. -/
def HasOrthantLimit {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (ε : Fin d → Bool) (L : ℝ) : Prop :=
  Tendsto (fun t ↦ f (orthantShift x t ε)) (posOrthantFilter d) (𝓝 L)

/-- A point $x = (x^1, \ldots, x^d)$ is a *regular point* of $f$ if all $2^d$ orthant limits
$f(x^1 \pm 0, \ldots, x^d \pm 0)$ exist. -/
def IsRegularPoint {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Prop :=
  ∀ ε : Fin d → Bool, ∃ L : ℝ, HasOrthantLimit f x ε L

/-- The averaged regular value
$f^*(x^1, \ldots, x^d) := \frac{1}{2^d} \sum_{\varepsilon} f(x^1 \pm 0, \ldots, x^d \pm 0)$. -/
def regularValue {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ d) *
    ∑ ε : Fin d → Bool,
      limUnder (posOrthantFilter d) (fun t ↦ f (orthantShift x t ε))

theorem regularValue_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    regularValue f x =
      (1 / (2 : ℝ) ^ d) *
        ∑ ε : Fin d → Bool,
          limUnder (posOrthantFilter d) (fun t ↦ f (orthantShift x t ε)) := by
  rfl

private theorem tendsto_orthantShift {d : ℕ} (x : Fin d → ℝ) (ε : Fin d → Bool) :
    Tendsto (fun t ↦ orthantShift x t ε) (posOrthantFilter d) (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro s
  have ht : Tendsto (fun t : Fin d → ℝ ↦ t s) (posOrthantFilter d) (𝓝 0) :=
    (Filter.tendsto_pi.mp tendsto_id s).mono_right nhdsWithin_le_nhds
  by_cases hε : ε s
  · simp only [orthantShift_apply, hε, ↓reduceIte]
    simpa using tendsto_const_nhds.add ht
  · simp only [orthantShift_apply, hε, Bool.false_eq_true, ↓reduceIte]
    simpa using tendsto_const_nhds.sub ht

theorem hasOrthantLimit_of_continuousAt {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContinuousAt f x) (ε : Fin d → Bool) :
    HasOrthantLimit f x ε (f x) :=
  hf.tendsto.comp (tendsto_orthantShift x ε)

theorem isRegularPoint_of_continuousAt {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContinuousAt f x) : IsRegularPoint f x :=
  fun ε ↦ ⟨f x, hasOrthantLimit_of_continuousAt hf ε⟩

theorem regularValue_eq_of_continuousAt {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContinuousAt f x) : regularValue f x = f x := by
  rw [regularValue_def]
  have hlim : ∀ ε : Fin d → Bool,
      limUnder (posOrthantFilter d) (fun t ↦ f (orthantShift x t ε)) = f x :=
    fun ε ↦ (hasOrthantLimit_of_continuousAt hf ε).limUnder_eq
  simp only [hlim, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul]

/-- A class $V$ of functions on $T^d$ is a *class of convergence* on $T^d$ if for every
$f \in V$, the rectangular Fourier partial sums converge in the Pringsheim sense to $f^*(x)$ at
every regular point $x \in T^d$, and uniformly on any compact $K \subseteq T^d$ whenever $f$ is
continuous on a neighborhood of $K$. -/
def IsClassOfConvergence {d : ℕ} (V : Set ((Fin d → ℝ) → ℝ)) : Prop :=
  ∀ f ∈ V,
    (∀ x ∈ torusCube d, IsRegularPoint f x →
      Tendsto (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f x)
        (Filter.pi fun _ ↦ atTop) (𝓝 (regularValue f x))) ∧
    (∀ K : Set (Fin d → ℝ), K ⊆ torusCube d → IsCompact K →
      (∃ U ∈ 𝓝ˢ K, ContinuousOn f U) →
      TendstoUniformlyOn (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f) f
        (Filter.pi fun _ ↦ atTop) K)

theorem isClassOfConvergence_def {d : ℕ} (V : Set ((Fin d → ℝ) → ℝ)) :
    IsClassOfConvergence V ↔
      ∀ f ∈ V,
        (∀ x ∈ torusCube d, IsRegularPoint f x →
          Tendsto (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f x)
            (Filter.pi fun _ ↦ atTop) (𝓝 (regularValue f x))) ∧
        (∀ K : Set (Fin d → ℝ), K ⊆ torusCube d → IsCompact K →
          (∃ U ∈ 𝓝ˢ K, ContinuousOn f U) →
          TendstoUniformlyOn (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f) f
            (Filter.pi fun _ ↦ atTop) K) := by
  rfl

/-! ## Bakhvalov's and Waterman's Convergence Theorems Under Standard Lean Axioms -/

private theorem rectFourierPartialSum_sub_avg_eq {d : ℕ} (N : Fin d → ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_per : IsCoordPeriodic f)
    {M : ℝ} (hM : ∀ z : Fin d → ℝ, |f z| ≤ M) (x : Fin d → ℝ)
    (L : (Fin d → Bool) → ℝ) :
    rectFourierPartialSum N f x - (1 / (2 : ℝ) ^ d) * ∑ ε : Fin d → Bool, L ε =
      (1 / Real.pi ^ d) * ∑ ε : Fin d → Bool,
        ∫ t in piCube d,
          (f (orthantShift x t ε) - L ε) * ∏ s : Fin d, dirichletKernel (N s) (t s) := by
  have hpi_fin : volume (piCube d) < ⊤ := by
    rw [piCube_def]
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) Real.pi) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact hcomp.measure_lt_top
  have hD_cont : Continuous (fun t : Fin d → ℝ ↦ ∏ s : Fin d, dirichletKernel (N s) (t s)) := by
    have hprod : ∀ S : Finset (Fin d),
        Continuous (fun t : Fin d → ℝ ↦ ∏ s ∈ S, dirichletKernel (N s) (t s)) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert s S hs ih =>
        simp_rw [Finset.prod_insert hs]
        exact ((continuous_dirichletKernel (N s)).comp (continuous_apply s)).mul ih
    exact hprod Finset.univ
  have hD_bd : ∀ t : Fin d → ℝ,
      |∏ s : Fin d, dirichletKernel (N s) (t s)| ≤ ∏ s : Fin d, ((N s : ℝ) + 1) := fun t ↦ by
    rw [Finset.abs_prod]
    gcongr with s _
    exact abs_dirichletKernel_le (N s) (t s)
  have havg :
      (1 / (2 : ℝ) ^ d) * ∑ ε : Fin d → Bool, L ε =
        (1 / Real.pi ^ d) * ∑ ε : Fin d → Bool,
          ∫ t in piCube d, L ε * ∏ s : Fin d, dirichletKernel (N s) (t s) := by
    have hterm : ∀ ε : Fin d → Bool,
        ∫ t in piCube d, L ε * ∏ s : Fin d, dirichletKernel (N s) (t s) =
          L ε * (Real.pi / 2) ^ d := fun ε ↦ by
      rw [MeasureTheory.integral_const_mul, setIntegral_piCube_prod_dirichletKernel N]
    simp_rw [hterm, ← Finset.sum_mul, div_pow]
    have hpi : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
    have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [hpi, h2]
  rw [rectFourierPartialSum_def, integral_torusCube_eq_sum_orthants N hf_meas hf_per hM x,
    havg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hshift_meas : Measurable (fun t : Fin d → ℝ ↦ orthantShift x t ε) :=
    (continuous_pi fun s ↦ by
      by_cases hε : ε s
      · simp only [orthantShift_apply, hε, ↓reduceIte]; fun_prop
      · simp only [orthantShift_apply, hε, Bool.false_eq_true, ↓reduceIte]; fun_prop).measurable
  have hint1 : IntegrableOn
      (fun t : Fin d → ℝ ↦ f (orthantShift x t ε) * ∏ s : Fin d, dirichletKernel (N s) (t s))
      (piCube d) volume := by
    have : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (piCube d)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hpi_fin⟩
    refine Integrable.of_bound
      ((hf_meas.comp hshift_meas).mul hD_cont.measurable).aestronglyMeasurable
      (max 0 M * ∏ s : Fin d, ((N s : ℝ) + 1)) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hM _).trans (le_max_right 0 M)) (hD_bd t) (abs_nonneg _) (le_max_left 0 M)
  have hint2 : IntegrableOn
      (fun t : Fin d → ℝ ↦ L ε * ∏ s : Fin d, dirichletKernel (N s) (t s))
      (piCube d) volume := by
    have : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (piCube d)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hpi_fin⟩
    refine Integrable.of_bound (continuous_const.mul hD_cont).aestronglyMeasurable
      (|L ε| * ∏ s : Fin d, ((N s : ℝ) + 1)) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hD_bd t) (abs_nonneg _)
  rw [← MeasureTheory.integral_sub hint1 hint2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  ring

/-- **Bakhvalov's Theorem** (A. N. Bakhvalov, *"Continuity in $\Lambda$-variation of functions of
several variables and the convergence of multiple Fourier series"*, *Mat. Sb.* **193** (2002),
no. 12, 3–20; English transl. in *Sb. Math.* **193** (2002), no. 11–12, 1731–1748, Theorem 2):
For every dimension $d \ge 1$, the class $CV_H$ of measurable coordinatewise $2\pi$-periodic
functions continuous in harmonic variation is a class of convergence on $T^d$. -/
theorem bakhvalov_cvH_isClassOfConvergence :
    ∀ {d : ℕ}, 1 ≤ d → IsClassOfConvergence (torusClass (CVH d)) := by
  intro d _ f hf
  obtain ⟨hf_cv, hf_torus⟩ := mem_torusClass_iff.mp hf
  obtain ⟨hf_meas, hf_per⟩ := isTorusFunction_iff.mp hf_torus
  have hf_bv : f ∈ torusClass (BVH d) := mem_torusClass_iff.mpr ⟨cvH_subset_bvH d hf_cv, hf_torus⟩
  obtain ⟨M, _, hM⟩ := exists_bound_of_mem_torusClass_bvH hf_bv
  refine ⟨fun x _ hreg ↦ ?_, fun K _ hK hU ↦ ?_⟩
  · let L : (Fin d → Bool) → ℝ :=
      fun ε ↦ limUnder (posOrthantFilter d) (fun t ↦ f (orthantShift x t ε))
    have hL : ∀ ε : Fin d → Bool,
        Tendsto (fun t : Fin d → ℝ ↦ f (orthantShift x t ε))
          (Filter.pi fun _ : Fin d ↦ 𝓝[>] (0 : ℝ)) (𝓝 (L ε)) := fun ε ↦ by
      obtain ⟨l, hl⟩ := hreg ε
      have hl_eq : L ε = l := hl.limUnder_eq
      rw [hl_eq]
      exact hl
    have hsum : Tendsto (fun N : Fin d → ℕ ↦
        (1 / Real.pi ^ d) * ∑ ε : Fin d → Bool,
          ∫ t in piCube d,
            (f (orthantShift x t ε) - L ε) * ∏ s : Fin d, dirichletKernel (N s) (t s))
        (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 0) := by
      have h0 : ∀ S : Finset (Fin d → Bool),
          Tendsto (fun N : Fin d → ℕ ↦ ∑ ε ∈ S,
            ∫ t in piCube d,
              (f (orthantShift x t ε) - L ε) * ∏ s : Fin d, dirichletKernel (N s) (t s))
            (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 0) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert ε S hε ih =>
          simp_rw [Finset.sum_insert hε]
          simpa using (tendsto_integral_orthant_sub_of_mem_cvH hf x ε (hL ε)).add ih
      simpa using (tendsto_const_nhds (x := 1 / Real.pi ^ d)).mul (h0 Finset.univ)
    have hdiff : Tendsto (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f x - regularValue f x)
        (Filter.pi fun _ : Fin d ↦ atTop) (𝓝 0) := by
      refine hsum.congr fun N ↦ ?_
      rw [regularValue_def]
      exact (rectFourierPartialSum_sub_avg_eq N hf_meas hf_per hM x L).symm
    simpa using hdiff.add (tendsto_const_nhds (x := regularValue f x))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε₀ hε₀
    have hcard_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hpi_pos : (0 : ℝ) < Real.pi ^ d := pow_pos Real.pi_pos d
    have hδ_pos : 0 < Real.pi ^ d * ε₀ / (2 : ℝ) ^ d := by positivity
    have hev : ∀ ε : Fin d → Bool,
        ∀ᶠ N : Fin d → ℕ in Filter.pi (fun _ : Fin d ↦ atTop), ∀ x ∈ K,
          |∫ t in piCube d,
            (f (orthantShift x t ε) - f x) * ∏ s : Fin d, dirichletKernel (N s) (t s)| <
              Real.pi ^ d * ε₀ / (2 : ℝ) ^ d := fun ε ↦ by
      have hu := Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_integral_orthant_sub_of_mem_cvH hf hK hU ε)
        (Real.pi ^ d * ε₀ / (2 : ℝ) ^ d) hδ_pos
      filter_upwards [hu] with N hN x hx
      simpa [Real.dist_eq] using hN x hx
    have hall : ∀ᶠ N : Fin d → ℕ in Filter.pi (fun _ : Fin d ↦ atTop),
        ∀ ε : Fin d → Bool, ∀ x ∈ K,
          |∫ t in piCube d,
            (f (orthantShift x t ε) - f x) * ∏ s : Fin d, dirichletKernel (N s) (t s)| <
              Real.pi ^ d * ε₀ / (2 : ℝ) ^ d :=
      Filter.eventually_all.mpr hev
    filter_upwards [hall] with N hN x hx
    have havg_fx : (1 / (2 : ℝ) ^ d) * ∑ _ε : Fin d → Bool, f x = f x := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul]
    rw [Real.dist_eq, abs_sub_comm]
    have hsub : rectFourierPartialSum N f x - f x =
        (1 / Real.pi ^ d) * ∑ ε : Fin d → Bool,
          ∫ t in piCube d,
            (f (orthantShift x t ε) - f x) * ∏ s : Fin d, dirichletKernel (N s) (t s) := by
      have h := rectFourierPartialSum_sub_avg_eq N hf_meas hf_per hM x (fun _ ↦ f x)
      rwa [havg_fx] at h
    rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hpi_pos)]
    have hsum_lt :
        |∑ ε : Fin d → Bool,
          ∫ t in piCube d,
            (f (orthantShift x t ε) - f x) * ∏ s : Fin d, dirichletKernel (N s) (t s)| <
          Real.pi ^ d * ε₀ := by
      calc |∑ ε : Fin d → Bool,
              ∫ t in piCube d,
                (f (orthantShift x t ε) - f x) * ∏ s : Fin d, dirichletKernel (N s) (t s)|
        _ ≤ ∑ ε : Fin d → Bool,
              |∫ t in piCube d,
                (f (orthantShift x t ε) - f x) * ∏ s : Fin d, dirichletKernel (N s) (t s)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _ε : Fin d → Bool, (Real.pi ^ d * ε₀ / (2 : ℝ) ^ d) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ε _ ↦ hN ε x hx
        _ = Real.pi ^ d * ε₀ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [hcard_pos.ne']
    calc (1 / Real.pi ^ d) * |∑ ε : Fin d → Bool,
            ∫ t in piCube d,
              (f (orthantShift x t ε) - f x) * ∏ s : Fin d, dirichletKernel (N s) (t s)|
      _ < (1 / Real.pi ^ d) * (Real.pi ^ d * ε₀) :=
        mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hpi_pos)
      _ = ε₀ := by field_simp [hpi_pos.ne']

/-- **Waterman's Theorem** (D. Waterman, *"On convergence of Fourier series of functions of
generalized bounded variation"*, *Studia Math.* **44** (1972), no. 1, 107–117, Theorem 3):
In dimension $d = 1$, the class $BV_H$ of measurable $2\pi$-periodic functions of bounded harmonic
variation is a class of convergence on $T^1$. -/
theorem waterman_bvH_one_isClassOfConvergence :
    IsClassOfConvergence (torusClass (BVH 1)) := by
  have hEq : torusClass (BVH 1) = torusClass (CVH 1) := by
    simp only [torusClass_def, bvh_one_eq_cvh_one]
  rw [hEq]
  exact bakhvalov_cvH_isClassOfConvergence le_rfl

/-! ## Dragoshanskiĭ's and Waterman–Sahakian's Theorems ($d = 2$) -/

/-- **Dragoshanskiĭ's Theorem** (O. S. Dragoshanskiĭ, *"Continuity in $\Lambda$-variation of
functions of several variables"*, *Mat. Sb.* **194** (2003), no. 7, 57–82; English transl. in
*Sb. Math.* **194** (2003), no. 7–8, 1009–1034, Theorem 1):
In dimension $d = 2$, every function of bounded harmonic variation is continuous in harmonic
variation: $BV_H \subseteq CV_H$. -/
theorem dragoshanskii_bvH_subset_cvH_two : BVH 2 ⊆ CVH 2 := by
  intro f hf
  rw [mem_cvH_iff, mem_cvLambda_iff]
  refine ⟨mem_bvH_iff.mp hf, fun α hα k hk ↦ ?_⟩
  have hslice : ∀ i : Fin 2,
      Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {i} i n f)
        atTop (𝓝 0) :=
    fun i ↦ tendsto_shiftedIndexSetVariation_singleton_of_mem_bvH_two hf i
  by_cases h0 : (0 : Fin 2) ∈ α <;> by_cases h1 : (1 : Fin 2) ∈ α
  · have hα_eq : α = {0, 1} := by
      ext j
      fin_cases j <;> simp [h0, h1]
    rw [hα_eq]
    exact tendsto_shiftedIndexSetVariation_pair_of_slice_tendsto hf hslice k
  · have hα_eq : α = {0} := by
      ext j
      fin_cases j <;> simp [h0, h1]
    rw [hα_eq] at hk ⊢
    obtain rfl : k = 0 := Finset.mem_singleton.mp hk
    exact hslice 0
  · have hα_eq : α = {1} := by
      ext j
      fin_cases j <;> simp [h0, h1]
    rw [hα_eq] at hk ⊢
    obtain rfl : k = 1 := Finset.mem_singleton.mp hk
    exact hslice 1
  · exfalso
    rcases hα with ⟨j, hj⟩
    fin_cases j <;> contradiction

/-- **Dragoshanskiĭ's Equality** ($d = 2$, *Mat. Sb.* **194** (2003), no. 7, Theorem 1):
$BV_H = CV_H$ in dimension $d = 2$. -/
theorem dragoshanskii_bvH_eq_cvH_two : BVH 2 = CVH 2 :=
  Set.Subset.antisymm dragoshanskii_bvH_subset_cvH_two (cvH_subset_bvH 2)

/-- **Waterman–Sahakian Theorem** (D. Waterman, *Studia Math.* **44** (1972), no. 1, 107–117;
A. A. Sahakian, *Izv. Akad. Nauk Armyan. SSR Ser. Mat.* **21** (1986), no. 6, 517–529):
If $d = 1$ or $d = 2$, then $BV_H$ is a class of convergence on $T^d$. -/
theorem waterman_sahakian_bvH_isClassOfConvergence {d : ℕ} (hd : d = 1 ∨ d = 2) :
    IsClassOfConvergence (torusClass (BVH d)) := by
  rcases hd with rfl | rfl
  · exact waterman_bvH_one_isClassOfConvergence
  · have hEq : torusClass (BVH 2) = torusClass (CVH 2) := by
      simp only [torusClass_def, dragoshanskii_bvH_eq_cvH_two]
    rw [hEq]
    exact bakhvalov_cvH_isClassOfConvergence (by decide : 1 ≤ 2)

/-! ## Base and Sharpness Theorems Under Standard Lean Axioms -/

private theorem restrict_torusCube_eq_measure_pi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (torusCube d) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict torusInterval) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), torusCube_def]
  have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin d ↦ torusInterval) =
      Set.univ.pi (fun i ↦ s i ∩ torusInterval) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, forall_and]
  rw [hinter]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
    (Set.univ.pi fun i ↦ s i ∩ torusInterval) =
    ∏ i : Fin d, ((volume : Measure ℝ).restrict torusInterval) (s i)
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_apply (hs i)]

private theorem setIntegral_torusCube_prod_dirichletKernel {d : ℕ} (N : Fin d → ℕ) :
    ∫ t in torusCube d, (∏ s : Fin d, dirichletKernel (N s) (t s)) = Real.pi ^ d := by
  rw [restrict_torusCube_eq_measure_pi d]
  have hprod :
      ∫ t : Fin d → ℝ, (∏ s : Fin d, dirichletKernel (N s) (t s))
        ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict torusInterval) =
      ∏ s : Fin d, ∫ u : ℝ,
        dirichletKernel (N s) u ∂((volume : Measure ℝ).restrict torusInterval) :=
    MeasureTheory.integral_fintype_prod_eq_prod (fun s u ↦ dirichletKernel (N s) u)
  rw [hprod]
  have hfac : ∀ s : Fin d,
      ∫ u in torusInterval, dirichletKernel (N s) u = Real.pi := fun s ↦ by
    rw [torusInterval_def]
    exact integral_dirichletKernel_Icc (N s)
  simp [hfac]

/-- **Base case under standard Lean axioms**: the class of constant functions is a class of
convergence on $T^d$ in every dimension $d \in \mathbb{N}$. -/
theorem isClassOfConvergence_const (d : ℕ) :
    IsClassOfConvergence {f : (Fin d → ℝ) → ℝ | ∃ c : ℝ, f = fun _ ↦ c} := by
  rintro f ⟨c, rfl⟩
  have hrect : ∀ N : Fin d → ℕ, ∀ x : Fin d → ℝ,
      rectFourierPartialSum N (fun _ ↦ c) x = c := fun N x ↦ by
    rw [rectFourierPartialSum_def, MeasureTheory.integral_const_mul,
      setIntegral_torusCube_prod_dirichletKernel N]
    field_simp [Real.pi_ne_zero]
  refine ⟨fun x _ _ ↦ ?_, fun K _ _ _ ↦ ?_⟩
  · have hreg : regularValue (fun _ ↦ c) x = c :=
      regularValue_eq_of_continuousAt continuous_const.continuousAt
    rw [hreg]
    simp_rw [hrect]
    exact tendsto_const_nhds
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Filter.Eventually.of_forall fun N x _ ↦ ?_
    simpa [hrect N x] using hε

/-- **Positive non-degenerate witness under standard Lean axioms**: for every $d \ge 1$, the
coordinate sine function $x \mapsto \sin(x_0)$ is a non-constant torus function belonging to
$CV_H(T^d)$. -/
theorem exists_nonconst_mem_torusClass_cvH (d : ℕ) (hd : 1 ≤ d) :
    ∃ f : (Fin d → ℝ) → ℝ, f ∈ torusClass (CVH d) ∧ ∃ x y : Fin d → ℝ, f x ≠ f y := by
  let i0 : Fin d := ⟨0, hd⟩
  let f : (Fin d → ℝ) → ℝ := fun x ↦ Real.sin (x i0)
  have hf_meas : Measurable f := Real.continuous_sin.measurable.comp (measurable_pi_apply i0)
  have hf_per : IsCoordPeriodic f := by
    rw [isCoordPeriodic_def]
    intro i x
    dsimp [f]
    by_cases hi : i = i0
    · subst hi; simp [Real.sin_add_two_pi]
    · simp [Function.update_of_ne (Ne.symm hi)]
  have hmixed_zero : ∀ {α : Finset (Fin d)} (a b x : Fin d → ℝ),
      α ≠ {i0} → α.Nonempty → mixedDiff f α a b x = 0 := by
    intro α a b x hne hne_empty
    obtain ⟨k, hk⟩ : ∃ k ∈ α, k ≠ i0 := by
      by_contra hcon
      push Not at hcon
      have hsub : α ⊆ {i0} := fun k hk ↦ Finset.mem_singleton.mpr (hcon k hk)
      rcases hne_empty with ⟨k0, hk0⟩
      have hk0_eq : k0 = i0 := Finset.mem_singleton.mp (hsub hk0)
      subst hk0_eq
      exact hne (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hk0))
    rw [mixedDiff_eq_sum_singleton_erase f hk.1 a b x]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [mixedDiff_singleton]
    have h1 : Function.update (cornerPoint (α.erase k) β a b x) k (b k) i0 =
        cornerPoint (α.erase k) β a b x i0 :=
      Function.update_of_ne hk.2.symm _ _
    have h2 : Function.update (cornerPoint (α.erase k) β a b x) k (a k) i0 =
        cornerPoint (α.erase k) β a b x i0 :=
      Function.update_of_ne hk.2.symm _ _
    simp [f, h1, h2]
  have hshift_bound : ∀ n ≥ 1,
      shiftedIndexSetVariation (fun _ : Fin d ↦ harmonicSeq) {i0} i0 n f ≤
        ENNReal.ofReal (2 * Real.pi / (n : ℝ)) := by
    intro n hn
    rw [shiftedIndexSetVariation_def, indexSetVariation_def]
    refine iSup₂_le fun x _ ↦ ?_
    rw [sliceVariation_def]
    refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
    rw [variationFiniteSum_def]
    let emb : ℕ → (Fin d → ℕ) := fun r j ↦ if j = i0 then r else 0
    have hbox : boxIndexFinset ({i0} : Finset (Fin d)) m =
        (Finset.range (m i0)).image emb := by
      ext g
      simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨g i0, h1 i0 rfl, ?_⟩
        ext j
        by_cases hj : j = i0
        · simp [emb, hj]
        · simp [emb, hj, h2 j hj]
      · rintro ⟨r, hr, rfl⟩
        refine ⟨fun j hj ↦ by subst hj; simp [emb, hr], fun j hj ↦ by simp [emb, hj]⟩
    rw [hbox, Finset.sum_image]
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfam0 := (isTorusIntervalFamily_iff).mp (hab i0)
      have hle_len : ∀ (r : ℕ) (hr : r ∈ Finset.range (m i0)),
          |mixedDiff f {i0} (selectEndpoint a (emb r)) (selectEndpoint b (emb r)) x| /
              |Function.update (fun _ : Fin d ↦ harmonicSeq) i0
                (shiftSeq (harmonicSeq) n) i0 (emb r i0 + 1)| ≤
            (b i0 ⟨r, Finset.mem_range.mp hr⟩ - a i0 ⟨r, Finset.mem_range.mp hr⟩) /
              (n : ℝ) := by
        intro r hr
        have hr_lt : r < m i0 := Finset.mem_range.mp hr
        have hbi : emb r i0 = r := by simp [emb]
        rw [mixedDiff_singleton, selectEndpoint_apply_of_lt _ _ hr_lt,
          selectEndpoint_apply_of_lt _ _ hr_lt]
        simp only [hbi]
        have hdiff :
            |f (Function.update x i0 (b i0 ⟨r, hr_lt⟩)) -
              f (Function.update x i0 (a i0 ⟨r, hr_lt⟩))| ≤
              b i0 ⟨r, hr_lt⟩ - a i0 ⟨r, hr_lt⟩ := by
          simp only [f, Function.update_self]
          have hlip := Real.abs_sin_sub_sin_le (b i0 ⟨r, hr_lt⟩) (a i0 ⟨r, hr_lt⟩)
          have hlt := (hfam0.1 ⟨r, hr_lt⟩).2.1
          simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)] using hlip
        have hden_ge : (n : ℝ) ≤
            |Function.update (fun _ : Fin d ↦ harmonicSeq) i0
              (shiftSeq harmonicSeq n) i0 (r + 1)| := by
          simp only [Function.update_self, shiftSeq_apply, harmonicSeq_apply]
          have hpos : (0 : ℝ) < ((n + (r + 1) - 1 : ℕ) : ℝ) := by
            have : 1 ≤ n + (r + 1) - 1 := by omega
            positivity
          rw [abs_of_pos hpos]
          exact_mod_cast (by omega : n ≤ n + (r + 1) - 1)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        calc
          |f (Function.update x i0 (b i0 ⟨r, hr_lt⟩)) -
              f (Function.update x i0 (a i0 ⟨r, hr_lt⟩))| /
              |Function.update (fun _ : Fin d ↦ harmonicSeq) i0
                (shiftSeq harmonicSeq n) i0 (r + 1)|
            ≤ (b i0 ⟨r, hr_lt⟩ - a i0 ⟨r, hr_lt⟩) /
                |Function.update (fun _ : Fin d ↦ harmonicSeq) i0
                  (shiftSeq harmonicSeq n) i0 (r + 1)| :=
              div_le_div_of_nonneg_right hdiff (abs_nonneg _)
          _ ≤ (b i0 ⟨r, hr_lt⟩ - a i0 ⟨r, hr_lt⟩) / (n : ℝ) := by
              refine div_le_div_of_nonneg_left
                (sub_nonneg.mpr (hfam0.1 ⟨r, hr_lt⟩).2.1.le) hn_pos hden_ge
      calc
        ∑ r ∈ Finset.range (m i0),
            |mixedDiff f {i0} (selectEndpoint a (emb r)) (selectEndpoint b (emb r)) x| /
              ∏ j ∈ ({i0} : Finset (Fin d)),
                |Function.update (fun _ : Fin d ↦ harmonicSeq) i0
                  (shiftSeq harmonicSeq n) j (emb r j + 1)|
          = ∑ r ∈ Finset.range (m i0),
              |mixedDiff f {i0} (selectEndpoint a (emb r)) (selectEndpoint b (emb r)) x| /
                |Function.update (fun _ : Fin d ↦ harmonicSeq) i0
                  (shiftSeq harmonicSeq n) i0 (emb r i0 + 1)| := by
            refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.prod_singleton]
        _ ≤ ∑ r ∈ Finset.range (m i0),
              (if h : r < m i0 then (b i0 ⟨r, h⟩ - a i0 ⟨r, h⟩) / (n : ℝ) else 0) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_lt : r < m i0 := Finset.mem_range.mp hr
            simp only [hr_lt, ↓reduceDIte]
            exact hle_len r hr
        _ = (∑ r : Fin (m i0), (b i0 r - a i0 r)) / (n : ℝ) := by
            rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [r.isLt, ↓reduceDIte]
        _ ≤ (2 * Real.pi) / (n : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hsum_meas :
                ∑ r : Fin (m i0), ENNReal.ofReal (b i0 r - a i0 r) ≤
                  ENNReal.ofReal (2 * Real.pi) := by
              have hdisj : Pairwise fun r₁ r₂ : Fin (m i0) ↦
                  Disjoint (Set.Ioo (a i0 r₁) (b i0 r₁)) (Set.Ioo (a i0 r₂) (b i0 r₂)) :=
                hfam0.2
              have hsub : ⋃ r : Fin (m i0), Set.Ioo (a i0 r) (b i0 r) ⊆
                  Set.Icc (0 : ℝ) (2 * Real.pi) := by
                refine Set.iUnion_subset fun r ↦ Set.Ioo_subset_Icc_self.trans
                  (Set.Icc_subset_Icc (hfam0.1 r).1 (hfam0.1 r).2.2)
              calc
                ∑ r : Fin (m i0), ENNReal.ofReal (b i0 r - a i0 r)
                  = ∑ r : Fin (m i0), volume (Set.Ioo (a i0 r) (b i0 r)) := by
                      refine Finset.sum_congr rfl fun r _ ↦ ?_
                      rw [Real.volume_Ioo]
                _ = ∑' r : Fin (m i0), volume (Set.Ioo (a i0 r) (b i0 r)) :=
                    (tsum_fintype _).symm
                _ = volume (⋃ r : Fin (m i0), Set.Ioo (a i0 r) (b i0 r)) :=
                    (MeasureTheory.measure_iUnion hdisj (fun _ ↦ measurableSet_Ioo)).symm
                _ ≤ volume (Set.Icc (0 : ℝ) (2 * Real.pi)) := MeasureTheory.measure_mono hsub
                _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Icc, sub_zero]
            rw [← ENNReal.ofReal_sum_of_nonneg
              (fun r _ ↦ sub_nonneg.mpr (hfam0.1 r).2.1.le)] at hsum_meas
            exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_meas
    · intro r₁ _ r₂ _ hr
      have := congrFun hr i0
      simpa [emb] using this
  have hidx_zero : ∀ {α : Finset (Fin d)} (Λ : Fin d → ℕ → ℝ),
      α ≠ {i0} → α.Nonempty → indexSetVariation Λ α f = 0 := by
    intro α Λ hne hne_empty
    rw [indexSetVariation_def]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun x _ ↦ ?_
    rw [sliceVariation_def]
    refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun _ ↦ ?_
    rw [variationFiniteSum_def]
    exact le_of_eq (Finset.sum_eq_zero fun g _ ↦ by simp [hmixed_zero _ _ _ hne hne_empty])
  have hbv : f ∈ BVH d := by
    rw [mem_bvH_iff, mem_bvLambda_iff_forall_nonempty]
    intro α hα
    by_cases hα0 : α = {i0}
    · subst hα0
      have h1 := hshift_bound 1 le_rfl
      have hEq : shiftedIndexSetVariation (fun _ : Fin d ↦ harmonicSeq) {i0} i0 1 f =
          indexSetVariation (fun _ : Fin d ↦ harmonicSeq) {i0} f := by
        rw [shiftedIndexSetVariation_def]
        have hupd : Function.update (fun _ : Fin d ↦ harmonicSeq) i0
            (shiftSeq harmonicSeq 1) = (fun _ : Fin d ↦ harmonicSeq) := by
          ext j s
          by_cases hj : j = i0
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        rw [hupd]
      rw [← hEq]
      exact h1.trans_lt ENNReal.ofReal_lt_top
    · rw [hidx_zero _ hα0 hα]
      exact ENNReal.zero_lt_top
  have hcv : f ∈ CVH d := by
    rw [mem_cvH_iff, mem_cvLambda_iff]
    refine ⟨by rwa [← mem_bvH_iff], fun α hα k hk ↦ ?_⟩
    by_cases hα0 : α = {i0}
    · subst hα0
      have hk0 : k = i0 := Finset.mem_singleton.mp hk
      subst hk0
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * Real.pi / (n : ℝ)))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ 2 * Real.pi / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * Real.pi / (n : ℝ)))
            atTop (𝓝 (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.tendsto 0).comp h0
        simpa [ENNReal.ofReal_zero] using h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
        (Filter.Eventually.of_forall fun _ ↦ bot_le)
        (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hshift_bound n hn⟩)
    · have hzero : ∀ n : ℕ, shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f = 0 :=
        fun n ↦ by
          rw [shiftedIndexSetVariation_def]
          exact hidx_zero _ hα0 hα
      simp_rw [hzero]
      exact tendsto_const_nhds
  refine ⟨f, mem_torusClass_iff.mpr ⟨hcv, isTorusFunction_iff.mpr ⟨hf_meas, hf_per⟩⟩, 0,
    fun j ↦ if j = i0 then Real.pi / 2 else 0, ?_⟩
  simp [f]

/-- **Sharpness witness under standard Lean axioms**: without the measurability and coordinatewise
$2\pi$-periodicity condition (`IsTorusFunction`), `CVH 1` is not a class of convergence on $T^1$. -/
theorem not_isClassOfConvergence_cvH_without_torusHyp : ¬ IsClassOfConvergence (CVH 1) := by
  classical
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ if x ∈ torusCube 1 then 0 else 1
  have hfv : f ∈ CVH 1 := by
    have hzero : ∀ (Λ : Fin 1 → ℕ → ℝ) (α : Finset (Fin 1)),
        indexSetVariation Λ α f = 0 := by
      intro Λ α
      rw [indexSetVariation_def]
      refine le_antisymm ?_ bot_le
      refine iSup₂_le fun x hx ↦ ?_
      rw [sliceVariation_def]
      refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
      rw [variationFiniteSum_def]
      refine le_of_eq (Finset.sum_eq_zero fun g hg ↦ ?_)
      have hcorner : ∀ β ∈ α.powerset,
          cornerPoint α β (selectEndpoint a g) (selectEndpoint b g) x ∈ torusCube 1 := by
        intro β _
        refine cornerPoint_mem_torusCube α β (fun j hj ↦ ?_) (fun j hj ↦ ?_) hx
        · have hg_lt : g j < m j := (mem_boxIndexFinset_iff.mp hg).1 j hj
          rw [selectEndpoint_apply_of_lt _ _ hg_lt, mem_torusInterval_iff]
          have hmem := ((isTorusIntervalFamily_iff).mp (hab j)).1 ⟨g j, hg_lt⟩
          exact ⟨hmem.1, hmem.2.1.le.trans hmem.2.2⟩
        · have hg_lt : g j < m j := (mem_boxIndexFinset_iff.mp hg).1 j hj
          rw [selectEndpoint_apply_of_lt _ _ hg_lt, mem_torusInterval_iff]
          have hmem := ((isTorusIntervalFamily_iff).mp (hab j)).1 ⟨g j, hg_lt⟩
          exact ⟨hmem.1.trans hmem.2.1.le, hmem.2.2⟩
      have hmixed0 : mixedDiff f α (selectEndpoint a g) (selectEndpoint b g) x = 0 := by
        rw [mixedDiff_def]
        refine Finset.sum_eq_zero fun β hβ ↦ ?_
        have hc : f (cornerPoint α β (selectEndpoint a g) (selectEndpoint b g) x) = 0 :=
          ite_eq_left_iff.mpr fun h ↦ absurd (hcorner β hβ) h
        simp [hc]
      simp [hmixed0]
    rw [mem_cvH_iff, mem_cvLambda_iff]
    refine ⟨?_, fun α _ k _ ↦ ?_⟩
    · rw [mem_bvLambda_iff_forall_nonempty]
      intro α _
      rw [hzero]
      exact ENNReal.zero_lt_top
    · simp_rw [shiftedIndexSetVariation_def, hzero]
      exact tendsto_const_nhds
  intro hconv
  let x0 : Fin 1 → ℝ := fun _ ↦ Real.pi
  have hx0_mem : x0 ∈ torusCube 1 := by
    rw [mem_torusCube_iff]
    intro i
    exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hcont : ContinuousAt f x0 := by
    have hopen : IsOpen {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < 2 * Real.pi} :=
      isOpen_Ioo.preimage (continuous_apply 0)
    have hx0_in : x0 ∈ {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < 2 * Real.pi} := by
      simp [x0, Real.pi_pos]
    have hconst : EqOn (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) f
        {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < 2 * Real.pi} := by
      intro y hy
      have hy_mem : y ∈ torusCube 1 := by
        rw [mem_torusCube_iff]
        intro i; fin_cases i
        exact ⟨hy.1.le, hy.2.le⟩
      dsimp [f]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hy_mem h).symm
    exact (continuousOn_const.continuousAt (hopen.mem_nhds hx0_in)).congr
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hx0_in) hconst)
  have hlim := (hconv f hfv).1 x0 hx0_mem (isRegularPoint_of_continuousAt hcont)
  rw [regularValue_eq_of_continuousAt hcont] at hlim
  have hfx0 : f x0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hx0_mem h
  rw [hfx0] at hlim
  have hval : ∀ N : ℕ, rectFourierPartialSum (fun _ ↦ N) f x0 = 1 / 2 := by
    intro N
    rw [rectFourierPartialSum_def, pow_one]
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' torusInterval = torusCube 1 := by
      ext t
      simp only [Set.mem_preimage, mem_torusInterval_iff, mem_torusCube_iff, e,
        MeasurableEquiv.funUnique_apply]
      constructor
      · intro h i; fin_cases i; exact h
      · intro h; exact h 0
    let g1 : ℝ → ℝ := fun u ↦ if Real.pi + u ≤ 2 * Real.pi then (0 : ℝ) else dirichletKernel N u
    have hmeas_tc : MeasurableSet (torusCube 1) := by
      rw [torusCube_def, torusInterval_def]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hint_eq :
        ∫ t in torusCube 1, f (x0 + t) * ∏ s : Fin 1, dirichletKernel N (t s) =
        ∫ u in torusInterval, g1 u := by
      have hcongr_t :
          ∫ t in torusCube 1, f (x0 + t) * ∏ s : Fin 1, dirichletKernel N (t s) =
          ∫ t in e ⁻¹' torusInterval, g1 (e t) := by
        rw [hpre]
        refine MeasureTheory.setIntegral_congr_fun hmeas_tc ?_
        · intro t ht
          have ht0 : 0 ≤ t 0 ∧ t 0 ≤ 2 * Real.pi := by
            simpa [mem_torusCube_iff] using ht
          have hmem_iff : x0 + t ∈ torusCube 1 ↔ Real.pi + t 0 ≤ 2 * Real.pi := by
            rw [mem_torusCube_iff]
            constructor
            · intro h; exact (h 0).2
            · intro h i; fin_cases i
              dsimp [x0]
              exact ⟨by linarith [Real.pi_pos, ht0.1], h⟩
          have hprod1 : (∏ s : Fin 1, dirichletKernel N (t s)) = dirichletKernel N (t 0) :=
            Fintype.prod_unique (fun s : Fin 1 ↦ dirichletKernel N (t s))
          have hdef : (default : Fin 1) = 0 := rfl
          simp only [f, g1, e, MeasurableEquiv.funUnique_apply, hdef, hmem_iff, hprod1]
          split_ifs <;> ring
      rw [hcongr_t, hmp.setIntegral_preimage_emb e.measurableEmbedding g1 torusInterval]
    rw [hint_eq, torusInterval_def]
    have hint_ite : IntegrableOn g1 (Set.Icc (0 : ℝ) (2 * Real.pi)) volume := by
      have hg1_meas : AEStronglyMeasurable g1 (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))
        := by
        refine Measurable.aestronglyMeasurable ?_
        exact Measurable.ite
          (measurableSet_le (measurable_const.add measurable_id) measurable_const)
          measurable_const (continuous_dirichletKernel N).measurable
      refine (continuous_dirichletKernel N).integrableOn_Icc.norm.mono' hg1_meas ?_
      refine Filter.Eventually.of_forall fun u ↦ ?_
      dsimp [g1]
      split_ifs
      · simp
      · exact le_rfl
    have hsplit :
        ∫ u in Set.Icc (0 : ℝ) (2 * Real.pi), g1 u =
        ∫ u in Set.Ioc Real.pi (2 * Real.pi), dirichletKernel N u := by
      have h_eq : Set.Icc (0 : ℝ) (2 * Real.pi) =
          Set.Icc (0 : ℝ) Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) := by
        ext u; simp only [Set.mem_Icc, Set.mem_Ioc, Set.mem_union]; constructor
        · intro ⟨h1, h2⟩; exact le_or_gt u Real.pi |>.imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith [Real.pi_pos],
          by linarith [Real.pi_pos]⟩
      rw [h_eq, MeasureTheory.setIntegral_union]
      · have h0 : ∫ u in Set.Icc (0 : ℝ) Real.pi, g1 u = 0 := by
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
          exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hu.2]) h
        have h1 : ∫ u in Set.Ioc Real.pi (2 * Real.pi), g1 u =
            ∫ u in Set.Ioc Real.pi (2 * Real.pi), dirichletKernel N u := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (by linarith [hu.1]))
        rw [h0, h1, zero_add]
      · rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
      · exact measurableSet_Ioc
      · exact hint_ite.mono_set (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))
      · exact hint_ite.mono_set (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc_left Real.pi_pos.le))
    have hsplit_clean :
        ∫ u in Set.Ioc Real.pi (2 * Real.pi), dirichletKernel N u = Real.pi / 2 := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((continuous_dirichletKernel N).intervalIntegrable 0 Real.pi)
        ((continuous_dirichletKernel N).intervalIntegrable Real.pi (2 * Real.pi))
      have hfull : ∫ u in (0 : ℝ)..(2 * Real.pi), dirichletKernel N u = Real.pi := by
        rw [intervalIntegral.integral_of_le (by positivity),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_dirichletKernel_Icc N
      have hhalf : ∫ u in (0 : ℝ)..Real.pi, dirichletKernel N u = Real.pi / 2 := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact integral_dirichletKernel_Icc_zero_pi N
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi),
        intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)]
        at hadd
      rw [intervalIntegral.integral_of_le Real.pi_pos.le] at hhalf
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)]
        at hfull
      linarith
    rw [hsplit, hsplit_clean]
    field_simp [Real.pi_ne_zero]
  have hdiag : Tendsto (fun n : ℕ ↦ (fun _ : Fin 1 ↦ n)) atTop (Filter.pi fun _ ↦ atTop) :=
    Filter.tendsto_pi.mpr fun _ ↦ tendsto_id
  have hconst : Tendsto (fun n : ℕ ↦ rectFourierPartialSum (fun _ ↦ n) f x0) atTop (𝓝 0) :=
    hlim.comp hdiag
  have hconst' : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hfn : (fun n : ℕ ↦ rectFourierPartialSum (fun _ ↦ n) f x0) = fun _ ↦ (1 / 2 : ℝ) :=
      funext hval
    rwa [hfn] at hconst
  have heq : (1 / 2 : ℝ) = 0 := (tendsto_nhds_unique hconst' tendsto_const_nhds).symm
  norm_num at heq

end MultipleFourier

end
end
