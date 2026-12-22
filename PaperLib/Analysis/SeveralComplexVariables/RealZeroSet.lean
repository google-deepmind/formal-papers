module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import PaperLib.Analysis.Analytic.ZeroSet
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Totally Real Uniqueness and Positive-Measure Zero Loci on $\mathbb{R}^d$

This module develops global uniqueness and Lebesgue zero-set smallness for entire functions on
`Fin d → ℂ` restricted along the totally real embeddings `ofRealPi` (`(Fin d → ℝ) →
(Fin d → ℂ)`) and `Complex.ofRealEuclid` (`EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)`), and deduces
linear independence of Euclidean oscillatory characters on subsets of nonzero Lebesgue measure:

1. **Real-to-complex coordinate embeddings**:
   `Complex.ofRealFun` on arbitrary index types `ι → ℝ`, `ofRealPi` on `Fin d → ℝ`
   (imported from `PaperLib.Analysis.Analytic.PartialDeriv` with
   additional algebraic and injectivity lemmas), and `Complex.ofRealEuclid` on
   `EuclideanSpace ℝ (Fin d)`.
2. **Real-analyticity of restrictions and positive-measure uniqueness**:
   Every entire map `F : (Fin d → ℂ) → E` into a complex normed space `E` that vanishes identically
   on `ℝ^d` vanishes on all of `ℂ^d`; when `E` is complete, `x ↦ F (ofRealPi x)` and
   `x ↦ F (ofRealEuclid x)` are globally real-analytic (`AnalyticOnNhd ℝ · Set.univ`); and for any
   complex normed space `E`, if `F ≠ 0`, its real zero locus has Lebesgue measure zero, so two
   entire maps agreeing (or agreeing almost everywhere) on a set `𝒴` of nonzero outer Lebesgue
   measure are globally equal.
3. **Entire exponential sums and character linear independence**:
   `Complex.euclidExpPoly` complexifies finite linear combinations of Euclidean characters
   `t ↦ exp(-2πi ⟪x, t⟫_ℝ)` to entire functions on `Fin d → ℂ`, yielding vanishing of all
   coefficients whenever the exponential sum vanishes almost everywhere on a set of nonzero
   Lebesgue measure in `EuclideanSpace ℝ (Fin d)`.
4. **Domain-authentic witnesses and sharpness**:
   Nonempty measure-zero real zero locus of `(z 0) ^ 2 + (z 1) ^ 2 - 1` on `ℝ²` (the unit circle),
   failure when complex differentiability is weakened to `ContDiff ℝ ⊤` (`z 0 - star (z 0)`), and
   failure when `volume 𝒴 ≠ 0` is weakened to nonemptiness (`z 0` on `{0}`).

## Main declarations

* `Complex.ofRealFun`, `Complex.ofRealPi_def`, `Complex.ofRealPi_neg`, `Complex.ofRealPi_smul`,
  `Complex.ofRealPi_injective`, `Complex.ofRealEuclid`, `Complex.ofRealEuclid_def`,
  `Complex.ofRealEuclid_apply`, `Complex.ofRealEuclid_eq_ofRealPi`,
  `Complex.continuous_ofRealEuclid`, `Complex.ofRealEuclid_injective`: real-to-complex embeddings
  on `ι → ℝ`, `Fin d → ℝ`, and `EuclideanSpace ℝ (Fin d)`.
* `Complex.eq_zero_of_differentiable_of_forall_ofRealPi_eq_zero`,
  `Complex.eq_zero_of_differentiable_of_forall_ofRealEuclid_eq_zero`: identity principle from the
  totally real subspace `ℝ^d` to `ℂ^d` for entire maps into any complex normed space.
* `Complex.analyticOnNhd_ofRealPi_of_differentiable`,
  `Complex.analyticOnNhd_ofRealEuclid_of_differentiable`: global real-analyticity of restrictions
  of Banach-valued entire maps to `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`.
* `Complex.volume_setOf_ofRealPi_eq_zero`, `Complex.volume_setOf_ofRealEuclid_eq_zero`,
  `Complex.eq_zero_of_differentiable_of_ae_eq_zero_pi`,
  `Complex.eq_zero_of_differentiable_of_ae_eq_zero_euclid`,
  `Complex.eq_zero_of_differentiable_of_volume_ne_zero_pi`,
  `Complex.eq_zero_of_differentiable_of_volume_ne_zero_euclid`,
  `Complex.eq_of_differentiable_of_ae_eq_euclid`,
  `Complex.eq_of_differentiable_of_volume_ne_zero_euclid`: Lebesgue zero-locus smallness and
  positive-measure uniqueness for entire maps.
* `Complex.euclidExpPoly`, `Complex.differentiable_euclidExpPoly`,
  `Complex.euclidExpPoly_ofRealEuclid`, `Complex.eq_zero_of_forall_sum_exp_inner_eq_zero`,
  `Complex.eq_zero_of_ae_sum_exp_inner_eq_zero`,
  `Complex.eq_zero_of_sum_exp_inner_eq_zero_on_pos_volume`: entire exponential polynomials and
  character linear independence on sets of nonzero Lebesgue measure.
* `Complex.unitCircle_realZeroSet_nonempty_and_volume_eq_zero`,
  `Complex.contDiff_sub_star_ofRealEuclid_eq_zero_and_ne_zero`,
  `Complex.differentiable_proj_zero_on_singleton_and_ne_zero`: positive witness and hypothesis
  sharpness counterexamples.

## References

* Philipp Grohs, Lukas Liehr, *Non-uniqueness theory in sampled STFT phase retrieval*,
  arXiv:2207.05628 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace Complex

/-! ### Coordinatewise real-to-complex embeddings -/

section RealEmbeddings

/-- Coordinatewise real-to-complex inclusion `(ι → ℝ) → (ι → ℂ)` for an arbitrary index type `ι`. -/
def ofRealFun {ι : Type*} (x : ι → ℝ) : ι → ℂ := fun i ↦ (x i : ℂ)

/-- Definitional expansion of `Complex.ofRealFun`. -/
theorem ofRealFun_def {ι : Type*} (x : ι → ℝ) : ofRealFun x = fun i ↦ (x i : ℂ) := by rfl

@[simp, grind =]
theorem ofRealFun_apply {ι : Type*} (x : ι → ℝ) (i : ι) : ofRealFun x i = (x i : ℂ) := by rfl

@[simp, grind =]
theorem ofRealFun_zero {ι : Type*} : ofRealFun (0 : ι → ℝ) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem ofRealFun_add {ι : Type*} (x y : ι → ℝ) :
    ofRealFun (x + y) = ofRealFun x + ofRealFun y := by
  ext i
  simp

@[simp, grind =]
theorem ofRealFun_neg {ι : Type*} (x : ι → ℝ) :
    ofRealFun (-x) = -ofRealFun x := by
  ext i
  simp

@[simp, grind =]
theorem ofRealFun_sub {ι : Type*} (x y : ι → ℝ) :
    ofRealFun (x - y) = ofRealFun x - ofRealFun y := by
  ext i
  simp

@[simp, grind =]
theorem ofRealFun_smul {ι : Type*} (r : ℝ) (x : ι → ℝ) :
    ofRealFun (r • x) = r • ofRealFun x := by
  ext i
  simp [Complex.real_smul]

/-- `Complex.ofRealFun` is continuous for the product topology. -/
@[continuity, fun_prop]
theorem continuous_ofRealFun (ι : Type*) : Continuous (ofRealFun (ι := ι)) :=
  continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)

/-- `Complex.ofRealFun` is injective. -/
theorem ofRealFun_injective (ι : Type*) : Function.Injective (ofRealFun (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦
    Complex.ofReal_injective (by simpa only [ofRealFun_apply] using congr_fun h i)

/-- Definitional expansion of `ofRealPi` on `Fin d → ℝ`. -/
theorem ofRealPi_def {d : ℕ} (x : Fin d → ℝ) : ofRealPi x = fun i ↦ (x i : ℂ) := by
  ext i
  exact ofRealPi_apply x i

/-- On `Fin d → ℝ`, `ofRealPi` agrees with `Complex.ofRealFun`. -/
theorem ofRealPi_eq_ofRealFun {d : ℕ} (x : Fin d → ℝ) : ofRealPi x = ofRealFun x := by
  ext i
  simp

@[simp, grind =]
theorem ofRealPi_neg {d : ℕ} (x : Fin d → ℝ) : ofRealPi (-x) = -ofRealPi x := by
  ext i
  simp

@[grind =]
theorem ofRealPi_smul {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    ofRealPi (r • x) = r • ofRealPi x :=
  _root_.ofRealPi_smul r x

/-- `ofRealPi` is injective. -/
theorem ofRealPi_injective (d : ℕ) : Function.Injective (ofRealPi (d := d)) :=
  _root_.ofRealPi_injective d

/-- Canonical totally real embedding `EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)` sending a real
Euclidean vector `x` to `(i ↦ (x i : ℂ))`. -/
def ofRealEuclid {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ := fun i ↦ (x i : ℂ)

/-- Definitional expansion of `Complex.ofRealEuclid`. -/
theorem ofRealEuclid_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ofRealEuclid x = fun i ↦ (x i : ℂ) := by rfl

@[simp, grind =]
theorem ofRealEuclid_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ofRealEuclid x i = (x i : ℂ) := by rfl

/-- `Complex.ofRealEuclid` factors through `WithLp.ofLp` and `ofRealPi`. -/
theorem ofRealEuclid_eq_ofRealPi {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ofRealEuclid x = ofRealPi x.ofLp := by
  ext i
  simp

@[simp, grind =]
theorem ofRealEuclid_zero {d : ℕ} : ofRealEuclid (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem ofRealEuclid_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ofRealEuclid (x + y) = ofRealEuclid x + ofRealEuclid y := by
  ext i
  simp

@[simp, grind =]
theorem ofRealEuclid_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ofRealEuclid (-x) = -ofRealEuclid x := by
  ext i
  simp

@[simp, grind =]
theorem ofRealEuclid_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ofRealEuclid (x - y) = ofRealEuclid x - ofRealEuclid y := by
  ext i
  simp

@[simp, grind =]
theorem ofRealEuclid_smul {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ofRealEuclid (r • x) = r • ofRealEuclid x := by
  ext i
  simp [Complex.real_smul]

/-- `Complex.ofRealEuclid` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofRealEuclid (d : ℕ) : Continuous (ofRealEuclid (d := d)) :=
  continuous_pi fun i ↦ Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)

/-- `Complex.ofRealEuclid` is injective. -/
theorem ofRealEuclid_injective (d : ℕ) : Function.Injective (ofRealEuclid (d := d)) := by
  intro x y h
  ext i
  exact Complex.ofReal_injective (by simpa only [ofRealEuclid_apply] using congr_fun h i)

private noncomputable def ofRealPiCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private lemma ofRealPiCLM_apply {d : ℕ} (x : Fin d → ℝ) :
    ofRealPiCLM d x = ofRealPi x := by
  ext i
  simp [ofRealPiCLM]

private noncomputable def ofRealEuclidCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private lemma ofRealEuclidCLM_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ofRealEuclidCLM d x = ofRealEuclid x := by
  ext i
  simp [ofRealEuclidCLM]

end RealEmbeddings

/-! ### Restriction of entire maps to `ℝ^d` and positive-measure uniqueness -/

section RealUniqueness

/-- If `F : (Fin d → ℂ) → E` is complex differentiable everywhere into a complex Banach space `E`,
then its restriction `x ↦ F (ofRealPi x)` to `Fin d → ℝ` is real-analytic at every point. -/
theorem analyticOnNhd_ofRealPi_of_differentiable {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : (Fin d → ℂ) → E} (hF : Differentiable ℂ F) :
    AnalyticOnNhd ℝ (fun x : Fin d → ℝ ↦ F (ofRealPi x)) Set.univ := by
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    hF.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  intro x _
  have h1 : AnalyticAt ℝ F (ofRealPiCLM d x) := (hF_an _ (mem_univ _)).restrictScalars
  have hfun : (fun y : Fin d → ℝ ↦ F (ofRealPi y)) = fun y ↦ F (ofRealPiCLM d y) := by
    ext y
    rw [ofRealPiCLM_apply]
  rw [hfun]
  exact h1.fun_comp ((ofRealPiCLM d).analyticAt x)

/-- If `F : (Fin d → ℂ) → E` is complex differentiable everywhere into a complex Banach space `E`,
then its restriction `x ↦ F (ofRealEuclid x)` to `EuclideanSpace ℝ (Fin d)` is real-analytic at
every point. -/
theorem analyticOnNhd_ofRealEuclid_of_differentiable {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : (Fin d → ℂ) → E} (hF : Differentiable ℂ F) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ F (ofRealEuclid x)) Set.univ := by
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    hF.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  intro x _
  have h1 : AnalyticAt ℝ F (ofRealEuclidCLM d x) := (hF_an _ (mem_univ _)).restrictScalars
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ F (ofRealEuclid y)) =
        fun y ↦ F (ofRealEuclidCLM d y) := by
    ext y
    rw [ofRealEuclidCLM_apply]
  rw [hfun]
  exact h1.fun_comp ((ofRealEuclidCLM d).analyticAt x)

/-- **Identity theorem from `ℝ^d` to `ℂ^d` (`Fin d → ℝ`)**: an entire map `F : (Fin d → ℂ) → E`
into a complex normed space `E` that vanishes on `ofRealPi x` for every `x : Fin d → ℝ` vanishes
identically on `Fin d → ℂ`. -/
theorem eq_zero_of_differentiable_of_forall_ofRealPi_eq_zero {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} (hF : Differentiable ℂ F)
    (hzero : ∀ x : Fin d → ℝ, F (ofRealPi x) = 0) : F = 0 := by
  let ι : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hι_inj : Function.Injective ι := UniformSpace.Completion.coe_injective E
  have hcomp_diff : Differentiable ℂ (ι ∘ F) := ι.differentiable.comp hF
  have hcomp_an : AnalyticOnNhd ℂ (ι ∘ F) Set.univ :=
    hcomp_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  ext z
  have hr : 0 < ‖z‖ + 1 := by positivity
  have hz_mem : z ∈ ball (ofRealPi (0 : Fin d → ℝ)) (‖z‖ + 1) := by
    rw [ofRealPi_zero, mem_ball_zero_iff]
    linarith
  have hcz : (ι ∘ F) z = 0 :=
    PaperLib.Analysis.Analytic.analyticOnNhd_eqOn_zero_of_realSlice hr
      (hcomp_an.mono (subset_univ _))
      (fun x _ ↦ by simp [Function.comp_apply, hzero x]) z hz_mem
  exact hι_inj (by simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using hcz)

/-- **Identity theorem from `ℝ^d` to `ℂ^d` (`EuclideanSpace ℝ (Fin d)`)**: an entire map
`F : (Fin d → ℂ) → E` into a complex normed space `E` that vanishes on `ofRealEuclid x` for every
`x : EuclideanSpace ℝ (Fin d)` vanishes identically on `Fin d → ℂ`. -/
theorem eq_zero_of_differentiable_of_forall_ofRealEuclid_eq_zero {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} (hF : Differentiable ℂ F)
    (hzero : ∀ x : EuclideanSpace ℝ (Fin d), F (ofRealEuclid x) = 0) : F = 0 := by
  refine eq_zero_of_differentiable_of_forall_ofRealPi_eq_zero hF fun x ↦ ?_
  have heq : ofRealEuclid (WithLp.toLp 2 x) = ofRealPi x := by
    ext i
    simp
  rw [← heq]
  exact hzero (WithLp.toLp 2 x)

/-- If `F : (Fin d → ℂ) → E` is complex differentiable everywhere and `F ≠ 0`, then its real zero
set `{x : Fin d → ℝ | F (ofRealPi x) = 0}` has Lebesgue measure zero. -/
theorem volume_setOf_ofRealPi_eq_zero {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} (hF : Differentiable ℂ F) (hne : F ≠ 0) :
    (volume : Measure (Fin d → ℝ)) {x | F (ofRealPi x) = 0} = 0 := by
  let ι : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hι_inj : Function.Injective ι := UniformSpace.Completion.coe_injective E
  have hcomp_diff : Differentiable ℂ (ι ∘ F) := ι.differentiable.comp hF
  have han : AnalyticOnNhd ℝ (fun x : Fin d → ℝ ↦ (ι ∘ F) (ofRealPi x)) Set.univ :=
    analyticOnNhd_ofRealPi_of_differentiable hcomp_diff
  have hex : ∃ x ∈ (Set.univ : Set (Fin d → ℝ)), (ι ∘ F) (ofRealPi x) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hF0 : F = 0 := eq_zero_of_differentiable_of_forall_ofRealPi_eq_zero hF fun x ↦
      hι_inj (by simpa only [Function.comp_apply, map_zero] using hall x (mem_univ x))
    exact hne hF0
  have hset : {x : Fin d → ℝ | F (ofRealPi x) = 0} =
      {x ∈ (Set.univ : Set (Fin d → ℝ)) | (ι ∘ F) (ofRealPi x) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun h ↦ by simp [h], fun h ↦ hι_inj (by simpa only [map_zero] using h)⟩
  rw [hset]
  exact han.volume_setOf_eq_zero_pi isPreconnected_univ hex

/-- If `F : (Fin d → ℂ) → E` is complex differentiable everywhere and `F ≠ 0`, then its Euclidean
real zero set `{x : EuclideanSpace ℝ (Fin d) | F (ofRealEuclid x) = 0}` has Lebesgue measure
zero. -/
theorem volume_setOf_ofRealEuclid_eq_zero {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} (hF : Differentiable ℂ F) (hne : F ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | F (ofRealEuclid x) = 0} = 0 := by
  let ι : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hι_inj : Function.Injective ι := UniformSpace.Completion.coe_injective E
  have hcomp_diff : Differentiable ℂ (ι ∘ F) := ι.differentiable.comp hF
  have han : AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ (ι ∘ F) (ofRealEuclid x))
      Set.univ :=
    analyticOnNhd_ofRealEuclid_of_differentiable hcomp_diff
  have hex : ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      (ι ∘ F) (ofRealEuclid x) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hF0 : F = 0 := eq_zero_of_differentiable_of_forall_ofRealEuclid_eq_zero hF fun x ↦
      hι_inj (by simpa only [Function.comp_apply, map_zero] using hall x (mem_univ x))
    exact hne hF0
  have hset : {x : EuclideanSpace ℝ (Fin d) | F (ofRealEuclid x) = 0} =
      {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) | (ι ∘ F) (ofRealEuclid x) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun h ↦ by simp [h], fun h ↦ hι_inj (by simpa only [map_zero] using h)⟩
  rw [hset]
  exact han.measure_setOf_eq_zero isPreconnected_univ hex

/-- If `F : (Fin d → ℂ) → E` is complex differentiable everywhere and vanishes almost everywhere on
a subset `𝒴 ⊆ Fin d → ℝ` of nonzero outer Lebesgue measure, then `F = 0`. -/
theorem eq_zero_of_differentiable_of_ae_eq_zero_pi {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} {𝒴 : Set (Fin d → ℝ)}
    (hF : Differentiable ℂ F) (h𝒴 : volume 𝒴 ≠ 0)
    (hzero : ∀ᵐ x ∂volume, x ∈ 𝒴 → F (ofRealPi x) = 0) : F = 0 := by
  by_contra hne
  have hZ : volume {x : Fin d → ℝ | F (ofRealPi x) = 0} = 0 :=
    volume_setOf_ofRealPi_eq_zero hF hne
  have hdiff : volume {x : Fin d → ℝ | ¬ (x ∈ 𝒴 → F (ofRealPi x) = 0)} = 0 :=
    ae_iff.mp hzero
  have hsub : 𝒴 ⊆ {x : Fin d → ℝ | F (ofRealPi x) = 0} ∪
      {x : Fin d → ℝ | ¬ (x ∈ 𝒴 → F (ofRealPi x) = 0)} := by
    intro x hx
    by_cases hfx : F (ofRealPi x) = 0
    · exact Or.inl hfx
    · exact Or.inr fun h ↦ hfx (h hx)
  exact h𝒴 (measure_mono_null hsub (measure_union_null hZ hdiff))

/-- If `F : (Fin d → ℂ) → E` is complex differentiable everywhere and vanishes almost everywhere on
a subset `𝒴 ⊆ EuclideanSpace ℝ (Fin d)` of nonzero outer Lebesgue measure, then `F = 0`. -/
theorem eq_zero_of_differentiable_of_ae_eq_zero_euclid {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} {𝒴 : Set (EuclideanSpace ℝ (Fin d))}
    (hF : Differentiable ℂ F) (h𝒴 : volume 𝒴 ≠ 0)
    (hzero : ∀ᵐ x ∂volume, x ∈ 𝒴 → F (ofRealEuclid x) = 0) : F = 0 := by
  by_contra hne
  have hZ : volume {x : EuclideanSpace ℝ (Fin d) | F (ofRealEuclid x) = 0} = 0 :=
    volume_setOf_ofRealEuclid_eq_zero hF hne
  have hdiff : volume {x : EuclideanSpace ℝ (Fin d) | ¬ (x ∈ 𝒴 → F (ofRealEuclid x) = 0)} = 0 :=
    ae_iff.mp hzero
  have hsub : 𝒴 ⊆ {x : EuclideanSpace ℝ (Fin d) | F (ofRealEuclid x) = 0} ∪
      {x : EuclideanSpace ℝ (Fin d) | ¬ (x ∈ 𝒴 → F (ofRealEuclid x) = 0)} := by
    intro x hx
    by_cases hfx : F (ofRealEuclid x) = 0
    · exact Or.inl hfx
    · exact Or.inr fun h ↦ hfx (h hx)
  exact h𝒴 (measure_mono_null hsub (measure_union_null hZ hdiff))

/-- If `F : (Fin d → ℂ) → E` is complex differentiable everywhere and vanishes on a subset
`𝒴 ⊆ Fin d → ℝ` of nonzero outer Lebesgue measure, then `F = 0`. -/
theorem eq_zero_of_differentiable_of_volume_ne_zero_pi {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} {𝒴 : Set (Fin d → ℝ)}
    (hF : Differentiable ℂ F) (h𝒴 : volume 𝒴 ≠ 0)
    (hzero : ∀ x ∈ 𝒴, F (ofRealPi x) = 0) : F = 0 :=
  eq_zero_of_differentiable_of_ae_eq_zero_pi hF h𝒴 (Eventually.of_forall hzero)

/-- If `F : (Fin d → ℂ) → E` is complex differentiable everywhere and vanishes on a subset
`𝒴 ⊆ EuclideanSpace ℝ (Fin d)` of nonzero outer Lebesgue measure, then `F = 0`. -/
theorem eq_zero_of_differentiable_of_volume_ne_zero_euclid {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (Fin d → ℂ) → E} {𝒴 : Set (EuclideanSpace ℝ (Fin d))}
    (hF : Differentiable ℂ F) (h𝒴 : volume 𝒴 ≠ 0)
    (hzero : ∀ x ∈ 𝒴, F (ofRealEuclid x) = 0) : F = 0 :=
  eq_zero_of_differentiable_of_ae_eq_zero_euclid hF h𝒴 (Eventually.of_forall hzero)

/-- Two entire maps `F G : (Fin d → ℂ) → E` into a complex normed space that agree almost
everywhere on a subset `𝒴 ⊆ Fin d → ℝ` of nonzero outer Lebesgue measure are equal on all of
`Fin d → ℂ`. -/
theorem eq_of_differentiable_of_ae_eq_pi {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : (Fin d → ℂ) → E} {𝒴 : Set (Fin d → ℝ)}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (h𝒴 : volume 𝒴 ≠ 0)
    (heq : ∀ᵐ x ∂volume, x ∈ 𝒴 → F (ofRealPi x) = G (ofRealPi x)) : F = G := by
  refine sub_eq_zero.mp (eq_zero_of_differentiable_of_ae_eq_zero_pi (hF.sub hG) h𝒴 ?_)
  filter_upwards [heq] with x hx hx𝒴
  exact sub_eq_zero.mpr (hx hx𝒴)

/-- Two entire maps `F G : (Fin d → ℂ) → E` into a complex normed space that agree almost
everywhere on a subset `𝒴 ⊆ EuclideanSpace ℝ (Fin d)` of nonzero outer Lebesgue measure are equal
on all of `Fin d → ℂ`. -/
theorem eq_of_differentiable_of_ae_eq_euclid {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : (Fin d → ℂ) → E} {𝒴 : Set (EuclideanSpace ℝ (Fin d))}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (h𝒴 : volume 𝒴 ≠ 0)
    (heq : ∀ᵐ x ∂volume, x ∈ 𝒴 → F (ofRealEuclid x) = G (ofRealEuclid x)) : F = G := by
  refine sub_eq_zero.mp (eq_zero_of_differentiable_of_ae_eq_zero_euclid (hF.sub hG) h𝒴 ?_)
  filter_upwards [heq] with x hx hx𝒴
  exact sub_eq_zero.mpr (hx hx𝒴)

/-- Two entire maps `F G : (Fin d → ℂ) → E` into a complex normed space that agree on a subset
`𝒴 ⊆ Fin d → ℝ` of nonzero outer Lebesgue measure are equal on all of `Fin d → ℂ`. -/
theorem eq_of_differentiable_of_volume_ne_zero_pi {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : (Fin d → ℂ) → E} {𝒴 : Set (Fin d → ℝ)}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (h𝒴 : volume 𝒴 ≠ 0)
    (heq : ∀ x ∈ 𝒴, F (ofRealPi x) = G (ofRealPi x)) : F = G :=
  eq_of_differentiable_of_ae_eq_pi hF hG h𝒴 (Eventually.of_forall heq)

/-- Two entire maps `F G : (Fin d → ℂ) → E` into a complex normed space that agree on a subset
`𝒴 ⊆ EuclideanSpace ℝ (Fin d)` of nonzero outer Lebesgue measure are equal on all of
`Fin d → ℂ`. -/
theorem eq_of_differentiable_of_volume_ne_zero_euclid {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : (Fin d → ℂ) → E} {𝒴 : Set (EuclideanSpace ℝ (Fin d))}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (h𝒴 : volume 𝒴 ≠ 0)
    (heq : ∀ x ∈ 𝒴, F (ofRealEuclid x) = G (ofRealEuclid x)) : F = G :=
  eq_of_differentiable_of_ae_eq_euclid hF hG h𝒴 (Eventually.of_forall heq)

end RealUniqueness

/-! ### Entire exponential sums and character linear independence -/

section ExponentialPoly

/-- Entire exponential polynomial on `Fin d → ℂ` associated with a finite frequency set
`s : Finset (EuclideanSpace ℝ (Fin d))` and coefficients `c : EuclideanSpace ℝ (Fin d) → ℂ`,
defined by `∑ x ∈ s, c x * exp(-2πi ∑ j, x_j z_j)`. -/
noncomputable def euclidExpPoly {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * z j)

/-- Definitional expansion of `Complex.euclidExpPoly`. -/
theorem euclidExpPoly_def {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclidExpPoly s c = fun z ↦
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * z j) := by
  rfl

@[grind =]
theorem euclidExpPoly_apply {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℂ) (z : Fin d → ℂ) :
    euclidExpPoly s c z =
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * z j) := by
  rfl

@[simp, grind =]
theorem euclidExpPoly_empty {d : ℕ} (c : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclidExpPoly ∅ c = 0 := by
  ext z
  simp [euclidExpPoly_apply]

/-- `Complex.euclidExpPoly s c` is complex differentiable everywhere on `Fin d → ℂ`. -/
@[fun_prop]
theorem differentiable_euclidExpPoly {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℂ) :
    Differentiable ℂ (euclidExpPoly s c) := by
  rw [euclidExpPoly_def]
  refine Differentiable.fun_sum fun x _ ↦ Differentiable.const_mul ?_ (c x)
  refine Complex.differentiable_exp.comp (Differentiable.const_mul ?_ _)
  exact Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).const_mul (x j : ℂ)

/-- Restricting `Complex.euclidExpPoly s c` to `ofRealEuclid t` recovers the Euclidean oscillatory
character sum `∑ x ∈ s, c x * exp(-2πi ⟪x, t⟫_ℝ)`. -/
theorem euclidExpPoly_ofRealEuclid {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℂ) (t : EuclideanSpace ℝ (Fin d)) :
    euclidExpPoly s c (ofRealEuclid t) =
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t⟫_ℝ : ℂ)) := by
  rw [euclidExpPoly_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : (⟪x, t⟫_ℝ : ℂ) = ∑ j : Fin d, (x j : ℂ) * (t j : ℂ) := by
    rw [PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  simp only [ofRealEuclid_apply, hinner]

private lemma exp_neg_two_pi_I_inner_add {d : ℕ} (x t h : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t + h⟫_ℝ : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t⟫_ℝ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪x, h⟫_ℝ : ℂ)) := by
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma exp_neg_two_pi_I_inner_ne {d : ℕ} {x a : EuclideanSpace ℝ (Fin d)} (hxa : x ≠ a) :
    ∃ h : EuclideanSpace ℝ (Fin d),
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, h⟫_ℝ : ℂ)) -
        Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) ≠ 0 := by
  have hsub_ne : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have hnorm_pos : 0 < ‖x - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
  let h : EuclideanSpace ℝ (Fin d) := (1 / (2 * ‖x - a‖ ^ 2)) • (x - a)
  refine ⟨h, ?_⟩
  have hdiff_inner : ⟪x, h⟫_ℝ - ⟪a, h⟫_ℝ = 1 / 2 := by
    rw [← inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  have hx_inner : ⟪x, h⟫_ℝ = ⟪a, h⟫_ℝ + 1 / 2 := by linarith [hdiff_inner]
  have hexp_half : Complex.exp (-2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hexp_x : Complex.exp (-2 * Real.pi * Complex.I * (⟪x, h⟫_ℝ : ℂ)) =
      -Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) := by
    rw [hx_inner, Complex.ofReal_add, mul_add, Complex.exp_add, hexp_half, mul_neg_one]
  rw [hexp_x]
  have htwo : -Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) -
      Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) =
        (-2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) := by ring
  rw [htwo]
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

/-- **Global linear independence of Euclidean oscillatory characters**: if a finite linear
combination `∑ x ∈ s, c x * exp(-2πi ⟪x, t⟫_ℝ)` vanishes for every `t : EuclideanSpace ℝ (Fin d)`,
then `c x = 0` for every `x ∈ s`. -/
theorem eq_zero_of_forall_sum_exp_inner_eq_zero {d : ℕ}
    {s : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsum : ∀ t : EuclideanSpace ℝ (Fin d),
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t⟫_ℝ : ℂ)) = 0) :
    ∀ x ∈ s, c x = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    intro x hx
    exact False.elim (Finset.notMem_empty x hx)
  | insert a s ha ih =>
    have hcs : ∀ x ∈ s, c x = 0 := by
      intro x hx
      have hxa : x ≠ a := fun heq ↦ ha (heq ▸ hx)
      obtain ⟨h, hh_ne⟩ := exp_neg_two_pi_I_inner_ne hxa
      have hshift : ∀ t : EuclideanSpace ℝ (Fin d),
          ∑ y ∈ s,
            (c y * (Complex.exp (-2 * Real.pi * Complex.I * (⟪y, h⟫_ℝ : ℂ)) -
              Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)))) *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t⟫_ℝ : ℂ)) = 0 := by
        intro t
        have h1 := hsum (t + h)
        have h2 := hsum t
        rw [Finset.sum_insert ha, exp_neg_two_pi_I_inner_add] at h1
        rw [Finset.sum_insert ha] at h2
        have hcomb :
            (c a * (Complex.exp (-2 * Real.pi * Complex.I * (⟪a, t⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ))) +
              ∑ y ∈ s, c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t + h⟫_ℝ : ℂ))) -
            Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) *
              (c a * Complex.exp (-2 * Real.pi * Complex.I * (⟪a, t⟫_ℝ : ℂ)) +
                ∑ y ∈ s, c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t⟫_ℝ : ℂ))) = 0 := by
          rw [h1, h2, mul_zero, sub_zero]
        have hsub_sum :
            ∑ y ∈ s,
              (c y * (Complex.exp (-2 * Real.pi * Complex.I * (⟪y, h⟫_ℝ : ℂ)) -
                Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)))) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t⟫_ℝ : ℂ)) =
              (∑ y ∈ s, c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t + h⟫_ℝ : ℂ))) -
                Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) *
                  ∑ y ∈ s, c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t⟫_ℝ : ℂ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [exp_neg_two_pi_I_inner_add]
          ring
        have halg :
            (∑ y ∈ s, c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t + h⟫_ℝ : ℂ))) -
              Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) *
                ∑ y ∈ s, c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t⟫_ℝ : ℂ)) =
            (c a * (Complex.exp (-2 * Real.pi * Complex.I * (⟪a, t⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ))) +
              ∑ y ∈ s, c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t + h⟫_ℝ : ℂ))) -
            Complex.exp (-2 * Real.pi * Complex.I * (⟪a, h⟫_ℝ : ℂ)) *
              (c a * Complex.exp (-2 * Real.pi * Complex.I * (⟪a, t⟫_ℝ : ℂ)) +
                ∑ y ∈ s, c y * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, t⟫_ℝ : ℂ))) := by
          ring
        rw [hsub_sum, halg]
        exact hcomb
      have hprod_zero := ih hshift x hx
      exact (mul_eq_zero.mp hprod_zero).resolve_right hh_ne
    have hca : c a = 0 := by
      have h0 := hsum 0
      rw [Finset.sum_insert ha] at h0
      have htail : ∑ x ∈ s, c x *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ : ℂ)) =
            0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [hcs x hx]
      rw [htail, add_zero] at h0
      simpa only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_one] using h0
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hca
    · exact hcs x hxs

/-- **Character linear independence from almost-everywhere vanishing on a positive-volume set**: if
`volume 𝒴 ≠ 0` and `∑ x ∈ s, c x * exp(-2πi ⟪x, t⟫_ℝ) = 0` for almost every `t ∈ 𝒴`, then
`c x = 0` for all `x ∈ s`. -/
theorem eq_zero_of_ae_sum_exp_inner_eq_zero {d : ℕ}
    {s : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℂ}
    {𝒴 : Set (EuclideanSpace ℝ (Fin d))} (h𝒴 : volume 𝒴 ≠ 0)
    (hsum : ∀ᵐ t ∂volume, t ∈ 𝒴 →
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t⟫_ℝ : ℂ)) = 0) :
    ∀ x ∈ s, c x = 0 := by
  have hae_poly : ∀ᵐ t ∂volume, t ∈ 𝒴 → euclidExpPoly s c (ofRealEuclid t) = 0 := by
    filter_upwards [hsum] with t ht ht𝒴
    rw [euclidExpPoly_ofRealEuclid]
    exact ht ht𝒴
  have hpoly_zero : euclidExpPoly s c = 0 :=
    eq_zero_of_differentiable_of_ae_eq_zero_euclid (differentiable_euclidExpPoly s c) h𝒴 hae_poly
  refine eq_zero_of_forall_sum_exp_inner_eq_zero fun t ↦ ?_
  rw [← euclidExpPoly_ofRealEuclid, hpoly_zero, Pi.zero_apply]

/-- **Character linear independence on a set of nonzero outer Lebesgue measure**: if `volume 𝒴 ≠ 0`
and `∑ x ∈ s, c x * exp(-2πi ⟪x, t⟫_ℝ) = 0` for every `t ∈ 𝒴`, then `c x = 0` for all `x ∈ s`. -/
theorem eq_zero_of_sum_exp_inner_eq_zero_on_pos_volume {d : ℕ}
    {s : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℂ}
    {𝒴 : Set (EuclideanSpace ℝ (Fin d))} (h𝒴 : volume 𝒴 ≠ 0)
    (hsum : ∀ t ∈ 𝒴,
      ∑ x ∈ s, c x * Complex.exp (-2 * Real.pi * Complex.I * (⟪x, t⟫_ℝ : ℂ)) = 0) :
    ∀ x ∈ s, c x = 0 :=
  eq_zero_of_ae_sum_exp_inner_eq_zero h𝒴 (Eventually.of_forall hsum)

end ExponentialPoly

/-! ### Domain-authentic positive witness and sharpness counterexamples -/

section Witnesses

/-- Positive witness in complex dimension `2`: the entire polynomial
`F(z₀, z₁) = z₀ ^ 2 + z₁ ^ 2 - 1` on `Fin 2 → ℂ` is nonzero, its Euclidean real zero locus (the
unit circle in `EuclideanSpace ℝ (Fin 2)`) contains `EuclideanSpace.single 0 1` (hence is
nonempty), and its Lebesgue volume is zero. -/
theorem unitCircle_realZeroSet_nonempty_and_volume_eq_zero :
    let F : (Fin 2 → ℂ) → ℂ := fun z ↦ (z 0) ^ 2 + (z 1) ^ 2 - 1
    Differentiable ℂ F ∧
      F ≠ 0 ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        {x : EuclideanSpace ℝ (Fin 2) | F (ofRealEuclid x) = 0} ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {x : EuclideanSpace ℝ (Fin 2) | F (ofRealEuclid x) = 0} = 0 := by
  intro F
  have hdiff : Differentiable ℂ F :=
    (((differentiable_apply (0 : Fin 2)).pow 2).add
      ((differentiable_apply (1 : Fin 2)).pow 2)).sub (differentiable_const 1)
  have hne : F ≠ 0 := by
    intro h0
    have hval : F 0 = 0 := congr_fun h0 0
    norm_num [F] at hval
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      {x : EuclideanSpace ℝ (Fin 2) | F (ofRealEuclid x) = 0} := by
    simp [F]
  exact ⟨hdiff, hne, hmem, volume_setOf_ofRealEuclid_eq_zero hdiff hne⟩

/-- Sharpness witness for complex differentiability: the real-smooth map
`z ↦ z 0 - star (z 0)` on `Fin 1 → ℂ` satisfies `ContDiff ℝ ⊤` and vanishes at `ofRealEuclid x` for
every `x ∈ Set.univ` (where `volume Set.univ ≠ 0`), yet evaluates to `2 * Complex.I ≠ 0` at
`fun _ ↦ Complex.I`. -/
theorem contDiff_sub_star_ofRealEuclid_eq_zero_and_ne_zero :
    let F : (Fin 1 → ℂ) → ℂ := fun z ↦ z 0 - star (z 0)
    ContDiff ℝ (⊤ : ℕ∞) F ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) Set.univ ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), F (ofRealEuclid x) = 0) ∧
      F (fun _ ↦ Complex.I) ≠ 0 := by
  intro F
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 1 → ℂ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).contDiff
  have hcd : ContDiff ℝ (⊤ : ℕ∞) F :=
    hproj.sub (Complex.conjCLE.contDiff.comp hproj)
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 1))) Set.univ ≠ 0 :=
    (isOpen_univ.measure_ne_zero volume Set.univ_nonempty)
  have hreal : ∀ x : EuclideanSpace ℝ (Fin 1), F (ofRealEuclid x) = 0 := fun x ↦ by
    simp [F]
  have hI : F (fun _ ↦ Complex.I) ≠ 0 := by
    simp only [F, Complex.star_def, Complex.conj_I, sub_neg_eq_add]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero |> fun h ↦ by
      rwa [two_mul] at h
  exact ⟨hcd, huniv, hreal, hI⟩

/-- Sharpness witness for positive measure: the coordinate projection `z ↦ z 0` on `Fin 1 → ℂ` is
entire and vanishes on the nonempty singleton `{0} ⊆ EuclideanSpace ℝ (Fin 1)` (which has
`volume {0} = 0`), yet does not vanish identically. -/
theorem differentiable_proj_zero_on_singleton_and_ne_zero :
    let F : (Fin 1 → ℂ) → ℂ := fun z ↦ z 0
    Differentiable ℂ F ∧
      ({0} : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 ∧
      (∀ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))), F (ofRealEuclid x) = 0) ∧
      F ≠ 0 := by
  intro F
  have hdiff : Differentiable ℂ F := differentiable_apply 0
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := by
      refine ⟨0, EuclideanSpace.single 0 1, fun h ↦ ?_⟩
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      simp at h0
    exact measure_singleton 0
  have hne : F ≠ 0 := by
    intro h0
    have h1 : F (fun _ ↦ 1) = 0 := congr_fun h0 (fun _ ↦ 1)
    norm_num [F] at h1
  refine ⟨hdiff, singleton_nonempty 0, hvol, ?_, hne⟩
  intro x hx
  rw [mem_singleton_iff.mp hx]
  simp [F]

end Witnesses

end Complex
