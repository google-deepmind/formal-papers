module

public import PaperLib.Probability.Diffusion.FisherWrightSemigroup
public import PaperLib.Probability.StochasticProcess.Modification
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Order.Cadlag

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Continuous-Path Fisher–Wright Diffusion Process on the Unit Interval

This module constructs the canonical path-space probability measure and continuous-path
Fisher–Wright diffusion process on `[0, 1]` (`unitInterval`) with diffusion parameter `D ≥ 0` and
initial distribution `ν₀ : ProbabilityMeasure unitInterval`, building on
`PaperLib.Probability.Diffusion.FisherWrightSemigroup`:

1. **Finite-dimensional Markov laws and Kolmogorov projective path measure**:
   `ProbabilityTheory.fwFinLaw`, `ProbabilityTheory.fwProjectiveFamily`, coordinate-deletion
   consistency (`ProbabilityTheory.map_succAbove_fwFinLaw`,
   `ProbabilityTheory.isProjectiveMeasureFamily_fwProjectiveFamily`), and the projective limit
   `ProbabilityTheory.fwPathLaw` on `ℝ≥0 → unitInterval`.
2. **Multi-time Markov and Feller semigroup expectation formulas**:
   past-cylinder and finite-product one-step expectation identities
   (`ProbabilityTheory.integral_past_mul_fwPathLaw_step`,
   `ProbabilityTheory.integral_prod_mul_fwPathLaw_step`,
   `ProbabilityTheory.integral_prod_fwPathLaw_succ`), plus one-time and two-time formulas.
3. **Fourth-moment increment bound and continuous-path Fisher–Wright process**:
   `ProbabilityTheory.integral_pow_four_sub_fwPathLaw_le`,
   `ProbabilityTheory.isKolmogorovProcess_fwPathLaw`, and the continuous, jointly Borel-measurable
   modification `ProbabilityTheory.fwProcess` with Markov semigroup expectation identities.
4. **Dirac-started moments and diffusion sharpness witnesses**:
   mean conservation (`ProbabilityTheory.integral_fwProcess_diracProba`), exact centered variance
   (`ProbabilityTheory.integral_sq_sub_fwProcess_diracProba_eq_exp`), path constancy at `D = 0`
   (`ProbabilityTheory.ae_fwProcess_zero_diff_eq_const`), and positive variance at `D = 1`.

## Main declarations

* `ProbabilityTheory.fwFinLaw`, `ProbabilityTheory.map_succAbove_fwFinLaw`,
  `ProbabilityTheory.fwProjectiveFamily`, `ProbabilityTheory.fwPathLaw`,
  `ProbabilityTheory.isProjectiveMeasureFamily_fwProjectiveFamily`.
* `ProbabilityTheory.integral_past_mul_fwPathLaw_step`,
  `ProbabilityTheory.integral_prod_mul_fwPathLaw_step`,
  `ProbabilityTheory.integral_fwPathLaw_one_time`, `ProbabilityTheory.integral_fwPathLaw_two_time`.
* `ProbabilityTheory.integral_pow_four_sub_fwPathLaw_le`,
  `ProbabilityTheory.isKolmogorovProcess_fwPathLaw`, `ProbabilityTheory.fwProcess`,
  `ProbabilityTheory.isModification_fwProcess`, `ProbabilityTheory.continuous_fwProcess`,
  `ProbabilityTheory.isCadlag_fwProcess`, `ProbabilityTheory.measurable_fwProcess`,
  `ProbabilityTheory.integral_mul_fwProcess_step`, `ProbabilityTheory.integral_prod_fwProcess_succ`.
* `ProbabilityTheory.integral_fwProcess_diracProba`,
  `ProbabilityTheory.integral_sq_sub_fwProcess_diracProba_eq_exp`,
  `ProbabilityTheory.ae_fwProcess_zero_diff_eq_const`,
  `ProbabilityTheory.integral_sq_sub_fwProcess_half_pos`,
  `ProbabilityTheory.not_ae_fwProcess_half_eq_const`.

## References

* Siva Athreya, Frank den Hollander, Adrian Röllin, *The Moran model with random resampling
  rates*, arXiv:2402.01333 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite-dimensional Markov distributions and projective path measure -/

section ProjectivePathLaw

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℝ} (hf : Continuous f) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma isProbabilityMeasure_map_of_aemeasurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measure_ext_of_integral_continuous {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(X, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  exact Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ h g.toContinuousMap

private lemma measurable_fwKernel_toMeasure {D : ℝ} (hD : 0 ≤ D) (δ : ℝ≥0) :
    Measurable (fun s : unitInterval ↦ (fwKernel hD δ s : Measure unitInterval)) :=
  measurable_subtypeVal.comp
    (by fun_prop : Continuous (fwKernel hD δ)).measurable_probabilityMeasure

private lemma continuous_finSnoc {m : ℕ} :
    Continuous (fun p : (Fin m → unitInterval) × unitInterval ↦
      Fin.snoc (α := fun _ ↦ unitInterval) p.1 p.2) := by
  refine continuous_pi fun i ↦ Fin.lastCases (by simpa only [Fin.snoc_last] using continuous_snd)
    (fun j ↦ ?_) i
  simpa only [Fin.snoc_castSucc] using
    (by fun_prop : Continuous fun p : (Fin m → unitInterval) × unitInterval ↦ p.1 j)

private lemma continuous_finSnoc_right {m : ℕ} (xs : Fin m → unitInterval) :
    Continuous (fun y : unitInterval ↦ Fin.snoc (α := fun _ ↦ unitInterval) xs y) :=
  (continuous_finSnoc.comp (continuous_const.prodMk continuous_id)).congr fun _ ↦ rfl

private def fwSnocProb {D : ℝ} (hD : 0 ≤ D) {m : ℕ} (δ : ℝ≥0)
    (xs : Fin (m + 1) → unitInterval) : ProbabilityMeasure (Fin (m + 2) → unitInterval) :=
  (fwKernel hD δ (xs (Fin.last m))).map (fun y ↦ Fin.snoc (α := fun _ ↦ unitInterval) xs y)

private lemma continuous_integral_fwSnoc {D : ℝ} (hD : 0 ≤ D) {m : ℕ} (δ : ℝ≥0)
    (F : C(Fin (m + 2) → unitInterval, ℝ)) :
    Continuous (fun xs : Fin (m + 1) → unitInterval ↦
      ∫ y, F (Fin.snoc (α := fun _ ↦ unitInterval) xs y)
        ∂(fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval)) := by
  let G : C((Fin (m + 1) → unitInterval) × unitInterval, ℝ) :=
    ⟨fun p ↦ F (Fin.snoc (α := fun _ ↦ unitInterval) p.1 p.2),
      (F.continuous.comp continuous_finSnoc).congr fun _ ↦ rfl⟩
  rw [Metric.continuous_iff]
  intro xs₀ ε hε
  have hμ_cont : Continuous (fun xs : Fin (m + 1) → unitInterval ↦
      ∫ y, G.curry xs₀ y ∂(fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval)) :=
    ((continuous_integral_fwKernel hD (G.curry xs₀)).comp
      (continuous_const.prodMk (continuous_apply (Fin.last m)))).congr fun _ ↦ rfl
  obtain ⟨η₁, hη₁, hb₁⟩ := Metric.continuous_iff.mp G.curry.continuous xs₀ (ε / 2) (half_pos hε)
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.continuous_iff.mp hμ_cont xs₀ (ε / 2) (half_pos hε)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun xs hxs ↦ ?_⟩
  have hd₁ : dist (G.curry xs) (G.curry xs₀) < ε / 2 :=
    hb₁ xs (lt_of_lt_of_le hxs (min_le_left _ _))
  have hd₂ : |∫ y, G.curry xs₀ y ∂(fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval) -
      ∫ y, G.curry xs₀ y ∂(fwKernel hD δ (xs₀ (Fin.last m)) : Measure unitInterval)| < ε / 2 := by
    simpa only [Real.dist_eq] using hb₂ xs (lt_of_lt_of_le hxs (min_le_right _ _))
  have hlip : |∫ y, G.curry xs y ∂(fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval) -
      ∫ y, G.curry xs₀ y ∂(fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval)| ≤
        dist (G.curry xs) (G.curry xs₀) := by
    let ρ : Measure unitInterval := (fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval)
    have hi₁ := integrable_of_continuous_compact (G.curry xs).continuous ρ
    have hi₂ := integrable_of_continuous_compact (G.curry xs₀).continuous ρ
    rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi₁.sub hi₂).norm
      (integrable_const (dist (G.curry xs) (G.curry xs₀))) fun y ↦ ?_).trans_eq ?_)
    · rw [Pi.sub_apply, ← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist y
    · rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  change dist (∫ y, G.curry xs y ∂(fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval))
    (∫ y, G.curry xs₀ y ∂(fwKernel hD δ (xs₀ (Fin.last m)) : Measure unitInterval)) < ε
  rw [Real.dist_eq]
  linarith [abs_sub_le
    (∫ y, G.curry xs y ∂(fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval))
    (∫ y, G.curry xs₀ y ∂(fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval))
    (∫ y, G.curry xs₀ y ∂(fwKernel hD δ (xs₀ (Fin.last m)) : Measure unitInterval))]

private lemma measurable_fwSnoc_toMeasure {D : ℝ} (hD : 0 ≤ D) {m : ℕ} (δ : ℝ≥0) :
    Measurable (fun xs : Fin (m + 1) → unitInterval ↦
      (fwKernel hD δ (xs (Fin.last m)) : Measure unitInterval).map
        (fun y ↦ Fin.snoc (α := fun _ ↦ unitInterval) xs y)) := by
  have hc : Continuous (fwSnocProb hD δ : (Fin (m + 1) → unitInterval) → _) :=
    ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr fun F ↦
      (continuous_integral_fwSnoc hD δ F).congr fun xs ↦
        (integral_map (continuous_finSnoc_right xs).aemeasurable
          F.continuous.aestronglyMeasurable).symm
  exact measurable_subtypeVal.comp hc.measurable_probabilityMeasure

/-- **Finite-dimensional Fisher–Wright Markov chain law** on `Fin m → unitInterval` with diffusion
parameter `D ≥ 0`, initial distribution `ν₀ : ProbabilityMeasure unitInterval`, and time grid
`t : Fin m → ℝ≥0`, constructed inductively along `Fin.snoc` by iterating `fwKernel hD`. -/
def fwFinLaw {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval) :
    (m : ℕ) → (Fin m → ℝ≥0) → Measure (Fin m → unitInterval)
  | 0, _ => Measure.dirac Fin.elim0
  | 1, t =>
      ((ν₀ : Measure unitInterval).bind fun s₀ ↦
        (fwKernel hD (t 0) s₀ : Measure unitInterval)).map (fun y _ ↦ y)
  | m + 2, t =>
      (fwFinLaw hD ν₀ (m + 1) (Fin.init t)).bind fun xs ↦
        (fwKernel hD (t (Fin.last (m + 1)) - t (Fin.castSucc (Fin.last m)))
          (xs (Fin.last m)) : Measure unitInterval).map
            (fun y ↦ Fin.snoc (α := fun _ ↦ unitInterval) xs y)

/-- Zero-coordinate evaluation of `ProbabilityTheory.fwFinLaw`. -/
@[simp]
theorem fwFinLaw_zero {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (t : Fin 0 → ℝ≥0) : fwFinLaw hD ν₀ 0 t = Measure.dirac Fin.elim0 := by rfl

/-- Single-time evaluation of `ProbabilityTheory.fwFinLaw`. -/
theorem fwFinLaw_one {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (t : Fin 1 → ℝ≥0) :
    fwFinLaw hD ν₀ 1 t =
      ((ν₀ : Measure unitInterval).bind fun s₀ ↦
        (fwKernel hD (t 0) s₀ : Measure unitInterval)).map (fun y _ ↦ y) := by rfl

/-- Inductive `(m + 2)`-point transition step of `ProbabilityTheory.fwFinLaw`. -/
theorem fwFinLaw_add_two {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (m : ℕ) (t : Fin (m + 2) → ℝ≥0) :
    fwFinLaw hD ν₀ (m + 2) t =
      (fwFinLaw hD ν₀ (m + 1) (Fin.init t)).bind fun xs ↦
        (fwKernel hD (t (Fin.last (m + 1)) - t (Fin.castSucc (Fin.last m)))
          (xs (Fin.last m)) : Measure unitInterval).map
            (fun y ↦ Fin.snoc (α := fun _ ↦ unitInterval) xs y) := by rfl

/-- Every finite-dimensional marginal `fwFinLaw hD ν₀ m t` is a Borel probability measure. -/
instance instIsProbabilityMeasureFwFinLaw {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), IsProbabilityMeasure (fwFinLaw hD ν₀ m t)
  | 0, _ => by rw [fwFinLaw_zero]; infer_instance
  | 1, t => by
      rw [fwFinLaw_one]
      have : IsProbabilityMeasure ((ν₀ : Measure unitInterval).bind fun s₀ ↦
          (fwKernel hD (t 0) s₀ : Measure unitInterval)) :=
        isProbabilityMeasure_bind (measurable_fwKernel_toMeasure hD (t 0)).aemeasurable
          (.of_forall fun _ ↦ inferInstance)
      exact isProbabilityMeasure_map_of_aemeasurable
        (continuous_pi fun _ ↦ continuous_id).aemeasurable
  | m + 2, t => by
      have := instIsProbabilityMeasureFwFinLaw hD ν₀ (m + 1) (Fin.init t)
      rw [fwFinLaw_add_two]
      exact isProbabilityMeasure_bind (measurable_fwSnoc_toMeasure hD _).aemeasurable
        (.of_forall fun xs ↦
          isProbabilityMeasure_map_of_aemeasurable (continuous_finSnoc_right xs).aemeasurable)

/-- Integral of any continuous function on `Fin 0 → unitInterval` against `fwFinLaw`. -/
theorem integral_fwFinLaw_zero {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (t : Fin 0 → ℝ≥0) (F : C(Fin 0 → unitInterval, ℝ)) :
    ∫ z, F z ∂(fwFinLaw hD ν₀ 0 t) = F Fin.elim0 := by rw [fwFinLaw_zero, integral_dirac]

/-- Integral of any continuous function on `Fin 1 → unitInterval` against `fwFinLaw`. -/
theorem integral_fwFinLaw_one {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (t : Fin 1 → ℝ≥0) (F : C(Fin 1 → unitInterval, ℝ)) :
    ∫ z, F z ∂(fwFinLaw hD ν₀ 1 t) =
      ∫ s₀, fwOp hD (t 0) ⟨fun y ↦ F (fun _ ↦ y), by fun_prop⟩ s₀
        ∂(ν₀ : Measure unitInterval) := by
  have hc : Continuous (fun y : unitInterval ↦ (fun _ : Fin 1 ↦ y)) := by fun_prop
  let μ₁ : Measure unitInterval :=
    (ν₀ : Measure unitInterval).bind fun s₀ ↦ (fwKernel hD (t 0) s₀ : Measure unitInterval)
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_bind (measurable_fwKernel_toMeasure hD (t 0)).aemeasurable
      (.of_forall fun _ ↦ inferInstance)
  rw [fwFinLaw_one, integral_map hc.aemeasurable F.continuous.aestronglyMeasurable]
  simp_rw [fwOp_apply]
  exact Measure.integral_bind (measurable_fwKernel_toMeasure hD (t 0)).aemeasurable
    (integrable_of_continuous_compact (by fun_prop) μ₁)

/-- Iterated conditional expectation formula for `fwFinLaw hD ν₀ (m + 2) t` on any continuous
observable `F : C(Fin (m + 2) → unitInterval, ℝ)`. -/
theorem integral_fwFinLaw_snoc {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (m : ℕ) (t : Fin (m + 2) → ℝ≥0) (F : C(Fin (m + 2) → unitInterval, ℝ)) :
    ∫ z, F z ∂(fwFinLaw hD ν₀ (m + 2) t) =
      ∫ xs, (∫ y, F (Fin.snoc (α := fun _ ↦ unitInterval) xs y) ∂(fwKernel hD
          (t (Fin.last (m + 1)) - t (Fin.castSucc (Fin.last m)))
          (xs (Fin.last m)) : Measure unitInterval))
        ∂(fwFinLaw hD ν₀ (m + 1) (Fin.init t)) := by
  let δ := t (Fin.last (m + 1)) - t (Fin.castSucc (Fin.last m))
  have hint : Integrable F (fwFinLaw hD ν₀ (m + 2) t) :=
    integrable_of_continuous_compact F.continuous _
  rw [fwFinLaw_add_two] at hint ⊢
  rw [Measure.integral_bind (measurable_fwSnoc_toMeasure hD δ).aemeasurable hint]
  exact integral_congr_ae (.of_forall fun xs ↦
    integral_map (continuous_finSnoc_right xs).aemeasurable F.continuous.aestronglyMeasurable)

private lemma integral_fwFinLaw_one_cont {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) (t : Fin 1 → ℝ≥0)
    {f : (Fin 1 → unitInterval) → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂(fwFinLaw hD ν₀ 1 t) =
      ∫ s₀, fwOp hD (t 0) ⟨fun y ↦ f (fun _ ↦ y), by fun_prop⟩ s₀
        ∂(ν₀ : Measure unitInterval) :=
  integral_fwFinLaw_one hD ν₀ t ⟨f, hf⟩

private lemma integral_fwFinLaw_snoc_cont {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) (m : ℕ) (t : Fin (m + 2) → ℝ≥0)
    {f : (Fin (m + 2) → unitInterval) → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂(fwFinLaw hD ν₀ (m + 2) t) =
      ∫ xs, (∫ y, f (Fin.snoc (α := fun _ ↦ unitInterval) xs y) ∂(fwKernel hD
          (t (Fin.last (m + 1)) - t (Fin.castSucc (Fin.last m)))
          (xs (Fin.last m)) : Measure unitInterval))
        ∂(fwFinLaw hD ν₀ (m + 1) (Fin.init t)) :=
  integral_fwFinLaw_snoc hD ν₀ m t ⟨f, hf⟩

private lemma val_succAbove_of_lt {n : ℕ} (p : Fin (n + 1)) (i : Fin n) (h : i.val < p.val) :
    p.succAbove i = i.castSucc := by
  ext; simp only [Fin.succAbove]; split_ifs with hlt; · rfl
  exact absurd (Fin.lt_def.mpr h) hlt

private lemma val_succAbove_of_le {n : ℕ} (p : Fin (n + 1)) (i : Fin n) (h : p.val ≤ i.val) :
    p.succAbove i = i.succ := by
  ext; simp only [Fin.succAbove]; split_ifs with hlt
  · exact absurd (Fin.lt_def.mp hlt) (not_lt_of_ge h)
  · rfl

/-- **Coordinate-deletion consistency** of `fwFinLaw`: deleting any coordinate `p : Fin (m + 1)`
along a monotone time grid `t : Fin (m + 1) → ℝ≥0` yields `fwFinLaw` on `t ∘ p.succAbove`. -/
theorem map_succAbove_fwFinLaw {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval) :
    ∀ (m : ℕ) {t : Fin (m + 1) → ℝ≥0} (_ht : Monotone t) (p : Fin (m + 1)),
      (fwFinLaw hD ν₀ (m + 1) t).map (fun z ↦ z ∘ p.succAbove) =
        fwFinLaw hD ν₀ m (t ∘ p.succAbove)
  | 0, t, _, p => by
      have hc : Continuous (fun z : Fin 1 → unitInterval ↦ z ∘ p.succAbove) :=
        continuous_pi fun i ↦ Fin.elim0 i
      have : IsProbabilityMeasure ((fwFinLaw hD ν₀ 1 t).map (fun z ↦ z ∘ p.succAbove)) :=
        isProbabilityMeasure_map_of_aemeasurable hc.aemeasurable
      refine measure_ext_of_integral_continuous fun F ↦ ?_
      rw [integral_map hc.aemeasurable F.continuous.aestronglyMeasurable, integral_fwFinLaw_zero]
      have hsub (z : Fin 1 → unitInterval) : F (z ∘ p.succAbove) = F Fin.elim0 :=
        congrArg F (Subsingleton.elim _ _)
      simp [hsub, integral_const, Measure.real, measure_univ]
  | 1, t, ht, p => by
      have hc : Continuous (fun z : Fin 2 → unitInterval ↦ z ∘ p.succAbove) :=
        continuous_pi fun i ↦ continuous_apply (p.succAbove i)
      have : IsProbabilityMeasure ((fwFinLaw hD ν₀ 2 t).map (fun z ↦ z ∘ p.succAbove)) :=
        isProbabilityMeasure_map_of_aemeasurable hc.aemeasurable
      refine measure_ext_of_integral_continuous fun F ↦ ?_
      have hFc : Continuous (fun z : Fin 2 → unitInterval ↦ F (z ∘ p.succAbove)) :=
        (F.continuous.comp hc).congr fun _ ↦ rfl
      have hIc : Continuous (fun xs : Fin 1 → unitInterval ↦
          ∫ y, F (Fin.snoc (α := fun _ ↦ unitInterval) xs y ∘ p.succAbove)
            ∂(fwKernel hD (t (Fin.last 1) - t (Fin.castSucc (Fin.last 0)))
              (xs (Fin.last 0)) : Measure unitInterval)) :=
        (continuous_integral_fwSnoc hD _ ⟨fun z ↦ F (z ∘ p.succAbove), hFc⟩).congr fun _ ↦ rfl
      rw [integral_map hc.aemeasurable F.continuous.aestronglyMeasurable,
        integral_fwFinLaw_snoc_cont hD ν₀ 0 t hFc,
        integral_fwFinLaw_one_cont hD ν₀ (Fin.init t) hIc,
        integral_fwFinLaw_one hD ν₀ (t ∘ p.succAbove) F]
      let g : C(unitInterval, ℝ) := ⟨fun y ↦ F (fun _ ↦ y), by fun_prop⟩
      fin_cases p
      · have hsnoc (x₀ y : unitInterval) :
            F ((Fin.snoc (α := fun _ ↦ unitInterval) (fun _ : Fin 1 ↦ x₀) y) ∘
              (0 : Fin 2).succAbove) = g y :=
          congrArg F (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
        have ht0 : (t ∘ (0 : Fin 2).succAbove) 0 = t 0 + (t 1 - t 0) :=
          (add_tsub_cancel_of_le (ht (Fin.zero_le 1))).symm
        refine integral_congr_ae (.of_forall fun s₀ ↦ ?_)
        change fwOp hD (t 0) _ s₀ = fwOp hD ((t ∘ (0 : Fin 2).succAbove) 0) g s₀
        rw [ht0, fwOp_add hD, ContinuousLinearMap.comp_apply]
        refine congrFun (congrArg DFunLike.coe (congrArg (fwOp hD (t 0)) ?_)) s₀
        ext x₀; simp only [ContinuousMap.coe_mk, fwOp_apply]
        exact integral_congr_ae (.of_forall fun y ↦ hsnoc x₀ y)
      · refine integral_congr_ae (.of_forall fun s₀ ↦ ?_)
        congr 2; ext x₀
        simp only [ContinuousMap.coe_mk]
        refine (integral_congr_ae (g := fun _ ↦ F (fun _ ↦ x₀))
          (.of_forall fun y ↦ ?_)).trans ?_
        · exact congrArg F (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
        · rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  | k + 2, t, ht, p => by
      have hc : Continuous (fun z : Fin (k + 3) → unitInterval ↦ z ∘ p.succAbove) :=
        continuous_pi fun i ↦ continuous_apply (p.succAbove i)
      have : IsProbabilityMeasure ((fwFinLaw hD ν₀ (k + 3) t).map (fun z ↦ z ∘ p.succAbove)) :=
        isProbabilityMeasure_map_of_aemeasurable hc.aemeasurable
      refine measure_ext_of_integral_continuous fun F ↦ ?_
      rw [integral_map hc.aemeasurable F.continuous.aestronglyMeasurable]
      refine Fin.lastCases ?_ (fun p₁ ↦ ?_) p
      · have hFc : Continuous (fun z : Fin (k + 3) → unitInterval ↦
            F (z ∘ (Fin.last (k + 2)).succAbove)) := by fun_prop
        rw [integral_fwFinLaw_snoc_cont hD ν₀ (k + 1) t hFc]
        have hcomp (xs : Fin (k + 2) → unitInterval) (y : unitInterval) :
            (Fin.snoc (α := fun _ ↦ unitInterval) xs y) ∘ (Fin.last (k + 2)).succAbove = xs := by
          ext i; simp [Fin.succAbove_last]
        have ht_eq : t ∘ (Fin.last (k + 2)).succAbove = Fin.init t := by
          ext i; simp [Fin.succAbove_last, Fin.init_def]
        rw [ht_eq]
        refine integral_congr_ae (.of_forall fun xs ↦ ?_)
        simp_rw [show ∀ y, F ((Fin.snoc (α := fun _ ↦ unitInterval) xs y) ∘
          (Fin.last (k + 2)).succAbove) = F xs from fun y ↦ congrArg F (hcomp xs y),
          integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      · refine Fin.lastCases ?_ (fun q ↦ ?_) p₁
        · let p₀ : Fin (k + 3) := (Fin.last (k + 1)).castSucc
          have hp_last : p₀.succAbove (Fin.last (k + 1)) = Fin.last (k + 2) :=
            val_succAbove_of_le _ _ (by simp [p₀])
          have hp_cast (j : Fin (k + 1)) : p₀.succAbove j.castSucc = j.castSucc.castSucc :=
            val_succAbove_of_lt _ _ (by simp [p₀]; omega)
          have hcomp (xs : Fin (k + 1) → unitInterval) (y z : unitInterval) :
              (Fin.snoc (α := fun _ ↦ unitInterval)
                (Fin.snoc (α := fun _ ↦ unitInterval) xs y) z) ∘ p₀.succAbove =
              Fin.snoc (α := fun _ ↦ unitInterval) xs z := by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hp_last, hp_cast]
          have ht_init : Fin.init (t ∘ p₀.succAbove) = Fin.init (Fin.init t) := by
            ext j; simp [Fin.init_def, hp_cast j]
          have hFc : Continuous (fun z : Fin (k + 3) → unitInterval ↦ F (z ∘ p₀.succAbove)) := by
            fun_prop
          have hIc : Continuous (fun xs : Fin (k + 2) → unitInterval ↦
              ∫ y, F (Fin.snoc (α := fun _ ↦ unitInterval) xs y ∘ p₀.succAbove)
                ∂(fwKernel hD (t (Fin.last (k + 2)) - t (Fin.castSucc (Fin.last (k + 1))))
                  (xs (Fin.last (k + 1))) : Measure unitInterval)) :=
            (continuous_integral_fwSnoc hD _ ⟨fun z ↦ F (z ∘ p₀.succAbove), hFc⟩).congr
              fun _ ↦ rfl
          rw [integral_fwFinLaw_snoc_cont hD ν₀ (k + 1) t hFc,
            integral_fwFinLaw_snoc_cont hD ν₀ k (Fin.init t) hIc,
            integral_fwFinLaw_snoc hD ν₀ k (t ∘ p₀.succAbove) F, ht_init]
          refine integral_congr_ae (.of_forall fun xs ↦ ?_)
          let Gxs : C(unitInterval, ℝ) :=
            ⟨fun z ↦ F (Fin.snoc (α := fun _ ↦ unitInterval) xs z),
              (F.continuous.comp (continuous_finSnoc_right xs)).congr fun _ ↦ rfl⟩
          have hstep (y : unitInterval) :
              (∫ z, F ((Fin.snoc (α := fun _ ↦ unitInterval)
                  (Fin.snoc (α := fun _ ↦ unitInterval) xs y) z) ∘ p₀.succAbove)
                ∂(fwKernel hD (t (Fin.last (k + 2)) - t (Fin.castSucc (Fin.last (k + 1))))
                  (Fin.snoc (α := fun _ ↦ unitInterval) xs y (Fin.last (k + 1))) :
                    Measure unitInterval)) =
                ∫ z, Gxs z ∂(fwKernel hD
                  (t (Fin.last (k + 2)) - t (Fin.castSucc (Fin.last (k + 1)))) y :
                    Measure unitInterval) := by
            simp only [Fin.snoc_last]
            exact integral_congr_ae (.of_forall fun z ↦ congrArg F (hcomp xs y z))
          simp_rw [hstep]
          have hle₁ : t ((Fin.last k).castSucc.castSucc) ≤ t (Fin.castSucc (Fin.last (k + 1))) :=
            ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
          have hle₂ : t (Fin.castSucc (Fin.last (k + 1))) ≤ t (Fin.last (k + 2)) :=
            ht (Fin.le_last _)
          have hδ : ((Fin.init t) (Fin.last (k + 1)) - (Fin.init t) (Fin.castSucc (Fin.last k))) +
              (t (Fin.last (k + 2)) - t (Fin.castSucc (Fin.last (k + 1)))) =
                (t ∘ p₀.succAbove) (Fin.last (k + 1)) -
                  (t ∘ p₀.succAbove) (Fin.castSucc (Fin.last k)) := by
            simp only [Fin.init_def, Function.comp_apply, hp_last, hp_cast (Fin.last k)]
            exact (add_comm _ _).trans (tsub_add_tsub_cancel hle₂ hle₁)
          rw [← integral_fwKernel_add hD _ _ (xs (Fin.last k)) Gxs, hδ]; rfl
        · let p₀ : Fin (k + 3) := q.castSucc.castSucc
          have hsucc_cast (j : Fin (k + 1)) :
              p₀.succAbove j.castSucc = (q.castSucc.succAbove j).castSucc := by
            by_cases hj : j.val < q.val
            · rw [val_succAbove_of_lt _ _ (by simpa [p₀] using hj),
                val_succAbove_of_lt _ _ (by simpa using hj)]
            · rw [val_succAbove_of_le _ _ (by simp [p₀]; omega),
                val_succAbove_of_le _ _ (by simp; omega)]
              ext; rfl
          have hsucc_last : p₀.succAbove (Fin.last (k + 1)) = Fin.last (k + 2) :=
            val_succAbove_of_le _ _ (by simp [p₀])
          have hprev_idx : q.castSucc.succAbove (Fin.last k) = Fin.last (k + 1) :=
            val_succAbove_of_le _ _ (by simp; omega)
          have hcomp (xs : Fin (k + 2) → unitInterval) (y : unitInterval) :
              (Fin.snoc (α := fun _ ↦ unitInterval) xs y) ∘ p₀.succAbove =
              Fin.snoc (α := fun _ ↦ unitInterval) (xs ∘ q.castSucc.succAbove) y := by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hsucc_last, hsucc_cast]
          have ht_init : Fin.init (t ∘ p₀.succAbove) = (Fin.init t) ∘ q.castSucc.succAbove := by
            ext j; simp [Fin.init_def, hsucc_cast j]
          have ht_diff : (t ∘ p₀.succAbove) (Fin.last (k + 1)) -
              (t ∘ p₀.succAbove) (Fin.castSucc (Fin.last k)) =
                t (Fin.last (k + 2)) - t (Fin.castSucc (Fin.last (k + 1))) := by
            simp [hsucc_last, hsucc_cast (Fin.last k), hprev_idx]
          have ht_mono_init : Monotone (Fin.init t) := fun _ _ hij ↦
            ht (Fin.castSucc_le_castSucc_iff.mpr hij)
          have ih := map_succAbove_fwFinLaw hD ν₀ (k + 1) ht_mono_init q.castSucc
          have hFc : Continuous (fun z : Fin (k + 3) → unitInterval ↦ F (z ∘ p₀.succAbove)) := by
            fun_prop
          rw [integral_fwFinLaw_snoc_cont hD ν₀ (k + 1) t hFc,
            integral_fwFinLaw_snoc hD ν₀ k (t ∘ p₀.succAbove) F, ht_init, ht_diff, ← ih]
          have hc_sub : Continuous (fun xs : Fin (k + 2) → unitInterval ↦
              xs ∘ q.castSucc.succAbove) :=
            continuous_pi fun j ↦ continuous_apply (q.castSucc.succAbove j)
          let H : C(Fin (k + 1) → unitInterval, ℝ) :=
            ⟨fun ys ↦ ∫ y, F (Fin.snoc (α := fun _ ↦ unitInterval) ys y)
              ∂(fwKernel hD (t (Fin.last (k + 2)) - t (Fin.castSucc (Fin.last (k + 1))))
                (ys (Fin.last k)) : Measure unitInterval),
              continuous_integral_fwSnoc hD _ F⟩
          have hRHS : (∫ ys, (∫ y, F (Fin.snoc (α := fun _ ↦ unitInterval) ys y) ∂(fwKernel hD
                (t (Fin.last (k + 2)) - t (Fin.castSucc (Fin.last (k + 1))))
                (ys (Fin.last k)) : Measure unitInterval))
              ∂((fwFinLaw hD ν₀ (k + 2) (Fin.init t)).map (fun z ↦ z ∘ q.castSucc.succAbove))) =
              ∫ xs, H (xs ∘ q.castSucc.succAbove) ∂(fwFinLaw hD ν₀ (k + 2) (Fin.init t)) :=
            integral_map hc_sub.aemeasurable H.continuous.aestronglyMeasurable
          rw [hRHS]
          refine integral_congr_ae (.of_forall fun xs ↦ ?_)
          dsimp only [H, ContinuousMap.coe_mk]
          simp only [Function.comp_apply, hprev_idx]
          exact integral_congr_ae (.of_forall fun y ↦ congrArg F (hcomp xs y))

/-- **Fisher–Wright projective family of finite-dimensional laws** indexed by `J : Finset ℝ≥0`,
obtained by transporting `fwFinLaw` along the canonical order isomorphism `Fin J.card ≃o J`. -/
def fwProjectiveFamily {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (J : Finset ℝ≥0) : Measure (∀ _ : J, unitInterval) :=
  (fwFinLaw hD ν₀ J.card (J.orderEmbOfFin rfl)).map
    (MeasurableEquiv.piCongrLeft (fun _ : J ↦ unitInterval) (J.orderIsoOfFin rfl).toEquiv)

/-- Definitional expansion of `ProbabilityTheory.fwProjectiveFamily`. -/
theorem fwProjectiveFamily_def {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (J : Finset ℝ≥0) :
    fwProjectiveFamily hD ν₀ J =
      (fwFinLaw hD ν₀ J.card (J.orderEmbOfFin rfl)).map
        (MeasurableEquiv.piCongrLeft (fun _ : J ↦ unitInterval) (J.orderIsoOfFin rfl).toEquiv) := by
  rfl

/-- Every finite-dimensional marginal `fwProjectiveFamily hD ν₀ J` is a probability measure. -/
instance instIsProbabilityMeasureFwProjectiveFamily {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) (J : Finset ℝ≥0) :
    IsProbabilityMeasure (fwProjectiveFamily hD ν₀ J) := by
  rw [fwProjectiveFamily_def]
  exact isProbabilityMeasure_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable

private lemma fwProjectiveFamily_eq_of_card {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) (J : Finset ℝ≥0) {n : ℕ} (hn : J.card = n) :
    fwProjectiveFamily hD ν₀ J =
      (fwFinLaw hD ν₀ n (J.orderEmbOfFin hn)).map
        (MeasurableEquiv.piCongrLeft (fun _ : J ↦ unitInterval) (J.orderIsoOfFin hn).toEquiv) := by
  subst hn; rfl

private lemma piCongrLeft_orderIso_apply {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) (z : α → unitInterval) (i : α) :
    MeasurableEquiv.piCongrLeft (fun _ : β ↦ unitInterval) e.toEquiv z (e i) = z i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : β ↦ unitInterval) e.toEquiv z i

private lemma continuous_piCongrLeft_orderIso {J : Finset ℝ≥0} {n : ℕ} (e : Fin n ≃o J) :
    Continuous (MeasurableEquiv.piCongrLeft (fun _ : J ↦ unitInterval) e.toEquiv) :=
  continuous_pi fun r ↦ by
    rw [← e.apply_symm_apply r]
    exact (continuous_apply (e.symm r)).congr fun z ↦
      (piCongrLeft_orderIso_apply e z (e.symm r)).symm

private lemma fwProjectiveFamily_insert {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) {K : Finset ℝ≥0} {a : ℝ≥0} (ha : a ∉ K) :
    fwProjectiveFamily hD ν₀ K =
      (fwProjectiveFamily hD ν₀ (insert a K)).map
        (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval) (Finset.subset_insert a K)) := by
  have hcard : (insert a K).card = K.card + 1 := Finset.card_insert_of_notMem ha
  let eS : Fin (K.card + 1) ≃o ↥(insert a K) := (insert a K).orderIsoOfFin hcard
  let eK : Fin K.card ≃o K := K.orderIsoOfFin rfl
  let p : Fin (K.card + 1) := eS.symm ⟨a, Finset.mem_insert_self a K⟩
  have hmem (i : Fin K.card) : (eS (p.succAbove i) : ℝ≥0) ∈ K := by
    rcases Finset.mem_insert.mp (eS (p.succAbove i)).property with heq | hK
    · exfalso
      have : eS (p.succAbove i) = ⟨a, Finset.mem_insert_self a K⟩ := Subtype.ext heq
      exact Fin.succAbove_ne p i (eS.symm_apply_eq.mpr this.symm).symm
    · exact hK
  have hemb_eq : (fun i : Fin K.card ↦ (eS (p.succAbove i) : ℝ≥0)) = K.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl hmem (eS.strictMono.comp (Fin.strictMono_succAbove p))
  rw [fwProjectiveFamily_eq_of_card hD ν₀ (insert a K) hcard, fwProjectiveFamily_def,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 ↦ unitInterval) _)
      (MeasurableEquiv.measurable _)]
  have hmap_comm :
      (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval) (Finset.subset_insert a K) ∘
        MeasurableEquiv.piCongrLeft (fun _ : ↥(insert a K) ↦ unitInterval) eS.toEquiv) =
      (MeasurableEquiv.piCongrLeft (fun _ : K ↦ unitInterval) eK.toEquiv ∘
        fun z : Fin (K.card + 1) → unitInterval ↦ z ∘ p.succAbove) := by
    refine funext fun z ↦ funext fun j ↦ ?_
    obtain ⟨i, rfl⟩ := eK.surjective j
    rw [Function.comp_apply, Function.comp_apply, piCongrLeft_orderIso_apply eK _ i]
    dsimp only [Finset.restrict₂_def]
    have hsub : (⟨(eK i : ℝ≥0), Finset.subset_insert a K (eK i).property⟩ : ↥(insert a K)) =
        eS (p.succAbove i) := Subtype.ext (congrFun hemb_eq i).symm
    rw [hsub]
    exact piCongrLeft_orderIso_apply eS z (p.succAbove i)
  have ht_eq : ((insert a K).orderEmbOfFin hcard) ∘ p.succAbove = K.orderEmbOfFin rfl := hemb_eq
  have hm_succ : Measurable (fun z : Fin (K.card + 1) → unitInterval ↦ z ∘ p.succAbove) :=
    (continuous_pi fun j ↦ continuous_apply (p.succAbove j)).measurable
  rw [hmap_comm, ← Measure.map_map (MeasurableEquiv.measurable _) hm_succ,
    map_succAbove_fwFinLaw hD ν₀ K.card ((insert a K).orderEmbOfFin hcard).monotone p, ht_eq]

/-- `fwProjectiveFamily hD ν₀` forms a Kolmogorov projective measure family on `ℝ≥0`. -/
theorem isProjectiveMeasureFamily_fwProjectiveFamily {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ unitInterval) (fwProjectiveFamily hD ν₀) := by
  have haux : ∀ (n : ℕ) (S J : Finset ℝ≥0) (hJS : J ⊆ S), (S \ J).card = n →
      fwProjectiveFamily hD ν₀ J =
        (fwProjectiveFamily hD ν₀ S).map
          (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval) hJS) := by
    intro n
    induction n with
    | zero =>
      intro S J hJS hcard
      have hSJ : S = J := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp hcard)) hJS
      subst hSJ
      have hid : Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval)
          (Finset.Subset.refl S) = id := by
        ext x i; rfl
      rw [hid, Measure.map_id]
    | succ n ih =>
      intro S J hJS hcard
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (S \ J).card)
      obtain ⟨haS, haJ⟩ := Finset.mem_sdiff.mp ha
      set K := S.erase a
      have hJK : J ⊆ K := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxa ↦ haJ (hxa ▸ hx), hJS hx⟩
      have hKS : K ⊆ S := Finset.erase_subset a S
      have haK : a ∉ K := Finset.notMem_erase a S
      have hins : insert a K = S := Finset.insert_erase haS
      have hcardK : (K \ J).card = n := by
        have hsdiff : S \ J = insert a (K \ J) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, K, Finset.mem_erase]
          by_cases hxa : x = a <;> simp_all
        have haKJ : a ∉ K \ J := fun h ↦ haK (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.card_insert_of_notMem haKJ] at hcard
        omega
      rw [ih K J hJK hcardK]
      have hstep : fwProjectiveFamily hD ν₀ K =
          (fwProjectiveFamily hD ν₀ S).map
            (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval) hKS) := by
        clear_value K; subst hins; exact fwProjectiveFamily_insert hD ν₀ haK
      rw [hstep, Measure.map_map
        (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 ↦ unitInterval) hJK)
        (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 ↦ unitInterval) hKS)]
      rfl
  exact fun S J hJS ↦ haux (S \ J).card S J hJS rfl

/-- **Canonical Fisher–Wright path-space probability measure** on `ℝ≥0 → unitInterval` with
diffusion parameter `D ≥ 0` and initial law `ν₀ : ProbabilityMeasure unitInterval`, constructed via
Kolmogorov's projective extension theorem. -/
def fwPathLaw {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval) :
    Measure (ℝ≥0 → unitInterval) :=
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℝ≥0 ↦ unitInterval)
    (fwProjectiveFamily hD ν₀) (isProjectiveMeasureFamily_fwProjectiveFamily hD ν₀)

/-- Definitional expansion of `ProbabilityTheory.fwPathLaw`. -/
theorem fwPathLaw_def {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval) :
    fwPathLaw hD ν₀ =
      MeasureTheory.projectiveLimitExtension (α := fun _ : ℝ≥0 ↦ unitInterval)
        (fwProjectiveFamily hD ν₀) (isProjectiveMeasureFamily_fwProjectiveFamily hD ν₀) := by rfl

/-- `fwPathLaw hD ν₀` is a probability measure on `ℝ≥0 → unitInterval`. -/
instance instIsProbabilityMeasureFwPathLaw {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) :
    IsProbabilityMeasure (fwPathLaw hD ν₀) := by
  rw [fwPathLaw_def]
  exact MeasureTheory.instIsProbabilityMeasureProjectiveLimit
    (α := fun _ : ℝ≥0 ↦ unitInterval) (fwProjectiveFamily hD ν₀)
    (isProjectiveMeasureFamily_fwProjectiveFamily hD ν₀)

/-- `fwPathLaw hD ν₀` is the Kolmogorov projective limit of `fwProjectiveFamily hD ν₀`. -/
theorem isProjectiveLimit_fwPathLaw {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) :
    IsProjectiveLimit (α := fun _ : ℝ≥0 ↦ unitInterval)
      (fwPathLaw hD ν₀) (fwProjectiveFamily hD ν₀) :=
  MeasureTheory.isProjectiveLimit_projectiveLimit_extension (α := fun _ : ℝ≥0 ↦ unitInterval)
    (fwProjectiveFamily hD ν₀) (isProjectiveMeasureFamily_fwProjectiveFamily hD ν₀)

/-- Pushing `fwPathLaw hD ν₀` forward along `J.restrict` recovers `fwProjectiveFamily hD ν₀ J`. -/
@[simp]
theorem map_restrict_fwPathLaw {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (J : Finset ℝ≥0) :
    (fwPathLaw hD ν₀).map (Finset.restrict (π := fun _ : ℝ≥0 ↦ unitInterval) J) =
      fwProjectiveFamily hD ν₀ J :=
  MeasureTheory.map_restrict_projectiveLimit (α := fun _ : ℝ≥0 ↦ unitInterval)
    (fwProjectiveFamily hD ν₀) (isProjectiveMeasureFamily_fwProjectiveFamily hD ν₀) J

end ProjectivePathLaw

/-! ### 2. Multi-time Markov and Feller semigroup expectation formulas -/

section MultiTimeExpectations

/-- **General past-cylinder Markov step** under `fwPathLaw`: for any finite past index set
`S : Finset ℝ≥0` bounded above by `s`, any continuous past observable
`H : C(∀ _ : S, unitInterval, ℝ)`, any step `u : ℝ≥0`, and any `g : C(unitInterval, ℝ)`,
`E[H(ω|_S) g(ω(s + u))] = E[H(ω|_S) (T_{D, u} g)(ω(s))]`. -/
theorem integral_past_mul_fwPathLaw_step {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) {S : Finset ℝ≥0} {s : ℝ≥0} (hS : ∀ r ∈ S, r ≤ s)
    (u : ℝ≥0) (H : C(∀ _ : S, unitInterval, ℝ)) (g : C(unitInterval, ℝ)) :
    ∫ ω, H (S.restrict ω) * g (ω (s + u)) ∂(fwPathLaw hD ν₀) =
      ∫ ω, H (S.restrict ω) * fwOp hD u g (ω s) ∂(fwPathLaw hD ν₀) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu
    let S' : Finset ℝ≥0 := insert s S
    have hsS' : s ∈ S' := Finset.mem_insert_self s S
    have hS'_le : ∀ r ∈ S', r ≤ s := fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact le_rfl
      · exact hS r hrS
    have hS'_max : S'.max' ⟨s, hsS'⟩ = s :=
      le_antisymm (Finset.max'_le S' ⟨s, hsS'⟩ s hS'_le) (Finset.le_max' S' s hsS')
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨s, hsS'⟩).ne'
    let J : Finset ℝ≥0 := insert (s + u) S'
    have hsu_gt : ∀ r ∈ S', r < s + u := fun r hr ↦
      lt_of_le_of_lt (hS'_le r hr) (lt_add_of_pos_right s hu_pos)
    have hsu_notMem : s + u ∉ S' := fun h ↦ (hsu_gt (s + u) h).false
    have hJ_card : J.card = k + 2 := (Finset.card_insert_of_notMem hsu_notMem).trans (by omega)
    have hsuJ : s + u ∈ J := Finset.mem_insert_self (s + u) S'
    have hJ_max : J.max' ⟨s + u, hsuJ⟩ = s + u := by
      refine le_antisymm (Finset.max'_le J ⟨s + u, hsuJ⟩ (s + u) fun r hr ↦ ?_)
        (Finset.le_max' J (s + u) hsuJ)
      rcases Finset.mem_insert.mp hr with rfl | hrS'
      · exact le_rfl
      · exact (hsu_gt r hrS').le
    have hlastJ : J.orderEmbOfFin hJ_card (Fin.last (k + 1)) = s + u := by
      rw [← hJ_max]; convert Finset.orderEmbOfFin_last hJ_card (Nat.succ_pos (k + 1)); simp
    have hinit_mem (i : Fin (k + 1)) : Fin.init (J.orderEmbOfFin hJ_card) i ∈ S' := by
      have hlt : J.orderEmbOfFin hJ_card i.castSucc < s + u :=
        hlastJ ▸ (J.orderEmbOfFin hJ_card).strictMono i.castSucc_lt_last
      rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem J hJ_card i.castSucc) with heq | hmem
      · exact absurd heq hlt.ne
      · exact hmem
    have hinitJ : Fin.init (J.orderEmbOfFin hJ_card) = S'.orderEmbOfFin hk :=
      Finset.orderEmbOfFin_unique hk hinit_mem fun _ _ hij ↦
        (J.orderEmbOfFin hJ_card).strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hlastS' : S'.orderEmbOfFin hk (Fin.last k) = s := by
      rw [← hS'_max]; convert Finset.orderEmbOfFin_last hk (Nat.succ_pos k); simp
    have hprevJ : J.orderEmbOfFin hJ_card (Fin.castSucc (Fin.last k)) = s :=
      (congrFun hinitJ (Fin.last k)).trans hlastS'
    let eS' : Fin (k + 1) ≃o S' := S'.orderIsoOfFin hk
    let eJ : Fin (k + 2) ≃o J := J.orderIsoOfFin hJ_card
    have hc_resS : Continuous (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval)
        (Finset.subset_insert s S)) :=
      continuous_pi fun r ↦ continuous_apply (⟨r.val, Finset.subset_insert s S r.property⟩ : S')
    have hc_resJ : Continuous (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval)
        (Finset.subset_insert (s + u) S')) :=
      continuous_pi fun r ↦
        continuous_apply (⟨r.val, Finset.subset_insert (s + u) S' r.property⟩ : J)
    let H' : C(∀ _ : S', unitInterval, ℝ) :=
      ⟨fun x ↦ H (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval)
        (Finset.subset_insert s S) x), (H.continuous.comp hc_resS).congr fun _ ↦ rfl⟩
    let Φ₁ : C(∀ _ : J, unitInterval, ℝ) :=
      ⟨fun x ↦ H' (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval)
          (Finset.subset_insert (s + u) S') x) * g (x ⟨s + u, hsuJ⟩),
        ((H'.continuous.comp hc_resJ).congr fun _ ↦ rfl).mul (by fun_prop)⟩
    let Φ₂ : C(∀ _ : S', unitInterval, ℝ) :=
      ⟨fun x ↦ H' x * fwOp hD u g (x ⟨s, hsS'⟩), H'.continuous.mul (by fun_prop)⟩
    have hLHS : ∫ ω, H (S.restrict ω) * g (ω (s + u)) ∂(fwPathLaw hD ν₀) =
        ∫ x, Φ₁ x ∂(fwProjectiveFamily hD ν₀ J) := by
      rw [← map_restrict_fwPathLaw hD ν₀ J,
        integral_map (Finset.measurable_restrict J).aemeasurable Φ₁.continuous.aestronglyMeasurable]
      rfl
    have hRHS : ∫ ω, H (S.restrict ω) * fwOp hD u g (ω s) ∂(fwPathLaw hD ν₀) =
        ∫ x, Φ₂ x ∂(fwProjectiveFamily hD ν₀ S') := by
      rw [← map_restrict_fwPathLaw hD ν₀ S',
        integral_map (Finset.measurable_restrict S').aemeasurable
          Φ₂.continuous.aestronglyMeasurable]
      rfl
    rw [hLHS, hRHS, fwProjectiveFamily_eq_of_card hD ν₀ J hJ_card,
      fwProjectiveFamily_eq_of_card hD ν₀ S' hk]
    let eqJ := MeasurableEquiv.piCongrLeft (fun _ : J ↦ unitInterval) eJ.toEquiv
    let eqS' := MeasurableEquiv.piCongrLeft (fun _ : S' ↦ unitInterval) eS'.toEquiv
    have hcJ := continuous_piCongrLeft_orderIso eJ
    have hcS' := continuous_piCongrLeft_orderIso eS'
    have hcΦ₁ : Continuous (fun z ↦ Φ₁ (eqJ z)) := by
      have h := Φ₁.continuous.comp hcJ; rwa [Function.comp_def] at h
    rw [integral_map hcJ.aemeasurable Φ₁.continuous.aestronglyMeasurable,
      integral_map hcS'.aemeasurable Φ₂.continuous.aestronglyMeasurable,
      integral_fwFinLaw_snoc_cont hD ν₀ k (J.orderEmbOfFin hJ_card) hcΦ₁,
      hinitJ, hlastJ, hprevJ, add_tsub_cancel_left]
    refine integral_congr_ae (.of_forall fun xs ↦ ?_)
    have hrestr (y : unitInterval) :
        Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ unitInterval) (Finset.subset_insert (s + u) S')
          (eqJ (Fin.snoc (α := fun _ ↦ unitInterval) xs y)) = eqS' xs := by
      refine funext fun r ↦ ?_
      obtain ⟨i, rfl⟩ := eS'.surjective r
      dsimp only [eqJ, eqS', Finset.restrict₂_def]
      rw [piCongrLeft_orderIso_apply eS' xs i]
      have hsub : (⟨(eS' i : ℝ≥0), Finset.subset_insert (s + u) S' (eS' i).property⟩ : J) =
          eJ i.castSucc := Subtype.ext (congrFun hinitJ i).symm
      rw [hsub, piCongrLeft_orderIso_apply eJ _ i.castSucc, Fin.snoc_castSucc]
    have hsu_eval (y : unitInterval) :
        eqJ (Fin.snoc (α := fun _ ↦ unitInterval) xs y) ⟨s + u, hsuJ⟩ = y := by
      have hsub : (⟨s + u, hsuJ⟩ : J) = eJ (Fin.last (k + 1)) := Subtype.ext hlastJ.symm
      dsimp only [eqJ]
      rw [hsub, piCongrLeft_orderIso_apply eJ _ _, Fin.snoc_last]
    have hs_eval : eqS' xs ⟨s, hsS'⟩ = xs (Fin.last k) := by
      have hsub : (⟨s, hsS'⟩ : S') = eS' (Fin.last k) := Subtype.ext hlastS'.symm
      dsimp only [eqS']
      rw [hsub, piCongrLeft_orderIso_apply eS' xs (Fin.last k)]
    have hΨ₁ (y : unitInterval) :
        Φ₁ (eqJ (Fin.snoc (α := fun _ ↦ unitInterval) xs y)) = H' (eqS' xs) * g y := by
      dsimp only [Φ₁, ContinuousMap.coe_mk]
      rw [hrestr y, hsu_eval y]
    simp_rw [hΨ₁, integral_const_mul]
    dsimp only [Φ₂, ContinuousMap.coe_mk]
    change H' (eqS' xs) * _ = H' (eqS' xs) * fwOp hD u g (eqS' xs ⟨s, hsS'⟩)
    rw [← fwOp_apply, hs_eval]

/-- **Product-observable Markov step** under `fwPathLaw`: for any `r : Fin m → ℝ≥0` satisfying
`∀ i, r i ≤ s`, continuous observables `f : Fin m → C(unitInterval, ℝ)` and
`g : C(unitInterval, ℝ)`, and step `u : ℝ≥0`,
`E[(∏ i, f_i(ω(r_i))) g(ω(s + u))] = E[(∏ i, f_i(ω(r_i))) (T_{D, u} g)(ω(s))]`. -/
theorem integral_prod_mul_fwPathLaw_step {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) {m : ℕ} {r : Fin m → ℝ≥0} {s : ℝ≥0}
    (hr : ∀ i, r i ≤ s) (u : ℝ≥0) (f : Fin m → C(unitInterval, ℝ)) (g : C(unitInterval, ℝ)) :
    ∫ ω, (∏ i, f i (ω (r i))) * g (ω (s + u)) ∂(fwPathLaw hD ν₀) =
      ∫ ω, (∏ i, f i (ω (r i))) * fwOp hD u g (ω s) ∂(fwPathLaw hD ν₀) := by
  let S : Finset ℝ≥0 := Finset.univ.image r
  have hS : ∀ x ∈ S, x ≤ s := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hr i
  let H : C(∀ _ : S, unitInterval, ℝ) :=
    ⟨fun x ↦ ∏ i, f i (x ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩), by fun_prop⟩
  exact integral_past_mul_fwPathLaw_step hD ν₀ hS u H g

/-- Recursive `(m + 2)`-time product expectation identity under `fwPathLaw` along any monotone time
grid `t : Fin (m + 2) → ℝ≥0`. -/
theorem integral_prod_fwPathLaw_succ {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    {m : ℕ} {t : Fin (m + 2) → ℝ≥0} (ht : Monotone t) (h : Fin (m + 2) → C(unitInterval, ℝ)) :
    ∫ ω, (∏ i : Fin (m + 2), h i (ω (t i))) ∂(fwPathLaw hD ν₀) =
      ∫ ω, (∏ i : Fin (m + 1), h i.castSucc (ω (t i.castSucc))) *
        fwOp hD (t (Fin.last (m + 1)) - t (Fin.castSucc (Fin.last m))) (h (Fin.last (m + 1)))
          (ω (t (Fin.castSucc (Fin.last m)))) ∂(fwPathLaw hD ν₀) := by
  let s := t (Fin.castSucc (Fin.last m))
  let u := t (Fin.last (m + 1)) - s
  have hlast : t (Fin.last (m + 1)) = s + u :=
    (add_tsub_cancel_of_le (ht (Fin.le_last _))).symm
  have hr : ∀ i : Fin (m + 1), t i.castSucc ≤ s := fun i ↦
    ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
  have hprod (ω : ℝ≥0 → unitInterval) :
      (∏ i : Fin (m + 2), h i (ω (t i))) =
        (∏ i : Fin (m + 1), h i.castSucc (ω (t i.castSucc))) *
          h (Fin.last (m + 1)) (ω (s + u)) := by
    rw [Fin.prod_univ_castSucc, hlast]
  simp_rw [hprod]
  exact integral_prod_mul_fwPathLaw_step hD ν₀ hr u (fun i ↦ h i.castSucc) (h (Fin.last (m + 1)))

/-- **One-time semigroup expectation formula** under `fwPathLaw`:
`∫ ω, f (ω t) ∂(fwPathLaw hD ν₀) = ∫ s, fwOp hD t f s ∂ν₀`. -/
theorem integral_fwPathLaw_one_time {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (t : ℝ≥0) (f : C(unitInterval, ℝ)) :
    ∫ ω, f (ω t) ∂(fwPathLaw hD ν₀) = ∫ s, fwOp hD t f s ∂(ν₀ : Measure unitInterval) := by
  let J : Finset ℝ≥0 := {t}
  let Φ : C(∀ _ : J, unitInterval, ℝ) :=
    ⟨fun x ↦ f (x ⟨t, Finset.mem_singleton_self t⟩), by fun_prop⟩
  have h1 : ∫ ω, f (ω t) ∂(fwPathLaw hD ν₀) = ∫ x, Φ x ∂(fwProjectiveFamily hD ν₀ J) := by
    rw [← map_restrict_fwPathLaw hD ν₀ J,
      integral_map (Finset.measurable_restrict J).aemeasurable Φ.continuous.aestronglyMeasurable]
    rfl
  rw [h1, fwProjectiveFamily_eq_of_card hD ν₀ J (Finset.card_singleton t)]
  let eJ := J.orderIsoOfFin (Finset.card_singleton t)
  let eqJ := MeasurableEquiv.piCongrLeft (fun _ : J ↦ unitInterval) eJ.toEquiv
  have hcJ := continuous_piCongrLeft_orderIso eJ
  have hcΦ : Continuous (fun z ↦ Φ (eqJ z)) := by
    have h := Φ.continuous.comp hcJ; rwa [Function.comp_def] at h
  rw [integral_map hcJ.aemeasurable Φ.continuous.aestronglyMeasurable,
    integral_fwFinLaw_one_cont hD ν₀ (J.orderEmbOfFin (Finset.card_singleton t)) hcΦ,
    Finset.orderEmbOfFin_singleton t 0]
  refine integral_congr_ae (.of_forall fun s₀ ↦ ?_)
  congr 2; ext y
  have hsub : (⟨t, Finset.mem_singleton_self t⟩ : J) = eJ 0 :=
    Subtype.ext (Finset.orderEmbOfFin_singleton t 0).symm
  change f (eqJ (fun _ ↦ y) ⟨t, Finset.mem_singleton_self t⟩) = f y
  dsimp only [eqJ]
  rw [hsub, piCongrLeft_orderIso_apply eJ (fun _ ↦ y) 0]

/-- Time-`0` coordinate marginal of `fwPathLaw hD ν₀` equals `ν₀`. -/
@[simp]
theorem map_eval_fwPathLaw_zero {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval) :
    (fwPathLaw hD ν₀).map (fun ω ↦ ω 0) = (ν₀ : Measure unitInterval) := by
  have : IsProbabilityMeasure ((fwPathLaw hD ν₀).map (fun ω ↦ ω 0)) :=
    isProbabilityMeasure_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
  refine measure_ext_of_integral_continuous fun f ↦ ?_
  rw [integral_map (measurable_pi_apply 0).aemeasurable f.continuous.aestronglyMeasurable,
    integral_fwPathLaw_one_time hD ν₀ 0 f]
  simp

/-- **Two-time semigroup expectation formula** under `fwPathLaw`: for `s ≤ t`,
`∫ ω, f (ω s) * g (ω t) ∂(fwPathLaw hD ν₀) = ∫ x, fwOp hD s (f * fwOp hD (t - s) g) x ∂ν₀`. -/
theorem integral_fwPathLaw_two_time {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    {s t : ℝ≥0} (hst : s ≤ t) (f g : C(unitInterval, ℝ)) :
    ∫ ω, f (ω s) * g (ω t) ∂(fwPathLaw hD ν₀) =
      ∫ x, fwOp hD s (f * fwOp hD (t - s) g) x ∂(ν₀ : Measure unitInterval) := by
  have ht_eq : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
  have hstep := integral_prod_mul_fwPathLaw_step hD ν₀ (r := fun _ : Fin 1 ↦ s)
    (fun _ ↦ le_rfl) (t - s) (fun _ ↦ f) g
  simp only [Fin.prod_univ_one] at hstep
  conv_lhs => rw [ht_eq]
  exact hstep.trans (integral_fwPathLaw_one_time hD ν₀ s (f * fwOp hD (t - s) g))

end MultiTimeExpectations

/-! ### 3. Fourth-moment increment bound and continuous-path Fisher–Wright process -/

section ContinuousPathProcess

private def unitMonomialMap (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ (x : ℝ) ^ n, by fun_prop⟩

private lemma fwOp_unitMonomialMap {D : ℝ} (hD : 0 ≤ D) (u : ℝ≥0) (n : ℕ) (x : unitInterval) :
    fwOp hD u (unitMonomialMap n) x = fwPolyMoment D u n (x : ℝ) := by
  rw [fwOp_apply]; exact integral_pow_fwKernel hD u x n

private lemma integral_pow_mul_pow_fwPathLaw {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) {s t : ℝ≥0} (hst : s ≤ t) (j k : ℕ) :
    ∫ ω, (ω s : ℝ) ^ j * (ω t : ℝ) ^ k ∂(fwPathLaw hD ν₀) =
      ∫ ω, (ω s : ℝ) ^ j * fwPolyMoment D (t - s) k (ω s : ℝ) ∂(fwPathLaw hD ν₀) := by
  have ht_eq : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
  have hstep := integral_prod_mul_fwPathLaw_step hD ν₀ (r := fun _ : Fin 1 ↦ s)
    (fun _ ↦ le_rfl) (t - s) (fun _ ↦ unitMonomialMap j) (unitMonomialMap k)
  simp only [Fin.prod_univ_one] at hstep
  conv_lhs => rw [ht_eq]
  refine hstep.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
  change (ω s : ℝ) ^ j * fwOp hD (t - s) (unitMonomialMap k) (ω s) = _
  rw [fwOp_unitMonomialMap]

/-- **Fourth-moment increment bound** under `fwPathLaw`: for every `0 ≤ D`, initial law `ν₀`, and
times `s, t : ℝ≥0`,
`∫ ω, ((ω t : ℝ) - (ω s : ℝ)) ^ 4 ∂(fwPathLaw hD ν₀) ≤ (3 / 4) * D ^ 2 * ((t : ℝ) - (s : ℝ)) ^ 2`.
-/
theorem integral_pow_four_sub_fwPathLaw_le {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) (s t : ℝ≥0) :
    ∫ ω, ((ω t : ℝ) - (ω s : ℝ)) ^ 4 ∂(fwPathLaw hD ν₀) ≤
      (3 / 4 : ℝ) * D ^ 2 * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  have hordered {a b : ℝ≥0} (hab : a ≤ b) :
      ∫ ω, ((ω b : ℝ) - (ω a : ℝ)) ^ 4 ∂(fwPathLaw hD ν₀) ≤
        (3 / 4 : ℝ) * D ^ 2 * ((b : ℝ) - (a : ℝ)) ^ 2 := by
    have hint_mon (j k : ℕ) : Integrable (fun ω : ℝ≥0 → unitInterval ↦
        (ω a : ℝ) ^ j * (ω b : ℝ) ^ k) (fwPathLaw hD ν₀) := by
      have hm : Measurable (fun ω : ℝ≥0 → unitInterval ↦ (ω a : ℝ) ^ j * (ω b : ℝ) ^ k) :=
        (((continuous_subtypeVal.pow j).measurable.comp (measurable_pi_apply a)).mul
          ((continuous_subtypeVal.pow k).measurable.comp (measurable_pi_apply b)))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (ω a).property.1 j)
        (pow_nonneg (ω b).property.1 k))]
      calc (ω a : ℝ) ^ j * (ω b : ℝ) ^ k
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (ω a).property.1 (ω a).property.2)
            (pow_le_one₀ (ω b).property.1 (ω b).property.2) (pow_nonneg (ω b).property.1 k)
            zero_le_one
        _ = 1 := mul_one 1
    have hint_fw (j k : ℕ) : Integrable (fun ω : ℝ≥0 → unitInterval ↦
        (ω a : ℝ) ^ j * fwPolyMoment D (b - a) k (ω a : ℝ)) (fwPathLaw hD ν₀) := by
      have hfw : Continuous (fun x : unitInterval ↦ fwPolyMoment D (b - a) k (x : ℝ)) := by
        have hp : Continuous (fun x : unitInterval ↦ (b - a, x)) :=
          continuous_const.prodMk continuous_id
        have h1 := (continuous_fwPolyMoment D k).comp hp
        rwa [Function.comp_def] at h1
      have hc : Continuous (fun x : unitInterval ↦
          (x : ℝ) ^ j * fwPolyMoment D (b - a) k (x : ℝ)) :=
        (continuous_subtypeVal.pow j).mul hfw
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      have hm := hc.measurable.comp (measurable_pi_apply (X := fun _ : ℝ≥0 ↦ unitInterval) a)
      rw [Function.comp_def] at hm
      exact Integrable.of_bound hm.aestronglyMeasurable C
        (.of_forall fun ω ↦ hC (ω a) (mem_univ _))
    let c : Fin 5 → ℝ := ![1, -4, 6, -4, 1]
    let degA : Fin 5 → ℕ := ![0, 1, 2, 3, 4]
    let degB : Fin 5 → ℕ := ![4, 3, 2, 1, 0]
    have hexp_eq (ω : ℝ≥0 → unitInterval) : ((ω b : ℝ) - (ω a : ℝ)) ^ 4 =
        ∑ i : Fin 5, c i * ((ω a : ℝ) ^ degA i * (ω b : ℝ) ^ degB i) := by
      rw [Fin.sum_univ_five]; dsimp [c, degA, degB]; ring
    simp_rw [hexp_eq]
    rw [integral_finsetSum _ fun i _ ↦ (hint_mon (degA i) (degB i)).const_mul (c i)]
    simp_rw [integral_const_mul, integral_pow_mul_pow_fwPathLaw hD ν₀ hab, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ (hint_fw (degA i) (degB i)).const_mul (c i)]
    have hint_comb : Integrable (fun ω : ℝ≥0 → unitInterval ↦
        ∑ i : Fin 5, c i * ((ω a : ℝ) ^ degA i * fwPolyMoment D (b - a) (degB i) (ω a : ℝ)))
        (fwPathLaw hD ν₀) :=
      integrable_finsetSum _ fun i _ ↦ (hint_fw (degA i) (degB i)).const_mul (c i)
    refine (integral_mono hint_comb
      (integrable_const ((3 / 4 : ℝ) * D ^ 2 * ((b : ℝ) - (a : ℝ)) ^ 2)) fun ω ↦ ?_).trans_eq ?_
    · rw [Fin.sum_univ_five]; dsimp [c, degA, degB]
      rw [fwPolyMoment_deg_zero]
      have hb := fwPolyMoment_centered_four_le hD (b - a) (ω a).property
      rw [NNReal.coe_sub hab] at hb
      linarith
    · rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rcases le_total s t with hst | hts
  · exact hordered hst
  · have hswap : (fun ω : ℝ≥0 → unitInterval ↦ ((ω t : ℝ) - (ω s : ℝ)) ^ 4) =
        fun ω ↦ ((ω s : ℝ) - (ω t : ℝ)) ^ 4 := by ext ω; ring
    have hts_sq : ((t : ℝ) - (s : ℝ)) ^ 2 = ((s : ℝ) - (t : ℝ)) ^ 2 := by ring
    rw [hswap, hts_sq]; exact hordered hts

/-- Coordinate evaluation `(t, ω) ↦ ω t` under `fwPathLaw hD ν₀` satisfies `IsKolmogorovProcess`
globally on `ℝ≥0` with exponents `p = 4`, `q = 2`, and constant `(3 / 4) * D ^ 2`. -/
theorem isKolmogorovProcess_fwPathLaw {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) :
    IsKolmogorovProcess (fun (t : ℝ≥0) (ω : ℝ≥0 → unitInterval) ↦ ω t)
      (fwPathLaw hD ν₀) 4 2 ⟨(3 / 4) * D ^ 2, by positivity⟩ where
  measurablePair s t := by
    rw [← BorelSpace.measurable_eq (α := unitInterval × unitInterval)]
    exact (measurable_pi_apply s).prodMk (measurable_pi_apply t)
  kolmogorovCondition s t := by
    have hed (ω : ℝ≥0 → unitInterval) :
        edist (ω s) (ω t) ^ (4 : ℝ) = ENNReal.ofReal (((ω t : ℝ) - (ω s : ℝ)) ^ 4) := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
      congr 1
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc |(ω s : ℝ) - (ω t : ℝ)| ^ 4
          = (|(ω s : ℝ) - (ω t : ℝ)| ^ 2) ^ 2 := by ring
        _ = (((ω s : ℝ) - (ω t : ℝ)) ^ 2) ^ 2 := by rw [sq_abs]
        _ = ((ω t : ℝ) - (ω s : ℝ)) ^ 4 := by ring
    simp_rw [hed]
    have hm : Measurable (fun ω : ℝ≥0 → unitInterval ↦ ((ω t : ℝ) - (ω s : ℝ)) ^ 4) := by
      have hmt := continuous_subtypeVal.measurable.comp
        (measurable_pi_apply (X := fun _ : ℝ≥0 ↦ unitInterval) t)
      have hms := continuous_subtypeVal.measurable.comp
        (measurable_pi_apply (X := fun _ : ℝ≥0 ↦ unitInterval) s)
      rw [Function.comp_def] at hmt hms
      exact (hmt.sub hms).pow_const 4
    have hint : Integrable (fun ω : ℝ≥0 → unitInterval ↦ ((ω t : ℝ) - (ω s : ℝ)) ^ 4)
        (fwPathLaw hD ν₀) := by
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      have hle : |(ω t : ℝ) - (ω s : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(ω t).property.1, (ω t).property.2,
          (ω s).property.1, (ω s).property.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show ((ω t : ℝ) - (ω s : ℝ)) ^ 4 = |(ω t : ℝ) - (ω s : ℝ)| ^ 4 by
          calc ((ω t : ℝ) - (ω s : ℝ)) ^ 4 = (((ω t : ℝ) - (ω s : ℝ)) ^ 2) ^ 2 := by ring
            _ = (|(ω t : ℝ) - (ω s : ℝ)| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |(ω t : ℝ) - (ω s : ℝ)| ^ 4 := by ring]
      exact pow_le_one₀ (abs_nonneg _) hle
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    let M : ℝ≥0 := ⟨(3 / 4) * D ^ 2, by positivity⟩
    have hrhs : (M : ℝ≥0∞) * edist s t ^ (2 : ℝ) =
        ENNReal.ofReal ((3 / 4 : ℝ) * D ^ 2 * ((t : ℝ) - (s : ℝ)) ^ 2) := by
      rw [edist_dist, NNReal.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
        show ((s : ℝ) - (t : ℝ)) ^ 2 = ((t : ℝ) - (s : ℝ)) ^ 2 by ring,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]; rfl
    rw [hrhs]
    exact ENNReal.ofReal_le_ofReal (integral_pow_four_sub_fwPathLaw_le hD ν₀ s t)
  p_pos := by norm_num
  q_pos := by norm_num

/-- Global `IsAEKolmogorovProcess` witness for coordinate evaluation under `fwPathLaw hD ν₀`. -/
theorem isAEKolmogorovProcess_fwPathLaw {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) :
    IsAEKolmogorovProcess (fun (t : ℝ≥0) (ω : ℝ≥0 → unitInterval) ↦ ω t)
      (fwPathLaw hD ν₀) 4 2 ⟨(3 / 4) * D ^ 2, by positivity⟩ :=
  (isKolmogorovProcess_fwPathLaw hD ν₀).IsAEKolmogorovProcess

/-- Restriction of coordinate evaluation under `fwPathLaw hD ν₀` to any compact horizon
`Set.Icc (0 : ℝ≥0) K` satisfies `IsAEKolmogorovProcess` with `p = 4`, `q = 2`. -/
theorem isAEKolmogorovProcess_fwPathLaw_Icc {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) (K : ℝ≥0) :
    IsAEKolmogorovProcess (fun (t : Set.Icc (0 : ℝ≥0) K) (ω : ℝ≥0 → unitInterval) ↦ ω t.val)
      (fwPathLaw hD ν₀) 4 2 ⟨(3 / 4) * D ^ 2, by positivity⟩ :=
  (isAEKolmogorovProcess_fwPathLaw hD ν₀).restrict (Set.Icc 0 K)

private def fwDyadTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((2 : ℝ≥0) ^ n)

private def fwApproxTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 := fwDyadTime n ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊

private lemma fwApproxTime_le (n : ℕ) (t : ℝ≥0) : fwApproxTime n t ≤ t := by
  rw [← NNReal.coe_le_coe, fwApproxTime, fwDyadTime]; push_cast
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr
    (Nat.floor_le (mul_nonneg t.coe_nonneg (by positivity)))

private lemma dist_fwApproxTime_le (n : ℕ) (t : ℝ≥0) :
    dist (fwApproxTime n t) t ≤ (1 / 2 : ℝ) ^ n := by
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (fwApproxTime_le n t))),
    neg_sub]
  have hlt : (t : ℝ) * (2 : ℝ) ^ n < (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcoe : ((fwApproxTime n t : ℝ≥0) : ℝ) = (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n := by
    simp [fwApproxTime, fwDyadTime]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [hcoe, show (t : ℝ) - (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n =
      ((t : ℝ) * (2 : ℝ) ^ n - (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ)) / (2 : ℝ) ^ n by
        rw [sub_div, mul_div_cancel_right₀ _ hpos.ne'],
    one_div_pow, div_le_div_iff_of_pos_right hpos]
  linarith

private lemma tendsto_fwApproxTime (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ fwApproxTime n t) atTop (𝓝 t) :=
  tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_fwApproxTime_le n t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private def fwDyadGoodEvent : Set (ℝ≥0 → unitInterval) :=
  ⋂ K : ℕ, ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n₁ : ℕ, ⋂ k₁ : ℕ, ⋂ n₂ : ℕ, ⋂ k₂ : ℕ,
    {ω | fwDyadTime n₁ k₁ ≤ K ∧ fwDyadTime n₂ k₂ ≤ K ∧
        dist (fwDyadTime n₁ k₁) (fwDyadTime n₂ k₂) ≤ 1 / ((N : ℝ) + 1) →
      dist (ω (fwDyadTime n₁ k₁)) (ω (fwDyadTime n₂ k₂)) ≤ 1 / ((m : ℝ) + 1)}

private lemma measurableSet_fwDyadGoodEvent : MeasurableSet fwDyadGoodEvent := by
  refine MeasurableSet.iInter fun K ↦ MeasurableSet.iInter fun m ↦
    MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n₁ ↦ MeasurableSet.iInter fun k₁ ↦
      MeasurableSet.iInter fun n₂ ↦ MeasurableSet.iInter fun k₂ ↦ ?_
  by_cases hcond : fwDyadTime n₁ k₁ ≤ K ∧ fwDyadTime n₂ k₂ ≤ K ∧
      dist (fwDyadTime n₁ k₁) (fwDyadTime n₂ k₂) ≤ 1 / ((N : ℝ) + 1)
  · have hm := continuous_dist.measurable.comp
      ((measurable_pi_apply (X := fun _ : ℝ≥0 ↦ unitInterval) (fwDyadTime n₁ k₁)).prodMk
        (measurable_pi_apply (X := fun _ : ℝ≥0 ↦ unitInterval) (fwDyadTime n₂ k₂)))
    rw [Function.comp_def] at hm
    convert measurableSet_le hm measurable_const using 1
    exact Set.ext fun _ ↦ imp_iff_right hcond
  · convert MeasurableSet.univ using 1
    exact Set.eq_univ_of_forall fun _ h ↦ absurd h hcond

private lemma cauchySeq_fwApproxTime_of_mem {ω : ℝ≥0 → unitInterval} (hω : ω ∈ fwDyadGoodEvent)
    (t : ℝ≥0) : CauchySeq (fun n : ℕ ↦ ω (fwApproxTime n t)) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hε).mp hm; linarith
  obtain ⟨N, hN⟩ := mem_iUnion.mp (mem_iInter.mp (mem_iInter.mp hω ⌈t⌉₊) m)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (tendsto_fwApproxTime t)
    (1 / (2 * ((N : ℝ) + 1))) (by positivity)
  refine ⟨n₀, fun n₁ hn₁ n₂ hn₂ ↦ lt_of_le_of_lt ?_ hm_lt⟩
  have hd : dist (fwApproxTime n₁ t) (fwApproxTime n₂ t) ≤ 1 / ((N : ℝ) + 1) := by
    have hd₁ := hn₀ n₁ hn₁; have hd₂ := hn₀ n₂ hn₂
    have htri := dist_triangle_right (fwApproxTime n₁ t) (fwApproxTime n₂ t) t
    have hhalf : 1 / (2 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) = 1 / ((N : ℝ) + 1) := by
      field_simp; ring
    linarith
  exact (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hN n₁)
    ⌊(t : ℝ) * (2 : ℝ) ^ n₁⌋₊) n₂) ⌊(t : ℝ) * (2 : ℝ) ^ n₂⌋₊)
    ⟨(fwApproxTime_le n₁ t).trans (Nat.le_ceil t),
      (fwApproxTime_le n₂ t).trans (Nat.le_ceil t), hd⟩

private def fwDyadStage (n : ℕ) (t : ℝ≥0) (ω : ℝ≥0 → unitInterval) : unitInterval := by
  classical exact if ω ∈ fwDyadGoodEvent then ω (fwApproxTime n t) else 0

/-- **Continuous-path Fisher–Wright diffusion process** on `unitInterval` with diffusion parameter
`D ≥ 0` and initial law `ν₀ : ProbabilityMeasure unitInterval`, realized on the canonical path
space `(ℝ≥0 → unitInterval, fwPathLaw hD ν₀)` as a continuous, jointly Borel-measurable
modification of coordinate evaluation. -/
def fwProcess {D : ℝ} (_hD : 0 ≤ D) (_ν₀ : ProbabilityMeasure unitInterval)
    (t : ℝ≥0) (ω : ℝ≥0 → unitInterval) : unitInterval :=
  limUnder atTop (fun n : ℕ ↦ fwDyadStage n t ω)

private lemma tendsto_fwDyadStage {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (t : ℝ≥0) (ω : ℝ≥0 → unitInterval) :
    Tendsto (fun n : ℕ ↦ fwDyadStage n t ω) atTop (𝓝 (fwProcess hD ν₀ t ω)) := by
  by_cases hω : ω ∈ fwDyadGoodEvent
  · have heq : (fun n : ℕ ↦ fwDyadStage n t ω) = fun n ↦ ω (fwApproxTime n t) := by
      ext n; simp [fwDyadStage, ite_eq_left hω]
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_fwApproxTime_of_mem hω t)
    have hstage : Tendsto (fun n : ℕ ↦ fwDyadStage n t ω) atTop (𝓝 x) := heq ▸ hx
    simpa only [fwProcess, hstage.limUnder_eq] using hstage
  · have heq : (fun n : ℕ ↦ fwDyadStage n t ω) = fun _ ↦ (0 : unitInterval) := by
      ext n; simp [fwDyadStage, ite_eq_right hω]
    have hstage : Tendsto (fun n : ℕ ↦ fwDyadStage n t ω) atTop (𝓝 (0 : unitInterval)) :=
      heq ▸ tendsto_const_nhds
    simpa only [fwProcess, hstage.limUnder_eq] using hstage

/-- Every sample trajectory `t ↦ fwProcess hD ν₀ t ω` is everywhere continuous on `ℝ≥0`. -/
@[fun_prop]
theorem continuous_fwProcess {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (ω : ℝ≥0 → unitInterval) :
    Continuous (fun t : ℝ≥0 ↦ fwProcess hD ν₀ t ω) := by
  by_cases hω : ω ∈ fwDyadGoodEvent
  · refine continuous_iff_continuousAt.mpr fun t₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hε).mp hm; linarith
    let K : ℕ := ⌈t₀⌉₊ + 1
    obtain ⟨N, hN⟩ := mem_iUnion.mp (mem_iInter.mp (mem_iInter.mp hω K) m)
    let δ : ℝ := min (1 / (2 * ((N : ℝ) + 1))) (1 / 2)
    refine ⟨δ, lt_min (by positivity) (by norm_num), fun {t} ht_dist ↦ lt_of_le_of_lt ?_ hm_lt⟩
    have ht_lt_half : |(t : ℝ) - (t₀ : ℝ)| < 1 / 2 :=
      lt_of_lt_of_le (by simpa only [NNReal.dist_eq, Real.dist_eq] using ht_dist) (min_le_right _ _)
    have ht_le_K : t ≤ K := by
      rw [← NNReal.coe_le_coe]
      have hceil : (t₀ : ℝ) ≤ ⌈t₀⌉₊ := Nat.le_ceil t₀
      have habs := (abs_lt.mp ht_lt_half).2
      push_cast [K]; linarith
    have ht₀_le_K : t₀ ≤ K := (Nat.le_ceil t₀).trans (by norm_cast; omega)
    have ht_near : dist t t₀ < 1 / (2 * ((N : ℝ) + 1)) := lt_of_lt_of_le ht_dist (min_le_left _ _)
    have hrad : (0 : ℝ) < 1 / (4 * ((N : ℝ) + 1)) := by positivity
    refine le_of_tendsto
      ((tendsto_fwDyadStage hD ν₀ t ω).dist (tendsto_fwDyadStage hD ν₀ t₀ ω)) ?_
    filter_upwards [(tendsto_fwApproxTime t).eventually (Metric.ball_mem_nhds t hrad),
      (tendsto_fwApproxTime t₀).eventually (Metric.ball_mem_nhds t₀ hrad)] with n hn₁ hn₂
    simp only [fwDyadStage, ite_eq_left hω]
    have hd : dist (fwApproxTime n t) (fwApproxTime n t₀) ≤ 1 / ((N : ℝ) + 1) := by
      change dist (fwApproxTime n t) t < 1 / (4 * ((N : ℝ) + 1)) at hn₁
      change dist (fwApproxTime n t₀) t₀ < 1 / (4 * ((N : ℝ) + 1)) at hn₂
      have htri₁ := dist_triangle (fwApproxTime n t) t (fwApproxTime n t₀)
      have htri₂ := dist_triangle t t₀ (fwApproxTime n t₀)
      have hcomm := dist_comm t₀ (fwApproxTime n t₀)
      have hq : 1 / (4 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) +
          1 / (4 * ((N : ℝ) + 1)) = 1 / ((N : ℝ) + 1) := by field_simp; ring
      linarith
    exact (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hN n)
      ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊) n) ⌊(t₀ : ℝ) * (2 : ℝ) ^ n⌋₊)
      ⟨(fwApproxTime_le n t).trans ht_le_K, (fwApproxTime_le n t₀).trans ht₀_le_K, hd⟩
  · have hconst : (fun t : ℝ≥0 ↦ fwProcess hD ν₀ t ω) = fun _ ↦ (0 : unitInterval) := by
      ext t
      have heq0 : (fun n : ℕ ↦ fwDyadStage n t ω) = fun _ ↦ (0 : unitInterval) := by
        ext n; simp [fwDyadStage, ite_eq_right hω]
      exact congrArg Subtype.val (tendsto_nhds_unique (tendsto_fwDyadStage hD ν₀ t ω)
        (heq0 ▸ tendsto_const_nhds))
    rw [hconst]; exact continuous_const

/-- Every sample trajectory of `fwProcess hD ν₀` is right-continuous on `ℝ≥0`. -/
theorem isRightContinuous_fwProcess {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (ω : ℝ≥0 → unitInterval) :
    IsRightContinuous (fun t : ℝ≥0 ↦ fwProcess hD ν₀ t ω) :=
  (continuous_fwProcess hD ν₀ ω).isRightContinuous

/-- Every sample trajectory of `fwProcess hD ν₀` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_fwProcess {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (ω : ℝ≥0 → unitInterval) :
    IsCadlag (fun t : ℝ≥0 ↦ fwProcess hD ν₀ t ω) :=
  ⟨isRightContinuous_fwProcess hD ν₀ ω, fun t ↦ ⟨fwProcess hD ν₀ t ω,
    ((continuous_fwProcess hD ν₀ ω).continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩⟩

/-- For every fixed `t : ℝ≥0`, `ω ↦ fwProcess hD ν₀ t ω` is Borel measurable. -/
@[fun_prop]
theorem measurable_fwProcess_apply {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (t : ℝ≥0) : Measurable (fwProcess hD ν₀ t) := by
  refine measurable_of_tendsto_metrizable (fun n ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_fwDyadStage hD ν₀ t ω)
  classical
  exact Measurable.ite measurableSet_fwDyadGoodEvent (measurable_pi_apply _) measurable_const

/-- Joint Borel measurability of `(t, ω) ↦ fwProcess hD ν₀ t ω` on `ℝ≥0 × (ℝ≥0 → unitInterval)`. -/
theorem measurable_fwProcess {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval) :
    Measurable (Function.uncurry (fwProcess hD ν₀)) :=
  measurable_uncurry_of_continuous_of_measurable (continuous_fwProcess hD ν₀)
    (measurable_fwProcess_apply hD ν₀)

/-- `fwProcess hD ν₀` is a `fwPathLaw hD ν₀`-modification of coordinate evaluation `(t, ω) ↦ ω t`.
-/
theorem isModification_fwProcess {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval) :
    IsModification (fwPathLaw hD ν₀) (fun t ω ↦ ω t) (fwProcess hD ν₀) := by
  obtain ⟨Y₀, hY₀_mod, hY₀_cont, -, -, -⟩ :=
    (isAEKolmogorovProcess_fwPathLaw hD ν₀).exists_locallyHolder_modification_nnreal one_lt_two
  let Dset : Set ℝ≥0 := Set.range (fun p : ℕ × ℕ ↦ fwDyadTime p.1 p.2)
  have hae_eq : ∀ᵐ ω ∂(fwPathLaw hD ν₀), EqOn (fun s ↦ ω s) (Y₀ · ω) Dset :=
    hY₀_mod.ae_eqOn_of_countable (Set.countable_range _)
  have hae_good_and_eq : ∀ᵐ ω ∂(fwPathLaw hD ν₀),
      ω ∈ fwDyadGoodEvent ∧ ∀ t : ℝ≥0, fwProcess hD ν₀ t ω = Y₀ t ω := by
    filter_upwards [hae_eq] with ω hω_eq
    have hgood : ω ∈ fwDyadGoodEvent := by
      refine mem_iInter.mpr fun K ↦ mem_iInter.mpr fun m ↦ ?_
      have huc : UniformContinuousOn (Y₀ · ω) (Set.Icc (0 : ℝ≥0) K) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hY₀_cont ω).continuousOn
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc
        (1 / ((m : ℝ) + 1)) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      have hN_lt : 1 / ((N : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hδ).mp hN; linarith
      refine mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n₁ ↦ mem_iInter.mpr fun k₁ ↦
        mem_iInter.mpr fun n₂ ↦ mem_iInter.mpr fun k₂ ↦ ?_⟩
      rintro ⟨h₁, h₂, hd⟩
      rw [show ω (fwDyadTime n₁ k₁) = Y₀ (fwDyadTime n₁ k₁) ω from hω_eq ⟨(n₁, k₁), rfl⟩,
        show ω (fwDyadTime n₂ k₂) = Y₀ (fwDyadTime n₂ k₂) ω from hω_eq ⟨(n₂, k₂), rfl⟩]
      exact (hδ_uc (fwDyadTime n₁ k₁) ⟨zero_le, h₁⟩ (fwDyadTime n₂ k₂) ⟨zero_le, h₂⟩
        (lt_of_le_of_lt hd hN_lt)).le
    refine ⟨hgood, fun t ↦ ?_⟩
    have hstage_eq : (fun n : ℕ ↦ fwDyadStage n t ω) = fun n ↦ Y₀ (fwApproxTime n t) ω := by
      ext n; simp only [fwDyadStage, ite_eq_left hgood]
      exact congrArg Subtype.val (hω_eq ⟨(n, ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊), rfl⟩)
    exact tendsto_nhds_unique (tendsto_fwDyadStage hD ν₀ t ω)
      (hstage_eq ▸ ((hY₀_cont ω).tendsto t).comp (tendsto_fwApproxTime t))
  refine isModification_iff.mpr fun t ↦ ?_
  filter_upwards [hY₀_mod.ae_eq_eval t, hae_good_and_eq] with ω hω₁ hω₂
  exact hω₁.trans (hω₂.2 t).symm

/-- Initial time-`0` distribution of `fwProcess hD ν₀` under `fwPathLaw hD ν₀` equals `ν₀`. -/
@[simp]
theorem map_fwProcess_zero {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval) :
    (fwPathLaw hD ν₀).map (fwProcess hD ν₀ 0) = (ν₀ : Measure unitInterval) :=
  ((isModification_fwProcess hD ν₀).map_eval_eq 0).symm.trans (map_eval_fwPathLaw_zero hD ν₀)

/-- **One-time semigroup expectation formula** for `fwProcess`:
`∫ ω, f (fwProcess hD ν₀ t ω) ∂(fwPathLaw hD ν₀) = ∫ s, fwOp hD t f s ∂ν₀`. -/
theorem integral_fwProcess_one_time {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    (t : ℝ≥0) (f : C(unitInterval, ℝ)) :
    ∫ ω, f (fwProcess hD ν₀ t ω) ∂(fwPathLaw hD ν₀) =
      ∫ s, fwOp hD t f s ∂(ν₀ : Measure unitInterval) := by
  refine (integral_congr_ae ?_).trans (integral_fwPathLaw_one_time hD ν₀ t f)
  filter_upwards [(isModification_fwProcess hD ν₀).ae_eq_eval t] with ω hω
  exact congrArg f hω.symm

/-- **Two-time semigroup expectation formula** for `fwProcess` when `s ≤ t`. -/
theorem integral_fwProcess_two_time {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    {s t : ℝ≥0} (hst : s ≤ t) (f g : C(unitInterval, ℝ)) :
    ∫ ω, f (fwProcess hD ν₀ s ω) * g (fwProcess hD ν₀ t ω) ∂(fwPathLaw hD ν₀) =
      ∫ x, fwOp hD s (f * fwOp hD (t - s) g) x ∂(ν₀ : Measure unitInterval) := by
  refine (integral_congr_ae ?_).trans (integral_fwPathLaw_two_time hD ν₀ hst f g)
  filter_upwards [(isModification_fwProcess hD ν₀).ae_eq_eval s,
    (isModification_fwProcess hD ν₀).ae_eq_eval t] with ω hs ht
  rw [← hs, ← ht]

/-- **Multi-time Markov semigroup step** for `fwProcess`: for any `r : Fin m → ℝ≥0`
(`∀ i, r i ≤ s`), continuous observables `f : Fin m → C(unitInterval, ℝ)` and
`g : C(unitInterval, ℝ)`, and `u : ℝ≥0`,
`E[(∏ i, f_i(X_{r_i})) g(X_{s + u})] = E[(∏ i, f_i(X_{r_i})) (T_{D, u} g)(X_s)]`. -/
theorem integral_mul_fwProcess_step {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    {m : ℕ} {r : Fin m → ℝ≥0} {s : ℝ≥0} (hr : ∀ i, r i ≤ s) (u : ℝ≥0)
    (f : Fin m → C(unitInterval, ℝ)) (g : C(unitInterval, ℝ)) :
    ∫ ω, (∏ i, f i (fwProcess hD ν₀ (r i) ω)) * g (fwProcess hD ν₀ (s + u) ω)
        ∂(fwPathLaw hD ν₀) =
      ∫ ω, (∏ i, f i (fwProcess hD ν₀ (r i) ω)) * fwOp hD u g (fwProcess hD ν₀ s ω)
        ∂(fwPathLaw hD ν₀) := by
  have hae_r : ∀ᵐ ω ∂(fwPathLaw hD ν₀), ∀ i : Fin m, fwProcess hD ν₀ (r i) ω = ω (r i) :=
    ae_all_iff.mpr fun i ↦ (isModification_fwProcess hD ν₀).symm.ae_eq_eval (r i)
  have hL : ∫ ω, (∏ i, f i (fwProcess hD ν₀ (r i) ω)) * g (fwProcess hD ν₀ (s + u) ω)
        ∂(fwPathLaw hD ν₀) =
      ∫ ω, (∏ i, f i (ω (r i))) * g (ω (s + u)) ∂(fwPathLaw hD ν₀) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_r, (isModification_fwProcess hD ν₀).symm.ae_eq_eval (s + u)] with ω hrω huω
    rw [huω, Finset.prod_congr rfl fun i _ ↦ congrArg (f i) (hrω i)]
  have hR : ∫ ω, (∏ i, f i (fwProcess hD ν₀ (r i) ω)) * fwOp hD u g (fwProcess hD ν₀ s ω)
        ∂(fwPathLaw hD ν₀) =
      ∫ ω, (∏ i, f i (ω (r i))) * fwOp hD u g (ω s) ∂(fwPathLaw hD ν₀) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_r, (isModification_fwProcess hD ν₀).symm.ae_eq_eval s] with ω hrω hsω
    rw [hsω, Finset.prod_congr rfl fun i _ ↦ congrArg (f i) (hrω i)]
  rw [hL, hR]; exact integral_prod_mul_fwPathLaw_step hD ν₀ hr u f g

/-- Recursive `(m + 2)`-time product expectation identity for `fwProcess` along any monotone time
grid `t : Fin (m + 2) → ℝ≥0`. -/
theorem integral_prod_fwProcess_succ {D : ℝ} (hD : 0 ≤ D) (ν₀ : ProbabilityMeasure unitInterval)
    {m : ℕ} {t : Fin (m + 2) → ℝ≥0} (ht : Monotone t) (h : Fin (m + 2) → C(unitInterval, ℝ)) :
    ∫ ω, (∏ i : Fin (m + 2), h i (fwProcess hD ν₀ (t i) ω)) ∂(fwPathLaw hD ν₀) =
      ∫ ω, (∏ i : Fin (m + 1), h i.castSucc (fwProcess hD ν₀ (t i.castSucc) ω)) *
        fwOp hD (t (Fin.last (m + 1)) - t (Fin.castSucc (Fin.last m))) (h (Fin.last (m + 1)))
          (fwProcess hD ν₀ (t (Fin.castSucc (Fin.last m))) ω) ∂(fwPathLaw hD ν₀) := by
  let s := t (Fin.castSucc (Fin.last m))
  let u := t (Fin.last (m + 1)) - s
  have hlast : t (Fin.last (m + 1)) = s + u := (add_tsub_cancel_of_le (ht (Fin.le_last _))).symm
  have hr : ∀ i : Fin (m + 1), t i.castSucc ≤ s := fun i ↦
    ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
  simp_rw [show ∀ ω, (∏ i : Fin (m + 2), h i (fwProcess hD ν₀ (t i) ω)) =
      (∏ i : Fin (m + 1), h i.castSucc (fwProcess hD ν₀ (t i.castSucc) ω)) *
        h (Fin.last (m + 1)) (fwProcess hD ν₀ (s + u) ω) from fun ω ↦ by
      rw [Fin.prod_univ_castSucc, hlast]]
  exact integral_mul_fwProcess_step hD ν₀ hr u (fun i ↦ h i.castSucc) (h (Fin.last (m + 1)))

end ContinuousPathProcess

/-! ### 4. Dirac-started moments and diffusion sharpness witnesses -/

section MomentsAndWitnesses

/-- **Mean conservation** for `fwProcess` started at `diracProba s₀`:
`∫ ω, (fwProcess hD (diracProba s₀) t ω : ℝ) ∂(fwPathLaw hD (diracProba s₀)) = (s₀ : ℝ)`. -/
theorem integral_fwProcess_diracProba {D : ℝ} (hD : 0 ≤ D) (s₀ : unitInterval) (t : ℝ≥0) :
    ∫ ω, (fwProcess hD (diracProba s₀) t ω : ℝ) ∂(fwPathLaw hD (diracProba s₀)) = (s₀ : ℝ) := by
  have h := integral_fwProcess_one_time hD (diracProba s₀) t (unitMonomialMap 1)
  have hLHS : ∫ ω, (fwProcess hD (diracProba s₀) t ω : ℝ) ∂(fwPathLaw hD (diracProba s₀)) =
      ∫ ω, unitMonomialMap 1 (fwProcess hD (diracProba s₀) t ω)
        ∂(fwPathLaw hD (diracProba s₀)) := by simp [unitMonomialMap]
  rw [hLHS, h, show ((diracProba s₀ : ProbabilityMeasure unitInterval) : Measure unitInterval) =
      Measure.dirac s₀ from rfl, integral_dirac, fwOp_unitMonomialMap, fwPolyMoment_deg_one]

/-- **Centered second moment** of `fwProcess` started at `diracProba s₀` in terms of
`fwPolyMoment D t 2`. -/
theorem integral_sq_sub_fwProcess_diracProba {D : ℝ} (hD : 0 ≤ D) (s₀ : unitInterval) (t : ℝ≥0) :
    ∫ ω, ((fwProcess hD (diracProba s₀) t ω : ℝ) - (s₀ : ℝ)) ^ 2
        ∂(fwPathLaw hD (diracProba s₀)) =
      fwPolyMoment D t 2 (s₀ : ℝ) - (s₀ : ℝ) ^ 2 := by
  let f : C(unitInterval, ℝ) := ⟨fun x ↦ ((x : ℝ) - (s₀ : ℝ)) ^ 2, by fun_prop⟩
  have h := integral_fwProcess_one_time hD (diracProba s₀) t f
  change ∫ ω, f (fwProcess hD (diracProba s₀) t ω) ∂(fwPathLaw hD (diracProba s₀)) = _
  rw [h, show ((diracProba s₀ : ProbabilityMeasure unitInterval) : Measure unitInterval) =
      Measure.dirac s₀ from rfl, integral_dirac, fwOp_apply]
  let μ : Measure unitInterval := (fwKernel hD t s₀ : Measure unitInterval)
  have hi₂ : Integrable (fun z : unitInterval ↦ (z : ℝ) ^ 2) μ :=
    integrable_of_continuous_compact (continuous_subtypeVal.pow 2) μ
  have hi₁ : Integrable (fun z : unitInterval ↦ 2 * (s₀ : ℝ) * (z : ℝ)) μ :=
    integrable_of_continuous_compact (continuous_const.mul continuous_subtypeVal) μ
  have hi_diff : Integrable (fun z : unitInterval ↦ (z : ℝ) ^ 2 - 2 * (s₀ : ℝ) * (z : ℝ)) μ :=
    hi₂.sub hi₁
  simp_rw [show ∀ z, f z = ((z : ℝ) ^ 2 - 2 * (s₀ : ℝ) * (z : ℝ)) + (s₀ : ℝ) ^ 2 from fun z ↦ by
    simp only [f, ContinuousMap.coe_mk]; ring]
  rw [integral_add hi_diff (integrable_const _), integral_sub hi₂ hi₁,
    integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hm₁ := integral_pow_fwKernel hD t s₀ 1
  simp only [pow_one, fwPolyMoment_deg_one] at hm₁
  rw [integral_pow_fwKernel hD t s₀ 2, hm₁]; ring

/-- Explicit exponential formula for the centered second moment of `fwProcess` started at
`diracProba s₀`: `(s₀ : ℝ) * (1 - (s₀ : ℝ)) * (1 - Real.exp (-2 * D * (t : ℝ)))`. -/
theorem integral_sq_sub_fwProcess_diracProba_eq_exp {D : ℝ} (hD : 0 ≤ D) (s₀ : unitInterval)
    (t : ℝ≥0) :
    ∫ ω, ((fwProcess hD (diracProba s₀) t ω : ℝ) - (s₀ : ℝ)) ^ 2
        ∂(fwPathLaw hD (diracProba s₀)) =
      (s₀ : ℝ) * (1 - (s₀ : ℝ)) * (1 - Real.exp (-2 * D * (t : ℝ))) := by
  rw [integral_sq_sub_fwProcess_diracProba, fwPolyMoment_deg_two]; ring

/-- **Zero-diffusion sharpness witness (`D = 0`)**: when `D = 0`, `fwProcess` started at
`diracProba s₀` has almost surely constant sample paths equal to `s₀` for all `t : ℝ≥0`. -/
theorem ae_fwProcess_zero_diff_eq_const (s₀ : unitInterval) :
    ∀ᵐ ω ∂(fwPathLaw (le_rfl : (0 : ℝ) ≤ 0) (diracProba s₀)),
      ∀ t : ℝ≥0, fwProcess (le_rfl : (0 : ℝ) ≤ 0) (diracProba s₀) t ω = s₀ := by
  let P := fwPathLaw (le_rfl : (0 : ℝ) ≤ 0) (diracProba s₀)
  let X := fwProcess (le_rfl : (0 : ℝ) ≤ 0) (diracProba s₀)
  have hmod : IsModification P X (fun _ _ ↦ s₀) := by
    refine isModification_iff.mpr fun t ↦ ?_
    have hm : Measurable (fun ω : ℝ≥0 → unitInterval ↦ ((X t ω : ℝ) - (s₀ : ℝ)) ^ 2) := by
      have hc1 : Continuous (fun x : unitInterval ↦ ((x : ℝ) - (s₀ : ℝ)) ^ 2) := by fun_prop
      have hc := hc1.measurable.comp (measurable_fwProcess_apply le_rfl (diracProba s₀) t)
      rwa [Function.comp_def] at hc
    have hint : Integrable (fun ω : ℝ≥0 → unitInterval ↦ ((X t ω : ℝ) - (s₀ : ℝ)) ^ 2) P := by
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      have hle : |(X t ω : ℝ) - (s₀ : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(X t ω).property.1, (X t ω).property.2,
          s₀.property.1, s₀.property.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hle
    have hzero : ∫ ω, ((X t ω : ℝ) - (s₀ : ℝ)) ^ 2 ∂P = 0 := by
      rw [integral_sq_sub_fwProcess_diracProba_eq_exp]; simp
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero] with ω hω
    exact Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hω))
  exact hmod.indistinguishable_of_continuous (.of_forall (continuous_fwProcess _ _))
    (.of_forall fun _ ↦ continuous_const)

/-- **Positive-diffusion variance witness (`D = 1, s₀ = 1/2, t = 1`)**: starting from `1 / 2` with
diffusion rate `D = 1`, `fwProcess` has strictly positive variance at time `t = 1`. -/
theorem integral_sq_sub_fwProcess_half_pos :
    0 < ∫ ω, ((fwProcess zero_le_one (diracProba ⟨1 / 2, by norm_num⟩) 1 ω : ℝ) - 1 / 2) ^ 2
        ∂(fwPathLaw zero_le_one (diracProba ⟨1 / 2, by norm_num⟩)) := by
  have h := integral_sq_sub_fwProcess_diracProba_eq_exp (D := 1) zero_le_one
    ⟨1 / 2, by norm_num⟩ 1
  simp only [NNReal.coe_one, mul_one] at h; rw [h]
  have hexp : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith

/-- **Non-constancy witness (`D = 1, s₀ = 1/2, t = 1`)**: for `D = 1 > 0` and interior initial
allele frequency `1 / 2`, `fwProcess` at time `1` is not almost surely equal to `1 / 2`. -/
theorem not_ae_fwProcess_half_eq_const :
    ¬ (∀ᵐ ω ∂(fwPathLaw zero_le_one (diracProba ⟨1 / 2, by norm_num⟩)),
      fwProcess zero_le_one (diracProba ⟨1 / 2, by norm_num⟩) 1 ω = ⟨1 / 2, by norm_num⟩) := by
  intro hae
  have hzero : ∫ ω,
      ((fwProcess zero_le_one (diracProba ⟨1 / 2, by norm_num⟩) 1 ω : ℝ) - 1 / 2) ^ 2
        ∂(fwPathLaw zero_le_one (diracProba ⟨1 / 2, by norm_num⟩)) = 0 := by
    have hae' : (fun ω ↦
        ((fwProcess zero_le_one (diracProba ⟨1 / 2, by norm_num⟩) 1 ω : ℝ) - 1 / 2) ^ 2)
          =ᵐ[fwPathLaw zero_le_one (diracProba ⟨1 / 2, by norm_num⟩)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with ω hω; rw [hω]; norm_num
    rw [integral_congr_ae hae', integral_zero]
  exact integral_sq_sub_fwProcess_half_pos.ne' hzero

end MomentsAndWitnesses

end ProbabilityTheory
