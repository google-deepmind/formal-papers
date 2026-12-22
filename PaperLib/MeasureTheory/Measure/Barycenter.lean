module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Probability Measure Barycenters via the Giry Monad

This module develops the Giry-monad barycenter (intensity / mixture measure) of a measure $\Gamma$
on `MeasureTheory.ProbabilityMeasure X`, its probability-measure restriction
`MeasureTheory.ProbabilityMeasure.barycenterProbMeasure`, weak-topology continuity and open
neighborhood concentration stability, and the exact marginal-average bridge to
`TauCeti.Probability.empiricalMeasureOfFintype`.

## Main declarations

- `MeasureTheory.Measure.barycenterMeasure`: the Giry-bind barycenter
  $\Gamma.\mathrm{bind}\,(\nu \mapsto (\nu : \mathrm{Measure}\; X))$, with definitional lemma
  `barycenterMeasure_def`, set evaluation `barycenterMeasure_apply`, Lebesgue integration
  `lintegral_barycenterMeasure`, Dirac law `barycenterMeasure_dirac`, linearity
  (`barycenterMeasure_zero`, `barycenterMeasure_add`, `barycenterMeasure_smul`), finite-measure
  and probability-measure instances (`isFiniteMeasure_barycenterMeasure`,
  `isProbabilityMeasure_barycenterMeasure`), and Giry measurability
  `measurable_barycenterMeasure`.
- `MeasureTheory.Measure.barycenterMeasure_map_empiricalMeasureOfFintype` and
  `MeasureTheory.Measure.barycenterMeasure_map_empiricalMeasureOfFintype_pi`: the barycenter of
  the law of an empirical measure equals the average of the coordinate marginals (and recovers
  $\mu$ for the i.i.d. product measure $\mu^{\otimes (n+1)}$).
- `MeasureTheory.ProbabilityMeasure.barycenterProbMeasure`: the barycenter map
  $\mathcal{P}(\mathcal{P}(X)) \to \mathcal{P}(X)$, with `@[simp]` coercion
  `coe_barycenterProbMeasure`, Dirac identity `barycenterProbMeasure_dirac`, nonnegative and
  real bounded-continuous integration (`lintegral_barycenterProbMeasure_nnreal`,
  `integral_barycenterProbMeasure`), weak-topology continuity `continuous_barycenterProbMeasure`,
  and open-neighborhood concentration stability `exists_isOpen_barycenter_mem_of_mem_nhds`.
- Non-vacuity and separation witness on `Bool`:
  `MeasureTheory.ProbabilityMeasure.barycenterProbMeasure_bool_witness`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Part 1: Giry-Bind Barycenter of a Measure on `ProbabilityMeasure X` -/

namespace Measure

section Basic

variable {X : Type*} [MeasurableSpace X]

/-- The Giry-monad barycenter (mixture measure) of a measure $\Gamma$ on `ProbabilityMeasure X`,
defined by binding $\Gamma$ against the subtype coercion `ProbabilityMeasure X → Measure X`. -/
def barycenterMeasure (Γ : Measure (ProbabilityMeasure X)) : Measure X :=
  Γ.bind (fun ν : ProbabilityMeasure X ↦ (ν : Measure X))

lemma barycenterMeasure_def (Γ : Measure (ProbabilityMeasure X)) :
    barycenterMeasure Γ = Γ.bind (fun ν : ProbabilityMeasure X ↦ (ν : Measure X)) := rfl

/-- Evaluation of `MeasureTheory.Measure.barycenterMeasure` on a measurable set. -/
@[simp, grind =]
theorem barycenterMeasure_apply (Γ : Measure (ProbabilityMeasure X)) {s : Set X}
    (hs : MeasurableSet s) :
    barycenterMeasure Γ s = ∫⁻ ν : ProbabilityMeasure X, (ν : Measure X) s ∂Γ :=
  Measure.bind_apply hs measurable_subtypeVal.aemeasurable

/-- Lebesgue integration against `MeasureTheory.Measure.barycenterMeasure`. -/
theorem lintegral_barycenterMeasure (Γ : Measure (ProbabilityMeasure X)) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂barycenterMeasure Γ =
      ∫⁻ ν : ProbabilityMeasure X, (∫⁻ x, f x ∂(ν : Measure X)) ∂Γ :=
  Measure.lintegral_bind measurable_subtypeVal.aemeasurable hf.aemeasurable

@[simp, grind =] theorem barycenterMeasure_dirac (ν : ProbabilityMeasure X) :
    barycenterMeasure (Measure.dirac ν) = (ν : Measure X) :=
  Measure.dirac_bind measurable_subtypeVal ν

@[simp, grind =] theorem barycenterMeasure_zero :
    barycenterMeasure (0 : Measure (ProbabilityMeasure X)) = 0 := Measure.bind_zero_left _

@[simp] theorem barycenterMeasure_smul (c : ℝ≥0∞) (Γ : Measure (ProbabilityMeasure X)) :
    barycenterMeasure (c • Γ) = c • barycenterMeasure Γ :=
  Measure.bind_smul c Γ measurable_subtypeVal.aemeasurable

@[simp] theorem barycenterMeasure_add (Γ₁ Γ₂ : Measure (ProbabilityMeasure X)) :
    barycenterMeasure (Γ₁ + Γ₂) = barycenterMeasure Γ₁ + barycenterMeasure Γ₂ := by
  ext s hs
  rw [add_apply, barycenterMeasure_apply _ hs, barycenterMeasure_apply _ hs,
    barycenterMeasure_apply _ hs, lintegral_add_measure]

/-- The barycenter of a finite measure on `ProbabilityMeasure X` is a finite measure. -/
instance isFiniteMeasure_barycenterMeasure (Γ : Measure (ProbabilityMeasure X))
    [IsFiniteMeasure Γ] : IsFiniteMeasure (barycenterMeasure Γ) := by
  refine ⟨?_⟩
  rw [barycenterMeasure_apply Γ MeasurableSet.univ]
  simp [measure_lt_top]

/-- The barycenter of a probability measure on `ProbabilityMeasure X` is a probability measure. -/
instance isProbabilityMeasure_barycenterMeasure (Γ : Measure (ProbabilityMeasure X))
    [IsProbabilityMeasure Γ] : IsProbabilityMeasure (barycenterMeasure Γ) :=
  isProbabilityMeasure_bind measurable_subtypeVal.aemeasurable
    (Eventually.of_forall fun ν ↦ ν.prop)

/-- The barycenter map `Measure (ProbabilityMeasure X) → Measure X` is Giry-measurable. -/
@[fun_prop]
theorem measurable_barycenterMeasure : Measurable (barycenterMeasure (X := X)) :=
  Measure.measurable_bind' measurable_subtypeVal

end Basic

/-! ### Part 2: Bridge to Empirical Measures -/

section Empirical

variable {X : Type*} [MeasurableSpace X]

/-- The barycenter of the law of `TauCeti.Probability.empiricalMeasureOfFintype` under a measure
$Q$ on `Fin (n + 1) → X` equals the average of its coordinate marginals. -/
theorem barycenterMeasure_map_empiricalMeasureOfFintype {n : ℕ}
    (Q : Measure (Fin (n + 1) → X)) {s : Set X} (hs : MeasurableSet s) :
    barycenterMeasure (Q.map TauCeti.Probability.empiricalMeasureOfFintype) s =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), (Q.map (fun x ↦ x i)) s := by
  rw [barycenterMeasure_apply _ hs]
  have hm : Measurable (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) s) :=
    (Measure.measurable_coe hs).comp measurable_subtypeVal
  have hmap : ∫⁻ ν : ProbabilityMeasure X, (ν : Measure X) s
      ∂Q.map TauCeti.Probability.empiricalMeasureOfFintype =
      ∫⁻ x, (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) s ∂Q :=
    lintegral_map hm TauCeti.Probability.measurable_empiricalMeasureOfFintype
  rw [hmap]
  simp_rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hs, Fintype.card_fin]
  have hterm : ∀ i : Fin (n + 1),
      Measurable (fun x : Fin (n + 1) → X ↦ s.indicator (1 : X → ℝ≥0∞) (x i)) :=
    fun i ↦ (measurable_const.indicator hs).comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ ↦ hterm i),
    lintegral_finsetSum _ fun i _ ↦ hterm i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpre : (fun x : Fin (n + 1) → X ↦ s.indicator (1 : X → ℝ≥0∞) (x i)) =
      ((fun x : Fin (n + 1) → X ↦ x i) ⁻¹' s).indicator (1 : (Fin (n + 1) → X) → ℝ≥0∞) := by
    ext x
    by_cases hx : x i ∈ s <;> simp [hx]
  rw [hpre, lintegral_indicator_one ((measurable_pi_apply i) hs),
    Measure.map_apply (measurable_pi_apply i) hs]

/-- For an i.i.d. product probability measure $\mu^{\otimes (n+1)}$, the barycenter of the law of
`TauCeti.Probability.empiricalMeasureOfFintype` equals $\mu$. -/
theorem barycenterMeasure_map_empiricalMeasureOfFintype_pi {n : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] :
    barycenterMeasure
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map TauCeti.Probability.empiricalMeasureOfFintype) =
      μ := by
  ext s hs
  rw [barycenterMeasure_map_empiricalMeasureOfFintype _ hs]
  have hmarg : ∀ i : Fin (n + 1),
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun x ↦ x i)) s = μ s := fun i ↦ by
    rw [(measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i).map_eq]
  simp_rw [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top _),
    one_mul]

end Empirical

end Measure

/-! ### Part 3: Barycenter on `ProbabilityMeasure (ProbabilityMeasure X)` and Weak Continuity -/

namespace ProbabilityMeasure

section ProbabilityBarycenter

variable {X : Type*} [MeasurableSpace X]

/-- The barycenter of a probability measure $\Gamma \in \mathcal{P}(\mathcal{P}(X))$ as a
probability measure on $X$. -/
def barycenterProbMeasure (Γ : ProbabilityMeasure (ProbabilityMeasure X)) :
    ProbabilityMeasure X :=
  ⟨Measure.barycenterMeasure (Γ : Measure (ProbabilityMeasure X)), inferInstance⟩

lemma barycenterProbMeasure_def (Γ : ProbabilityMeasure (ProbabilityMeasure X)) :
    barycenterProbMeasure Γ =
      ⟨Measure.barycenterMeasure (Γ : Measure (ProbabilityMeasure X)), inferInstance⟩ := rfl

@[simp, grind =]
lemma coe_barycenterProbMeasure (Γ : ProbabilityMeasure (ProbabilityMeasure X)) :
    (barycenterProbMeasure Γ : Measure X) =
      Measure.barycenterMeasure (Γ : Measure (ProbabilityMeasure X)) := rfl

@[simp, grind =]
theorem barycenterProbMeasure_dirac (ν : ProbabilityMeasure X) :
    barycenterProbMeasure (diracProba ν) = ν :=
  ProbabilityMeasure.toMeasure_injective (Measure.barycenterMeasure_dirac ν)

end ProbabilityBarycenter

section WeakTopology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private def lintegralTestBCNN (f : X →ᵇ ℝ≥0) : ProbabilityMeasure X →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun ν : ProbabilityMeasure X ↦ ν.toFiniteMeasure.testAgainstNN f,
      ProbabilityMeasure.continuous_testAgainstNN_eval f⟩
    (2 * (nnDist 0 f : ℝ)) fun ν₁ ν₂ ↦ by
      have hle : ∀ ν : ProbabilityMeasure X,
          (ν.toFiniteMeasure.testAgainstNN f : ℝ) ≤ (nnDist 0 f : ℝ) := fun ν ↦ by
        have h1 : (∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure X)) ≤ (nnDist 0 f : ℝ≥0∞) := by
          simpa using f.lintegral_le_edist_mul (ν : Measure X)
        have h2 : ν.toFiniteMeasure.testAgainstNN f ≤ nnDist 0 f := by
          rw [← ENNReal.coe_le_coe]
          have hfin := (f.lintegral_lt_top_of_nnreal (ν : Measure X)).ne
          simpa [FiniteMeasure.testAgainstNN,
            ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
            ENNReal.coe_toNNReal hfin] using h1
        exact_mod_cast h2
      change dist (ν₁.toFiniteMeasure.testAgainstNN f) (ν₂.toFiniteMeasure.testAgainstNN f) ≤
        2 * (nnDist 0 f : ℝ)
      rw [NNReal.dist_eq, abs_le]
      have h0₁ : (0 : ℝ) ≤ (ν₁.toFiniteMeasure.testAgainstNN f : ℝ) := NNReal.coe_nonneg _
      have h0₂ : (0 : ℝ) ≤ (ν₂.toFiniteMeasure.testAgainstNN f : ℝ) := NNReal.coe_nonneg _
      have h1 := hle ν₁
      have h2 := hle ν₂
      constructor <;> linarith

private def integralTestBCF (f : X →ᵇ ℝ) : ProbabilityMeasure X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun ν : ProbabilityMeasure X ↦ ∫ x, f x ∂(ν : Measure X),
      ProbabilityMeasure.continuous_integral f⟩
    (2 * ‖f‖) fun ν₁ ν₂ ↦ by
      have h1 : ‖∫ x, f x ∂(ν₁ : Measure X)‖ ≤ ‖f‖ := f.norm_integral_le_norm (ν₁ : Measure X)
      have h2 : ‖∫ x, f x ∂(ν₂ : Measure X)‖ ≤ ‖f‖ := f.norm_integral_le_norm (ν₂ : Measure X)
      calc dist (∫ x, f x ∂(ν₁ : Measure X)) (∫ x, f x ∂(ν₂ : Measure X))
          ≤ ‖∫ x, f x ∂(ν₁ : Measure X)‖ + ‖∫ x, f x ∂(ν₂ : Measure X)‖ :=
            dist_le_norm_add_norm _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add h1 h2
        _ = 2 * ‖f‖ := (two_mul _).symm

/-- Nonnegative Lebesgue integration of a bounded continuous function against
`ProbabilityMeasure.barycenterProbMeasure`. -/
theorem lintegral_barycenterProbMeasure_nnreal (Γ : ProbabilityMeasure (ProbabilityMeasure X))
    (f : X →ᵇ ℝ≥0) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂(barycenterProbMeasure Γ : Measure X) =
      ∫⁻ ν : ProbabilityMeasure X, (∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure X)) ∂(Γ : Measure _) := by
  rw [coe_barycenterProbMeasure]
  exact Measure.lintegral_barycenterMeasure (Γ : Measure _) f.measurable_coe_ennreal_comp

private lemma integral_barycenterProbMeasure_nnreal [OpensMeasurableSpace (ProbabilityMeasure X)]
    (Γ : ProbabilityMeasure (ProbabilityMeasure X)) (g : X →ᵇ ℝ≥0) :
    ∫ x, (g x : ℝ) ∂(barycenterProbMeasure Γ : Measure X) =
      ∫ ν : ProbabilityMeasure X, (∫ x, (g x : ℝ) ∂(ν : Measure X)) ∂(Γ : Measure _) := by
  rw [← g.toReal_lintegral_coe_eq_integral (barycenterProbMeasure Γ : Measure X),
    lintegral_barycenterProbMeasure_nnreal]
  have hEq : (fun ν : ProbabilityMeasure X ↦ ∫⁻ x, (g x : ℝ≥0∞) ∂(ν : Measure X)) =
      fun ν : ProbabilityMeasure X ↦ ((lintegralTestBCNN g ν : ℝ≥0) : ℝ≥0∞) := by
    funext ν
    simp only [lintegralTestBCNN, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
      FiniteMeasure.testAgainstNN, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    exact (ENNReal.coe_toNNReal (g.lintegral_lt_top_of_nnreal (ν : Measure X)).ne).symm
  rw [hEq, (lintegralTestBCNN g).toReal_lintegral_coe_eq_integral (Γ : Measure _)]
  refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_)
  dsimp only
  rw [← g.toReal_lintegral_coe_eq_integral (ν : Measure X)]
  simp [lintegralTestBCNN, FiniteMeasure.testAgainstNN, ENNReal.toReal]

private lemma integrable_integral_nnreal [OpensMeasurableSpace (ProbabilityMeasure X)]
    (Γ : ProbabilityMeasure (ProbabilityMeasure X)) (g : X →ᵇ ℝ≥0) :
    Integrable (fun ν : ProbabilityMeasure X ↦
      ∫ x, (g x : ℝ) ∂(ν : Measure X)) (Γ : Measure _) := by
  have hEq : (fun ν : ProbabilityMeasure X ↦ ∫ x, (g x : ℝ) ∂(ν : Measure X)) =
      fun ν : ProbabilityMeasure X ↦ (lintegralTestBCNN g ν : ℝ) := by
    funext ν
    rw [← g.toReal_lintegral_coe_eq_integral (ν : Measure X)]
    simp [lintegralTestBCNN, FiniteMeasure.testAgainstNN, ENNReal.toReal]
  rw [hEq]
  exact BoundedContinuousFunction.integrable_of_nnreal (Γ : Measure _) (lintegralTestBCNN g)

/-- Bochner integration of a bounded continuous function $f : X \to_b \mathbb{R}$ against
`ProbabilityMeasure.barycenterProbMeasure` equals the iterated integral over $\Gamma$. -/
theorem integral_barycenterProbMeasure [OpensMeasurableSpace (ProbabilityMeasure X)]
    (Γ : ProbabilityMeasure (ProbabilityMeasure X)) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(barycenterProbMeasure Γ : Measure X) =
      ∫ ν : ProbabilityMeasure X, (∫ x, f x ∂(ν : Measure X)) ∂(Γ : Measure _) := by
  rw [f.integral_eq_integral_nnrealPart_sub (barycenterProbMeasure Γ : Measure X),
    integral_barycenterProbMeasure_nnreal, integral_barycenterProbMeasure_nnreal,
    ← integral_sub (integrable_integral_nnreal Γ f.nnrealPart)
      (integrable_integral_nnreal Γ (-f).nnrealPart)]
  exact integral_congr_ae (Eventually.of_forall fun ν ↦
    (f.integral_eq_integral_nnrealPart_sub (ν : Measure X)).symm)

/-- The barycenter map $\Gamma \mapsto \mathrm{barycenter}(\Gamma)$ from
`ProbabilityMeasure (ProbabilityMeasure X)` to `ProbabilityMeasure X` is continuous for the
weak topologies. -/
@[fun_prop]
theorem continuous_barycenterProbMeasure [OpensMeasurableSpace (ProbabilityMeasure X)] :
    Continuous (barycenterProbMeasure (X := X)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hEq : (fun Γ : ProbabilityMeasure (ProbabilityMeasure X) ↦
      ∫ x, f x ∂(barycenterProbMeasure Γ : Measure X)) =
      fun Γ : ProbabilityMeasure (ProbabilityMeasure X) ↦
        ∫ ν, (integralTestBCF f ν) ∂(Γ : Measure _) := by
    funext Γ; rw [integral_barycenterProbMeasure Γ f]; rfl
  rw [hEq]
  exact ProbabilityMeasure.continuous_integral (integralTestBCF f)

/-- Open-neighborhood concentration stability of the barycenter: every weak neighborhood $U$ of
$\rho \in \mathcal{P}(X)$ contains an open neighborhood $V$ of $\rho$ such that every
$\Gamma \in \mathcal{P}(\mathcal{P}(X))$ concentrated on $V$ ($\Gamma(V^{\mathrm{c}}) = 0$)
has barycenter in $U$. -/
theorem exists_isOpen_barycenter_mem_of_mem_nhds [OpensMeasurableSpace (ProbabilityMeasure X)]
    {ρ : ProbabilityMeasure X} {U : Set (ProbabilityMeasure X)} (hU : U ∈ 𝓝 ρ) :
    ∃ V : Set (ProbabilityMeasure X), IsOpen V ∧ ρ ∈ V ∧ V ⊆ U ∧
      ∀ Γ : ProbabilityMeasure (ProbabilityMeasure X),
        (Γ : Measure (ProbabilityMeasure X)) Vᶜ = 0 → barycenterProbMeasure Γ ∈ U := by
  let Φ : ProbabilityMeasure X → (X →ᵇ ℝ≥0) → ℝ≥0 := fun ν ↦ ν.toWeakDualBCNN
  have hΦ : IsInducing Φ :=
    (IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (X →ᵇ ℝ≥0) ↦ (φ : (X →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
      (IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := X)) rfl).comp
        (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).isInducing
  obtain ⟨W, hW_sub, hW_open, hρW⟩ := mem_nhds_iff.mp hU
  obtain ⟨O, hO_open, hOW⟩ := hΦ.isOpen_iff.mp hW_open
  have hρO : Φ ρ ∈ O := by rw [← mem_preimage, hOW]; exact hρW
  obtain ⟨I, u, hu, hIuO⟩ := isOpen_pi_iff.mp hO_open (Φ ρ) hρO
  choose ε hε hε_sub using fun f (hf : f ∈ I) ↦ Metric.isOpen_iff.mp (hu f hf).1 (Φ ρ f) (hu f hf).2
  let V : Set (ProbabilityMeasure X) :=
    ⋂ f : I, {ν : ProbabilityMeasure X | dist (ν.toWeakDualBCNN f.val) (ρ.toWeakDualBCNN f.val) <
      ε f.val f.property / 2}
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun f ↦ isOpen_lt
    (continuous_dist.comp ((ProbabilityMeasure.continuous_testAgainstNN_eval f.val).prodMk
      continuous_const)) continuous_const
  have hρV : ρ ∈ V := mem_iInter.mpr fun f ↦ by
    simp only [mem_ofPred_eq, dist_self]; exact half_pos (hε f.val f.property)
  have hV_sub_W : V ⊆ W := fun ν hν ↦ by
    rw [← hOW]; refine hIuO fun f hf ↦ hε_sub f hf ?_
    exact (mem_iInter.mp hν ⟨f, hf⟩).trans (half_lt_self (hε f hf))
  refine ⟨V, hV_open, hρV, hV_sub_W.trans hW_sub, fun Γ hΓ ↦ hW_sub ?_⟩
  rw [← hOW]
  refine hIuO fun f hf ↦ hε_sub f hf ?_
  rw [Metric.mem_ball, NNReal.dist_eq]
  have hcast : ∀ ν : ProbabilityMeasure X,
      (ν.toWeakDualBCNN f : ℝ) = ∫ x, (f x : ℝ) ∂(ν : Measure X) := fun ν ↦ by
    rw [← f.toReal_lintegral_coe_eq_integral (ν : Measure X)]
    simp [ProbabilityMeasure.toWeakDualBCNN_apply, ENNReal.toReal]
  rw [hcast, hcast, integral_barycenterProbMeasure_nnreal Γ f]
  have hmem : ∀ᵐ ν ∂(Γ : Measure (ProbabilityMeasure X)), ν ∈ V :=
    (mem_ae_iff (μ := (Γ : Measure (ProbabilityMeasure X))) (s := V)).mpr hΓ
  have hae : ∀ᵐ (ν : ProbabilityMeasure X) ∂(Γ : Measure (ProbabilityMeasure X)),
      |(∫ x, (f x : ℝ) ∂(ν : Measure X)) - (∫ x, (f x : ℝ) ∂(ρ : Measure X))| ≤ ε f hf / 2 :=
    hmem.mono fun ν hν ↦ by
      have hlt : dist (ν.toWeakDualBCNN f) (ρ.toWeakDualBCNN f) < ε f hf / 2 :=
        mem_iInter.mp hν ⟨f, hf⟩
      rw [NNReal.dist_eq, hcast, hcast] at hlt
      exact hlt.le
  have hint : Integrable (fun ν : ProbabilityMeasure X ↦
      (∫ x, (f x : ℝ) ∂(ν : Measure X)) - (∫ x, (f x : ℝ) ∂(ρ : Measure X))) (Γ : Measure _) :=
    (integrable_integral_nnreal Γ f).sub (integrable_const _)
  have hsub : (∫ ν : ProbabilityMeasure X, (∫ x, (f x : ℝ) ∂(ν : Measure X)) ∂(Γ : Measure _)) -
      (∫ x, (f x : ℝ) ∂(ρ : Measure X)) =
      ∫ ν : ProbabilityMeasure X,
        ((∫ x, (f x : ℝ) ∂(ν : Measure X)) - (∫ x, (f x : ℝ) ∂(ρ : Measure X)))
        ∂(Γ : Measure _) := by
    rw [integral_sub (integrable_integral_nnreal Γ f) (integrable_const _), integral_const]
    simp
  rw [hsub]
  calc |∫ ν : ProbabilityMeasure X,
          ((∫ x, (f x : ℝ) ∂(ν : Measure X)) - (∫ x, (f x : ℝ) ∂(ρ : Measure X)))
          ∂(Γ : Measure _)|
      ≤ ∫ ν : ProbabilityMeasure X,
          |(∫ x, (f x : ℝ) ∂(ν : Measure X)) - (∫ x, (f x : ℝ) ∂(ρ : Measure X))|
          ∂(Γ : Measure _) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ProbabilityMeasure X, ε f hf / 2 ∂(Γ : Measure _) :=
        integral_mono_ae hint.abs (integrable_const _) hae
    _ = ε f hf / 2 := by simp
    _ < ε f hf := half_lt_self (hε f hf)

end WeakTopology

/-! ### Part 4: Non-Vacuity and Separation Witness on `Bool` -/

section Witnesses

/-- Non-vacuity and separation witness on `Bool`: the uniform mixture
$\frac{1}{2} \delta_{\delta_{\mathrm{false}}} + \frac{1}{2} \delta_{\delta_{\mathrm{true}}}$
has barycenter $\frac{1}{2} \delta_{\mathrm{false}} + \frac{1}{2} \delta_{\mathrm{true}} \ne
\delta_{\mathrm{false}}$. -/
theorem barycenterProbMeasure_bool_witness :
    let δ₀ : ProbabilityMeasure Bool := diracProba false
    let δ₁ : ProbabilityMeasure Bool := diracProba true
    let Γ : ProbabilityMeasure (ProbabilityMeasure Bool) :=
      ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac δ₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac δ₁, by
        refine ⟨?_⟩
        simp only [add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (mem_univ _), mul_one]
        exact ENNReal.inv_two_add_inv_two⟩
    (barycenterProbMeasure Γ : Measure Bool) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true ∧
      barycenterProbMeasure Γ ≠ δ₀ := by
  intro δ₀ δ₁ Γ
  have hEq : (barycenterProbMeasure Γ : Measure Bool) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := by
    rw [coe_barycenterProbMeasure]
    change Measure.barycenterMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac δ₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac δ₁) = _
    rw [Measure.barycenterMeasure_add, Measure.barycenterMeasure_smul,
      Measure.barycenterMeasure_smul, Measure.barycenterMeasure_dirac,
      Measure.barycenterMeasure_dirac]
    rfl
  refine ⟨hEq, fun h ↦ ?_⟩
  have hfalse := congrArg (fun ν : ProbabilityMeasure Bool ↦ (ν : Measure Bool) {false}) h
  rw [hEq] at hfalse
  simp only [add_apply, smul_apply, smul_eq_mul, δ₀, diracProba,
    ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (mem_singleton _),
    Set.indicator_of_notMem (by simp : true ∉ ({false} : Set Bool)),
    Pi.one_apply, mul_one, mul_zero, add_zero] at hfalse
  exact absurd hfalse (by norm_num)

end Witnesses

end ProbabilityMeasure

end MeasureTheory
