module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import PaperLib.Probability.VariationalSPDE.CylindricalIntegral

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization

/-!
# Strong Solutions of Multidimensional Itô SDEs, Carathéodory Predictability, and Radial Clamping

This module defines the canonical strong-solution predicates for finite-dimensional Itô stochastic
differential equations on `EuclideanSpace ℝ ι` driven by a finite family of independent filtered
Brownian motions (`ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`) over raw filtrations `ℱ`
via their ambient null augmentation `ℱ.ambientNullAugmentation P`:

1. **Strong Itô SDE solutions (`IsLocalStrongItoSDESolutionOn`, `IsLocalStrongItoSDESolution`)**:
   sample-path continuous, `(ℱ.ambientNullAugmentation P)`-adapted processes solving
   `X t ω i = ξ ω i + ∫ s in [0, t], b s (X s ω) i + ∑ j, ∫ s in [0, t], σ s (X s ω) i j dB_s^j`
   simultaneously for all `t` (`t ≤ T` or `t: ℝ≥0`) and `i: ι` outside one `P`-null set, with
   complete `_def`/`_iff`/projection API, bridges between `localItoIntegral` and `L²` `itoIntegral`,
   and `TauCeti.nnvolume` drift integral conversions for Itô-formula compatibility.
2. **Carathéodory predictability and integrability helpers**:
   `isStronglyPredictable_comp_caratheodory`, pathwise drift `IntegrableOn` and diffusion
   `LocallyBrownianIntegrable` under local boundedness on balls, `BrownianIntegrable` under
   `HasContinuousSupMoment` and linear growth, and `localItoIntegral_congr_on_Iic`.
3. **Hilbert-space radial clamping (`ProbabilityTheory.clampBall`)**:
   nonexpansiveness (`norm_clampBall_sub_le`), norm contraction (`norm_clampBall_le_norm`), and
   interior fixed-point identity (`clampBall_eq_self`).
4. **Domain-authentic `[Nontrivial]` witnesses**:
   `exists_strongItoSDESolution_nontrivial_witness` on canonical multidimensional Wiener path space.

## Main declarations

* `ProbabilityTheory.IsLocalStrongItoSDESolutionOn`,
  `ProbabilityTheory.isLocalStrongItoSDESolutionOn_def`,
  `ProbabilityTheory.isLocalStrongItoSDESolutionOn_iff`
* `ProbabilityTheory.IsLocalStrongItoSDESolution`,
  `ProbabilityTheory.isLocalStrongItoSDESolution_def`,
  `ProbabilityTheory.isLocalStrongItoSDESolution_iff`
* `ProbabilityTheory.IsLocalStrongItoSDESolution.toOn`,
  `ProbabilityTheory.isLocalStrongItoSDESolution_of_forall_on`,
  `ProbabilityTheory.IsLocalStrongItoSDESolution.ae_eq_add_itoIntegral`,
  `ProbabilityTheory.isLocalStrongItoSDESolution_of_itoIntegral`,
  `ProbabilityTheory.IsLocalStrongItoSDESolution.congr_initial`
* `ProbabilityTheory.isStronglyPredictable_comp_caratheodory`,
  `ProbabilityTheory.clampBall_eq_self`, `ProbabilityTheory.norm_clampBall_sub_le`
* `ProbabilityTheory.exists_strongItoSDESolution_nontrivial_witness`

## Source correspondence

* Companion TeX (

.

## References

* A. Leroy, B. Leimkuhler, J. Latz, D. J. Higham, *Adaptive Stepsize Algorithms for Langevin
  Dynamics*, arXiv:2403.11993 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Strong Itô SDE Solution Predicates and API -/

section SolutionPredicates

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}

/-- Strong solution on a finite horizon `[0, T]` to the multidimensional Itô SDE
`dX_t = b(t, X_t) dt + σ(t, X_t) dB_t` with initial state `ξ` relative to the ambient null
augmentation `ℱ.ambientNullAugmentation P`.

Uses `localItoIntegral` alongside explicit pathwise Bochner integrability of `b` and
`LocallyBrownianIntegrable` of `σ`, so no a priori `L²` moment assumption on `ξ` or `X` is
required; whenever `σ` is `BrownianIntegrable` (e.g. under linear growth and `MemLp ξ 2 P`),
`IsLocalStrongItoSDESolutionOn.ae_eq_add_itoIntegral` upgrades the stochastic integral to
`itoIntegral`.
-/
def IsLocalStrongItoSDESolutionOn (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (ξ : Ω → EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop :=
  (∀ t ≤ T, StronglyMeasurable[(ℱ.ambientNullAugmentation P) t] (X t)) ∧
    (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T)) ∧
    (∀ (i : ι) (j : κ), LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0)) ∧
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
      X t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
        ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω

/-- Definitional equality unfolding `ProbabilityTheory.IsLocalStrongItoSDESolutionOn`. -/
theorem isLocalStrongItoSDESolutionOn_def (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (ξ : Ω → EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    IsLocalStrongItoSDESolutionOn hB T ξ b σ X =
      ((∀ t ≤ T, StronglyMeasurable[(ℱ.ambientNullAugmentation P) t] (X t)) ∧
        (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T)) ∧
        (∀ (i : ι) (j : κ), LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
          (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0)) ∧
        ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
          X t ω i = ξ ω i +
            (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
            ∑ j : κ,
              (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
                (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω) := rfl

/-- Characterization of `ProbabilityTheory.IsLocalStrongItoSDESolutionOn`. -/
@[simp, grind =]
theorem isLocalStrongItoSDESolutionOn_iff {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} :
    IsLocalStrongItoSDESolutionOn hB T ξ b σ X ↔
      (∀ t ≤ T, StronglyMeasurable[(ℱ.ambientNullAugmentation P) t] (X t)) ∧
        (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T)) ∧
        (∀ (i : ι) (j : κ), LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
          (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0)) ∧
        ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
          X t ω i = ξ ω i +
            (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
            ∑ j : κ,
              (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
                (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω := Iff.rfl

/-- Global strong solution on `[0, ∞)` to the multidimensional Itô SDE
`dX_t = b(t, X_t) dt + σ(t, X_t) dB_t` with initial state `ξ` relative to the ambient null
augmentation `ℱ.ambientNullAugmentation P`. -/
def IsLocalStrongItoSDESolution (hB : IsFilteredIndepPreBrownian ℱ B P)
    (ξ : Ω → EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop :=
  StronglyAdapted (ℱ.ambientNullAugmentation P) X ∧
    (∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T)) ∧
    (∀ (i : ι) (j : κ), LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ σ s (X s ω) i j)) ∧
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : ι),
      X t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
        ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ σ s (X s ω') i j) t ω

/-- Definitional equality unfolding `ProbabilityTheory.IsLocalStrongItoSDESolution`. -/
theorem isLocalStrongItoSDESolution_def (hB : IsFilteredIndepPreBrownian ℱ B P)
    (ξ : Ω → EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    IsLocalStrongItoSDESolution hB ξ b σ X =
      (StronglyAdapted (ℱ.ambientNullAugmentation P) X ∧
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
        (∀ᵐ ω ∂P, ∀ T : ℝ≥0,
          IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T)) ∧
        (∀ (i : ι) (j : κ), LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
          (fun s ω ↦ σ s (X s ω) i j)) ∧
        ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : ι),
          X t ω i = ξ ω i +
            (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
            ∑ j : κ,
              (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
                (fun s ω' ↦ σ s (X s ω') i j) t ω) := rfl

/-- Characterization of `ProbabilityTheory.IsLocalStrongItoSDESolution`. -/
@[simp, grind =]
theorem isLocalStrongItoSDESolution_iff {hB : IsFilteredIndepPreBrownian ℱ B P}
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} :
    IsLocalStrongItoSDESolution hB ξ b σ X ↔
      StronglyAdapted (ℱ.ambientNullAugmentation P) X ∧
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
        (∀ᵐ ω ∂P, ∀ T : ℝ≥0,
          IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T)) ∧
        (∀ (i : ι) (j : κ), LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
          (fun s ω ↦ σ s (X s ω) i j)) ∧
        ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : ι),
          X t ω i = ξ ω i +
            (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
            ∑ j : κ,
              (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
                (fun s ω' ↦ σ s (X s ω') i j) t ω := Iff.rfl

section SolutionProjections

variable {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
  {ξ : Ω → EuclideanSpace ℝ ι}
  {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- Adaptedness projection from `IsLocalStrongItoSDESolutionOn`. -/
theorem IsLocalStrongItoSDESolutionOn.stronglyMeasurable
    (h : IsLocalStrongItoSDESolutionOn hB T ξ b σ X) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[(ℱ.ambientNullAugmentation P) t] (X t) := h.1 t ht

/-- Path continuity on `[0, T]` from `IsLocalStrongItoSDESolutionOn`. -/
theorem IsLocalStrongItoSDESolutionOn.continuousOn_path
    (h : IsLocalStrongItoSDESolutionOn hB T ξ b σ X) (ω : Ω) :
    ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T) := h.2.1 ω

/-- Pathwise drift integrability on `[0, T]` from `IsLocalStrongItoSDESolutionOn`. -/
theorem IsLocalStrongItoSDESolutionOn.ae_integrableOn_drift
    (h : IsLocalStrongItoSDESolutionOn hB T ξ b σ X) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T) := h.2.2.1

/-- Local Brownian integrability of the truncated diffusion from `IsLocalStrongItoSDESolutionOn`. -/
theorem IsLocalStrongItoSDESolutionOn.locallyBrownianIntegrable_diffusion
    (h : IsLocalStrongItoSDESolutionOn hB T ξ b σ X) (i : ι) (j : κ) :
    LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0) := h.2.2.2.1 i j

/-- Almost-sure integral identity from `IsLocalStrongItoSDESolutionOn`. -/
theorem IsLocalStrongItoSDESolutionOn.ae_eq_integral
    (h : IsLocalStrongItoSDESolutionOn hB T ξ b σ X) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
      X t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
        ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω := h.2.2.2.2

/-- Adaptedness projection from `IsLocalStrongItoSDESolution`. -/
theorem IsLocalStrongItoSDESolution.stronglyAdapted (h : IsLocalStrongItoSDESolution hB ξ b σ X) :
    StronglyAdapted (ℱ.ambientNullAugmentation P) X := h.1

/-- Everywhere sample-path continuity from `IsLocalStrongItoSDESolution`. -/
theorem IsLocalStrongItoSDESolution.continuous_path
    (h : IsLocalStrongItoSDESolution hB ξ b σ X) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ X t ω) := h.2.1 ω

/-- Pathwise drift integrability on every `[0, T]` from `IsLocalStrongItoSDESolution`. -/
theorem IsLocalStrongItoSDESolution.ae_integrableOn_drift
    (h : IsLocalStrongItoSDESolution hB ξ b σ X) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T) := h.2.2.1

/-- Local Brownian integrability of the diffusion from `IsLocalStrongItoSDESolution`. -/
theorem IsLocalStrongItoSDESolution.locallyBrownianIntegrable_diffusion
    (h : IsLocalStrongItoSDESolution hB ξ b σ X) (i : ι) (j : κ) :
    LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ σ s (X s ω) i j) := h.2.2.2.1 i j

/-- Almost-sure integral identity from `IsLocalStrongItoSDESolution`. -/
theorem IsLocalStrongItoSDESolution.ae_eq_integral (h : IsLocalStrongItoSDESolution hB ξ b σ X) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : ι),
      X t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
        ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ σ s (X s ω') i j) t ω := h.2.2.2.2

end SolutionProjections

end SolutionPredicates

/-! ### Helper Lemmas: Predictability, Continuity, Local Congruence, and Radial Clamping -/

section Helpers

/-- **Carathéodory predictability**: if `X` is strongly predictable relative to `ℱ`,
`f : ℝ≥0 → E → F` is strongly measurable in time for every fixed `x : E`, and `f t` is continuous
for every `t : ℝ≥0`, then `(t, ω) ↦ f t (X t ω)` is strongly predictable relative to `ℱ`. -/
theorem isStronglyPredictable_comp_caratheodory {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] {f : ℝ≥0 → E → F} {X : ℝ≥0 → Ω → E}
    (hf_meas : ∀ x : E, StronglyMeasurable (fun t : ℝ≥0 ↦ f t x))
    (hf_cont : ∀ t : ℝ≥0, Continuous (f t))
    (hX : IsStronglyPredictable ℱ X) :
    IsStronglyPredictable ℱ (fun t ω ↦ f t (X t ω)) := by
  let m : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hXu : StronglyMeasurable[m] (Function.uncurry X) := hX
  let un := hXu.approx
  refine @stronglyMeasurable_of_tendsto (ℝ≥0 × Ω) F ℕ m _ _ atTop _ _
    (fun n p ↦ f p.1 (un n p)) _ (fun n ↦ ?_) ?_
  · let mR : MeasurableSpace (un n).range := ⊤
    let : MeasurableSpace (ℝ≥0 × Ω) := m
    let : MeasurableSpace (un n).range := mR
    have : MeasurableSingletonClass (un n).range := ⟨fun _ ↦ trivial⟩
    have : Countable (un n).range := Finset.countable_toSet _
    have hunc : StronglyMeasurable[mR.prod m]
        (Function.uncurry fun (v : (un n).range) (p : ℝ≥0 × Ω) ↦ f p.1 v.val) :=
      @stronglyMeasurable_uncurry_of_countable _ _ _ mR _ _ m _ _ fun v ↦
        (hf_meas v.val).comp_measurable ℱ.measurable_fst_predictable
    have hpair : Measurable (fun p : ℝ≥0 × Ω ↦
        ((⟨un n p, SimpleFunc.mem_range_self _ _⟩ : (un n).range), p)) := by
      refine Measurable.prodMk ?_ measurable_id
      intro S _
      have heq : (fun p : ℝ≥0 × Ω ↦ (⟨un n p, SimpleFunc.mem_range_self _ _⟩ :
          (un n).range)) ⁻¹' S = ⋃ v ∈ (un n).range, ⋃ (_ : ∃ h, ⟨v, h⟩ ∈ S), un n ⁻¹' {v} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun hp ↦ ⟨un n p, SimpleFunc.mem_range_self _ _, ⟨_, hp⟩, rfl⟩,
          fun ⟨v, _, ⟨_, hvp⟩, hpv⟩ ↦ by subst hpv; exact hvp⟩
      rw [heq]
      exact MeasurableSet.biUnion (un n).range.countable_toSet fun v _ ↦
        MeasurableSet.iUnion fun _ ↦ (un n).measurableSet_fiber v
    exact hunc.comp_measurable hpair
  · rw [tendsto_pi_nhds]
    intro p
    exact ((hf_cont p.1).tendsto (X p.1 p.2)).comp (hXu.tendsto_approx p)

/-- Truncating a strongly predictable real process outside `[0, T]` preserves strong
predictability. -/
theorem IsStronglyPredictable.ite_le_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then H s ω else 0) :=
  hH.measurable.isStronglyPredictable_ite_zero (measurableSet_Iic (a := T))

/-- Truncating a `BrownianIntegrable` process outside `[0, T]` preserves `BrownianIntegrable`. -/
theorem BrownianIntegrable.ite_le_const_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then H s ω else 0) := by
  have hp := IsStronglyPredictable.ite_le_const hH.isStronglyPredictable T
  refine ⟨hp, fun R ↦ ?_⟩
  have hsm : AEStronglyMeasurable
      (Function.uncurry fun s (ω : Ω) ↦ if s ≤ T then H s ω else 0)
      (((volume.restrict (Ioc 0 (R : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) :=
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (hH.memLp R).mono hsm (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  by_cases hs : s ≤ T <;> simp [hs]

/-- Stopping an `Iic T`-adapted continuous process at `T` produces an everywhere continuous,
strongly predictable process on `[0, ∞)` agreeing with `X` on `[0, T]`. -/
theorem isStronglyPredictable_stopAt {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {T : ℝ≥0} {X : ℝ≥0 → Ω → E}
    (hX_sm : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (hX_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) :
    IsStronglyPredictable ℱ (fun t ω ↦ X (min t T) ω) := by
  have had : StronglyAdapted ℱ (fun t ω ↦ X (min t T) ω) := fun t ↦
    (hX_sm (min t T) (min_le_right t T)).mono (ℱ.mono (min_le_left t T))
  have hc : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X (min t T) ω) := fun ω ↦
    (hX_cont ω).comp_continuous (continuous_id.min continuous_const) fun t ↦ min_le_right t T
  exact had.isStronglyPredictable_of_continuous hc

/-- **Uniform-on-`[0, T]` local congruence for `localItoIntegral`**: if two
`LocallyBrownianIntegrable` integrands agree on `Ioc 0 T` for `P`-a.e. `ω`, then their
`localItoIntegral` processes agree simultaneously for all `t ≤ T` outside a single `P`-null set.
-/
theorem localItoIntegral_congr_on_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H₁ H₂ : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH₁ : LocallyBrownianIntegrable ℱ P H₁) (hH₂ : LocallyBrownianIntegrable ℱ P H₂)
    {T : ℝ≥0} (heq : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T, H₁ s ω = H₂ s ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, hW.localItoIntegral H₁ t ω = hW.localItoIntegral H₂ t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : Nonempty (Set.Iic T) := (Set.nonempty_Iic (a := T)).to_subtype
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  have hzero_q : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (∀ s ∈ Set.Ioc 0 (q n : ℝ≥0), (H₁ - H₂) s ω = 0) →
        hW.localItoIntegral (H₁ - H₂) (q n : ℝ≥0) ω = 0 :=
    fun n ↦ hW.localItoIntegral_eq_zero_on_event_ae hc (hH₁.sub hH₂) (q n : ℝ≥0)
  filter_upwards [heq, ae_all_iff.mpr hzero_q,
    hW.ae_continuous_localItoIntegral hc (hH₁.sub hH₂),
    hW.localItoIntegral_sub_indist hc hH₁ hH₂]
    with ω hω hzq hcont hsub t ht
  have hsub_t := hsub t
  dsimp only [Pi.sub_apply] at hsub_t
  have hvanish_q (n : ℕ) : hW.localItoIntegral (H₁ - H₂) (q n : ℝ≥0) ω = 0 := by
    refine hzq n fun s hs ↦ ?_
    have hsT : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans (q n).property⟩
    simpa [Pi.sub_apply, sub_eq_zero] using hω s hsT
  have hvanish_t : hW.localItoIntegral (H₁ - H₂) t ω = 0 := by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hq_dense ⟨t, ht⟩)
    have hlim_sub : Tendsto (fun k ↦ (u k : ℝ≥0)) atTop (𝓝 t) :=
      (continuous_subtypeVal.tendsto ⟨t, ht⟩).comp hu_lim
    have hlim : Tendsto (fun k ↦ hW.localItoIntegral (H₁ - H₂) (u k : ℝ≥0) ω) atTop
        (𝓝 (hW.localItoIntegral (H₁ - H₂) t ω)) :=
      (hcont.tendsto t).comp hlim_sub
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ by
      obtain ⟨n, hn⟩ := hu_mem k
      exact (hn ▸ hvanish_q n).symm)
  linarith

private lemma norm_le_sSup_image_Iic {E : Type*} [NormedAddCommGroup E] {T t : ℝ≥0}
    {f : ℝ≥0 → E} (ht : t ≤ T) (hcont : ContinuousOn f (Set.Iic T)) :
    ‖f t‖ ≤ sSup ((fun s : ℝ≥0 ↦ ‖f s‖) '' Set.Iic T) := by
  have hcomp : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
  have hbdd : BddAbove ((fun s : ℝ≥0 ↦ ‖f s‖) '' Set.Iic T) :=
    (hcomp.image_of_continuousOn (continuous_norm.comp_continuousOn hcont)).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ ht)

/-- Pathwise Carathéodory drift integrability on `[0, T]` when `b` is locally bounded on balls
over `[0, T]` and `X` is `Iic T`-adapted and path-continuous. -/
theorem integrableOn_drift_of_continuousOn {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hb_meas : ∀ x : EuclideanSpace ℝ ι, Measurable (fun t : ℝ≥0 ↦ b t x))
    (hb_cont : ∀ t ≤ T, Continuous (b t))
    (hb_loc_bdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ‖b t x‖ ≤ M)
    (hX_sm : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (hX_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) (ω : Ω) :
    IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T) := by
  let bT : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun s x ↦ if s ≤ T then b s x else 0
  have hbT_meas : ∀ x, StronglyMeasurable (fun s : ℝ≥0 ↦ bT s x) := fun x ↦
    ((hb_meas x).ite measurableSet_Iic measurable_const).stronglyMeasurable
  have hbT_cont : ∀ s : ℝ≥0, Continuous (bT s) := fun s ↦ by
    by_cases hs : s ≤ T
    · simp only [bT, hs, ↓reduceIte]; exact hb_cont s hs
    · simp only [bT, hs, ↓reduceIte]; exact continuous_const
  have hX_pred := isStronglyPredictable_stopAt hX_sm hX_cont
  have hbX_pred := isStronglyPredictable_comp_caratheodory hbT_meas hbT_cont hX_pred
  have hsm_s : StronglyMeasurable (fun s : ℝ ↦ bT s.toNNReal (X (min s.toNNReal T) ω)) :=
    (hbX_pred.mono ℱ.predictable_le_prod).comp_measurable
      (continuous_real_toNNReal.measurable.prodMk measurable_const)
  have hsm_Icc : AEStronglyMeasurable (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω))
      (volume.restrict (Set.Icc 0 T)) := by
    refine hsm_s.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp only [bT, hsT, ↓reduceIte, min_eq_left hsT]
  let R : ℝ := sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)
  have hR_nn : 0 ≤ R := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  obtain ⟨M, _, hM⟩ := hb_loc_bdd R hR_nn
  refine (integrableOn_const (C := M) measure_Icc_lt_top.ne).mono' hsm_Icc ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hnorm_le : ‖X s.toNNReal ω‖ ≤ R := norm_le_sSup_image_Iic hsT (hX_cont ω)
  exact hM s.toNNReal hsT (X s.toNNReal ω) hnorm_le

/-- Pathwise Carathéodory `LocallyBrownianIntegrable` on `[0, T]` for
`if s ≤ T then σ s (X (min s T) ω) i j else 0` when `σ` is measurable in time and locally bounded
on balls over `[0, T]`. -/
theorem locallyBrownianIntegrable_diffusion_of_continuousOn {ι κ Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hσ_meas : ∀ x i j, Measurable (fun t : ℝ≥0 ↦ σ t x i j))
    (hσ_cont : ∀ t ≤ T, ∀ i j, Continuous (fun x ↦ σ t x i j))
    (hσ_loc_bdd : ∀ R : ℝ, 0 ≤ R →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ∀ i j, |σ t x i j| ≤ M)
    (hX_sm : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (hX_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) (i : ι) (j : κ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0) := by
  let σT : ℝ≥0 → EuclideanSpace ℝ ι → ℝ :=
    fun s x ↦ if s ≤ T then σ s x i j else 0
  have hσT_meas : ∀ x, StronglyMeasurable (fun s : ℝ≥0 ↦ σT s x) := fun x ↦
    ((hσ_meas x i j).ite measurableSet_Iic measurable_const).stronglyMeasurable
  have hσT_cont : ∀ s : ℝ≥0, Continuous (σT s) := fun s ↦ by
    by_cases hs : s ≤ T
    · simp only [σT, hs, ↓reduceIte]; exact hσ_cont s hs i j
    · simp only [σT, hs, ↓reduceIte]; exact continuous_const
  have hX_pred := isStronglyPredictable_stopAt hX_sm hX_cont
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ σT s (X (min s T) ω)) :=
    isStronglyPredictable_comp_caratheodory hσT_meas hσT_cont hX_pred
  have hpred' : IsStronglyPredictable ℱ
      (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0) := hpred
  refine ⟨hpred', .of_forall fun ω S ↦ ?_⟩
  let R : ℝ := sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)
  have hR_nn : 0 ≤ R := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  obtain ⟨M, hM_nn, hM⟩ := hσ_loc_bdd R hR_nn
  have hmeas_w : StronglyMeasurable
      (fun s : ℝ≥0 ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0) :=
    (hpred'.mono ℱ.predictable_le_prod).comp_measurable (measurable_id.prodMk measurable_const)
  have : IsFiniteMeasure ((volume.restrict (Set.Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
    exact ⟨by simp⟩
  refine (memLp_const M).mono hmeas_w.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hM_nn]
  by_cases hs : s ≤ T
  · simp only [hs, ↓reduceIte, min_eq_left]
    exact hM s hs (X s ω) (norm_le_sSup_image_Iic hs (hX_cont ω)) i j
  · simp only [hs, ↓reduceIte, abs_zero]; exact hM_nn

/-- Global Carathéodory `LocallyBrownianIntegrable` for `σ s (X s ω) i j` when `X` is strongly
adapted and path-continuous and `σ` is locally bounded on `[0, T] × closedBall 0 R`. -/
theorem locallyBrownianIntegrable_diffusion_of_continuous {ι κ Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hσ_meas : ∀ x i j, Measurable (fun t : ℝ≥0 ↦ σ t x i j))
    (hσ_cont : ∀ t : ℝ≥0, ∀ i j, Continuous (fun x ↦ σ t x i j))
    (hσ_loc_bdd : ∀ T : ℝ≥0, ∀ R : ℝ, 0 ≤ R →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ x, ‖x‖ ≤ R → ∀ i j, |σ t x i j| ≤ M)
    (hX_ad : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (i : ι) (j : κ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i j) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ σ s (X s ω) i j) :=
    isStronglyPredictable_comp_caratheodory (fun x ↦ (hσ_meas x i j).stronglyMeasurable)
      (fun t ↦ hσ_cont t i j) (hX_ad.isStronglyPredictable_of_continuous hX_cont)
  refine locallyBrownianIntegrable_iff_nat.mpr ⟨hpred, fun n ↦ ?_⟩
  have hloc := locallyBrownianIntegrable_diffusion_of_continuousOn (P := P) (T := (n : ℝ≥0))
    hσ_meas (fun t _ ↦ hσ_cont t) (hσ_loc_bdd n)
    (fun t _ ↦ hX_ad t) (fun ω ↦ (hX_cont ω).continuousOn) i j
  filter_upwards [hloc.ae_memLp] with ω hω
  have hmem := hω (n : ℝ≥0)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hmem
  rw [← NNReal.coe_zero, ← NNReal.coe_natCast n, Measure.comap_coe_nnreal_restrict_Ioc,
    ← nnvolume_def]
  refine hmem.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsn : s ≤ (n : ℝ≥0) := hs.2
  simp [hsn]

/-- Under `HasContinuousSupMoment ℱ P T 2 X` and linear growth of `σ` on `[0, T]`, the
horizon-truncated diffusion integrand belongs to `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_diffusion_of_hasContinuousSupMoment {ι κ Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hσ_meas : ∀ x i j, Measurable (fun t : ℝ≥0 ↦ σ t x i j))
    (hσ_cont : ∀ t ≤ T, ∀ i j, Continuous (fun x ↦ σ t x i j))
    {K : ℝ} (hK : 0 ≤ K)
    (hσ_growth : ∀ t ≤ T, ∀ x, ∀ i j, |σ t x i j| ≤ K * (1 + ‖x‖))
    (hX : HasContinuousSupMoment ℱ P T 2 X) (i : ι) (j : κ) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0) := by
  have hloc := locallyBrownianIntegrable_diffusion_of_continuousOn (P := P) hσ_meas hσ_cont
    (fun R hR ↦ ⟨K * (1 + R), mul_nonneg hK (by linarith), fun t ht x hx i' j' ↦
      (hσ_growth t ht x i' j').trans (mul_le_mul_of_nonneg_left (by linarith) hK)⟩)
    (fun t ht ↦ hX.stronglyAdapted ht) hX.continuousOn_path i j
  refine ⟨hloc.isStronglyPredictable, fun R ↦ ?_⟩
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)
  have hS_lp : MemLp (fun ω ↦ K * (1 + S ω)) 2 P :=
    ((memLp_const (1 : ℝ)).add hX.memLp_sSup_norm).const_mul K
  have hS_prod : MemLp (fun q : ℝ≥0 × Ω ↦ K * (1 + S q.2)) 2
      (((volume.restrict (Set.Ioc 0 (R : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) := by
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) R)) := ⟨by simp⟩
    exact hS_lp.comp_snd _
  have hsm : AEStronglyMeasurable
      (Function.uncurry fun s (ω : Ω) ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0)
      (((volume.restrict (Set.Ioc 0 (R : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) :=
    (hloc.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine hS_prod.mono hsm (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  have hS_nn : 0 ≤ S ω := Real.sSup_nonneg (s := (fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)
    fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hK (by linarith))]
  by_cases hs : s ≤ T
  · simp only [hs, ↓reduceIte, min_eq_left]
    exact (hσ_growth s hs (X s ω) i j).trans (mul_le_mul_of_nonneg_left
      (by linarith [norm_le_sSup_image_Iic hs (hX.continuousOn_path ω)]) hK)
  · simp only [hs, ↓reduceIte, abs_zero]
    exact mul_nonneg hK (by linarith)

/-- Global `BrownianIntegrable` of `σ s (X s ω) i j` when `HasContinuousSupMoment ℱ P T 2 X`
and linear growth of `σ` hold on every finite horizon `[0, T]`. -/
theorem brownianIntegrable_diffusion_of_forall_hasContinuousSupMoment {ι κ Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hσ_meas : ∀ x i j, Measurable (fun t : ℝ≥0 ↦ σ t x i j))
    (hσ_cont : ∀ t : ℝ≥0, ∀ i j, Continuous (fun x ↦ σ t x i j))
    (hσ_growth : ∀ T : ℝ≥0, ∃ K ≥ 0, ∀ t ≤ T, ∀ x, ∀ i j, |σ t x i j| ≤ K * (1 + ‖x‖))
    (hX_ad : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hX_sup : ∀ T : ℝ≥0, HasContinuousSupMoment ℱ P T 2 X) (i : ι) (j : κ) :
    BrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i j) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ σ s (X s ω) i j) :=
    isStronglyPredictable_comp_caratheodory (fun x ↦ (hσ_meas x i j).stronglyMeasurable)
      (fun t ↦ hσ_cont t i j) (hX_ad.isStronglyPredictable_of_continuous hX_cont)
  refine ⟨hpred, fun T ↦ ?_⟩
  obtain ⟨K, hK, hKg⟩ := hσ_growth T
  have hbi := brownianIntegrable_diffusion_of_hasContinuousSupMoment hσ_meas
    (fun t _ ↦ hσ_cont t) hK hKg (hX_sup T) i j
  have hmem := hbi.memLp T
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hmem ⊢
  refine hmem.ae_eq ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with ⟨s, ω⟩ hs
  dsimp only [Function.uncurry]
  have hsT : s ≤ T := hs.2
  simp [hsT]

/-- Interior fixed-point identity for `ProbabilityTheory.clampBall`. -/
theorem clampBall_eq_self {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℝ} {x : H} (hx : ‖x‖ ≤ r) : clampBall r x = x := by
  simp [clampBall_def, hx]

private lemma inner_clampBall_sub_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (a w : E) (hw : ‖w‖ ≤ r) :
    0 ≤ ⟪a - clampBall r a, clampBall r a - w⟫_ℝ := by
  by_cases ha : ‖a‖ ≤ r
  · simp [clampBall_eq_self ha]
  · have ha_pos : 0 < ‖a‖ := hr.trans (lt_of_not_ge ha)
    have hca : clampBall r a = (r / ‖a‖) • a := by simp [clampBall_def, ha]
    have hcoef : 0 < 1 - r / ‖a‖ := sub_pos.mpr ((div_lt_one ha_pos).mpr (lt_of_not_ge ha))
    have hdiff : a - clampBall r a = (1 - r / ‖a‖) • a := by rw [hca, sub_smul, one_smul]
    have hnorm_ca : ‖clampBall r a‖ = r := by
      rw [hca, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le ha_pos.le),
        div_mul_cancel₀ _ ha_pos.ne']
    have hin : ⟪a, clampBall r a - w⟫_ℝ = (‖a‖ / r) * ⟪clampBall r a, clampBall r a - w⟫_ℝ := by
      rw [hca, real_inner_smul_left]
      field_simp [hr.ne', ha_pos.ne']
    have hin_nn : 0 ≤ ⟪clampBall r a, clampBall r a - w⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm_ca]
      have hcs : ⟪clampBall r a, w⟫_ℝ ≤ r * r :=
        (real_inner_le_norm _ _).trans (by rw [hnorm_ca]; exact mul_le_mul_of_nonneg_left hw hr.le)
      nlinarith
    rw [hdiff, real_inner_smul_left, hin]
    exact mul_nonneg hcoef.le (mul_nonneg (div_nonneg ha_pos.le hr.le) hin_nn)

/-- **1-Lipschitzness of radial ball clamping in real inner product spaces**: for `0 ≤ r`,
`‖clampBall r x - clampBall r y‖ ≤ ‖x - y‖`. -/
theorem norm_clampBall_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (x y : E) : ‖clampBall r x - clampBall r y‖ ≤ ‖x - y‖ := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hc0 (z : E) : clampBall 0 z = 0 := by
      rw [clampBall_def]; split_ifs with hz
      · exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg z))
      · simp
    simp [hc0]
  · let u : E := clampBall r x
    let v : E := clampBall r y
    have h1 := inner_clampBall_sub_nonneg hr_pos x v (norm_clampBall_le hr_pos.le y)
    have h2 := inner_clampBall_sub_nonneg hr_pos y u (norm_clampBall_le hr_pos.le x)
    have hsum : ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := by
      have hdecomp : ⟪x - y, u - v⟫_ℝ - ‖u - v‖ ^ 2 =
          ⟪x - u, u - v⟫_ℝ + ⟪y - v, v - u⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right]
        ring
      linarith
    have hcs : ⟪x - y, u - v⟫_ℝ ≤ ‖x - y‖ * ‖u - v‖ := real_inner_le_norm _ _
    by_cases huv : ‖u - v‖ = 0
    · rw [show clampBall r x - clampBall r y = u - v from rfl, huv]; exact norm_nonneg _
    · have huv_pos : 0 < ‖u - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm huv)
      exact le_of_mul_le_mul_right (by rw [← sq]; exact hsum.trans hcs) huv_pos

end Helpers

/-! ### Restriction, Patching, `nnvolume` Drift Bridge, and `itoIntegral` Bridges -/

section Bridges

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : κ → ℝ≥0 → Ω → ℝ}

/-- Restriction of a global `IsLocalStrongItoSDESolution` to any finite horizon `[0, T]`. -/
theorem IsLocalStrongItoSDESolution.toOn {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolution hB ξ b σ X) (T : ℝ≥0) :
    IsLocalStrongItoSDESolutionOn hB T ξ b σ X := by
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  have heq_fn (i : ι) (j : κ) :
      (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0) =
        fun s ω ↦ if s ≤ T then σ s (X s ω) i j else 0 := by
    ext s ω; by_cases hs : s ≤ T <;> simp [hs]
  have hloc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P
      (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0) := by
    rw [heq_fn i j]
    exact TauCeti.LocallyBrownianIntegrable.ite_le_const
      (hX.locallyBrownianIntegrable_diffusion i j) T
  have hcongr (i : ι) (j : κ) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω =
        (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ σ s (X s ω') i j) t ω := by
    refine localItoIntegral_congr_on_Iic (hB𝒢.coord_isFilteredPreBrownianReal j) (hcB j)
      (hloc i j) (hX.locallyBrownianIntegrable_diffusion i j) (.of_forall fun ω s hs ↦ ?_)
    have hsT : s ≤ T := hs.2
    simp [hsT]
  refine ⟨fun t _ ↦ hX.stronglyAdapted t, fun ω ↦ (hX.continuous_path ω).continuousOn,
    hX.ae_integrableOn_drift.mono fun ω hω ↦ hω T, hloc, ?_⟩
  filter_upwards [hX.ae_eq_integral, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcongr i j]
    with ω hω hc t ht i
  rw [hω t i]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hc i j t ht).symm

/-- Assembling a global `IsLocalStrongItoSDESolution` from horizon solutions on `[0, N]` for all
`N : ℕ`. -/
theorem isLocalStrongItoSDESolution_of_forall_on {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX_ad : StronglyAdapted (ℱ.ambientNullAugmentation P) X)
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hN : ∀ N : ℕ, IsLocalStrongItoSDESolutionOn hB N ξ b σ X) :
    IsLocalStrongItoSDESolution hB ξ b σ X := by
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB𝒢 := hB.ambientNullAugmentation
  have hloc (i : ι) (j : κ) : LocallyBrownianIntegrable 𝒢 P (fun s ω ↦ σ s (X s ω) i j) := by
    let Hₙ (n : ℕ) : ℝ≥0 → Ω → ℝ :=
      fun s ω ↦ if s ≤ (n : ℝ≥0) then σ s (X (min s (n : ℝ≥0)) ω) i j else 0
    have hpred : IsStronglyPredictable 𝒢 (fun s ω ↦ σ s (X s ω) i j) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      have hlim : (fun p : ℝ≥0 × Ω ↦ σ p.1 (X p.1 p.2) i j) =
          fun p ↦ limUnder atTop (fun n ↦ Hₙ n p.1 p.2) := by
        ext ⟨s, ω⟩
        obtain ⟨N, hNs⟩ := exists_nat_ge s
        refine (tendsto_const_nhds.congr'
          (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)).limUnder_eq.symm
        have hsn : s ≤ (n : ℝ≥0) := hNs.trans (Nat.cast_le.mpr hn)
        simp [Hₙ, hsn]
      rw [show (fun s ω ↦ σ s (X s ω) i j) = fun s ω ↦ limUnder atTop (fun n ↦ Hₙ n s ω) from
        funext fun s ↦ funext fun ω ↦ congrArg (fun f ↦ f (s, ω)) hlim]
      exact StronglyMeasurable.limUnder fun n ↦
          ((hN n).locallyBrownianIntegrable_diffusion i j).isStronglyPredictable
    refine locallyBrownianIntegrable_iff_nat.mpr ⟨hpred, fun n ↦ ?_⟩
    filter_upwards [((hN n).locallyBrownianIntegrable_diffusion i j).ae_memLp] with ω hω
    have hm := hω n
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm
    rw [← NNReal.coe_zero, ← NNReal.coe_natCast n, Measure.comap_coe_nnreal_restrict_Ioc,
      ← nnvolume_def]
    refine hm.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsn : s ≤ (n : ℝ≥0) := hs.2
    simp [hsn]
  have hcongr (N : ℕ) (i : ι) (j : κ) : ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0),
      (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral (fun s ω' ↦ σ s (X s ω') i j) t ω =
        (hB𝒢.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ if s ≤ (N : ℝ≥0) then σ s (X (min s N) ω') i j else 0) t ω := by
    refine localItoIntegral_congr_on_Iic (hB𝒢.coord_isFilteredPreBrownianReal j) (hcB j)
      (hloc i j) ((hN N).locallyBrownianIntegrable_diffusion i j) (.of_forall fun ω s hs ↦ ?_)
    have hsN : s ≤ (N : ℝ≥0) := hs.2
    simp [hsN]
  refine ⟨hX_ad, hX_cont, ?_, hloc, ?_⟩
  · filter_upwards [ae_all_iff.mpr fun N ↦ (hN N).ae_integrableOn_drift] with ω hω T
    obtain ⟨N, hTN⟩ := exists_nat_ge T
    exact (hω N).mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hTN))
  · filter_upwards [ae_all_iff.mpr fun N ↦ (hN N).ae_eq_integral,
      ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun i ↦
        ae_all_iff.mpr fun j ↦ hcongr N i j]
      with ω heq hc t i
    obtain ⟨N, hNt⟩ := exists_nat_ge t
    rw [heq N t hNt i]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (hc N i j t hNt).symm

/-- At `t = 0`, any `IsLocalStrongItoSDESolutionOn` agrees `P`-a.s. with the initial datum `ξ`. -/
theorem IsLocalStrongItoSDESolutionOn.eval_zero_ae_eq
    {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolutionOn hB T ξ b σ X) : X 0 =ᵐ[P] ξ := by
  have hI0 (i : ι) (j : κ) :
      (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) 0 =ᵐ[P] 0 :=
    (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_time_ae_eq
      (hcB j) (hX.locallyBrownianIntegrable_diffusion i j)
  filter_upwards [hX.ae_eq_integral, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hI0 i j]
    with ω hω h0
  ext i
  have h1 := hω 0 zero_le i
  rw [NNReal.coe_zero, Set.Icc_self, Measure.restrict_singleton, Real.volume_singleton,
    zero_smul, integral_zero_measure] at h1
  have hsum0 : ∑ j : κ,
      (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) 0 ω = 0 :=
    Finset.sum_eq_zero fun j _ ↦ h0 i j
  rw [hsum0, add_zero, add_zero] at h1
  exact h1

/-- At `t = 0`, any global `IsLocalStrongItoSDESolution` agrees `P`-a.s. with the initial datum
`ξ`. -/
theorem IsLocalStrongItoSDESolution.eval_zero_ae_eq {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolution hB ξ b σ X) : X 0 =ᵐ[P] ξ :=
  (hX.toOn hcB 0).eval_zero_ae_eq hcB

/-- Congruence of `IsLocalStrongItoSDESolutionOn` under `P`-a.e. agreement of initial
conditions. -/
theorem IsLocalStrongItoSDESolutionOn.congr_initial
    {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolutionOn hB T ξ₁ b σ X) (hξ : ξ₁ =ᵐ[P] ξ₂) :
    IsLocalStrongItoSDESolutionOn hB T ξ₂ b σ X :=
  ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, by
    filter_upwards [hX.ae_eq_integral, hξ] with ω hω hξω t ht i
    rw [hω t ht i, hξω]⟩

/-- Congruence of global `IsLocalStrongItoSDESolution` under `P`-a.e. agreement of initial
conditions. -/
theorem IsLocalStrongItoSDESolution.congr_initial {hB : IsFilteredIndepPreBrownian ℱ B P}
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolution hB ξ₁ b σ X) (hξ : ξ₁ =ᵐ[P] ξ₂) :
    IsLocalStrongItoSDESolution hB ξ₂ b σ X :=
  ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, by
    filter_upwards [hX.ae_eq_integral, hξ] with ω hω hξω t i
    rw [hω t i, hξω]⟩

/-- Congruence of `IsLocalStrongItoSDESolutionOn` under `P`-a.e. agreement of initial conditions and
`P`-indistinguishability of solutions when the diffusion composition is strongly predictable. -/
theorem IsLocalStrongItoSDESolutionOn.congr {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX₁ : IsLocalStrongItoSDESolutionOn hB T ξ₁ b σ X₁)
    (hξ : ξ₁ =ᵐ[P] ξ₂)
    (hX₂_sm : ∀ t ≤ T, StronglyMeasurable[(ℱ.ambientNullAugmentation P) t] (X₂ t))
    (hX₂_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X₂ t ω) (Set.Iic T))
    (hσ₂_pred : ∀ (i : ι) (j : κ), IsStronglyPredictable (ℱ.ambientNullAugmentation P)
      (fun s ω ↦ if s ≤ T then σ s (X₂ (min s T) ω) i j else 0))
    (hX_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω) :
    IsLocalStrongItoSDESolutionOn hB T ξ₂ b σ X₂ := by
  let hB𝒢 := hB.ambientNullAugmentation
  have hloc₂ (i : ι) (j : κ) : LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ if s ≤ T then σ s (X₂ (min s T) ω) i j else 0) := by
    refine (hX₁.locallyBrownianIntegrable_diffusion i j).congr (hσ₂_pred i j) ?_
    filter_upwards [hX_eq] with ω hω R
    exact .of_forall fun s ↦ by
      by_cases hs : s ≤ T
      · simp [hs, hω s hs]
      · simp [hs]
  have hcongr (i : ι) (j : κ) := localItoIntegral_congr_on_Iic
    (hB𝒢.coord_isFilteredPreBrownianReal j) (hcB j)
    (hX₁.locallyBrownianIntegrable_diffusion i j) (hloc₂ i j)
    (hX_eq.mono fun ω hω s hs ↦ by
      have hsT : s ≤ T := hs.2
      simp [hsT, hω s hsT])
  refine ⟨hX₂_sm, hX₂_cont, ?_, hloc₂, ?_⟩
  · filter_upwards [hX₁.ae_integrableOn_drift, hX_eq] with ω hbω hω
    refine hbω.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    dsimp only
    rw [hω s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
  · filter_upwards [hX₁.ae_eq_integral, hξ, hX_eq,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcongr i j]
      with ω hω hξω hXω hc t ht i
    rw [← hXω t ht, hω t ht i, hξω]
    have hint_eq : (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X₁ s.toNNReal ω) i) =
        ∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X₂ s.toNNReal ω) i :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [hXω s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)]
    rw [hint_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hc i j t ht

/-- Upgrade `localItoIntegral` to `itoIntegral` in `IsLocalStrongItoSDESolutionOn` whenever the
truncated diffusion coefficients belong to `BrownianIntegrable`. -/
theorem IsLocalStrongItoSDESolutionOn.ae_eq_add_itoIntegral {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolutionOn hB T ξ b σ X)
    (hσ_bi : ∀ (i : ι) (j : κ), BrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
      X t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
        ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω := by
  have hind (i : ι) (j : κ) :=
    (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j)
      |>.localItoIntegral_eq_itoIntegral_indist (hcB j) (hσ_bi i j)
  filter_upwards [hX.ae_eq_integral, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hind i j]
    with ω hω heq t ht i
  rw [hω t ht i]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ heq i j t

/-- Upgrade `localItoIntegral` to `itoIntegral` in global `IsLocalStrongItoSDESolution` whenever
`σ · (X · ·) i j` belongs to `BrownianIntegrable`. -/
theorem IsLocalStrongItoSDESolution.ae_eq_add_itoIntegral {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsLocalStrongItoSDESolution hB ξ b σ X)
    (hσ_bi : ∀ (i : ι) (j : κ), BrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ σ s (X s ω) i j)) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : ι),
      X t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
        ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ σ s (X s ω') i j) t ω := by
  have hind (i : ι) (j : κ) :=
    (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j)
      |>.localItoIntegral_eq_itoIntegral_indist (hcB j) (hσ_bi i j)
  filter_upwards [hX.ae_eq_integral, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hind i j]
    with ω hω heq t i
  rw [hω t i]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ heq i j t

/-- Reverse bridge from `itoIntegral` to `IsLocalStrongItoSDESolutionOn`. -/
theorem isLocalStrongItoSDESolutionOn_of_itoIntegral {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX_sm : ∀ t ≤ T, StronglyMeasurable[(ℱ.ambientNullAugmentation P) t] (X t))
    (hX_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T))
    (hb_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T))
    (hσ_bi : ∀ (i : ι) (j : κ), BrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ if s ≤ T then σ s (X (min s T) ω) i j else 0))
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : ι,
      X t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
        ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ if s ≤ T then σ s (X (min s T) ω') i j else 0) t ω) :
    IsLocalStrongItoSDESolutionOn hB T ξ b σ X := by
  have := hB.isProbabilityMeasure
  have hind (i : ι) (j : κ) :=
    (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j)
      |>.localItoIntegral_eq_itoIntegral_indist (hcB j) (hσ_bi i j)
  refine ⟨hX_sm, hX_cont, hb_int, fun i j ↦ (hσ_bi i j).locallyBrownianIntegrable, ?_⟩
  filter_upwards [heq, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hind i j]
    with ω hω hl t ht i
  rw [hω t ht i]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hl i j t).symm

/-- Reverse bridge from `itoIntegral` to global `IsLocalStrongItoSDESolution`. -/
theorem isLocalStrongItoSDESolution_of_itoIntegral {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {ξ : Ω → EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → ι → κ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX_ad : StronglyAdapted (ℱ.ambientNullAugmentation P) X)
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hb_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s : ℝ ↦ b s.toNNReal (X s.toNNReal ω)) (Set.Icc 0 T))
    (hσ_bi : ∀ (i : ι) (j : κ), BrownianIntegrable (ℱ.ambientNullAugmentation P) P
      (fun s ω ↦ σ s (X s ω) i j))
    (heq : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : ι),
      X t ω i = ξ ω i +
        (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal (X s.toNNReal ω) i) +
        ∑ j : κ, (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ σ s (X s ω') i j) t ω) :
    IsLocalStrongItoSDESolution hB ξ b σ X := by
  have := hB.isProbabilityMeasure
  have hind (i : ι) (j : κ) :=
    (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j)
      |>.localItoIntegral_eq_itoIntegral_indist (hcB j) (hσ_bi i j)
  refine ⟨hX_ad, hX_cont, hb_int, fun i j ↦ (hσ_bi i j).locallyBrownianIntegrable, ?_⟩
  filter_upwards [heq, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hind i j]
    with ω hω hl t i
  rw [hω t i]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (hl i j t).symm

private lemma map_coe_nnvolume_restrict_Iic (t : ℝ≥0) :
    (nnvolume.restrict (Set.Iic t)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Icc (0 : ℝ) t) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Icc (0 : ℝ) t = Set.Iic t := by
    ext s; simp
  have hsub : Set.Icc (0 : ℝ) (t : ℝ) ⊆ Set.Ici (0 : ℝ) := Set.Icc_subset_Ici_self
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Icc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub]

/-- Real Lebesgue integral on `Set.Icc (0 : ℝ) t` agrees with `TauCeti.nnvolume` integral on
`Set.Iic t`. -/
theorem setIntegral_Icc_real_eq_nnvolume_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) (t : ℝ≥0) :
    (∫ s in Set.Icc (0 : ℝ) t, f s.toNNReal) = ∫ s in Set.Iic t, f s ∂nnvolume := by
  rw [← map_coe_nnvolume_restrict_Iic t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp

/-- `IntegrableOn` equivalence between `Set.Icc (0 : ℝ) t` (under `volume`) and `Set.Iic t`
(under `TauCeti.nnvolume`). -/
theorem integrableOn_Icc_real_iff_nnvolume_Iic {E : Type*} [NormedAddCommGroup E]
    (f : ℝ≥0 → E) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ ↦ f s.toNNReal) (Set.Icc (0 : ℝ) t) ↔
      IntegrableOn f (Set.Iic t) nnvolume := by
  rw [IntegrableOn, IntegrableOn, ← map_coe_nnvolume_restrict_Iic t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  simp [Function.comp_def]

end Bridges

/-! ### Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- **Domain-authentic `[Nontrivial]` positive and negative witness** for
`ProbabilityTheory.IsLocalStrongItoSDESolution`: on the canonical 2-dimensional Wiener path space
`Ω = (Fin 2 → ℕ → C(unitInterval, ℝ))` equipped with `piGluedWienerMeasure (Fin 2)` and
`piGluedWienerProcess (Fin 2)`, the Brownian motion `X t ω = WithLp.toLp 2 (fun i ↦ B i t ω)` is
a nontrivial global strong solution to `dX_t = I₂ dB_t` (`ξ = 0`, `b = 0`, `σ = δ`), whereas the
constant process `1` fails `IsLocalStrongItoSDESolution` for `ξ = 0`, `b = 0`, `σ = 0`. -/
theorem exists_strongItoSDESolution_nontrivial_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P)
      (X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧
      IsLocalStrongItoSDESolution hB 0 0 (fun _ _ i j ↦ if i = j then (1 : ℝ) else 0) X₁ ∧
      ¬ IsLocalStrongItoSDESolution hB 0 0 0 X₂ := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : @Measure Ω mΩ := piGluedWienerMeasure (Fin 2)
  let B : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
  have hmeas : ∀ u : ℝ≥0, StronglyMeasurable (fun ω (i : Fin 2) ↦ B i u ω) := fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ B i u ω) hmeas
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  let X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ WithLp.toLp 2 (fun i ↦ B i t ω)
  let X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hcB : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω) :=
    (isBrownianVector_piGluedWienerProcess (Fin 2)).ae_continuous
  refine ⟨Ω, mΩ, P, ℱ, B, hB, X₁, X₂, inferInstance, ?_, ?_⟩
  · have hX₁_ad : StronglyAdapted (ℱ.ambientNullAugmentation P) X₁ := fun t ↦ by
      have hm_nat : StronglyMeasurable[ℱ t] (fun ω (i : Fin 2) ↦ B i t ω) :=
        Filtration.stronglyAdapted_natural hmeas t
      have hm_aug : StronglyMeasurable[(ℱ.ambientNullAugmentation P) t]
          (fun ω (i : Fin 2) ↦ B i t ω) :=
        hm_nat.mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t)
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_stronglyMeasurable hm_aug
    have hX₁_cont : ∀ ω, Continuous (fun t ↦ X₁ t ω) := fun ω ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ continuous_gluedWienerProcess (ω i))
    have hσ_bi (i j : Fin 2) : BrownianIntegrable (ℱ.ambientNullAugmentation P) P
        (fun _ _ ↦ if i = j then (1 : ℝ) else 0) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
    refine isLocalStrongItoSDESolution_of_itoIntegral hcB hX₁_ad hX₁_cont
      (.of_forall fun _ _ ↦ by simp) hσ_bi ?_
    have h1 (j : Fin 2) :=
      (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral_one_indist (hcB j)
    have h0 (j : Fin 2) :=
      (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).itoIntegral_zero_indist (hcB j)
    have hB0 (j : Fin 2) :=
      (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal j).eval_zero_ae_eq_zero
    filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h0, ae_all_iff.mpr hB0]
      with ω h1ω h0ω hB0ω t i
    simp only [X₁, Pi.zero_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      have hij : i ≠ j := hji.symm
      rw [show (fun s ω' ↦ if i = j then (1 : ℝ) else 0) = 0 by ext; simp [hij]]
      exact h0ω j t) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    have h1t : (hB.ambientNullAugmentation.coord_isFilteredPreBrownianReal i).itoIntegral
        (fun _ _ ↦ (1 : ℝ)) t ω = B i t ω := h1ω i t
    simpa [ite_eq_left] using h1t.symm
  · intro h2
    have h0 := h2.eval_zero_ae_eq hcB
    obtain ⟨ω, hω⟩ := h0.exists
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hω
    simp [X₂] at hcoord

end Witnesses

end ProbabilityTheory

end
