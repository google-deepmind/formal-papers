module

public import PaperLib.Geometry.Finsler.NeedleComparison
public import PaperLib.Geometry.Finsler.WeightedRicci
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.Finsler.NeedleBakryLedoux
import PaperLib.Geometry.Finsler.NeedleVolume
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Isoperimetric and Volume Comparison Pillars on Finsler Measure Spaces

Metric forward/backward completeness on smooth Finsler manifolds, Ohta's balanced Finsler needle
decomposition theorem as the single unified geometric comparison pillar, its corollaries — Ohta's
Finsler Bakry–Ledoux Gaussian isoperimetric inequality under positive `Ric_∞` lower bounds and the
Wei–Wylie / Cheng–Feng forward and backward ball-volume comparison theorems under `Ric_∞` lower
bounds and uniformly bounded distortion — together with orientation-reversal, compact-manifold,
unconditional base-case, explicit 1D needle-decomposition inhabitant, and Gaussian sharpness
theorems on zero-dimensional manifolds, Euclidean space `ℝⁿ`, and the one-dimensional standard
Gaussian space `(ℝ¹, ‖·‖, γ₁)`.

## Main declarations

- **Metric completeness interfaces**: `IsForwardComplete`, `IsBackwardComplete`,
  `isForwardComplete_reverseFinsler_iff`, `isBackwardComplete_reverseFinsler_iff`,
  `IsFinslerStructure.isForwardComplete_of_compactSpace`,
  `IsFinslerStructure.isBackwardComplete_of_compactSpace`,
  `finslerBackwardBall_eq_forwardBall_reverseFinsler`.
- **Unified needle-decomposition pillar**:
  `PaperLib.FinslerGeometry.ohta_needle_decomposition`.
- **Finsler Bakry–Ledoux isoperimetric corollaries**:
  `ohta_bakry_ledoux_isoperimetric`, `ohta_bakry_ledoux_backward_isoperimetric`,
  `ohta_bakry_ledoux_isoperimetric_of_compact`,
  `ohta_bakry_ledoux_backward_isoperimetric_of_compact`.
- **Relative ball-volume comparison corollaries**:
  `cheng_feng_forwardBall_volume_comparison`, `cheng_feng_backwardBall_volume_comparison`,
  `cheng_feng_forwardBall_volume_comparison_nonneg`,
  `cheng_feng_backwardBall_volume_comparison_nonneg`,
  `cheng_feng_forwardBall_volume_comparison_of_compact`,
  `cheng_feng_backwardBall_volume_comparison_of_compact`.
- **Unconditional base cases, needle inhabitant & Gaussian sharpness (standard Lean axioms)**:
  `bakry_ledoux_isoperimetric_zero_dim`, `finslerDist_riemannianFinsler_euclidean`,
  `finslerForwardBall_riemannianFinsler_euclidean`,
  `isForwardComplete_riemannianFinsler_euclidean`,
  `isBackwardComplete_riemannianFinsler_euclidean`, `euclidean_finslerForwardBall_volume_scaling`,
  `gaussianDensity1D`, `gaussianMeasure1D`, `isSmoothPositiveMeasure_gaussianMeasure1D`,
  `isProbabilityMeasure_gaussianMeasure1D`, `weightedRicciInfty_gaussianMeasure1D`,
  `hasWeightedRicciInftyLowerBound_gaussianMeasure1D`, `gaussianHalfSpace1D`,
  `bakry_ledoux_gaussian_halfspace_eq`, `not_bakry_ledoux_gaussian_of_gt_one`,
  `PaperLib.FinslerGeometry.ohta_needle_decomposition_gaussian1D_example`,
  `PaperLib.FinslerGeometry.not_ohta_needle_decomposition_gaussian_of_gt_one`.

## References

- D. Bao, S.-S. Chern, and Z. Shen, *An Introduction to Riemann-Finsler Geometry*, GTM 200,
  Springer, 2000, Theorem 6.6.1, DOI `10.1007/978-1-4612-1268-3`.
- B. Klartag, *Needle decompositions in Riemannian geometry*, Mem. Amer. Math. Soc. 249 (2017),
  no. 1180, Theorems 1.2 and 1.5, DOI `10.1090/memo/1180`.
- S. Ohta, *Needle decompositions and isoperimetric inequalities in Finsler geometry*, J. Math.
  Soc. Japan 70 (2018), no. 2, 651–693, Theorems 4.2 and 4.5, DOI `10.2969/jmsj/07027604`.
- S. Ohta, *Comparison Finsler Geometry*, Springer Monographs in Mathematics, Springer, 2021,
  Chapter 14, Theorem 14.8, and Chapter 15, Theorem 15.1, DOI `10.1007/978-3-030-80650-7`.
- G. Wei and W. Wylie, *Comparison geometry for the Bakry-Emery Ricci tensor*, J. Differential
  Geom. 83 (2009), 377–405, Theorem 4.1, DOI `10.4310/jdg/1261495336`; X. Cheng and Y. Feng,
  *Laplacian comparison theorem and its applications on Finsler manifolds with weighted Ricci
  curvature bounded below*, J. Geom. Anal. 34 (2024), Article 127, Propositions 3.2 and 3.3,
  DOI `10.1007/s12220-023-01557-7`.
* Xinyue Cheng, Yalu Feng, *Concentration and relevant properties of Finsler metric measure
  manifolds*, arXiv:2512.00703 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function MeasureTheory Metric Module Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.FinslerGeometry

open _root_.FinslerGeometry

/-! ### 1. Ohta's Balanced Finsler Needle Decomposition Pillar -/

section NeedleDecompositionPillar

/-- **Ohta's Balanced Finsler Needle Decomposition Theorem** (S. Ohta, *Needle decompositions and
isoperimetric inequalities in Finsler geometry*, J. Math. Soc. Japan 70 (2018), no. 2, 651–693,
Theorems 4.2 and 4.5, DOI `10.2969/jmsj/07027604`; S. Ohta, *Comparison Finsler Geometry*, Springer
Monographs in Mathematics, Springer, 2021, Chapter 14, Theorem 14.8,
DOI `10.1007/978-3-030-80650-7`; cf. B. Klartag, *Needle decompositions in Riemannian geometry*,
Mem. Amer. Math. Soc. 249 (2017), no. 1180, Theorems 1.2 and 1.5, DOI `10.1090/memo/1180`).

On a connected Hausdorff second-countable smooth Borel manifold `M` of dimension `n ≥ 1` equipped
with a forward complete smooth Finsler structure `F` and a smooth strictly positive Borel measure
`𝔪` satisfying `Ric_∞ ≥ K` (`K ∈ ℝ`), every bounded measurable compactly supported function
`f : M → ℝ` with `∫ x, f x ∂𝔪 = 0` admits a balanced Klartag–Ohta needle decomposition
`FinslerNeedleDecomposition n F 𝔪 K f` into unit-speed forward minimizing geodesic needles
satisfying the integrated Riccati–weighted-Ricci inequality under `Ric_∞ ≥ K`. -/
megatheorem ohta_needle_decomposition {n : ℕ} (hn : 1 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp : ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F x z ≤ r})
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {K : ℝ} (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {f : M → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : M, |f x| ≤ C)
    (hf_supp : ∃ S : Set M, IsCompact S ∧ ∀ x : M, x ∉ S → f x = 0)
    (hf_mean : ∫ x, f x ∂𝔪 = 0) :
    Nonempty (FinslerNeedleDecomposition n F 𝔪 K f)

end NeedleDecompositionPillar

/-! ### 2. Forward and Backward Metric Completeness on Finsler Manifolds -/

section MetricCompleteness

/-- **Forward metric completeness** of `(M, F)`: every closed forward Finsler ball
`{z : M | finslerDist n F x z ≤ r}` is compact in `M`. -/
def IsForwardComplete (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) : Prop :=
  ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F x z ≤ r}

/-- Definitional formula for `PaperLib.FinslerGeometry.IsForwardComplete`. -/
theorem isForwardComplete_def (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    IsForwardComplete n F =
      ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F x z ≤ r} := by rfl

@[grind =]
theorem isForwardComplete_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} :
    IsForwardComplete n F ↔
      ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F x z ≤ r} := by rfl

/-- **Backward metric completeness** of `(M, F)`: every closed backward Finsler ball
`{z : M | finslerDist n F z x ≤ r}` is compact in `M`. -/
def IsBackwardComplete (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) : Prop :=
  ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F z x ≤ r}

/-- Definitional formula for `PaperLib.FinslerGeometry.IsBackwardComplete`. -/
theorem isBackwardComplete_def (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    IsBackwardComplete n F =
      ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F z x ≤ r} := by rfl

@[grind =]
theorem isBackwardComplete_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} :
    IsBackwardComplete n F ↔
      ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F z x ≤ r} := by rfl

section CompletenessProps
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Orientation reversal exchanges forward completeness and backward completeness. -/
theorem isForwardComplete_reverseFinsler_iff [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    IsForwardComplete n (reverseFinsler F) ↔ IsBackwardComplete n F := by
  simp only [isForwardComplete_iff, isBackwardComplete_iff, finslerDist_reverseFinsler hF]

/-- Orientation reversal exchanges backward completeness and forward completeness. -/
theorem isBackwardComplete_reverseFinsler_iff [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    IsBackwardComplete n (reverseFinsler F) ↔ IsForwardComplete n F := by
  simp only [isForwardComplete_iff, isBackwardComplete_iff, finslerDist_reverseFinsler hF]

/-- Backward open ball of `F` coincides with the forward open ball of `reverseFinsler F`. -/
theorem finslerBackwardBall_eq_forwardBall_reverseFinsler [IsManifold (𝓡 n) 1 M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (x : M) (r : ℝ) :
    finslerBackwardBall n F x r = finslerForwardBall n (reverseFinsler F) x r := by
  ext z
  simp [finslerDist_reverseFinsler hF]

/-- Every smooth Finsler structure on a compact preconnected smooth manifold is forward complete.
-/
theorem IsFinslerStructure.isForwardComplete_of_compactSpace
    [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M] [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    IsForwardComplete n F := fun _ _ ↦
  (isClosed_le ((continuous_finslerDist hF).comp (continuous_const.prodMk continuous_id))
    continuous_const).isCompact

/-- Every smooth Finsler structure on a compact preconnected smooth manifold is backward complete.
-/
theorem IsFinslerStructure.isBackwardComplete_of_compactSpace
    [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M] [CompactSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    IsBackwardComplete n F := fun _ _ ↦
  (isClosed_le ((continuous_finslerDist hF).comp (continuous_id.prodMk continuous_const))
    continuous_const).isCompact

end CompletenessProps
end MetricCompleteness

/-! ### 3. Ohta's Finsler Bakry–Ledoux Isoperimetric Inequality and Corollaries -/

section BakryLedouxPillar

/-- **Zero-Dimensional Bakry–Ledoux Base Case** (unconditional under standard Lean axioms): every
connected Hausdorff `0`-dimensional manifold is a single point, so `𝔪.real E ∈ {0, 1}` and the
Bakry–Ledoux lower bound vanishes identically. -/
theorem bakry_ledoux_isoperimetric_zero_dim {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    [ConnectedSpace M] [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 0) x → ℝ)
    (𝔪 : Measure M) [IsProbabilityMeasure 𝔪] (K : ℝ) (E : Set M) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile (𝔪.real E)) ≤
      finslerForwardMinkowskiContent 0 F 𝔪 E := by
  have hsing : ∀ x z : M, x = z := fun x z ↦ by
    have hsrc : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} :=
      Subset.antisymm (fun w hw ↦ (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hw
        (mem_chart_source _ x) (Subsingleton.elim _ _))
        (singleton_subset_iff.mpr (mem_chart_source _ x))
    have hclopen : IsClopen ({x} : Set M) :=
      ⟨isClosed_singleton, hsrc ▸ (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source⟩
    exact (isPreconnected_univ.subset_isClopen hclopen ⟨x, mem_univ x, rfl⟩ (mem_univ z)).symm
  by_cases hE : E.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hE
    have hE_univ : E = Set.univ := Set.eq_univ_of_forall fun z ↦ hsing x₀ z ▸ hx₀
    simp [hE_univ]
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simp

/-- **Ohta's Finsler Bakry–Ledoux Isoperimetric Inequality** (Ohta, *Comparison Finsler Geometry*,
Springer, 2021, Theorem 15.1; Ohta, *J. Math. Soc. Japan* 70 (2018), no. 2, 651–693,
Theorem 5.2; Ohta, *Comm. Anal. Geom.* 30 (2022), 2347–2387, Theorem 1.1).

On a connected Hausdorff second-countable smooth Borel manifold `M` equipped with a forward and
backward complete smooth Finsler structure `F` of finite reversibility and a smooth strictly
positive probability measure `𝔪` satisfying `Ric_∞ ≥ K` (`K > 0`), the forward exterior Minkowski
boundary content of every measurable set `E ⊆ M` is bounded below by `√K * I(𝔪(E))`, where `I` is
the standard Gaussian isoperimetric profile. Deduced from
`PaperLib.FinslerGeometry.ohta_needle_decomposition`. -/
@[megatheorem_corollary]
theorem ohta_bakry_ledoux_isoperimetric (n : ℕ) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp_fwd : IsForwardComplete n F) (hcomp_bwd : IsBackwardComplete n F)
    (hrev : ∃ Λ : ℝ, ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {E : Set M} (hE : MeasurableSet E) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile (𝔪.real E)) ≤
      finslerForwardMinkowskiContent n F 𝔪 E := by
  have _ := hcomp_bwd
  have _ := hrev
  cases n with
  | zero => exact bakry_ledoux_isoperimetric_zero_dim F 𝔪 K E
  | succ m =>
    exact PaperLib.FinslerGeometry.bakry_ledoux_of_needle_decomposition (Nat.succ_pos m) hF
      (isForwardComplete_iff.mp hcomp_fwd) hK
      (fun hf1 hf2 hf3 hf4 ↦
        PaperLib.FinslerGeometry.ohta_needle_decomposition (Nat.succ_pos m) hF hcomp_fwd h𝔪 hRic
          hf1 hf2 hf3 hf4)
      hE

/-- **Backward Finsler Bakry–Ledoux Isoperimetric Inequality** via orientation reversal
`reverseFinsler F`. -/
@[megatheorem_corollary]
theorem ohta_bakry_ledoux_backward_isoperimetric (n : ℕ) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp_fwd : IsForwardComplete n F) (hcomp_bwd : IsBackwardComplete n F)
    (hrev : ∃ Λ : ℝ, ∀ (x : M) (y : TangentSpace (𝓡 n) x), F x (-y) ≤ Λ * F x y)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {E : Set M} (hE : MeasurableSet E) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile (𝔪.real E)) ≤
      finslerBackwardMinkowskiContent n F 𝔪 E := by
  obtain ⟨Λ, hΛ⟩ := hrev
  have hrev' : ∃ Λ : ℝ, ∀ (x : M) (y : TangentSpace (𝓡 n) x),
      reverseFinsler F x (-y) ≤ Λ * reverseFinsler F x y :=
    ⟨Λ, fun x y ↦ by simpa [reverseFinsler_apply] using hΛ x (-y)⟩
  rw [finslerBackwardMinkowskiContent_eq_forward_reverseFinsler hF]
  exact ohta_bakry_ledoux_isoperimetric n hF.reverse
    ((isForwardComplete_reverseFinsler_iff hF).mpr hcomp_bwd)
    ((isBackwardComplete_reverseFinsler_iff hF).mpr hcomp_fwd)
    hrev' h𝔪 hK ((hasWeightedRicciInftyLowerBound_reverseFinsler_iff hF 𝔪 K).mpr hRic) hE

/-- **Compact-Manifold Forward Finsler Bakry–Ledoux Isoperimetric Inequality** (completeness and
finite reversibility discharged automatically by compactness). -/
@[megatheorem_corollary]
theorem ohta_bakry_ledoux_isoperimetric_of_compact (n : ℕ) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {E : Set M} (hE : MeasurableSet E) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile (𝔪.real E)) ≤
      finslerForwardMinkowskiContent n F 𝔪 E := by
  obtain ⟨Λ, _, hΛ⟩ := hF.exists_reversibility_bound
  exact ohta_bakry_ledoux_isoperimetric n hF
    (IsFinslerStructure.isForwardComplete_of_compactSpace hF)
    (IsFinslerStructure.isBackwardComplete_of_compactSpace hF) ⟨Λ, hΛ⟩ h𝔪 hK hRic hE

/-- **Compact-Manifold Backward Finsler Bakry–Ledoux Isoperimetric Inequality**. -/
@[megatheorem_corollary]
theorem ohta_bakry_ledoux_backward_isoperimetric_of_compact (n : ℕ) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    {E : Set M} (hE : MeasurableSet E) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile (𝔪.real E)) ≤
      finslerBackwardMinkowskiContent n F 𝔪 E := by
  obtain ⟨Λ, _, hΛ⟩ := hF.exists_reversibility_bound
  exact ohta_bakry_ledoux_backward_isoperimetric n hF
    (IsFinslerStructure.isForwardComplete_of_compactSpace hF)
    (IsFinslerStructure.isBackwardComplete_of_compactSpace hF) ⟨Λ, hΛ⟩ h𝔪 hK hRic hE

end BakryLedouxPillar

/-! ### 4. Relative Ball-Volume Comparison under Bounded Distortion and Corollaries -/

section VolumeComparisonPillar

/-- **Cheng–Feng and Wei–Wylie Forward Ball-Volume Comparison Theorem** (Wei and Wylie, *J.
Differential Geom.* 83 (2009), 377–405, Theorem 4.1; Cheng and Feng, *J. Geom. Anal.* 34 (2024),
Article 127, Propositions 3.2 and 3.3).

On a connected Hausdorff second-countable smooth Borel manifold `M` of dimension `n ≥ 2` equipped
with a forward complete smooth Finsler structure `F` and a smooth strictly positive measure `𝔪`
satisfying `|τ_𝔪(x, y)| ≤ a` (`a ≥ 0`) and `Ric_∞ ≥ K` (`K ∈ ℝ`), concentric forward balls of
radii `0 < r ≤ R` satisfy
`𝔪(B_x⁺(R)) ≤ (R / r)^(n + 4a) * exp(R * (n + 4a) * √(|K| / (n - 1))) * 𝔪(B_x⁺(r))`. Deduced from
`PaperLib.FinslerGeometry.ohta_needle_decomposition`. -/
@[megatheorem_corollary]
theorem cheng_feng_forwardBall_volume_comparison {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp : IsForwardComplete n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {K a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ (x : M) (y : TangentSpace (𝓡 n) x), |manifoldDistortion n F 𝔪 x y| ≤ a)
    (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    𝔪 (finslerForwardBall n F x R) ≤
      ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
        Real.exp (R * ((n : ℝ) + 4 * a) * Real.sqrt (|K| / ((n : ℝ) - 1)))) *
        𝔪 (finslerForwardBall n F x r) :=
  PaperLib.FinslerGeometry.forwardBall_volume_comparison_of_needle_decomposition hn hF
    (isForwardComplete_iff.mp hcomp) h𝔪 ha hdist
    (fun hf1 hf2 hf3 hf4 ↦
      PaperLib.FinslerGeometry.ohta_needle_decomposition (by omega) hF hcomp h𝔪 hRic
        hf1 hf2 hf3 hf4)
    x hr hrR

/-- **Cheng–Feng Backward Ball-Volume Comparison Theorem** on backward complete Finsler measure
spaces via orientation reversal `reverseFinsler F`. -/
@[megatheorem_corollary]
theorem cheng_feng_backwardBall_volume_comparison {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp : IsBackwardComplete n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {K a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ (x : M) (y : TangentSpace (𝓡 n) x), |manifoldDistortion n F 𝔪 x y| ≤ a)
    (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    𝔪 (finslerBackwardBall n F x R) ≤
      ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
        Real.exp (R * ((n : ℝ) + 4 * a) * Real.sqrt (|K| / ((n : ℝ) - 1)))) *
        𝔪 (finslerBackwardBall n F x r) := by
  have hdist' : ∀ (z : M) (y : TangentSpace (𝓡 n) z),
      |manifoldDistortion n (reverseFinsler F) 𝔪 z y| ≤ a := fun z y ↦ by
    have h := manifoldDistortion_reverseFinsler hF 𝔪 z (-y)
    rw [neg_neg] at h
    rw [h]
    exact hdist z (-y)
  rw [finslerBackwardBall_eq_forwardBall_reverseFinsler hF,
    finslerBackwardBall_eq_forwardBall_reverseFinsler hF]
  exact cheng_feng_forwardBall_volume_comparison hn hF.reverse
    ((isForwardComplete_reverseFinsler_iff hF).mpr hcomp) h𝔪 ha hdist'
    ((hasWeightedRicciInftyLowerBound_reverseFinsler_iff hF 𝔪 K).mpr hRic) x hr hrR

/-- **Nonnegative-Curvature Forward Ball-Volume Comparison** (`Ric_∞ ≥ 0`):
`𝔪(B_x⁺(R)) ≤ (R / r)^(n + 4a) * 𝔪(B_x⁺(r))`. -/
@[megatheorem_corollary]
theorem cheng_feng_forwardBall_volume_comparison_nonneg {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp : IsForwardComplete n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ (x : M) (y : TangentSpace (𝓡 n) x), |manifoldDistortion n F 𝔪 x y| ≤ a)
    (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 0)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    𝔪 (finslerForwardBall n F x R) ≤
      ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a)) * 𝔪 (finslerForwardBall n F x r) := by
  simpa using cheng_feng_forwardBall_volume_comparison hn hF hcomp h𝔪 ha hdist hRic x hr hrR

/-- **Nonnegative-Curvature Backward Ball-Volume Comparison** (`Ric_∞ ≥ 0`):
`𝔪(B_x⁻(R)) ≤ (R / r)^(n + 4a) * 𝔪(B_x⁻(r))`. -/
@[megatheorem_corollary]
theorem cheng_feng_backwardBall_volume_comparison_nonneg {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp : IsBackwardComplete n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ (x : M) (y : TangentSpace (𝓡 n) x), |manifoldDistortion n F 𝔪 x y| ≤ a)
    (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 0)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    𝔪 (finslerBackwardBall n F x R) ≤
      ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a)) * 𝔪 (finslerBackwardBall n F x r) := by
  simpa using cheng_feng_backwardBall_volume_comparison hn hF hcomp h𝔪 ha hdist hRic x hr hrR

/-- **Compact-Manifold Forward Ball-Volume Comparison** (forward completeness discharged
automatically by compactness). -/
@[megatheorem_corollary]
theorem cheng_feng_forwardBall_volume_comparison_of_compact {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {K a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ (x : M) (y : TangentSpace (𝓡 n) x), |manifoldDistortion n F 𝔪 x y| ≤ a)
    (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    𝔪 (finslerForwardBall n F x R) ≤
      ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
        Real.exp (R * ((n : ℝ) + 4 * a) * Real.sqrt (|K| / ((n : ℝ) - 1)))) *
        𝔪 (finslerForwardBall n F x r) :=
  cheng_feng_forwardBall_volume_comparison hn hF
    (IsFinslerStructure.isForwardComplete_of_compactSpace hF) h𝔪 ha hdist hRic x hr hrR

/-- **Compact-Manifold Backward Ball-Volume Comparison** (backward completeness discharged
automatically by compactness). -/
@[megatheorem_corollary]
theorem cheng_feng_backwardBall_volume_comparison_of_compact {n : ℕ} (hn : 2 ≤ n) {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪)
    {K a : ℝ} (ha : 0 ≤ a)
    (hdist : ∀ (x : M) (y : TangentSpace (𝓡 n) x), |manifoldDistortion n F 𝔪 x y| ≤ a)
    (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    𝔪 (finslerBackwardBall n F x R) ≤
      ENNReal.ofReal ((R / r) ^ ((n : ℝ) + 4 * a) *
        Real.exp (R * ((n : ℝ) + 4 * a) * Real.sqrt (|K| / ((n : ℝ) - 1)))) *
        𝔪 (finslerBackwardBall n F x r) :=
  cheng_feng_backwardBall_volume_comparison hn hF
    (IsFinslerStructure.isBackwardComplete_of_compactSpace hF) h𝔪 ha hdist hRic x hr hrR

end VolumeComparisonPillar

/-! ### 5. Unconditional Base Cases and Gaussian Sharpness (Standard Lean Axioms) -/

section BaseCasesAndSharpness

/-- Canonical Riemannian Finsler structure `riemannianFinsler n` on Euclidean space `ℝⁿ` is a
smooth Finsler structure. -/
theorem isFinslerStructure_riemannianFinsler_euclidean (n : ℕ) :
    IsFinslerStructure n (riemannianFinsler n (M := EuclideanSpace ℝ (Fin n))) := by
  have heq : riemannianFinsler n (M := EuclideanSpace ℝ (Fin n)) =
      euclideanFinsler (fun _ (w : EuclideanSpace ℝ (Fin n)) ↦ ‖w‖) := by
    ext x v
    rw [riemannianFinsler_apply, euclideanFinsler_apply]
    exact norm_tangentSpace_vectorSpace (F := EuclideanSpace ℝ (Fin n))
  rw [heq]
  exact (isSmoothFinslerMetric_const.mpr isMinkowskiNorm_norm).isFinslerStructure

/-- On `EuclideanSpace ℝ (Fin n)`, the Finsler distance induced by `riemannianFinsler n` coincides
with the Euclidean metric `dist x z`. -/
@[simp]
theorem finslerDist_riemannianFinsler_euclidean {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) :
    finslerDist n (riemannianFinsler n) x z = dist x z := by
  rw [finslerDist_def, finslerEDist_riemannianFinsler_eq,
    ← IsRiemannianManifold.out (I := 𝓡 n) x z, dist_edist]

/-- On `EuclideanSpace ℝ (Fin n)`, forward Finsler balls of `riemannianFinsler n` coincide with
Euclidean open balls `Metric.ball x r`. -/
@[simp]
theorem finslerForwardBall_riemannianFinsler_euclidean {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    finslerForwardBall n (riemannianFinsler n) x r = Metric.ball x r := by
  ext z
  simp [finslerForwardBall_def, Metric.mem_ball, dist_comm]

/-- Euclidean space `(ℝⁿ, riemannianFinsler n)` is forward complete for every `n : ℕ`. -/
theorem isForwardComplete_riemannianFinsler_euclidean (n : ℕ) :
    IsForwardComplete n (riemannianFinsler n (M := EuclideanSpace ℝ (Fin n))) := by
  intro x r
  have heq : {z : EuclideanSpace ℝ (Fin n) | finslerDist n (riemannianFinsler n) x z ≤ r} =
      Metric.closedBall x r := by
    ext z
    simp [Metric.mem_closedBall, dist_comm]
  rw [heq]
  exact isCompact_closedBall x r

/-- Euclidean space `(ℝⁿ, riemannianFinsler n)` is backward complete for every `n : ℕ`. -/
theorem isBackwardComplete_riemannianFinsler_euclidean (n : ℕ) :
    IsBackwardComplete n (riemannianFinsler n (M := EuclideanSpace ℝ (Fin n))) := by
  intro x r
  have heq : {z : EuclideanSpace ℝ (Fin n) | finslerDist n (riemannianFinsler n) z x ≤ r} =
      Metric.closedBall x r := by
    ext z
    simp [Metric.mem_closedBall]
  rw [heq]
  exact isCompact_closedBall x r

/-- **Exact Euclidean Ball-Volume Scaling** (unconditional under standard Lean axioms): for every
`n : ℕ`, `x ∈ ℝⁿ`, and `0 < r`, `0 < R`, the Lebesgue volume of forward Finsler balls scales by
`(R / r) ^ n`, matching the `K = 0`, `a = 0` Cheng–Feng comparison bound with equality. -/
theorem euclidean_finslerForwardBall_volume_scaling {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))
        (finslerForwardBall n (riemannianFinsler n) x R) =
      ENNReal.ofReal ((R / r) ^ n) *
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n)))
          (finslerForwardBall n (riemannianFinsler n) x r) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hshift : ∀ ρ : ℝ,
      (MeasureTheory.volume : Measure E) (Metric.ball x ρ) =
        (MeasureTheory.volume : Measure E) (Metric.ball 0 ρ) := fun ρ ↦ by
    have hpre : (fun z : E ↦ z + (-x)) ⁻¹' Metric.ball (0 : E) ρ = Metric.ball x ρ := by
      ext z
      simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
    rw [← hpre, measure_preimage_add_right]
  have hsmul : (R / r) • Metric.ball (0 : E) r = Metric.ball (0 : E) R := by
    have hc : 0 < R / r := div_pos hR hr
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', Metric.mem_ball, Metric.mem_ball,
      dist_zero_right, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_lt_iff₀ hc, div_mul_cancel₀ R hr.ne']
  rw [finslerForwardBall_riemannianFinsler_euclidean,
    finslerForwardBall_riemannianFinsler_euclidean, hshift R, hshift r, ← hsmul,
    Measure.addHaar_smul_of_nonneg MeasureTheory.volume (div_pos hR hr).le,
    finrank_euclideanSpace_fin]

/-- Standard one-dimensional Gaussian Lebesgue density
`σ(x) = (1 / √(2π)) * exp(-x₀² / 2)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gaussianDensity1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x 0) ^ 2 / 2)

/-- Definitional formula for `PaperLib.FinslerGeometry.gaussianDensity1D`. -/
theorem gaussianDensity1D_def :
    gaussianDensity1D =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x 0) ^ 2 / 2) := by rfl

@[simp, grind =]
theorem gaussianDensity1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianDensity1D x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x 0) ^ 2 / 2) := by rfl

/-- Standard one-dimensional Gaussian measure `dγ₁(x) = gaussianDensity1D x dx` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gaussianMeasure1D : Measure (EuclideanSpace ℝ (Fin 1)) :=
  MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianDensity1D x))

/-- Definitional formula for `PaperLib.FinslerGeometry.gaussianMeasure1D`. -/
theorem gaussianMeasure1D_def :
    gaussianMeasure1D =
      MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianDensity1D x)) := by rfl

private noncomputable def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv x := by ext i; fin_cases i; simp
  right_inv _ := by simp
  norm_map' x := by
    have hx : x = EuclideanSpace.single 0 (x 0) := by ext i; fin_cases i; simp
    change ‖x 0‖ = ‖x‖
    conv_rhs => rw [hx, PiLp.norm_single]

@[simp]
private lemma euclideanFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv x = x 0 := rfl

@[simp]
private lemma euclideanFinOneEquiv_symm_apply_zero (t : ℝ) :
    (euclideanFinOneEquiv.symm t) 0 = t := by
  change (EuclideanSpace.single (0 : Fin 1) t : EuclideanSpace ℝ (Fin 1)) 0 = t
  simp

private lemma gaussianDensity1D_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < gaussianDensity1D x := by
  rw [gaussianDensity1D_apply]
  positivity

private lemma contDiff_gaussianDensity1D : ContDiff ℝ ∞ gaussianDensity1D := by
  have heq : gaussianDensity1D =
      ProbabilityTheory.gaussianPDFReal 0 1 ∘ euclideanFinOneEquiv.toContinuousLinearMap := by
    ext x
    rw [Function.comp_apply, gaussianDensity1D_apply,
      TauCeti.Probability.gaussianPDFReal_zero_one, one_div, neg_div]
    rfl
  rw [heq]
  exact (TauCeti.Probability.contDiff_gaussianPDFReal 0 1).comp
    euclideanFinOneEquiv.toContinuousLinearMap.contDiff

private lemma gaussianMeasure1D_eq_map :
    gaussianMeasure1D =
      (ProbabilityTheory.gaussianReal 0 1).map euclideanFinOneEquiv.symm := by
  let e := euclideanFinOneEquiv
  have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume := e.measurePreserving
  have hg_meas : Measurable (fun t : ℝ ↦
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 t)) :=
    ((TauCeti.Probability.contDiff_gaussianPDFReal 0 1
      (n := ∞)).continuous.measurable).ennreal_ofReal
  ext s hs
  rw [gaussianMeasure1D_def, withDensity_apply _ hs,
    Measure.map_apply e.symm.continuous.measurable hs,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (hs.preimage e.symm.continuous.measurable),
    ProbabilityTheory.gaussianPDF_def]
  have hpdf : ∀ x : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal (gaussianDensity1D x) =
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 (e x)) := fun x ↦ by
    congr 1
    rw [gaussianDensity1D_apply, TauCeti.Probability.gaussianPDFReal_zero_one, one_div, neg_div]
    rfl
  have hpre : e ⁻¹' (e.symm ⁻¹' s) = s := by
    ext z
    simp only [mem_preimage, e.symm_apply_apply]
  have hind : (fun x ↦ s.indicator (fun z ↦ ENNReal.ofReal (gaussianDensity1D z)) x) =
      fun x ↦ ((e.symm ⁻¹' s).indicator
        (fun t ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 t))) (e x) := by
    ext x
    have hcomp := Set.indicator_comp_right e (s := e.symm ⁻¹' s)
      (g := fun t ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 t)) (x := x)
    rw [hpre, show (fun t ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 t)) ∘ e =
      fun z ↦ ENNReal.ofReal (gaussianDensity1D z) from funext fun z ↦ (hpdf z).symm] at hcomp
    exact hcomp
  rw [← lintegral_indicator hs, ← lintegral_indicator (hs.preimage e.symm.continuous.measurable),
    funext (congrFun hind),
    ← lintegral_map (hg_meas.indicator (hs.preimage e.symm.continuous.measurable))
      e.continuous.measurable,
    hmp.map_eq]

/-- `gaussianMeasure1D` is a smooth positive measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isSmoothPositiveMeasure_gaussianMeasure1D :
    IsSmoothPositiveMeasure 1 gaussianMeasure1D := by
  rw [isSmoothPositiveMeasure_iff]
  intro α
  refine ⟨gaussianDensity1D, contDiff_gaussianDensity1D.contDiffOn,
    fun u _ ↦ gaussianDensity1D_pos u, fun s hs _ ↦ ?_⟩
  have himg : (extChartAt (𝓡 1) α) '' s = s := by simp
  rw [himg, gaussianMeasure1D_def, withDensity_apply _ hs]

/-- `gaussianMeasure1D` is a Borel probability measure on `EuclideanSpace ℝ (Fin 1)`. -/
instance isProbabilityMeasure_gaussianMeasure1D : IsProbabilityMeasure gaussianMeasure1D :=
  ⟨by
    rw [gaussianMeasure1D_eq_map,
      Measure.map_apply euclideanFinOneEquiv.symm.continuous.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- On `(ℝ¹, riemannianFinsler 1, gaussianMeasure1D)`, Ohta's weighted Ricci curvature satisfies
`weightedRicciInfty 1 (riemannianFinsler 1) gaussianMeasure1D x y = ‖y‖ ^ 2`. -/
theorem weightedRicciInfty_gaussianMeasure1D
    (x : EuclideanSpace ℝ (Fin 1)) (y : TangentSpace (𝓡 1) x) :
    weightedRicciInfty 1 (riemannianFinsler 1) gaussianMeasure1D x y = ‖y‖ ^ 2 := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let F₀ : E₁ → E₁ → ℝ := fun _ w ↦ ‖w‖
  by_cases hy : y = 0
  · subst hy; simp
  · have hchartF : chartFinsler 1 (riemannianFinsler 1) x = F₀ := by
      ext u w
      have hu : (extChartAt (𝓡 1) x).symm u = u := by simp
      have hsymm : (trivializationAt E₁ (TangentSpace (𝓡 1)) x).symm u w = w := by
        rw [← (trivializationAt E₁ (TangentSpace (𝓡 1)) x).symmL_apply (R := ℝ) (by simp),
          TangentBundle.symmL_model_space]
        rfl
      rw [chartFinsler_apply, riemannianFinsler_apply, hu,
        norm_tangentSpace_vectorSpace (F := E₁), NormedSpace.fromTangentSpace_apply, hsymm]
    have hchartσ : chartMeasureDensity 1 gaussianMeasure1D x = gaussianDensity1D := by
      ext u
      exact chartMeasureDensity_eq_of_represents isSmoothPositiveMeasure_gaussianMeasure1D
        contDiff_gaussianDensity1D.continuous.continuousOn
        (fun v _ ↦ (gaussianDensity1D_pos v).le)
        (fun s hs _ ↦ by simp [gaussianMeasure1D_def, withDensity_apply _ hs]) (by simp)
    let ev₀ : E₁ →L[ℝ] ℝ := euclideanFinOneEquiv.toContinuousLinearMap
    let L₁ : E₁ × E₁ →L[ℝ] ℝ := ev₀.comp (ContinuousLinearMap.fst ℝ E₁ E₁)
    let L₂ : E₁ × E₁ →L[ℝ] ℝ := ev₀.comp (ContinuousLinearMap.snd ℝ E₁ E₁)
    have hL₁ : ∀ p : E₁ × E₁, L₁ p = p.1 0 := fun _ ↦ rfl
    have hL₂ : ∀ p : E₁ × E₁, L₂ p = p.2 0 := fun _ ↦ rfl
    let c₀ : ℝ := Real.log (Real.sqrt (2 * Real.pi))
    have hdist_eq : Function.uncurry (generalDistortion F₀ gaussianDensity1D) =
        fun p : E₁ × E₁ ↦ ((1 / 2 : ℝ) • (⇑L₁ * ⇑L₁)) p + c₀ := by
      ext ⟨u, w⟩
      have hc_pos : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
      have hexp_pos : 0 < Real.exp (-(u 0) ^ 2 / 2) := Real.exp_pos _
      rw [Function.uncurry_apply_pair, generalDistortion_def, fundamentalMatrix_norm,
        Matrix.det_one, Real.sqrt_one, one_div, Real.log_inv, gaussianDensity1D_apply,
        Real.log_mul hc_pos.ne' hexp_pos.ne', Real.log_exp, one_div, Real.log_inv]
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hL₁, c₀]
      ring
    have hS_eq : Function.uncurry (generalSCurvature F₀ gaussianDensity1D) = ⇑L₁ * ⇑L₂ := by
      ext ⟨u, w⟩
      have hd := ((((L₁.hasFDerivAt (x := (u, w))).mul
        (L₁.hasFDerivAt (x := (u, w)))).const_smul (1 / 2 : ℝ)).add_const c₀).fderiv
      rw [Function.uncurry_apply_pair, generalSCurvature_def, hdist_eq, sprayCoeff_euclidean, hd]
      simp only [smul_apply, add_apply, smul_eq_mul, Pi.mul_apply, hL₁, hL₂]
      ring
    have hdotS : ∀ u w : E₁, generalDotSCurvature F₀ gaussianDensity1D u w = ‖w‖ ^ 2 :=
      fun u w ↦ by
        have hd := ((L₁.hasFDerivAt (x := (u, w))).mul (L₂.hasFDerivAt (x := (u, w)))).fderiv
        have hw_eq : w = EuclideanSpace.single 0 (w 0) := by ext i; fin_cases i; simp
        have hnorm_sq : (w 0) ^ 2 = ‖w‖ ^ 2 := by
          conv_rhs => rw [hw_eq, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
        rw [generalDotSCurvature_def, hS_eq, sprayCoeff_euclidean, hd]
        simp [add_apply, smul_apply, hL₁, hL₂, sq, ← hnorm_sq]
    have hv_norm : ‖mvfderiv (𝓡 1) (extChartAt (𝓡 1) x) x y‖ = ‖y‖ := by
      rw [mvfderiv_extChartAt_self x y]
      exact (norm_tangentSpace_vectorSpace (F := E₁)).symm
    rw [weightedRicciInfty_apply, manifoldFinslerRicci_of_ne_zero _ x hy,
      manifoldDotSCurvature_of_ne_zero _ _ x hy, hchartF, hchartσ,
      finslerRicci_const (fun w : E₁ ↦ ‖w‖), zero_add, hdotS, hv_norm]

/-- The one-dimensional standard Gaussian space `(ℝ¹, riemannianFinsler 1, gaussianMeasure1D)`
satisfies `HasWeightedRicciInftyLowerBound 1 (riemannianFinsler 1) gaussianMeasure1D 1`. -/
theorem hasWeightedRicciInftyLowerBound_gaussianMeasure1D :
    HasWeightedRicciInftyLowerBound 1 (riemannianFinsler 1) gaussianMeasure1D 1 := by
  rw [hasWeightedRicciInftyLowerBound_iff]
  intro x y _
  rw [weightedRicciInfty_gaussianMeasure1D, riemannianFinsler_apply, one_mul]

/-- Closed negative half-space `H = {x ∈ ℝ¹ | x₀ ≤ 0}` in `EuclideanSpace ℝ (Fin 1)`. -/
def gaussianHalfSpace1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 0}

/-- Definitional formula for `PaperLib.FinslerGeometry.gaussianHalfSpace1D`. -/
theorem gaussianHalfSpace1D_def :
    gaussianHalfSpace1D = {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_gaussianHalfSpace1D {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ gaussianHalfSpace1D ↔ x 0 ≤ 0 := by rfl

/-- `gaussianHalfSpace1D` is Borel measurable in `EuclideanSpace ℝ (Fin 1)`. -/
theorem measurableSet_gaussianHalfSpace1D : MeasurableSet gaussianHalfSpace1D :=
  (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    continuous_const).measurableSet

private lemma gaussianMeasure1D_Iic (b : ℝ) :
    gaussianMeasure1D {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ b} =
      ENNReal.ofReal (gaussianCDF b) := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ b} :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      continuous_const).measurableSet
  have hpre : euclideanFinOneEquiv.symm ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ b} =
      Set.Iic b := by
    ext t
    simp
  have hreal : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic b) = gaussianCDF b := by
    rw [gaussianCDF_eq_cdf_gaussianReal, ProbabilityTheory.cdf_eq_real]
  rw [gaussianMeasure1D_eq_map,
    Measure.map_apply euclideanFinOneEquiv.symm.continuous.measurable hmeas, hpre,
    ← ofReal_measureReal (measure_ne_top _ _), hreal]

private lemma gaussianMeasure1D_Iio (b : ℝ) :
    gaussianMeasure1D {x : EuclideanSpace ℝ (Fin 1) | x 0 < b} =
      ENNReal.ofReal (gaussianCDF b) := by
  let S_lt : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < b}
  let S_eq : Set (EuclideanSpace ℝ (Fin 1)) := {euclideanFinOneEquiv.symm b}
  have hunion : {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ b} = S_lt ∪ S_eq := by
    ext x
    simp only [Set.mem_ofPred_eq, S_lt, S_eq, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.lt_or_eq.imp id fun heq ↦ ?_, fun h ↦ ?_⟩
    · ext i; fin_cases i; simp [heq]
    · rcases h with hlt | rfl
      · exact hlt.le
      · simp
  have hnull : gaussianMeasure1D S_eq = 0 := by
    rw [gaussianMeasure1D_def, withDensity_apply _ (measurableSet_singleton _),
      setLIntegral_measure_zero _ _ (measure_singleton _)]
  refine le_antisymm ?_ ?_
  · rw [← gaussianMeasure1D_Iic b, hunion]
    exact measure_mono Set.subset_union_left
  · rw [← gaussianMeasure1D_Iic b, hunion]
    simpa [hnull] using measure_union_le (μ := gaussianMeasure1D) S_lt S_eq

/-- The standard Gaussian measure of `gaussianHalfSpace1D` is `1 / 2`. -/
@[simp]
theorem measureReal_gaussianMeasure1D_gaussianHalfSpace1D :
    gaussianMeasure1D.real gaussianHalfSpace1D = 1 / 2 := by
  rw [measureReal_def, gaussianHalfSpace1D_def, gaussianMeasure1D_Iic 0, gaussianCDF_zero,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Gaussian Half-Space Equality in Bakry–Ledoux's Inequality** (unconditional under standard
Lean axioms): on `(ℝ¹, riemannianFinsler 1, γ₁)` (`Ric_∞ = 1`), the half-space `H = {x₀ ≤ 0}`
achieves exact equality `γ₁⁺(H) = 1 / √(2π) = I(γ₁(H))`. -/
theorem bakry_ledoux_gaussian_halfspace_eq :
    finslerForwardMinkowskiContent 1 (riemannianFinsler 1) gaussianMeasure1D
        gaussianHalfSpace1D =
      ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) ∧
    finslerForwardMinkowskiContent 1 (riemannianFinsler 1) gaussianMeasure1D
        gaussianHalfSpace1D =
      ENNReal.ofReal
        (gaussianIsoperimetricProfile (gaussianMeasure1D.real gaussianHalfSpace1D)) := by
  have hthick : ∀ {ε : ℝ}, 0 < ε →
      finslerForwardThickening 1 (riemannianFinsler 1) gaussianHalfSpace1D ε =
        {x : EuclideanSpace ℝ (Fin 1) | x 0 < ε} := fun {ε} hε ↦ by
    ext x
    rw [mem_finslerForwardThickening_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [finslerDist_riemannianFinsler_euclidean, dist_eq_norm] at hzx
      have hdiff : |z 0 - x 0| < ε := by
        have hv : z - x = EuclideanSpace.single 0 (z 0 - x 0) := by ext i; fin_cases i; simp
        rwa [hv, PiLp.norm_single, Real.norm_eq_abs] at hzx
      linarith [abs_lt.mp hdiff, mem_gaussianHalfSpace1D.mp hz]
    · rcases le_or_gt (x 0) 0 with hx0 | hx0
      · exact ⟨x, hx0, by simp [hε]⟩
      · refine ⟨0, by simp, ?_⟩
        have hv : x = EuclideanSpace.single 0 (x 0) := by ext i; fin_cases i; simp
        rw [finslerDist_riemannianFinsler_euclidean, dist_zero_left]
        conv_lhs => rw [hv]
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hx0]
        exact hx
  have hev : (fun ε : ℝ ↦
        (gaussianMeasure1D
          (finslerForwardThickening 1 (riemannianFinsler 1) gaussianHalfSpace1D ε) -
          gaussianMeasure1D gaussianHalfSpace1D) / ENNReal.ofReal ε) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ENNReal.ofReal ((gaussianCDF ε - gaussianCDF 0) / ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    rw [hthick hε', gaussianMeasure1D_Iio ε, gaussianHalfSpace1D_def, gaussianMeasure1D_Iic 0,
      ← ENNReal.ofReal_sub _ (gaussianCDF_pos 0).le, ← ENNReal.ofReal_div_of_pos hε']
  have hderiv0 : HasDerivAt gaussianCDF (1 / Real.sqrt (2 * Real.pi)) 0 := by
    simpa using hasDerivAt_gaussianCDF 0
  have hslope : Tendsto (fun ε : ℝ ↦ (gaussianCDF ε - gaussianCDF 0) / ε) (𝓝[>] 0)
      (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ ne_of_gt ht
    have hne := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv0).mono_left
      (nhdsWithin_mono 0 hsub)
    simpa [div_eq_inv_mul] using hne
  have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((gaussianCDF ε - gaussianCDF 0) / ε))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hslope
  have hcontent : finslerForwardMinkowskiContent 1 (riemannianFinsler 1) gaussianMeasure1D
      gaussianHalfSpace1D = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) := by
    rw [finslerForwardMinkowskiContent_def, Filter.liminf_congr hev]
    exact htend.liminf_eq
  have hprof : gaussianIsoperimetricProfile (gaussianMeasure1D.real gaussianHalfSpace1D) =
      1 / Real.sqrt (2 * Real.pi) := by
    rw [measureReal_gaussianMeasure1D_gaussianHalfSpace1D,
      gaussianIsoperimetricProfile_of_mem_Ioo ⟨by norm_num, by norm_num⟩, gaussianQuantile_half]
    simp
  exact ⟨hcontent, hcontent.trans (by rw [hprof])⟩

/-- **Sharpness of the Constant `√K` in Ohta's Finsler Bakry–Ledoux Inequality** (unconditional
under standard Lean axioms): although `(ℝ¹, riemannianFinsler 1, γ₁)` satisfies all hypotheses of
`ohta_bakry_ledoux_isoperimetric` with `K = 1`, replacing `√1` by `√K'` fails at the Borel set
`gaussianHalfSpace1D` for every `K' > 1`. -/
theorem not_bakry_ledoux_gaussian_of_gt_one {K' : ℝ} (hK' : 1 < K') :
    ¬ (∀ E : Set (EuclideanSpace ℝ (Fin 1)), MeasurableSet E →
      ENNReal.ofReal (Real.sqrt K' * gaussianIsoperimetricProfile (gaussianMeasure1D.real E)) ≤
        finslerForwardMinkowskiContent 1 (riemannianFinsler 1) gaussianMeasure1D E) := by
  intro hall
  have hle := hall gaussianHalfSpace1D measurableSet_gaussianHalfSpace1D
  rw [bakry_ledoux_gaussian_halfspace_eq.2] at hle
  have hprof_pos : 0 < gaussianIsoperimetricProfile
      (gaussianMeasure1D.real gaussianHalfSpace1D) := by
    rw [measureReal_gaussianMeasure1D_gaussianHalfSpace1D]
    exact gaussianIsoperimetricProfile_pos ⟨by norm_num, by norm_num⟩
  have hsqrt_gt : 1 < Real.sqrt K' := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hK'
  have hmul_gt : gaussianIsoperimetricProfile (gaussianMeasure1D.real gaussianHalfSpace1D) <
      Real.sqrt K' * gaussianIsoperimetricProfile (gaussianMeasure1D.real gaussianHalfSpace1D) :=
    lt_mul_of_one_lt_left hprof_pos hsqrt_gt
  have hlt : ENNReal.ofReal
        (gaussianIsoperimetricProfile (gaussianMeasure1D.real gaussianHalfSpace1D)) <
      ENNReal.ofReal
        (Real.sqrt K' *
          gaussianIsoperimetricProfile (gaussianMeasure1D.real gaussianHalfSpace1D)) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos (zero_lt_one.trans hsqrt_gt) hprof_pos)).mpr hmul_gt
  exact hle.not_gt hlt

end BaseCasesAndSharpness

/-! ### 6. Explicit Needle Decomposition Inhabitant and Curvature Sharpness (Standard Axioms) -/

section NeedleInhabitantAndSharpness

/-- **Explicit Balanced Needle Decomposition on the Standard 1D Gaussian Space** (unconditional
under standard Lean axioms): on `(ℝ¹, riemannianFinsler 1, γ₁)` (where `Ric_∞ = 1`), the
bounded compactly supported zero-mean function `f(x) = 1_{[-1, 0)}(x₀) - 1_{(0, 1]}(x₀)` admits
an explicit single-needle `FinslerNeedleDecomposition` at curvature threshold `K = 1`. -/
theorem ohta_needle_decomposition_gaussian1D_example :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      Measurable f ∧
      (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧
      (∃ S : Set (EuclideanSpace ℝ (Fin 1)), IsCompact S ∧ ∀ x, x ∉ S → f x = 0) ∧
      (∫ x, f x ∂gaussianMeasure1D = 0) ∧
      (∃ x, f x ≠ 0) ∧
      Nonempty (FinslerNeedleDecomposition 1 (riemannianFinsler 1) gaussianMeasure1D 1 f) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let e : E₁ ≃ₗᵢ[ℝ] ℝ := euclideanFinOneEquiv
  let g : ℝ → ℝ := fun t ↦
    (Set.Ico (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) t -
      (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t
  let f : E₁ → ℝ := fun x ↦ g (x 0)
  have hg_meas : Measurable g :=
    (measurable_const.indicator measurableSet_Ico).sub
      (measurable_const.indicator measurableSet_Ioc)
  have hf_meas : Measurable f := hg_meas.comp e.continuous.measurable
  have hg_abs : ∀ t : ℝ, |g t| ≤ 1 := fun t ↦ by
    by_cases h1 : t ∈ Set.Ico (-1 : ℝ) 0
    · have h2 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by linarith [h1.2, h.1]
      simp [g, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · by_cases h2 : t ∈ Set.Ioc (0 : ℝ) 1
      · simp [g, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
      · simp [g, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hf_bdd : ∃ C : ℝ, ∀ x : E₁, |f x| ≤ C := ⟨1, fun x ↦ hg_abs (x 0)⟩
  have hf_supp : ∃ S : Set E₁, IsCompact S ∧ ∀ x : E₁, x ∉ S → f x = 0 := by
    refine ⟨Metric.closedBall (0 : E₁) 1, isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have habs : 1 < |x 0| := by
      have hnorm : ‖x 0‖ = ‖x‖ := e.norm_map x
      rwa [← Real.norm_eq_abs, hnorm]
    have h1 : x 0 ∉ Set.Ico (-1 : ℝ) 0 := fun h ↦ by
      rcases lt_or_gt_of_ne (ne_of_lt h.2) with hlt | hgt
      · linarith [(abs_of_neg hlt) ▸ habs, h.1]
      · linarith [h.2]
    have h2 : x 0 ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by
      linarith [(abs_of_pos h.1) ▸ habs, h.2]
    simp [f, g, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hg_odd : ∀ t : ℝ, g (-t) = -g t := fun t ↦ by
    have hmem1 : -t ∈ Set.Ico (-1 : ℝ) 0 ↔ t ∈ Set.Ioc (0 : ℝ) 1 := by
      simp only [Set.mem_Ico, Set.mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
    have hmem2 : -t ∈ Set.Ioc (0 : ℝ) 1 ↔ t ∈ Set.Ico (-1 : ℝ) 0 := by
      simp only [Set.mem_Ico, Set.mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
    by_cases h1 : t ∈ Set.Ico (-1 : ℝ) 0
    · have h2 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by linarith [h1.2, h.1]
      simp [g, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (mt hmem1.mp h2), Set.indicator_of_mem (hmem2.mpr h1)]
    · by_cases h2 : t ∈ Set.Ioc (0 : ℝ) 1
      · simp [g, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem (hmem1.mpr h2), Set.indicator_of_notMem (mt hmem2.mp h1)]
      · simp [g, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem (mt hmem1.mp h2), Set.indicator_of_notMem (mt hmem2.mp h1)]
  have hg_int : Integrable g (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hg_abs t)
  have hg_mean : ∫ t, g t ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
    have hpdf_meas : Measurable (ProbabilityTheory.gaussianPDF 0 1) := by
      rw [ProbabilityTheory.gaussianPDF_def]
      exact ((TauCeti.Probability.contDiff_gaussianPDFReal 0 1
        (n := ∞)).continuous.measurable).ennreal_ofReal
    have hlt_top : ∀ᵐ t ∂(volume : Measure ℝ), ProbabilityTheory.gaussianPDF 0 1 t < ⊤ :=
      Filter.Eventually.of_forall fun t ↦ by
        rw [ProbabilityTheory.gaussianPDF_def]; exact ENNReal.ofReal_lt_top
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul hpdf_meas hlt_top]
    have heq_fn : (fun t ↦ (ProbabilityTheory.gaussianPDF 0 1 t).toReal • g t) =
        fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * g t := by
      ext t
      rw [smul_eq_mul, ProbabilityTheory.gaussianPDF_def,
        ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)]
    rw [heq_fn]
    have hodd_prod : ∀ t : ℝ,
        ProbabilityTheory.gaussianPDFReal 0 1 (-t) * g (-t) =
          -(ProbabilityTheory.gaussianPDFReal 0 1 t * g t) := fun t ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one, neg_sq, hg_odd]
      ring
    have hcomp : ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 (-t) * g (-t) =
        ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t * g t :=
      MeasureTheory.integral_neg_eq_self (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * g t)
        volume
    simp_rw [hodd_prod, integral_neg] at hcomp
    linarith
  have hf_mean : ∫ x, f x ∂gaussianMeasure1D = 0 := by
    have hfe : (fun t : ℝ ↦ f (e.symm t)) = g :=
      funext fun t ↦ congrArg g (euclideanFinOneEquiv_symm_apply_zero t)
    rw [gaussianMeasure1D_eq_map,
      integral_map e.symm.continuous.measurable.aemeasurable
        hf_meas.aestronglyMeasurable, hfe]
    exact hg_mean
  have hf_ne : ∃ x : E₁, f x ≠ 0 := by
    refine ⟨e.symm (-(1 / 2 : ℝ)), ?_⟩
    have h1 : (-(1 / 2 : ℝ)) ∈ Set.Ico (-1 : ℝ) 0 := ⟨by norm_num, by norm_num⟩
    have h2 : (-(1 / 2 : ℝ)) ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by linarith [h.1]
    have h0 : (e.symm (-(1 / 2 : ℝ))) 0 = -(1 / 2 : ℝ) :=
      euclideanFinOneEquiv_symm_apply_zero _
    dsimp only [f, g]
    rw [h0, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    norm_num
  have hmfderiv : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) e.symm t 1 = e.symm 1 := fun t ↦ by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) e.symm.toContinuousLinearMap t) 1 = e.symm 1
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  let F₀ : E₁ → E₁ → ℝ := fun _ w ↦ ‖w‖
  have hchartF : ∀ x : E₁, chartFinsler 1 (riemannianFinsler 1) x = F₀ := fun x ↦ by
    ext u w
    have hu : (extChartAt (𝓡 1) x).symm u = u := by
      rw [extChartAt_model_space_eq_id]; rfl
    have hsymm : (trivializationAt E₁ (TangentSpace (𝓡 1)) x).symm u w = w := by
      rw [← (trivializationAt E₁ (TangentSpace (𝓡 1)) x).symmL_apply (R := ℝ) (by simp),
        TangentBundle.symmL_model_space]
      rfl
    rw [chartFinsler_apply, riemannianFinsler_apply, hu,
      norm_tangentSpace_vectorSpace (F := E₁), NormedSpace.fromTangentSpace_apply, hsymm]
  have hchartσ : ∀ x : E₁, chartMeasureDensity 1 gaussianMeasure1D x = gaussianDensity1D :=
    fun x ↦ by
      ext u
      exact chartMeasureDensity_eq_of_represents isSmoothPositiveMeasure_gaussianMeasure1D
        contDiff_gaussianDensity1D.continuous.continuousOn
        (fun v _ ↦ (gaussianDensity1D_pos v).le)
        (fun s hs _ ↦ by simp [gaussianMeasure1D_def, withDensity_apply _ hs]) (by simp)
  have hgenDist : ∀ u w : E₁,
      generalDistortion F₀ gaussianDensity1D u w =
        (u 0) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) := fun u w ↦ by
    have hc_pos : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
    have hexp_pos : 0 < Real.exp (-(u 0) ^ 2 / 2) := Real.exp_pos _
    rw [generalDistortion_def, fundamentalMatrix_norm, Matrix.det_one, Real.sqrt_one, one_div,
      Real.log_inv, gaussianDensity1D_apply, Real.log_mul hc_pos.ne' hexp_pos.ne',
      Real.log_exp, one_div, Real.log_inv]
    ring
  let N : FinslerNeedle 1 (riemannianFinsler 1) gaussianMeasure1D 1 :=
    { domain := Set.univ
      nonempty_domain := Set.univ_nonempty
      isOpen_domain := isOpen_univ
      convex_domain := convex_univ
      curve := e.symm
      measurable_curve := e.symm.continuous.measurable
      contMDiffOn_curve := e.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffOn
      unit_speed := fun t _ ↦ by
        rw [riemannianFinsler_apply, norm_tangentSpace_vectorSpace (F := E₁),
          NormedSpace.fromTangentSpace_apply, hmfderiv t, e.symm.norm_map, Real.norm_eq_abs,
          abs_one]
      dist_eq := fun s t _ _ hst ↦ by
        rw [finslerDist_riemannianFinsler_euclidean, e.symm.isometry.dist_eq, Real.dist_eq,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      distortion := fun t ↦ t ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi))
      distortionDeriv := fun t ↦ t
      hasDerivAt_distortion := fun t _ ↦ by
        have h := ((hasDerivAt_pow 2 t).div_const 2).add_const (Real.log (Real.sqrt (2 * Real.pi)))
        exact h.congr_deriv (by ring)
      continuousOn_distortionDeriv := continuous_id.continuousOn
      distortion_eq := fun t _ ↦ by
        have hv_ne : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) e.symm t 1 ≠ 0 := by
          rw [hmfderiv t]
          intro h0
          have h0' : e.symm (1 : ℝ) = (0 : E₁) := h0
          have hn : ‖e.symm (1 : ℝ)‖ = 0 := by rw [h0', norm_zero]
          rw [e.symm.norm_map, Real.norm_eq_abs, abs_one] at hn
          norm_num at hn
        rw [manifoldDistortion_of_ne_zero _ _ (e.symm t) hv_ne, hchartF, hchartσ, hgenDist]
        have h0 : (e.symm t) 0 = t := euclideanFinOneEquiv_symm_apply_zero t
        simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, h0]
      jacobian := fun _ ↦ 1
      jacobian_pos := fun _ _ ↦ zero_lt_one
      continuousOn_jacobian := continuousOn_const
      logJacDeriv := fun _ ↦ 0
      intervalIntegrable_logJacDeriv := fun _ _ _ _ ↦ intervalIntegrable_const
      intervalIntegrable_logJacDeriv_sq := fun _ _ _ _ ↦ by simp
      log_jacobian_sub := fun _ _ _ _ ↦ by simp
      riccati_le := fun s t _ _ _ ↦ by simp }
  have hN_dens : ∀ t : ℝ, N.density t = ProbabilityTheory.gaussianPDFReal 0 1 t := fun t ↦ by
    rw [FinslerNeedle.density_def, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
    dsimp only [N]
    rw [mul_one, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hpos, mul_comm]
  have hN_param : N.paramMeasure = ProbabilityTheory.gaussianReal 0 1 := by
    rw [FinslerNeedle.paramMeasure_def, Measure.restrict_univ,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
    congr 1; ext t
    rw [hN_dens, ProbabilityTheory.gaussianPDF_def]
  have hN_meas : N.measure = gaussianMeasure1D := by
    rw [FinslerNeedle.measure_def, hN_param]
    exact gaussianMeasure1D_eq_map.symm
  have hfg : (fun t ↦ f (N.curve t)) = g := by
    ext t
    exact congrArg g (euclideanFinOneEquiv_symm_apply_zero t)
  have hIic_nn : ∀ s : ℝ, 0 ≤ ∫ t in Set.Iic s, g t ∂(ProbabilityTheory.gaussianReal 0 1) :=
    fun s ↦ by
      rcases le_or_gt s 0 with hs | hs
      · refine setIntegral_nonneg measurableSet_Iic fun t ht ↦ ?_
        have h2 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by linarith [Set.mem_Iic.mp ht, h.1]
        by_cases h1 : t ∈ Set.Ico (-1 : ℝ) 0
        · simp [g, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
        · simp [g, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · have hsplit := integral_add_compl (s := Set.Iic s) measurableSet_Iic hg_int
        rw [hg_mean, Set.compl_Iic] at hsplit
        have hIoi_le : ∫ t in Set.Ioi s, g t ∂(ProbabilityTheory.gaussianReal 0 1) ≤ 0 := by
          refine setIntegral_nonpos measurableSet_Ioi fun t ht ↦ ?_
          have h1 : t ∉ Set.Ico (-1 : ℝ) 0 := fun h ↦ by linarith [Set.mem_Ioi.mp ht, h.2]
          by_cases h2 : t ∈ Set.Ioc (0 : ℝ) 1
          · simp [g, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
          · simp [g, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        linarith
  refine ⟨f, hf_meas, hf_bdd, hf_supp, hf_mean, hf_ne, ⟨{
    Index := PUnit
    measSpace := inferInstance
    indexMeasure := Measure.dirac PUnit.unit
    transportSet := Set.univ
    measurableSet_transportSet := MeasurableSet.univ
    ae_eq_zero_of_notMem := Filter.Eventually.of_forall fun _ h ↦ (h (Set.mem_univ _)).elim
    needle := fun _ ↦ N
    measurable_measure := fun _ _ ↦ measurable_const
    disintegration := fun E _ ↦ by rw [Set.inter_univ, lintegral_dirac, hN_meas]
    ae_integrable := Filter.Eventually.of_forall fun _ ↦ by rw [hfg, hN_param]; exact hg_int
    ae_integral_eq_zero := Filter.Eventually.of_forall fun _ ↦ by rw [hfg, hN_param]; exact hg_mean
    ae_integral_Iic_nonneg := Filter.Eventually.of_forall fun _ s _ ↦ by
      rw [hfg, hN_param]; exact hIic_nn s }⟩⟩

/-- **Sharpness of the Curvature Threshold `K` in Ohta's Needle Decomposition Theorem**
(unconditional under standard Lean axioms): on `(ℝ¹, riemannianFinsler 1, γ₁)` (where `Ric_∞ = 1`),
for every `K' > 1`, not every bounded measurable compactly supported zero-mean function admits a
balanced `FinslerNeedleDecomposition` at curvature threshold `K'`. -/
theorem not_ohta_needle_decomposition_gaussian_of_gt_one {K' : ℝ} (hK' : 1 < K') :
    ¬ (∀ {f : EuclideanSpace ℝ (Fin 1) → ℝ}, Measurable f →
        (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        (∃ S : Set (EuclideanSpace ℝ (Fin 1)), IsCompact S ∧ ∀ x, x ∉ S → f x = 0) →
        ∫ x, f x ∂gaussianMeasure1D = 0 →
        Nonempty (FinslerNeedleDecomposition 1 (riemannianFinsler 1) gaussianMeasure1D K' f)) := by
  intro hneedle
  refine not_bakry_ledoux_gaussian_of_gt_one hK' ?_
  intro E hE
  exact bakry_ledoux_of_needle_decomposition (by norm_num : 1 ≤ 1)
    (isFinslerStructure_riemannianFinsler_euclidean 1)
    (isForwardComplete_iff.mp (isForwardComplete_riemannianFinsler_euclidean 1))
    (zero_lt_one.trans hK')
    (fun {f} hf_m hf_b hf_s hf_z ↦ hneedle hf_m hf_b hf_s hf_z)
    hE

end NeedleInhabitantAndSharpness

end PaperLib.FinslerGeometry

