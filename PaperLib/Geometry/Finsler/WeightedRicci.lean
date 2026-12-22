module

public import PaperLib.Geometry.Finsler.ManifoldMetric
public import PaperLib.Geometry.Finsler.SmoothMeasure
public import PaperLib.Geometry.Finsler.SprayCurvature
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Manifold Weighted Ricci Curvature on Smooth Finsler Measure Spaces

Manifold-level distortion, Shen's $S$-curvature and its geodesic derivative $\dot{S}$, the spray
Finsler Ricci scalar, and Ohta's weighted Ricci curvatures $\mathrm{Ric}_N$ and
$\mathrm{Ric}_\infty$ on smooth $n$-dimensional Finsler measure spaces $(M, F, \mathfrak{m})$,
together with velocity homogeneity, reverse-metric symmetry, parameter monotonicity, measure
rescaling invariance, Riemannian specialization, and round-sphere instantiation, proved under
standard Lean axioms.

## Main declarations

- **Local congruence on open Euclidean domains**: `sprayCoeff_congr_on`, `sprayRiemann_congr_on`,
  `finslerRicci_congr_on`, `generalDistortion_congr_on`, `generalSCurvature_congr_on`,
  `generalDotSCurvature_congr_on`.
- **Manifold weighted curvatures & lower-bound predicates**: `manifoldDistortion`,
  `manifoldSCurvature`, `manifoldDotSCurvature`, `manifoldFinslerRicci`, `weightedRicciN`,
  `weightedRicciInfty`, `HasWeightedRicciNLowerBound`, `HasWeightedRicciInftyLowerBound`.
- **Homogeneity, orientation reversal, monotonicity & measure rescaling**:
  `IsFinslerStructure.manifoldDistortion_smul_pos`,
  `IsFinslerStructure.manifoldSCurvature_smul_pos`,
  `IsFinslerStructure.manifoldDotSCurvature_smul_pos`,
  `IsFinslerStructure.manifoldFinslerRicci_smul_pos`,
  `IsFinslerStructure.weightedRicciN_smul_pos`, `IsFinslerStructure.weightedRicciInfty_smul_pos`,
  `manifoldDistortion_reverseFinsler`, `manifoldSCurvature_reverseFinsler`,
  `manifoldDotSCurvature_reverseFinsler`, `manifoldFinslerRicci_reverseFinsler`,
  `weightedRicciN_reverseFinsler`, `weightedRicciInfty_reverseFinsler`,
  `hasWeightedRicciNLowerBound_reverseFinsler_iff`,
  `hasWeightedRicciInftyLowerBound_reverseFinsler_iff`, `weightedRicciN_le_weightedRicciInfty`,
  `HasWeightedRicciNLowerBound.toInfty`, `HasWeightedRicciInftyLowerBound.mono`,
  `IsSmoothPositiveMeasure.manifoldDistortion_smul_ofReal`,
  `IsSmoothPositiveMeasure.manifoldSCurvature_smul_ofReal`,
  `IsSmoothPositiveMeasure.manifoldDotSCurvature_smul_ofReal`,
  `IsSmoothPositiveMeasure.weightedRicciN_smul_ofReal`,
  `IsSmoothPositiveMeasure.weightedRicciInfty_smul_ofReal`.
- **Riemannian specialization & round sphere**: `manifoldFinslerRicci_riemannianFinsler`,
  `manifoldDistortion_riemannianVolume`, `manifoldSCurvature_riemannianVolume`,
  `manifoldDotSCurvature_riemannianVolume`, `weightedRicciInfty_riemannianVolume`,
  `weightedRicciN_riemannianVolume`, `manifoldDistortion_normalizedRiemannianVolume_of_ne_zero`,
  `abs_manifoldDistortion_normalizedRiemannianVolume_le`,
  `weightedRicciInfty_normalizedRiemannianVolume`, `weightedRicciN_normalizedRiemannianVolume`,
  `weightedRicciInfty_sphere`, `hasWeightedRicciInftyLowerBound_sphere`,
  `abs_manifoldDistortion_sphere_le`, `exists_finslerProbabilitySpace_sphere_two`.

## Source correspondence

- Z. Shen, *Lectures on Finsler Geometry*, World Scientific, 2001, Sections 6.1 and 7.3.
- S. Ohta, *Finsler interpolation inequalities*, Calc. Var. Partial Differential Equations 36
  (2009), 211–249; S. Ohta, *Comparison Finsler Geometry*, Springer, 2021, Chapter 7.

## References

* Xinyue Cheng, Yalu Feng, *Concentration and relevant properties of Finsler metric measure
  manifolds*, arXiv:2512.00703 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function MeasureTheory Metric Module Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace FinslerGeometry

/-! ### 1. Local Congruence of Spray and Weighted Curvature Quantities on Open Domains -/

section LocalCongruence
variable {n : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Local congruence of `sprayCoeff` when `F₁` and `F₂` agree on an open set `U`. -/
theorem sprayCoeff_congr_on (hU : IsOpen U) (hF : ∀ z ∈ U, F₁ z = F₂ z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    sprayCoeff F₁ x y = sprayCoeff F₂ x y := by
  have hpos : posDerivHalfSq F₁ x y = posDerivHalfSq F₂ x y := by
    have heq : (fun z ↦ halfSq (F₁ z) y) =ᶠ[𝓝 x] fun z ↦ halfSq (F₂ z) y := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [hF z hz]
    rw [posDerivHalfSq_def, posDerivHalfSq_def, heq.fderiv_eq]
  have hvel : fderiv ℝ (fun z ↦ velDerivHalfSq F₁ z y) x =
      fderiv ℝ (fun z ↦ velDerivHalfSq F₂ z y) x := by
    have heq : (fun z ↦ velDerivHalfSq F₁ z y) =ᶠ[𝓝 x] fun z ↦ velDerivHalfSq F₂ z y := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [velDerivHalfSq_def, velDerivHalfSq_def, hF z hz]
    exact heq.fderiv_eq
  have hrhs : sprayRHS F₁ x y = sprayRHS F₂ x y := by
    ext1 w
    rw [sprayRHS_apply, sprayRHS_apply, hpos, hvel]
  rw [sprayCoeff_def, sprayCoeff_def, hF x hx, hrhs]

/-- Local congruence of `nonlinearConn` when `F₁` and `F₂` agree on an open set `U`. -/
theorem nonlinearConn_congr_on (hU : IsOpen U) (hF : ∀ z ∈ U, F₁ z = F₂ z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    nonlinearConn F₁ x y = nonlinearConn F₂ x y := by
  have heq : sprayCoeff F₁ x = sprayCoeff F₂ x :=
    funext fun v ↦ sprayCoeff_congr_on hU hF hx v
  rw [nonlinearConn_def, nonlinearConn_def, heq]

/-- Local congruence of `berwaldConn` when `F₁` and `F₂` agree on an open set `U`. -/
theorem berwaldConn_congr_on (hU : IsOpen U) (hF : ∀ z ∈ U, F₁ z = F₂ z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    berwaldConn F₁ x y = berwaldConn F₂ x y := by
  have heq : nonlinearConn F₁ x = nonlinearConn F₂ x :=
    funext fun v ↦ nonlinearConn_congr_on hU hF hx v
  rw [berwaldConn_def, berwaldConn_def, heq]

/-- Local congruence of `sprayRiemann` when `F₁` and `F₂` agree on an open set `U`. -/
theorem sprayRiemann_congr_on (hU : IsOpen U) (hF : ∀ z ∈ U, F₁ z = F₂ z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    sprayRiemann F₁ x y = sprayRiemann F₂ x y := by
  have h1 : fderiv ℝ (fun z ↦ sprayCoeff F₁ z y) x =
      fderiv ℝ (fun z ↦ sprayCoeff F₂ z y) x := by
    have heq : (fun z ↦ sprayCoeff F₁ z y) =ᶠ[𝓝 x] fun z ↦ sprayCoeff F₂ z y := by
      filter_upwards [hU.mem_nhds hx] with z hz using sprayCoeff_congr_on hU hF hz y
    exact heq.fderiv_eq
  have h2 : fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F₁ z v) x y) y =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F₂ z v) x y) y := by
    have heq : (fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F₁ z v) x y) =
        fun v ↦ fderiv ℝ (fun z ↦ sprayCoeff F₂ z v) x y := by
      ext1 v
      have hz : (fun z ↦ sprayCoeff F₁ z v) =ᶠ[𝓝 x] fun z ↦ sprayCoeff F₂ z v := by
        filter_upwards [hU.mem_nhds hx] with z hz using sprayCoeff_congr_on hU hF hz v
      rw [hz.fderiv_eq]
    rw [heq]
  ext1 w
  rw [sprayRiemann_apply, sprayRiemann_apply, h1, h2, berwaldConn_congr_on hU hF hx y,
    sprayCoeff_congr_on hU hF hx y, nonlinearConn_congr_on hU hF hx y]

/-- Local congruence of `finslerRicci` when `F₁` and `F₂` agree on an open set `U`. -/
theorem finslerRicci_congr_on (hU : IsOpen U) (hF : ∀ z ∈ U, F₁ z = F₂ z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    finslerRicci F₁ x y = finslerRicci F₂ x y := by
  rw [finslerRicci_def, finslerRicci_def, sprayRiemann_congr_on hU hF hx y]

/-- Pointwise congruence of `generalDistortion` from agreement of `F₁ x = F₂ x` and `σ₁ x = σ₂ x`.
-/
theorem generalDistortion_congr_on (hF : ∀ z ∈ U, F₁ z = F₂ z) (hσ : ∀ z ∈ U, σ₁ z = σ₂ z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (y : EuclideanSpace ℝ (Fin n)) :
    generalDistortion F₁ σ₁ x y = generalDistortion F₂ σ₂ x y := by
  rw [generalDistortion_def, generalDistortion_def, hF x hx, hσ x hx]

/-- Local congruence of `generalSCurvature` when `(F₁, σ₁)` and `(F₂, σ₂)` agree on an open set
`U`. -/
theorem generalSCurvature_congr_on (hU : IsOpen U) (hF : ∀ z ∈ U, F₁ z = F₂ z)
    (hσ : ∀ z ∈ U, σ₁ z = σ₂ z) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (y : EuclideanSpace ℝ (Fin n)) :
    generalSCurvature F₁ σ₁ x y = generalSCurvature F₂ σ₂ x y := by
  have heq : Function.uncurry (generalDistortion F₁ σ₁) =ᶠ[𝓝 (x, y)]
      Function.uncurry (generalDistortion F₂ σ₂) := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ y⟩] with p hp
    exact generalDistortion_congr_on hF hσ hp.1 p.2
  rw [generalSCurvature_def, generalSCurvature_def, heq.fderiv_eq, sprayCoeff_congr_on hU hF hx y]

/-- Local congruence of `generalDotSCurvature` when `(F₁, σ₁)` and `(F₂, σ₂)` agree on an open
set `U`. -/
theorem generalDotSCurvature_congr_on (hU : IsOpen U) (hF : ∀ z ∈ U, F₁ z = F₂ z)
    (hσ : ∀ z ∈ U, σ₁ z = σ₂ z) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (y : EuclideanSpace ℝ (Fin n)) :
    generalDotSCurvature F₁ σ₁ x y = generalDotSCurvature F₂ σ₂ x y := by
  have heq : Function.uncurry (generalSCurvature F₁ σ₁) =ᶠ[𝓝 (x, y)]
      Function.uncurry (generalSCurvature F₂ σ₂) := by
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ y⟩] with p hp
    exact generalSCurvature_congr_on hU hF hσ hp.1 p.2
  rw [generalDotSCurvature_def, generalDotSCurvature_def, heq.fderiv_eq,
    sprayCoeff_congr_on hU hF hx y]

end LocalCongruence

/-! ### 2. Manifold Distortion, $S$-Curvature, Finsler Ricci, and Weighted Ricci Curvatures -/

section ManifoldCurvatureDefs
variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

/-- **Manifold Distortion** `τ_𝔪(x, y)` of a Finsler functional `F` relative to a measure `𝔪`,
evaluated in the basepoint chart `extChartAt (𝓡 n) x` at `(extChartAt (𝓡 n) x x, dφ_x(y))` for
`y ≠ 0`, and `0` at `y = 0`. -/
noncomputable def manifoldDistortion [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) : ℝ := by
  classical
  exact if y = 0 then 0
    else generalDistortion (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
      (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y)

/-- **Manifold $S$-Curvature** `S_𝔪(x, y)` along the geodesic spray of `F` relative to `𝔪`,
evaluated in the basepoint chart at `x` for `y ≠ 0`, and `0` at `y = 0`. -/
noncomputable def manifoldSCurvature [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) : ℝ := by
  classical
  exact if y = 0 then 0
    else generalSCurvature (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
      (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y)

/-- **Geodesic Derivative $\dot{S}_{\mathfrak{m}}(x, y)$** of the $S$-curvature along the geodesic
spray of `F` relative to `𝔪`, with `manifoldDotSCurvature n F 𝔪 x 0 = 0`. -/
noncomputable def manifoldDotSCurvature [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) : ℝ := by
  classical
  exact if y = 0 then 0
    else generalDotSCurvature (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
      (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y)

/-- **Manifold Finsler Ricci Scalar** `Ric_F(x, y)`, evaluated as the trace of the spray Riemann
curvature operator in the basepoint chart at `x` for `y ≠ 0`, and `0` at `y = 0`. -/
noncomputable def manifoldFinslerRicci
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) (y : TangentSpace (𝓡 n) x) : ℝ := by
  classical
  exact if y = 0 then 0
    else finslerRicci (chartFinsler n F x)
      (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y)

/-- **Ohta's $N$-Weighted Finsler Ricci Curvature**
`Ric_N(x, y) = Ric_F(x, y) + Ṡ_𝔪(x, y) - S_𝔪(x, y)² / (N - n)`. -/
noncomputable def weightedRicciN [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (N : ℝ)
    (x : M) (y : TangentSpace (𝓡 n) x) : ℝ :=
  manifoldFinslerRicci n F x y + manifoldDotSCurvature n F 𝔪 x y -
    (manifoldSCurvature n F 𝔪 x y) ^ 2 / (N - (n : ℝ))

/-- **Ohta's $\infty$-Weighted Finsler Ricci Curvature**
`Ric_∞(x, y) = Ric_F(x, y) + Ṡ_𝔪(x, y)`. -/
noncomputable def weightedRicciInfty [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) : ℝ :=
  manifoldFinslerRicci n F x y + manifoldDotSCurvature n F 𝔪 x y

/-- Curvature-dimension lower bound `Ric_N ≥ K` on the slit tangent bundle `TM \ 0`:
`K * F(x, y)² ≤ weightedRicciN n F 𝔪 N x y` for every `x : M` and `y ≠ 0`. -/
def HasWeightedRicciNLowerBound [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (N K : ℝ) : Prop :=
  ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 →
    K * F x y ^ 2 ≤ weightedRicciN n F 𝔪 N x y

/-- Curvature-dimension lower bound `Ric_∞ ≥ K` on the slit tangent bundle `TM \ 0`:
`K * F(x, y)² ≤ weightedRicciInfty n F 𝔪 x y` for every `x : M` and `y ≠ 0`. -/
def HasWeightedRicciInftyLowerBound [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (K : ℝ) : Prop :=
  ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 →
    K * F x y ^ 2 ≤ weightedRicciInfty n F 𝔪 x y

end ManifoldCurvatureDefs

section ManifoldCurvatureBasic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

theorem manifoldDistortion_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldDistortion n F 𝔪 x y = by
      classical
      exact if y = 0 then 0
        else generalDistortion (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
          (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y) := by rfl

@[simp, grind =]
theorem manifoldDistortion_zero [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (x : M) :
    manifoldDistortion n F 𝔪 x 0 = 0 := by classical simp [manifoldDistortion_def]

theorem manifoldDistortion_of_ne_zero [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) :
    manifoldDistortion n F 𝔪 x y =
      generalDistortion (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
        (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y) := by
  classical simp [manifoldDistortion_def, hy]

theorem manifoldSCurvature_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldSCurvature n F 𝔪 x y = by
      classical
      exact if y = 0 then 0
        else generalSCurvature (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
          (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y) := by rfl

@[simp, grind =]
theorem manifoldSCurvature_zero [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (x : M) :
    manifoldSCurvature n F 𝔪 x 0 = 0 := by classical simp [manifoldSCurvature_def]

theorem manifoldSCurvature_of_ne_zero [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) :
    manifoldSCurvature n F 𝔪 x y =
      generalSCurvature (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
        (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y) := by
  classical simp [manifoldSCurvature_def, hy]

theorem manifoldDotSCurvature_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldDotSCurvature n F 𝔪 x y = by
      classical
      exact if y = 0 then 0
        else generalDotSCurvature (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
          (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y) := by rfl

@[simp, grind =]
theorem manifoldDotSCurvature_zero [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (x : M) :
    manifoldDotSCurvature n F 𝔪 x 0 = 0 := by classical simp [manifoldDotSCurvature_def]

theorem manifoldDotSCurvature_of_ne_zero [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) :
    manifoldDotSCurvature n F 𝔪 x y =
      generalDotSCurvature (chartFinsler n F x) (chartMeasureDensity n 𝔪 x)
        (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y) := by
  classical simp [manifoldDotSCurvature_def, hy]

theorem manifoldFinslerRicci_def
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldFinslerRicci n F x y = by
      classical
      exact if y = 0 then 0
        else finslerRicci (chartFinsler n F x)
          (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y) := by rfl

@[simp, grind =]
theorem manifoldFinslerRicci_zero (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) :
    manifoldFinslerRicci n F x 0 = 0 := by classical simp [manifoldFinslerRicci_def]

theorem manifoldFinslerRicci_of_ne_zero
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) :
    manifoldFinslerRicci n F x y = finslerRicci (chartFinsler n F x)
      (extChartAt (𝓡 n) x x) (mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y) := by
  classical simp [manifoldFinslerRicci_def, hy]

theorem weightedRicciN_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (N : ℝ) :
    weightedRicciN n F 𝔪 N = fun x y ↦
      manifoldFinslerRicci n F x y + manifoldDotSCurvature n F 𝔪 x y -
        (manifoldSCurvature n F 𝔪 x y) ^ 2 / (N - (n : ℝ)) := by rfl

@[simp, grind =]
theorem weightedRicciN_apply [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (N : ℝ)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciN n F 𝔪 N x y =
      manifoldFinslerRicci n F x y + manifoldDotSCurvature n F 𝔪 x y -
        (manifoldSCurvature n F 𝔪 x y) ^ 2 / (N - (n : ℝ)) := by rfl

/-- `weightedRicciN` vanishes at the zero tangent vector. -/
theorem weightedRicciN_zero [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (N : ℝ) (x : M) :
    weightedRicciN n F 𝔪 N x 0 = 0 := by simp

theorem weightedRicciInfty_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) :
    weightedRicciInfty n F 𝔪 = fun x y ↦
      manifoldFinslerRicci n F x y + manifoldDotSCurvature n F 𝔪 x y := by rfl

@[simp, grind =]
theorem weightedRicciInfty_apply [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciInfty n F 𝔪 x y =
      manifoldFinslerRicci n F x y + manifoldDotSCurvature n F 𝔪 x y := by rfl

/-- `weightedRicciInfty` vanishes at the zero tangent vector. -/
theorem weightedRicciInfty_zero [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (x : M) :
    weightedRicciInfty n F 𝔪 x 0 = 0 := by simp

theorem hasWeightedRicciNLowerBound_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (N K : ℝ) :
    HasWeightedRicciNLowerBound n F 𝔪 N K =
      ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 →
        K * F x y ^ 2 ≤ weightedRicciN n F 𝔪 N x y := by rfl

@[simp, grind =]
theorem hasWeightedRicciNLowerBound_iff [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {N K : ℝ} :
    HasWeightedRicciNLowerBound n F 𝔪 N K ↔
      ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 →
        K * F x y ^ 2 ≤ weightedRicciN n F 𝔪 N x y := by rfl

theorem hasWeightedRicciInftyLowerBound_def [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) (K : ℝ) :
    HasWeightedRicciInftyLowerBound n F 𝔪 K =
      ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 →
        K * F x y ^ 2 ≤ weightedRicciInfty n F 𝔪 x y := by rfl

@[simp, grind =]
theorem hasWeightedRicciInftyLowerBound_iff [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {K : ℝ} :
    HasWeightedRicciInftyLowerBound n F 𝔪 K ↔
      ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 →
        K * F x y ^ 2 ≤ weightedRicciInfty n F 𝔪 x y := by rfl

/-- Monotonicity `weightedRicciN ≤ weightedRicciInfty` for every `N > n`. -/
theorem weightedRicciN_le_weightedRicciInfty [MeasurableSpace M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (𝔪 : Measure M) {N : ℝ} (hN : (n : ℝ) < N)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciN n F 𝔪 N x y ≤ weightedRicciInfty n F 𝔪 x y := by
  have hnonneg : 0 ≤ (manifoldSCurvature n F 𝔪 x y) ^ 2 / (N - (n : ℝ)) :=
    div_nonneg (sq_nonneg _) (sub_pos.mpr hN).le
  linarith [weightedRicciN_apply F 𝔪 N x y, weightedRicciInfty_apply F 𝔪 x y]

/-- Any lower bound `Ric_N ≥ K` with `N > n` implies `Ric_∞ ≥ K`. -/
theorem HasWeightedRicciNLowerBound.toInfty [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {N K : ℝ}
    (h : HasWeightedRicciNLowerBound n F 𝔪 N K) (hN : (n : ℝ) < N) :
    HasWeightedRicciInftyLowerBound n F 𝔪 K :=
  fun x y hy ↦ (h x y hy).trans (weightedRicciN_le_weightedRicciInfty F 𝔪 hN x y)

/-- Monotonicity of `HasWeightedRicciInftyLowerBound` in the lower-bound constant `K₁ ≤ K₂`. -/
theorem HasWeightedRicciInftyLowerBound.mono [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {K₁ K₂ : ℝ}
    (h : HasWeightedRicciInftyLowerBound n F 𝔪 K₂) (hK : K₁ ≤ K₂) :
    HasWeightedRicciInftyLowerBound n F 𝔪 K₁ :=
  fun x y hy ↦ (mul_le_mul_of_nonneg_right hK (sq_nonneg (F x y))).trans (h x y hy)

/-- Monotonicity of `HasWeightedRicciNLowerBound` in the lower-bound constant `K₁ ≤ K₂`. -/
theorem HasWeightedRicciNLowerBound.mono_right [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} {𝔪 : Measure M} {N K₁ K₂ : ℝ}
    (h : HasWeightedRicciNLowerBound n F 𝔪 N K₂) (hK : K₁ ≤ K₂) :
    HasWeightedRicciNLowerBound n F 𝔪 N K₁ :=
  fun x y hy ↦ (mul_le_mul_of_nonneg_right hK (sq_nonneg (F x y))).trans (h x y hy)

end ManifoldCurvatureBasic

/-! ### 3. Homogeneity, Orientation Reversal, and Measure Rescaling -/

section HomogeneityReversalRescaling
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- At the chart center `x`, `mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x` coincides with
`tangentSpaceCastModel (𝓡 n) x`. -/
theorem mvfderiv_extChartAt_self [IsManifold (𝓡 n) 1 M]
    (x : M) (y : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y = tangentSpaceCastModel (𝓡 n) x y :=
  TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl y

/-- At the chart center `x`, `mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y = 0 ↔ y = 0`. -/
theorem mvfderiv_extChartAt_self_eq_zero_iff [IsManifold (𝓡 n) 1 M]
    {x : M} {y : TangentSpace (𝓡 n) x} :
    mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y = 0 ↔ y = 0 := by
  rw [mvfderiv_extChartAt_self]
  exact (tangentSpaceCastModel (𝓡 n) x).map_eq_zero_iff

/-- On `(extChartAt (𝓡 n) α).target`, `chartFinsler n (reverseFinsler F) α` negates the velocity
coordinate. -/
theorem chartFinsler_reverseFinsler [IsManifold (𝓡 n) 1 M]
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (α : M) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (extChartAt (𝓡 n) α).target) (v : EuclideanSpace ℝ (Fin n)) :
    chartFinsler n (reverseFinsler F) α u v = chartFinsler n F α u (-v) := by
  have hzb : (extChartAt (𝓡 n) α).symm u ∈
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hu
  rw [chartFinsler_apply, chartFinsler_apply, reverseFinsler_apply]
  refine congrArg (F _) ?_
  rw [← (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).symmL_apply
      (R := ℝ) hzb v,
    ← (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) α).symmL_apply
      (R := ℝ) hzb (-v),
    map_neg]

section SmoothScalingAndReversal
variable [IsManifold (𝓡 n) ∞ M]

/-- Positive `0`-homogeneity of `manifoldDistortion` in `y ≠ 0` for `0 < t`. -/
theorem IsFinslerStructure.manifoldDistortion_smul_pos [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    manifoldDistortion n F 𝔪 x (t • y) = manifoldDistortion n F 𝔪 x y := by
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  have hv : mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y ≠ 0 :=
    mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy
  rw [manifoldDistortion_of_ne_zero F 𝔪 x hty, manifoldDistortion_of_ne_zero F 𝔪 x hy, map_smul]
  exact (hF.isSmoothFinslerMetricOn_chartFinsler x).generalDistortion_smul_pos _
    (mem_extChartAt_target x) hv ht

/-- Positive `1`-homogeneity of `manifoldSCurvature` in `y ≠ 0` for `0 < t`. -/
theorem IsFinslerStructure.manifoldSCurvature_smul_pos [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    manifoldSCurvature n F 𝔪 x (t • y) = t * manifoldSCurvature n F 𝔪 x y := by
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  have hv : mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y ≠ 0 :=
    mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy
  rw [manifoldSCurvature_of_ne_zero F 𝔪 x hty, manifoldSCurvature_of_ne_zero F 𝔪 x hy, map_smul]
  exact (hF.isSmoothFinslerMetricOn_chartFinsler x).generalSCurvature_smul_pos
    (isOpen_extChartAt_target x) _ (mem_extChartAt_target x) hv ht

/-- Positive `2`-homogeneity of `manifoldDotSCurvature` in `y ≠ 0` for `0 < t`. -/
theorem IsFinslerStructure.manifoldDotSCurvature_smul_pos [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    manifoldDotSCurvature n F 𝔪 x (t • y) = t ^ 2 * manifoldDotSCurvature n F 𝔪 x y := by
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  have hv : mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y ≠ 0 :=
    mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy
  rw [manifoldDotSCurvature_of_ne_zero F 𝔪 x hty, manifoldDotSCurvature_of_ne_zero F 𝔪 x hy,
    map_smul]
  exact (hF.isSmoothFinslerMetricOn_chartFinsler x).generalDotSCurvature_smul_pos
    (isOpen_extChartAt_target x) _ (mem_extChartAt_target x) hv ht

/-- Positive `2`-homogeneity of `manifoldFinslerRicci` in `y ≠ 0` for `0 < t`. -/
theorem IsFinslerStructure.manifoldFinslerRicci_smul_pos
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    manifoldFinslerRicci n F x (t • y) = t ^ 2 * manifoldFinslerRicci n F x y := by
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  have hv : mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y ≠ 0 :=
    mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy
  rw [manifoldFinslerRicci_of_ne_zero F x hty, manifoldFinslerRicci_of_ne_zero F x hy, map_smul]
  exact (hF.isSmoothFinslerMetricOn_chartFinsler x).finslerRicci_smul_pos
    (isOpen_extChartAt_target x) (mem_extChartAt_target x) hv ht

/-- Positive `2`-homogeneity of `weightedRicciN` in `y ≠ 0` for `0 < t`. -/
theorem IsFinslerStructure.weightedRicciN_smul_pos [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (N : ℝ) (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    weightedRicciN n F 𝔪 N x (t • y) = t ^ 2 * weightedRicciN n F 𝔪 N x y := by
  rw [weightedRicciN_apply, weightedRicciN_apply, hF.manifoldFinslerRicci_smul_pos x hy ht,
    hF.manifoldDotSCurvature_smul_pos 𝔪 x hy ht, hF.manifoldSCurvature_smul_pos 𝔪 x hy ht]
  ring

/-- Positive `2`-homogeneity of `weightedRicciInfty` in `y ≠ 0` for `0 < t`. -/
theorem IsFinslerStructure.weightedRicciInfty_smul_pos [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    weightedRicciInfty n F 𝔪 x (t • y) = t ^ 2 * weightedRicciInfty n F 𝔪 x y := by
  rw [weightedRicciInfty_apply, weightedRicciInfty_apply,
    hF.manifoldFinslerRicci_smul_pos x hy ht, hF.manifoldDotSCurvature_smul_pos 𝔪 x hy ht,
    mul_add]

private lemma chartFinsler_reverseFinsler_eqOn
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) (x : M) :
    ∀ z ∈ (extChartAt (𝓡 n) x).target,
      chartFinsler n (reverseFinsler F) x z = fun w ↦ chartFinsler n F x z (-w) :=
  fun _ hz ↦ funext (chartFinsler_reverseFinsler F x hz)

/-- Orientation-reversal symmetry of `manifoldDistortion`:
`manifoldDistortion n (reverseFinsler F) 𝔪 x (-y) = manifoldDistortion n F 𝔪 x y`. -/
theorem manifoldDistortion_reverseFinsler [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldDistortion n (reverseFinsler F) 𝔪 x (-y) = manifoldDistortion n F 𝔪 x y := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [manifoldDistortion_of_ne_zero (reverseFinsler F) 𝔪 x (neg_ne_zero.mpr hy),
      manifoldDistortion_of_ne_zero F 𝔪 x hy, map_neg,
      generalDistortion_congr_on (chartFinsler_reverseFinsler_eqOn F x) (fun _ _ ↦ rfl)
        (mem_extChartAt_target x)]
    exact generalDistortion_reverse _
      ((hF.isSmoothFinslerMetricOn_chartFinsler x).2 _ (mem_extChartAt_target x))
      (mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy)

/-- Orientation-reversal antisymmetry of `manifoldSCurvature`:
`manifoldSCurvature n (reverseFinsler F) 𝔪 x (-y) = -manifoldSCurvature n F 𝔪 x y`. -/
theorem manifoldSCurvature_reverseFinsler [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldSCurvature n (reverseFinsler F) 𝔪 x (-y) = -manifoldSCurvature n F 𝔪 x y := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [manifoldSCurvature_of_ne_zero (reverseFinsler F) 𝔪 x (neg_ne_zero.mpr hy),
      manifoldSCurvature_of_ne_zero F 𝔪 x hy, map_neg,
      generalSCurvature_congr_on (isOpen_extChartAt_target x)
        (chartFinsler_reverseFinsler_eqOn F x) (fun _ _ ↦ rfl) (mem_extChartAt_target x)]
    exact generalSCurvature_reverse (isOpen_extChartAt_target x)
      (hF.isSmoothFinslerMetricOn_chartFinsler x) _ (mem_extChartAt_target x)
      (mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy)

/-- Orientation-reversal symmetry of `manifoldDotSCurvature`:
`manifoldDotSCurvature n (reverseFinsler F) 𝔪 x (-y) = manifoldDotSCurvature n F 𝔪 x y`. -/
theorem manifoldDotSCurvature_reverseFinsler [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldDotSCurvature n (reverseFinsler F) 𝔪 x (-y) = manifoldDotSCurvature n F 𝔪 x y := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [manifoldDotSCurvature_of_ne_zero (reverseFinsler F) 𝔪 x (neg_ne_zero.mpr hy),
      manifoldDotSCurvature_of_ne_zero F 𝔪 x hy, map_neg,
      generalDotSCurvature_congr_on (isOpen_extChartAt_target x)
        (chartFinsler_reverseFinsler_eqOn F x) (fun _ _ ↦ rfl) (mem_extChartAt_target x)]
    exact generalDotSCurvature_reverse (isOpen_extChartAt_target x)
      (hF.isSmoothFinslerMetricOn_chartFinsler x) _ (mem_extChartAt_target x)
      (mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy)

/-- Orientation-reversal symmetry of `manifoldFinslerRicci`:
`manifoldFinslerRicci n (reverseFinsler F) x (-y) = manifoldFinslerRicci n F x y`. -/
theorem manifoldFinslerRicci_reverseFinsler
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldFinslerRicci n (reverseFinsler F) x (-y) = manifoldFinslerRicci n F x y := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [manifoldFinslerRicci_of_ne_zero (reverseFinsler F) x (neg_ne_zero.mpr hy),
      manifoldFinslerRicci_of_ne_zero F x hy, map_neg,
      finslerRicci_congr_on (isOpen_extChartAt_target x)
        (chartFinsler_reverseFinsler_eqOn F x) (mem_extChartAt_target x)]
    exact finslerRicci_reverse (isOpen_extChartAt_target x)
      (hF.isSmoothFinslerMetricOn_chartFinsler x) (mem_extChartAt_target x)
      (mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy)

/-- Orientation-reversal symmetry of `weightedRicciN`:
`weightedRicciN n (reverseFinsler F) 𝔪 N x (-y) = weightedRicciN n F 𝔪 N x y`. -/
theorem weightedRicciN_reverseFinsler [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (N : ℝ) (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciN n (reverseFinsler F) 𝔪 N x (-y) = weightedRicciN n F 𝔪 N x y := by
  rw [weightedRicciN_apply, weightedRicciN_apply, manifoldFinslerRicci_reverseFinsler hF x y,
    manifoldDotSCurvature_reverseFinsler hF 𝔪 x y, manifoldSCurvature_reverseFinsler hF 𝔪 x y,
    neg_sq]

/-- Orientation-reversal symmetry of `weightedRicciInfty`:
`weightedRicciInfty n (reverseFinsler F) 𝔪 x (-y) = weightedRicciInfty n F 𝔪 x y`. -/
theorem weightedRicciInfty_reverseFinsler [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciInfty n (reverseFinsler F) 𝔪 x (-y) = weightedRicciInfty n F 𝔪 x y := by
  rw [weightedRicciInfty_apply, weightedRicciInfty_apply,
    manifoldFinslerRicci_reverseFinsler hF x y, manifoldDotSCurvature_reverseFinsler hF 𝔪 x y]

/-- `reverseFinsler F` satisfies `Ric_N ≥ K` if and only if `F` satisfies `Ric_N ≥ K`. -/
theorem hasWeightedRicciNLowerBound_reverseFinsler_iff [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (N K : ℝ) :
    HasWeightedRicciNLowerBound n (reverseFinsler F) 𝔪 N K ↔
      HasWeightedRicciNLowerBound n F 𝔪 N K := by
  refine ⟨fun hrev x y hy ↦ ?_, fun h x y hy ↦ ?_⟩
  · have h' := hrev x (-y) (neg_ne_zero.mpr hy)
    rwa [reverseFinsler_apply, neg_neg, weightedRicciN_reverseFinsler hF 𝔪 N x y] at h'
  · have h' := h x (-y) (neg_ne_zero.mpr hy)
    rw [reverseFinsler_apply]
    rwa [← weightedRicciN_reverseFinsler hF 𝔪 N x (-y), neg_neg] at h'

/-- `reverseFinsler F` satisfies `Ric_∞ ≥ K` if and only if `F` satisfies `Ric_∞ ≥ K`. -/
theorem hasWeightedRicciInftyLowerBound_reverseFinsler_iff [MeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) (𝔪 : Measure M)
    (K : ℝ) :
    HasWeightedRicciInftyLowerBound n (reverseFinsler F) 𝔪 K ↔
      HasWeightedRicciInftyLowerBound n F 𝔪 K := by
  refine ⟨fun hrev x y hy ↦ ?_, fun h x y hy ↦ ?_⟩
  · have h' := hrev x (-y) (neg_ne_zero.mpr hy)
    rwa [reverseFinsler_apply, neg_neg, weightedRicciInfty_reverseFinsler hF 𝔪 x y] at h'
  · have h' := h x (-y) (neg_ne_zero.mpr hy)
    rw [reverseFinsler_apply]
    rwa [← weightedRicciInfty_reverseFinsler hF 𝔪 x (-y), neg_neg] at h'

/-- Positive constant rescaling `ENNReal.ofReal c • 𝔪` (`0 < c`) shifts `manifoldDistortion` on
`y ≠ 0` by `-log c`. -/
theorem IsSmoothPositiveMeasure.manifoldDistortion_smul_ofReal
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {c : ℝ} (hc : 0 < c)
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) :
    manifoldDistortion n F (ENNReal.ofReal c • 𝔪) x y =
      manifoldDistortion n F 𝔪 x y - Real.log c := by
  have hv : mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y ≠ 0 :=
    mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy
  have hσ : ∀ z ∈ (extChartAt (𝓡 n) x).target,
      chartMeasureDensity n (ENNReal.ofReal c • 𝔪) x z = c * chartMeasureDensity n 𝔪 x z :=
    fun z hz ↦ h𝔪.chartMeasureDensity_smul_ofReal hc x hz
  rw [manifoldDistortion_of_ne_zero F _ x hy, manifoldDistortion_of_ne_zero F 𝔪 x hy,
    generalDistortion_congr_on (fun _ _ ↦ rfl) hσ (mem_extChartAt_target x)]
  exact generalDistortion_const_mul
    ((hF.isSmoothFinslerMetricOn_chartFinsler x).2 _ (mem_extChartAt_target x)) hv
    (h𝔪.chartMeasureDensity_pos x (mem_extChartAt_target x)) hc

/-- Positive constant rescaling `ENNReal.ofReal c • 𝔪` (`0 < c`) leaves `manifoldSCurvature`
invariant. -/
theorem IsSmoothPositiveMeasure.manifoldSCurvature_smul_ofReal
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {c : ℝ} (hc : 0 < c)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldSCurvature n F (ENNReal.ofReal c • 𝔪) x y = manifoldSCurvature n F 𝔪 x y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hv : mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y ≠ 0 :=
      mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy
    have hσ : ∀ z ∈ (extChartAt (𝓡 n) x).target,
        chartMeasureDensity n (ENNReal.ofReal c • 𝔪) x z = c * chartMeasureDensity n 𝔪 x z :=
      fun z hz ↦ h𝔪.chartMeasureDensity_smul_ofReal hc x hz
    rw [manifoldSCurvature_of_ne_zero F _ x hy, manifoldSCurvature_of_ne_zero F 𝔪 x hy,
      generalSCurvature_congr_on (isOpen_extChartAt_target x) (fun _ _ ↦ rfl) hσ
        (mem_extChartAt_target x)]
    exact generalSCurvature_const_mul (isOpen_extChartAt_target x)
      (hF.isSmoothFinslerMetricOn_chartFinsler x) (mem_extChartAt_target x) hv
      (h𝔪.chartMeasureDensity_pos x (mem_extChartAt_target x))
      (h𝔪.contDiffOn_chartMeasureDensity x) hc

/-- Positive constant rescaling `ENNReal.ofReal c • 𝔪` (`0 < c`) leaves `manifoldDotSCurvature`
invariant. -/
theorem IsSmoothPositiveMeasure.manifoldDotSCurvature_smul_ofReal
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {c : ℝ} (hc : 0 < c)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldDotSCurvature n F (ENNReal.ofReal c • 𝔪) x y =
      manifoldDotSCurvature n F 𝔪 x y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hv : mvfderiv (𝓡 n) (extChartAt (𝓡 n) x) x y ≠ 0 :=
      mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy
    have hσ : ∀ z ∈ (extChartAt (𝓡 n) x).target,
        chartMeasureDensity n (ENNReal.ofReal c • 𝔪) x z = c * chartMeasureDensity n 𝔪 x z :=
      fun z hz ↦ h𝔪.chartMeasureDensity_smul_ofReal hc x hz
    rw [manifoldDotSCurvature_of_ne_zero F _ x hy, manifoldDotSCurvature_of_ne_zero F 𝔪 x hy,
      generalDotSCurvature_congr_on (isOpen_extChartAt_target x) (fun _ _ ↦ rfl) hσ
        (mem_extChartAt_target x)]
    exact generalDotSCurvature_const_mul (isOpen_extChartAt_target x)
      (hF.isSmoothFinslerMetricOn_chartFinsler x) (mem_extChartAt_target x) hv
      (h𝔪.chartMeasureDensity_pos x (mem_extChartAt_target x))
      (h𝔪.contDiffOn_chartMeasureDensity x) hc

/-- Positive constant rescaling `ENNReal.ofReal c • 𝔪` (`0 < c`) leaves `weightedRicciN`
invariant. -/
theorem IsSmoothPositiveMeasure.weightedRicciN_smul_ofReal
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {c : ℝ} (hc : 0 < c)
    (N : ℝ) (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciN n F (ENNReal.ofReal c • 𝔪) N x y = weightedRicciN n F 𝔪 N x y := by
  rw [weightedRicciN_apply, weightedRicciN_apply, h𝔪.manifoldDotSCurvature_smul_ofReal hF hc x y,
    h𝔪.manifoldSCurvature_smul_ofReal hF hc x y]

/-- Positive constant rescaling `ENNReal.ofReal c • 𝔪` (`0 < c`) leaves `weightedRicciInfty`
invariant. -/
theorem IsSmoothPositiveMeasure.weightedRicciInfty_smul_ofReal
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {c : ℝ} (hc : 0 < c)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciInfty n F (ENNReal.ofReal c • 𝔪) x y = weightedRicciInfty n F 𝔪 x y := by
  rw [weightedRicciInfty_apply, weightedRicciInfty_apply,
    h𝔪.manifoldDotSCurvature_smul_ofReal hF hc x y]

/-- `ENNReal.ofReal c • 𝔪` (`0 < c`) satisfies `Ric_N ≥ K` iff `𝔪` does. -/
theorem IsSmoothPositiveMeasure.hasWeightedRicciNLowerBound_smul_ofReal_iff
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {c : ℝ} (hc : 0 < c) (N K : ℝ) :
    HasWeightedRicciNLowerBound n F (ENNReal.ofReal c • 𝔪) N K ↔
      HasWeightedRicciNLowerBound n F 𝔪 N K := by
  simp only [hasWeightedRicciNLowerBound_iff, h𝔪.weightedRicciN_smul_ofReal hF hc N]

/-- `ENNReal.ofReal c • 𝔪` (`0 < c`) satisfies `Ric_∞ ≥ K` iff `𝔪` does. -/
theorem IsSmoothPositiveMeasure.hasWeightedRicciInftyLowerBound_smul_ofReal_iff
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) {c : ℝ} (hc : 0 < c) (K : ℝ) :
    HasWeightedRicciInftyLowerBound n F (ENNReal.ofReal c • 𝔪) K ↔
      HasWeightedRicciInftyLowerBound n F 𝔪 K := by
  simp only [hasWeightedRicciInftyLowerBound_iff, h𝔪.weightedRicciInfty_smul_ofReal hF hc]

end SmoothScalingAndReversal
end HomogeneityReversalRescaling

/-! ### 4. Riemannian Specialization and Round Sphere Instantiation -/

section RiemannianRicci
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]

omit [T2Space M] in
private lemma chartMetric_posDef_and_quadFinsler (x : M) :
    let gM := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 n) M
    (∀ z ∈ (extChartAt (𝓡 n) x).target,
        (gM.chartMetric x z).toBilinForm.IsSymm ∧
          ∀ w ≠ 0, 0 < gM.chartMetric x z w w) ∧
      ∀ z ∈ (extChartAt (𝓡 n) x).target,
        chartFinsler n (riemannianFinsler n) x z = quadFinsler (gM.chartMetric x) z := by
  let gM := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 n) M
  let e := extChartAt (𝓡 n) x
  let triv := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  refine ⟨fun z hz ↦ ⟨LinearMap.BilinForm.isSymm_iff.mpr (gM.isSymm_chartMetric hz),
    fun w hw ↦ ?_⟩, fun z hz ↦ funext fun w ↦ ?_⟩
  · have hzb : e.symm z ∈ triv.baseSet :=
      TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
    have hne : triv.symm (e.symm z) w ≠ 0 := fun h0 ↦ hw <|
      (triv.continuousLinearEquivAt ℝ (e.symm z) hzb).symm.map_eq_zero_iff.mp <| by
        simpa [Trivialization.continuousLinearEquivAt_symm_apply] using h0
    rw [gM.chartMetric_apply hz w w,
      TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    exact real_inner_self_pos.mpr hne
  · rw [chartFinsler_apply, riemannianFinsler_apply, quadFinsler_apply,
      gM.chartMetric_apply hz w w,
      TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      norm_eq_sqrt_real_inner]

/-- **Riemannian Finsler Ricci Bridge.** On any smooth Hausdorff Riemannian manifold, the Finsler
Ricci scalar of `riemannianFinsler n` coincides with `ricciTensor x y y` of the Levi-Civita
connection. -/
theorem manifoldFinslerRicci_riemannianFinsler (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldFinslerRicci n (riemannianFinsler n) x y =
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor x y y := by
  by_cases hy : y = 0
  · subst hy; simp
  let E := EuclideanSpace ℝ (Fin n)
  let e := extChartAt (𝓡 n) x
  let triv := trivializationAt E (TangentSpace (𝓡 n)) x
  let cov := CovariantDerivative.leviCivitaConnection (𝓡 n) M
  let gM := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 n) M
  let g := gM.chartMetric x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hx_ext : x ∈ e.source := mem_extChartAt_source x
  have hu₀ : e x ∈ e.target := mem_extChartAt_target x
  have hU : IsOpen e.target := isOpen_extChartAt_target x
  obtain ⟨hg_pos, hF_eq⟩ := chartMetric_posDef_and_quadFinsler (n := n) (M := M) x
  have hg : ContDiffOn ℝ ∞ g e.target := gM.contDiffOn_chartMetric x
  set v := mvfderiv (𝓡 n) e x y
  have hv_cast : v = tangentSpaceCastModel (𝓡 n) x y := mvfderiv_extChartAt_self x y
  have htriv_self : ∀ u : E, triv.symm x u = (tangentSpaceCastModel (𝓡 n) x).symm u :=
    fun u ↦ TangentBundle.trivializationAt_symm_apply_self x u
  have htriv_v : triv.symm x v = y := by
    rw [htriv_self, hv_cast, ContinuousLinearEquiv.symm_apply_apply]
  let hcov := cov.isCovariantDerivativeOn (s := triv.baseSet)
  let Γ₁ := TauCeti.Manifold.christoffelMap b hcov
  let Γ₂ := TauCeti.Manifold.christoffelSecondKind g
  have hLC :=
    open TauCeti.Manifold.ContMDiffNondegenerateMetric in
    isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection (𝓡 n) M
  have hΓ_src : ∀ z ∈ e.source, Γ₁ z = Γ₂ (e z) := fun z hz ↦ by
    ext1 p; ext1 q
    have h1 := hLC.christoffelMap_apply_eq_christoffelSecondKind b hz (by simp) p q
    change Γ₁ z p q = Γ₂ (e z) q p at h1
    have hsym_ev : ∀ᶠ w in 𝓝 (e z), (g w).toBilinForm.IsSymm :=
      eventually_of_mem (hU.mem_nhds (e.map_source hz)) fun w hw ↦ (hg_pos w hw).1
    have h2 : Γ₂ (e z) p q = Γ₂ (e z) q p :=
      TauCeti.Manifold.christoffelSecondKind_comm hsym_ev p q
    exact h1.trans h2.symm
  have hΓ_tgt : ∀ u ∈ e.target, Γ₂ u = Γ₁ (e.symm u) := fun u hu ↦ by
    have h := hΓ_src (e.symm u) (e.map_target hu)
    rw [e.right_inv hu] at h
    exact h.symm
  have hxb : x ∈ triv.baseSet := mem_baseSet_trivializationAt E (TangentSpace (𝓡 n)) x
  have : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1 + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have : ContMDiffVectorBundle ((∞ : ℕ∞ω) + 1) E (TangentSpace (𝓡 n) : M → Type _) (𝓡 n) :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun triv.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov triv.open_baseSet
  have hΓ₁_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γ₁ x :=
    ((TauCeti.Manifold.contMDiffOn_christoffelMap (n := ∞) b hcov).contMDiffAt
      (triv.open_baseSet.mem_nhds hxb)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have he_symm_md : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (e x) :=
    ((contMDiffOn_extChartAt_symm x).contMDiffAt (hU.mem_nhds hu₀)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hΓ₂_diff : DifferentiableAt ℝ Γ₂ (e x) := by
    have hmd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) (Γ₁ ∘ e.symm) (e x) := by
      have h1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γ₁ (e.symm (e x)) := by
        rwa [e.left_inv hx_ext]
      exact h1.comp (e x) he_symm_md
    exact (mdifferentiableAt_iff_differentiableAt.mp hmd).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hu₀) hΓ_tgt)
  have hmvf : ∀ a : E, mvfderiv (𝓡 n) Γ₁ x (triv.symm x a) = fderiv ℝ Γ₂ (e x) a := fun a ↦ by
    have heq : Γ₁ =ᶠ[𝓝 x] Γ₂ ∘ e :=
      eventually_of_mem ((isOpen_extChartAt_source x).mem_nhds hx_ext) hΓ_src
    have he_md : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
      mdifferentiableAt_extChartAt (mem_chart_source _ x)
    rw [heq.mvfderiv_eq, TauCeti.mvfderiv_comp_apply_of_differentiableAt hΓ₂_diff he_md,
      mvfderiv_extChartAt_self, htriv_self, ContinuousLinearEquiv.apply_symm_apply]
  have hcurv : ∀ w : E,
      cov.curvatureTensor x (triv.symm x w) y y =
        triv.symm x (sprayRiemann (quadFinsler g) (e x) v w) := fun w ↦ by
    rw [← htriv_v, cov.curvatureTensor_symm_trivializationAt b x hx_ext w v v,
      sprayRiemann_quadFinsler hU hg hg_pos hu₀ v w, hmvf w, hmvf v]
    have hΓx : Γ₁ x = Γ₂ (e x) := hΓ_src x hx_ext
    dsimp only [triv, E]
    change (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).symm x
      (fderiv ℝ Γ₂ (e x) w v v - fderiv ℝ Γ₂ (e x) v v w +
        Γ₁ x (Γ₁ x v v) w - Γ₁ x (Γ₁ x v w) v) = _
    rw [hΓx]
  let b_x : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
    b.map (tangentSpaceCastModel (𝓡 n) x).symm.toLinearEquiv
  rw [manifoldFinslerRicci_of_ne_zero _ x hy, finslerRicci_congr_on hU hF_eq hu₀ v,
    finslerRicci_def, cov.ricciTensor_eq_sum x b_x y y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : b_x i = triv.symm x (EuclideanSpace.single i 1) := by
    simp [b_x, b, htriv_self]
  rw [hbi, hcurv (EuclideanSpace.single i 1)]
  simp only [b_x, b, htriv_self, Basis.map_repr, LinearEquiv.trans_apply,
    EuclideanSpace.basisFun_toBasis]
  rfl

end RiemannianRicci

section RiemannianWeightedRicci
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]

private lemma chartMeasureDensity_riemannianVolume_eq_chartMetric (x : M) :
    let gM := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 n) M
    ∀ z ∈ (extChartAt (𝓡 n) x).target,
      chartMeasureDensity n (TauCeti.riemannianVolume (𝓡 n) M) x z =
        (1 : ℝ) * Real.sqrt (Matrix.of fun i j : Fin n ↦
          gM.chartMetric x z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det := by
  intro gM z hz
  rw [one_mul, chartMeasureDensity_riemannianVolume_eq_sqrt_det x hz]
  have hzb : (extChartAt (𝓡 n) x).symm z ∈
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  have hmat :
      (Matrix.of fun i j : Fin n ↦
        ⟪(trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).symmL ℝ
            ((extChartAt (𝓡 n) x).symm z) (EuclideanSpace.single i 1),
          (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).symmL ℝ
            ((extChartAt (𝓡 n) x).symm z) (EuclideanSpace.single j 1)⟫) =
      Matrix.of fun i j : Fin n ↦
        gM.chartMetric x z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [gM.chartMetric_apply hz,
      TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      Trivialization.symmL_apply _ hzb, Trivialization.symmL_apply _ hzb]
  rw [hmat]

/-- Relative to `TauCeti.riemannianVolume`, `manifoldDistortion` of `riemannianFinsler n`
vanishes identically. -/
@[simp]
theorem manifoldDistortion_riemannianVolume (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldDistortion n (riemannianFinsler n) (TauCeti.riemannianVolume (𝓡 n) M) x y = 0 := by
  by_cases hy : y = 0
  · subst hy; simp
  · obtain ⟨hg_pos, hF_eq⟩ := chartMetric_posDef_and_quadFinsler (n := n) (M := M) x
    rw [manifoldDistortion_of_ne_zero _ _ x hy,
      generalDistortion_congr_on hF_eq
        (chartMeasureDensity_riemannianVolume_eq_chartMetric (n := n) (M := M) x)
        (mem_extChartAt_target x),
      generalDistortion_quadFinsler hg_pos one_pos (mem_extChartAt_target x)
        (mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy),
      Real.log_one, neg_zero]

/-- Relative to `TauCeti.riemannianVolume`, `manifoldSCurvature` of `riemannianFinsler n`
vanishes identically. -/
@[simp]
theorem manifoldSCurvature_riemannianVolume (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldSCurvature n (riemannianFinsler n) (TauCeti.riemannianVolume (𝓡 n) M) x y = 0 := by
  by_cases hy : y = 0
  · subst hy; simp
  · obtain ⟨hg_pos, hF_eq⟩ := chartMetric_posDef_and_quadFinsler (n := n) (M := M) x
    rw [manifoldSCurvature_of_ne_zero _ _ x hy,
      generalSCurvature_congr_on (isOpen_extChartAt_target x) hF_eq
        (chartMeasureDensity_riemannianVolume_eq_chartMetric (n := n) (M := M) x)
        (mem_extChartAt_target x)]
    exact generalSCurvature_quadFinsler (isOpen_extChartAt_target x) hg_pos one_pos
      (mem_extChartAt_target x) (mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy)

/-- Relative to `TauCeti.riemannianVolume`, `manifoldDotSCurvature` of `riemannianFinsler n`
vanishes identically. -/
@[simp]
theorem manifoldDotSCurvature_riemannianVolume (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldDotSCurvature n (riemannianFinsler n) (TauCeti.riemannianVolume (𝓡 n) M) x y = 0 := by
  by_cases hy : y = 0
  · subst hy; simp
  · obtain ⟨hg_pos, hF_eq⟩ := chartMetric_posDef_and_quadFinsler (n := n) (M := M) x
    rw [manifoldDotSCurvature_of_ne_zero _ _ x hy,
      generalDotSCurvature_congr_on (isOpen_extChartAt_target x) hF_eq
        (chartMeasureDensity_riemannianVolume_eq_chartMetric (n := n) (M := M) x)
        (mem_extChartAt_target x)]
    exact generalDotSCurvature_quadFinsler (isOpen_extChartAt_target x) hg_pos one_pos
      (mem_extChartAt_target x) (mvfderiv_extChartAt_self_eq_zero_iff.not.mpr hy)

/-- Relative to `TauCeti.riemannianVolume`, `weightedRicciInfty` equals `ricciTensor x y y`. -/
theorem weightedRicciInfty_riemannianVolume [T2Space M] (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciInfty n (riemannianFinsler n) (TauCeti.riemannianVolume (𝓡 n) M) x y =
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor x y y := by
  rw [weightedRicciInfty_apply, manifoldFinslerRicci_riemannianFinsler,
    manifoldDotSCurvature_riemannianVolume, add_zero]

/-- Relative to `TauCeti.riemannianVolume`, `weightedRicciN` equals `ricciTensor x y y` for
every `N : ℝ`. -/
theorem weightedRicciN_riemannianVolume [T2Space M] (N : ℝ) (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciN n (riemannianFinsler n) (TauCeti.riemannianVolume (𝓡 n) M) N x y =
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor x y y := by
  rw [weightedRicciN_apply, manifoldFinslerRicci_riemannianFinsler,
    manifoldDotSCurvature_riemannianVolume, manifoldSCurvature_riemannianVolume]
  ring

section CompactNormalizedRiemannian
variable [CompactSpace M] [Nonempty M]

private lemma normalizedRiemannianVolume_eq_smul_ofReal :
    normalizedRiemannianVolume n M =
      ENNReal.ofReal ((TauCeti.riemannianVolume (𝓡 n) M).real Set.univ)⁻¹ •
        TauCeti.riemannianVolume (𝓡 n) M := by
  have hpos := isSmoothPositiveMeasure_riemannianVolume (n := n) (M := M) |>.measureReal_univ_pos
  have hlt_top : TauCeti.riemannianVolume (𝓡 n) M Set.univ < ⊤ :=
    IsFiniteMeasure.measure_univ_lt_top
  rw [normalizedRiemannianVolume_def, ENNReal.ofReal_inv_of_pos hpos, Measure.real,
    ENNReal.ofReal_toReal hlt_top.ne]

/-- Relative to `normalizedRiemannianVolume n M`, `manifoldDistortion` at `y ≠ 0` equals the
constant `log(vol_g(M))`. -/
theorem manifoldDistortion_normalizedRiemannianVolume_of_ne_zero
    (x : M) {y : TangentSpace (𝓡 n) x} (hy : y ≠ 0) :
    manifoldDistortion n (riemannianFinsler n) (normalizedRiemannianVolume n M) x y =
      Real.log ((TauCeti.riemannianVolume (𝓡 n) M).real Set.univ) := by
  have hpos := isSmoothPositiveMeasure_riemannianVolume (n := n) (M := M) |>.measureReal_univ_pos
  rw [normalizedRiemannianVolume_eq_smul_ofReal,
    isSmoothPositiveMeasure_riemannianVolume.manifoldDistortion_smul_ofReal
      isFinslerStructure_riemannianFinsler (inv_pos.mpr hpos) x hy,
    manifoldDistortion_riemannianVolume, Real.log_inv, zero_sub, neg_neg]

/-- Uniform distortion bound `|manifoldDistortion| ≤ |log(vol_g(M))|` for
`normalizedRiemannianVolume n M` on any compact nonempty Riemannian manifold. -/
theorem abs_manifoldDistortion_normalizedRiemannianVolume_le
    (x : M) (y : TangentSpace (𝓡 n) x) :
    |manifoldDistortion n (riemannianFinsler n) (normalizedRiemannianVolume n M) x y| ≤
      |Real.log ((TauCeti.riemannianVolume (𝓡 n) M).real Set.univ)| := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [manifoldDistortion_normalizedRiemannianVolume_of_ne_zero x hy]

/-- Relative to `normalizedRiemannianVolume n M`, `manifoldSCurvature` vanishes identically. -/
@[simp]
theorem manifoldSCurvature_normalizedRiemannianVolume (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldSCurvature n (riemannianFinsler n) (normalizedRiemannianVolume n M) x y = 0 := by
  have hpos := isSmoothPositiveMeasure_riemannianVolume (n := n) (M := M) |>.measureReal_univ_pos
  rw [normalizedRiemannianVolume_eq_smul_ofReal,
    isSmoothPositiveMeasure_riemannianVolume.manifoldSCurvature_smul_ofReal
      isFinslerStructure_riemannianFinsler (inv_pos.mpr hpos) x y,
    manifoldSCurvature_riemannianVolume]

/-- Relative to `normalizedRiemannianVolume n M`, `manifoldDotSCurvature` vanishes identically. -/
@[simp]
theorem manifoldDotSCurvature_normalizedRiemannianVolume (x : M) (y : TangentSpace (𝓡 n) x) :
    manifoldDotSCurvature n (riemannianFinsler n) (normalizedRiemannianVolume n M) x y = 0 := by
  have hpos := isSmoothPositiveMeasure_riemannianVolume (n := n) (M := M) |>.measureReal_univ_pos
  rw [normalizedRiemannianVolume_eq_smul_ofReal,
    isSmoothPositiveMeasure_riemannianVolume.manifoldDotSCurvature_smul_ofReal
      isFinslerStructure_riemannianFinsler (inv_pos.mpr hpos) x y,
    manifoldDotSCurvature_riemannianVolume]

/-- Relative to `normalizedRiemannianVolume n M`, `weightedRicciInfty` equals
`ricciTensor x y y`. -/
theorem weightedRicciInfty_normalizedRiemannianVolume [T2Space M]
    (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciInfty n (riemannianFinsler n) (normalizedRiemannianVolume n M) x y =
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor x y y := by
  rw [weightedRicciInfty_apply, manifoldFinslerRicci_riemannianFinsler,
    manifoldDotSCurvature_normalizedRiemannianVolume, add_zero]

/-- Relative to `normalizedRiemannianVolume n M`, `weightedRicciN` equals `ricciTensor x y y` for
every `N : ℝ`. -/
theorem weightedRicciN_normalizedRiemannianVolume [T2Space M] (N : ℝ)
    (x : M) (y : TangentSpace (𝓡 n) x) :
    weightedRicciN n (riemannianFinsler n) (normalizedRiemannianVolume n M) N x y =
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor x y y := by
  rw [weightedRicciN_apply, manifoldFinslerRicci_riemannianFinsler,
    manifoldDotSCurvature_normalizedRiemannianVolume,
    manifoldSCurvature_normalizedRiemannianVolume]
  ring

end CompactNormalizedRiemannian
end RiemannianWeightedRicci

section RoundSphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

omit [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = n + 1)] in
private lemma nonempty_unitSphere (hdim : finrank ℝ E = n + 1) :
    Nonempty (sphere (0 : E) 1) := by
  have hpos : 0 < finrank ℝ E := by omega
  exact ⟨⟨stdOrthonormalBasis ℝ E ⟨0, hpos⟩, by simp⟩⟩

/-- On the unit round sphere `Sⁿ ⊆ E` (`dim E = n + 1`), `weightedRicciInfty` relative to
`normalizedRiemannianVolume n (sphere (0 : E) 1)` equals `(n - 1) * F(x, y)²`. -/
theorem weightedRicciInfty_sphere
    (x : sphere (0 : E) 1) (y : TangentSpace (𝓡 n) x) :
    weightedRicciInfty n (riemannianFinsler n)
        (normalizedRiemannianVolume n (sphere (0 : E) 1)) x y =
      ((n : ℝ) - 1) * riemannianFinsler n x y ^ 2 := by
  have : Nonempty (sphere (0 : E) 1) :=
    nonempty_unitSphere (Fact.out (p := finrank ℝ E = n + 1))
  rw [weightedRicciInfty_normalizedRiemannianVolume, TauCeti.ricciTensor_sphere,
    real_inner_self_eq_norm_sq, riemannianFinsler_apply]

/-- The unit round sphere `Sⁿ` with its normalized Riemannian probability measure satisfies
`HasWeightedRicciInftyLowerBound` with curvature bound `n - 1`. -/
theorem hasWeightedRicciInftyLowerBound_sphere :
    HasWeightedRicciInftyLowerBound n (riemannianFinsler n (M := sphere (0 : E) 1))
      (normalizedRiemannianVolume n (sphere (0 : E) 1)) ((n : ℝ) - 1) :=
  fun x y _ ↦ (weightedRicciInfty_sphere x y).ge

/-- Uniform distortion bound on the unit round sphere `Sⁿ` relative to
`normalizedRiemannianVolume n (sphere (0 : E) 1)`. -/
theorem abs_manifoldDistortion_sphere_le
    (x : sphere (0 : E) 1) (y : TangentSpace (𝓡 n) x) :
    |manifoldDistortion n (riemannianFinsler n)
        (normalizedRiemannianVolume n (sphere (0 : E) 1)) x y| ≤
      |Real.log ((TauCeti.riemannianVolume (𝓡 n) (sphere (0 : E) 1)).real Set.univ)| := by
  have : Nonempty (sphere (0 : E) 1) :=
    nonempty_unitSphere (Fact.out (p := finrank ℝ E = n + 1))
  exact abs_manifoldDistortion_normalizedRiemannianVolume_le x y

end RoundSphere

/-- **Non-Vacuity Witness on the Round $2$-Sphere $\mathbb{S}^2 \subseteq \mathbb{R}^3$.**
The unit sphere `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` is a compact connected smooth manifold
carrying a genuine smooth Finsler structure and smooth positive probability measure satisfying
`Ric_∞ ≥ 1 > 0` and uniformly bounded distortion. -/
theorem exists_finslerProbabilitySpace_sphere_two :
    ∃ (F : Π x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) x → ℝ)
      (𝔪 : Measure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsFinslerStructure 2 F ∧
      IsSmoothPositiveMeasure 2 𝔪 ∧
      IsProbabilityMeasure 𝔪 ∧
      HasWeightedRicciInftyLowerBound 2 F 𝔪 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ x y, |manifoldDistortion 2 F 𝔪 x y| ≤ C := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := hconn.toNonempty
  have hric : HasWeightedRicciInftyLowerBound 2
      (riemannianFinsler 2 (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (normalizedRiemannianVolume 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 1 :=
    (hasWeightedRicciInftyLowerBound_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).mono
      (by norm_num)
  exact ⟨riemannianFinsler 2,
    normalizedRiemannianVolume 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    inferInstance, hconn, isFinslerStructure_riemannianFinsler,
    isSmoothPositiveMeasure_normalizedRiemannianVolume,
    isProbabilityMeasure_normalizedRiemannianVolume, hric,
    |Real.log ((TauCeti.riemannianVolume (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).real Set.univ)|,
    abs_nonneg _, abs_manifoldDistortion_sphere_le⟩

end FinslerGeometry
