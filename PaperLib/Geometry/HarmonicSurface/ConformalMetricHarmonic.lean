module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiSmooth
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import PaperLib.Geometry.Riemannian.IsothermalEikonal
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Conformal Surface Metrics, $\wp$-Harmonic Mappings, and Hopf Differentials

Foundational infrastructure in `namespace Complex` for smooth conformal surface metrics `(Ω, ℘)` on
planar domains, $\wp$-harmonic mappings, and the Hopf quadratic differential (paired with
`PaperLib.Geometry.HarmonicSurface.HarmonicMapBochner` for Bochner identities, minimal graphs
in `(Ω, ℘) × ℝ`, Schoen–Yau zero-order factorization, and the Duren–Heinz harmonic Schwarz lemma):

1. **Conformal surface metrics `(Ω, ℘)` and bridge to `TauCeti.Manifold.isothermalMetric`**:
   - `conformalMetricOpenR2`, `conformalMetricToR2`, `conformalIsothermalMetric`: realization of the
     conformal metric `℘(w)^2 |dw|^2` on open `Ω ⊆ ℂ` via `TauCeti.Manifold.isothermalMetric`.
   - `conformalGaussCurvature`: exact curvature `-Δ (log ℘) / ℘^2`, proved equal to the
     Levi-Civita sectional curvature of `conformalIsothermalMetric`
     (`conformalGaussCurvature_eq_sectionalCurvature`), together with scaling, flat, Poincaré disk,
     and round-sphere curvature witnesses.
   - `conformalMetricArea`: conformal metric area `∫ w in Ω, ℘ w ^ 2`, bridged to `ℝ²` Lebesgue
     integration via `Complex.orthonormalBasisOneI.repr`.
   - Wirtinger–Laplacian bridge (`euclidLaplacian2D_comp_repr_symm`,
     `four_mul_planarWirtingerDeriv_planarWirtingerDerivBar`).
2. **$\wp$-Harmonic mappings and Hopf differential**:
   - `IsWpHarmonicOn`, `wpHopfDiff`, `wpHolomorphicDerivSq`, `wpAntiholomorphicDerivSq`,
     `wpJacobian`, `wpEnergyDensity`, and energy-area-Hopf identities.
   - Forward Hopf theorem (`differentiableOn_wpHopfDiff_of_isWpHarmonicOn`) and diffeomorphism
     converse (`isWpHarmonicOn_of_differentiableOn_wpHopfDiff`), plus the rank-1 counterexample
     `f z = z.re`, `℘ w = Real.exp w.im` (`rankOneCounterexample_wpHopfDiff`).
   - Conformal precomposition invariance (`IsWpHarmonicOn.comp_holomorphic`) and equivalence with
     the real PDE system (`isWpHarmonicOn_iff_realSystem`).

## Main declarations

- `Complex.conformalMetricOpenR2`, `Complex.conformalMetricToR2`,
  `Complex.conformalIsothermalMetric`, `Complex.conformalGaussCurvature`,
  `Complex.conformalGaussCurvature_eq_sectionalCurvature`, `Complex.conformalMetricArea`.
- `Complex.IsWpHarmonicOn`, `Complex.wpHopfDiff`, `Complex.wpHolomorphicDerivSq`,
  `Complex.wpAntiholomorphicDerivSq`, `Complex.wpJacobian`, `Complex.wpEnergyDensity`,
  `Complex.differentiableOn_wpHopfDiff_of_isWpHarmonicOn`,
  `Complex.isWpHarmonicOn_of_differentiableOn_wpHopfDiff`,
  `Complex.rankOneCounterexample_wpHopfDiff`, `Complex.IsWpHarmonicOn.comp_holomorphic`,
  `Complex.isWpHarmonicOn_iff_realSystem`.
-/

@[expose] public section

namespace Complex

open Bundle Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Gradient Manifold Real Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Part 1: Conformal surface metrics `(Ω, ℘)` and bridge to `isothermalMetric` -/

section ConformalSurfaceMetrics

/-- Open subset of `EuclideanSpace ℝ (Fin 2)` corresponding to an open set `Ω : Opens ℂ` via
`Complex.orthonormalBasisOneI.repr`. -/
noncomputable def conformalMetricOpenR2 (Ω : Opens ℂ) : Opens ℝ² :=
  ⟨Complex.orthonormalBasisOneI.repr.symm ⁻¹' (Ω : Set ℂ),
    Ω.isOpen.preimage Complex.orthonormalBasisOneI.repr.symm.continuous⟩

/-- Unfolding identity for `Complex.conformalMetricOpenR2`. -/
theorem conformalMetricOpenR2_def (Ω : Opens ℂ) :
    (conformalMetricOpenR2 Ω : Set ℝ²) =
      Complex.orthonormalBasisOneI.repr.symm ⁻¹' (Ω : Set ℂ) := rfl

/-- Membership characterization for `Complex.conformalMetricOpenR2`. -/
@[simp, grind =]
theorem mem_conformalMetricOpenR2_iff {Ω : Opens ℂ} {x : ℝ²} :
    x ∈ conformalMetricOpenR2 Ω ↔ Complex.orthonormalBasisOneI.repr.symm x ∈ (Ω : Set ℂ) := Iff.rfl

/-- Membership characterization at `Complex.orthonormalBasisOneI.repr z`. -/
@[grind =]
theorem repr_mem_conformalMetricOpenR2_iff {Ω : Opens ℂ} {z : ℂ} :
    Complex.orthonormalBasisOneI.repr z ∈ conformalMetricOpenR2 Ω ↔ z ∈ (Ω : Set ℂ) := by
  simp only [mem_conformalMetricOpenR2_iff, LinearIsometryEquiv.symm_apply_apply]

/-- Conformal metric factor `x ↦ (℘ (Complex.orthonormalBasisOneI.repr.symm x)) ^ 2` on
`EuclideanSpace ℝ (Fin 2)` associated with a weight `℘ : ℂ → ℝ`. -/
noncomputable def conformalMetricToR2 (℘ : ℂ → ℝ) : ℝ² → ℝ :=
  fun x ↦ (℘ (Complex.orthonormalBasisOneI.repr.symm x)) ^ 2

/-- Unfolding identity for `Complex.conformalMetricToR2`. -/
theorem conformalMetricToR2_def (℘ : ℂ → ℝ) :
    conformalMetricToR2 ℘ =
      fun x ↦ (℘ (Complex.orthonormalBasisOneI.repr.symm x)) ^ 2 := rfl

/-- Pointwise evaluation of `Complex.conformalMetricToR2`. -/
@[simp, grind =]
theorem conformalMetricToR2_apply (℘ : ℂ → ℝ) (x : ℝ²) :
    conformalMetricToR2 ℘ x = (℘ (Complex.orthonormalBasisOneI.repr.symm x)) ^ 2 := rfl

/-- Pointwise evaluation of `Complex.conformalMetricToR2` at `repr z`. -/
@[grind =]
theorem conformalMetricToR2_repr (℘ : ℂ → ℝ) (z : ℂ) :
    conformalMetricToR2 ℘ (Complex.orthonormalBasisOneI.repr z) = ℘ z ^ 2 := by
  simp only [conformalMetricToR2_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Smoothness (`ContDiffOn ℝ n`) of `conformalMetricToR2 ℘` on `conformalMetricOpenR2 Ω` from
`ContDiffOn ℝ n ℘ Ω`. -/
theorem contDiffOn_conformalMetricToR2 {n : WithTop ℕ∞} {Ω : Opens ℂ} {℘ : ℂ → ℝ}
    (h℘ : ContDiffOn ℝ n ℘ Ω) :
    ContDiffOn ℝ n (conformalMetricToR2 ℘) (conformalMetricOpenR2 Ω) := by
  have hcomp : ContDiffOn ℝ n (fun x : ℝ² ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm x))
      (conformalMetricOpenR2 Ω) :=
    h℘.comp Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      fun _ hx ↦ mem_conformalMetricOpenR2_iff.mp hx
  simpa only [conformalMetricToR2_def] using hcomp.pow 2

/-- Strict positivity of `conformalMetricToR2 ℘` on `conformalMetricOpenR2 Ω` when `℘ > 0` on
`Ω`. -/
theorem conformalMetricToR2_pos {Ω : Opens ℂ} {℘ : ℂ → ℝ} (h℘_pos : ∀ z ∈ Ω, 0 < ℘ z)
    {x : ℝ²} (hx : x ∈ conformalMetricOpenR2 Ω) : 0 < conformalMetricToR2 ℘ x :=
  sq_pos_of_pos (h℘_pos _ (mem_conformalMetricOpenR2_iff.mp hx))

/-- The planar isothermal Riemannian metric `℘(w)^2 |dw|^2` on `conformalMetricOpenR2 Ω`, built
directly via `TauCeti.Manifold.isothermalMetric`. -/
noncomputable def conformalIsothermalMetric (Ω : Opens ℂ) (℘ : ℂ → ℝ)
    (h℘ : ContDiffOn ℝ ∞ ℘ Ω) (h℘_pos : ∀ z ∈ Ω, 0 < ℘ z) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ²) ∞ ℝ²
      (fun x : conformalMetricOpenR2 Ω ↦ TangentSpace 𝓘(ℝ, ℝ²) x) :=
  TauCeti.Manifold.isothermalMetric (conformalMetricOpenR2 Ω) (conformalMetricToR2 ℘)
    (contDiffOn_conformalMetricToR2 h℘) (fun _ hx ↦ conformalMetricToR2_pos h℘_pos hx)

/-- Unfolding identity for `Complex.conformalIsothermalMetric`. -/
theorem conformalIsothermalMetric_def (Ω : Opens ℂ) (℘ : ℂ → ℝ)
    (h℘ : ContDiffOn ℝ ∞ ℘ Ω) (h℘_pos : ∀ z ∈ Ω, 0 < ℘ z) :
    conformalIsothermalMetric Ω ℘ h℘ h℘_pos =
      TauCeti.Manifold.isothermalMetric (conformalMetricOpenR2 Ω) (conformalMetricToR2 ℘)
        (contDiffOn_conformalMetricToR2 h℘) (fun _ hx ↦ conformalMetricToR2_pos h℘_pos hx) := rfl

/-- Fiberwise inner product of `conformalIsothermalMetric` at `x`:
`℘(repr.symm x)^2 * ⟪v, w⟫_ℝ`. -/
@[simp, grind =]
theorem conformalIsothermalMetric_inner (Ω : Opens ℂ) (℘ : ℂ → ℝ)
    (h℘ : ContDiffOn ℝ ∞ ℘ Ω) (h℘_pos : ∀ z ∈ Ω, 0 < ℘ z)
    (x : conformalMetricOpenR2 Ω) (v w : TangentSpace 𝓘(ℝ, ℝ²) x) :
    (conformalIsothermalMetric Ω ℘ h℘ h℘_pos).inner x v w =
      (℘ (Complex.orthonormalBasisOneI.repr.symm x.val)) ^ 2 *
        inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ²) x v)
          (tangentSpaceCastModel 𝓘(ℝ, ℝ²) x w) := by
  rw [conformalIsothermalMetric_def, TauCeti.Manifold.isothermalMetric_inner,
    conformalMetricToR2_apply]

/-- Gaussian curvature `K_℘(z) = -Δ(log ℘)(z) / ℘(z)^2` of the conformal metric `℘(z)^2 |dz|^2`
at `z ∈ ℂ`. -/
noncomputable def conformalGaussCurvature (℘ : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(TauCeti.Manifold.euclidLaplacian2D
      (fun x ↦ Real.log (℘ (Complex.orthonormalBasisOneI.repr.symm x)))
      (Complex.orthonormalBasisOneI.repr z)) / (℘ z) ^ 2

/-- Unfolding identity for `Complex.conformalGaussCurvature`. -/
theorem conformalGaussCurvature_def (℘ : ℂ → ℝ) (z : ℂ) :
    conformalGaussCurvature ℘ z =
      -(TauCeti.Manifold.euclidLaplacian2D
          (fun x ↦ Real.log (℘ (Complex.orthonormalBasisOneI.repr.symm x)))
          (Complex.orthonormalBasisOneI.repr z)) / (℘ z) ^ 2 := rfl

/-- Coordinate-free Laplacian representation:
`euclidLaplacian2D (fun x ↦ φ (repr.symm x)) (repr z) = Δ φ z`. -/
theorem euclidLaplacian2D_comp_repr_symm (φ : ℂ → ℝ) (z : ℂ) :
    TauCeti.Manifold.euclidLaplacian2D
        (fun x ↦ φ (Complex.orthonormalBasisOneI.repr.symm x))
        (Complex.orthonormalBasisOneI.repr z) = Δ φ z := by
  rw [TauCeti.Manifold.euclidLaplacian2D_eq_laplacian,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ),
    laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [Fin.sum_univ_two]
  have hcomp : (fun x : ℝ² ↦ φ (Complex.orthonormalBasisOneI.repr.symm x)) =
      φ ∘ Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv := rfl
  have h0 : Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have h1 : Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = Complex.I := by
    simp [EuclideanSpace.basisFun_apply]
  have hid (w : ℝ²) :
      iteratedFDeriv ℝ 2 (φ ∘ Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv) w =
        (iteratedFDeriv ℝ 2 φ
          (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
            w)).compContinuousLinearMap fun _ ↦
          (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv : ℝ² →L[ℝ] ℂ) := by
    have h :=
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
        φ uniqueDiffOn_univ (x := w) (mem_univ _) 2
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using h
  rw [hcomp, hid]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  · congr 1
    funext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  · congr 1
    funext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Coordinate-free Laplacian formula for `conformalGaussCurvature`:
`conformalGaussCurvature ℘ z = -(Δ (fun w ↦ Real.log (℘ w)) z) / ℘ z ^ 2`. -/
theorem conformalGaussCurvature_eq_laplacian (℘ : ℂ → ℝ) (z : ℂ) :
    conformalGaussCurvature ℘ z = -(Δ (fun w ↦ Real.log (℘ w)) z) / (℘ z) ^ 2 := by
  rw [conformalGaussCurvature_def,
    euclidLaplacian2D_comp_repr_symm (fun w ↦ Real.log (℘ w)) z]

/-- **Sectional curvature bridge**: at any point `z ∈ Ω` and for any linearly independent tangent
vectors `u, v`, the Levi-Civita sectional curvature of `conformalIsothermalMetric Ω ℘ h℘ h℘_pos`
equals `conformalGaussCurvature ℘ z`. -/
theorem conformalGaussCurvature_eq_sectionalCurvature (Ω : Opens ℂ) (℘ : ℂ → ℝ)
    (h℘ : ContDiffOn ℝ ∞ ℘ Ω) (h℘_pos : ∀ w ∈ Ω, 0 < ℘ w) {z : ℂ} (hz : z ∈ Ω)
    (u v : TangentSpace 𝓘(ℝ, ℝ²)
      (⟨Complex.orthonormalBasisOneI.repr z, repr_mem_conformalMetricOpenR2_iff.mpr hz⟩ :
        conformalMetricOpenR2 Ω))
    (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle
        (fun y : conformalMetricOpenR2 Ω ↦ TangentSpace 𝓘(ℝ, ℝ²) y) :=
        ⟨(conformalIsothermalMetric Ω ℘ h℘ h℘_pos).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ²)
        (conformalMetricOpenR2 Ω)).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ²))
        ⟨Complex.orthonormalBasisOneI.repr z, repr_mem_conformalMetricOpenR2_iff.mpr hz⟩ u v) =
      conformalGaussCurvature ℘ z := by
  rw [conformalIsothermalMetric_def, TauCeti.Manifold.sectionalCurvature_isothermalMetric]
  · set x₀ : ℝ² := Complex.orthonormalBasisOneI.repr z
    have hx₀ : x₀ ∈ conformalMetricOpenR2 Ω := repr_mem_conformalMetricOpenR2_iff.mpr hz
    have hlog_eq : (fun x : ℝ² ↦ Real.log (conformalMetricToR2 ℘ x)) =ᶠ[𝓝 x₀]
        (fun x : ℝ² ↦ (2 : ℝ) * Real.log (℘ (Complex.orthonormalBasisOneI.repr.symm x))) := by
      filter_upwards [(conformalMetricOpenR2 Ω).isOpen.mem_nhds hx₀] with x hx
      rw [conformalMetricToR2_apply, Real.log_pow]
      push_cast; rfl
    have hcd_base : ContDiffAt ℝ 2
        (fun x : ℝ² ↦ Real.log (℘ (Complex.orthonormalBasisOneI.repr.symm x))) x₀ := by
      have hcd℘ : ContDiffAt ℝ 2 ℘ (Complex.orthonormalBasisOneI.repr.symm x₀) := by
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact (h℘.contDiffAt (Ω.isOpen.mem_nhds hz)).of_le (by simp)
      have hcd_symm : ContDiffAt ℝ 2
          (fun x : ℝ² ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm x)) x₀ :=
        hcd℘.comp x₀
          (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
      have hne0 : ℘ (Complex.orthonormalBasisOneI.repr.symm x₀) ≠ 0 := by
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact (h℘_pos z hz).ne'
      exact (Real.contDiffAt_log.mpr hne0).comp x₀ hcd_symm
    have hlap : TauCeti.Manifold.euclidLaplacian2D
          (fun x ↦ Real.log (conformalMetricToR2 ℘ x)) x₀ =
        2 * TauCeti.Manifold.euclidLaplacian2D
          (fun x ↦ Real.log (℘ (Complex.orthonormalBasisOneI.repr.symm x))) x₀ := by
      rw [TauCeti.Manifold.euclidLaplacian2D_eq_laplacian,
        TauCeti.Manifold.euclidLaplacian2D_eq_laplacian,
        (InnerProductSpace.laplacian_congr_nhds hlog_eq).eq_of_nhds,
        show (fun x : ℝ² ↦ 2 * Real.log (℘ (Complex.orthonormalBasisOneI.repr.symm x))) =
          (2 : ℝ) • (fun x : ℝ² ↦ Real.log (℘ (Complex.orthonormalBasisOneI.repr.symm x))) from
          rfl,
        InnerProductSpace.laplacian_smul 2 hcd_base, smul_eq_mul]
    rw [hlap, conformalMetricToR2_repr, conformalGaussCurvature_def]
    dsimp only [x₀]
    have hpz : ℘ z ≠ 0 := (h℘_pos z hz).ne'
    field_simp [hpz]
  exact huv

/-- Flat metric witness: a constant conformal factor `℘ ≡ c` (`c ≠ 0`) has zero Gaussian
curvature everywhere. -/
@[simp]
theorem conformalGaussCurvature_const (c : ℝ) (z : ℂ) :
    conformalGaussCurvature (fun _ ↦ c) z = 0 := by
  rw [conformalGaussCurvature_eq_laplacian, InnerProductSpace.laplacian_const]
  simp

/-- Scaling law for `conformalGaussCurvature`: multiplying `℘` by a positive constant `c` scales
the Gaussian curvature by `c⁻²` at points where `℘` is `C²` and positive. -/
theorem conformalGaussCurvature_const_mul {℘ : ℂ → ℝ} {z : ℂ} {c : ℝ} (hc : 0 < c)
    (h℘ : ContDiffAt ℝ 2 ℘ z) (h℘_pos : 0 < ℘ z) :
    conformalGaussCurvature (fun w ↦ c * ℘ w) z = c⁻¹ ^ 2 * conformalGaussCurvature ℘ z := by
  have hpos_ev : ∀ᶠ w in 𝓝 z, 0 < ℘ w := h℘.continuousAt.eventually_const_lt h℘_pos
  have hev : (fun w ↦ Real.log (c * ℘ w)) =ᶠ[𝓝 z] (fun w ↦ Real.log c + Real.log (℘ w)) := by
    filter_upwards [hpos_ev] with w hw
    exact Real.log_mul hc.ne' hw.ne'
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log (℘ w)) z :=
    (Real.contDiffAt_log.mpr h℘_pos.ne').comp z h℘
  have hlap : Δ (fun w ↦ Real.log (c * ℘ w)) z = Δ (fun w ↦ Real.log (℘ w)) z := by
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      show (fun w ↦ Real.log c + Real.log (℘ w)) =
        (fun _ : ℂ ↦ Real.log c) + (fun w ↦ Real.log (℘ w)) from rfl,
      (contDiffAt_const (c := Real.log c)).laplacian_add hlog,
      InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add]
  rw [conformalGaussCurvature_eq_laplacian, conformalGaussCurvature_eq_laplacian, hlap]
  have hpz : ℘ z ≠ 0 := h℘_pos.ne'
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hpz, hc0]

/-- Conformal metric area `∫ w in Ω, ℘(w)^2` of a planar set `Ω ⊆ ℂ` for the conformal metric
`℘(w)^2 |dw|^2`. -/
noncomputable def conformalMetricArea (℘ : ℂ → ℝ) (Ω : Set ℂ) : ℝ :=
  ∫ w in Ω, ℘ w ^ 2

/-- Unfolding identity for `Complex.conformalMetricArea`. -/
theorem conformalMetricArea_def (℘ : ℂ → ℝ) (Ω : Set ℂ) :
    conformalMetricArea ℘ Ω = ∫ w in Ω, ℘ w ^ 2 := rfl

/-- Nonnegativity of `Complex.conformalMetricArea`. -/
theorem conformalMetricArea_nonneg (℘ : ℂ → ℝ) (Ω : Set ℂ) :
    0 ≤ conformalMetricArea ℘ Ω := by
  rw [conformalMetricArea_def]
  exact integral_nonneg (fun _ ↦ sq_nonneg _)

/-- Empty-set evaluation of `Complex.conformalMetricArea`. -/
@[simp, grind =]
theorem conformalMetricArea_empty (℘ : ℂ → ℝ) : conformalMetricArea ℘ ∅ = 0 := by
  simp [conformalMetricArea_def]

/-- Scaling law for `Complex.conformalMetricArea`: multiplying `℘` by `c` scales area by `c^2`. -/
theorem conformalMetricArea_const_mul (c : ℝ) (℘ : ℂ → ℝ) (Ω : Set ℂ) :
    conformalMetricArea (fun w ↦ c * ℘ w) Ω = c ^ 2 * conformalMetricArea ℘ Ω := by
  simp only [conformalMetricArea_def, mul_pow, integral_const_mul]

/-- Volume-element bridge: `conformalMetricArea ℘ Ω` equals the Lebesgue integral of
`conformalMetricToR2 ℘` over the corresponding subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem conformalMetricArea_eq_r2 (℘ : ℂ → ℝ) (Ω : Set ℂ) :
    conformalMetricArea ℘ Ω =
      ∫ x in (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω), conformalMetricToR2 ℘ x := by
  have hmp : MeasurePreserving (Complex.orthonormalBasisOneI.repr.symm : ℝ² → ℂ) volume volume :=
    Complex.orthonormalBasisOneI.repr.symm.measurePreserving
  rw [conformalMetricArea_def, ← hmp.setIntegral_preimage_emb
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.measurableEmbedding (fun w ↦ ℘ w ^ 2) Ω]
  rfl

private lemma laplacian_log_one_add_mul_norm_sq {c : ℝ} (hc : c ≠ 0) :
    Δ (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2)) 0 = 4 * c := by
  have hpoly : ContDiffAt ℝ 2 (fun z : ℂ ↦ (1 : ℝ) + c * ‖z‖ ^ 2) 0 :=
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
  have hcd : ContDiffAt ℝ 2 (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2)) 0 :=
    ContDiffAt.log hpoly (by simp)
  have hdir (v : ℂ) (hv : ‖v‖ = 1) :
      iteratedFDeriv ℝ 2 (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2)) 0 ![v, v] = 2 * c := by
    have hfd1 : ∀ t ∈ Ioo (-(2 * |c| + 1)⁻¹ : ℝ) (2 * |c| + 1)⁻¹,
        fderiv ℝ (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2)) (t • v) v =
          2 * c * t / (1 + c * t ^ 2) := by
      intro t ht
      have ht_bd : |t| < (2 * |c| + 1)⁻¹ := abs_lt.mpr ht
      have hct2 : |c * t ^ 2| < 1 := by
        have hpos : (0 : ℝ) < 2 * |c| + 1 := by positivity
        have h1 : |t| < 1 := ht_bd.trans_le (inv_le_one_of_one_le₀ (by linarith [abs_nonneg c]))
        calc |c * t ^ 2| = |c| * |t| * |t| := by rw [abs_mul, abs_pow, sq, ← mul_assoc]
          _ ≤ |c| * (2 * |c| + 1)⁻¹ * 1 := by gcongr
          _ < 1 := by
            rw [mul_one, ← div_eq_mul_inv, div_lt_one hpos]
            linarith [abs_nonneg c]
      have ht2 : 1 + c * t ^ 2 ≠ 0 := by linarith [neg_le_abs (c * t ^ 2)]
      have hnsq : HasFDerivAt (fun z : ℂ ↦ 1 + c * ‖z‖ ^ 2)
          ((2 * c) • innerSL ℝ (t • v)) (t • v) := by
        refine ((hasFDerivAt_const (1 : ℝ) (t • v)).fun_add
          ((hasStrictFDerivAt_norm_sq (t • v)).hasFDerivAt.const_mul c)).congr_fderiv ?_
        ext w
        simp [smul_eq_mul]
        ring
      have hnorm_tv : ‖t • v‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
      have hlog : HasFDerivAt (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2))
          ((1 + c * ‖t • v‖ ^ 2)⁻¹ • ((2 * c) • innerSL ℝ (t • v))) (t • v) :=
        (Real.hasDerivAt_log (by rw [hnorm_tv]; exact ht2)).comp_hasFDerivAt (t • v) hnsq
      rw [hlog.fderiv]
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one, smul_eq_mul, hnorm_tv]
      field_simp [ht2]
    have hev_t : (fun t : ℝ ↦ 2 * c * t / (1 + c * t ^ 2)) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ fderiv ℝ (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2)) (t • v) v) := by
      have hpos : (0 : ℝ) < (2 * |c| + 1)⁻¹ := inv_pos.mpr (by positivity)
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hpos) hpos] with t ht
      exact (hfd1 t ht).symm
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ fderiv ℝ (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2)) (t • v) v)
        (iteratedFDeriv ℝ 2 (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2)) 0 ![v, v]) 0 := by
      have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fun z : ℂ ↦ Real.log (1 + c * ‖z‖ ^ 2))) 0 :=
        (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have happ0 : HasFDerivAt (fun z : ℂ ↦ fderiv ℝ (fun w ↦ Real.log (1 + c * ‖w‖ ^ 2)) z v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp
            (fderiv ℝ (fderiv ℝ (fun w ↦ Real.log (1 + c * ‖w‖ ^ 2))) 0)) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp 0 hfd2.hasFDerivAt
      have happ : HasFDerivAt (fun z : ℂ ↦ fderiv ℝ (fun w ↦ Real.log (1 + c * ‖w‖ ^ 2)) z v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp
            (fderiv ℝ (fderiv ℝ (fun w ↦ Real.log (1 + c * ‖w‖ ^ 2))) 0)) ((0 : ℝ) • v) := by
        simpa only [zero_smul] using happ0
      have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hc0 := happ.comp_hasDerivAt (0 : ℝ) hline
      rw [iteratedFDeriv_two_apply]
      exact hc0
    have hrat : HasDerivAt (fun t : ℝ ↦ 2 * c * t / (1 + c * t ^ 2)) (2 * c) 0 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * c)
      have hden : HasDerivAt (fun t : ℝ ↦ 1 + c * t ^ 2) 0 0 := by
        simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
      simpa using hnum.fun_div hden (by norm_num)
    exact (hcomp.congr_of_eventuallyEq hev_t).unique hrat
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [hdir 1 norm_one, hdir I norm_I]
  ring

/-- Concrete curvature witness 1 (Poincaré disk): `℘(z) = 2 / (1 - ‖z‖^2)` has Gaussian
curvature `-1` at `0`. -/
theorem conformalGaussCurvature_poincareDisk_zero :
    conformalGaussCurvature (fun z ↦ 2 / (1 - ‖z‖ ^ 2)) 0 = -1 := by
  set p : ℂ → ℝ := fun z ↦ 2 / (1 - ‖z‖ ^ 2)
  have hev : (fun z ↦ Real.log (p z)) =ᶠ[𝓝 (0 : ℂ)]
      (fun z ↦ Real.log 2 - Real.log (1 + (-1 : ℝ) * ‖z‖ ^ 2)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [mem_ball_zero_iff] at hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    simpa [p, sub_eq_add_neg, neg_one_mul] using Real.log_div two_ne_zero h1z.ne'
  have hsub : (fun z : ℂ ↦ Real.log 2 - Real.log (1 + (-1 : ℝ) * ‖z‖ ^ 2)) =
      (fun _ : ℂ ↦ Real.log 2) - (fun z : ℂ ↦ Real.log (1 + (-1 : ℝ) * ‖z‖ ^ 2)) := rfl
  have hcd_one : ContDiffAt ℝ 2 (fun z : ℂ ↦ Real.log (1 + (-1 : ℝ) * ‖z‖ ^ 2)) 0 :=
    ContDiffAt.log (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
      (by simp)
  rw [conformalGaussCurvature_eq_laplacian,
    (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, hsub,
    (contDiffAt_const (c := Real.log 2)).laplacian_sub hcd_one,
    InnerProductSpace.laplacian_const, Pi.zero_apply, zero_sub,
    laplacian_log_one_add_mul_norm_sq (by norm_num)]
  norm_num [p]

/-- Concrete curvature witness 2 (round sphere stereographic metric): `℘(z) = 2 / (1 + ‖z‖^2)`
has Gaussian curvature `+1` at `0`. -/
theorem conformalGaussCurvature_sphere_zero :
    conformalGaussCurvature (fun z ↦ 2 / (1 + ‖z‖ ^ 2)) 0 = 1 := by
  set p : ℂ → ℝ := fun z ↦ 2 / (1 + ‖z‖ ^ 2)
  have hev : (fun z ↦ Real.log (p z)) =ᶠ[𝓝 (0 : ℂ)]
      (fun z ↦ Real.log 2 - Real.log (1 + (1 : ℝ) * ‖z‖ ^ 2)) := by
    filter_upwards with z
    simpa [p] using Real.log_div two_ne_zero (by positivity)
  have hsub : (fun z : ℂ ↦ Real.log 2 - Real.log (1 + (1 : ℝ) * ‖z‖ ^ 2)) =
      (fun _ : ℂ ↦ Real.log 2) - (fun z : ℂ ↦ Real.log (1 + (1 : ℝ) * ‖z‖ ^ 2)) := rfl
  have hcd_one : ContDiffAt ℝ 2 (fun z : ℂ ↦ Real.log (1 + (1 : ℝ) * ‖z‖ ^ 2)) 0 :=
    ContDiffAt.log (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
      (by simp)
  rw [conformalGaussCurvature_eq_laplacian,
    (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, hsub,
    (contDiffAt_const (c := Real.log 2)).laplacian_sub hcd_one,
    InnerProductSpace.laplacian_const, Pi.zero_apply, zero_sub,
    laplacian_log_one_add_mul_norm_sq one_ne_zero]
  norm_num [p]

/-! ### Wirtinger–Laplacian bridge and conjugation rules -/

/-- `∂_z (star ∘ g) = star (∂_{\bar z} g)` at every `ℝ`-differentiable point. -/
theorem planarWirtingerDeriv_star_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ star (g w)) z = star (planarWirtingerDerivBar g z) := by
  have hcomp : HasFDerivAt (fun w ↦ star (g w))
      (conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z)) z :=
    conjCLE.hasFDerivAt.comp z hg.hasFDerivAt
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    RCLike.star_def, map_mul, map_add, map_inv₀, map_ofNat, conj_I]
  ring

/-- `∂_{\bar z} (star ∘ g) = star (∂_z g)` at every `ℝ`-differentiable point. -/
theorem planarWirtingerDerivBar_star_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ star (g w)) z = star (planarWirtingerDeriv g z) := by
  have hcomp : HasFDerivAt (fun w ↦ star (g w))
      (conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z)) z :=
    conjCLE.hasFDerivAt.comp z hg.hasFDerivAt
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    RCLike.star_def, map_mul, map_sub, map_inv₀, map_ofNat, conj_I]
  ring

/-- For a real-valued map `φ : ℂ → ℝ`, `∂_{\bar z} (φ : ℂ) = star (∂_z (φ : ℂ))`. -/
theorem planarWirtingerDerivBar_ofReal_eq_star (φ : ℂ → ℝ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ (φ w : ℂ)) z =
      star (planarWirtingerDeriv (fun w ↦ (φ w : ℂ)) z) := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDeriv_eq_fderiv]
  by_cases hφ : DifferentiableAt ℝ φ z
  · have hfd : fderiv ℝ (fun w ↦ (φ w : ℂ)) z =
        ofRealCLM.comp (fderiv ℝ φ z) :=
      (ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
    rw [hfd]
    simp [RCLike.star_def, conj_I]
  · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ (φ w : ℂ)) z := fun h ↦
      hφ (reCLM.differentiableAt.comp z h)
    rw [fderiv_zero_of_not_differentiableAt hnd]
    simp

private lemma hasFDerivAt_planarWirtingerDerivBar {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    HasFDerivAt (planarWirtingerDerivBar u)
      ((2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ 1).comp (fderiv ℝ (fderiv ℝ u) z) +
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ Complex.I).comp
          (fderiv ℝ (fderiv ℝ u) z)))) z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ (v : ℂ) : HasFDerivAt (fun w ↦ fderiv ℝ u w v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hfd.hasFDerivAt
  have hfun : planarWirtingerDerivBar u =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u w 1 + Complex.I * fderiv ℝ u w Complex.I) :=
    funext (planarWirtingerDerivBar_eq_fderiv u)
  rw [hfun]
  exact (((happ 1).fun_add ((happ Complex.I).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).congr_fderiv
    (by ext w; simp [smul_eq_mul])

/-- Symmetry of mixed second Wirtinger derivatives `∂_z (∂_{\bar z} u) = ∂_{\bar z} (∂_z u)`
at any `C²` point. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_commAt {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    planarWirtingerDeriv (planarWirtingerDerivBar u) z =
      planarWirtingerDerivBar (planarWirtingerDeriv u) z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ (v : ℂ) : HasFDerivAt (fun w ↦ fderiv ℝ u w v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hfd.hasFDerivAt
  have hbar := hasFDerivAt_planarWirtingerDerivBar hu
  have hhol : HasFDerivAt (planarWirtingerDeriv u)
      ((2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ 1).comp (fderiv ℝ (fderiv ℝ u) z) -
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ Complex.I).comp
          (fderiv ℝ (fderiv ℝ u) z)))) z := by
    have hfun : planarWirtingerDeriv u =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u w 1 - Complex.I * fderiv ℝ u w Complex.I) :=
      funext (planarWirtingerDeriv_eq_fderiv u)
    rw [hfun]
    exact (((happ 1).fun_sub ((happ Complex.I).const_mul Complex.I)).const_mul
      (2 : ℂ)⁻¹).congr_fderiv (by ext w; simp [smul_eq_mul])
  have hsymm := hu.isSymmSndFDerivAt (by simp) 1 Complex.I
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hbar.fderiv, hhol.fderiv]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hsymm]
  linear_combination (fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I / 4) *
    (Complex.I_sq : Complex.I ^ 2 = -1) -
    (fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I / 4) * (Complex.I_sq : Complex.I ^ 2 = -1)

/-- Exact identity `4 * ∂_z (∂_{\bar z} u)(z) = Δ u(z)` at any `C²` point `z`. -/
theorem four_mul_planarWirtingerDeriv_planarWirtingerDerivBar {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    4 * planarWirtingerDeriv (planarWirtingerDerivBar u) z = Δ u z := by
  have hbar := hasFDerivAt_planarWirtingerDerivBar hu
  have hsymm := hu.isSymmSndFDerivAt (by simp) 1 Complex.I
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, planarWirtingerDeriv_eq_fderiv,
    hbar.fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hsymm]
  linear_combination -(fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) *
    (Complex.I_sq : Complex.I ^ 2 = -1)

/-- Exact identity `4 * ∂_{\bar z} (∂_z u)(z) = Δ u(z)` at any `C²` point `z`. -/
theorem four_mul_planarWirtingerDerivBar_planarWirtingerDeriv {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    4 * planarWirtingerDerivBar (planarWirtingerDeriv u) z = Δ u z := by
  rw [← planarWirtingerDeriv_planarWirtingerDerivBar_commAt hu]
  exact four_mul_planarWirtingerDeriv_planarWirtingerDerivBar hu

/-- Real-valued Laplacian bridge: `4 * ∂_z (∂_{\bar z} (φ : ℂ))(z) = (Δ φ z : ℂ)` for `C²`
real-valued `φ : ℂ → ℝ`. -/
theorem four_mul_planarWirtingerDeriv_ofReal_laplacian {φ : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) :
    4 * planarWirtingerDeriv (planarWirtingerDerivBar (fun w ↦ (φ w : ℂ))) z =
      (Δ φ z : ℂ) := by
  have hcd : ContDiffAt ℝ 2 (fun w ↦ (φ w : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hφ
  rw [four_mul_planarWirtingerDeriv_planarWirtingerDerivBar hcd,
    laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  have heq (v : ℂ) : iteratedFDeriv ℝ 2 (fun w ↦ (φ w : ℂ)) z ![v, v] =
      ((iteratedFDeriv ℝ 2 φ z ![v, v] : ℝ) : ℂ) := by
    have hcomp := ofRealCLM.iteratedFDeriv_comp_left hφ le_rfl
    have happ := congrArg
      (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) ℂ ↦ M ![v, v]) hcomp
    simpa [Function.comp_def] using happ
  rw [heq 1, heq Complex.I, ofReal_add]

end ConformalSurfaceMetrics

/-! ### Part 2: $\wp$-Harmonic mappings, Hopf differential, and real PDE equivalence -/

section WpHarmonicMappings

/-- A planar map `f : ℂ → ℂ` is **$\wp$-harmonic on `D ⊆ ℂ`** for a conformal weight
`℘ : ℂ → ℝ` if `D` is open, `f` is `C²` on `D`, `℘` is `C¹` and strictly positive at `f z` for
all `z ∈ D`, and the Euler–Lagrange equation
`∂_z (∂_{\bar z} f)(z) + (2 ∂_w ℘(f z) / ℘(f z)) ∂_z f(z) ∂_{\bar z} f(z) = 0` holds on `D`. -/
def IsWpHarmonicOn (℘ : ℂ → ℝ) (f : ℂ → ℂ) (D : Set ℂ) : Prop :=
  IsOpen D ∧ ContDiffOn ℝ 2 f D ∧ (∀ z ∈ D, ContDiffAt ℝ 1 ℘ (f z) ∧ 0 < ℘ (f z)) ∧
    ∀ z ∈ D,
      planarWirtingerDeriv (planarWirtingerDerivBar f) z +
        (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
          planarWirtingerDeriv f z * planarWirtingerDerivBar f z = 0

/-- Unfolding identity for `Complex.IsWpHarmonicOn`. -/
theorem isWpHarmonicOn_def (℘ : ℂ → ℝ) (f : ℂ → ℂ) (D : Set ℂ) :
    IsWpHarmonicOn ℘ f D ↔
      IsOpen D ∧ ContDiffOn ℝ 2 f D ∧ (∀ z ∈ D, ContDiffAt ℝ 1 ℘ (f z) ∧ 0 < ℘ (f z)) ∧
        ∀ z ∈ D,
          planarWirtingerDeriv (planarWirtingerDerivBar f) z +
            (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
              planarWirtingerDeriv f z * planarWirtingerDerivBar f z = 0 := Iff.rfl

/-- Characterization of `Complex.IsWpHarmonicOn`. -/
@[simp, grind =]
theorem isWpHarmonicOn_iff {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ} :
    IsWpHarmonicOn ℘ f D ↔
      IsOpen D ∧ ContDiffOn ℝ 2 f D ∧ (∀ z ∈ D, ContDiffAt ℝ 1 ℘ (f z) ∧ 0 < ℘ (f z)) ∧
        ∀ z ∈ D,
          planarWirtingerDeriv (planarWirtingerDerivBar f) z +
            (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
              planarWirtingerDeriv f z * planarWirtingerDerivBar f z = 0 := Iff.rfl

theorem IsWpHarmonicOn.isOpen {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) : IsOpen D := hf.1

theorem IsWpHarmonicOn.contDiffOn {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) : ContDiffOn ℝ 2 f D := hf.2.1

theorem IsWpHarmonicOn.contDiffAt_weight {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) {z : ℂ} (hz : z ∈ D) : ContDiffAt ℝ 1 ℘ (f z) :=
  (hf.2.2.1 z hz).1

theorem IsWpHarmonicOn.pos {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) {z : ℂ} (hz : z ∈ D) : 0 < ℘ (f z) :=
  (hf.2.2.1 z hz).2

/-- Restriction of `IsWpHarmonicOn` to an open subset. -/
theorem IsWpHarmonicOn.mono {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D D' : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) (hD' : IsOpen D') (hsub : D' ⊆ D) :
    IsWpHarmonicOn ℘ f D' :=
  ⟨hD', hf.contDiffOn.mono hsub, fun z hz ↦ hf.2.2.1 z (hsub hz),
    fun z hz ↦ hf.2.2.2 z (hsub hz)⟩

/-- Agreement on an open set `D` preserves `IsWpHarmonicOn`. -/
theorem IsWpHarmonicOn.congr {℘ : ℂ → ℝ} {f g : ℂ → ℂ} {D : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) (hfg : EqOn f g D) : IsWpHarmonicOn ℘ g D := by
  have hev : ∀ z ∈ D, f =ᶠ[𝓝 z] g := fun z hz ↦
    Filter.eventuallyEq_of_mem (hf.isOpen.mem_nhds hz) hfg
  have hbar_ev : ∀ z ∈ D, planarWirtingerDerivBar f =ᶠ[𝓝 z] planarWirtingerDerivBar g :=
    fun z hz ↦ Filter.eventuallyEq_of_mem (hf.isOpen.mem_nhds hz) fun w hw ↦
      (hev w hw).planarWirtingerDerivBar
  refine ⟨hf.isOpen, hf.contDiffOn.congr fun z hz ↦ (hfg hz).symm, ?_, ?_⟩
  · intro z hz
    rw [← hfg hz]
    exact hf.2.2.1 z hz
  · intro z hz
    rw [← (hbar_ev z hz).planarWirtingerDeriv, ← hfg hz,
      ← (hev z hz).planarWirtingerDeriv, ← (hev z hz).planarWirtingerDerivBar]
    exact hf.2.2.2 z hz

/-- Constant maps into `{w | ContDiffAt ℝ 1 ℘ w ∧ 0 < ℘ w}` are `wp`-harmonic on any open set. -/
theorem isWpHarmonicOn_const {℘ : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D) {c : ℂ}
    (hc_reg : ContDiffAt ℝ 1 ℘ c) (hc_pos : 0 < ℘ c) :
    IsWpHarmonicOn ℘ (fun _ ↦ c) D :=
  ⟨hD, contDiffOn_const, fun _ _ ↦ ⟨hc_reg, hc_pos⟩, fun z _ ↦ by
    have hbar : planarWirtingerDerivBar (fun _ : ℂ ↦ c) = 0 := by
      funext w; exact planarWirtingerDerivBar_const c w
    simp [hbar]⟩

/-- Every holomorphic map `f` on open `D` into `{w | ContDiffAt ℝ 1 ℘ w ∧ 0 < ℘ w}` is
`wp`-harmonic on `D`. -/
theorem isWpHarmonicOn_of_differentiableOn {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (h℘ : ∀ z ∈ D, ContDiffAt ℝ 1 ℘ (f z) ∧ 0 < ℘ (f z)) :
    IsWpHarmonicOn ℘ f D := by
  have hcd : ContDiffOn ℝ 2 f D :=
    (((hf.analyticOnNhd hD).contDiffOn hD.uniqueDiffOn).restrict_scalars ℝ).of_le le_top
  refine ⟨hD, hcd, h℘, fun z hz ↦ ?_⟩
  have hbar_ev : planarWirtingerDerivBar f =ᶠ[𝓝 z] 0 := by
    filter_upwards [hD.mem_nhds hz] with w hw
    exact planarWirtingerDerivBar_of_differentiableAt (hf.differentiableAt (hD.mem_nhds hw))
  rw [hbar_ev.planarWirtingerDeriv, planarWirtingerDeriv_zero,
    planarWirtingerDerivBar_of_differentiableAt (hf.differentiableAt (hD.mem_nhds hz))]
  simp

/-- The **Hopf differential** coefficient
`Φ_℘(f)(z) = ℘(f z)^2 * ∂_z f(z) * star (∂_{\bar z} f(z))` of `f` with respect to `℘`. -/
noncomputable def wpHopfDiff (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((℘ (f z) : ℂ) ^ 2) * planarWirtingerDeriv f z * star (planarWirtingerDerivBar f z)

/-- Unfolding identity for `Complex.wpHopfDiff`. -/
theorem wpHopfDiff_def (℘ : ℂ → ℝ) (f : ℂ → ℂ) :
    wpHopfDiff ℘ f =
      fun z ↦ ((℘ (f z) : ℂ) ^ 2) * planarWirtingerDeriv f z * star (planarWirtingerDerivBar f z) :=
  rfl

/-- Pointwise evaluation of `Complex.wpHopfDiff`. -/
@[simp, grind =]
theorem wpHopfDiff_apply (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpHopfDiff ℘ f z =
      ((℘ (f z) : ℂ) ^ 2) * planarWirtingerDeriv f z * star (planarWirtingerDerivBar f z) := rfl

/-- `wpHopfDiff` vanishes at any complex-differentiable point. -/
theorem wpHopfDiff_of_differentiableAt (℘ : ℂ → ℝ) {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : wpHopfDiff ℘ f z = 0 := by
  simp [wpHopfDiff_apply, planarWirtingerDerivBar_of_differentiableAt hf]

/-- Conformal holomorphic squared derivative density `℘(f z)^2 * ‖∂_z f(z)‖^2`. -/
noncomputable def wpHolomorphicDerivSq (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ℘ (f z) ^ 2 * ‖planarWirtingerDeriv f z‖ ^ 2

theorem wpHolomorphicDerivSq_def (℘ : ℂ → ℝ) (f : ℂ → ℂ) :
    wpHolomorphicDerivSq ℘ f = fun z ↦ ℘ (f z) ^ 2 * ‖planarWirtingerDeriv f z‖ ^ 2 := rfl

@[simp, grind =]
theorem wpHolomorphicDerivSq_apply (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpHolomorphicDerivSq ℘ f z = ℘ (f z) ^ 2 * ‖planarWirtingerDeriv f z‖ ^ 2 := rfl

theorem wpHolomorphicDerivSq_nonneg (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ wpHolomorphicDerivSq ℘ f z := by
  rw [wpHolomorphicDerivSq_apply]; positivity

/-- Conformal antiholomorphic squared derivative density `℘(f z)^2 * ‖∂_{\bar z} f(z)‖^2`. -/
noncomputable def wpAntiholomorphicDerivSq (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ℘ (f z) ^ 2 * ‖planarWirtingerDerivBar f z‖ ^ 2

theorem wpAntiholomorphicDerivSq_def (℘ : ℂ → ℝ) (f : ℂ → ℂ) :
    wpAntiholomorphicDerivSq ℘ f =
      fun z ↦ ℘ (f z) ^ 2 * ‖planarWirtingerDerivBar f z‖ ^ 2 := rfl

@[simp, grind =]
theorem wpAntiholomorphicDerivSq_apply (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpAntiholomorphicDerivSq ℘ f z = ℘ (f z) ^ 2 * ‖planarWirtingerDerivBar f z‖ ^ 2 := rfl

theorem wpAntiholomorphicDerivSq_nonneg (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ wpAntiholomorphicDerivSq ℘ f z := by
  rw [wpAntiholomorphicDerivSq_apply]; positivity

/-- Conformal Jacobian `J_℘(f)(z) = ℘(f z)^2 * J_f(z)`. -/
noncomputable def wpJacobian (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ℘ (f z) ^ 2 * complexJacobian f z

theorem wpJacobian_def (℘ : ℂ → ℝ) (f : ℂ → ℂ) :
    wpJacobian ℘ f = fun z ↦ ℘ (f z) ^ 2 * complexJacobian f z := rfl

@[simp, grind =]
theorem wpJacobian_apply (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpJacobian ℘ f z = ℘ (f z) ^ 2 * complexJacobian f z := rfl

theorem wpJacobian_eq_sub (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpJacobian ℘ f z = wpHolomorphicDerivSq ℘ f z - wpAntiholomorphicDerivSq ℘ f z := by
  rw [wpJacobian_apply, complexJacobian_apply, wpHolomorphicDerivSq_apply,
    wpAntiholomorphicDerivSq_apply]
  ring

/-- Total conformal energy density `e_℘(f)(z) = ℘(f z)^2 * (‖∂_z f(z)‖^2 + ‖∂_{\bar z} f(z)‖^2)`. -/
noncomputable def wpEnergyDensity (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ℘ (f z) ^ 2 * (‖planarWirtingerDeriv f z‖ ^ 2 + ‖planarWirtingerDerivBar f z‖ ^ 2)

theorem wpEnergyDensity_def (℘ : ℂ → ℝ) (f : ℂ → ℂ) :
    wpEnergyDensity ℘ f =
      fun z ↦ ℘ (f z) ^ 2 * (‖planarWirtingerDeriv f z‖ ^ 2 + ‖planarWirtingerDerivBar f z‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem wpEnergyDensity_apply (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpEnergyDensity ℘ f z =
      ℘ (f z) ^ 2 * (‖planarWirtingerDeriv f z‖ ^ 2 + ‖planarWirtingerDerivBar f z‖ ^ 2) := rfl

theorem wpEnergyDensity_nonneg (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ wpEnergyDensity ℘ f z := by
  rw [wpEnergyDensity_apply]; positivity

theorem wpEnergyDensity_eq_add (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpEnergyDensity ℘ f z = wpHolomorphicDerivSq ℘ f z + wpAntiholomorphicDerivSq ℘ f z := by
  rw [wpEnergyDensity_apply, wpHolomorphicDerivSq_apply, wpAntiholomorphicDerivSq_apply]
  ring

/-- Exact defect identity `e_℘(f)^2 - J_℘(f)^2 = 4 * ‖Φ_℘(f)‖^2`. -/
theorem wpEnergyDensity_sq_sub_wpJacobian_sq (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpEnergyDensity ℘ f z ^ 2 - wpJacobian ℘ f z ^ 2 = 4 * ‖wpHopfDiff ℘ f z‖ ^ 2 := by
  rw [wpEnergyDensity_eq_add, wpJacobian_eq_sub, wpHopfDiff_apply, norm_mul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, mul_pow, sq_abs,
    wpHolomorphicDerivSq_apply, wpAntiholomorphicDerivSq_apply]
  ring

/-- Pointwise AM–GM inequality `2 * ‖wpHopfDiff ℘ f z‖ ≤ wpEnergyDensity ℘ f z`. -/
theorem two_mul_norm_wpHopfDiff_le (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    2 * ‖wpHopfDiff ℘ f z‖ ≤ wpEnergyDensity ℘ f z := by
  rw [wpHopfDiff_apply, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_star, wpEnergyDensity_apply]
  nlinarith [sq_nonneg (℘ (f z)),
    sq_nonneg (‖planarWirtingerDeriv f z‖ - ‖planarWirtingerDerivBar f z‖)]

/-- Exact Wirtinger derivative identity for the Hopf differential at a `C²` point of `f` and
`C²` point of `℘`:
`∂_{\bar z} (Φ_℘(f))(z) = ℘(f z)^2 * (E * star (∂_{\bar z} f z) + ∂_z f z * star E)`,
where `E` is the `wp`-harmonic Euler–Lagrange residual. -/
theorem planarWirtingerDerivBar_wpHopfDiff {℘ : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (h℘ : ContDiffAt ℝ 2 ℘ (f z)) (h℘_pos : 0 < ℘ (f z)) :
    let E := planarWirtingerDeriv (planarWirtingerDerivBar f) z +
      (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
        planarWirtingerDeriv f z * planarWirtingerDerivBar f z
    planarWirtingerDerivBar (wpHopfDiff ℘ f) z =
      ((℘ (f z) : ℂ) ^ 2) * (E * star (planarWirtingerDerivBar f z) +
        planarWirtingerDeriv f z * star E) := by
  intro E
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have h℘1 : DifferentiableAt ℝ (fun w ↦ (℘ w : ℂ)) (f z) :=
    (ofRealCLM.contDiff.contDiffAt.comp (f z) h℘).differentiableAt (by norm_num)
  have hpf : DifferentiableAt ℝ (fun w ↦ (℘ (f w) : ℂ)) z := h℘1.comp z hf1
  have hpf2 : DifferentiableAt ℝ (fun w ↦ (℘ (f w) : ℂ) ^ 2) z := hpf.pow 2
  have hfz : DifferentiableAt ℝ (planarWirtingerDeriv f) z := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : planarWirtingerDeriv f =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - Complex.I * fderiv ℝ f w Complex.I) :=
      funext (planarWirtingerDeriv_eq_fderiv f)
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℂ 1).differentiableAt.comp z hfd |>.sub
      (((ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiableAt.comp z hfd).const_mul
        Complex.I)).const_mul (2 : ℂ)⁻¹
  have hfzb : DifferentiableAt ℝ (planarWirtingerDerivBar f) z := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : planarWirtingerDerivBar f =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + Complex.I * fderiv ℝ f w Complex.I) :=
      funext (planarWirtingerDerivBar_eq_fderiv f)
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℂ 1).differentiableAt.comp z hfd |>.add
      (((ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiableAt.comp z hfd).const_mul
        Complex.I)).const_mul (2 : ℂ)⁻¹
  have hstar_fzb : DifferentiableAt ℝ (fun w ↦ star (planarWirtingerDerivBar f w)) z :=
    conjCLE.differentiableAt.comp z hfzb
  have hmul1 : planarWirtingerDerivBar (fun w ↦ ((℘ (f w) : ℂ) ^ 2 * planarWirtingerDeriv f w) *
      star (planarWirtingerDerivBar f w)) z =
      planarWirtingerDerivBar (fun w ↦ (℘ (f w) : ℂ) ^ 2 * planarWirtingerDeriv f w) z *
        star (planarWirtingerDerivBar f z) +
      ((℘ (f z) : ℂ) ^ 2 * planarWirtingerDeriv f z) *
        planarWirtingerDerivBar (fun w ↦ star (planarWirtingerDerivBar f w)) z :=
    planarWirtingerDerivBar_mul (hpf2.mul hfz) hstar_fzb
  have hmul2 : planarWirtingerDerivBar (fun w ↦ (℘ (f w) : ℂ) ^ 2 * planarWirtingerDeriv f w) z =
      planarWirtingerDerivBar (fun w ↦ (℘ (f w) : ℂ) ^ 2) z * planarWirtingerDeriv f z +
      (℘ (f z) : ℂ) ^ 2 * planarWirtingerDerivBar (planarWirtingerDeriv f) z :=
    planarWirtingerDerivBar_mul hpf2 hfz
  have hsq_bar : planarWirtingerDerivBar (fun w ↦ (℘ (f w) : ℂ) ^ 2) z =
      2 * (℘ (f z) : ℂ) * planarWirtingerDerivBar (fun w ↦ (℘ (f w) : ℂ)) z := by
    have h := planarWirtingerDerivBar_mul hpf hpf
    simpa only [sq] using h.trans (by ring)
  have hcomp_bar : planarWirtingerDerivBar (fun w ↦ (℘ (f w) : ℂ)) z =
      planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) * planarWirtingerDerivBar f z +
        star (planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z)) *
          star (planarWirtingerDeriv f z) := by
    have hc := planarWirtingerDerivBar_comp (g := fun w ↦ (℘ w : ℂ)) (F := f) h℘1 hf1
    rw [planarWirtingerDerivBar_ofReal_eq_star] at hc
    simpa only [Function.comp_def, RCLike.star_def] using hc
  rw [wpHopfDiff_def, hmul1, hmul2, hsq_bar, hcomp_bar,
    planarWirtingerDerivBar_star_comp hfzb,
    ← planarWirtingerDeriv_planarWirtingerDerivBar_commAt hf]
  have hp_ne : (℘ (f z) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h℘_pos.ne'
  dsimp only [E]
  simp only [RCLike.star_def, map_add, map_mul, map_div₀, map_ofNat, conj_ofReal]
  field_simp [hp_ne]
  ring

/-- **Forward Hopf theorem**: if `f` is `wp`-harmonic on open `D` and `℘` is `C²` at `f z` for
every `z ∈ D`, then `wpHopfDiff ℘ f` is complex differentiable on `D`. -/
theorem differentiableOn_wpHopfDiff_of_isWpHarmonicOn {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) (h℘ : ∀ z ∈ D, ContDiffAt ℝ 2 ℘ (f z)) :
    DifferentiableOn ℂ (wpHopfDiff ℘ f) D := by
  intro z hz
  have hf2 : ContDiffAt ℝ 2 f z := hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hz)
  have h℘2 : ContDiffAt ℝ 2 ℘ (f z) := h℘ z hz
  have hdiffR : DifferentiableAt ℝ (wpHopfDiff ℘ f) z := by
    have hf1 : DifferentiableAt ℝ f z := hf2.differentiableAt (by norm_num)
    have h℘1 : DifferentiableAt ℝ (fun w ↦ (℘ w : ℂ)) (f z) :=
      (ofRealCLM.contDiff.contDiffAt.comp (f z) h℘2).differentiableAt (by norm_num)
    have hpf2 : DifferentiableAt ℝ (fun w ↦ (℘ (f w) : ℂ) ^ 2) z :=
      (h℘1.comp z hf1).pow 2
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfz : DifferentiableAt ℝ (planarWirtingerDeriv f) z := by
      have heq : planarWirtingerDeriv f =
          fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - Complex.I * fderiv ℝ f w Complex.I) :=
        funext (planarWirtingerDeriv_eq_fderiv f)
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℂ 1).differentiableAt.comp z hfd |>.sub
        (((ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiableAt.comp z hfd).const_mul
          Complex.I)).const_mul (2 : ℂ)⁻¹
    have hfzb : DifferentiableAt ℝ (planarWirtingerDerivBar f) z := by
      have heq : planarWirtingerDerivBar f =
          fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + Complex.I * fderiv ℝ f w Complex.I) :=
        funext (planarWirtingerDerivBar_eq_fderiv f)
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℂ 1).differentiableAt.comp z hfd |>.add
        (((ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiableAt.comp z hfd).const_mul
          Complex.I)).const_mul (2 : ℂ)⁻¹
    exact ((hpf2.mul hfz).mul (conjCLE.differentiableAt.comp z hfzb))
  have hbar := planarWirtingerDerivBar_wpHopfDiff hf2 h℘2 (hf.pos hz)
  have hE : planarWirtingerDeriv (planarWirtingerDerivBar f) z +
      (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
        planarWirtingerDeriv f z * planarWirtingerDerivBar f z = 0 := hf.2.2.2 z hz
  have hbar0 : planarWirtingerDerivBar (wpHopfDiff ℘ f) z = 0 := by
    dsimp only at hbar
    rw [hE] at hbar
    simpa using hbar
  exact ((differentiableAt_iff_planarWirtingerDerivBar_eq_zero hdiffR).mpr
    hbar0).differentiableWithinAt

/-- Open-target variant of the forward Hopf theorem. -/
theorem differentiableOn_wpHopfDiff_of_mapsTo {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D Ω : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) (hΩ : IsOpen Ω) (hmap : MapsTo f D Ω)
    (h℘ : ContDiffOn ℝ 2 ℘ Ω) :
    DifferentiableOn ℂ (wpHopfDiff ℘ f) D :=
  differentiableOn_wpHopfDiff_of_isWpHarmonicOn hf fun _ hz ↦
    h℘.contDiffAt (hΩ.mem_nhds (hmap hz))

/-- **Diffeomorphism converse**: if `D` is open, `f ∈ C²(D)`, `℘` is `C²` and positive at each
`f z`, `wpJacobian ℘ f z ≠ 0` on `D`, and `wpHopfDiff ℘ f` is holomorphic on `D`, then
`IsWpHarmonicOn ℘ f D`. -/
theorem isWpHarmonicOn_of_differentiableOn_wpHopfDiff {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (h℘ : ∀ z ∈ D, ContDiffAt ℝ 2 ℘ (f z) ∧ 0 < ℘ (f z))
    (hjac : ∀ z ∈ D, wpJacobian ℘ f z ≠ 0)
    (hhopf : DifferentiableOn ℂ (wpHopfDiff ℘ f) D) :
    IsWpHarmonicOn ℘ f D := by
  refine ⟨hD, hf, fun z hz ↦ ⟨(h℘ z hz).1.of_le (by simp), (h℘ z hz).2⟩, fun z hz ↦ ?_⟩
  have hf2 : ContDiffAt ℝ 2 f z := hf.contDiffAt (hD.mem_nhds hz)
  have hbar_hopf : planarWirtingerDerivBar (wpHopfDiff ℘ f) z = 0 :=
    planarWirtingerDerivBar_of_differentiableAt (hhopf.differentiableAt (hD.mem_nhds hz))
  have hfac := planarWirtingerDerivBar_wpHopfDiff hf2 (h℘ z hz).1 (h℘ z hz).2
  rw [hbar_hopf] at hfac
  set E := planarWirtingerDeriv (planarWirtingerDerivBar f) z +
    (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
      planarWirtingerDeriv f z * planarWirtingerDerivBar f z
  have hp_ne : ((℘ (f z) : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (ofReal_ne_zero.mpr (h℘ z hz).2.ne')
  have hsum : E * star (planarWirtingerDerivBar f z) + planarWirtingerDeriv f z * star E = 0 :=
    (mul_eq_zero.mp hfac.symm).resolve_left hp_ne
  have hnorm_eq : ‖E‖ * ‖planarWirtingerDerivBar f z‖ = ‖E‖ * ‖planarWirtingerDeriv f z‖ := by
    have h1 : E * star (planarWirtingerDerivBar f z) = -(planarWirtingerDeriv f z * star E) :=
      eq_neg_of_add_eq_zero_left hsum
    have h2 := congrArg norm h1
    simpa only [norm_neg, norm_mul, norm_star, mul_comm ‖planarWirtingerDeriv f z‖ ‖E‖] using h2
  have hdiff_norm : ‖planarWirtingerDeriv f z‖ ≠ ‖planarWirtingerDerivBar f z‖ := by
    intro heq
    apply hjac z hz
    rw [wpJacobian_apply, complexJacobian_apply, heq, sub_self, mul_zero]
  by_contra hE
  exact hdiff_norm (mul_left_cancel₀ (norm_ne_zero_iff.mpr hE) hnorm_eq).symm

/-- Real Jacobian determinant `(fderiv ℝ f z).det` equals `complexJacobian f z`. -/
private lemma det_fderiv_eq_complexJacobian (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  have hdet := LinearMap.det_complex (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ)
  change (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ).det = _
  rw [hdet, complexJacobian_apply, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDerivBar_eq_fderiv, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [ContinuousLinearMap.coe_coe, mul_re, mul_im, sub_re, sub_im, add_re, add_im,
    I_re, I_im, inv_re, inv_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
  ring

/-- **Diffeomorphism converse on `f '' D`**: when `wpJacobian ℘ f z ≠ 0` on open `D`, `f` is a
local diffeomorphism by the inverse function theorem, so `ContDiffOn ℝ 2 ℘ (f '' D)` already
implies `ContDiffAt ℝ 2 ℘ (f z)` for all `z ∈ D`, and holomorphicity of `wpHopfDiff ℘ f` yields
`IsWpHarmonicOn ℘ f D`. -/
theorem isWpHarmonicOn_of_differentiableOn_wpHopfDiff_of_contDiffOn_image
    {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D)
    (h℘ : ContDiffOn ℝ 2 ℘ (f '' D)) (h℘_pos : ∀ z ∈ D, 0 < ℘ (f z))
    (hjac : ∀ z ∈ D, wpJacobian ℘ f z ≠ 0)
    (hhopf : DifferentiableOn ℂ (wpHopfDiff ℘ f) D) :
    IsWpHarmonicOn ℘ f D := by
  refine isWpHarmonicOn_of_differentiableOn_wpHopfDiff hD hf (fun z hz ↦ ⟨?_, h℘_pos z hz⟩)
    hjac hhopf
  have hf1 : ContDiffAt ℝ 1 f z := (hf.contDiffAt (hD.mem_nhds hz)).of_le (by simp)
  have hstrict := hf1.hasStrictFDerivAt_fderiv one_ne_zero
  have hdet : (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ).det ≠ 0 := by
    change (fderiv ℝ f z).det ≠ 0
    rw [det_fderiv_eq_complexJacobian]
    intro hJ
    exact hjac z hz (by rw [wpJacobian_apply, hJ, mul_zero])
  let e : ℂ ≃L[ℝ] ℂ := ((fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ).equivOfDetNeZero hdet).toContinuousLinearEquiv
  have he_coe : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ f z := by
    ext v
    change ((fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ).equivOfDetNeZero hdet) v = fderiv ℝ f z v
    exact LinearEquiv.ofIsUnitDet_apply _ v
  have hmap : Filter.map f (𝓝 z) = 𝓝 (f z) :=
    (he_coe ▸ hstrict : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) z).map_nhds_eq_of_equiv
  have himg_nhds : f '' D ∈ 𝓝 (f z) := hmap ▸ Filter.image_mem_map (hD.mem_nhds hz)
  exact (h℘ (f z) (mem_image_of_mem f hz)).contDiffAt himg_nhds

/-- **Rank-1 counterexample to the Hopf converse**: for `f(z) = z.re` and `℘(w) = Real.exp w.im`
on `Set.univ`, `wpHopfDiff ℘ f` is identically `1 / 4` (hence holomorphic), `wpJacobian ℘ f`
vanishes everywhere, yet `f` is NOT `wp`-harmonic on `Set.univ`. -/
theorem rankOneCounterexample_wpHopfDiff :
    let f : ℂ → ℂ := fun z ↦ (z.re : ℂ)
    let ℘ : ℂ → ℝ := fun w ↦ Real.exp w.im
    DifferentiableOn ℂ (wpHopfDiff ℘ f) Set.univ ∧
      (∀ z : ℂ, wpHopfDiff ℘ f z = (1 / 4 : ℂ)) ∧
      (∀ z : ℂ, wpJacobian ℘ f z = 0) ∧
      ¬ IsWpHarmonicOn ℘ f Set.univ := by
  intro f ℘
  have hf_fderiv (z : ℂ) : fderiv ℝ f z = ofRealCLM.comp reCLM :=
    (ofRealCLM.comp reCLM).hasFDerivAt.fderiv
  have hfz (z : ℂ) : planarWirtingerDeriv f z = (1 / 2 : ℂ) := by
    rw [planarWirtingerDeriv_eq_fderiv, hf_fderiv]
    simp
  have hfzb (z : ℂ) : planarWirtingerDerivBar f z = (1 / 2 : ℂ) := by
    rw [planarWirtingerDerivBar_eq_fderiv, hf_fderiv]
    simp
  have hhopf (z : ℂ) : wpHopfDiff ℘ f z = (1 / 4 : ℂ) := by
    rw [wpHopfDiff_apply, hfz, hfzb]
    simp [f, ℘]
    norm_num
  refine ⟨(differentiableOn_const (1 / 4 : ℂ)).congr (fun z _ ↦ hhopf z), hhopf,
    fun z ↦ ?_, fun h ↦ ?_⟩
  · rw [wpJacobian_apply, complexJacobian_apply, hfz, hfzb, sub_self, mul_zero]
  · have hpde := h.2.2.2 0 (mem_univ 0)
    have hbar0 : planarWirtingerDerivBar f = fun _ ↦ (1 / 2 : ℂ) := funext hfzb
    have h℘_fderiv : fderiv ℝ (fun w ↦ (℘ w : ℂ)) 0 =
        ofRealCLM.comp imCLM := by
      have him : HasFDerivAt (fun w : ℂ ↦ Real.exp w.im)
          ((Real.exp (0 : ℂ).im) • imCLM) 0 :=
        (Real.hasDerivAt_exp (0 : ℂ).im).comp_hasFDerivAt 0 imCLM.hasFDerivAt
      have hc := ofRealCLM.hasFDerivAt.comp 0 him
      have hfun : (fun w ↦ (℘ w : ℂ)) = ofRealCLM ∘ fun w ↦ Real.exp w.im := rfl
      rw [hfun, hc.fderiv]
      ext v
      simp
    have h℘_wirt : planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) 0 = -(Complex.I / 2) := by
      rw [planarWirtingerDeriv_eq_fderiv, h℘_fderiv]
      simp
      ring
    rw [hbar0, planarWirtingerDeriv_const, hfz, zero_add] at hpde
    dsimp only at hpde
    simp only [f, zero_re, ofReal_zero] at hpde
    rw [h℘_wirt] at hpde
    simp only [℘, zero_im, Real.exp_zero, ofReal_one, div_one] at hpde
    have him := congrArg Complex.im hpde
    norm_num at him

/-- **Conformal precomposition invariance**: if `f` is `wp`-harmonic on `D`, `D'` is open, and
`a : ℂ → ℂ` is holomorphic on `D'` with `MapsTo a D' D`, then `f ∘ a` is `wp`-harmonic on `D'`. -/
theorem IsWpHarmonicOn.comp_holomorphic {℘ : ℂ → ℝ} {f a : ℂ → ℂ} {D D' : Set ℂ}
    (hf : IsWpHarmonicOn ℘ f D) (hD' : IsOpen D') (ha : DifferentiableOn ℂ a D')
    (hmap : MapsTo a D' D) :
    IsWpHarmonicOn ℘ (f ∘ a) D' := by
  have ha_cd : ContDiffOn ℝ 2 a D' :=
    (((ha.analyticOnNhd hD').contDiffOn hD'.uniqueDiffOn).restrict_scalars ℝ).of_le le_top
  refine ⟨hD', hf.contDiffOn.comp ha_cd hmap, fun z hz ↦ hf.2.2.1 (a z) (hmap hz), fun z hz ↦ ?_⟩
  have hfz_diff : DifferentiableAt ℝ f (a z) :=
    (hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds (hmap hz))).differentiableAt (by norm_num)
  have ha_diff : DifferentiableAt ℂ a z := ha.differentiableAt (hD'.mem_nhds hz)
  have hdz : planarWirtingerDeriv (f ∘ a) z = planarWirtingerDeriv f (a z) * deriv a z := by
    rw [planarWirtingerDeriv_comp hfz_diff (ha_diff.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt ha_diff,
      planarWirtingerDerivBar_of_differentiableAt ha_diff]
    simp
  have hdzb_ev : planarWirtingerDerivBar (f ∘ a) =ᶠ[𝓝 z]
      fun w ↦ planarWirtingerDerivBar f (a w) * star (deriv a w) := by
    filter_upwards [hD'.mem_nhds hz] with w hw
    have hfw : DifferentiableAt ℝ f (a w) :=
      (hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds (hmap hw))).differentiableAt (by norm_num)
    have haw : DifferentiableAt ℂ a w := ha.differentiableAt (hD'.mem_nhds hw)
    rw [planarWirtingerDerivBar_comp hfw (haw.restrictScalars ℝ),
      planarWirtingerDerivBar_of_differentiableAt haw,
      planarWirtingerDeriv_of_differentiableAt haw]
    simp [RCLike.star_def]
  have hdzb : planarWirtingerDerivBar (f ∘ a) z =
      planarWirtingerDerivBar f (a z) * star (deriv a z) := hdzb_ev.self_of_nhds
  have hf_bar_cd : ContDiffAt ℝ 1 (planarWirtingerDerivBar f) (a z) := by
    have hf2 := hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds (hmap hz))
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (a z) := hf2.fderiv_right (m := 1) (by norm_num)
    have heq : planarWirtingerDerivBar f =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + Complex.I * fderiv ℝ f w Complex.I) :=
      funext (planarWirtingerDerivBar_eq_fderiv f)
    rw [heq]
    exact contDiffAt_const.mul
      (((ContinuousLinearMap.apply ℝ ℂ 1).contDiff.contDiffAt.comp (a z) hfd).add
        (contDiffAt_const.mul
          ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.contDiffAt.comp (a z) hfd)))
  have hda_ana : AnalyticAt ℂ (deriv a) z := (ha.analyticOnNhd hD' z hz).deriv
  have hda_diff : DifferentiableAt ℂ (deriv a) z := hda_ana.differentiableAt
  have hstar_da_diff : DifferentiableAt ℝ (fun w ↦ star (deriv a w)) z :=
    conjCLE.differentiableAt.comp z (hda_diff.restrictScalars ℝ)
  have hstar_da_dz : planarWirtingerDeriv (fun w ↦ star (deriv a w)) z = 0 := by
    rw [planarWirtingerDeriv_star_comp (hda_diff.restrictScalars ℝ),
      planarWirtingerDerivBar_of_differentiableAt hda_diff, star_zero]
  have hfb_a_dz : planarWirtingerDeriv (fun w ↦ planarWirtingerDerivBar f (a w)) z =
      planarWirtingerDeriv (planarWirtingerDerivBar f) (a z) * deriv a z := by
    have hcomp := planarWirtingerDeriv_comp (hf_bar_cd.differentiableAt one_ne_zero)
      (ha_diff.restrictScalars ℝ)
    rw [planarWirtingerDeriv_of_differentiableAt ha_diff,
      planarWirtingerDerivBar_of_differentiableAt ha_diff] at hcomp
    simpa [Function.comp_def] using hcomp
  have hcomp_diff : DifferentiableAt ℝ (fun w ↦ planarWirtingerDerivBar f (a w)) z :=
    (hf_bar_cd.differentiableAt one_ne_zero).comp z (ha_diff.restrictScalars ℝ)
  have hzzb : planarWirtingerDeriv (planarWirtingerDerivBar (f ∘ a)) z =
      (deriv a z * star (deriv a z)) * planarWirtingerDeriv (planarWirtingerDerivBar f) (a z) := by
    rw [hdzb_ev.planarWirtingerDeriv,
      planarWirtingerDeriv_mul hcomp_diff hstar_da_diff,
      hfb_a_dz, hstar_da_dz, mul_zero, add_zero]
    ring
  rw [hzzb, hdz, hdzb]
  have hpde := congrArg (fun c : ℂ ↦ (deriv a z * star (deriv a z)) * c) (hf.2.2.2 (a z) (hmap hz))
  rw [mul_zero] at hpde
  simpa only [Function.comp_apply, mul_add, mul_assoc] using
    (by
      rw [← hpde]
      ring)

private lemma wpHarmonic_real_bridge {℘ : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (h℘ : DifferentiableAt ℝ ℘ (f z)) (hp_pos : 0 < ℘ (f z)) :
    let u : ℂ → ℝ := fun w ↦ (f w).re
    let v : ℂ → ℝ := fun w ↦ (f w).im
    (4 * (℘ (f z) : ℂ)) * (planarWirtingerDeriv (planarWirtingerDerivBar f) z +
        (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
          planarWirtingerDeriv f z * planarWirtingerDerivBar f z) =
      ((℘ (f z) * Δ u z +
          fderiv ℝ ℘ (f z) 1 * (‖∇ u z‖ ^ 2 - ‖∇ v z‖ ^ 2) +
          2 * fderiv ℝ ℘ (f z) Complex.I * inner ℝ (∇ u z) (∇ v z) : ℝ) : ℂ) +
        ((℘ (f z) * Δ v z +
            2 * fderiv ℝ ℘ (f z) 1 * inner ℝ (∇ u z) (∇ v z) -
            fderiv ℝ ℘ (f z) Complex.I * (‖∇ u z‖ ^ 2 - ‖∇ v z‖ ^ 2) : ℝ) : ℂ) * Complex.I := by
  intro u v
  have hf1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hlapf : 4 * planarWirtingerDeriv (planarWirtingerDerivBar f) z =
      ((Δ u z : ℝ) : ℂ) + ((Δ v z : ℝ) : ℂ) * Complex.I := by
    rw [four_mul_planarWirtingerDeriv_planarWirtingerDerivBar hf]
    have hre : (Δ f z).re = Δ u z := (ContDiffAt.laplacian_CLM_comp_left (l := reCLM) hf).symm
    have him : (Δ f z).im = Δ v z := (ContDiffAt.laplacian_CLM_comp_left (l := imCLM) hf).symm
    rw [← hre, ← him, Complex.re_add_im]
  have h℘_w : 2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) =
      ((fderiv ℝ ℘ (f z) 1 : ℝ) : ℂ) - Complex.I * ((fderiv ℝ ℘ (f z) Complex.I : ℝ) : ℂ) := by
    have hfun : (fun w ↦ (℘ w : ℂ)) = ofRealCLM ∘ ℘ := rfl
    rw [planarWirtingerDeriv_eq_fderiv, hfun,
      (ofRealCLM.hasFDerivAt.comp (f z) h℘.hasFDerivAt).fderiv]
    simp
  have hux : (fderiv ℝ f z 1).re = fderiv ℝ u z 1 := by
    have h := (reCLM.hasFDerivAt.comp z hf1.hasFDerivAt).fderiv
    simpa [u, Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) h.symm
  have hvy : (fderiv ℝ f z Complex.I).im = fderiv ℝ v z Complex.I := by
    have h := (imCLM.hasFDerivAt.comp z hf1.hasFDerivAt).fderiv
    simpa [v, Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) h.symm
  have huy : (fderiv ℝ f z Complex.I).re = fderiv ℝ u z Complex.I := by
    have h := (reCLM.hasFDerivAt.comp z hf1.hasFDerivAt).fderiv
    simpa [u, Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) h.symm
  have hvx : (fderiv ℝ f z 1).im = fderiv ℝ v z 1 := by
    have h := (imCLM.hasFDerivAt.comp z hf1.hasFDerivAt).fderiv
    simpa [v, Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) h.symm
  have hgrad_u : ‖∇ u z‖ ^ 2 = fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z Complex.I ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      ← Complex.orthonormalBasisOneI.sum_inner_mul_inner (∇ u z) (∇ u z)]
    simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero,
      Matrix.cons_val_one, inner_gradient_left, inner_gradient_right, conj_trivial]
    ring
  have hgrad_v : ‖∇ v z‖ ^ 2 = fderiv ℝ v z 1 ^ 2 + fderiv ℝ v z Complex.I ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      ← Complex.orthonormalBasisOneI.sum_inner_mul_inner (∇ v z) (∇ v z)]
    simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero,
      Matrix.cons_val_one, inner_gradient_left, inner_gradient_right, conj_trivial]
    ring
  have hgrad_uv : inner ℝ (∇ u z) (∇ v z) =
      fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I := by
    rw [← Complex.orthonormalBasisOneI.sum_inner_mul_inner (∇ u z) (∇ v z), Fin.sum_univ_two]
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_gradient_left, inner_gradient_right, conj_trivial]
  have h4ff : 4 * planarWirtingerDeriv f z * planarWirtingerDerivBar f z =
      ((‖∇ u z‖ ^ 2 - ‖∇ v z‖ ^ 2 : ℝ) : ℂ) +
        2 * Complex.I * ((inner ℝ (∇ u z) (∇ v z) : ℝ) : ℂ) := by
    have hmul : 4 * planarWirtingerDeriv f z * planarWirtingerDerivBar f z =
        (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) *
          (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) := by
      rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
      ring
    rw [hmul, ← Complex.re_add_im (fderiv ℝ f z 1), ← Complex.re_add_im (fderiv ℝ f z Complex.I),
      hux, huy, hvx, hvy]
    apply Complex.ext
    · rw [hgrad_u, hgrad_v]
      simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, re_ofNat, im_ofNat]
      ring
    · rw [hgrad_uv]
      simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, re_ofNat, im_ofNat]
      ring
  have hp_ne : (℘ (f z) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp_pos.ne'
  have hstep : (4 * (℘ (f z) : ℂ)) * (planarWirtingerDeriv (planarWirtingerDerivBar f) z +
      (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
        planarWirtingerDeriv f z * planarWirtingerDerivBar f z) =
      (℘ (f z) : ℂ) * (((Δ u z : ℝ) : ℂ) + ((Δ v z : ℝ) : ℂ) * Complex.I) +
        (((fderiv ℝ ℘ (f z) 1 : ℝ) : ℂ) - Complex.I * ((fderiv ℝ ℘ (f z) Complex.I : ℝ) : ℂ)) *
          (((‖∇ u z‖ ^ 2 - ‖∇ v z‖ ^ 2 : ℝ) : ℂ) +
            2 * Complex.I * ((inner ℝ (∇ u z) (∇ v z) : ℝ) : ℂ)) := by
    rw [← hlapf, ← h℘_w, ← h4ff]
    field_simp [hp_ne]
  rw [hstep]
  apply Complex.ext
  · simp [add_re, mul_re, sub_re, add_im, mul_im, sub_im]
    ring
  · simp [add_re, mul_re, sub_re, add_im, mul_im, sub_im]
    ring

/-- **Equivalence with the real PDE system (`\eqref{hhe}`–`\eqref{gge}`)**: writing `f = u + i v`
with real components `u = fun z ↦ (f z).re` and `v = fun z ↦ (f z).im`, `IsWpHarmonicOn ℘ f D`
holds iff `D` is open, `u, v ∈ C²(D)`, `℘` is `C¹` and positive at `f z`, and
`℘(f) Δu + ℘_u(f)(|∇u|² - |∇v|²) + 2 ℘_v(f) ⟪∇u, ∇v⟫ = 0` and
`℘(f) Δv + 2 ℘_u(f) ⟪∇u, ∇v⟫ - ℘_v(f)(|∇u|² - |∇v|²) = 0` on `D`. -/
theorem isWpHarmonicOn_iff_realSystem {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ} :
    IsWpHarmonicOn ℘ f D ↔
      let u : ℂ → ℝ := fun z ↦ (f z).re
      let v : ℂ → ℝ := fun z ↦ (f z).im
      IsOpen D ∧ ContDiffOn ℝ 2 u D ∧ ContDiffOn ℝ 2 v D ∧
        (∀ z ∈ D, ContDiffAt ℝ 1 ℘ (f z) ∧ 0 < ℘ (f z)) ∧
        ∀ z ∈ D,
          (℘ (f z) * Δ u z +
            fderiv ℝ ℘ (f z) 1 * (‖∇ u z‖ ^ 2 - ‖∇ v z‖ ^ 2) +
            2 * fderiv ℝ ℘ (f z) Complex.I * inner ℝ (∇ u z) (∇ v z) = 0) ∧
          (℘ (f z) * Δ v z +
            2 * fderiv ℝ ℘ (f z) 1 * inner ℝ (∇ u z) (∇ v z) -
            fderiv ℝ ℘ (f z) Complex.I * (‖∇ u z‖ ^ 2 - ‖∇ v z‖ ^ 2) = 0) := by
  dsimp only
  set u : ℂ → ℝ := fun z ↦ (f z).re
  set v : ℂ → ℝ := fun z ↦ (f z).im
  have hcd_iff (hD : IsOpen D) :
      ContDiffOn ℝ 2 f D ↔ ContDiffOn ℝ 2 u D ∧ ContDiffOn ℝ 2 v D := by
    constructor
    · intro hf
      exact ⟨reCLM.contDiff.contDiffOn.comp hf (mapsTo_univ _ _),
        imCLM.contDiff.contDiffOn.comp hf (mapsTo_univ _ _)⟩
    · rintro ⟨hu, hv⟩
      have heq : f = fun z ↦ (u z : ℂ) + (v z : ℂ) * Complex.I := by
        funext z; exact (Complex.re_add_im (f z)).symm
      rw [heq]
      exact (ofRealCLM.contDiff.contDiffOn.comp hu (mapsTo_univ _ _)).add
        ((ofRealCLM.contDiff.contDiffOn.comp hv (mapsTo_univ _ _)).mul contDiffOn_const)
  rw [isWpHarmonicOn_iff]
  constructor
  · rintro ⟨hD, hf, h℘, hpde⟩
    obtain ⟨hu, hv⟩ := (hcd_iff hD).mp hf
    refine ⟨hD, hu, hv, h℘, fun z hz ↦ ?_⟩
    have hbr := wpHarmonic_real_bridge (hf.contDiffAt (hD.mem_nhds hz))
      ((h℘ z hz).1.differentiableAt one_ne_zero) (h℘ z hz).2
    rw [hpde z hz, mul_zero] at hbr
    dsimp only at hbr
    constructor
    · have hr := (congrArg Complex.re hbr).symm
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero] at hr
      exact hr
    · have hi := (congrArg Complex.im hbr).symm
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        add_zero, zero_add] at hi
      exact hi
  · rintro ⟨hD, hu, hv, h℘, hpde⟩
    have hf : ContDiffOn ℝ 2 f D := (hcd_iff hD).mpr ⟨hu, hv⟩
    refine ⟨hD, hf, h℘, fun z hz ↦ ?_⟩
    have hbr := wpHarmonic_real_bridge (hf.contDiffAt (hD.mem_nhds hz))
      ((h℘ z hz).1.differentiableAt one_ne_zero) (h℘ z hz).2
    dsimp only at hbr
    obtain ⟨hp1, hp2⟩ := hpde z hz
    have hp1' : ℘ (f z) * Δ (fun w ↦ (f w).re) z +
        fderiv ℝ ℘ (f z) 1 * (‖∇ (fun w ↦ (f w).re) z‖ ^ 2 - ‖∇ (fun w ↦ (f w).im) z‖ ^ 2) +
        2 * fderiv ℝ ℘ (f z) Complex.I *
          inner ℝ (∇ (fun w ↦ (f w).re) z) (∇ (fun w ↦ (f w).im) z) = 0 := hp1
    have hp2' : ℘ (f z) * Δ (fun w ↦ (f w).im) z +
        2 * fderiv ℝ ℘ (f z) 1 *
          inner ℝ (∇ (fun w ↦ (f w).re) z) (∇ (fun w ↦ (f w).im) z) -
        fderiv ℝ ℘ (f z) Complex.I *
          (‖∇ (fun w ↦ (f w).re) z‖ ^ 2 - ‖∇ (fun w ↦ (f w).im) z‖ ^ 2) = 0 := hp2
    have hcomb : (4 * (℘ (f z) : ℂ)) * (planarWirtingerDeriv (planarWirtingerDerivBar f) z +
        (2 * planarWirtingerDeriv (fun w ↦ (℘ w : ℂ)) (f z) / (℘ (f z) : ℂ)) *
          planarWirtingerDeriv f z * planarWirtingerDerivBar f z) = 0 := by
      rw [hbr, hp1', hp2']
      simp
    have hp_ne : (℘ (f z) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (h℘ z hz).2.ne'
    exact (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero (by norm_num) hp_ne)

end WpHarmonicMappings

end Complex

