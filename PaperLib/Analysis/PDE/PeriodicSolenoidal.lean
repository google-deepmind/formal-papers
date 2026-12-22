module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Periodic Solenoidal Vector Fields, Vorticity–Enstrophy Identities, and Convective Skew-Symmetry

This module develops solenoidal (`div u = 0`) vector-field calculus on `periodicBox d L`:
trace-to-coordinate-partial divergence formula (`pointwiseDiv_eq_sum_coordPartial`), planar scalar
vorticity (`planarVorticity`) and three-dimensional vorticity curl (`vorticity3D`), exact 2D and 3D
solenoidal enstrophy–vorticity identities (`periodicSobolevEnergy_one_two_eq`,
`periodicSobolevEnergy_one_three_eq`), convective skew-symmetry and diagonal orthogonality
(`setIntegral_inner_convective_add_periodicBox_eq_zero`,
`setIntegral_inner_convective_periodicBox_eq_zero`), and pressure-gradient orthogonality
(`setIntegral_inner_gradient_periodicBox_eq_zero`).

## Main declarations

* `PeriodicBox.pointwiseDiv_eq_sum_coordPartial`
* `PeriodicBox.planarVorticity`, `PeriodicBox.vorticity3D`
* `PeriodicBox.periodicSobolevEnergy_one_two_eq`,
  `PeriodicBox.periodicSobolevEnergy_one_three_eq`
* `PeriodicBox.setIntegral_inner_convective_add_periodicBox_eq_zero`,
  `PeriodicBox.setIntegral_inner_convective_periodicBox_eq_zero`
* `PeriodicBox.setIntegral_inner_gradient_periodicBox_eq_zero`

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

section SolenoidalIdentities

namespace PeriodicBox

/-- Pointwise divergence equals the sum of diagonal coordinate partial derivatives:
`pointwiseDiv u x = ∑ j, coordPartial j (fun y ↦ u y j) x`. -/
theorem pointwiseDiv_eq_sum_coordPartial {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    TauCeti.PDE.pointwiseDiv u x = ∑ j : Fin d, coordPartial j (fun y ↦ u y j) x := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner (fderiv ℝ u x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)) (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : (EuclideanSpace.basisFun (Fin d) ℝ j : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply (Fin d) ℝ j
  rw [hb]
  change ⟪EuclideanSpace.single j 1, fderiv ℝ u x (EuclideanSpace.single j 1)⟫_ℝ = _
  rw [PiLp.inner_apply]
  have hsingle : ∀ i : Fin d, inner ℝ ((EuclideanSpace.single j (1 : ℝ)) i)
      ((fderiv ℝ u x (EuclideanSpace.single j 1)) i) =
      if i = j then coordPartial j (fun y ↦ u y j) x else 0 := fun i ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, RCLike.inner_apply,
        conj_trivial, mul_one, ↓reduceIte]
      exact (coordPartial_euclidean_apply hu i i : _)
    · simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_of_ne hij,
        RCLike.inner_apply, conj_trivial, mul_zero, hij, ↓reduceIte]
  have hsum : ∑ i : Fin d, inner ℝ ((EuclideanSpace.single j (1 : ℝ)) i)
      ((fderiv ℝ u x (EuclideanSpace.single j 1)) i) =
      ∑ i : Fin d, (if i = j then coordPartial j (fun y ↦ u y j) x else 0) :=
    Finset.sum_congr rfl fun i _ ↦ hsingle i
  rw [hsum]
  simp

/-- Scalar 2D planar vorticity `ω = ∂₀ u₁ - ∂₁ u₀` for `u : ℝ² → ℝ²`. -/
def planarVorticity (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  coordPartial 0 (fun y ↦ u y 1) x - coordPartial 1 (fun y ↦ u y 0) x

theorem planarVorticity_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarVorticity u =
      fun x ↦ coordPartial 0 (fun y ↦ u y 1) x - coordPartial 1 (fun y ↦ u y 0) x := by
  rfl

@[simp, grind =]
theorem planarVorticity_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVorticity u x =
      coordPartial 0 (fun y ↦ u y 1) x - coordPartial 1 (fun y ↦ u y 0) x := by
  rfl

theorem IsSpatiallyPeriodic.planarVorticity {L : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : IsSpatiallyPeriodic L u) :
    IsSpatiallyPeriodic L (planarVorticity u) :=
  ((hu.comp (fun v ↦ v 1)).coordPartial 0).sub ((hu.comp (fun v ↦ v 0)).coordPartial 1)

end PeriodicBox

/-- Planar vorticity lowers `ContDiff` regularity order by `1`. -/
theorem ContDiff.planarVorticity {n m : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ n u)
    (hm : m + 1 ≤ n) :
    ContDiff ℝ m (PeriodicBox.planarVorticity u) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp hu).coordPartial hm 0).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp hu).coordPartial hm 1)

namespace PeriodicBox

/-- 3D curl / vorticity `ω = ∇ × u` for `u : ℝ³ → ℝ³`. -/
def vorticity3D (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    coordPartial 1 (fun y ↦ u y 2) x - coordPartial 2 (fun y ↦ u y 1) x,
    coordPartial 2 (fun y ↦ u y 0) x - coordPartial 0 (fun y ↦ u y 2) x,
    coordPartial 0 (fun y ↦ u y 1) x - coordPartial 1 (fun y ↦ u y 0) x]

theorem vorticity3D_apply_zero (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    vorticity3D u x 0 = coordPartial 1 (fun y ↦ u y 2) x - coordPartial 2 (fun y ↦ u y 1) x := by
  rfl

theorem vorticity3D_apply_one (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    vorticity3D u x 1 = coordPartial 2 (fun y ↦ u y 0) x - coordPartial 0 (fun y ↦ u y 2) x := by
  rfl

theorem vorticity3D_apply_two (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    vorticity3D u x 2 = coordPartial 0 (fun y ↦ u y 1) x - coordPartial 1 (fun y ↦ u y 0) x := by
  rfl

theorem IsSpatiallyPeriodic.vorticity3D {L : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : IsSpatiallyPeriodic L u) :
    IsSpatiallyPeriodic L (vorticity3D u) := fun x j ↦ by
  have hc2 : IsSpatiallyPeriodic L (fun y ↦ u y 2) := hu.comp (fun v ↦ v 2)
  have hc1 : IsSpatiallyPeriodic L (fun y ↦ u y 1) := hu.comp (fun v ↦ v 1)
  have hc0 : IsSpatiallyPeriodic L (fun y ↦ u y 0) := hu.comp (fun v ↦ v 0)
  have h12 := hc2.coordPartial (1 : Fin 3)
  have h21 := hc1.coordPartial (2 : Fin 3)
  have h20 := hc0.coordPartial (2 : Fin 3)
  have h02 := hc2.coordPartial (0 : Fin 3)
  have h01 := hc1.coordPartial (0 : Fin 3)
  have h10 := hc0.coordPartial (1 : Fin 3)
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change PeriodicBox.vorticity3D u (x + L • EuclideanSpace.single j 1) 0 =
        PeriodicBox.vorticity3D u x 0
    rw [vorticity3D_apply_zero, vorticity3D_apply_zero, h12 x j, h21 x j]
  · change PeriodicBox.vorticity3D u (x + L • EuclideanSpace.single j 1) 1 =
        PeriodicBox.vorticity3D u x 1
    rw [vorticity3D_apply_one, vorticity3D_apply_one, h20 x j, h02 x j]
  · change PeriodicBox.vorticity3D u (x + L • EuclideanSpace.single j 1) 2 =
        PeriodicBox.vorticity3D u x 2
    rw [vorticity3D_apply_two, vorticity3D_apply_two, h01 x j, h10 x j]

/-- 2D periodic solenoidal enstrophy identity:
`∫_{V_{2,L}} |∇ u|_{HS}^2 = ∫_{V_{2,L}} (planarVorticity u)^2` for `C²` `L`-periodic
divergence-free fields `u : ℝ² → ℝ²`. -/
theorem periodicSobolevEnergy_one_two_eq {L : ℝ} (hL : 0 < L)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_per : IsSpatiallyPeriodic L u) (hu_cd : ContDiff ℝ 2 u)
    (hu_div : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    periodicSobolevEnergy L 1 u = ∫ x in periodicBox 2 L, planarVorticity u x ^ 2 := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x 0
  let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x 1
  have hcd₀ : ContDiff ℝ 2 u₀ := by
    simpa [u₀, Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp hu_cd
  have hcd₁ : ContDiff ℝ 2 u₁ := by
    simpa [u₁, Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp hu_cd
  have hper₀ : IsSpatiallyPeriodic L u₀ := hu_per.comp (fun v ↦ v 0)
  have hper₁ : IsSpatiallyPeriodic L u₁ := hu_per.comp (fun v ↦ v 1)
  have hdiv : ∀ x, coordPartial 0 u₀ x + coordPartial 1 u₁ x = 0 := fun x ↦ by
    have := hu_div x
    rw [pointwiseDiv_eq_sum_coordPartial (hu_cd.differentiable (by norm_num) x),
      Fin.sum_univ_two] at this
    exact this
  have hcross : ∫ x in periodicBox 2 L, coordPartial 0 u₁ x * coordPartial 1 u₀ x =
      ∫ x in periodicBox 2 L, coordPartial 0 u₀ x * coordPartial 1 u₁ x := by
    have h1 := setIntegral_coordPartial_mul_periodicBox hL hper₁ (hper₀.coordPartial 1)
      (hcd₁.of_le one_le_two) (hcd₀.coordPartial (by norm_num) 1) 0
    have hcomm : ∀ x, coordPartial 0 (coordPartial 1 u₀) x =
        coordPartial 1 (coordPartial 0 u₀) x := fun x ↦ coordPartial_comm hcd₀ 0 1 x
    have h2 := setIntegral_coordPartial_mul_periodicBox hL (hper₀.coordPartial 0) hper₁
      (hcd₀.coordPartial (by norm_num) 0) (hcd₁.of_le one_le_two) 1
    have heq : ∫ x in periodicBox 2 L, u₁ x * coordPartial 0 (coordPartial 1 u₀) x =
        ∫ x in periodicBox 2 L, coordPartial 1 (coordPartial 0 u₀) x * u₁ x :=
      setIntegral_congr_fun (measurableSet_periodicBox 2 L) fun x _ ↦ by
        rw [hcomm x, mul_comm]
    linarith [h1, h2, heq]
  have hint_sq : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ 2 f → ∀ j : Fin 2,
      IntegrableOn (fun x ↦ coordPartial j f x ^ 2) (periodicBox 2 L) volume := fun f hf j ↦
    ((hf.coordPartial (m := 1) le_rfl j).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_periodicBox 2 L)
  have hint_prod : ∀ (a b : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      IntegrableOn (fun x ↦ a x * b x) (periodicBox 2 L) volume := fun a b ha hb ↦
    (ha.continuous.mul hb.continuous).continuousOn.integrableOn_compact (isCompact_periodicBox 2 L)
  have hH1 : periodicSobolevEnergy L 1 u =
      ∫ x in periodicBox 2 L,
        (coordPartial 0 u₀ x ^ 2 + coordPartial 1 u₀ x ^ 2 +
          coordPartial 0 u₁ x ^ 2 + coordPartial 1 u₁ x ^ 2) := by
    rw [periodicSobolevEnergy_def]
    refine setIntegral_congr_fun (measurableSet_periodicBox 2 L) fun x _ ↦ ?_
    rw [iteratedGradHSNormSq_one, Fin.sum_univ_two]
    have hd := hu_cd.differentiable (by norm_num) x
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [Real.norm_eq_abs, sq_abs, coordPartial_euclidean_apply hd]
    ring
  have hVor : ∫ x in periodicBox 2 L, planarVorticity u x ^ 2 =
      ∫ x in periodicBox 2 L,
        (coordPartial 0 u₁ x ^ 2 - 2 * (coordPartial 0 u₁ x * coordPartial 1 u₀ x) +
          coordPartial 1 u₀ x ^ 2) := by
    refine setIntegral_congr_fun (measurableSet_periodicBox 2 L) fun x _ ↦ ?_
    rw [planarVorticity_apply]; ring
  have hDivSq : ∫ x in periodicBox 2 L, (coordPartial 0 u₀ x + coordPartial 1 u₁ x) ^ 2 = 0 := by
    simp_rw [hdiv, zero_pow two_ne_zero, integral_zero]
  have hDivExp : ∫ x in periodicBox 2 L, (coordPartial 0 u₀ x + coordPartial 1 u₁ x) ^ 2 =
      ∫ x in periodicBox 2 L,
        (coordPartial 0 u₀ x ^ 2 + 2 * (coordPartial 0 u₀ x * coordPartial 1 u₁ x) +
          coordPartial 1 u₁ x ^ 2) := by
    refine setIntegral_congr_fun (measurableSet_periodicBox 2 L) fun x _ ↦ by ring
  rw [hH1, hVor]
  have hd00 := hint_sq u₀ hcd₀ 0
  have hd10 := hint_sq u₀ hcd₀ 1
  have hd01 := hint_sq u₁ hcd₁ 0
  have hd11 := hint_sq u₁ hcd₁ 1
  have hp1 := hint_prod (coordPartial 0 u₁) (coordPartial 1 u₀)
    (hcd₁.coordPartial (by norm_num) 0) (hcd₀.coordPartial (by norm_num) 1)
  have hp2 := hint_prod (coordPartial 0 u₀) (coordPartial 1 u₁)
    (hcd₀.coordPartial (by norm_num) 0) (hcd₁.coordPartial (by norm_num) 1)
  have hE1 : ∫ x in periodicBox 2 L,
      (coordPartial 0 u₀ x ^ 2 + coordPartial 1 u₀ x ^ 2 +
        coordPartial 0 u₁ x ^ 2 + coordPartial 1 u₁ x ^ 2) =
      (∫ x in periodicBox 2 L, coordPartial 0 u₀ x ^ 2) +
        (∫ x in periodicBox 2 L, coordPartial 1 u₀ x ^ 2) +
        (∫ x in periodicBox 2 L, coordPartial 0 u₁ x ^ 2) +
        (∫ x in periodicBox 2 L, coordPartial 1 u₁ x ^ 2) := by
    have ha : IntegrableOn (fun x ↦ coordPartial 0 u₀ x ^ 2 + coordPartial 1 u₀ x ^ 2)
        (periodicBox 2 L) volume := hd00.add hd10
    have hb : IntegrableOn (fun x ↦ coordPartial 0 u₀ x ^ 2 + coordPartial 1 u₀ x ^ 2 +
        coordPartial 0 u₁ x ^ 2) (periodicBox 2 L) volume := ha.add hd01
    change ∫ x in periodicBox 2 L, ((coordPartial 0 u₀ x ^ 2 + coordPartial 1 u₀ x ^ 2 +
        coordPartial 0 u₁ x ^ 2) + coordPartial 1 u₁ x ^ 2) = _
    rw [integral_add hb hd11]
    change (∫ x in periodicBox 2 L, ((coordPartial 0 u₀ x ^ 2 + coordPartial 1 u₀ x ^ 2) +
        coordPartial 0 u₁ x ^ 2)) + _ = _
    rw [integral_add ha hd01, integral_add hd00 hd10]
  have hE2 : ∫ x in periodicBox 2 L,
      (coordPartial 0 u₁ x ^ 2 - 2 * (coordPartial 0 u₁ x * coordPartial 1 u₀ x) +
        coordPartial 1 u₀ x ^ 2) =
      (∫ x in periodicBox 2 L, coordPartial 0 u₁ x ^ 2) -
        2 * (∫ x in periodicBox 2 L, coordPartial 0 u₁ x * coordPartial 1 u₀ x) +
        (∫ x in periodicBox 2 L, coordPartial 1 u₀ x ^ 2) := by
    have ha : IntegrableOn (fun x ↦ coordPartial 0 u₁ x ^ 2 -
        2 * (coordPartial 0 u₁ x * coordPartial 1 u₀ x)) (periodicBox 2 L) volume :=
      hd01.sub (hp1.const_mul 2)
    change ∫ x in periodicBox 2 L, ((coordPartial 0 u₁ x ^ 2 -
        2 * (coordPartial 0 u₁ x * coordPartial 1 u₀ x)) + coordPartial 1 u₀ x ^ 2) = _
    rw [integral_add ha hd10]
    change (∫ x in periodicBox 2 L, (coordPartial 0 u₁ x ^ 2 -
        2 * (coordPartial 0 u₁ x * coordPartial 1 u₀ x))) + _ = _
    rw [integral_sub hd01 (hp1.const_mul 2), integral_const_mul]
  have hE3 : ∫ x in periodicBox 2 L,
      (coordPartial 0 u₀ x ^ 2 + 2 * (coordPartial 0 u₀ x * coordPartial 1 u₁ x) +
        coordPartial 1 u₁ x ^ 2) =
      (∫ x in periodicBox 2 L, coordPartial 0 u₀ x ^ 2) +
        2 * (∫ x in periodicBox 2 L, coordPartial 0 u₀ x * coordPartial 1 u₁ x) +
        (∫ x in periodicBox 2 L, coordPartial 1 u₁ x ^ 2) := by
    have ha : IntegrableOn (fun x ↦ coordPartial 0 u₀ x ^ 2 +
        2 * (coordPartial 0 u₀ x * coordPartial 1 u₁ x)) (periodicBox 2 L) volume :=
      hd00.add (hp2.const_mul 2)
    change ∫ x in periodicBox 2 L, ((coordPartial 0 u₀ x ^ 2 +
        2 * (coordPartial 0 u₀ x * coordPartial 1 u₁ x)) + coordPartial 1 u₁ x ^ 2) = _
    rw [integral_add ha hd11]
    change (∫ x in periodicBox 2 L, (coordPartial 0 u₀ x ^ 2 +
        2 * (coordPartial 0 u₀ x * coordPartial 1 u₁ x))) + _ = _
    rw [integral_add hd00 (hp2.const_mul 2), integral_const_mul]
  rw [hDivExp, hE3] at hDivSq
  linarith [hE1, hE2, hcross, hDivSq]

/-- 3D periodic solenoidal enstrophy identity:
`∫_{V_{3,L}} |∇ u|_{HS}^2 = ∫_{V_{3,L}} ‖vorticity3D u‖²` for `C²` `L`-periodic
divergence-free fields `u : ℝ³ → ℝ³`. -/
theorem periodicSobolevEnergy_one_three_eq {L : ℝ} (hL : 0 < L)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_per : IsSpatiallyPeriodic L u) (hu_cd : ContDiff ℝ 2 u)
    (hu_div : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    periodicSobolevEnergy L 1 u = ∫ x in periodicBox 3 L, ‖vorticity3D u x‖ ^ 2 := by
  let c : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i x ↦ u x i
  have hcd : ∀ i : Fin 3, ContDiff ℝ 2 (c i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (f := u) hu_cd
  have hper : ∀ i : Fin 3, IsSpatiallyPeriodic L (c i) := fun i ↦ hu_per.comp (fun v ↦ v i)
  have hdiv : ∀ x, coordPartial 0 (c 0) x + coordPartial 1 (c 1) x + coordPartial 2 (c 2) x = 0 :=
    fun x ↦ by
      have := hu_div x
      rw [pointwiseDiv_eq_sum_coordPartial (hu_cd.differentiable (by norm_num) x),
        Fin.sum_univ_three] at this
      linarith
  have hcross : ∀ i j : Fin 3,
      ∫ x in periodicBox 3 L, coordPartial i (c j) x * coordPartial j (c i) x =
      ∫ x in periodicBox 3 L, coordPartial i (c i) x * coordPartial j (c j) x := fun i j ↦ by
    have h1 := setIntegral_coordPartial_mul_periodicBox hL (hper j) ((hper i).coordPartial j)
      ((hcd j).of_le one_le_two) ((hcd i).coordPartial (by norm_num) j) i
    have hcomm : ∀ x, coordPartial i (coordPartial j (c i)) x =
        coordPartial j (coordPartial i (c i)) x := fun x ↦ coordPartial_comm (hcd i) i j x
    have h2 := setIntegral_coordPartial_mul_periodicBox hL ((hper i).coordPartial i) (hper j)
      ((hcd i).coordPartial (by norm_num) i) ((hcd j).of_le one_le_two) j
    have heq : ∫ x in periodicBox 3 L, c j x * coordPartial i (coordPartial j (c i)) x =
        ∫ x in periodicBox 3 L, coordPartial j (coordPartial i (c i)) x * c j x :=
      setIntegral_congr_fun (measurableSet_periodicBox 3 L) fun x _ ↦ by
        rw [hcomm x, mul_comm]
    linarith [h1, h2, heq]
  have hint_sq : ∀ (i j : Fin 3),
      IntegrableOn (fun x ↦ coordPartial i (c j) x ^ 2) (periodicBox 3 L) volume := fun i j ↦
    (((hcd j).coordPartial (m := 1) le_rfl i).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_periodicBox 3 L)
  have hint_prod : ∀ (i j k l : Fin 3),
      IntegrableOn (fun x ↦ coordPartial i (c j) x * coordPartial k (c l) x)
        (periodicBox 3 L) volume := fun i j k l ↦
    ((((hcd j).coordPartial (m := 1) le_rfl i).continuous).mul
      (((hcd l).coordPartial (m := 1) le_rfl k).continuous)).continuousOn.integrableOn_compact
      (isCompact_periodicBox 3 L)
  have hH1 : periodicSobolevEnergy L 1 u =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in periodicBox 3 L, coordPartial i (c j) x ^ 2 := by
    rw [periodicSobolevEnergy_def]
    have hpt : ∀ x, iteratedGradHSNormSq 1 u x =
        ∑ i : Fin 3, ∑ j : Fin 3, coordPartial i (c j) x ^ 2 := fun x ↦ by
      rw [iteratedGradHSNormSq_one]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd := hu_cd.differentiable (by norm_num) x
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, coordPartial_euclidean_apply hd]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_sq i j]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum Finset.univ fun j _ ↦ hint_sq i j
  have hVor : ∫ x in periodicBox 3 L, ‖vorticity3D u x‖ ^ 2 =
      ∫ x in periodicBox 3 L,
        ((coordPartial 1 (c 2) x - coordPartial 2 (c 1) x) ^ 2 +
          (coordPartial 2 (c 0) x - coordPartial 0 (c 2) x) ^ 2 +
          (coordPartial 0 (c 1) x - coordPartial 1 (c 0) x) ^ 2) := by
    refine setIntegral_congr_fun (measurableSet_periodicBox 3 L) fun x _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [vorticity3D_apply_zero, vorticity3D_apply_one, vorticity3D_apply_two]
  have hDivSq : ∫ x in periodicBox 3 L,
      (coordPartial 0 (c 0) x + coordPartial 1 (c 1) x + coordPartial 2 (c 2) x) ^ 2 = 0 := by
    simp_rw [hdiv, zero_pow two_ne_zero, integral_zero]
  have hsub_sq : ∀ (i₁ j₁ i₂ j₂ : Fin 3),
      ∫ x in periodicBox 3 L, (coordPartial i₁ (c j₁) x - coordPartial i₂ (c j₂) x) ^ 2 =
        (∫ x in periodicBox 3 L, coordPartial i₁ (c j₁) x ^ 2) -
          2 * (∫ x in periodicBox 3 L, coordPartial i₁ (c j₁) x * coordPartial i₂ (c j₂) x) +
          (∫ x in periodicBox 3 L, coordPartial i₂ (c j₂) x ^ 2) := fun i₁ j₁ i₂ j₂ ↦ by
    have heq : (fun x ↦ (coordPartial i₁ (c j₁) x - coordPartial i₂ (c j₂) x) ^ 2) =
        fun x ↦ coordPartial i₁ (c j₁) x ^ 2 -
          2 * (coordPartial i₁ (c j₁) x * coordPartial i₂ (c j₂) x) +
          coordPartial i₂ (c j₂) x ^ 2 := funext fun x ↦ by ring
    have h1 : IntegrableOn (fun x ↦ coordPartial i₁ (c j₁) x ^ 2 -
        2 * (coordPartial i₁ (c j₁) x * coordPartial i₂ (c j₂) x)) (periodicBox 3 L) volume :=
      (hint_sq i₁ j₁).sub ((hint_prod i₁ j₁ i₂ j₂).const_mul 2)
    rw [heq]
    change ∫ x in periodicBox 3 L, ((coordPartial i₁ (c j₁) x ^ 2 -
        2 * (coordPartial i₁ (c j₁) x * coordPartial i₂ (c j₂) x)) +
        coordPartial i₂ (c j₂) x ^ 2) = _
    rw [integral_add h1 (hint_sq i₂ j₂)]
    change (∫ x in periodicBox 3 L, (coordPartial i₁ (c j₁) x ^ 2 -
        2 * (coordPartial i₁ (c j₁) x * coordPartial i₂ (c j₂) x))) + _ = _
    rw [integral_sub (hint_sq i₁ j₁) ((hint_prod i₁ j₁ i₂ j₂).const_mul 2), integral_const_mul]
  rw [hH1, Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three]
  rw [hVor]
  have hc0 : IntegrableOn (fun x ↦ (coordPartial 1 (c 2) x - coordPartial 2 (c 1) x) ^ 2)
      (periodicBox 3 L) volume :=
    ((((hcd 2).coordPartial (m := 1) le_rfl 1).continuous.sub
      ((hcd 1).coordPartial (m := 1) le_rfl 2).continuous).pow 2).continuousOn.integrableOn_compact
      (isCompact_periodicBox 3 L)
  have hc1 : IntegrableOn (fun x ↦ (coordPartial 2 (c 0) x - coordPartial 0 (c 2) x) ^ 2)
      (periodicBox 3 L) volume :=
    ((((hcd 0).coordPartial (m := 1) le_rfl 2).continuous.sub
      ((hcd 2).coordPartial (m := 1) le_rfl 0).continuous).pow 2).continuousOn.integrableOn_compact
      (isCompact_periodicBox 3 L)
  have hc2 : IntegrableOn (fun x ↦ (coordPartial 0 (c 1) x - coordPartial 1 (c 0) x) ^ 2)
      (periodicBox 3 L) volume :=
    ((((hcd 1).coordPartial (m := 1) le_rfl 0).continuous.sub
      ((hcd 0).coordPartial (m := 1) le_rfl 1).continuous).pow 2).continuousOn.integrableOn_compact
      (isCompact_periodicBox 3 L)
  have hc01 : IntegrableOn (fun x ↦
      (coordPartial 1 (c 2) x - coordPartial 2 (c 1) x) ^ 2 +
      (coordPartial 2 (c 0) x - coordPartial 0 (c 2) x) ^ 2) (periodicBox 3 L) volume :=
    hc0.add hc1
  change _ = ∫ x in periodicBox 3 L,
    (((coordPartial 1 (c 2) x - coordPartial 2 (c 1) x) ^ 2 +
      (coordPartial 2 (c 0) x - coordPartial 0 (c 2) x) ^ 2) +
      (coordPartial 0 (c 1) x - coordPartial 1 (c 0) x) ^ 2)
  rw [integral_add hc01 hc2]
  change _ = (∫ x in periodicBox 3 L,
    ((coordPartial 1 (c 2) x - coordPartial 2 (c 1) x) ^ 2 +
      (coordPartial 2 (c 0) x - coordPartial 0 (c 2) x) ^ 2)) + _
  rw [integral_add hc0 hc1, hsub_sq 1 2 2 1, hsub_sq 2 0 0 2, hsub_sq 0 1 1 0]
  have hDivExp : ∫ x in periodicBox 3 L,
      (coordPartial 0 (c 0) x + coordPartial 1 (c 1) x + coordPartial 2 (c 2) x) ^ 2 =
      (∫ x in periodicBox 3 L, coordPartial 0 (c 0) x ^ 2) +
        (∫ x in periodicBox 3 L, coordPartial 1 (c 1) x ^ 2) +
        (∫ x in periodicBox 3 L, coordPartial 2 (c 2) x ^ 2) +
        2 * (∫ x in periodicBox 3 L, coordPartial 0 (c 0) x * coordPartial 1 (c 1) x) +
        2 * (∫ x in periodicBox 3 L, coordPartial 0 (c 0) x * coordPartial 2 (c 2) x) +
        2 * (∫ x in periodicBox 3 L, coordPartial 1 (c 1) x * coordPartial 2 (c 2) x) := by
    have s1 : IntegrableOn (fun x ↦ coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2)
        (periodicBox 3 L) volume := (hint_sq 0 0).add (hint_sq 1 1)
    have s2 : IntegrableOn (fun x ↦ coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2 +
        coordPartial 2 (c 2) x ^ 2) (periodicBox 3 L) volume := s1.add (hint_sq 2 2)
    have s3 : IntegrableOn (fun x ↦ coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2 +
        coordPartial 2 (c 2) x ^ 2 +
        2 * (coordPartial 0 (c 0) x * coordPartial 1 (c 1) x)) (periodicBox 3 L) volume :=
      s2.add ((hint_prod 0 0 1 1).const_mul 2)
    have s4 : IntegrableOn (fun x ↦ coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2 +
        coordPartial 2 (c 2) x ^ 2 +
        2 * (coordPartial 0 (c 0) x * coordPartial 1 (c 1) x) +
        2 * (coordPartial 0 (c 0) x * coordPartial 2 (c 2) x)) (periodicBox 3 L) volume :=
      s3.add ((hint_prod 0 0 2 2).const_mul 2)
    have heq : (fun x ↦ (coordPartial 0 (c 0) x + coordPartial 1 (c 1) x +
        coordPartial 2 (c 2) x) ^ 2) =
        fun x ↦ coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2 +
          coordPartial 2 (c 2) x ^ 2 +
          2 * (coordPartial 0 (c 0) x * coordPartial 1 (c 1) x) +
          2 * (coordPartial 0 (c 0) x * coordPartial 2 (c 2) x) +
          2 * (coordPartial 1 (c 1) x * coordPartial 2 (c 2) x) := funext fun x ↦ by ring
    rw [heq]
    change ∫ x in periodicBox 3 L,
      ((coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2 + coordPartial 2 (c 2) x ^ 2 +
        2 * (coordPartial 0 (c 0) x * coordPartial 1 (c 1) x) +
        2 * (coordPartial 0 (c 0) x * coordPartial 2 (c 2) x)) +
        2 * (coordPartial 1 (c 1) x * coordPartial 2 (c 2) x)) = _
    rw [integral_add s4 ((hint_prod 1 1 2 2).const_mul 2)]
    change (∫ x in periodicBox 3 L,
      ((coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2 + coordPartial 2 (c 2) x ^ 2 +
        2 * (coordPartial 0 (c 0) x * coordPartial 1 (c 1) x)) +
        2 * (coordPartial 0 (c 0) x * coordPartial 2 (c 2) x))) + _ = _
    rw [integral_add s3 ((hint_prod 0 0 2 2).const_mul 2)]
    change ((∫ x in periodicBox 3 L,
      ((coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2 + coordPartial 2 (c 2) x ^ 2) +
        2 * (coordPartial 0 (c 0) x * coordPartial 1 (c 1) x))) + _) + _ = _
    rw [integral_add s2 ((hint_prod 0 0 1 1).const_mul 2)]
    change (((∫ x in periodicBox 3 L,
      ((coordPartial 0 (c 0) x ^ 2 + coordPartial 1 (c 1) x ^ 2) + coordPartial 2 (c 2) x ^ 2)) +
        _) + _) + _ = _
    rw [integral_add s1 (hint_sq 2 2), integral_add (hint_sq 0 0) (hint_sq 1 1),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hDivExp] at hDivSq
  have h12 := hcross 1 2
  have h20 := hcross 2 0
  have h01 := hcross 0 1
  have h21 : ∫ x in periodicBox 3 L, coordPartial 1 (c 2) x * coordPartial 2 (c 1) x =
      ∫ x in periodicBox 3 L, coordPartial 1 (c 1) x * coordPartial 2 (c 2) x := h12
  have h02 : ∫ x in periodicBox 3 L, coordPartial 2 (c 0) x * coordPartial 0 (c 2) x =
      ∫ x in periodicBox 3 L, coordPartial 2 (c 2) x * coordPartial 0 (c 0) x := h20
  have h10 : ∫ x in periodicBox 3 L, coordPartial 0 (c 1) x * coordPartial 1 (c 0) x =
      ∫ x in periodicBox 3 L, coordPartial 0 (c 0) x * coordPartial 1 (c 1) x := h01
  have hcomm1 : ∫ x in periodicBox 3 L, coordPartial 2 (c 2) x * coordPartial 0 (c 0) x =
      ∫ x in periodicBox 3 L, coordPartial 0 (c 0) x * coordPartial 2 (c 2) x :=
    setIntegral_congr_fun (measurableSet_periodicBox 3 L) fun x _ ↦ mul_comm _ _
  linarith [hDivSq, h21, h02, h10, hcomm1]

/-- Convective skew-symmetry on `periodicBox d L`:
`∫_{V_{d,L}} ⟪(u · ∇) v, w⟫ + ∫_{V_{d,L}} ⟪(u · ∇) w, v⟫ = 0` when `div u = 0`. -/
theorem setIntegral_inner_convective_add_periodicBox_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic L u) (hv_per : IsSpatiallyPeriodic L v)
    (hw_per : IsSpatiallyPeriodic L w)
    (hu_cd : ContDiff ℝ 1 u) (hv_cd : ContDiff ℝ 1 v) (hw_cd : ContDiff ℝ 1 w)
    (hu_div : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    (∫ x in periodicBox d L, ⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ) +
      (∫ x in periodicBox d L, ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ) = 0 := by
  have hconv : ∀ (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
      TauCeti.PDE.directionalConvection u a x = ∑ j : Fin d, u x j • coordPartial j a x := by
    intro a x
    rw [TauCeti.PDE.directionalConvection_apply]
    have hx : u x = ∑ j : Fin d, u x j • EuclideanSpace.single j 1 := by
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      conv_lhs => rw [← b.sum_repr (u x)]
      simp [b]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, coordPartial_apply]
  have hinner_vw : ∀ x,
      ⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ +
        ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ =
      ∑ j : Fin d,
        (coordPartial j (fun y ↦ u y j * ⟪v y, w y⟫_ℝ) x -
          coordPartial j (fun y ↦ u y j) x * ⟪v x, w x⟫_ℝ) := fun x ↦ by
    rw [hconv v x, hconv w x, sum_inner, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hduj : DifferentiableAt ℝ (fun y ↦ u y j) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
        (hu_cd.differentiable one_ne_zero x))
    have hdvw : DifferentiableAt ℝ (fun y ↦ ⟪v y, w y⟫_ℝ) x :=
      (hv_cd.differentiable one_ne_zero x).inner ℝ (hw_cd.differentiable one_ne_zero x)
    rw [coordPartial_mul hduj hdvw j, coordPartial_inner (hv_cd.differentiable one_ne_zero x)
      (hw_cd.differentiable one_ne_zero x) j]
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm (coordPartial j w x) (v x)]
    ring
  have hdiv_term : ∀ x,
      ∑ j : Fin d, coordPartial j (fun y ↦ u y j) x * ⟪v x, w x⟫_ℝ = 0 := fun x ↦ by
    rw [← Finset.sum_mul, ← pointwiseDiv_eq_sum_coordPartial (hu_cd.differentiable one_ne_zero x),
      hu_div x, zero_mul]
  have hsum_eq : ∀ x,
      ⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ +
        ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ =
      ∑ j : Fin d, coordPartial j (fun y ↦ u y j * ⟪v y, w y⟫_ℝ) x := fun x ↦ by
    rw [hinner_vw x]
    simp_rw [Finset.sum_sub_distrib, hdiv_term x, sub_zero]
  have hint_vw : IntegrableOn (fun x ↦ ⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ)
      (periodicBox d L) volume := by
    have hcont : Continuous (fun x ↦ ⟪fderiv ℝ v x (u x), w x⟫_ℝ) :=
      ((hv_cd.continuous_fderiv one_ne_zero).clm_apply hu_cd.continuous).inner hw_cd.continuous
    exact hcont.continuousOn.integrableOn_compact (isCompact_periodicBox d L)
  have hint_wv : IntegrableOn (fun x ↦ ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ)
      (periodicBox d L) volume := by
    have hcont : Continuous (fun x ↦ ⟪fderiv ℝ w x (u x), v x⟫_ℝ) :=
      ((hw_cd.continuous_fderiv one_ne_zero).clm_apply hu_cd.continuous).inner hv_cd.continuous
    exact hcont.continuousOn.integrableOn_compact (isCompact_periodicBox d L)
  have hadd : (∫ x in periodicBox d L, ⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ) +
      (∫ x in periodicBox d L, ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ) =
      ∫ x in periodicBox d L,
        (⟪TauCeti.PDE.directionalConvection u v x, w x⟫_ℝ +
          ⟪TauCeti.PDE.directionalConvection u w x, v x⟫_ℝ) :=
    (integral_add hint_vw hint_wv).symm
  rw [hadd]
  simp_rw [hsum_eq]
  have hint_j : ∀ j : Fin d,
      IntegrableOn (fun x ↦ coordPartial j (fun y ↦ u y j * ⟪v y, w y⟫_ℝ) x)
        (periodicBox d L) volume := fun j ↦ by
    have hcd : ContDiff ℝ 1 (fun y ↦ u y j * ⟪v y, w y⟫_ℝ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd).mul (hv_cd.inner ℝ hw_cd)
    exact (hcd.coordPartial (m := 0) le_rfl j).continuous.continuousOn.integrableOn_compact
      (isCompact_periodicBox d L)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  refine Finset.sum_eq_zero fun j _ ↦ setIntegral_coordPartial_periodicBox_eq_zero hL ?_ ?_ j
  · exact (hu_per.comp (fun z ↦ z j)).mul (hv_per.inner hw_per)
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd).mul (hv_cd.inner ℝ hw_cd)

/-- Diagonal convective orthogonality on `periodicBox d L`:
`∫_{V_{d,L}} ⟪(u · ∇) v, v⟫ = 0` when `div u = 0`. -/
theorem setIntegral_inner_convective_periodicBox_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic L u) (hv_per : IsSpatiallyPeriodic L v)
    (hu_cd : ContDiff ℝ 1 u) (hv_cd : ContDiff ℝ 1 v)
    (hu_div : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    ∫ x in periodicBox d L, ⟪TauCeti.PDE.directionalConvection u v x, v x⟫_ℝ = 0 := by
  have h := setIntegral_inner_convective_add_periodicBox_eq_zero hL hu_per hv_per hv_per
    hu_cd hv_cd hv_cd hu_div
  linarith [h]

/-- Pressure-gradient orthogonality on `periodicBox d L`:
`∫_{V_{d,L}} ⟪∇ p, u⟫ = 0` for `C¹` `L`-periodic `p : ℝ^d → ℝ` and divergence-free `u`. -/
theorem setIntegral_inner_gradient_periodicBox_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp_per : IsSpatiallyPeriodic L p) (hu_per : IsSpatiallyPeriodic L u)
    (hp_cd : ContDiff ℝ 1 p) (hu_cd : ContDiff ℝ 1 u)
    (hu_div : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    ∫ x in periodicBox d L, ⟪∇ p x, u x⟫_ℝ = 0 := by
  have hpt : ∀ x, ⟪∇ p x, u x⟫_ℝ =
      ∑ j : Fin d, (coordPartial j (fun y ↦ p y * u y j) x -
        p x * coordPartial j (fun y ↦ u y j) x) := fun x ↦ by
    have h1 : ⟪∇ p x, u x⟫_ℝ = fderiv ℝ p x (u x) := inner_gradient_left
    have hu_exp : u x = ∑ j : Fin d, u x j • EuclideanSpace.single j 1 := by
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      conv_lhs => rw [← b.sum_repr (u x)]
      simp [b]
    rw [h1]
    conv_lhs => rw [hu_exp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hdp : DifferentiableAt ℝ p x := hp_cd.differentiable one_ne_zero x
    have hdu : DifferentiableAt ℝ (fun y ↦ u y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
        (hu_cd.differentiable one_ne_zero x)
    rw [coordPartial_mul hdp hdu j, coordPartial_apply]
    ring
  have hdiv_sum : ∀ x, ∑ j : Fin d, p x * coordPartial j (fun y ↦ u y j) x = 0 := fun x ↦ by
    rw [← Finset.mul_sum, ← pointwiseDiv_eq_sum_coordPartial (hu_cd.differentiable one_ne_zero x),
      hu_div x, mul_zero]
  have hpt' : ∀ x, ⟪∇ p x, u x⟫_ℝ = ∑ j : Fin d, coordPartial j (fun y ↦ p y * u y j) x :=
    fun x ↦ by rw [hpt x, Finset.sum_sub_distrib, hdiv_sum x, sub_zero]
  simp_rw [hpt']
  have hint : ∀ j : Fin d,
      IntegrableOn (fun x ↦ coordPartial j (fun y ↦ p y * u y j) x)
        (periodicBox d L) volume := fun j ↦ by
    have hcd : ContDiff ℝ 1 (fun y ↦ p y * u y j) :=
      hp_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd)
    exact (hcd.coordPartial (m := 0) le_rfl j).continuous.continuousOn.integrableOn_compact
      (isCompact_periodicBox d L)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine Finset.sum_eq_zero fun j _ ↦ setIntegral_coordPartial_periodicBox_eq_zero hL ?_ ?_ j
  · exact hp_per.mul (hu_per.comp (fun v ↦ v j))
  · exact hp_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd)

end PeriodicBox

end SolenoidalIdentities
