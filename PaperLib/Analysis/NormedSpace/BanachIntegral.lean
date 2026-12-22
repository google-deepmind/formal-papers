module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Normed.Module.WeakDual.Basic
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Complex Vector Integrals, Banach Embeddings, and Summable Convex Combinations

This module develops three reusable Banach-space and measure-theoretic tools:

1. **Complex vector-measure integration on `C(Ω, E)` (`MeasureTheory.complexMeasureIntegral`)**:
   for a compact open-measurable space `Ω`, a complex Banach space `E`, and a complex measure
   `μ : ComplexMeasure Ω`, defines `∫_Ω F(s) dμ(s) ∈ E` via Mathlib's vector-measure integral
   against `(ContinuousLinearMap.lsmul ℝ ℂ).flip`, proving linearity, uniform-norm bounds,
   Dirac evaluation, and the Rudin dual intertwining law
   `φ (complexMeasureIntegral μ F) = ∫ᵛ s, φ (F s) ∂[mul ℝ ℂ; μ]` for all `φ : StrongDual ℂ E`.
2. **Complex triangle-inequality equality and summable convex hulls**:
   `Complex.exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq` characterizes equality
   `‖∑' i, t i‖ = ∑' i, ‖t i‖` by a common unimodular phase factor `u`, and
   `Convex.tsum_smul_mem_closedConvexHull` places every norm-convergent convex series
   `∑' i, r i • f i` (`0 ≤ r i`, `∑' i, r i = 1`, bounded `(f i)`) inside
   `closedConvexHull ℝ (Set.range f)`.
3. **Banach--Alaoglu canonical isometric embedding into `C(E_1^*, 𝕜)`**:
   `WeakDual.dualUnitBall`, `WeakDual.evalClosedBallIsometry : E →ₗᵢ[𝕜] C(dualUnitBall 𝕜 E, 𝕜)`,
   `NormedSpace.exists_linearIsometry_continuousMap`, and closed-convex-hull preservation
   `LinearIsometry.image_closedConvexHull_eq` for Banach spaces.
4. **Concrete intended-domain witnesses** on `EuclideanSpace ℂ (Fin 2)` and `Set.Icc (0 : ℝ) 1`.

## Main declarations

- `MeasureTheory.complexMeasureIntegral`, `MeasureTheory.complexMeasureIntegral_def`,
  `MeasureTheory.norm_complexMeasureIntegral_le`,
  `MeasureTheory.continuousLinearMap_complexMeasureIntegral`,
  `MeasureTheory.toDual_comp_eq_complexMeasureIntegral`,
  `MeasureTheory.complexMeasureIntegral_dirac`: complex vector integral and dual intertwining.
- `Complex.exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq`: phase alignment for summable triangle
  equality.
- `Convex.summable_smul_of_bddAbove`, `Convex.tsum_smul_mem_closedConvexHull`: closed convex hull
  closure under infinite convex combinations.
- `WeakDual.dualUnitBall`, `WeakDual.dualUnitBall_def`, `WeakDual.mem_dualUnitBall_iff`,
  `WeakDual.evalClosedBallIsometry`, `WeakDual.evalClosedBallIsometry_def`,
  `WeakDual.evalClosedBallIsometry_apply`, `NormedSpace.exists_linearIsometry_continuousMap`,
  `LinearIsometry.image_closedConvexHull_eq`: Banach's isometric embedding into `C(Ω, 𝕜)` and
  closed-hull preservation.
- `WeakDual.norm_evalClosedBallIsometry_finTwo`,
  `MeasureTheory.complexMeasureIntegral_dirac_segment_finTwo`: concrete non-vacuity witnesses.

## References

* Amin Azadi, *Joint q-Numerical Ranges of Continuous Operator-Valued Functions*,
  arXiv:2610.32504 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace MeasureTheory

section ComplexMeasureIntegralDef

variable {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The vector-measure integral `∫_Ω F(s) dμ(s)` of a continuous Banach-space-valued function
`F : C(Ω, E)` against a complex measure `μ : ComplexMeasure Ω`. -/
noncomputable def complexMeasureIntegral (μ : ComplexMeasure Ω) (F : C(Ω, E)) : E :=
  ∫ᵛ s, F s ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip; μ]

lemma complexMeasureIntegral_def (μ : ComplexMeasure Ω) (F : C(Ω, E)) :
    complexMeasureIntegral μ F =
      ∫ᵛ s, F s ∂[(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip; μ] := rfl

/-- Integrating against the zero complex measure gives `0`. -/
@[simp]
theorem complexMeasureIntegral_zero (F : C(Ω, E)) :
    complexMeasureIntegral (0 : ComplexMeasure Ω) F = 0 := by
  simp [complexMeasureIntegral_def]

/-- `ℂ`-homogeneity of `complexMeasureIntegral` in the continuous integrand. -/
theorem complexMeasureIntegral_smul (μ : ComplexMeasure Ω) (c : ℂ) (F : C(Ω, E)) :
    complexMeasureIntegral μ (c • F) = c • complexMeasureIntegral μ F := by
  simpa [complexMeasureIntegral_def] using
    VectorMeasure.integral_fun_smul_of_smul_left
      (fun (a : ℂ) (x : E) (y : ℂ) ↦ by simp [smul_smul, mul_comm]) c F

end ComplexMeasureIntegralDef

section ComplexMeasureIntegralNorm

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Norm bound for the complex vector-measure integral:
`‖complexMeasureIntegral μ F‖ ≤ ‖F‖ * μ.variation.real Set.univ`. -/
theorem norm_complexMeasureIntegral_le (μ : ComplexMeasure Ω) (F : C(Ω, E)) :
    ‖complexMeasureIntegral μ F‖ ≤ ‖F‖ * μ.variation.real Set.univ := by
  rw [complexMeasureIntegral_def]
  refine (VectorMeasure.norm_integral_le_of_norm_le_const
    (.of_forall F.norm_coe_le_norm)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F)
  have hflip : ‖(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  exact mul_le_of_le_one_left measureReal_nonneg hflip

end ComplexMeasureIntegralNorm

section ComplexMeasureIntegralDirac

variable {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E]

/-- Evaluating `complexMeasureIntegral` against a unit Dirac measure returns `F s`. -/
@[simp]
theorem complexMeasureIntegral_dirac [MeasurableSingletonClass Ω] (s : Ω) (F : C(Ω, E)) :
    complexMeasureIntegral (VectorMeasure.dirac s (1 : ℂ)) F = F s := by
  rw [complexMeasureIntegral_def, VectorMeasure.integral_dirac]
  simp

end ComplexMeasureIntegralDirac

section ComplexMeasureIntegralAdd

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Additivity of `complexMeasureIntegral` in the continuous integrand. -/
theorem complexMeasureIntegral_add (μ : ComplexMeasure Ω) (F G : C(Ω, E)) :
    complexMeasureIntegral μ (F + G) =
      complexMeasureIntegral μ F + complexMeasureIntegral μ G := by
  simpa [complexMeasureIntegral_def] using
    VectorMeasure.integral_add (F.integrable μ.variation) (G.integrable μ.variation)

end ComplexMeasureIntegralAdd

section ComplexMeasureIntegralDual

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- **Dual intertwining (Rudin Theorem 3.27)**: every continuous linear functional
`φ : StrongDual ℂ E` commutes with the complex vector-measure integral. -/
theorem continuousLinearMap_complexMeasureIntegral (μ : ComplexMeasure Ω) (F : C(Ω, E))
    (φ : StrongDual ℂ E) :
    φ (complexMeasureIntegral μ F) = ∫ᵛ s, φ (F s) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let φR : E →L[ℝ] ℂ := φ.restrictScalars ℝ
  let B : E →L[ℝ] ℂ →L[ℝ] E :=
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).flip
  have h1 : φ (complexMeasureIntegral μ F) =
      ∫ᵛ s, F s ∂[(ContinuousLinearMap.compL ℝ ℂ E ℂ φR) ∘L B; μ] := by
    simpa [complexMeasureIntegral_def, φR, B] using
      VectorMeasure.continuousLinearMap_apply_integral (C := φR) (B := B)
        (F.integrable μ.variation)
  have h2 : ∫ᵛ s, φ (F s) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ∫ᵛ s, F s ∂[(ContinuousLinearMap.mul ℝ ℂ) ∘L φR; μ] := by
    simpa [φR] using
      VectorMeasure.integral_continuousLinearMap_comp (C := φR)
        (B := ContinuousLinearMap.mul ℝ ℂ) (F.integrable μ.variation)
  have hB : (ContinuousLinearMap.compL ℝ ℂ E ℂ φR) ∘L B =
      (ContinuousLinearMap.mul ℝ ℂ) ∘L φR := by
    ext x c
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, B,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.mul_apply']
    change φ (c • x) = φ x * c
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [h1, h2, hB]

/-- Dual intertwining against `VectorMeasure.regularSubmodule.toDual`. -/
theorem toDual_comp_eq_complexMeasureIntegral [T2Space Ω] [BorelSpace Ω]
    (μ : VectorMeasure.regularSubmodule Ω ℂ) (F : C(Ω, E)) (φ : StrongDual ℂ E) :
    VectorMeasure.regularSubmodule.toDual Ω ℂ μ
        ((⟨φ, φ.continuous⟩ : C(E, ℂ)).comp F) =
      φ (complexMeasureIntegral (μ : ComplexMeasure Ω) F) := by
  rw [VectorMeasure.regularSubmodule.toDual_apply,
    continuousLinearMap_complexMeasureIntegral (μ : ComplexMeasure Ω) F φ]
  rfl

end ComplexMeasureIntegralDual

end MeasureTheory

namespace Complex

/-- If a complex family `(t i)` satisfies `Summable (fun i ↦ ‖t i‖)` and equality in the
triangle inequality `‖∑' i, t i‖ = ∑' i, ‖t i‖`, then all nonzero terms share a common
unimodular argument `u` (`‖u‖ = 1`). -/
theorem exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq {ι : Type*} {t : ι → ℂ}
    (ht : Summable fun i ↦ ‖t i‖) (heq : ‖∑' i, t i‖ = ∑' i, ‖t i‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i : ι, t i = (‖t i‖ : ℂ) * u := by
  by_cases hs0 : ∑' i, t i = 0
  · rw [hs0, norm_zero] at heq
    have hzero : ∀ i, ‖t i‖ = 0 := fun i ↦ by
      have hle : ‖t i‖ ≤ ∑' j, ‖t j‖ := ht.le_tsum i fun _ _ ↦ norm_nonneg _
      linarith [norm_nonneg (t i)]
    refine ⟨1, norm_one, fun i ↦ ?_⟩
    have hti : t i = 0 := norm_eq_zero.mp (hzero i)
    simp [hti]
  · set s : ℂ := ∑' i, t i
    set u : ℂ := s / (‖s‖ : ℂ)
    have hsnorm : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hsnorm]
    have ht_sum : Summable t := ht.of_norm
    have hre_sum : Summable fun i ↦ (star u * t i).re :=
      Complex.reCLM.summable (ht_sum.mul_left (star u))
    have htsum_re : ∑' i, (star u * t i).re = ∑' i, ‖t i‖ := by
      have h1 : ∑' i, (star u * t i).re = (star u * ∑' i, t i).re := by
        rw [← tsum_mul_left]
        exact (Complex.reCLM.map_tsum (ht_sum.mul_left (star u))).symm
      rw [h1]
      have hstar_s : star u * s = (‖s‖ : ℂ) := by
        have hcoe : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast hsnorm
        have hmul : star s * s = (‖s‖ : ℂ) ^ 2 := by
          rw [RCLike.star_def, RCLike.conj_mul]
          norm_cast
        calc star u * s = (star s / (‖s‖ : ℂ)) * s := by simp [u]
          _ = (star s * s) / (‖s‖ : ℂ) := by ring
          _ = (‖s‖ : ℂ) ^ 2 / (‖s‖ : ℂ) := by rw [hmul]
          _ = (‖s‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hcoe]
      rw [hstar_s, Complex.ofReal_re]
      exact heq
    have hdiff_sum : Summable fun i ↦ ‖t i‖ - (star u * t i).re := ht.sub hre_sum
    have hdiff_nonneg : ∀ i, 0 ≤ ‖t i‖ - (star u * t i).re := fun i ↦ by
      have hle : (star u * t i).re ≤ ‖star u * t i‖ := Complex.re_le_norm _
      rw [norm_mul, norm_star, hu_norm, one_mul] at hle
      linarith
    have hdiff_tsum : ∑' i, (‖t i‖ - (star u * t i).re) = 0 := by
      rw [ht.tsum_sub hre_sum]
      linarith
    have hre_eq : ∀ i, (star u * t i).re = ‖t i‖ := fun i ↦ by
      have hle : ‖t i‖ - (star u * t i).re ≤ ∑' j, (‖t j‖ - (star u * t j).re) :=
        hdiff_sum.le_tsum i fun j _ ↦ hdiff_nonneg j
      rw [hdiff_tsum] at hle
      linarith [hdiff_nonneg i]
    refine ⟨u, hu_norm, fun i ↦ ?_⟩
    have him0 : (star u * t i).im = 0 := by
      have hnorm_sq : (star u * t i).re ^ 2 + (star u * t i).im ^ 2 = ‖t i‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul, norm_star,
          hu_norm, one_mul]
      rw [hre_eq i] at hnorm_sq
      nlinarith [sq_nonneg (star u * t i).im]
    have hprod : star u * t i = (‖t i‖ : ℂ) :=
      Complex.ext (hre_eq i) (by simpa using him0)
    have hus : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
        Complex.ofReal_one]
    calc t i = (u * star u) * t i := by rw [hus, one_mul]
      _ = u * (star u * t i) := mul_assoc u (star u) (t i)
      _ = u * (‖t i‖ : ℂ) := by rw [hprod]
      _ = (‖t i‖ : ℂ) * u := mul_comm _ _

end Complex

namespace Convex

section SummableConvexHull

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `(r i)` is a summable family of nonnegative reals and `(f i)` is norm-bounded in a Banach
space `E`, then `(r i • f i)` is summable in `E`. -/
theorem summable_smul_of_bddAbove {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr : Summable r)
    {f : ι → E} (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) :
    Summable fun i ↦ r i • f i := by
  obtain ⟨M, hM⟩ := hf
  refine Summable.of_norm_bounded (g := fun i ↦ (max M 0) * r i) (hr.mul_left (max M 0))
    fun i ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (hr0 i), mul_comm (r i)]
  exact mul_le_mul_of_nonneg_right ((hM ⟨i, rfl⟩).trans (le_max_left M 0)) (hr0 i)

/-- Every convergent infinite convex combination `∑' i, r i • f i` of a norm-bounded family `(f i)`
in a real Banach space belongs to `closedConvexHull ℝ (Set.range f)`. -/
theorem tsum_smul_mem_closedConvexHull {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr : Summable r)
    (hr1 : ∑' i, r i = 1) {f : ι → E} (hf : BddAbove (Set.range fun i ↦ ‖f i‖)) :
    ∑' i, r i • f i ∈ closedConvexHull ℝ (Set.range f) := by
  have hsum_rf : Summable fun i ↦ r i • f i := summable_smul_of_bddAbove hr0 hr hf
  have hS : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, r i) atTop (𝓝 1) := hr1 ▸ hr.hasSum
  have hF : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, r i • f i) atTop (𝓝 (∑' i, r i • f i)) :=
    hsum_rf.hasSum
  have hC : Tendsto (fun s : Finset ι ↦ s.centerMass r f) atTop (𝓝 (∑' i, r i • f i)) := by
    have hinv : Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, r i)⁻¹) atTop (𝓝 ((1 : ℝ)⁻¹)) :=
      hS.inv₀ one_ne_zero
    have hprod : Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, r i)⁻¹ • ∑ i ∈ s, r i • f i)
        atTop (𝓝 ((1 : ℝ)⁻¹ • ∑' i, r i • f i)) := hinv.smul hF
    simpa [Finset.centerMass] using hprod
  have hev : ∀ᶠ s : Finset ι in atTop, s.centerMass r f ∈ convexHull ℝ (Set.range f) := by
    refine (hS.eventually (eventually_gt_nhds (zero_lt_one' ℝ))).mono fun s hs ↦ ?_
    exact s.centerMass_mem_convexHull (fun i _ ↦ hr0 i) hs fun i _ ↦ Set.mem_range_self i
  rw [closedConvexHull_eq_closure_convexHull]
  exact mem_closure_of_tendsto hC hev

end SummableConvexHull

end Convex

namespace WeakDual

section DualUnitBall

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The closed unit ball of `StrongDual 𝕜 E` equipped with the weak-* topology as a subtype of
`WeakDual 𝕜 E`. -/
noncomputable def dualUnitBall : Set (WeakDual 𝕜 E) :=
  toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1

lemma dualUnitBall_def :
    dualUnitBall 𝕜 E = toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1 := rfl

@[simp, grind =]
lemma mem_dualUnitBall_iff {φ : WeakDual 𝕜 E} :
    φ ∈ dualUnitBall 𝕜 E ↔ ‖toStrongDual φ‖ ≤ 1 := by
  simp [dualUnitBall_def]

/-- `0` lies in `dualUnitBall 𝕜 E`, so `dualUnitBall 𝕜 E` is nonempty. -/
lemma nonempty_dualUnitBall : (dualUnitBall 𝕜 E).Nonempty :=
  ⟨0, by simp⟩

instance instNonemptyDualUnitBall : Nonempty (dualUnitBall 𝕜 E) :=
  ⟨⟨0, by simp⟩⟩

instance instCompactSpaceDualUnitBall [ProperSpace 𝕜] : CompactSpace (dualUnitBall 𝕜 E) :=
  inferInstanceAs (CompactSpace (toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1 :
    Set (WeakDual 𝕜 E)))

end DualUnitBall

section EvaluationIsometry

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The canonical Banach--Alaoglu linear isometric embedding
`E →ₗᵢ[𝕜] C(dualUnitBall 𝕜 E, 𝕜)` sending `x` to `φ ↦ φ x`. -/
noncomputable def evalClosedBallIsometry : E →ₗᵢ[𝕜] C(dualUnitBall 𝕜 E, 𝕜) :=
  { (evalClosedBall (𝕜 := 𝕜) (E := E) 1).toLinearMap with
    norm_map' := fun x ↦ by
      change ‖evalClosedBall (𝕜 := 𝕜) (E := E) 1 x‖ = ‖x‖
      have hupper : ‖evalClosedBall (𝕜 := 𝕜) (E := E) 1 x‖ ≤ ‖x‖ := by
        have h := (evalClosedBall (𝕜 := 𝕜) (E := E) 1).le_of_opNorm_le
          (norm_evalClosedBall_le (𝕜 := 𝕜) (E := E) 1) x
        simpa using h
      have hlower : ‖x‖ ≤ ‖evalClosedBall (𝕜 := 𝕜) (E := E) 1 x‖ := by
        obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' 𝕜 x
        let φ : ↥(toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1 :
            Set (WeakDual 𝕜 E)) := ⟨StrongDual.toWeakDual g, by simpa using hg_norm⟩
        have h1 : ‖x‖ = ‖evalClosedBall (𝕜 := 𝕜) (E := E) 1 x φ‖ := by
          rw [evalClosedBall_apply_apply]
          change ‖x‖ = ‖g x‖
          rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
        rw [h1]
        exact ContinuousMap.norm_coe_le_norm (evalClosedBall (𝕜 := 𝕜) (E := E) 1 x) φ
      exact le_antisymm hupper hlower }

lemma evalClosedBallIsometry_def :
    (evalClosedBallIsometry 𝕜 E).toLinearMap =
      (evalClosedBall (𝕜 := 𝕜) (E := E) 1).toLinearMap := rfl

@[simp, grind =]
lemma evalClosedBallIsometry_apply (x : E) (φ : dualUnitBall 𝕜 E) :
    evalClosedBallIsometry 𝕜 E x φ = (φ : WeakDual 𝕜 E) x := by
  change evalClosedBall 1 x φ = (φ : WeakDual 𝕜 E) x
  exact evalClosedBall_apply_apply 1 x φ

end EvaluationIsometry

end WeakDual

namespace NormedSpace

/-- **Banach's isometric embedding theorem**: every normed space `E` over `𝕜` (`ℝ` or `ℂ`) admits
a compact Hausdorff space `Ω` and a linear isometry `E →ₗᵢ[𝕜] C(Ω, 𝕜)`. -/
theorem exists_linearIsometry_continuousMap.{u, v} (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∃ (Ω : Type (max u v)) (_ : TopologicalSpace Ω) (_ : CompactSpace Ω) (_ : T2Space Ω),
      Nonempty (E →ₗᵢ[𝕜] C(Ω, 𝕜)) :=
  ⟨↥(WeakDual.dualUnitBall 𝕜 E), inferInstance, inferInstance, inferInstance,
    ⟨WeakDual.evalClosedBallIsometry 𝕜 E⟩⟩

end NormedSpace

namespace LinearIsometry

section ClosedImage

variable {𝕜 E F : Type*} [Semiring 𝕜] [NormedAddCommGroup E] [CompleteSpace E] [Module 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜 F]

/-- The image of a closed set under a linear isometry from a complete normed space is closed. -/
theorem isClosed_image (Φ : E →ₗᵢ[𝕜] F) {K : Set E} (hK : IsClosed K) :
    IsClosed (Φ '' K) :=
  Φ.isometry.isClosedEmbedding.isClosed_iff_image_isClosed.mp hK

end ClosedImage

section ClosedHull

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- A linear isometry over `ℝ` or `ℂ` from a Banach space preserves closed real convex hulls. -/
theorem image_closedConvexHull_eq (Φ : E →ₗᵢ[𝕜] F) (K : Set E) :
    Φ '' closedConvexHull ℝ K = closedConvexHull ℝ (Φ '' K) := by
  let ΦR : E →ₗᵢ[ℝ] F :=
    { toLinearMap :=
        { toFun := Φ
          map_add' := map_add Φ
          map_smul' := fun r x ↦ by
            rw [← algebraMap_smul 𝕜 r x, Φ.map_smul, algebraMap_smul, RingHom.id_apply] }
      norm_map' := Φ.norm_map }
  refine Subset.antisymm ?_ ?_
  · have hpre : K ⊆ ΦR ⁻¹' closedConvexHull ℝ (ΦR '' K) := fun x hx ↦
      subset_closedConvexHull (Set.mem_image_of_mem ΦR hx)
    have hconv : Convex ℝ (ΦR ⁻¹' closedConvexHull ℝ (ΦR '' K)) :=
      convex_closedConvexHull.linear_preimage ΦR.toLinearMap
    have hclosed : IsClosed (ΦR ⁻¹' closedConvexHull ℝ (ΦR '' K)) :=
      isClosed_closedConvexHull.preimage ΦR.continuous
    rintro _ ⟨x, hx, rfl⟩
    exact closedConvexHull_min hpre hconv hclosed hx
  · have hconv : Convex ℝ (ΦR '' closedConvexHull ℝ K) :=
      convex_closedConvexHull.linear_image ΦR.toLinearMap
    have hclosed : IsClosed (ΦR '' closedConvexHull ℝ K) :=
      ΦR.isometry.isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_closedConvexHull
    exact closedConvexHull_min (Set.image_mono subset_closedConvexHull) hconv hclosed

end ClosedHull

end LinearIsometry

section Witnesses

/-- Concrete Banach embedding norm witness on `EuclideanSpace ℂ (Fin 2)`. -/
theorem WeakDual.norm_evalClosedBallIsometry_finTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ‖WeakDual.evalClosedBallIsometry ℂ (EuclideanSpace ℂ (Fin 2)) x‖ = ‖x‖ :=
  (WeakDual.evalClosedBallIsometry ℂ (EuclideanSpace ℂ (Fin 2))).norm_map x

/-- Concrete Dirac complex vector-integral witness on `[0, 1] → EuclideanSpace ℂ (Fin 2)` at
`s = 1 / 2`. -/
theorem MeasureTheory.complexMeasureIntegral_dirac_segment_finTwo :
    let F : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℂ (Fin 2)) :=
      ⟨fun t ↦ !₂[(t.val : ℂ), (1 - t.val : ℂ)], by
        have hc : Continuous fun t : Set.Icc (0 : ℝ) 1 ↦
            ((EuclideanSpace.equiv (Fin 2) ℂ).symm ![(t.val : ℂ), (1 - t.val : ℂ)]) := by
          refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
          refine continuous_pi fun i ↦ ?_
          fin_cases i
          · exact Complex.continuous_ofReal.comp continuous_subtypeVal
          · exact continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtypeVal)
        exact hc⟩
    let s : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    MeasureTheory.complexMeasureIntegral (VectorMeasure.dirac s (1 : ℂ)) F =
      !₂[(1 / 2 : ℂ), (1 / 2 : ℂ)] := by
  intro F s
  rw [MeasureTheory.complexMeasureIntegral_dirac]
  ext i
  fin_cases i
  · simp [F, s]
  · simp [F, s]; norm_num

end Witnesses
