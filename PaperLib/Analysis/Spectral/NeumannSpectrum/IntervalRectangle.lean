/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Product
public import TauCeti.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Neumann Laplacian Spectrum on Intervals, Rectangles, and Planar Perimeter

Explicit variational Neumann Laplacian eigenvalues and counting functions on one-dimensional open
intervals `(a, b) ⊆ ℝ¹` and two-dimensional open rectangles `(a₁, b₁) × (a₂, b₂) ⊆ ℝ²`, together
with the one-dimensional Euclidean Hausdorff perimeter of planar sets and the canonical statement
of the Laugesen–Siudeja conjecture for bounded convex planar domains.

The planar perimeter `NeumannSpectrum.planarPerimeter` is defined via `ENNReal.toReal` of the
one-dimensional Hausdorff measure of the topological boundary. On bounded convex planar domains
(including rectangles and triangles) this Hausdorff measure is finite, so passing to `ℝ`
preserves the exact perimeter value.

## Main declarations

* `NeumannSpectrum.intervalOpen`, `NeumannSpectrum.mem_intervalOpen_iff`,
  `NeumannSpectrum.coe_intervalOpen`, `NeumannSpectrum.nonempty_intervalOpen`,
  `NeumannSpectrum.volume_intervalOpen`: open interval `(a, b)` in `EuclideanSpace ℝ (Fin 1)`.
* `NeumannSpectrum.isCompactOperator_valueL_intervalOpen`,
  `NeumannSpectrum.neumannEigenvalue_intervalOpen`,
  `NeumannSpectrum.neumannCounting_intervalOpen`: compactness of `W^{1,2}(a, b) ↪ L²(a, b)`,
  exact Neumann eigenvalues `μ_k((a, b)) = (k π / (b - a))²`, and exact counting function.
* `NeumannSpectrum.rectangleOpen`, `NeumannSpectrum.rectangleOpen_def`,
  `NeumannSpectrum.mem_rectangleOpen_iff`, `NeumannSpectrum.coe_rectangleOpen`,
  `NeumannSpectrum.nonempty_rectangleOpen`, `NeumannSpectrum.volume_rectangleOpen`,
  `NeumannSpectrum.isCompactOperator_valueL_rectangleOpen`: open rectangle `(a₁, b₁) × (a₂, b₂)`
  in `EuclideanSpace ℝ (Fin 2)` and its Rellich compactness.
* `NeumannSpectrum.neumannEigenvalue_rectangleOpen_zero`,
  `NeumannSpectrum.neumannEigenvalue_rectangleOpen_one`,
  `NeumannSpectrum.neumannEigenvalue_rectangleOpen_two`,
  `NeumannSpectrum.neumannEigenvalue_squareOpen_one`,
  `NeumannSpectrum.neumannEigenvalue_squareOpen_two`: explicit lowest Neumann eigenvalues
  `μ_0`, `μ_1`, `μ_2` on rectangles and squares.
* `NeumannSpectrum.planarPerimeter`, `NeumannSpectrum.planarPerimeter_def`,
  `NeumannSpectrum.planarPerimeter_nonneg`,
  `NeumannSpectrum.planarPerimeter_image_affineIsometry`,
  `NeumannSpectrum.planarPerimeter_rectangleOpen`,
  `NeumannSpectrum.equilateralTriangleOpen`, `NeumannSpectrum.mem_equilateralTriangleOpen_iff`,
  `NeumannSpectrum.IsPlanarSquare`, `NeumannSpectrum.isPlanarSquare_def`,
  `NeumannSpectrum.IsPlanarEquilateralTriangle`,
  `NeumannSpectrum.isPlanarEquilateralTriangle_def`,
  `NeumannSpectrum.LaugesenSiudejaConjecture`, `NeumannSpectrum.laugesenSiudejaConjecture_def`,
  `NeumannSpectrum.planarPerimeter_sq_mul_neumannEigenvalue_one_of_isPlanarSquare`: planar
  Euclidean perimeter, square and equilateral triangle congruence predicates, the
  Laugesen–Siudeja conjecture, and unconditional verification of equality on squares.

## References

* Corentin Léna, Jonathan Rohleder, *Estimates for the lowest Neumann eigenvalues of
  parallelograms and domains of constant width*, arXiv:2305.11799 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace NeumannSpectrum

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: One-Dimensional Open Interval and Neumann Cosine Spectrum -/

section Interval

/-- The one-dimensional open interval `(a, b)` viewed as an open subset of
`EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def intervalOpen (a b : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 1) | a < x.ofLp 0} ∩
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 < b},
    (isOpen_lt continuous_const
      ((continuous_apply (0 : Fin 1)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.continuous)).inter
      (isOpen_lt
        ((continuous_apply (0 : Fin 1)).comp
          (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.continuous)
        continuous_const)⟩

/-- Membership characterization for `intervalOpen a b`. -/
@[simp, grind =]
theorem mem_intervalOpen_iff (a b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ intervalOpen a b ↔ a < x.ofLp 0 ∧ x.ofLp 0 < b :=
  Iff.rfl

/-- Coercion of `intervalOpen a b` to a subset of `EuclideanSpace ℝ (Fin 1)`. -/
theorem coe_intervalOpen (a b : ℝ) :
    (intervalOpen a b : Set (EuclideanSpace ℝ (Fin 1))) =
      {x : EuclideanSpace ℝ (Fin 1) | a < x.ofLp 0 ∧ x.ofLp 0 < b} := by
  ext x
  exact mem_intervalOpen_iff a b x

/-- An open interval `(a, b)` with `a < b` is nonempty. -/
theorem nonempty_intervalOpen {a b : ℝ} (hab : a < b) :
    (intervalOpen a b : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (a + b) / 2), ?_⟩
  rw [SetLike.mem_coe, mem_intervalOpen_iff]
  change a < (a + b) / 2 ∧ (a + b) / 2 < b
  constructor <;> linarith

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
private def coordEquiv1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x.ofLp 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by apply WithLp.ofLp_injective; ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    change |x.ofLp 0| = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private theorem coordEquiv1_apply (x : EuclideanSpace ℝ (Fin 1)) : coordEquiv1 x = x.ofLp 0 := rfl

private theorem coordEquiv1_symm_apply (t : ℝ) :
    coordEquiv1.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl

private theorem preimage_coordEquiv1_Ioo (a b : ℝ) :
    coordEquiv1 ⁻¹' (Set.Ioo a b) = (intervalOpen a b : Set (EuclideanSpace ℝ (Fin 1))) := by
  ext x; simp [coordEquiv1_apply, mem_intervalOpen_iff]

/-- The Lebesgue measure of `intervalOpen a b` equals `ENNReal.ofReal (b - a)`. -/
theorem volume_intervalOpen (a b : ℝ) :
    volume (intervalOpen a b : Set (EuclideanSpace ℝ (Fin 1))) = ENNReal.ofReal (b - a) := by
  rw [← preimage_coordEquiv1_Ioo,
    coordEquiv1.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]

private theorem measurePreserving_coordEquiv1_restrict (a b : ℝ) :
    MeasurePreserving coordEquiv1
      (volume.restrict (intervalOpen a b : Set (EuclideanSpace ℝ (Fin 1))))
      (volume.restrict (Set.Ioo a b)) := by
  rw [← preimage_coordEquiv1_Ioo]
  exact coordEquiv1.measurePreserving.restrict_preimage measurableSet_Ioo

private theorem measurePreserving_coordEquiv1_symm_restrict (a b : ℝ) :
    MeasurePreserving coordEquiv1.symm
      (volume.restrict (Set.Ioo a b))
      (volume.restrict (intervalOpen a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have hpre : Set.Ioo a b =
      coordEquiv1.symm ⁻¹' (intervalOpen a b : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext t; simp [coordEquiv1_symm_apply, mem_intervalOpen_iff]
  rw [hpre]
  exact coordEquiv1.symm.measurePreserving.restrict_preimage (intervalOpen a b).isOpen.measurableSet

private theorem restrict_Ico_eq_Ioo_zero_one :
    volume.restrict (Set.Ico (0 : ℝ) 1) = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  refine Measure.restrict_congr_set (ae_iff.mpr ?_)
  refine measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := 0))
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo,
    Set.mem_singleton_iff] at hx ⊢
  by_contra h0; exact hx ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩

private theorem restrict_Ioc_eq_Ioo_zero_one :
    volume.restrict (Set.Ioc (0 : ℝ) 1) = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  refine Measure.restrict_congr_set (ae_iff.mpr ?_)
  refine measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := 1))
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo,
    Set.mem_singleton_iff] at hx ⊢
  by_contra h1; exact hx ⟨fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 h1⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩

private theorem measurePreserving_neg_Ioc_Ioo :
    MeasurePreserving (Neg.neg : ℝ → ℝ)
      (volume.restrict (Set.Ioc (-1 : ℝ) 0))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hpre : Set.Ioc (-1 : ℝ) 0 = Neg.neg ⁻¹' Set.Ico (0 : ℝ) 1 := by ext t; simp [neg_lt]
  rw [← restrict_Ico_eq_Ioo_zero_one, hpre]
  exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ico

/-- `L²`-normalized cosine basis functions on `(0, 1)`. -/
private def cosFun (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2 * Real.cos ((k : ℝ) * Real.pi * t)

private def cosMode (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ := cosFun k (x.ofLp 0)

private theorem contDiff_cosFun (k : ℕ) : ContDiff ℝ ⊤ (cosFun k) := by
  unfold cosFun; split_ifs
  · exact contDiff_const
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private theorem contDiff_cosMode (k : ℕ) : ContDiff ℝ ⊤ (cosMode k) :=
  (contDiff_cosFun k).comp coordEquiv1.contDiff

private theorem isCompact_closure_intervalOpen (a b : ℝ) :
    IsCompact (closure (intervalOpen a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  refine ((isCompact_Icc (a := a) (b := b)).image coordEquiv1.symm.continuous).of_isClosed_subset
    isClosed_closure (closure_minimal (fun x hx ↦ ?_)
      ((isCompact_Icc (a := a) (b := b)).image coordEquiv1.symm.continuous).isClosed)
  rw [SetLike.mem_coe, mem_intervalOpen_iff] at hx
  exact ⟨x.ofLp 0, ⟨hx.1.le, hx.2.le⟩, coordEquiv1.symm_apply_apply x⟩

private theorem memLp_cosMode (k : ℕ) :
    MemLp (cosMode k) 2
      (volume.restrict (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have hfin : IsFiniteMeasure
      (volume.restrict (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
    rw [isFiniteMeasure_restrict, volume_intervalOpen 0 1]; exact ENNReal.ofReal_ne_top
  refine MemLp.of_bound (contDiff_cosMode k).continuous.aestronglyMeasurable (Real.sqrt 2)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [cosMode, cosFun]; split_ifs
  · rw [abs_one, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

private def cosVec (k : ℕ) :
    Lp ℝ 2 (volume.restrict (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
  (memLp_cosMode k).toLp (cosMode k)

private theorem coeFn_cosVec (k : ℕ) :
    (cosVec k : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1)))] cosMode k :=
  (memLp_cosMode k).coeFn_toLp

private theorem integral_cos_nat_mul_pi {m : ℕ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) = 0 := by
  have hc : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) hc, integral_cos,
    mul_zero, mul_one, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi, smul_zero]

private theorem orthonormal_cosVec : Orthonormal ℝ cosVec := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def]
  let mp := measurePreserving_coordEquiv1_symm_restrict 0 1
  have h1 : ∫ x in (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪cosVec j x, cosVec k x⟫_ℝ =
      ∫ t in (0 : ℝ)..1, cosFun j t * cosFun k t := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← mp.integral_comp coordEquiv1.symm.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae ?_
    filter_upwards [mp.quasiMeasurePreserving.ae (coeFn_cosVec j),
      mp.quasiMeasurePreserving.ae (coeFn_cosVec k)] with t htj htk
    rw [htj, htk]
    simp only [cosMode, coordEquiv1_symm_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    by_cases hj : j = 0
    · subst hj; simp [cosFun]
    · simp only [cosFun, hj, ↓reduceIte]
      have hsq : ∀ t : ℝ,
          (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * t)) *
            (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * t)) =
          1 + Real.cos (((2 * j : ℕ) : ℝ) * Real.pi * t) := fun t ↦ by
        have h2 : 2 * Real.cos ((j : ℝ) * Real.pi * t) ^ 2 =
            1 + Real.cos (2 * ((j : ℝ) * Real.pi * t)) := by
          linarith [Real.cos_two_mul ((j : ℝ) * Real.pi * t)]
        calc (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * t)) *
              (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * t))
            = (Real.sqrt 2 ^ 2) * Real.cos ((j : ℝ) * Real.pi * t) ^ 2 := by ring
          _ = 2 * Real.cos ((j : ℝ) * Real.pi * t) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 1 + Real.cos (2 * ((j : ℝ) * Real.pi * t)) := h2
          _ = 1 + Real.cos (((2 * j : ℕ) : ℝ) * Real.pi * t) := by push_cast; ring_nf
      simp_rw [hsq]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
        integral_cos_nat_mul_pi (by omega), add_zero]
  · simp only [hjk, ↓reduceIte]
    by_cases hj : j = 0
    · subst hj
      simp only [cosFun, ↓reduceIte, Ne.symm hjk, one_mul]
      rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_pi (Ne.symm hjk), mul_zero]
    · by_cases hk : k = 0
      · subst hk
        simp only [cosFun, hj, ↓reduceIte, mul_one]
        rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_pi hj, mul_zero]
      · simp only [cosFun, hj, hk, ↓reduceIte]
        suffices hsym : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a < b →
            ∫ t in (0 : ℝ)..1,
              (Real.sqrt 2 * Real.cos ((a : ℝ) * Real.pi * t)) *
                (Real.sqrt 2 * Real.cos ((b : ℝ) * Real.pi * t)) = 0 by
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact hsym j k hj hk hlt
          · simp_rw [mul_comm (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * _))]
            exact hsym k j hk hj hgt
        intro a b _ _ hab
        have hprod : ∀ t : ℝ,
            (Real.sqrt 2 * Real.cos ((a : ℝ) * Real.pi * t)) *
              (Real.sqrt 2 * Real.cos ((b : ℝ) * Real.pi * t)) =
            Real.cos (((b + a : ℕ) : ℝ) * Real.pi * t) +
              Real.cos (((b - a : ℕ) : ℝ) * Real.pi * t) := fun t ↦ by
          have h2c := Real.two_mul_cos_mul_cos ((b : ℝ) * Real.pi * t) ((a : ℝ) * Real.pi * t)
          have hsub : ((b : ℝ) * Real.pi * t) - ((a : ℝ) * Real.pi * t) =
              ((b - a : ℕ) : ℝ) * Real.pi * t := by rw [Nat.cast_sub hab.le]; ring
          have hadd : ((b : ℝ) * Real.pi * t) + ((a : ℝ) * Real.pi * t) =
              ((b + a : ℕ) : ℝ) * Real.pi * t := by push_cast; ring
          calc (Real.sqrt 2 * Real.cos ((a : ℝ) * Real.pi * t)) *
                (Real.sqrt 2 * Real.cos ((b : ℝ) * Real.pi * t))
              = (Real.sqrt 2 ^ 2) * (Real.cos ((b : ℝ) * Real.pi * t) *
                  Real.cos ((a : ℝ) * Real.pi * t)) := by ring
            _ = 2 * Real.cos ((b : ℝ) * Real.pi * t) * Real.cos ((a : ℝ) * Real.pi * t) := by
                rw [Real.sq_sqrt (by norm_num)]; ring
            _ = Real.cos (((b : ℝ) * Real.pi * t) - ((a : ℝ) * Real.pi * t)) +
                  Real.cos (((b : ℝ) * Real.pi * t) + ((a : ℝ) * Real.pi * t)) := h2c
            _ = Real.cos (((b + a : ℕ) : ℝ) * Real.pi * t) +
                  Real.cos (((b - a : ℕ) : ℝ) * Real.pi * t) := by rw [hadd, hsub]; ring
        simp_rw [hprod]
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
          integral_cos_nat_mul_pi (by omega), integral_cos_nat_mul_pi (by omega), add_zero]

private theorem orthogonal_range_cosVec_eq_bot :
    (Submodule.span ℝ (Set.range cosVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hperp (k : ℕ) : ⟪cosVec k, g⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
  let μ₀₁ := volume.restrict (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1)))
  let mp := measurePreserving_coordEquiv1_symm_restrict 0 1
  let g₀ : ℝ → ℝ := fun t ↦ g (coordEquiv1.symm t)
  have hg₀_memLp : MemLp g₀ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (Lp.memLp g).comp_measurePreserving mp
  have hg₀_cos (k : ℕ) : ∫ t in (0 : ℝ)..1, cosFun k t * g₀ t = 0 := by
    have h0 := hperp k
    rw [L2.inner_def] at h0
    have h1 : (∫ t in (0 : ℝ)..1, cosFun k t * g₀ t) =
        ∫ x in (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1))), ⟪cosVec k x, g x⟫_ℝ := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← mp.integral_comp coordEquiv1.symm.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae ?_
      filter_upwards [mp.quasiMeasurePreserving.ae (coeFn_cosVec k)] with t ht
      rw [ht]
      simp only [cosMode, g₀, coordEquiv1_symm_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    exact h1.trans h0
  let F : ℝ → ℂ := fun t ↦ if 0 < t then (g₀ t : ℂ) else (g₀ (-t) : ℂ)
  have hIoc_union : Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hg₀C : MemLp (fun t : ℝ ↦ (g₀ t : ℂ)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Complex.ofRealCLM.comp_memLp' hg₀_memLp
  have hF_memLp : MemLp F 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    rw [hIoc_union, Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    refine MemLp.add_measure ?_ ?_
    · refine (hg₀C.comp_measurePreserving measurePreserving_neg_Ioc_Ioo).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [F, not_lt.mpr ht.2]
    · rw [restrict_Ioc_eq_Ioo_zero_one]
      refine hg₀C.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp [F, ht.1]
  have hT2 : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let F_circ : AddCircle (2 : ℝ) → ℂ := AddCircle.liftIoc (2 : ℝ) (-1) F
  have hF1 : MemLp F 2 (volume.restrict (Set.Ioc (-1 : ℝ) (-1 + 2))) := by
    convert hF_memLp using 2; norm_num
  have hF_circ_memLp : MemLp F_circ 2 (@AddCircle.haarAddCircle 2 hT2) :=
    hF1.memLp_liftIoc.haarAddCircle
  let F_Lp : Lp ℂ 2 (@AddCircle.haarAddCircle 2 hT2) := hF_circ_memLp.toLp F_circ
  have hrepr0 (n : ℤ) : (@AddCircle.fourierBasis 2 hT2).repr F_Lp n = 0 := by
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_congr_ae hF_circ_memLp.coeFn_toLp,
      show F_circ = AddCircle.liftIoc (2 : ℝ) (-1) F from rfl]
    have hlift : AddCircle.fourierCoeff (AddCircle.liftIoc (2 : ℝ) (-1) F) n =
        AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) F n := by
      convert AddCircle.fourierCoeff_liftIoc_eq (T := 2) (a := -1) F n using 2; norm_num
    rw [hlift, AddCircle.fourierCoeffOn_eq_integral]
    suffices hint0 : ∫ t in (-1 : ℝ)..1, AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) • F t = 0 by
      have heq2 : (∫ x in (-1 : ℝ)..1,
          AddCircle.fourier (-n) (x : AddCircle (1 - -1 : ℝ)) • F x) =
          ∫ t in (-1 : ℝ)..1, AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) • F t := by
        congr 1; norm_num
      rw [heq2, hint0, smul_zero]
    have hint_F : IntervalIntegrable (fun t : ℝ ↦
        AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) • F t) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact (hF_memLp.integrable one_le_two).bdd_smul 1
        ((map_continuous (AddCircle.fourier (-n))).comp
          (AddCircle.continuous_mk' 2)).aestronglyMeasurable
        (.of_forall fun _ ↦ by
          dsimp only [Function.comp_apply]; rw [AddCircle.fourier_apply, Circle.norm_coe])
    have hsub_l : Set.uIcc (-1 : ℝ) 0 ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num)
    have hsub_r : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hint_F.mono_set hsub_l) (hint_F.mono_set hsub_r)]
    have hleft : (∫ t in (-1 : ℝ)..0, AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) • F t) =
        ∫ t in (0 : ℝ)..1, AddCircle.fourier n (t : AddCircle (2 : ℝ)) * (g₀ t : ℂ) := by
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, show (0 : ℝ) = -(0 : ℝ) by norm_num,
        ← intervalIntegral.integral_comp_neg, neg_zero]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hneg_nlt : ¬ (0 < -t) := by linarith [ht.1]
      simp only [F, hneg_nlt, ↓reduceIte, neg_neg, smul_eq_mul, AddCircle.fourier_coe_apply,
        Int.cast_neg]
      congr 2; push_cast; ring
    have hright : (∫ t in (0 : ℝ)..1, AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) • F t) =
        ∫ t in (0 : ℝ)..1, AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) * (g₀ t : ℂ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp [F, ht.1, smul_eq_mul]
    rw [hleft, hright]
    have hint_fourier (m : ℤ) : IntervalIntegrable (fun t : ℝ ↦
        AddCircle.fourier m (t : AddCircle (2 : ℝ)) * (g₀ t : ℂ)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
        restrict_Ioc_eq_Ioo_zero_one]
      exact (hg₀C.integrable one_le_two).bdd_smul 1
        ((map_continuous (AddCircle.fourier m)).comp
          (AddCircle.continuous_mk' 2)).aestronglyMeasurable
        (.of_forall fun _ ↦ by
          dsimp only [Function.comp_apply]; rw [AddCircle.fourier_apply, Circle.norm_coe])
    rw [← intervalIntegral.integral_add (hint_fourier n) (hint_fourier (-n))]
    have hcos_id : ∀ t : ℝ,
        AddCircle.fourier n (t : AddCircle (2 : ℝ)) * (g₀ t : ℂ) +
          AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) * (g₀ t : ℂ) =
        ((2 * Real.cos ((n.natAbs : ℝ) * Real.pi * t) * g₀ t : ℝ) : ℂ) := fun t ↦ by
      have hexp : AddCircle.fourier n (t : AddCircle (2 : ℝ)) +
            AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) =
          ((2 * Real.cos ((n : ℝ) * Real.pi * t) : ℝ) : ℂ) := by
        simp only [AddCircle.fourier_coe_apply, Int.cast_neg]
        have ha : (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / (2 : ℝ) =
            (((n : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have hb : (2 : ℂ) * Real.pi * Complex.I * -(n : ℂ) * (t : ℂ) / (2 : ℝ) =
            (-(((n : ℝ) * Real.pi * t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [ha, hb, ← Complex.two_cos, ← Complex.ofReal_cos]; push_cast; ring
      have hnat : Real.cos ((n : ℝ) * Real.pi * t) = Real.cos ((n.natAbs : ℝ) * Real.pi * t) := by
        obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
        · simp
        · simp [Real.cos_neg]
      calc AddCircle.fourier n (t : AddCircle (2 : ℝ)) * (g₀ t : ℂ) +
            AddCircle.fourier (-n) (t : AddCircle (2 : ℝ)) * (g₀ t : ℂ)
          = (AddCircle.fourier n (t : AddCircle (2 : ℝ)) +
              AddCircle.fourier (-n) (t : AddCircle (2 : ℝ))) *
              (g₀ t : ℂ) := by ring
        _ = ((2 * Real.cos ((n : ℝ) * Real.pi * t) : ℝ) : ℂ) * (g₀ t : ℂ) := by rw [hexp]
        _ = ((2 * Real.cos ((n.natAbs : ℝ) * Real.pi * t) * g₀ t : ℝ) : ℂ) := by
            push_cast [hnat]; ring
    simp_rw [hcos_id]
    rw [intervalIntegral.integral_ofReal]
    congr 1
    by_cases hn0 : n.natAbs = 0
    · simp only [hn0, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
      simp_rw [show ∀ t : ℝ, 2 * g₀ t = 2 * (cosFun 0 t * g₀ t) from fun t ↦ by simp [cosFun]]
      rw [intervalIntegral.integral_const_mul, hg₀_cos 0, mul_zero]
    · have hsqrt : ∀ t : ℝ,
          2 * Real.cos ((n.natAbs : ℝ) * Real.pi * t) * g₀ t =
          Real.sqrt 2 * (cosFun n.natAbs t * g₀ t) := fun t ↦ by
        simp only [cosFun, hn0, ↓reduceIte]
        calc 2 * Real.cos ((n.natAbs : ℝ) * Real.pi * t) * g₀ t
            = (Real.sqrt 2 ^ 2) * Real.cos ((n.natAbs : ℝ) * Real.pi * t) * g₀ t := by
              rw [Real.sq_sqrt (by norm_num)]
          _ = Real.sqrt 2 * (Real.sqrt 2 * Real.cos ((n.natAbs : ℝ) * Real.pi * t) * g₀ t) := by
              ring
      simp_rw [hsqrt]
      rw [intervalIntegral.integral_const_mul, hg₀_cos n.natAbs, mul_zero]
  have hF_Lp0 : F_Lp = 0 :=
    (@AddCircle.fourierBasis 2 hT2).repr.injective (by ext n; simp [hrepr0 n])
  have hF_ae0 : F_circ =ᵐ[@AddCircle.haarAddCircle 2 hT2] 0 := by
    have h1 := hF_circ_memLp.coeFn_toLp
    rw [show hF_circ_memLp.toLp F_circ = F_Lp from rfl, hF_Lp0] at h1
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 (@AddCircle.haarAddCircle 2 hT2)] with z hz1 hz2
    exact hz1.symm.trans hz2
  have hF_ae_vol : F_circ =ᵐ[(volume : Measure (AddCircle (2 : ℝ)))] 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := 2)]
    exact Measure.ae_smul_measure hF_ae0 _
  have hF_Ioc0 : ∀ᵐ t ∂volume.restrict (Set.Ioc (-1 : ℝ) 1), F t = 0 := by
    have h1_eq : (-1 : ℝ) + 2 = 1 := by norm_num
    have h2 := (AddCircle.measurePreserving_mk 2 (-1)).quasiMeasurePreserving.ae hF_ae_vol
    rw [h1_eq] at h2
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with t ht1 ht2
    dsimp only [F_circ, Pi.zero_apply] at ht1
    have ht2' : t ∈ Set.Ioc (-1 : ℝ) (-1 + 2) := ⟨ht2.1, h1_eq.symm ▸ ht2.2⟩
    rwa [AddCircle.liftIoc_coe_apply ht2'] at ht1
  have hg₀_ae0 : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), g₀ t = 0 := by
    have hsub_oo : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc (-1 : ℝ) 1 :=
      Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left (by norm_num))
    filter_upwards [ae_mono (Measure.restrict_mono hsub_oo le_rfl)
      hF_Ioc0, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2
    simp only [F, ht2.1, ↓reduceIte, Complex.ofReal_eq_zero] at ht1
    exact ht1
  refine Lp.ext ?_
  have hg_ae := (measurePreserving_coordEquiv1_restrict 0 1).quasiMeasurePreserving.ae hg₀_ae0
  filter_upwards [hg_ae, Lp.coeFn_zero ℝ 2 μ₀₁] with x hx1 hx2
  dsimp only [g₀] at hx1
  rw [coordEquiv1.symm_apply_apply] at hx1
  exact hx1.trans hx2.symm

/-- Explicit `L²((0, 1))` cosine orthonormal Hilbert basis. -/
private def cosHilbertBasis :
    HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1))))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_cosVec orthogonal_range_cosVec_eq_bot

private theorem cosHilbertBasis_apply (k : ℕ) :
    cosHilbertBasis k = cosVec k := by
  simp [cosHilbertBasis, HilbertBasis.mkOfOrthogonalEqBot]

/-- Dominated convergence for truncations on `(ε n, 1 - ε n]` as `ε n → 0⁺`. -/
private theorem tendsto_Ioc_eps_indicator {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioo 0 1) volume)
    {w : ℝ → ℝ} (hw_cont : Continuous w) {C : ℝ} (hC : 0 ≤ C) (hw_bd : ∀ t, |w t| ≤ C)
    {ε : ℕ → ℝ} (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        (Set.Ioc (ε n) (1 - ε n)).indicator (fun t ↦ w t * g t) t)
      atTop (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, w t * g t)) := by
  have h1mε_tend : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hε_tend
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ C * |g t|)
    (.of_forall fun n ↦ (hg_int.bdd_mul hw_cont.aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hw_bd t)).aestronglyMeasurable.indicator
      measurableSet_Ioc)
    (.of_forall fun n ↦ .of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Ioc (ε n) (1 - ε n)
      · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bd t) (abs_nonneg _)
      · rw [Set.indicator_of_notMem ht, norm_zero]
        exact mul_nonneg hC (abs_nonneg _))
    (hg_int.abs.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hev : ∀ᶠ n in atTop, t ∈ Set.Ioc (ε n) (1 - ε n) := by
    have h1 : ∀ᶠ n in atTop, ε n < t := (tendsto_order.mp hε_tend).2 t ht.1
    have h2 : ∀ᶠ n in atTop, t < 1 - ε n := (tendsto_order.mp h1mε_tend).1 t ht.2
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1, hn2.le⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  rw [Set.indicator_of_mem hn]

/-- Sobolev weak Neumann eigenfunctions on `(0, 1)` corresponding to `cosHilbertBasis`. -/
private theorem exists_cosEigvec_unit (k : ℕ) :
    ∃ u : TauCeti.W1p volume (intervalOpen 0 1) 2,
      TauCeti.W1p.value u = cosHilbertBasis k ∧
      ∀ v : TauCeti.W1p volume (intervalOpen 0 1) 2,
        TauCeti.PDE.neumannDirichletBilin (intervalOpen 0 1) u v =
          ((k : ℝ) * Real.pi) ^ 2 * TauCeti.PDE.neumannL2Bilin (intervalOpen 0 1) u v := by
  let I₀₁ := intervalOpen 0 1
  let μ₀₁ := volume.restrict (I₀₁ : Set (EuclideanSpace ℝ (Fin 1)))
  let mp := measurePreserving_coordEquiv1_symm_restrict 0 1
  obtain ⟨u, huv, hug⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := I₀₁) (p := 2) isOpen_univ
    ((contDiff_cosMode k).of_le le_top).contDiffOn
    (isCompact_closure_intervalOpen 0 1) subset_closure (Set.subset_univ _)
  have hval : TauCeti.W1p.value u = cosHilbertBasis k := by
    rw [cosHilbertBasis_apply]
    refine Lp.ext ?_
    filter_upwards [huv, coeFn_cosVec k] with x hx1 hx2
    exact hx1.trans hx2.symm
  refine ⟨u, hval, fun v ↦ ?_⟩
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient (cosMode k) x =
        coordEquiv1.symm (deriv (cosFun k) (x.ofLp 0)) := fun x ↦ by
    have hd : HasDerivAt (cosFun k) (deriv (cosFun k) (x.ofLp 0)) (x.ofLp 0) :=
      ((contDiff_cosFun k).differentiable (by simp)).differentiableAt.hasDerivAt
    have hfd : HasFDerivAt (cosMode k)
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (cosFun k) (x.ofLp 0))
          ∘SL coordEquiv1.toContinuousLinearMap) x :=
      hd.hasFDerivAt.comp x coordEquiv1.hasFDerivAt
    have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (coordEquiv1.symm (deriv (cosFun k) (x.ofLp 0))) =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv (cosFun k) (x.ofLp 0))
          ∘SL coordEquiv1.toContinuousLinearMap := by
      ext y
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, coordEquiv1_symm_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial,
        LinearMap.coe_toContinuousLinearMap']
      change y.ofLp 0 * deriv (cosFun k) (x.ofLp 0) = y.ofLp 0 * deriv (cosFun k) (x.ofLp 0)
      rfl
    exact HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hclm ▸ hfd))
  by_cases hk0 : k = 0
  · subst hk0
    have hgrad0 : TauCeti.W1p.gradient u = 0 := by
      refine Lp.ext ?_
      filter_upwards [hug, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 μ₀₁] with x hx1 hx2
      rw [hx1, hgrad_eq]
      have : deriv (cosFun 0) (x.ofLp 0) = 0 := by
        rw [show cosFun 0 = fun _ ↦ (1 : ℝ) from funext fun _ ↦ rfl, deriv_const]
      rw [this, map_zero, hx2, Pi.zero_apply]
    simp [TauCeti.PDE.neumannDirichletBilin_apply, hgrad0]
  · let μk : ℝ := ((k : ℝ) * Real.pi) ^ 2
    let L : TauCeti.W1p volume I₀₁ 2 →L[ℝ] ℝ :=
      (innerSL ℝ (TauCeti.W1p.gradient u)).comp TauCeti.W1p.gradient -
        μk • ((innerSL ℝ (TauCeti.W1p.value u)).comp TauCeti.W1p.value)
    suffices hL0 : L v = 0 by
      simp only [L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_eq_mul] at hL0
      simp only [TauCeti.PDE.neumannDirichletBilin_apply, TauCeti.PDE.neumannL2Bilin_apply]
      linarith
    exact closure_minimal (fun (w' : TauCeti.Wkp volume I₀₁ 2 1) hw' ↦ by
      obtain ⟨f, hf, hwf⟩ := hw'
      rw [TauCeti.Wkp.value_one] at hwf
      let w1 : TauCeti.W1p volume I₀₁ 2 := w'
      have hf1 : ContDiffOn ℝ 1 f I₀₁ := hf.of_le (by simp)
      have hfd_on : ∀ x ∈ (I₀₁ : Set _), DifferentiableAt ℝ f x := fun x hx ↦
        (hf1.differentiableOn one_ne_zero x hx).differentiableAt (I₀₁.isOpen.mem_nhds hx)
      have hgrad_w1 : ∀ᵐ x ∂μ₀₁, innerSL ℝ (TauCeti.W1p.gradient w1 x) = fderiv ℝ f x :=
        ((TauCeti.W1p.hasWeakFDerivOn w1).congr_ae hwf).ae_eq_fderiv
          ((hf1.continuousOn_fderiv_of_isOpen I₀₁.isOpen le_rfl).locallyIntegrableOn
            I₀₁.isOpen.measurableSet) hfd_on
      let φ : ℝ → ℝ := fun t ↦ f (coordEquiv1.symm t)
      let ψ : ℝ → ℝ := fun t ↦ deriv φ t
      have hφ_cd : ContDiffOn ℝ 1 φ (Set.Ioo 0 1) :=
        hf1.comp coordEquiv1.symm.contDiff.contDiffOn fun t ht ↦ by
          simp [I₀₁, coordEquiv1_symm_apply, mem_intervalOpen_iff, ht.1, ht.2]
      have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦
        ((hφ_cd.differentiableOn one_ne_zero t ht).differentiableAt
          (isOpen_Ioo.mem_nhds ht)).hasDerivAt
      have hφ_memLp : MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ((Lp.memLp (TauCeti.W1p.value w1)).ae_eq hwf).comp_measurePreserving mp
      have hψ_memLp : MemLp ψ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
        have h1 : MemLp (fun t : ℝ ↦
            innerSL ℝ (TauCeti.W1p.gradient w1 (coordEquiv1.symm t)) (coordEquiv1.symm 1)) 2
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
          ((innerSL ℝ (coordEquiv1.symm 1)).comp_memLp'
            ((Lp.memLp (TauCeti.W1p.gradient w1)).comp_measurePreserving mp)).ae_eq
            (.of_forall fun t ↦ by simp [real_inner_comm])
        refine h1.ae_eq ?_
        filter_upwards [mp.quasiMeasurePreserving.ae hgrad_w1,
          ae_restrict_mem measurableSet_Ioo] with t hgt ht
        have hd1 : HasDerivAt (fun s : ℝ ↦ coordEquiv1.symm s) (coordEquiv1.symm 1) t := by
          simpa using (coordEquiv1.symm.hasFDerivAt (x := t)).hasDerivAt
        have hx_mem : coordEquiv1.symm t ∈ (I₀₁ : Set _) := by
          simp [I₀₁, coordEquiv1_symm_apply, mem_intervalOpen_iff, ht.1, ht.2]
        have hd2 := ((hfd_on _ hx_mem).hasFDerivAt).comp_hasDerivAt t hd1
        exact (congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ T (coordEquiv1.symm 1))
          hgt).trans hd2.deriv.symm
      have hφ_int : IntegrableOn φ (Set.Ioo (0 : ℝ) 1) volume := hφ_memLp.integrable one_le_two
      have hψ_int : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume := hψ_memLp.integrable one_le_two
      let u₁ : ℝ → ℝ := fun t ↦
        -Real.sqrt 2 * ((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * t)
      have hu₁_deriv : ∀ t : ℝ, HasDerivAt u₁ (-μk * cosFun k t) t := fun t ↦ by
        have hd := ((Real.hasDerivAt_sin ((k : ℝ) * Real.pi * t)).comp t
          ((hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi))).const_mul
            (-Real.sqrt 2 * ((k : ℝ) * Real.pi))
        dsimp only [Function.comp_apply, id_eq] at hd
        convert hd using 1
        simp only [cosFun, hk0, ↓reduceIte, μk]; ring
      have hderiv_cosFun : ∀ t : ℝ, deriv (cosFun k) t = u₁ t := fun t ↦ by
        have hd := ((Real.hasDerivAt_cos ((k : ℝ) * Real.pi * t)).comp t
          ((hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi))).const_mul (Real.sqrt 2)
        dsimp only [Function.comp_apply, id_eq] at hd
        have heq : cosFun k = fun s ↦ Real.sqrt 2 * Real.cos ((k : ℝ) * Real.pi * s) :=
          funext fun s ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk0
        rw [heq, hd.deriv]; dsimp only [u₁]; ring
      let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
      have hε_pos (n : ℕ) : 0 < ε n := by positivity
      have hε_half (n : ℕ) : ε n ≤ 1 / 2 := by
        dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hε_tend : Tendsto ε atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr
          fun n ↦ ?_
        dsimp only [Function.comp_apply, ε]; push_cast; ring
      have h1mε_tend : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hε_tend
      let M : ℝ := |φ (1 / 2)| + ∫ t in Set.Ioo (0 : ℝ) 1, |ψ t|
      have hφ_diff_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
          |φ b - φ a| ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |ψ t| := by
        have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
          ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
        have hftc : ∫ t in a..b, ψ t = φ b - φ a :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hφ_deriv t (hsub (Set.uIcc_of_le hab ▸ ht)))
            (hψ_int.mono_set (Set.uIcc_of_le hab ▸ hsub)).intervalIntegrable
        rw [← hftc, intervalIntegral.integral_of_le hab]
        exact abs_integral_le_integral_abs.trans
          (setIntegral_mono_set hψ_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun t ht ↦ hsub ⟨ht.1.le, ht.2⟩))
      have hφ_bd_left (n : ℕ) : |φ (ε n)| ≤ M := by
        have h1 := hφ_diff_le (ε n) (1 / 2) (hε_pos n) (hε_half n) (by norm_num)
        have h2 : |φ (ε n)| ≤ |φ (1 / 2)| + |φ (1 / 2) - φ (ε n)| := by
          rw [abs_sub_comm (φ (1 / 2)) (φ (ε n)), add_comm]
          simpa using abs_sub_le (φ (ε n)) (φ (1 / 2)) 0
        linarith
      have hφ_bd_right (n : ℕ) : |φ (1 - ε n)| ≤ M := by
        have h1 := hφ_diff_le (1 / 2) (1 - ε n) (by norm_num) (by linarith [hε_half n])
          (by linarith [hε_pos n])
        have h2 : |φ (1 - ε n)| ≤ |φ (1 / 2)| + |φ (1 - ε n) - φ (1 / 2)| := by
          simpa using abs_add_le (φ (1 / 2)) (φ (1 - ε n) - φ (1 / 2))
        linarith
      have hu₁_cont : Continuous u₁ :=
        continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      have hbnd_left : Tendsto (fun n ↦ u₁ (ε n) * φ (ε n)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n ↦ |u₁ (ε n)| * M) (fun n ↦ ?_) ?_
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hφ_bd_left n) (abs_nonneg _)
        · have hlim : Tendsto (fun n ↦ |u₁ (ε n)| * M) atTop (𝓝 (|u₁ 0| * M)) :=
            ((continuous_abs.comp hu₁_cont).tendsto 0 |>.comp hε_tend).mul tendsto_const_nhds
          simpa [u₁] using hlim
      have hbnd_right : Tendsto (fun n ↦ u₁ (1 - ε n) * φ (1 - ε n)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n ↦ |u₁ (1 - ε n)| * M) (fun n ↦ ?_) ?_
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hφ_bd_right n) (abs_nonneg _)
        · have hlim : Tendsto (fun n ↦ |u₁ (1 - ε n)| * M) atTop (𝓝 (|u₁ 1| * M)) :=
            ((continuous_abs.comp hu₁_cont).tendsto 1 |>.comp h1mε_tend).mul tendsto_const_nhds
          simpa [u₁, Real.sin_nat_mul_pi] using hlim
      have hibp_n (n : ℕ) :
          (∫ t in Set.Ioo (0 : ℝ) 1, (Set.Ioc (ε n) (1 - ε n)).indicator (fun t ↦ u₁ t * ψ t) t) =
            (u₁ (1 - ε n) * φ (1 - ε n) - u₁ (ε n) * φ (ε n)) +
              μk * ∫ t in Set.Ioo (0 : ℝ) 1,
                (Set.Ioc (ε n) (1 - ε n)).indicator (fun t ↦ cosFun k t * φ t) t := by
        have hab : ε n ≤ 1 - ε n := by linarith [hε_half n]
        have hsub_oo : Set.Ioc (ε n) (1 - ε n) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
          ⟨lt_of_lt_of_le (hε_pos n) ht.1.le, lt_of_le_of_lt ht.2 (by linarith [hε_pos n])⟩
        have hsub_uIcc : Set.uIcc (ε n) (1 - ε n) ⊆ Set.Ioo (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le hab]
          exact fun t ht ↦
            ⟨lt_of_lt_of_le (hε_pos n) ht.1, lt_of_le_of_lt ht.2 (by linarith [hε_pos n])⟩
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr hsub_oo, ← intervalIntegral.integral_of_le hab,
          integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr hsub_oo, ← intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ ↦ hu₁_deriv t)
            (fun t ht ↦ hφ_deriv t (hsub_uIcc ht))
            ((continuous_const.mul (contDiff_cosFun k).continuous).intervalIntegrable
              (ε n) (1 - ε n))
            (hψ_int.mono_set hsub_uIcc).intervalIntegrable]
        have hneg_pull : (∫ t in ε n..(1 - ε n), -μk * cosFun k t * φ t) =
            -μk * ∫ t in ε n..(1 - ε n), cosFun k t * φ t := by
          simp_rw [show ∀ t, -μk * cosFun k t * φ t = (-μk) * (cosFun k t * φ t)
            from fun _ ↦ by ring]
          exact intervalIntegral.integral_const_mul _ _
        rw [hneg_pull]; ring
      have hC_u₁ : 0 ≤ Real.sqrt 2 * ((k : ℝ) * Real.pi) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)
      have htend_lhs := tendsto_Ioc_eps_indicator hψ_int hu₁_cont hC_u₁
        (fun t ↦ by
          dsimp only [u₁]
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)]
          exact mul_le_of_le_one_right hC_u₁ (Real.abs_sin_le_one _)) hε_tend
      have htend_cos := tendsto_Ioc_eps_indicator hφ_int (contDiff_cosFun k).continuous
        (Real.sqrt_nonneg _)
        (fun t ↦ by
          simp only [cosFun, hk0, ↓reduceIte, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)) hε_tend
      have htend_rhs :
          Tendsto (fun n ↦ (u₁ (1 - ε n) * φ (1 - ε n) - u₁ (ε n) * φ (ε n)) +
              μk * ∫ t in Set.Ioo (0 : ℝ) 1,
                (Set.Ioc (ε n) (1 - ε n)).indicator (fun t ↦ cosFun k t * φ t) t)
            atTop (𝓝 (μk * ∫ t in Set.Ioo (0 : ℝ) 1, cosFun k t * φ t)) := by
        simpa using (hbnd_right.sub hbnd_left).add (tendsto_const_nhds.mul htend_cos)
      have hint_eq : ∫ t in Set.Ioo (0 : ℝ) 1, u₁ t * ψ t =
          μk * ∫ t in Set.Ioo (0 : ℝ) 1, cosFun k t * φ t :=
        tendsto_nhds_unique (htend_lhs.congr hibp_n) htend_rhs
      have hL_grad : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w1⟫_ℝ =
          ∫ t in Set.Ioo (0 : ℝ) 1, u₁ t * ψ t := by
        rw [L2.inner_def, ← mp.integral_comp coordEquiv1.symm.toHomeomorph.measurableEmbedding]
        refine integral_congr_ae ?_
        filter_upwards [mp.quasiMeasurePreserving.ae hug, mp.quasiMeasurePreserving.ae hgrad_w1,
          ae_restrict_mem measurableSet_Ioo] with t htu htw ht
        rw [htu, hgrad_eq, hderiv_cosFun]
        have hx_mem : coordEquiv1.symm t ∈ (I₀₁ : Set _) := by
          simp [I₀₁, coordEquiv1_symm_apply, mem_intervalOpen_iff, ht.1, ht.2]
        have hd1 : HasDerivAt (fun s : ℝ ↦ coordEquiv1.symm s) (coordEquiv1.symm 1) t := by
          simpa using (coordEquiv1.symm.hasFDerivAt (x := t)).hasDerivAt
        have hpsi : ψ t = fderiv ℝ f (coordEquiv1.symm t) (coordEquiv1.symm 1) :=
          (((hfd_on _ hx_mem).hasFDerivAt).comp_hasDerivAt t hd1).deriv
        have htw_eval : ⟪TauCeti.W1p.gradient w1 (coordEquiv1.symm t), coordEquiv1.symm 1⟫_ℝ =
            fderiv ℝ f (coordEquiv1.symm t) (coordEquiv1.symm 1) :=
          congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ T (coordEquiv1.symm 1)) htw
        have hsmul_symm : coordEquiv1.symm (u₁ t) = u₁ t • coordEquiv1.symm 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        have hcoord0 : (coordEquiv1.symm t).ofLp 0 = t := rfl
        rw [hcoord0, hsmul_symm, real_inner_smul_left, real_inner_comm, htw_eval, ← hpsi]
      have hL_val : ⟪TauCeti.W1p.value u, TauCeti.W1p.value w1⟫_ℝ =
          ∫ t in Set.Ioo (0 : ℝ) 1, cosFun k t * φ t := by
        rw [L2.inner_def, ← mp.integral_comp coordEquiv1.symm.toHomeomorph.measurableEmbedding]
        refine integral_congr_ae ?_
        filter_upwards [mp.quasiMeasurePreserving.ae huv, mp.quasiMeasurePreserving.ae hwf]
          with t htu htw
        rw [htu, htw]
        simp [cosMode, φ, coordEquiv1_symm_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      change L w1 = 0
      simp only [L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_eq_mul, hL_grad, hL_val, hint_eq, sub_self])
      (ContinuousLinearMap.isClosed_ker L)
      (TauCeti.Wkp.dense_contDiffOn_representatives ENNReal.ofNat_ne_top 1 v)

private theorem isCompactOperator_valueL_of_hilbertBasis_unit
    (basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (intervalOpen 0 1 : Set (EuclideanSpace ℝ (Fin 1))))))
    {ν : ℕ → ℝ} (hν_nn : ∀ k, 0 ≤ ν k) (hmono : Monotone ν) (htend : Tendsto ν atTop atTop)
    {eigvec : ℕ → TauCeti.W1p volume (intervalOpen 0 1) 2}
    (hval : ∀ k, TauCeti.W1p.value (eigvec k) = basis k)
    (heig : ∀ k (w : TauCeti.W1p volume (intervalOpen 0 1) 2),
      TauCeti.PDE.neumannDirichletBilin (intervalOpen 0 1) (eigvec k) w =
        ν k * TauCeti.PDE.neumannL2Bilin (intervalOpen 0 1) (eigvec k) w) :
    IsCompactOperator
      (TauCeti.W1p.value (mu := volume) (Omega := intervalOpen 0 1) (p := 2)) := by
  let Ω := intervalOpen 0 1
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))
  let P : ℕ → H →L[ℝ] H := fun N ↦
    ∑ k ∈ Finset.range N, (innerSL ℝ (basis k)).smulRight (basis k)
  let R : ℕ → TauCeti.W1p volume Ω 2 →L[ℝ] H := fun N ↦
    (P N).comp (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2))
  have hR_compact (N : ℕ) : IsCompactOperator (R N) := by
    have hsub : LinearMap.range (R N : TauCeti.W1p volume Ω 2 →ₗ[ℝ] H) ≤
        Submodule.span ℝ (basis '' (Finset.range N : Set ℕ)) := by
      rintro _ ⟨v, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    have : Module.Finite ℝ (Submodule.span ℝ (basis '' (Finset.range N : Set ℕ))) :=
      Module.Finite.span_of_finite ℝ ((Finset.finite_toSet _).image basis)
    exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp
      (Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)))
  have hnorm_le (N : ℕ) (hνN : 0 < ν N) :
      ‖TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2) - R N‖ ≤ (Real.sqrt (ν N))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let sN : TauCeti.W1p volume Ω 2 :=
      ∑ k ∈ Finset.range N, ⟪basis k, TauCeti.W1p.value v⟫_ℝ • eigvec k
    have hval_sN : TauCeti.W1p.value sN =
        ∑ k ∈ Finset.range N, ⟪basis k, TauCeti.W1p.value v⟫_ℝ • basis k := by
      simp only [sN, map_sum, map_smul, hval]
    have hval_diff : (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2) - R N) v =
        TauCeti.W1p.value (v - sN) := by
      simp only [sub_apply, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [map_sub, hval_sN]
    have hortho (i : ℕ) (hi : i < N) : ⟪basis i, TauCeti.W1p.value (v - sN)⟫_ℝ = 0 := by
      rw [← hval_diff]
      simp only [sub_apply, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right,
        inner_sum, real_inner_smul_right]
      have hsum : (∑ k ∈ Finset.range N, ⟪basis k, TauCeti.W1p.value v⟫_ℝ * ⟪basis i, basis k⟫_ℝ) =
          ⟪basis i, TauCeti.W1p.value v⟫_ℝ := by
        rw [Finset.sum_eq_single i
          (fun k _ hki ↦ by rw [basis.orthonormal.2 (Ne.symm hki), mul_zero])
          (fun h ↦ (h (Finset.mem_range.mpr hi)).elim),
          real_inner_self_eq_norm_sq, basis.orthonormal.1 i, one_pow, mul_one]
      rw [hsum, sub_self]
    have hlow := TauCeti.PDE.mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig N
      (v - sN) hortho
    have hgrad_le : ‖TauCeti.W1p.gradient (v - sN)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hae (i j : ℕ) :
          TauCeti.PDE.neumannDirichletBilin Ω (eigvec i) (eigvec j) = if i = j then ν i else 0 := by
        rw [heig i (eigvec j), TauCeti.PDE.neumannL2Bilin_apply, hval i, hval j]
        by_cases hij : i = j
        · subst hij; simp [basis.orthonormal.1 i]
        · simp [hij, basis.orthonormal.2 hij]
      have hsNv : TauCeti.PDE.neumannDirichletBilin Ω sN v =
          ∑ k ∈ Finset.range N, ν k * ⟪basis k, TauCeti.W1p.value v⟫_ℝ ^ 2 := by
        simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [heig, TauCeti.PDE.neumannL2Bilin_apply, hval]; ring
      have hsNsN : TauCeti.PDE.neumannDirichletBilin Ω sN sN =
          ∑ k ∈ Finset.range N, ν k * ⟪basis k, TauCeti.W1p.value v⟫_ℝ ^ 2 := by
        simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          hae]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk]) (fun h ↦ (h hk).elim)]
        simp; ring
      have h1 : ‖TauCeti.W1p.gradient (v - sN)‖ ^ 2 =
          ‖TauCeti.W1p.gradient v‖ ^ 2 -
            ∑ k ∈ Finset.range N, ν k * ⟪basis k, TauCeti.W1p.value v⟫_ℝ ^ 2 := by
        rw [← TauCeti.PDE.neumannDirichletBilin_self]
        simp only [map_sub, LinearMap.sub_apply, TauCeti.PDE.neumannDirichletBilin_self,
          (TauCeti.PDE.neumannDirichletBilin_symm _).eq v sN, hsNv, hsNsN]
        ring
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ν k * ⟪basis k, TauCeti.W1p.value v⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_nn k) (sq_nonneg _)
      have hv_sq : ‖TauCeti.W1p.gradient v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        linarith [sq_nonneg ‖TauCeti.W1p.value v‖]
      linarith
    have hsq : ‖TauCeti.W1p.value (v - sN)‖ ^ 2 ≤ ((Real.sqrt (ν N))⁻¹ * ‖v‖) ^ 2 := by
      have hdiv := (le_div_iff₀' hνN).mpr (hlow.trans hgrad_le)
      calc ‖TauCeti.W1p.value (v - sN)‖ ^ 2 ≤ ‖v‖ ^ 2 / ν N := hdiv
        _ = ((Real.sqrt (ν N))⁻¹ * ‖v‖) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hνN.le, div_eq_inv_mul]
    rw [hval_diff]
    exact le_of_sq_le_sq hsq (by positivity)
  have htend_R :
      Tendsto R atTop (𝓝 (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp htend))
    filter_upwards [tendsto_atTop.mp htend 1] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev]
    exact hnorm_le N (by linarith)
  exact isCompactOperator_of_tendsto htend_R (.of_forall hR_compact)

private theorem spectrum_intervalOpen_unit :
    IsCompactOperator
        (TauCeti.W1p.value (mu := volume) (Omega := intervalOpen 0 1) (p := 2)) ∧
      (∀ k : ℕ,
        TauCeti.PDE.neumannEigenvalue (intervalOpen 0 1) k = ((k : ℝ) * Real.pi) ^ 2) ∧
      (∀ lam : ℝ, TauCeti.PDE.neumannCounting (intervalOpen 0 1) lam =
        ({k : ℕ | ((k : ℝ) * Real.pi) ^ 2 < lam}).ncard) := by
  let μ : ℕ → ℝ := fun k ↦ ((k : ℝ) * Real.pi) ^ 2
  have hmono : Monotone μ := fun i j hij ↦
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) Real.pi_pos.le) 2
  have htend : Tendsto μ atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
  choose eigvec hval heig using exists_cosEigvec_unit
  have hspec := TauCeti.PDE.neumannEigenvalue_and_counting_of_hilbertBasis hmono htend hval heig
  exact ⟨isCompactOperator_valueL_of_hilbertBasis_unit cosHilbertBasis (fun _ ↦ sq_nonneg _) hmono
      htend hval heig,
    hspec.1, fun lam ↦ (hspec.2 lam).2⟩

private theorem intervalOpen_eq_mapOpen_scaleOpen {a b : ℝ} (hab : a < b) :
    intervalOpen a b =
      TauCeti.PDE.mapOpen (AffineIsometryEquiv.vaddConst ℝ (coordEquiv1.symm a))
        (TauCeti.PDE.scaleOpen (b - a) (sub_pos.mpr hab) (intervalOpen 0 1)) := by
  ext x
  simp only [TauCeti.PDE.coe_mapOpen, TauCeti.PDE.coe_scaleOpen, Set.mem_image,
    AffineIsometryEquiv.coe_vaddConst, vadd_eq_add]
  rw [SetLike.mem_coe, mem_intervalOpen_iff]
  constructor
  · rintro ⟨ha, hb⟩
    let y : EuclideanSpace ℝ (Fin 1) := coordEquiv1.symm ((x.ofLp 0 - a) / (b - a))
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨(b - a) • y, ⟨y, ?_, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, mem_intervalOpen_iff]
      simp [y, coordEquiv1_symm_apply, div_pos (sub_pos.mpr ha) hba,
        (div_lt_one hba).mpr (sub_lt_sub_right hb a)]
    · apply WithLp.ofLp_injective
      ext i; fin_cases i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, y,
        coordEquiv1_symm_apply]
      change (b - a) * ((x.ofLp 0 - a) / (b - a)) + a = x.ofLp 0
      field_simp [hba.ne']; ring
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_intervalOpen_iff] at hy
    have hba : 0 < b - a := sub_pos.mpr hab
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      coordEquiv1_symm_apply]
    change a < (b - a) * y.ofLp 0 + a ∧ (b - a) * y.ofLp 0 + a < b
    constructor <;> nlinarith

/-- Compactness of the Sobolev embedding `W^{1,2}((a, b)) ↪ L²((a, b))` for every `a < b`. -/
theorem isCompactOperator_valueL_intervalOpen {a b : ℝ} (hab : a < b) :
    IsCompactOperator (TauCeti.W1p.value (mu := volume) (Omega := intervalOpen a b) (p := 2)) := by
  rw [intervalOpen_eq_mapOpen_scaleOpen hab]
  exact TauCeti.PDE.isCompactOperator_valueL_mapOpen _
    (TauCeti.PDE.isCompactOperator_valueL_scaleOpen (b - a) (sub_pos.mpr hab)
      spectrum_intervalOpen_unit.1)

/-- The `k`-th (`0`-indexed) variational Neumann eigenvalue of `(a, b)` (`a < b`) equals
`(k π / (b - a))²`. -/
theorem neumannEigenvalue_intervalOpen {a b : ℝ} (hab : a < b) (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue (intervalOpen a b) k = ((k : ℝ) * Real.pi / (b - a)) ^ 2 := by
  rw [intervalOpen_eq_mapOpen_scaleOpen hab, TauCeti.PDE.neumannEigenvalue_mapOpen,
    TauCeti.PDE.neumannEigenvalue_scaleOpen, spectrum_intervalOpen_unit.2.1 k, div_pow]

/-- The variational Neumann counting function of `(a, b)` (`a < b`) equals the number of
`k ∈ ℕ` with `(k π / (b - a))² < λ`. -/
theorem neumannCounting_intervalOpen {a b : ℝ} (hab : a < b) (lam : ℝ) :
    TauCeti.PDE.neumannCounting (intervalOpen a b) lam =
      ({k : ℕ | ((k : ℝ) * Real.pi / (b - a)) ^ 2 < lam}).ncard := by
  rw [intervalOpen_eq_mapOpen_scaleOpen hab, TauCeti.PDE.neumannCounting_mapOpen,
    TauCeti.PDE.neumannCounting_scaleOpen, spectrum_intervalOpen_unit.2.2]
  have hba2 : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, div_pow, div_lt_iff₀ hba2, mul_comm lam]

end Interval

/-! ### Section 2: Two-Dimensional Open Rectangle and Explicit Low Eigenvalues -/

section Rectangle

/-- The two-dimensional open rectangle `(a₁, b₁) × (a₂, b₂)` viewed as an open subset of
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def rectangleOpen (a₁ b₁ a₂ b₂ : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.prodOpen (intervalOpen a₁ b₁) (intervalOpen a₂ b₂)

/-- Definitional unfolding of `rectangleOpen`. -/
theorem rectangleOpen_def (a₁ b₁ a₂ b₂ : ℝ) :
    rectangleOpen a₁ b₁ a₂ b₂ = TauCeti.PDE.prodOpen (intervalOpen a₁ b₁) (intervalOpen a₂ b₂) :=
  rfl

@[simp, grind =]
theorem mem_rectangleOpen_iff (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectangleOpen a₁ b₁ a₂ b₂ ↔
      a₁ < x.ofLp 0 ∧ x.ofLp 0 < b₁ ∧ a₂ < x.ofLp 1 ∧ x.ofLp 1 < b₂ := by
  rw [rectangleOpen, TauCeti.PDE.mem_prodOpen_iff, mem_intervalOpen_iff, mem_intervalOpen_iff]
  have h0 : ((TauCeti.PDE.euclideanAppendEquiv 1 1).symm x).ofLp.1.ofLp 0 = x.ofLp 0 := rfl
  have h1 : ((TauCeti.PDE.euclideanAppendEquiv 1 1).symm x).ofLp.2.ofLp 0 = x.ofLp 1 := rfl
  rw [h0, h1, and_assoc]

/-- Coercion of `rectangleOpen a₁ b₁ a₂ b₂` to a subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem coe_rectangleOpen (a₁ b₁ a₂ b₂ : ℝ) :
    (rectangleOpen a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) |
        a₁ < x.ofLp 0 ∧ x.ofLp 0 < b₁ ∧ a₂ < x.ofLp 1 ∧ x.ofLp 1 < b₂} := by
  ext x
  exact mem_rectangleOpen_iff a₁ b₁ a₂ b₂ x

/-- A rectangle `(a₁, b₁) × (a₂, b₂)` with `a₁ < b₁` and `a₂ < b₂` is nonempty. -/
theorem nonempty_rectangleOpen {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    (rectangleOpen a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  TauCeti.PDE.nonempty_prodOpen (nonempty_intervalOpen h₁) (nonempty_intervalOpen h₂)

/-- The Lebesgue area of `rectangleOpen a₁ b₁ a₂ b₂` (`a₁ ≤ b₁`) equals
`ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂))`. -/
theorem volume_rectangleOpen {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) :
    volume (rectangleOpen a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  rw [rectangleOpen_def]
  convert TauCeti.PDE.volume_prodOpen (intervalOpen a₁ b₁) (intervalOpen a₂ b₂) using 1
  rw [volume_intervalOpen a₁ b₁, volume_intervalOpen a₂ b₂,
    ENNReal.ofReal_mul (sub_nonneg.mpr h₁)]

/-- Compactness of `W^{1,2}((a₁, b₁) × (a₂, b₂)) ↪ L²((a₁, b₁) × (a₂, b₂))`. -/
theorem isCompactOperator_valueL_rectangleOpen {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    IsCompactOperator
      (TauCeti.W1p.value (mu := volume) (Omega := rectangleOpen a₁ b₁ a₂ b₂) (p := 2)) :=
  TauCeti.PDE.isCompactOperator_valueL_prodOpen le_rfl le_rfl (nonempty_intervalOpen h₁)
    (nonempty_intervalOpen h₂) (isCompactOperator_valueL_intervalOpen h₁)
    (isCompactOperator_valueL_intervalOpen h₂)

private theorem neumannCounting_rectangleOpen {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (lam : ℝ) :
    TauCeti.PDE.neumannCounting (rectangleOpen a₁ b₁ a₂ b₂) lam =
      ({p : ℕ × ℕ |
        (p.1 : ℝ) ^ 2 * (Real.pi ^ 2 / (b₁ - a₁) ^ 2) +
          (p.2 : ℝ) ^ 2 * (Real.pi ^ 2 / (b₂ - a₂) ^ 2) < lam}).ncard := by
  rw [rectangleOpen_def,
    TauCeti.PDE.neumannCounting_prodOpen le_rfl le_rfl (nonempty_intervalOpen h₁)
      (nonempty_intervalOpen h₂) (isCompactOperator_valueL_intervalOpen h₁)
      (isCompactOperator_valueL_intervalOpen h₂) lam]
  congr 1; ext ⟨i, j⟩
  simp only [Set.mem_ofPred_eq, neumannEigenvalue_intervalOpen h₁,
    neumannEigenvalue_intervalOpen h₂, div_pow, mul_pow]
  ring_nf

private theorem finite_rect_sublevel {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (lam : ℝ) :
    {p : ℕ × ℕ | (p.1 : ℝ) ^ 2 * A₁ + (p.2 : ℝ) ^ 2 * A₂ < lam}.Finite := by
  let N : ℕ := Nat.ceil (max lam 0 / min A₁ A₂) + 1
  refine ((Set.finite_le_nat N).prod (Set.finite_le_nat N)).subset ?_
  rintro ⟨i, j⟩ hp; simp only [Set.mem_ofPred_eq] at hp
  have hmin : 0 < min A₁ A₂ := lt_min hA₁ hA₂
  have hN : max lam 0 / min A₁ A₂ ≤ (N : ℝ) := by
    have hceil := Nat.le_ceil (max lam 0 / min A₁ A₂)
    dsimp only [N]; push_cast; linarith
  have hbound : ∀ k : ℕ, (k : ℝ) ^ 2 * min A₁ A₂ < max lam 0 → k ≤ N := fun k hk ↦ by
    have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by omega : 2 ≠ 0) k
    have hk2 : (k : ℝ) * min A₁ A₂ ≤ (k : ℝ) ^ 2 * min A₁ A₂ :=
      mul_le_mul_of_nonneg_right hk1 hmin.le
    exact Nat.cast_le.mp (((le_div_iff₀ hmin).mpr (by linarith)).trans hN)
  refine ⟨hbound i ?_, hbound j ?_⟩ <;>
    nlinarith [min_le_left A₁ A₂, min_le_right A₁ A₂, sq_nonneg (i : ℝ), sq_nonneg (j : ℝ),
      le_max_left lam 0]

/-- The zeroth variational Neumann eigenvalue of a nonempty rectangle is `0`. -/
theorem neumannEigenvalue_rectangleOpen_zero {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    TauCeti.PDE.neumannEigenvalue (rectangleOpen a₁ b₁ a₂ b₂) 0 = 0 :=
  TauCeti.PDE.neumannEigenvalue_zero_eq_zero (nonempty_rectangleOpen h₁ h₂)
    (by rw [volume_rectangleOpen h₁.le]; exact ENNReal.ofReal_lt_top)

/-- For a rectangle `(a₁, b₁) × (a₂, b₂)` with `0 < b₁ - a₁ ≤ b₂ - a₂`, the first positive
Neumann eigenvalue equals `π² / (b₂ - a₂)²`. -/
theorem neumannEigenvalue_rectangleOpen_one {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hle : b₁ - a₁ ≤ b₂ - a₂) :
    TauCeti.PDE.neumannEigenvalue (rectangleOpen a₁ b₁ a₂ b₂) 1 =
      Real.pi ^ 2 / (b₂ - a₂) ^ 2 := by
  let A₁ : ℝ := Real.pi ^ 2 / (b₁ - a₁) ^ 2
  let A₂ : ℝ := Real.pi ^ 2 / (b₂ - a₂) ^ 2
  have hA₁_pos : 0 < A₁ := by dsimp only [A₁]; have := sub_pos.mpr h₁; positivity
  have hA₂_pos : 0 < A₂ := by dsimp only [A₂]; have := sub_pos.mpr h₂; positivity
  have hA₂_le_A₁ : A₂ ≤ A₁ := div_le_div_of_nonneg_left (sq_nonneg _)
    (sq_pos_of_pos (sub_pos.mpr h₁)) (pow_le_pow_left₀ (sub_nonneg.mpr h₁.le) hle 2)
  have hlt_iff (lam : ℝ) :
      TauCeti.PDE.neumannEigenvalue (rectangleOpen a₁ b₁ a₂ b₂) 1 < lam ↔
        2 ≤ ({p : ℕ × ℕ | (p.1 : ℝ) ^ 2 * A₁ + (p.2 : ℝ) ^ 2 * A₂ < lam}).ncard := by
    rw [TauCeti.PDE.neumannEigenvalue_lt_iff (n := 2) (by decide) (nonempty_rectangleOpen h₁ h₂)
      (by convert isCompactOperator_valueL_rectangleOpen h₁ h₂) 1 lam,
      neumannCounting_rectangleOpen h₁ h₂ lam]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun lam hlam ↦ le_of_lt ?_
    rw [hlt_iff lam]
    let T : Finset (ℕ × ℕ) := {(0, 0), (0, 1)}
    have hT_sub : (T : Set (ℕ × ℕ)) ⊆
        {p : ℕ × ℕ | (p.1 : ℝ) ^ 2 * A₁ + (p.2 : ℝ) ^ 2 * A₂ < lam} := by
      intro p hp; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, T] at hp
      rcases hp with rfl | rfl <;> simp only [Set.mem_ofPred_eq, Nat.cast_zero, Nat.cast_one] <;>
        nlinarith
    exact (by rw [Set.ncard_coe_finset]; decide : (2 : ℕ) = (T : Set (ℕ × ℕ)).ncard).trans_le
      (Set.ncard_le_ncard hT_sub (finite_rect_sublevel hA₁_pos hA₂_pos lam))
  · refine not_lt.mp fun hlt ↦ ?_
    rw [hlt_iff A₂] at hlt
    have hsub : {p : ℕ × ℕ | (p.1 : ℝ) ^ 2 * A₁ + (p.2 : ℝ) ^ 2 * A₂ < A₂} ⊆
        ({(0, 0)} : Set (ℕ × ℕ)) := by
      rintro ⟨i, j⟩ hp; simp only [Set.mem_ofPred_eq] at hp
      have hj0 : j = 0 := by
        by_contra hj
        have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
          exact_mod_cast Nat.one_le_pow 2 j (Nat.one_le_iff_ne_zero.mpr hj)
        nlinarith [sq_nonneg (i : ℝ)]
      subst hj0
      have hi0 : i = 0 := by
        by_contra hi
        have : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by
          exact_mod_cast Nat.one_le_pow 2 i (Nat.one_le_iff_ne_zero.mpr hi)
        simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, add_zero] at hp
        nlinarith
      subst hi0; simp
    have hle1 := (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
    omega

/-- For a rectangle `(a₁, b₁) × (a₂, b₂)` with `0 < b₁ - a₁ ≤ b₂ - a₂`, the second positive
Neumann eigenvalue equals `min (π² / (b₁ - a₁)²) (4 π² / (b₂ - a₂)²)`. -/
theorem neumannEigenvalue_rectangleOpen_two {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hle : b₁ - a₁ ≤ b₂ - a₂) :
    TauCeti.PDE.neumannEigenvalue (rectangleOpen a₁ b₁ a₂ b₂) 2 =
      min (Real.pi ^ 2 / (b₁ - a₁) ^ 2) (4 * Real.pi ^ 2 / (b₂ - a₂) ^ 2) := by
  let A₁ : ℝ := Real.pi ^ 2 / (b₁ - a₁) ^ 2
  let A₂ : ℝ := Real.pi ^ 2 / (b₂ - a₂) ^ 2
  have hA₁_pos : 0 < A₁ := by dsimp only [A₁]; have := sub_pos.mpr h₁; positivity
  have hA₂_pos : 0 < A₂ := by dsimp only [A₂]; have := sub_pos.mpr h₂; positivity
  have hA₂_le_A₁ : A₂ ≤ A₁ := div_le_div_of_nonneg_left (sq_nonneg _)
    (sq_pos_of_pos (sub_pos.mpr h₁)) (pow_le_pow_left₀ (sub_nonneg.mpr h₁.le) hle 2)
  rw [show 4 * Real.pi ^ 2 / (b₂ - a₂) ^ 2 = 4 * A₂ by dsimp only [A₂]; ring]
  have hlt_iff (lam : ℝ) :
      TauCeti.PDE.neumannEigenvalue (rectangleOpen a₁ b₁ a₂ b₂) 2 < lam ↔
        3 ≤ ({p : ℕ × ℕ | (p.1 : ℝ) ^ 2 * A₁ + (p.2 : ℝ) ^ 2 * A₂ < lam}).ncard := by
    rw [TauCeti.PDE.neumannEigenvalue_lt_iff (n := 2) (by decide) (nonempty_rectangleOpen h₁ h₂)
      (by convert isCompactOperator_valueL_rectangleOpen h₁ h₂) 2 lam,
      neumannCounting_rectangleOpen h₁ h₂ lam]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun lam hlam ↦ le_of_lt ?_
    rw [hlt_iff lam]
    rcases min_lt_iff.mp hlam with hlam1 | hlam2
    · let T : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0)}
      have hT_sub : (T : Set (ℕ × ℕ)) ⊆
          {p : ℕ × ℕ | (p.1 : ℝ) ^ 2 * A₁ + (p.2 : ℝ) ^ 2 * A₂ < lam} := by
        intro p hp; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, T] at hp
        rcases hp with rfl | rfl | rfl <;>
          simp only [Set.mem_ofPred_eq, Nat.cast_zero, Nat.cast_one] <;> nlinarith
      exact (by rw [Set.ncard_coe_finset]; decide : (3 : ℕ) = (T : Set (ℕ × ℕ)).ncard).trans_le
        (Set.ncard_le_ncard hT_sub (finite_rect_sublevel hA₁_pos hA₂_pos lam))
    · let T : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2)}
      have hT_sub : (T : Set (ℕ × ℕ)) ⊆
          {p : ℕ × ℕ | (p.1 : ℝ) ^ 2 * A₁ + (p.2 : ℝ) ^ 2 * A₂ < lam} := by
        intro p hp; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, T] at hp
        rcases hp with rfl | rfl | rfl <;>
          simp only [Set.mem_ofPred_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> nlinarith
      exact (by rw [Set.ncard_coe_finset]; decide : (3 : ℕ) = (T : Set (ℕ × ℕ)).ncard).trans_le
        (Set.ncard_le_ncard hT_sub (finite_rect_sublevel hA₁_pos hA₂_pos lam))
  · refine not_lt.mp fun hlt ↦ ?_
    rw [hlt_iff (min A₁ (4 * A₂))] at hlt
    let T : Finset (ℕ × ℕ) := {(0, 0), (0, 1)}
    have hsub : {p : ℕ × ℕ | (p.1 : ℝ) ^ 2 * A₁ + (p.2 : ℝ) ^ 2 * A₂ < min A₁ (4 * A₂)} ⊆
        (T : Set (ℕ × ℕ)) := by
      rintro ⟨i, j⟩ hp; simp only [Set.mem_ofPred_eq, lt_min_iff] at hp
      have hi0 : i = 0 := by
        by_contra hi
        have : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by
          exact_mod_cast Nat.one_le_pow 2 i (Nat.one_le_iff_ne_zero.mpr hi)
        nlinarith [sq_nonneg (j : ℝ)]
      subst hi0
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_add] at hp
      have hj_lt2 : j < 2 := by
        by_contra hj2
        have : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left (not_lt.mp hj2) 2
        nlinarith [hp.2]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [T]
    have hle2 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_coe_finset]; decide : (T : Set (ℕ × ℕ)).ncard = 2)
    omega

/-- On a square of side length `ℓ > 0`, the first positive Neumann eigenvalue is `π² / ℓ²`. -/
theorem neumannEigenvalue_squareOpen_one {a₁ b₁ a₂ b₂ ℓ : ℝ} (hℓ : 0 < ℓ)
    (h₁ : b₁ - a₁ = ℓ) (h₂ : b₂ - a₂ = ℓ) :
    TauCeti.PDE.neumannEigenvalue (rectangleOpen a₁ b₁ a₂ b₂) 1 = Real.pi ^ 2 / ℓ ^ 2 := by
  rw [neumannEigenvalue_rectangleOpen_one (by linarith) (by linarith) (by linarith), h₂]

/-- On a square of side length `ℓ > 0`, the second positive Neumann eigenvalue is also `π² / ℓ²`
(so `μ₁` has multiplicity at least two). -/
theorem neumannEigenvalue_squareOpen_two {a₁ b₁ a₂ b₂ ℓ : ℝ} (hℓ : 0 < ℓ)
    (h₁ : b₁ - a₁ = ℓ) (h₂ : b₂ - a₂ = ℓ) :
    TauCeti.PDE.neumannEigenvalue (rectangleOpen a₁ b₁ a₂ b₂) 2 = Real.pi ^ 2 / ℓ ^ 2 := by
  rw [neumannEigenvalue_rectangleOpen_two (by linarith) (by linarith) (by linarith), h₁, h₂]
  have hpos : 0 < Real.pi ^ 2 / ℓ ^ 2 := by positivity
  exact min_eq_left (by calc Real.pi ^ 2 / ℓ ^ 2 ≤ 4 * (Real.pi ^ 2 / ℓ ^ 2) := by linarith
    _ = 4 * Real.pi ^ 2 / ℓ ^ 2 := by ring)

end Rectangle

/-! ### Section 3: Planar Euclidean Perimeter and the Laugesen–Siudeja Conjecture -/

section PlanarPerimeterAndConjecture

/-- The one-dimensional Euclidean Hausdorff perimeter `P(S) = μHE[1](∂S)` of a subset
`S ⊆ ℝ²`. -/
@[expose] def planarPerimeter (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (MeasureTheory.Measure.euclideanHausdorffMeasure 1 (frontier S)).toReal

/-- Definitional unfolding of `planarPerimeter`. -/
theorem planarPerimeter_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    planarPerimeter S = (MeasureTheory.Measure.euclideanHausdorffMeasure 1 (frontier S)).toReal :=
  rfl

/-- Planar perimeter is always nonnegative. -/
theorem planarPerimeter_nonneg (S : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ planarPerimeter S :=
  ENNReal.toReal_nonneg

/-- Planar perimeter is invariant under rigid affine isometries of `ℝ²`. -/
theorem planarPerimeter_image_affineIsometry
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    planarPerimeter (e '' S) = planarPerimeter S := by
  change
    (MeasureTheory.Measure.euclideanHausdorffMeasure 1 (frontier (e.toHomeomorph '' S))).toReal =
      (MeasureTheory.Measure.euclideanHausdorffMeasure 1 (frontier S)).toReal
  rw [← e.toHomeomorph.image_frontier S, MeasureTheory.Measure.euclideanHausdorffMeasure_one]
  exact congrArg ENNReal.toReal
    (e.isometry.hausdorffMeasure_image (Or.inl zero_le_one) (frontier S))

private def segH (y t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, y]

private def segV (x t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, t]

private theorem isometry_segH (y : ℝ) : Isometry (segH y) := by
  rw [isometry_iff_dist_eq]; intro s t
  simp [segH, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private theorem isometry_segV (x : ℝ) : Isometry (segV x) := by
  rw [isometry_iff_dist_eq]; intro s t
  simp [segV, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

private theorem hausdorffMeasure_segH_singleton (y t : ℝ) :
    μH[1] ({segH y t} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  rw [← Set.image_singleton, (isometry_segH y).hausdorffMeasure_image (Or.inl zero_le_one),
    MeasureTheory.hausdorffMeasure_real, Real.volume_singleton]

private theorem closure_rectangleOpen {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    closure (rectangleOpen a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) |
        a₁ ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ b₁ ∧ a₂ ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ b₂} := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun x ↦ (x.ofLp 0, x.ofLp 1)
      invFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      left_inv := fun x ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by cases p; rfl
      continuous_toFun :=
        ((continuous_apply (0 : Fin 2)).comp
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.continuous).prodMk
          ((continuous_apply (1 : Fin 2)).comp
            (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.continuous)
      continuous_invFun := by
        refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
        rw [continuous_pi_iff]; intro i
        fin_cases i <;> [exact continuous_fst; exact continuous_snd] }
  have himg : e '' (rectangleOpen a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, coe_rectangleOpen, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo, e]
    constructor
    · rintro ⟨x, hx, heq⟩; cases heq; exact ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩
    · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩; refine ⟨WithLp.toLp 2 ![u, v], ?_, rfl⟩
      simp [hu1, hu2, hv1, hv2]
  have hcl_img : e '' closure (rectangleOpen a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := by
    rw [e.image_closure, himg, closure_prod_eq, closure_Ioo h₁.ne, closure_Ioo h₂.ne]
  ext x
  rw [← e.injective.mem_set_image, hcl_img]
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
  tauto

/-- The perimeter of a nonempty open rectangle `(a₁, b₁) × (a₂, b₂)` equals
`2 ((b₁ - a₁) + (b₂ - a₂))`. -/
theorem planarPerimeter_rectangleOpen {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    planarPerimeter (rectangleOpen a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      2 * ((b₁ - a₁) + (b₂ - a₂)) := by
  rw [planarPerimeter_def, MeasureTheory.Measure.euclideanHausdorffMeasure_one]
  let R := (rectangleOpen a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
  change (μH[1] (frontier R)).toReal = 2 * ((b₁ - a₁) + (b₂ - a₂))
  have hfr : frontier R =
      (segH a₂ '' Set.Icc a₁ b₁) ∪ (segH b₂ '' Set.Icc a₁ b₁) ∪
        ((segV a₁ '' Set.Icc a₂ b₂) ∪ (segV b₁ '' Set.Icc a₂ b₂)) := by
    rw [(rectangleOpen a₁ b₁ a₂ b₂).isOpen.frontier_eq, closure_rectangleOpen h₁ h₂]
    ext x
    simp only [coe_rectangleOpen, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_image, Set.mem_Icc, segH, segV]
    constructor
    · rintro ⟨⟨hx0a, hx0b, hx1a, hx1b⟩, hnot⟩
      by_cases h1 : x.ofLp 1 = a₂
      · exact Or.inl (Or.inl ⟨x.ofLp 0, ⟨hx0a, hx0b⟩, by
          apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [h1]⟩)
      · by_cases h2 : x.ofLp 1 = b₂
        · exact Or.inl (Or.inr ⟨x.ofLp 0, ⟨hx0a, hx0b⟩, by
            apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [h2]⟩)
        · by_cases h3 : x.ofLp 0 = a₁
          · exact Or.inr (Or.inl ⟨x.ofLp 1, ⟨hx1a, hx1b⟩, by
              apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [h3]⟩)
          · by_cases h4 : x.ofLp 0 = b₁
            · exact Or.inr (Or.inr ⟨x.ofLp 1, ⟨hx1a, hx1b⟩, by
                apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [h4]⟩)
            · exact absurd ⟨lt_of_le_of_ne hx0a (Ne.symm h3), lt_of_le_of_ne hx0b h4,
                lt_of_le_of_ne hx1a (Ne.symm h1), lt_of_le_of_ne hx1b h2⟩ hnot
    · rintro ((⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩) |
        (⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩)) <;>
        simp [ht1, ht2, h₁.le, h₂.le]
  let B := segH a₂ '' Set.Icc a₁ b₁
  let T := segH b₂ '' Set.Icc a₁ b₁
  let L := segV a₁ '' Set.Icc a₂ b₂
  let Ri := segV b₁ '' Set.Icc a₂ b₂
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {segH a₂ a₁} ∪ ({segH a₂ b₁} ∪ ({segH b₂ a₁} ∪ {segH b₂ b₁}))
  have hC_zero : μH[1] C = 0 :=
    measure_union_null (hausdorffMeasure_segH_singleton a₂ a₁)
      (measure_union_null (hausdorffMeasure_segH_singleton a₂ b₁)
        (measure_union_null (hausdorffMeasure_segH_singleton b₂ a₁)
          (hausdorffMeasure_segH_singleton b₂ b₁)))
  have hBT_disj : B ∩ T = ∅ := by
    ext x
    simp only [B, T, Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
    have hy : (segH a₂ t₁).ofLp 1 = (segH b₂ t₂).ofLp 1 := congrArg (fun z ↦ z.ofLp 1) heq.symm
    simp [segH] at hy; linarith
  have hLR_disj : L ∩ Ri = ∅ := by
    ext x
    simp only [L, Ri, Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
    have hx : (segV a₁ t₁).ofLp 0 = (segV b₁ t₂).ofLp 0 := congrArg (fun z ↦ z.ofLp 0) heq.symm
    simp [segV] at hx; linarith
  have hsub_C : (B ∪ T) ∩ (L ∪ Ri) ⊆ C := by
    rintro x ⟨hBT, hLR⟩
    rcases hBT with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩ <;> rcases hLR with ⟨t, _, heq⟩ | ⟨t, _, heq⟩ <;>
      · have hx := congrArg (fun z ↦ z.ofLp 0) heq
        have hy := congrArg (fun z ↦ z.ofLp 1) heq
        simp only [segH, segV, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        subst hx; subst hy; simp [C]
  have hsegH_meas (y : ℝ) : μH[1] (segH y '' Set.Icc a₁ b₁) = ENNReal.ofReal (b₁ - a₁) := by
    rw [(isometry_segH y).hausdorffMeasure_image (Or.inl zero_le_one),
      MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
  have hsegV_meas (x : ℝ) : μH[1] (segV x '' Set.Icc a₂ b₂) = ENNReal.ofReal (b₂ - a₂) := by
    rw [(isometry_segV x).hausdorffMeasure_image (Or.inl zero_le_one),
      MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
  have hBT_meas : μH[1] (B ∪ T) = μH[1] B + μH[1] T :=
    measure_union (Set.disjoint_iff_inter_eq_empty.mpr hBT_disj)
      ((isCompact_Icc (a := a₁) (b := b₁)).image (isometry_segH b₂).continuous).measurableSet
  have hLR_meas : μH[1] (L ∪ Ri) = μH[1] L + μH[1] Ri :=
    measure_union (Set.disjoint_iff_inter_eq_empty.mpr hLR_disj)
      ((isCompact_Icc (a := a₂) (b := b₂)).image (isometry_segV b₁).continuous).measurableSet
  have hLR_mset : MeasurableSet (L ∪ Ri) :=
    (((isCompact_Icc (a := a₂) (b := b₂)).image (isometry_segV a₁).continuous).measurableSet).union
      (((isCompact_Icc (a := a₂) (b := b₂)).image (isometry_segV b₁).continuous).measurableSet)
  have hall_meas : μH[1] ((B ∪ T) ∪ (L ∪ Ri)) = μH[1] (B ∪ T) + μH[1] (L ∪ Ri) := by
    have hadd := measure_union_add_inter (μ := μH[1]) (B ∪ T) hLR_mset
    rwa [measure_mono_null hsub_C hC_zero, add_zero] at hadd
  rw [hfr]
  change (μH[1] ((B ∪ T) ∪ (L ∪ Ri))).toReal = _
  rw [hall_meas, hBT_meas, hLR_meas, hsegH_meas a₂, hsegH_meas b₂, hsegV_meas a₁, hsegV_meas b₁,
    ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h₁.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h₂.le)]
  ring

/-- The canonical open equilateral triangle of side length `ℓ` in `EuclideanSpace ℝ (Fin 2)`,
with vertices `(0, 0)`, `(ℓ, 0)`, and `(ℓ / 2, (√3 / 2) ℓ)`. -/
@[expose] def equilateralTriangleOpen (ℓ : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  let hc (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) :=
    (continuous_apply i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.continuous
  ⟨{x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 1} ∩
      ({x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 < Real.sqrt 3 * x.ofLp 0} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 < Real.sqrt 3 * (ℓ - x.ofLp 0)}),
    (isOpen_lt continuous_const (hc 1)).inter
      ((isOpen_lt (hc 1) (continuous_const.mul (hc 0))).inter
        (isOpen_lt (hc 1) (continuous_const.mul (continuous_const.sub (hc 0)))))⟩

@[simp, grind =]
theorem mem_equilateralTriangleOpen_iff (ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ equilateralTriangleOpen ℓ ↔
      0 < x.ofLp 1 ∧ x.ofLp 1 < Real.sqrt 3 * x.ofLp 0 ∧
        x.ofLp 1 < Real.sqrt 3 * (ℓ - x.ofLp 0) :=
  Iff.rfl

/-- An open subset `Ω ⊆ ℝ²` is a planar square if it is congruent via an affine isometry of `ℝ²`
to `(0, ℓ) × (0, ℓ)` for some `ℓ > 0`. -/
@[expose] def IsPlanarSquare (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (ℓ : ℝ) (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)),
    0 < ℓ ∧ TauCeti.PDE.mapOpen e (rectangleOpen 0 ℓ 0 ℓ) = Ω

/-- Definitional characterization of `IsPlanarSquare`. -/
theorem isPlanarSquare_def (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarSquare Ω ↔
      ∃ (ℓ : ℝ) (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)),
        0 < ℓ ∧ TauCeti.PDE.mapOpen e (rectangleOpen 0 ℓ 0 ℓ) = Ω :=
  Iff.rfl

/-- An open subset `Ω ⊆ ℝ²` is a planar equilateral triangle if it is congruent via an affine
isometry of `ℝ²` to `equilateralTriangleOpen ℓ` for some `ℓ > 0`. -/
@[expose] def IsPlanarEquilateralTriangle
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (ℓ : ℝ) (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)),
    0 < ℓ ∧ TauCeti.PDE.mapOpen e (equilateralTriangleOpen ℓ) = Ω

/-- Definitional characterization of `IsPlanarEquilateralTriangle`. -/
theorem isPlanarEquilateralTriangle_def
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarEquilateralTriangle Ω ↔
      ∃ (ℓ : ℝ) (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)),
        0 < ℓ ∧ TauCeti.PDE.mapOpen e (equilateralTriangleOpen ℓ) = Ω :=
  Iff.rfl

/-- **Laugesen–Siudeja Conjecture** (Laugesen–Siudeja, 2010): for every nonempty bounded convex
open subset `Ω ⊆ ℝ²`, the scale-invariant product `P(Ω)² μ₁(Ω)` satisfies
`P(Ω)² μ₁(Ω) ≤ 16 π²`, with equality if and only if `Ω` is a square or an equilateral
triangle. -/
@[expose] def LaugesenSiudejaConjecture : Prop :=
  ∀ Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)),
    (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty →
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
    Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
    planarPerimeter (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 *
        TauCeti.PDE.neumannEigenvalue Ω 1 ≤ 16 * Real.pi ^ 2 ∧
      (planarPerimeter (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 *
          TauCeti.PDE.neumannEigenvalue Ω 1 = 16 * Real.pi ^ 2 ↔
        IsPlanarSquare Ω ∨ IsPlanarEquilateralTriangle Ω)

/-- Definitional characterization of `LaugesenSiudejaConjecture`. -/
theorem laugesenSiudejaConjecture_def :
    LaugesenSiudejaConjecture ↔
      ∀ Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)),
        (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty →
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        planarPerimeter (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 *
            TauCeti.PDE.neumannEigenvalue Ω 1 ≤ 16 * Real.pi ^ 2 ∧
          (planarPerimeter (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 *
              TauCeti.PDE.neumannEigenvalue Ω 1 = 16 * Real.pi ^ 2 ↔
            IsPlanarSquare Ω ∨ IsPlanarEquilateralTriangle Ω) :=
  Iff.rfl

/-- Every planar square attains the conjectured Laugesen–Siudeja extremal value
`P(Ω)² μ₁(Ω) = 16 π²`. -/
theorem planarPerimeter_sq_mul_neumannEigenvalue_one_of_isPlanarSquare
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hsq : IsPlanarSquare Ω) :
    planarPerimeter (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 *
      TauCeti.PDE.neumannEigenvalue Ω 1 = 16 * Real.pi ^ 2 := by
  obtain ⟨ℓ, e, hℓ, rfl⟩ := hsq
  rw [TauCeti.PDE.coe_mapOpen, planarPerimeter_image_affineIsometry,
    TauCeti.PDE.neumannEigenvalue_mapOpen, planarPerimeter_rectangleOpen hℓ hℓ,
    neumannEigenvalue_squareOpen_one hℓ (sub_zero ℓ) (sub_zero ℓ)]
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  field_simp [hℓne]
  ring

end PlanarPerimeterAndConjecture

end NeumannSpectrum
