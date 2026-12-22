module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszChristCubes
public import PaperLib.Analysis.QuantitativeRectifiability.LayerPotential

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Canonical Riesz Kernel Derivative, Gradient Field, and Difference Potential

This module develops the explicit Fréchet derivative `MeasureTheory.rieszKernelDeriv`, the
upper-growth packing helper `MeasureTheory.HasUpperGrowth`, and the canonical off-set Riesz
gradient tensor `MeasureTheory.rieszFieldGrad` and difference potential `MeasureTheory.rieszDiff`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section KernelDerivative

variable {n : ℕ}

/-- Explicit Fréchet derivative of the $n$-dimensional vector Riesz kernel
$K_n(z) = \|z\|^{-n-1} z$ at $z \ne 0$:
$D K_n(z)(v) = \|z\|^{-n-1} v - (n + 1) \|z\|^{-n-3} \langle z, v \rangle z$. -/
noncomputable def rieszKernelDeriv (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (‖z‖ ^ (-(n : ℝ) - 1)) • ContinuousLinearMap.id ℝ _ -
    ((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3)) •
      ((innerSL ℝ z).smulRight z)

lemma rieszKernelDeriv_apply (z v : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszKernelDeriv n z v =
      (‖z‖ ^ (-(n : ℝ) - 1)) • v -
        (((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3)) * ⟪z, v⟫) • z := by
  simp [rieszKernelDeriv, mul_smul]

/-- `rieszKernelDeriv n z` is the Fréchet derivative of `rieszLayerKernel n` at `z ≠ 0`. -/
lemma hasFDerivAt_rieszLayerKernel {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    HasFDerivAt (rieszLayerKernel n) (rieszKernelDeriv n z) z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖)
      (‖z‖⁻¹ • innerSL ℝ z) z := by
    have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ z) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos hz_pos).ne'
    have hcomp := hsqrt.comp_hasFDerivAt z hsq
    refine (hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (Real.sqrt_sq (norm_nonneg x)).symm)).congr_fderiv ?_
    ext v
    rw [Real.sqrt_sq hz_pos.le]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hz_pos.ne']
  have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1))
      ((-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 1 - 1)) ‖z‖ :=
    Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
  have hscalar : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ (-(n : ℝ) - 1))
      (((-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 3)) • innerSL ℝ z) z := by
    have hc := hrpow_deriv.comp_hasFDerivAt z hnorm
    refine hc.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hexp : ‖z‖ ^ (-(n : ℝ) - 1 - 1) * ‖z‖⁻¹ = ‖z‖ ^ (-(n : ℝ) - 3) := by
      rw [← Real.rpow_neg_one ‖z‖, ← Real.rpow_add hz_pos]
      congr 1; ring
    calc ((-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 1 - 1)) * (‖z‖⁻¹ * ⟪z, v⟫)
        = (-(n : ℝ) - 1) * (‖z‖ ^ (-(n : ℝ) - 1 - 1) * ‖z‖⁻¹) * ⟪z, v⟫ := by ring
      _ = (-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 3) * ⟪z, v⟫ := by rw [hexp]
  have hsmul := hscalar.smul (hasFDerivAt_id z)
  refine (hsmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, rieszKernelDeriv_apply, smul_eq_mul]
  have hneg : ((-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 3) * ⟪z, v⟫) • z =
      -((((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3)) * ⟪z, v⟫) • z) := by
    rw [← neg_smul]; congr 1; ring
  rw [hneg, ← sub_eq_add_neg]

lemma fderiv_rieszLayerKernel {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    fderiv ℝ (rieszLayerKernel n) z = rieszKernelDeriv n z :=
  (hasFDerivAt_rieszLayerKernel hz).fderiv

/-- Symmetry of `rieszKernelDeriv n z`: `⟪D K_n(z)(v), w⟫ = ⟪v, D K_n(z)(w)⟫`. -/
lemma inner_rieszKernelDeriv_symm (z v w : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪rieszKernelDeriv n z v, w⟫ = ⟪v, rieszKernelDeriv n z w⟫ := by
  simp only [rieszKernelDeriv_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_trivial]
  rw [real_inner_comm v z]
  ring

/-- Operator-norm bound `‖D K_n(z)‖ ≤ (n + 2) * ‖z‖^{-(n+1)}` for `z ≠ 0`. -/
lemma norm_rieszKernelDeriv_le {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    ‖rieszKernelDeriv n z‖ ≤ ((n : ℝ) + 2) * ‖z‖ ^ (-(n : ℝ) - 1) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [rieszKernelDeriv_apply]
  have h1 : ‖(‖z‖ ^ (-(n : ℝ) - 1)) • v‖ = ‖z‖ ^ (-(n : ℝ) - 1) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
  have h2 : ‖(((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3)) * ⟪z, v⟫) • z‖ ≤
      ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 1) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
    have hcs : |⟪z, v⟫| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
    have hpow : ‖z‖ ^ (-(n : ℝ) - 3) * (‖z‖ * ‖z‖) = ‖z‖ ^ (-(n : ℝ) - 1) := by
      have hsq : ‖z‖ * ‖z‖ = ‖z‖ ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      rw [hsq, ← Real.rpow_add hz_pos]
      congr 1; ring
    calc ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * |⟪z, v⟫| * ‖z‖
        ≤ ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * (‖z‖ * ‖v‖) * ‖z‖ := by
          gcongr
      _ = ((n : ℝ) + 1) * (‖z‖ ^ (-(n : ℝ) - 3) * (‖z‖ * ‖z‖)) * ‖v‖ := by ring
      _ = ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 1) * ‖v‖ := by rw [hpow]
  calc ‖(‖z‖ ^ (-(n : ℝ) - 1)) • v -
        (((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3)) * ⟪z, v⟫) • z‖
      ≤ ‖(‖z‖ ^ (-(n : ℝ) - 1)) • v‖ +
        ‖(((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3)) * ⟪z, v⟫) • z‖ := norm_sub_le _ _
    _ ≤ ‖z‖ ^ (-(n : ℝ) - 1) * ‖v‖ +
        ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 1) * ‖v‖ := by linarith
    _ = ((n : ℝ) + 2) * ‖z‖ ^ (-(n : ℝ) - 1) * ‖v‖ := by ring

/-- Exact zero-trace identity for `rieszKernelDeriv n z` (`div K_n = 0` off the origin). -/
lemma trace_rieszKernelDeriv_eq_zero {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    ∑ j : Fin (n + 1), (rieszKernelDeriv n z (EuclideanSpace.single j 1)) j = 0 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hterm : ∀ j : Fin (n + 1),
      (rieszKernelDeriv n z (EuclideanSpace.single j 1)) j =
        ‖z‖ ^ (-(n : ℝ) - 1) - ((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3)) * (z j) ^ 2 := by
    intro j
    rw [rieszKernelDeriv_apply]
    simp [EuclideanSpace.inner_single_right, sq, mul_assoc]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_sq : ∑ j : Fin (n + 1), (z j) ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
  rw [hsum_sq]
  have hpow : ‖z‖ ^ (-(n : ℝ) - 3) * ‖z‖ ^ 2 = ‖z‖ ^ (-(n : ℝ) - 1) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hz_pos]
    congr 1; push_cast; ring
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast, mul_assoc, hpow, sub_self]

/-- Homogeneity of `rieszKernelDeriv`: `D K_n(c • z) = c^{-(n+1)} • D K_n(z)`. -/
lemma rieszKernelDeriv_smul_of_pos {c : ℝ} (hc : 0 < c) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ≠ 0) :
    rieszKernelDeriv n (c • z) = (c ^ (-(n : ℝ) - 1)) • rieszKernelDeriv n z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  ext v j
  simp only [rieszKernelDeriv_apply, smul_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc.le,
    Real.mul_rpow hc.le hz_pos.le, inner_smul_left, conj_trivial]
  have hc2 : c ^ (-(n : ℝ) - 3) * (c * c) = c ^ (-(n : ℝ) - 1) := by
    have : c * c = c ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    rw [this, ← Real.rpow_add hc]; congr 1; ring
  calc c ^ (-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 1) * v j -
      ((n + 1 : ℝ) * (c ^ (-(n : ℝ) - 3) * ‖z‖ ^ (-(n : ℝ) - 3)) * (c * ⟪z, v⟫)) *
        (c * z j)
      = c ^ (-(n : ℝ) - 1) * (‖z‖ ^ (-(n : ℝ) - 1) * v j) -
        (c ^ (-(n : ℝ) - 3) * (c * c)) *
          (((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3) * ⟪z, v⟫) * z j) := by ring
    _ = c ^ (-(n : ℝ) - 1) * (‖z‖ ^ (-(n : ℝ) - 1) * v j -
        ((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3) * ⟪z, v⟫) * z j) := by rw [hc2]; ring

/-- Mean-value difference bound: if the segment `[z₂, z₁]` stays at distance `≥ ρ > 0`
from `y`, then `‖K_n(z₁ - y) - K_n(z₂ - y)‖ ≤ (n + 2) * ρ^{-(n+1)} * ‖z₁ - z₂‖`. -/
lemma norm_rieszLayerKernel_sub_le_of_segment_dist
    {z₁ z₂ y : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ} (hρ : 0 < ρ)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ ≤ ‖((1 - t) • z₂ + t • z₁) - y‖) :
    ‖rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)‖ ≤
      ((n : ℝ) + 2) * ρ ^ (-(n : ℝ) - 1) * ‖z₁ - z₂‖ := by
  let g : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun t ↦ rieszLayerKernel n (((1 - t) • z₂ + t • z₁) - y)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (rieszKernelDeriv n (((1 - t) • z₂ + t • z₁) - y) (z₁ - z₂)) t := by
    intro t ht
    have hpos : 0 < ‖((1 - t) • z₂ + t • z₁) - y‖ := hρ.trans_le (hseg t ht)
    have hne : ((1 - t) • z₂ + t • z₁) - y ≠ 0 := norm_pos_iff.mp hpos
    have hlin :
        HasDerivAt (fun s : ℝ ↦ ((1 - s) • z₂ + s • z₁) - y) (z₁ - z₂) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • z₂) ((0 - 1 : ℝ) • z₂) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const z₂
      have h2 : HasDerivAt (fun s : ℝ ↦ s • z₁) ((1 : ℝ) • z₁) t :=
        (hasDerivAt_id t).smul_const z₁
      have h3 := (h1.add h2).sub_const y
      convert h3 using 1
      module
    exact (hasFDerivAt_rieszLayerKernel hne).comp_hasDerivAt t hlin
  have hnorm_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖rieszKernelDeriv n (((1 - t) • z₂ + t • z₁) - y) (z₁ - z₂)‖ ≤
        ((n : ℝ) + 2) * ρ ^ (-(n : ℝ) - 1) * ‖z₁ - z₂‖ := by
    intro t ht
    have hpos : 0 < ‖((1 - t) • z₂ + t • z₁) - y‖ := hρ.trans_le (hseg t ht)
    have hne : ((1 - t) • z₂ + t • z₁) - y ≠ 0 := norm_pos_iff.mp hpos
    calc ‖rieszKernelDeriv n (((1 - t) • z₂ + t • z₁) - y) (z₁ - z₂)‖
        ≤ ‖rieszKernelDeriv n (((1 - t) • z₂ + t • z₁) - y)‖ * ‖z₁ - z₂‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (((n : ℝ) + 2) * ‖((1 - t) • z₂ + t • z₁) - y‖ ^ (-(n : ℝ) - 1)) *
          ‖z₁ - z₂‖ := by gcongr; exact norm_rieszKernelDeriv_le hne
      _ ≤ (((n : ℝ) + 2) * ρ ^ (-(n : ℝ) - 1)) * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hρ (hseg t ht)
                (by linarith [Nat.cast_nonneg (α := ℝ) n]))
              (by positivity)) (norm_nonneg _)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g)
    (f' := fun t ↦ rieszKernelDeriv n (((1 - t) • z₂ + t • z₁) - y) (z₁ - z₂))
    (s := Set.Icc 0 1)
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
    (fun t ht ↦ hnorm_bound t ht)
    (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmv

lemma continuousOn_rieszKernelDeriv :
    ContinuousOn (rieszKernelDeriv n) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hnorm : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖) ({0}ᶜ) :=
    continuous_norm.continuousOn
  have hne : ∀ z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖z‖ ≠ 0 :=
    fun z hz ↦ norm_ne_zero_iff.mpr hz
  have h1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (‖z‖ ^ (-(n : ℝ) - 1)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ({0}ᶜ) :=
    (hnorm.rpow_const fun z hz ↦ Or.inl (hne z hz)).smul continuousOn_const
  have hinner : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (innerSL ℝ z).smulRight z) := by
    have hbil : Continuous (fun p : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) ×
        EuclideanSpace ℝ (Fin (n + 1)) ↦ p.1.smulRight p.2) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1)))).isBoundedBilinearMap.continuous
    exact hbil.comp (((innerSL ℝ).continuous).prodMk continuous_id)
  have h2 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3)) • ((innerSL ℝ z).smulRight z)) ({0}ᶜ) :=
    (continuousOn_const.mul (hnorm.rpow_const fun z hz ↦ Or.inl (hne z hz))).smul
      hinner.continuousOn
  exact h1.sub h2

end KernelDerivative

section CanonicalPotentials

variable {n : ℕ}

/-- A Borel measure `μ` on `ℝ^{n+1}` has `n`-dimensional polynomial upper growth `C`. -/
def HasUpperGrowth (n : ℕ) (C : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin (n + 1)), ∀ r : ℝ, 0 < r →
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ n)

/-- Euclidean volume packing bound: any `δ`-separated finite subset `F` inside `closedBall x R`
in `ℝ^{n+1}` has cardinality at most `(2 * R / δ + 1) ^ (n + 1)` (simplified to
`((4 * R) / δ) ^ (n + 1)` when `δ ≤ 2 * R`). -/
lemma card_le_of_separated_subset_closedBall {F : Finset (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hsub : (↑F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.closedBall x R)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → δ ≤ dist a b) :
    (F.card : ℝ) ≤ ((2 * R + δ) / δ) ^ (n + 1) := by
  have hdisj : (↑F : Set (EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
      (fun a ↦ Metric.ball a (δ / 2)) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro z hza hzb
    have h1 : dist z a < δ / 2 := Metric.mem_ball.mp hza
    have h2 : dist z b < δ / 2 := Metric.mem_ball.mp hzb
    have htri := dist_triangle a z b
    rw [dist_comm a z] at htri
    linarith [hsep a ha b hb hab]
  have hunion_sub : (⋃ a ∈ F, Metric.ball a (δ / 2)) ⊆ Metric.ball x (R + δ / 2) := by
    refine iUnion₂_subset fun a ha z hz ↦ Metric.mem_ball.mpr ?_
    have h1 : dist z a < δ / 2 := Metric.mem_ball.mp hz
    have h2 : dist a x ≤ R := Metric.mem_closedBall.mp (hsub ha)
    linarith [dist_triangle z a x]
  have hvol_le : ∑ a ∈ F, volume (Metric.ball a (δ / 2)) ≤
      volume (Metric.ball x (R + δ / 2)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono hunion_sub
  have hv1 : ∀ a : EuclideanSpace ℝ (Fin (n + 1)),
      volume (Metric.ball a (δ / 2)) =
        ENNReal.ofReal ((δ / 2) ^ (n + 1)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    intro a
    rw [Measure.addHaar_ball_of_pos volume a (half_pos hδ), finrank_euclideanSpace_fin]
  have hv2 : volume (Metric.ball x (R + δ / 2)) =
      ENNReal.ofReal ((R + δ / 2) ^ (n + 1)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [Measure.addHaar_ball_of_pos volume x (by positivity), finrank_euclideanSpace_fin]
  simp_rw [hv1, Finset.sum_const, nsmul_eq_mul, hv2] at hvol_le
  have hu_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    measure_ball_pos volume 0 zero_lt_one
  have hu_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  rw [← mul_assoc] at hvol_le
  have hle_enn : (F.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ (n + 1)) ≤
      ENNReal.ofReal ((R + δ / 2) ^ (n + 1)) :=
    (ENNReal.mul_le_mul_iff_left hu_pos.ne' hu_ne_top).mp hvol_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle_enn
  have hle_real : (F.card : ℝ) * (δ / 2) ^ (n + 1) ≤ (R + δ / 2) ^ (n + 1) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hdiv : (F.card : ℝ) ≤ (R + δ / 2) ^ (n + 1) / (δ / 2) ^ (n + 1) :=
    (le_div_iff₀ (by positivity)).mpr hle_real
  refine hdiv.trans_eq ?_
  rw [← div_pow]
  congr 1
  field_simp [hδ.ne']

/-- Every `(n, C)`-ADR set `E` with `1 ≤ n` gives `μH[n].restrict E` upper growth with constant
`5^(n+1) * 2^n * C`. -/
lemma IsADRegularSetWith.hasUpperGrowth_restrict {C : ℝ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E) :
    HasUpperGrowth n ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) (μH[n].restrict E) := by
  have hC : 0 < C := hE.pos_constant
  refine ⟨by positivity, fun x r hr ↦ ?_⟩
  rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  by_cases hne : (E ∩ Metric.ball x r).Nonempty
  · obtain ⟨y₀, hy₀E, hy₀B⟩ := hne
    have hsub : E ∩ Metric.ball x r ⊆ E ∩ Metric.ball y₀ (2 * r) := by
      rintro z ⟨hzE, hzB⟩
      refine ⟨hzE, Metric.mem_ball.mpr ?_⟩
      have h1 : dist z x < r := Metric.mem_ball.mp hzB
      have h2 : dist y₀ x < r := Metric.mem_ball.mp hy₀B
      have htri := dist_triangle z x y₀
      rw [dist_comm x y₀] at htri
      linarith
    by_cases hdiam : ENNReal.ofReal (2 * r) ≤ Metric.ediam E
    · refine (measure_mono hsub).trans ((hE.upper_bound hy₀E (by positivity) hdiam).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow]
      have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      have hcr : 0 ≤ C * (2 : ℝ) ^ n * r ^ n := by positivity
      calc C * ((2 : ℝ) ^ n * r ^ n) = 1 * (C * (2 : ℝ) ^ n * r ^ n) := by ring
        _ ≤ (5 : ℝ) ^ (n + 1) * (C * (2 : ℝ) ^ n * r ^ n) := by gcongr
        _ = (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * r ^ n := by ring
    · push Not at hdiam
      have hpos_diam : 0 < Metric.ediam E := hE.ediam_pos hn
      have hfin : Metric.ediam E ≠ ⊤ := (hdiam.trans ENNReal.ofReal_lt_top).ne
      let d : ℝ := (Metric.ediam E).toReal
      have hd_pos : 0 < d := ENNReal.toReal_pos hpos_diam.ne' hfin
      have hd_eq : ENNReal.ofReal d = Metric.ediam E := ENNReal.ofReal_toReal hfin
      have hd_lt : d < 2 * r :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 2 * r)).mp (hd_eq.symm ▸ hdiam)
      have hE_sub : E ⊆ Metric.closedBall y₀ d := fun z hz ↦ by
        rw [Metric.mem_closedBall]
        have hed : edist z y₀ ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem hz hy₀E
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_ofReal_iff hd_pos.le).mp (hed.trans_eq hd_eq.symm)
      have hE_comp : IsCompact E :=
        Metric.isCompact_of_isClosed_isBounded hE.isClosed
          (Metric.isBounded_closedBall.subset hE_sub)
      obtain ⟨F, hFE, hFsep, hFcov⟩ := exists_finset_maximal_separated hE_comp (half_pos hd_pos)
      have hcard : (F.card : ℝ) ≤ (5 : ℝ) ^ (n + 1) := by
        have h := card_le_of_separated_subset_closedBall hd_pos (half_pos hd_pos)
          (hFE.trans hE_sub) hFsep
        refine h.trans_eq ?_
        congr 1; field_simp [hd_pos.ne']; ring
      have hcov_E : E ⊆ ⋃ a ∈ F, E ∩ Metric.ball a d := fun z hz ↦ by
        obtain ⟨a, haF, hza⟩ := hFcov z hz
        exact mem_biUnion haF ⟨hz, Metric.mem_ball.mpr (by linarith)⟩
      have hmeas_E : μH[n] E ≤ ENNReal.ofReal ((5 : ℝ) ^ (n + 1) * C * d ^ n) := by
        calc μH[n] E ≤ μH[n] (⋃ a ∈ F, E ∩ Metric.ball a d) := measure_mono hcov_E
          _ ≤ ∑ a ∈ F, μH[n] (E ∩ Metric.ball a d) := measure_biUnion_finset_le _ _
          _ ≤ ∑ _ ∈ F, ENNReal.ofReal (C * d ^ n) := Finset.sum_le_sum fun a ha ↦
              hE.upper_bound (hFE ha) hd_pos hd_eq.le
          _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (C * d ^ n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((5 : ℝ) ^ (n + 1)) * ENNReal.ofReal (C * d ^ n) := by
              gcongr
              rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal hcard
          _ = ENNReal.ofReal ((5 : ℝ) ^ (n + 1) * C * d ^ n) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      refine (measure_mono inter_subset_left).trans (hmeas_E.trans (ENNReal.ofReal_le_ofReal ?_))
      have hd_pow : d ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ hd_pos.le hd_lt.le n
      rw [mul_pow] at hd_pow
      calc (5 : ℝ) ^ (n + 1) * C * d ^ n
          ≤ (5 : ℝ) ^ (n + 1) * C * ((2 : ℝ) ^ n * r ^ n) := by gcongr
        _ = (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * r ^ n := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le

/-- Dyadic-annuli integrability bound for any measure `μ` with `n`-dimensional upper growth `C`:
for `R > 0`, `∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (‖x₀ - y‖ ^ (-n - 1)) ∂μ ≤ C_ann * R⁻¹`. -/
lemma setLIntegral_rpow_neg_succ_le {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C μ) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in (Metric.ball x₀ R)ᶜ,
        ENNReal.ofReal (‖x₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ n * C * R⁻¹) := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    {y | (2 : ℝ) ^ k * R ≤ ‖x₀ - y‖ ∧ ‖x₀ - y‖ < (2 : ℝ) ^ (k + 1) * R}
  have hcov : (Metric.ball x₀ R)ᶜ ⊆ ⋃ k : ℕ, A k := by
    intro y hy
    have hge : R ≤ ‖x₀ - y‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
      exact hy
    have hm_pos : 0 < Nat.floor (‖x₀ - y‖ / R) :=
      Nat.floor_pos.mpr ((one_le_div hR).mpr hge)
    let k : ℕ := Nat.log 2 (Nat.floor (‖x₀ - y‖ / R))
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · have h1 := (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hm_pos.ne')).trans
        (Nat.floor_le (by positivity : 0 ≤ ‖x₀ - y‖ / R))
      have hc : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      rwa [← le_div_iff₀ hR, ← hc]
    · have h2 : ‖x₀ - y‖ / R < ((2 ^ (k + 1) : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le
          (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
      have hc : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
      rwa [← div_lt_iff₀ hR, ← hc]
  have hshell : ∀ k : ℕ,
      ∫⁻ y in A k, ENNReal.ofReal (‖x₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * C * R⁻¹) * (ENNReal.ofReal ((1 / 2 : ℝ))) ^ k := by
    intro k
    have hAk_sub : A k ⊆ Metric.ball x₀ ((2 : ℝ) ^ (k + 1) * R) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact hy.2
    have hmeas : μ (A k) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (k + 1) * R) ^ n) :=
      (measure_mono hAk_sub).trans (hμ.2 x₀ ((2 : ℝ) ^ (k + 1) * R) (by positivity))
    have hnm : Measurable fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x₀ - y‖ :=
      (continuous_const.sub continuous_id).norm.measurable
    have hAk_m : MeasurableSet (A k) :=
      (measurableSet_le measurable_const hnm).inter (measurableSet_lt hnm measurable_const)
    have hval : ∀ y ∈ A k, ENNReal.ofReal (‖x₀ - y‖ ^ (-(n : ℝ) - 1)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-(n : ℝ) - 1)) := fun y hy ↦
      ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by positivity) hy.1
          (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    refine (setLIntegral_mono' hAk_m hval).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right hmeas _).trans_eq ?_
    have hC : 0 < C := hμ.1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) hR.le, mul_pow,
      show ((2 : ℝ) ^ (k + 1)) ^ n = (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n by ring,
      Real.rpow_sub (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), Real.rpow_neg (by positivity),
      Real.rpow_natCast, Real.rpow_one,
      Real.rpow_sub hR, Real.rpow_neg hR.le, Real.rpow_natCast, Real.rpow_one]
    have h2k_ne : ((2 : ℝ) ^ k) ^ n ≠ 0 := by positivity
    have hRn_ne : R ^ n ≠ 0 := by positivity
    have h2k_inv : ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow]
    rw [div_eq_mul_inv, div_eq_mul_inv, h2k_inv]
    field_simp [h2k_ne, hRn_ne]
  refine ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans ?_
  refine (tsum_le_tsum hshell).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h12 : (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ = ENNReal.ofReal 2 := by
    have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  rw [h12, ← ENNReal.ofReal_mul (by have := hμ.1; positivity)]
  congr 1; ring

/-- Canonical off-set Riesz gradient tensor $H_\mu(x) = \int D K_n(x - y)\,d\mu(y)$. -/
noncomputable def rieszFieldGrad (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ∫ y, rieszKernelDeriv n (x - y) ∂μ

lemma rieszFieldGrad_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszFieldGrad n μ x = ∫ y, rieszKernelDeriv n (x - y) ∂μ := rfl

/-- Canonical off-set Riesz difference potential
$\Delta V_\mu(z_1, z_2) = \int (K_n(z_1 - y) - K_n(z_2 - y))\,d\mu(y)$. -/
noncomputable def rieszDiff (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ∫ y, (rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)) ∂μ

lemma rieszDiff_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszDiff n μ z₁ z₂ =
      ∫ y, (rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)) ∂μ := rfl

@[simp]
lemma rieszDiff_self (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszDiff n μ z z = 0 := by
  simp [rieszDiff]

/-- Tail norm estimate: integrating `D K_n(x - y)` over `y ∉ ball x₀ (4 * R)` for
`x ∈ ball x₀ R` gives operator norm at most `C_tail(n, C) * R⁻¹`. -/
lemma norm_setIntegral_rieszKernelDeriv_tail_le {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n C μ)
    {x₀ x : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ Metric.ball x₀ R) :
    ‖∫ y in (Metric.ball x₀ (4 * R))ᶜ, rieszKernelDeriv n (x - y) ∂μ‖ ≤
      ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * (2 * (2 : ℝ) ^ n * C * (4 * R)⁻¹) := by
  have hC : 0 < C := hμ.1
  have hsep : ∀ y ∈ (Metric.ball x₀ (4 * R))ᶜ,
      (3 / 4 : ℝ) * ‖x₀ - y‖ ≤ ‖x - y‖ := by
    intro y hy
    have h4 : 4 * R ≤ ‖x₀ - y‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
      exact hy
    have hxlt : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
    have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
    rw [norm_sub_rev x₀ x] at htri
    linarith
  have hpoint : ∀ y ∈ (Metric.ball x₀ (4 * R))ᶜ,
      ‖rieszKernelDeriv n (x - y)‖ ≤
        (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1)) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by
    intro y hy
    have h4 : 4 * R ≤ ‖x₀ - y‖ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
      exact hy
    have hy_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le (by positivity) h4
    have hxy_ge := hsep y hy
    have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hxy_ge
    have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp hxy_pos
    have hpow :
        ‖x - y‖ ^ (-(n : ℝ) - 1) ≤ (4 / 3 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hy_pos.le]
      congr 1
      rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 4), Real.rpow_natCast,
        ← inv_pow]
      norm_num
    calc ‖rieszKernelDeriv n (x - y)‖
        ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-(n : ℝ) - 1) := norm_rieszKernelDeriv_le hxy_ne
      _ ≤ ((n : ℝ) + 2) * ((4 / 3 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) := by
          gcongr
      _ = (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1)) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by ring
  -- Bound Bochner integral norm via `lintegral` bound!
  have hmeas_dom : MeasurableSet ((Metric.ball x₀ (4 * R))ᶜ) := measurableSet_ball.compl
  have hlint :
      ∫⁻ y in (Metric.ball x₀ (4 * R))ᶜ, ‖rieszKernelDeriv n (x - y)‖ₑ ∂μ ≤
        ENNReal.ofReal (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
          (2 * (2 : ℝ) ^ n * C * (4 * R)⁻¹)) := by
    have hle1 :
        ∫⁻ y in (Metric.ball x₀ (4 * R))ᶜ, ‖rieszKernelDeriv n (x - y)‖ₑ ∂μ ≤
          ∫⁻ y in (Metric.ball x₀ (4 * R))ᶜ,
            ENNReal.ofReal ((((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1)) *
              ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
      refine setLIntegral_mono' hmeas_dom fun y hy ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hpoint y hy)
    refine hle1.trans ?_
    simp_rw [ENNReal.ofReal_mul
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (setLIntegral_rpow_neg_succ_le hμ x₀ (by positivity)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  calc ENNReal.ofReal ‖∫ y in (Metric.ball x₀ (4 * R))ᶜ, rieszKernelDeriv n (x - y) ∂μ‖
      = ‖∫ y in (Metric.ball x₀ (4 * R))ᶜ, rieszKernelDeriv n (x - y) ∂μ‖ₑ :=
        ofReal_norm _
    _ ≤ ∫⁻ y in (Metric.ball x₀ (4 * R))ᶜ, ‖rieszKernelDeriv n (x - y)‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ENNReal.ofReal (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
        (2 * (2 : ℝ) ^ n * C * (4 * R)⁻¹)) := hlint

/-- Integrability of `y ↦ rieszKernelDeriv n (x - y)` whenever `ball x δ` has zero measure. -/
lemma integrable_rieszKernelDeriv_of_measure_ball_zero {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n C μ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hzero : μ (Metric.ball x δ) = 0) :
    Integrable (fun y ↦ rieszKernelDeriv n (x - y)) μ := by
  have hcont : ContinuousOn (fun y ↦ rieszKernelDeriv n (x - y)) (Metric.ball x δ)ᶜ :=
    continuousOn_rieszKernelDeriv.comp (continuous_const.sub continuous_id).continuousOn
      fun y hy ↦ by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero]
        rintro rfl
        exact hy (Metric.mem_ball_self hδ)
  have hae : AEStronglyMeasurable (fun y ↦ rieszKernelDeriv n (x - y)) μ := by
    have hrest : AEStronglyMeasurable (fun y ↦ rieszKernelDeriv n (x - y))
        (μ.restrict (Metric.ball x δ)ᶜ) :=
      hcont.aestronglyMeasurable measurableSet_ball.compl
    have hμ_eq : μ.restrict (Metric.ball x δ)ᶜ = μ := by
      rw [Measure.restrict_eq_self_of_ae_mem]
      exact mem_ae_iff.mpr (by rw [Set.ofPred_mem_eq, compl_compl]; exact hzero)
    rwa [hμ_eq] at hrest
  refine ⟨hae, ?_⟩
  rw [HasFiniteIntegral]
  have hμ_eq : μ.restrict (Metric.ball x δ)ᶜ = μ :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr (by rw [Set.ofPred_mem_eq, compl_compl]; exact hzero))
  rw [← hμ_eq]
  have hle : ∫⁻ y in (Metric.ball x δ)ᶜ, ‖rieszKernelDeriv n (x - y)‖ₑ ∂μ ≤
      ∫⁻ y in (Metric.ball x δ)ᶜ,
        ENNReal.ofReal (((n : ℝ) + 2) * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
    refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
    rw [← ofReal_norm]
    have hne : x - y ≠ 0 := by
      intro h0
      have : y = x := (sub_eq_zero.mp h0).symm
      subst this
      exact hy (Metric.mem_ball_self hδ)
    exact ENNReal.ofReal_le_ofReal (norm_rieszKernelDeriv_le hne)
  refine hle.trans_lt ?_
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((setLIntegral_rpow_neg_succ_le hμ x hδ).trans_lt ENNReal.ofReal_lt_top)

/-- Integrability of `y ↦ K_n(z₁ - y) - K_n(z₂ - y)` whenever `ball z₁ δ` and `ball z₂ δ`
have `μ`-measure zero. -/
lemma integrable_rieszDiff_of_measure_ball_zero {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n C μ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (h1 : μ (Metric.ball z₁ δ) = 0) (h2 : μ (Metric.ball z₂ δ) = 0) :
    Integrable (fun y ↦ rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)) μ := by
  let R : ℝ := 2 * (‖z₁ - z₂‖ + δ)
  have hR : 0 < R := by positivity
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := (Metric.ball z₁ δ ∪ Metric.ball z₂ δ)ᶜ
  have hU_m : MeasurableSet U := (measurableSet_ball.union measurableSet_ball).compl
  have hU_zero : μ Uᶜ = 0 := by
    rw [compl_compl]
    exact measure_union_null h1 h2
  have hμ_eq : μ.restrict U = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hU_zero)
  have hcont_K :
      ContinuousOn (rieszLayerKernel n) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hnorm : ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖) ({0}ᶜ) :=
      continuous_norm.continuousOn
    exact (hnorm.rpow_const fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr hz)).smul continuousOn_id
  have hcont :
      ContinuousOn (fun y ↦ rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)) U := by
    have hc1 : ContinuousOn (fun y ↦ rieszLayerKernel n (z₁ - y)) U :=
      hcont_K.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero]
        rintro rfl
        exact hy (Or.inl (Metric.mem_ball_self hδ))
    have hc2 : ContinuousOn (fun y ↦ rieszLayerKernel n (z₂ - y)) U :=
      hcont_K.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero]
        rintro rfl
        exact hy (Or.inr (Metric.mem_ball_self hδ))
    exact hc1.sub hc2
  refine ⟨by rw [← hμ_eq]; exact hcont.aestronglyMeasurable hU_m, ?_⟩
  rw [HasFiniteIntegral, ← hμ_eq]
  -- Split `U` into `U ∩ ball z₁ R` (bounded, finite measure) and `U \ ball z₁ R` (tail).
  have hsplit : U ⊆ (U ∩ Metric.ball z₁ R) ∪ (Metric.ball z₁ R)ᶜ := fun y hy ↦ by
    by_cases hb : y ∈ Metric.ball z₁ R
    · exact Or.inl ⟨hy, hb⟩
    · exact Or.inr hb
  refine (lintegral_mono_set hsplit).trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · -- Near part: `‖K_n(z₁ - y) - K_n(z₂ - y)‖ ≤ 2 * δ^{-n}` on `U`.
    have hnear : ∫⁻ y in U ∩ Metric.ball z₁ R,
        ‖rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)‖ₑ ∂μ ≤
        ENNReal.ofReal (2 * δ ^ (-(n : ℝ))) * μ (Metric.ball z₁ R) := by
      have hle : ∫⁻ y in U ∩ Metric.ball z₁ R,
          ‖rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)‖ₑ ∂μ ≤
          ∫⁻ _ in U ∩ Metric.ball z₁ R, ENNReal.ofReal (2 * δ ^ (-(n : ℝ))) ∂μ := by
        refine setLIntegral_mono' (hU_m.inter measurableSet_ball) fun y hy ↦ ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hd1 : δ ≤ ‖z₁ - y‖ := by
          have : y ∉ Metric.ball z₁ δ := fun h ↦ hy.1 (Or.inl h)
          rwa [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at this
        have hd2 : δ ≤ ‖z₂ - y‖ := by
          have : y ∉ Metric.ball z₂ δ := fun h ↦ hy.1 (Or.inr h)
          rwa [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at this
        calc ‖rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)‖
            ≤ ‖rieszLayerKernel n (z₁ - y)‖ + ‖rieszLayerKernel n (z₂ - y)‖ :=
              norm_sub_le _ _
          _ ≤ ‖z₁ - y‖ ^ (-(n : ℝ)) + ‖z₂ - y‖ ^ (-(n : ℝ)) :=
              add_le_add (norm_rieszLayerKernel_le _) (norm_rieszLayerKernel_le _)
          _ ≤ δ ^ (-(n : ℝ)) + δ ^ (-(n : ℝ)) :=
              add_le_add
                (Real.rpow_le_rpow_of_nonpos hδ hd1
                  (by linarith [Nat.cast_nonneg (α := ℝ) n]))
                (Real.rpow_le_rpow_of_nonpos hδ hd2
                  (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          _ = 2 * δ ^ (-(n : ℝ)) := by ring
      refine hle.trans ?_
      rw [setLIntegral_const]
      exact mul_le_mul_right (measure_mono inter_subset_right) _
    exact hnear.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hμ.2 z₁ R hR).trans_lt ENNReal.ofReal_lt_top))
  · -- Far part: for `y ∉ ball z₁ R`, segment `[z₂, z₁]` stays at distance `≥ ‖z₁ - y‖ / 2`.
    have hfar : ∫⁻ y in (Metric.ball z₁ R)ᶜ,
        ‖rieszLayerKernel n (z₁ - y) - rieszLayerKernel n (z₂ - y)‖ₑ ∂μ ≤
        ∫⁻ y in (Metric.ball z₁ R)ᶜ,
          ENNReal.ofReal ((((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₁ - z₂‖) *
            ‖z₁ - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
      refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgeR : R ≤ ‖z₁ - y‖ := by
        rwa [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
      have hnorm_pos : 0 < ‖z₁ - y‖ := lt_of_lt_of_le hR hgeR
      have hρ_pos : 0 < ‖z₁ - y‖ / 2 := half_pos hnorm_pos
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖z₁ - y‖ / 2 ≤ ‖((1 - t) • z₂ + t • z₁) - y‖ := by
        intro t ht
        have hsub :
            ((1 - t) • z₂ + t • z₁) - y = (z₁ - y) - (1 - t) • (z₁ - z₂) := by
          simp only [sub_smul, one_smul, smul_sub]; abel
        rw [hsub]
        have htri :
            ‖z₁ - y‖ - ‖(1 - t) • (z₁ - z₂)‖ ≤ ‖(z₁ - y) - (1 - t) • (z₁ - z₂)‖ :=
          norm_sub_norm_le _ _
        have hsm : ‖(1 - t) • (z₁ - z₂)‖ = (1 - t) * ‖z₁ - z₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
        have hle1 : (1 - t) * ‖z₁ - z₂‖ ≤ ‖z₁ - z₂‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
        linarith
      have hmv := norm_rieszLayerKernel_sub_le_of_segment_dist hρ_pos hseg
      refine hmv.trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow hnorm_pos.le (by positivity),
        show (2⁻¹ : ℝ) ^ (-(n : ℝ) - 1) = (2 : ℝ) ^ (n + 1) by
          rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_inv]]
      ring
    refine hfar.trans_lt ?_
    simp_rw [ENNReal.ofReal_mul
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₁ - z₂‖)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((setLIntegral_rpow_neg_succ_le hμ z₁ hR).trans_lt ENNReal.ofReal_lt_top)

/-- Cocycle identity for `rieszDiff`: `ΔV(z₁, z₂) + ΔV(z₂, z₃) = ΔV(z₁, z₃)`. -/
lemma rieszDiff_add_rieszDiff {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C μ) {z₁ z₂ z₃ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ}
    (hδ : 0 < δ) (h1 : μ (Metric.ball z₁ δ) = 0) (h2 : μ (Metric.ball z₂ δ) = 0)
    (h3 : μ (Metric.ball z₃ δ) = 0) :
    rieszDiff n μ z₁ z₂ + rieszDiff n μ z₂ z₃ = rieszDiff n μ z₁ z₃ := by
  unfold rieszDiff
  rw [← integral_add (integrable_rieszDiff_of_measure_ball_zero hμ hδ h1 h2)
    (integrable_rieszDiff_of_measure_ball_zero hμ hδ h2 h3)]
  congr 1; ext y; abel

/-- Fréchet derivative of `x ↦ rieszDiff n μ x z₂` at `x` away from `spt μ` is
`rieszFieldGrad n μ x`. -/
lemma hasFDerivAt_rieszDiff {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C μ) {x₀ z₂ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ}
    (hδ : 0 < δ) (hx₀ : μ (Metric.ball x₀ δ) = 0) (hz₂ : μ (Metric.ball z₂ δ) = 0) :
    HasFDerivAt (fun x ↦ rieszDiff n μ x z₂) (rieszFieldGrad n μ x₀) x₀ := by
  let s : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (δ / 2)
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hδ)
  have hs_zero : ∀ x ∈ s, μ (Metric.ball x (δ / 2)) = 0 := fun x hx ↦
    measure_mono_null (fun y hy ↦ Metric.mem_ball.mpr (by
      have h1 : dist y x < δ / 2 := Metric.mem_ball.mp hy
      have h2 : dist x x₀ < δ / 2 := Metric.mem_ball.mp hx
      linarith [dist_triangle y x x₀])) hx₀
  have hbound : Integrable (fun y ↦ (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
      (Metric.ball x₀ δ)ᶜ.indicator (fun y ↦ ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) y) μ := by
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_ball.compl]
    have hcont :
        ContinuousOn (fun y ↦ ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) (Metric.ball x₀ δ)ᶜ :=
      ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const fun y hy ↦ by
        left; change ‖x₀ - y‖ ≠ 0; rw [norm_ne_zero_iff, sub_ne_zero]
        rintro rfl; exact hy (Metric.mem_ball_self hδ)
    refine ⟨hcont.aestronglyMeasurable measurableSet_ball.compl, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ y ∈ (Metric.ball x₀ δ)ᶜ,
        ‖‖x₀ - y‖ ^ (-(n : ℝ) - 1)‖ₑ =
          ENNReal.ofReal (‖x₀ - y‖ ^ (-(n : ℝ) - 1)) := by
      intro y _
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [setLIntegral_congr_fun measurableSet_ball.compl hnorm]
    exact (setLIntegral_rpow_neg_succ_le hμ x₀ hδ).trans_lt ENNReal.ofReal_lt_top
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ rieszLayerKernel n (x - y) - rieszLayerKernel n (z₂ - y))
    (F' := fun x y ↦ rieszKernelDeriv n (x - y)) hs_nhds ?_ ?_ ?_ ?_ hbound ?_
  · filter_upwards [hs_nhds] with x hx
    exact (integrable_rieszDiff_of_measure_ball_zero hμ (half_pos hδ) (hs_zero x hx)
      (measure_mono_null (Metric.ball_subset_ball (by linarith)) hz₂)).aestronglyMeasurable
  · exact integrable_rieszDiff_of_measure_ball_zero hμ hδ hx₀ hz₂
  · exact (integrable_rieszKernelDeriv_of_measure_ball_zero hμ hδ hx₀).aestronglyMeasurable
  · filter_upwards
      [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball x₀ δ)ᶜᶜ = 0)] with y hy x hx
    have hge : δ ≤ ‖x₀ - y‖ := by
      rwa [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
    have hny_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le hδ hge
    have hxlt : ‖x - x₀‖ < δ / 2 := by simpa [s, dist_eq_norm] using Metric.mem_ball.mp hx
    have hsep : (1 / 2 : ℝ) * ‖x₀ - y‖ ≤ ‖x - y‖ := by
      have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
      rw [norm_sub_rev x₀ x] at htri; linarith
    have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hsep
    have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp hxy_pos
    rw [Set.indicator_of_mem hy]
    refine (norm_rieszKernelDeriv_le hxy_ne).trans ?_
    have hpow :
        ‖x - y‖ ^ (-(n : ℝ) - 1) ≤ (2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsep
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hny_pos.le,
        show (1 / 2 : ℝ) ^ (-(n : ℝ) - 1) = (2 : ℝ) ^ (n + 1) by
          rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]]
    calc ((n : ℝ) + 2) * ‖x - y‖ ^ (-(n : ℝ) - 1)
        ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) := by gcongr
      _ = ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by ring
  · filter_upwards
      [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball x₀ δ)ᶜᶜ = 0)] with y hy x hx
    have hge : δ ≤ ‖x₀ - y‖ := by
      rwa [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
    have hny_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le hδ hge
    have hxlt : ‖x - x₀‖ < δ / 2 := by simpa [s, dist_eq_norm] using Metric.mem_ball.mp hx
    have hxy_ne : x - y ≠ 0 := by
      have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
      rw [norm_sub_rev x₀ x] at htri
      exact norm_pos_iff.mp (by linarith)
    have hcomp := (hasFDerivAt_rieszLayerKernel hxy_ne).comp x ((hasFDerivAt_id x).sub_const y)
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp.sub_const _

/-- Continuity of `rieszFieldGrad n μ` away from `spt μ`. -/
lemma continuousAt_rieszFieldGrad {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C μ) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ}
    (hδ : 0 < δ) (hx₀ : μ (Metric.ball x₀ δ) = 0) :
    ContinuousAt (rieszFieldGrad n μ) x₀ := by
  let s : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (δ / 2)
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hδ)
  have hs_zero : ∀ x ∈ s, μ (Metric.ball x (δ / 2)) = 0 := fun x hx ↦
    measure_mono_null (fun y hy ↦ Metric.mem_ball.mpr (by
      have h1 : dist y x < δ / 2 := Metric.mem_ball.mp hy
      have h2 : dist x x₀ < δ / 2 := Metric.mem_ball.mp hx
      linarith [dist_triangle y x x₀])) hx₀
  have hbound : Integrable (fun y ↦ (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
      (Metric.ball x₀ δ)ᶜ.indicator (fun y ↦ ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) y) μ := by
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_ball.compl]
    have hcont :
        ContinuousOn (fun y ↦ ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) (Metric.ball x₀ δ)ᶜ :=
      ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const fun y hy ↦ by
        left; change ‖x₀ - y‖ ≠ 0; rw [norm_ne_zero_iff, sub_ne_zero]
        rintro rfl; exact hy (Metric.mem_ball_self hδ)
    refine ⟨hcont.aestronglyMeasurable measurableSet_ball.compl, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ y ∈ (Metric.ball x₀ δ)ᶜ,
        ‖‖x₀ - y‖ ^ (-(n : ℝ) - 1)‖ₑ =
          ENNReal.ofReal (‖x₀ - y‖ ^ (-(n : ℝ) - 1)) := by
      intro y _
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [setLIntegral_congr_fun measurableSet_ball.compl hnorm]
    exact (setLIntegral_rpow_neg_succ_le hμ x₀ hδ).trans_lt ENNReal.ofReal_lt_top
  refine continuousAt_of_dominated
    (F := fun x y ↦ rieszKernelDeriv n (x - y)) ?_ ?_ hbound ?_
  · filter_upwards [hs_nhds] with x hx
    exact (integrable_rieszKernelDeriv_of_measure_ball_zero hμ (half_pos hδ)
      (hs_zero x hx)).aestronglyMeasurable
  · filter_upwards [hs_nhds] with x hx
    filter_upwards
      [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball x₀ δ)ᶜᶜ = 0)] with y hy
    have hge : δ ≤ ‖x₀ - y‖ := by
      rwa [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
    have hny_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le hδ hge
    have hxlt : ‖x - x₀‖ < δ / 2 := by simpa [s, dist_eq_norm] using Metric.mem_ball.mp hx
    have hsep : (1 / 2 : ℝ) * ‖x₀ - y‖ ≤ ‖x - y‖ := by
      have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
      rw [norm_sub_rev x₀ x] at htri; linarith
    have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsep)
    rw [Set.indicator_of_mem hy]
    refine (norm_rieszKernelDeriv_le hxy_ne).trans ?_
    have hpow :
        ‖x - y‖ ^ (-(n : ℝ) - 1) ≤ (2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsep
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hny_pos.le,
        show (1 / 2 : ℝ) ^ (-(n : ℝ) - 1) = (2 : ℝ) ^ (n + 1) by
          rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]]
    calc ((n : ℝ) + 2) * ‖x - y‖ ^ (-(n : ℝ) - 1)
        ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) := by gcongr
      _ = ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by ring
  · filter_upwards
      [mem_ae_iff.mpr (by rwa [compl_compl] : μ (Metric.ball x₀ δ)ᶜᶜ = 0)] with y hy
    have hne : x₀ - y ≠ 0 := by
      intro h; apply hy; rw [sub_eq_zero.mp h]; exact Metric.mem_ball_self hδ
    have hcont_at : ContinuousAt (rieszKernelDeriv n) (x₀ - y) :=
      continuousOn_rieszKernelDeriv.continuousAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hne))
    exact hcont_at.comp (f := fun x ↦ x - y) (continuousAt_id.sub continuousAt_const)

end CanonicalPotentials

section EquivarianceAndRescaling

variable {n : ℕ}

lemma rieszLayerKernel_smul {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszLayerKernel n (r • z) = r ^ (-(n : ℝ)) • rieszLayerKernel n z := by
  by_cases hz : z = 0
  · subst hz; simp [rieszLayerKernel_zero]
  · simp only [rieszLayerKernel_def, norm_smul, Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg z), smul_smul]
    congr 1
    have hrn : r ^ (-(n : ℝ) - 1) * r = r ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add_one hr.ne']; congr 1; ring
    calc (r ^ (-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 1)) * r
        = (r ^ (-(n : ℝ) - 1) * r) * ‖z‖ ^ (-(n : ℝ) - 1) := by ring
      _ = r ^ (-(n : ℝ)) * ‖z‖ ^ (-(n : ℝ) - 1) := by rw [hrn]

lemma rieszLayerKernel_isometry
    (U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszLayerKernel n (U z) = U (rieszLayerKernel n z) := by
  simp [rieszLayerKernel_def, U.norm_map, map_smul]

lemma rieszKernelDeriv_smul {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszKernelDeriv n (r • z) = r ^ (-(n : ℝ) - 1) • rieszKernelDeriv n z := by
  ext v j
  simp only [rieszKernelDeriv_apply, smul_apply, PiLp.smul_apply,
    PiLp.sub_apply, norm_smul, Real.norm_of_nonneg hr.le, inner_smul_left,
    RCLike.conj_to_real, Real.mul_rpow hr.le (norm_nonneg z), smul_eq_mul]
  have hr2 : r ^ (-(n : ℝ) - 3) * r * r = r ^ (-(n : ℝ) - 1) := by
    rw [mul_assoc, ← sq, ← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  calc r ^ (-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 1) * v j -
        (n + 1 : ℝ) * (r ^ (-(n : ℝ) - 3) * ‖z‖ ^ (-(n : ℝ) - 3)) * (r * ⟪z, v⟫) * (r * z j)
      = r ^ (-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 1) * v j -
          (r ^ (-(n : ℝ) - 3) * r * r) *
            ((n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3) * ⟪z, v⟫ * z j) := by ring
    _ = r ^ (-(n : ℝ) - 1) * (‖z‖ ^ (-(n : ℝ) - 1) * v j -
          (n + 1 : ℝ) * ‖z‖ ^ (-(n : ℝ) - 3) * ⟪z, v⟫ * z j) := by rw [hr2]; ring

lemma rieszKernelDeriv_isometry
    (U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z v : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszKernelDeriv n (U z) (U v) = U (rieszKernelDeriv n z v) := by
  simp [rieszKernelDeriv_apply, U.norm_map, U.inner_map_map, map_sub, map_smul]

/-- Rescaled and translated pushforward of an $n$-dimensional measure around $x_0$ at scale $r$:
$\mu_{x_0, r}(A) = r^{-n} \mu(x_0 + r A)$. -/
noncomputable def rescaleMeasure (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  ENNReal.ofReal (r ^ (-(n : ℝ))) • μ.map (fun y ↦ r⁻¹ • (y - x₀))

lemma rescaleMeasure_apply (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : MeasurableSet s) :
    rescaleMeasure n x₀ r μ s =
      ENNReal.ofReal (r ^ (-(n : ℝ))) * μ ((fun y ↦ x₀ + r • y) '' s) := by
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ r⁻¹ • (y - x₀)) :=
    (measurable_id.sub measurable_const).const_smul r⁻¹
  rw [rescaleMeasure, smul_apply, Measure.map_apply hmeas hs, smul_eq_mul]
  congr 2
  ext y
  simp only [mem_preimage, mem_image]
  constructor
  · intro hy
    refine ⟨r⁻¹ • (y - x₀), hy, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  · rintro ⟨w, hw, rfl⟩
    simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne'] using hw

lemma rescaleMeasure_ball (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (z : EuclideanSpace ℝ (Fin (n + 1)))
    (s : ℝ) :
    rescaleMeasure n x₀ r μ (Metric.ball z s) =
      ENNReal.ofReal (r ^ (-(n : ℝ))) * μ (Metric.ball (x₀ + r • z) (r * s)) := by
  rw [rescaleMeasure_apply x₀ hr μ measurableSet_ball]
  congr 2
  ext y
  simp only [mem_image, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [show x₀ + r • w - (x₀ + r • z) = r • (w - z) by module,
      norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_of_pos_left hw hr
  · intro hy
    refine ⟨r⁻¹ • (y - x₀), ?_, ?_⟩
    · have hsub : r⁻¹ • (y - x₀) - z = r⁻¹ • (y - (x₀ + r • z)) := by
        rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]
      exact hy
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

lemma HasUpperGrowth.rescaleMeasure {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C μ) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    HasUpperGrowth n C (MeasureTheory.rescaleMeasure n x₀ r μ) := by
  refine ⟨hμ.1, fun z s hs ↦ ?_⟩
  rw [rescaleMeasure_ball x₀ hr μ z s]
  refine (mul_le_mul_right (hμ.2 (x₀ + r • z) (r * s) (mul_pos hr hs)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_pow,
    show r ^ (-(n : ℝ)) * (C * (r ^ n * s ^ n)) =
        C * ((r ^ (-(n : ℝ)) * r ^ (n : ℝ)) * s ^ n) by rw [Real.rpow_natCast]; ring,
    ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

lemma rescaleMeasure_hausdorffMeasure_restrict (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {r : ℝ} (hr : 0 < r) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    rescaleMeasure n x₀ r (μH[n].restrict E) =
      μH[n].restrict ((fun y ↦ r⁻¹ • (y - x₀)) '' E) := by
  ext s hs
  have hbij : Function.Bijective (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + r • y) := by
    refine ⟨fun a b h ↦ ?_, fun y ↦ ⟨r⁻¹ • (y - x₀), ?_⟩⟩
    · exact smul_right_injective _ hr.ne' (add_left_cancel h)
    · dsimp; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hmap_eq : (fun y ↦ x₀ + r • y) '' (s ∩ (fun y ↦ r⁻¹ • (y - x₀)) '' E) =
      (fun y ↦ x₀ + r • y) '' s ∩ E := by
    ext y; simp only [mem_image, mem_inter_iff]
    constructor
    · rintro ⟨w, ⟨hws, z, hzE, rfl⟩, rfl⟩
      refine ⟨⟨r⁻¹ • (z - x₀), hws, rfl⟩, ?_⟩
      simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hzE
    · rintro ⟨⟨w, hws, rfl⟩, hE⟩
      exact ⟨w, ⟨hws, x₀ + r • w, hE, by simp [smul_smul, inv_mul_cancel₀ hr.ne']⟩, rfl⟩
  have himg_meas : MeasurableSet ((fun y ↦ x₀ + r • y) '' s) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + r • y) :=
      continuous_const.add (continuous_id.const_smul r)
    exact hs.image_of_continuousOn_injOn hcont.continuousOn hbij.1.injOn
  rw [rescaleMeasure_apply x₀ hr _ hs, Measure.restrict_apply himg_meas,
    Measure.restrict_apply hs, ← hmap_eq]
  have hsc : ∀ t : Set (EuclideanSpace ℝ (Fin (n + 1))),
      μH[n] ((fun y ↦ x₀ + r • y) '' t) = ENNReal.ofReal (r ^ (n : ℝ)) * μH[n] t := by
    intro t
    have himg : (fun y ↦ x₀ + r • y) '' t =
        (IsometryEquiv.addLeft x₀) '' ((fun y ↦ r • y) '' t) := by
      ext y; simp [image_image]
    rw [himg, (IsometryEquiv.addLeft x₀).hausdorffMeasure_image]
    have hsm : μH[(n : ℝ)] ((fun y ↦ r • y) '' t) = (‖r‖₊ ^ (n : ℝ)) • μH[(n : ℝ)] t :=
      hausdorffMeasure_smul₀ (by positivity : (0 : ℝ) ≤ n) hr.ne' t
    rw [hsm, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hr]
    congr 2
    exact Real.eNorm_eq_ofReal hr.le
  rw [hsc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

lemma integral_rescaleMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (g : EuclideanSpace ℝ (Fin (n + 1)) → F) :
    ∫ w, g w ∂(rescaleMeasure n x₀ r μ) =
      r ^ (-(n : ℝ)) • ∫ y, g (r⁻¹ • (y - x₀)) ∂μ := by
  let me : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun y ↦ r⁻¹ • (y - x₀)
      invFun := fun w ↦ x₀ + r • w
      left_inv := fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hr.ne']
      right_inv := fun w ↦ by simp [smul_smul, inv_mul_cancel₀ hr.ne']
      measurable_toFun := (measurable_id.sub measurable_const).const_smul r⁻¹
      measurable_invFun := measurable_const.add (measurable_id.const_smul r) }
  rw [rescaleMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  congr 1
  exact integral_map_equiv me g

lemma rieszFieldGrad_rescaleMeasure (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszFieldGrad n (rescaleMeasure n x₀ r μ) z =
      r • rieszFieldGrad n μ (x₀ + r • z) := by
  rw [rieszFieldGrad_def, rieszFieldGrad_def, integral_rescaleMeasure x₀ hr μ]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      rieszKernelDeriv n (z - r⁻¹ • (y - x₀)) =
        r ^ ((n : ℝ) + 1) • rieszKernelDeriv n ((x₀ + r • z) - y) := by
    intro y
    have hsub : z - r⁻¹ • (y - x₀) = r⁻¹ • ((x₀ + r • z) - y) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel
    rw [hsub, rieszKernelDeriv_smul (inv_pos.mpr hr)]
    congr 1
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
    congr 1; ring
  simp_rw [hpt, integral_smul, smul_smul]
  congr 1
  rw [← Real.rpow_add hr, show -(n : ℝ) + ((n : ℝ) + 1) = 1 by ring, Real.rpow_one]

lemma rieszDiff_rescaleMeasure (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszDiff n (rescaleMeasure n x₀ r μ) z₁ z₂ =
      rieszDiff n μ (x₀ + r • z₁) (x₀ + r • z₂) := by
  rw [rieszDiff, rieszDiff, integral_rescaleMeasure x₀ hr μ]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      rieszLayerKernel n (z₁ - r⁻¹ • (y - x₀)) - rieszLayerKernel n (z₂ - r⁻¹ • (y - x₀)) =
        r ^ (n : ℝ) •
          (rieszLayerKernel n ((x₀ + r • z₁) - y) - rieszLayerKernel n ((x₀ + r • z₂) - y)) := by
    intro y
    have hsub : ∀ z, z - r⁻¹ • (y - x₀) = r⁻¹ • ((x₀ + r • z) - y) := fun z ↦ by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel
    rw [hsub z₁, hsub z₂, rieszLayerKernel_smul (inv_pos.mpr hr),
      rieszLayerKernel_smul (inv_pos.mpr hr), ← smul_sub]
    congr 1
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
  simp_rw [hpt, integral_smul, smul_smul]
  rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_smul]

end EquivarianceAndRescaling

end MeasureTheory
