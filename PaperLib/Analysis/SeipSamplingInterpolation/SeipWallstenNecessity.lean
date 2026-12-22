module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.CriticalDensity
import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Seip–Wallstén Sampling Necessity in Bargmann–Fock Space

This module proves the complete necessity direction of the Seip–Wallstén sampling theorem for
`Complex.BargmannFockSpace α` (`α > 0`), together with the sharpness counterexample showing that
passage to a uniformly discrete subset cannot be omitted:

1. **Separated thinning (`exists_uniformlyDiscrete_subset_isSamplingSet_bargmannFock`)**:
   Every `(A, B)`-sampling set `Λ ⊆ ℂ` for `BargmannFockSpace α` contains a uniformly discrete
   subset `Λ' ⊆ Λ` that remains a sampling set for `BargmannFockSpace α`.
2. **Openness in the Gaussian weight and dilation scale**
   (`exists_lt_isSamplingSet_bargmannFock`,
   `exists_one_lt_isSamplingSet_bargmannFock_image_mul_left`):
   Every sampling set `Λ` for `BargmannFockSpace α` remains a sampling set for
   `BargmannFockSpace β` for some strictly larger weight `β > α` (equivalently, `r • Λ` remains
   sampling for `BargmannFockSpace α` for some `r > 1`), proved purely by Gaussian averaging of
   dilated Weyl translates, local holomorphic oscillation, and uniform Fock–Carleson tail bounds.
3. **Seip–Wallstén sampling necessity (`seipWallsten_necessity_bargmannFock`,
   `div_pi_lt_lowerBeurlingDensity_of_isSamplingSet_bargmannFock`)**:
   Every sampling set `Λ` for `BargmannFockSpace α` is a finite union of uniformly discrete sets
   and contains a uniformly discrete subset `Λ' ⊆ Λ` with strict supercritical density
   `α / π < lowerBeurlingDensity Λ'` (hence `α / π < lowerBeurlingDensity Λ`).
4. **Sharpness counterexample
   (`exists_dense_finite_union_uniformlyDiscrete_not_isSamplingSet_bargmannFock`)**:
   For every `α > 0`, there exists a finite union `Λ` of uniformly discrete sets with
   `α / π < lowerBeurlingDensity Λ` that is not a sampling set for `BargmannFockSpace α` (formed
   by shrinking `N`-point clusters around a sparse square lattice).

## Main declarations

- Separated thinning (`Complex`):
  `exists_uniformlyDiscrete_subset_isSamplingSet_bargmannFock`.
- Weight & scale openness (`Complex`):
  `exists_lt_isSamplingSet_bargmannFock`,
  `exists_one_lt_isSamplingSet_bargmannFock_image_mul_left`.
- Seip–Wallstén necessity (`Complex`):
  `seipWallsten_necessity_bargmannFock`,
  `div_pi_lt_lowerBeurlingDensity_of_isSamplingSet_bargmannFock`.
- Sharpness counterexample (`Complex`):
  `exists_dense_finite_union_uniformlyDiscrete_not_isSamplingSet_bargmannFock`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

/-! ### 1. Shared Local-Overlap, Oscillation, and Gaussian-Tail Helpers -/

section SharedHelpers

private lemma isSamplingSet_bargmannFock_iff {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} {A B : ℝ} :
    RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun x : Λ ↦ fockNormKernel α x) A B := by
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) (x : ℂ)) =
      fun x : Λ ↦ fockNormKernel α x := funext fun x ↦ normKerFun_bargmannFockSpace α x
  rw [RKHS.isSamplingSet_iff_isHilbertFrame (fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero α z),
    hfun]

private lemma norm_inner_fockNormKernel_sq {α : ℝ} [Fact (0 < α)]
    (w : ℂ) (f : BargmannFockSpace α) :
    ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2 = ‖f w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2) := by
  rw [inner_fockNormKernel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  congr 1; congr 1; ring

private lemma countable_of_hasBoundedDiskCounts {Λ : Set ℂ} (hB : HasBoundedDiskCounts Λ) :
    Λ.Countable := by
  have hun : Λ = ⋃ n : ℕ, (Λ ∩ closedBall (0 : ℂ) (n + 1)) := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    exact ⟨fun hz ↦ let ⟨n, hn⟩ := exists_nat_gt ‖z‖; ⟨n, hz, hn.le.trans (by linarith)⟩,
      fun ⟨_, hz, _⟩ ↦ hz⟩
  exact hun ▸ countable_iUnion fun n ↦ (hB.finite_inter_closedBall 0 (n + 1)).countable

private lemma ofReal_oscillation_ball_le {α : ℝ} [hα : Fact (0 < α)] (f : BargmannFockSpace α)
    (w : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {z : ℂ} (hz : z ∈ closedBall w δ) :
    ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) +
        ENNReal.ofReal ((8 * Real.exp (2 * α) / α) * δ ^ 2) *
          ∫⁻ ζ in ball w 2, ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure α := by
  have hpos : 0 < α := hα.out
  have hosc := norm_sq_mul_exp_le_oscillation_ball hpos f.differentiable w zero_lt_one hδ hδ1 hz
  have hint := integrableOn_norm_sq_ball_gaussianPlanarMeasure hpos f.differentiable w 2
  have hcoeff : (8 * Real.exp (2 * α * 1 ^ 2) / (α * 1 ^ 4)) * δ ^ 2 =
      (8 * Real.exp (2 * α) / α) * δ ^ 2 := by simp
  rw [hcoeff, mul_one] at hosc
  have hI_nn : 0 ≤ ∫ ζ in ball w 2, ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  calc ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
      ≤ ENNReal.ofReal (2 * (‖f w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) +
          ((8 * Real.exp (2 * α) / α) * δ ^ 2) *
            ∫ ζ in ball w 2, ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α) := ENNReal.ofReal_le_ofReal hosc
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) +
        ENNReal.ofReal ((8 * Real.exp (2 * α) / α) * δ ^ 2) *
          ∫⁻ ζ in ball w 2, ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure α := by
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hI_nn),
          ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul (p := (8 * Real.exp (2 * α) / α) * δ ^ 2) (by positivity),
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

private lemma tsum_ball_indicator_lintegral_le {α : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} (hB : HasBoundedDiskCounts Λ) {R : ℝ} {K : ℕ}
    (hK : ∀ ζ : ℂ, (Λ ∩ closedBall ζ R).Finite ∧ (Λ ∩ closedBall ζ R).ncard ≤ K)
    (a : ℂ) (f : BargmannFockSpace α) :
    (∑' x : Λ, ∫⁻ ζ in ball ((x : ℂ) - a) R,
        ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure α) ≤
      ENNReal.ofReal ((K : ℝ) * ‖f‖ ^ 2) := by
  classical
  have : Countable Λ := (countable_of_hasBoundedDiskCounts hB).to_subtype
  let g : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (‖f ζ‖ ^ 2)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (((f.continuous.norm).pow 2).measurable)
  have hg_int : (∫⁻ ζ, g ζ ∂gaussianPlanarMeasure α) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal f.integrable_norm_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _), f.norm_sq_eq_integral]
  have hcount_pt : ∀ ζ : ℂ,
      (∑' x : Λ, (ball ((x : ℂ) - a) R).indicator g ζ) ≤ (K : ℝ≥0∞) * g ζ := fun ζ ↦ by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let p : Λ → Prop := fun x ↦ ζ ∈ ball ((x : ℂ) - a) R
    let s₀ := s.filter p
    have hsum_eq : (∑ x ∈ s, (ball ((x : ℂ) - a) R).indicator g ζ) = (s₀.card : ℝ≥0∞) * g ζ := by
      rw [← Finset.sum_filter_add_sum_filter_not s p]
      have h1 : ∑ x ∈ s₀, (ball ((x : ℂ) - a) R).indicator g ζ = ∑ _ ∈ s₀, g ζ :=
        Finset.sum_congr rfl fun x hx ↦ indicator_of_mem (Finset.mem_filter.mp hx).2 _
      have h2 : ∑ x ∈ s.filter (fun x ↦ ¬ p x), (ball ((x : ℂ) - a) R).indicator g ζ = 0 :=
        Finset.sum_eq_zero fun x hx ↦ indicator_of_notMem (Finset.mem_filter.mp hx).2 _
      rw [h1, h2, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : s₀.card ≤ K := by
      let hfin := (hK (ζ + a)).1
      have hs'_sub : s₀.image Subtype.val ⊆ hfin.toFinset := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        refine hfin.mem_toFinset.mpr ⟨x.property, ?_⟩
        have hmem : ‖ζ - ((x : ℂ) - a)‖ < R := by
          simpa [p, mem_ball, dist_eq_norm] using (Finset.mem_filter.mp hx).2
        rw [mem_closedBall, dist_eq_norm]
        exact ((congrArg norm (by ring : (x : ℂ) - (ζ + a) = -(ζ - ((x : ℂ) - a)))).trans
          (norm_neg _)).trans_le hmem.le
      calc s₀.card = (s₀.image Subtype.val).card :=
            (Finset.card_image_of_injective s₀ Subtype.val_injective).symm
        _ ≤ hfin.toFinset.card := Finset.card_le_card hs'_sub
        _ = (Λ ∩ closedBall (ζ + a) R).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
        _ ≤ K := (hK (ζ + a)).2
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
  calc (∑' x : Λ, ∫⁻ ζ in ball ((x : ℂ) - a) R, g ζ ∂gaussianPlanarMeasure α)
      = ∑' x : Λ, ∫⁻ ζ, (ball ((x : ℂ) - a) R).indicator g ζ ∂gaussianPlanarMeasure α := by
          simp_rw [lintegral_indicator measurableSet_ball]
    _ = ∫⁻ ζ, ∑' x : Λ, (ball ((x : ℂ) - a) R).indicator g ζ ∂gaussianPlanarMeasure α :=
          (lintegral_tsum fun _ ↦ (hg_meas.indicator measurableSet_ball).aemeasurable).symm
    _ ≤ ∫⁻ ζ, (K : ℝ≥0∞) * g ζ ∂gaussianPlanarMeasure α := lintegral_mono hcount_pt
    _ = (K : ℝ≥0∞) * ∫⁻ ζ, g ζ ∂gaussianPlanarMeasure α := lintegral_const_mul _ hg_meas
    _ = ENNReal.ofReal ((K : ℝ) * ‖f‖ ^ 2) := by
          rw [hg_int, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]

private lemma tsum_shifted_weighted_le_of_boundedDiskCounts {β : ℝ} [hβ : Fact (0 < β)]
    {Λ : Set ℂ} (hB : HasBoundedDiskCounts Λ) {K₁ : ℕ}
    (hK₁ : ∀ ζ : ℂ, (Λ ∩ closedBall ζ 1).Finite ∧ (Λ ∩ closedBall ζ 1).ncard ≤ K₁)
    (a : ℂ) (f : BargmannFockSpace β) :
    (∑' x : Λ, ENNReal.ofReal (‖f ((x : ℂ) - a)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ) - a‖ ^ 2))) ≤
      ENNReal.ofReal ((Real.exp β / β) * (K₁ : ℝ) * ‖f‖ ^ 2) := by
  have hpos : 0 < β := hβ.out
  let c₀ : ℝ := Real.exp β / β
  have hc₀ : 0 ≤ c₀ := by positivity
  have hpt : ∀ x : Λ,
      ENNReal.ofReal (‖f ((x : ℂ) - a)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ) - a‖ ^ 2)) ≤
        ENNReal.ofReal c₀ *
          ∫⁻ ζ in ball ((x : ℂ) - a) 1, ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure β :=
    fun x ↦ by
      have hsub := norm_sq_mul_exp_le_setIntegral_ball hpos f.differentiable ((x : ℂ) - a)
        zero_lt_one
      have hint := integrableOn_norm_sq_ball_gaussianPlanarMeasure hpos f.differentiable
        ((x : ℂ) - a) 1
      have h1 : Real.exp (β * 1 ^ 2) / (β * 1 ^ 2) = c₀ := by simp [c₀]
      rw [h1] at hsub
      exact (ENNReal.ofReal_le_ofReal hsub).trans_eq (by
        rw [ENNReal.ofReal_mul hc₀,
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)])
  calc (∑' x : Λ, ENNReal.ofReal (‖f ((x : ℂ) - a)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ) - a‖ ^ 2)))
      ≤ ∑' x : Λ, ENNReal.ofReal c₀ *
          ∫⁻ ζ in ball ((x : ℂ) - a) 1, ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure β :=
        tsum_le_tsum hpt
    _ = ENNReal.ofReal c₀ *
          ∑' x : Λ, ∫⁻ ζ in ball ((x : ℂ) - a) 1,
            ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure β := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal ((K₁ : ℝ) * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (tsum_ball_indicator_lintegral_le hB hK₁ a f) (by positivity)
    _ = ENNReal.ofReal (c₀ * (K₁ : ℝ) * ‖f‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul hc₀, mul_assoc]

private lemma tsum_oscillation_shift_le {β : ℝ} [hβ : Fact (0 < β)]
    {Λ : Set ℂ} (hB : HasBoundedDiskCounts Λ) {K₂ : ℕ}
    (hK₂ : ∀ ζ : ℂ, (Λ ∩ closedBall ζ 2).Finite ∧ (Λ ∩ closedBall ζ 2).ncard ≤ K₂)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a : ℂ} (ha : ‖a‖ ≤ δ) (f : BargmannFockSpace β) :
    (∑' x : Λ, ENNReal.ofReal (‖f ((x : ℂ) - a)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ) - a‖ ^ 2))) ≤
      ENNReal.ofReal 2 *
          (∑' x : Λ, ENNReal.ofReal (‖f (x : ℂ)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ)‖ ^ 2))) +
        ENNReal.ofReal ((8 * Real.exp (2 * β) / β) * δ ^ 2 * (K₂ : ℝ) * ‖f‖ ^ 2) := by
  have hpos : 0 < β := hβ.out
  let c₁ : ℝ := (8 * Real.exp (2 * β) / β) * δ ^ 2
  have hc₁ : 0 ≤ c₁ := by positivity
  have hpt : ∀ x : Λ,
      ENNReal.ofReal (‖f ((x : ℂ) - a)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ) - a‖ ^ 2)) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (‖f (x : ℂ)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ)‖ ^ 2)) +
          ENNReal.ofReal c₁ *
            ∫⁻ ζ in ball (x : ℂ) 2, ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure β :=
    fun x ↦ ofReal_oscillation_ball_le f (x : ℂ) hδ hδ1
      (by rw [mem_closedBall, dist_eq_norm]; simpa using ha)
  calc (∑' x : Λ, ENNReal.ofReal (‖f ((x : ℂ) - a)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ) - a‖ ^ 2)))
      ≤ ∑' x : Λ,
          (ENNReal.ofReal 2 * ENNReal.ofReal (‖f (x : ℂ)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ)‖ ^ 2)) +
            ENNReal.ofReal c₁ *
              ∫⁻ ζ in ball (x : ℂ) 2, ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure β) :=
        tsum_le_tsum hpt
    _ = ENNReal.ofReal 2 *
            (∑' x : Λ, ENNReal.ofReal (‖f (x : ℂ)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ)‖ ^ 2))) +
          ENNReal.ofReal c₁ *
            (∑' x : Λ, ∫⁻ ζ in ball (x : ℂ) 2,
              ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure β) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal 2 *
            (∑' x : Λ, ENNReal.ofReal (‖f (x : ℂ)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ)‖ ^ 2))) +
          ENNReal.ofReal c₁ * ENNReal.ofReal ((K₂ : ℝ) * ‖f‖ ^ 2) := by
        gcongr
        simpa only [sub_zero] using tsum_ball_indicator_lintegral_le hB hK₂ 0 f
    _ = ENNReal.ofReal 2 *
            (∑' x : Λ, ENNReal.ofReal (‖f (x : ℂ)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ)‖ ^ 2))) +
          ENNReal.ofReal (c₁ * (K₂ : ℝ) * ‖f‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul hc₁]; congr 2; ring

private lemma lintegral_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    (∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-c * ‖z‖ ^ 2))) = ENNReal.ofReal (π / c) := by
  have huniv : gaussianPlanarMeasure c univ = 1 := gaussianPlanarMeasure_univ hc
  rw [gaussianPlanarMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    at huniv
  have hdens : (fun z : ℂ ↦ gaussianPlanarDensity c z) =
      fun z ↦ ENNReal.ofReal (c / π) * ENNReal.ofReal (Real.exp (-c * ‖z‖ ^ 2)) := by
    ext z; rw [gaussianPlanarDensity_apply, ENNReal.ofReal_mul (by positivity)]
  rw [hdens, lintegral_const_mul _ (by fun_prop)] at huniv
  have hcancel : ENNReal.ofReal (π / c) * ENNReal.ofReal (c / π) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),
      show (π / c) * (c / π) = 1 by field_simp [hc.ne', Real.pi_pos.ne'], ENNReal.ofReal_one]
  simpa only [← mul_assoc, hcancel, one_mul, mul_one] using
    congrArg (ENNReal.ofReal (π / c) * ·) huniv

private lemma setLIntegral_exp_neg_mul_norm_sq_compl_closedBall {c R : ℝ} (hc : 0 < c)
    (hR : 0 < R) :
    (∫⁻ z in (closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (Real.exp (-c * ‖z‖ ^ 2))) ≤
      ENNReal.ofReal ((π / c) * Real.exp (-c * R ^ 2)) := by
  let S : Set ℂ := {z : ℂ | R ≤ ‖z‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hsub : (closedBall (0 : ℂ) R)ᶜ ⊆ S := fun z hz ↦
    (by simpa [mem_compl_iff, mem_closedBall, dist_zero_right] using hz : R < ‖z‖).le
  have hint_full : Integrable (fun z : ℂ ↦ Real.exp (-c * ‖z‖ ^ 2)) volume := by
    have h1 := (integrable_gaussianPlanarMeasure_iff hc.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hc 0)
    refine (h1.const_mul ((c / π)⁻¹)).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [pow_zero, smul_eq_mul, mul_one, inv_mul_cancel_left₀ (by positivity)]
  have hval : (∫ z in S, Real.exp (-c * ‖z‖ ^ 2)) = (π / c) * Real.exp (-c * R ^ 2) := by
    rw [← integral_indicator hS_meas,
      (hint_full.indicator hS_meas).integral_eq_integral_circleMap 0]
    have hslice : ∀ r > (0 : ℝ),
        r • (∫ θ in -π..π,
            S.indicator (fun z : ℂ ↦ Real.exp (-c * ‖z‖ ^ 2)) (circleMap 0 r θ)) =
          (Ici R).indicator (fun r : ℝ ↦ 2 * π * (r * Real.exp (-c * r ^ 2))) r := fun r hr ↦ by
      have hn : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
      by_cases hrR : R ≤ r
      · have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ S := fun θ ↦ by simp [S, hn θ, hrR]
        simp_rw [indicator_of_mem (hmem _), hn, intervalIntegral.integral_const,
          show π - -π = 2 * π by ring, smul_eq_mul, indicator_of_mem (mem_Ici.mpr hrR)]
        ring
      · have hnmem : ∀ θ : ℝ, circleMap 0 r θ ∉ S := fun θ ↦ by simp [S, hn θ, hrR]
        have hrR' : r ∉ Ici R := by simpa using hrR
        simp [indicator_of_notMem (hnmem _), indicator_of_notMem hrR']
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hslice r (mem_Ioi.mp hr),
      setIntegral_indicator measurableSet_Ici,
      show Ioi (0 : ℝ) ∩ Ici R = Ici R from inter_eq_right.mpr (Ici_subset_Ioi.mpr hR),
      integral_Ici_eq_integral_Ioi, integral_const_mul]
    let G : ℝ → ℝ := fun r ↦ -(1 / (2 * c)) * Real.exp (-c * r ^ 2)
    have hderiv : ∀ r ∈ Ici R, HasDerivAt G (r * Real.exp (-c * r ^ 2)) r := fun r _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ -c * t ^ 2) (-c * (2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_mul (-c)
      convert hd.exp.const_mul (-(1 / (2 * c))) using 1
      field_simp [hc.ne']
    have htend : Tendsto G atTop (𝓝 0) := by
      have h1 : Tendsto (fun ρ : ℝ ↦ -c * ρ ^ 2) atTop atBot := by
        have hp : Tendsto (fun ρ : ℝ ↦ c * ρ ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop hc (tendsto_pow_atTop (by norm_num))
        simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hp
      simpa [G] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / (2 * c)))
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun r hr ↦ mul_nonneg (hR.trans (mem_Ioi.mp hr)).le (Real.exp_pos _).le) htend]
    dsimp only [G]; field_simp [hc.ne']; ring
  calc (∫⁻ z in (closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (Real.exp (-c * ‖z‖ ^ 2)))
      ≤ ∫⁻ z in S, ENNReal.ofReal (Real.exp (-c * ‖z‖ ^ 2)) := lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ z in S, Real.exp (-c * ‖z‖ ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal ((π / c) * Real.exp (-c * R ^ 2)) := by rw [hval]

end SharedHelpers

/-! ### 2. Separated Thinning Lemma -/

section SeparatedThinning

private lemma exists_maximal_separated_subset (Λ : Set ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Λ' : Set ℂ, Λ' ⊆ Λ ∧ Metric.IsUniformlyDiscreteWith δ Λ' ∧
      ∀ z ∈ Λ, ∃ w ∈ Λ', dist z w < δ := by
  let S : Set (Set ℂ) := {T : Set ℂ | T ⊆ Λ ∧ T.Pairwise fun u v ↦ δ ≤ dist u v}
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ T ∈ c, T ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨sUnion_subset fun T hT ↦ (hc hT).1, ?_⟩, fun T hT ↦ subset_sUnion_of_mem hT⟩
    rintro u ⟨T₁, hT₁, hu⟩ v ⟨T₂, hT₂, hv⟩ huv
    rcases hchain.total hT₁ hT₂ with h12 | h21
    · exact (hc hT₂).2 (h12 hu) hv huv
    · exact (hc hT₁).2 hu (h21 hv) huv
  obtain ⟨Λ', hΛ'_mem, hmax⟩ := zorn_subset S hzorn
  refine ⟨Λ', hΛ'_mem.1, ⟨hδ, hΛ'_mem.2⟩, fun z hz ↦ ?_⟩
  by_contra! hfar
  have hins : insert z Λ' ∈ S := by
    refine ⟨insert_subset hz hΛ'_mem.1, ?_⟩
    intro u hu v hv huv
    rcases mem_insert_iff.mp hu with rfl | hu'
    · rcases mem_insert_iff.mp hv with rfl | hv'
      · exact absurd rfl huv
      · exact hfar v hv'
    · rcases mem_insert_iff.mp hv with rfl | hv'
      · exact dist_comm v u ▸ hfar u hu'
      · exact hΛ'_mem.2 hu' hv' huv
  have hz_mem : z ∈ Λ' := hmax hins (subset_insert z Λ') (mem_insert z Λ')
  have := hfar z hz_mem
  rw [dist_self] at this
  linarith

private lemma tsum_comp_le_mul_of_fiber_card_le {ι κ : Type*} [DecidableEq κ] (proj : ι → κ)
    (K : ℕ) (hfib : ∀ w : κ, ∀ s : Finset ι, (s.filter fun x ↦ proj x = w).card ≤ K)
    (F : κ → ℝ≥0∞) :
    (∑' x : ι, F (proj x)) ≤ (K : ℝ≥0∞) * (∑' w : κ, F w) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  calc ∑ x ∈ s, F (proj x)
      = ∑ w ∈ s.image proj, ∑ x ∈ s.filter (fun x ↦ proj x = w), F (proj x) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem proj hx)]
    _ = ∑ w ∈ s.image proj, ((s.filter (fun x ↦ proj x = w)).card : ℝ≥0∞) * F w := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_congr rfl fun x hx ↦ congrArg F (Finset.mem_filter.mp hx).2,
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ s.image proj, (K : ℝ≥0∞) * F w :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfib w s))
            (by positivity)
    _ = (K : ℝ≥0∞) * ∑ w ∈ s.image proj, F w := (Finset.mul_sum _ _ _).symm
    _ ≤ (K : ℝ≥0∞) * ∑' w : κ, F w :=
          mul_le_mul_of_nonneg_left (sum_le_tsum _) (by positivity)

private lemma lower_bound_of_delta_cover {α : ℝ} [hα : Fact (0 < α)]
    {Λ Λ' : Set ℂ} (hsub : Λ' ⊆ Λ) (hB : HasBoundedDiskCounts Λ) {K₁ K₂ : ℕ}
    (hK₁ : ∀ z : ℂ, (Λ ∩ closedBall z 1).Finite ∧ (Λ ∩ closedBall z 1).ncard ≤ K₁)
    (hK₂ : ∀ z : ℂ, (Λ ∩ closedBall z 2).Finite ∧ (Λ ∩ closedBall z 2).ncard ≤ K₂)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcov : ∀ z ∈ Λ, ∃ w ∈ Λ', dist z w < δ)
    (f : BargmannFockSpace α)
    (hsum_Λ : Summable fun x : Λ ↦ ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2)
    (hsum_Λ' : Summable fun w : Λ' ↦ ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) :
    (∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) ≤
      2 * (K₁ : ℝ) * (∑' w : Λ', ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) +
        ((K₁ : ℝ) * (K₂ : ℝ) * (8 * Real.exp (2 * α) / α) * δ ^ 2) * ‖f‖ ^ 2 := by
  classical
  have hpos : 0 < α := hα.out
  choose proj_val hproj_mem hproj_dist using fun x : Λ ↦ hcov x.val x.property
  let proj : Λ → Λ' := fun x ↦ ⟨proj_val x, hproj_mem x⟩
  have hfib : ∀ w : Λ', ∀ s : Finset Λ, (s.filter fun x ↦ proj x = w).card ≤ K₁ := fun w s ↦ by
    have hs'_sub : (s.filter fun x ↦ proj x = w).image Subtype.val ⊆ (hK₁ (w : ℂ)).1.toFinset :=
      fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hpeq : proj x = w := (Finset.mem_filter.mp hx).2
        refine (hK₁ (w : ℂ)).1.mem_toFinset.mpr ⟨x.property, mem_closedBall.mpr ?_⟩
        exact (by simpa [proj, ← hpeq] using hproj_dist x : dist (x : ℂ) (w : ℂ) < δ).le.trans hδ1
    calc (s.filter fun x ↦ proj x = w).card
        = ((s.filter fun x ↦ proj x = w).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (hK₁ (w : ℂ)).1.toFinset.card := Finset.card_le_card hs'_sub
      _ = (Λ ∩ closedBall (w : ℂ) 1).ncard := (Set.ncard_eq_toFinset_card _ (hK₁ (w : ℂ)).1).symm
      _ ≤ K₁ := (hK₁ (w : ℂ)).2
  let c₁ : ℝ := (8 * Real.exp (2 * α) / α) * δ ^ 2
  have hc₁ : 0 ≤ c₁ := by positivity
  let F : Λ' → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal 2 * ENNReal.ofReal (‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) +
      ENNReal.ofReal c₁ *
        ∫⁻ ζ in ball (w : ℂ) 2, ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure α
  have hpt : ∀ x : Λ, ENNReal.ofReal (‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) ≤ F (proj x) :=
    fun x ↦ by
      rw [norm_inner_fockNormKernel_sq (x : ℂ) f]
      dsimp only [F]; rw [norm_inner_fockNormKernel_sq (proj x : ℂ) f]
      exact ofReal_oscillation_ball_le f (proj x : ℂ) hδ hδ1 (mem_closedBall.mpr (hproj_dist x).le)
  have hK₂' : ∀ ζ : ℂ, (Λ' ∩ closedBall ζ 2).Finite ∧ (Λ' ∩ closedBall ζ 2).ncard ≤ K₂ :=
    fun ζ ↦ ⟨(hK₂ ζ).1.subset (inter_subset_inter_left _ hsub),
      (Set.ncard_le_ncard (inter_subset_inter_left _ hsub) (hK₂ ζ).1).trans (hK₂ ζ).2⟩
  have hball : (∑' w : Λ', ∫⁻ ζ in ball (w : ℂ) 2,
      ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure α) ≤
      ENNReal.ofReal ((K₂ : ℝ) * ‖f‖ ^ 2) := by
    simpa only [sub_zero] using tsum_ball_indicator_lintegral_le (hB.subset hsub) hK₂' 0 f
  have hennr :
      ENNReal.ofReal (∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) ≤
        ENNReal.ofReal (2 * (K₁ : ℝ) * (∑' w : Λ', ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) +
          ((K₁ : ℝ) * (K₂ : ℝ) * (8 * Real.exp (2 * α) / α) * δ ^ 2) * ‖f‖ ^ 2) := by
    calc ENNReal.ofReal (∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2)
        = ∑' x : Λ, ENNReal.ofReal (‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_Λ
      _ ≤ ∑' x : Λ, F (proj x) := tsum_le_tsum hpt
      _ ≤ (K₁ : ℝ≥0∞) * ∑' w : Λ', F w := tsum_comp_le_mul_of_fiber_card_le proj K₁ hfib F
      _ = (K₁ : ℝ≥0∞) * (ENNReal.ofReal 2 *
            (∑' w : Λ', ENNReal.ofReal (‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2)) +
            ENNReal.ofReal c₁ * (∑' w : Λ', ∫⁻ ζ in ball (w : ℂ) 2,
              ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure α)) := by
          dsimp only [F]; rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ (K₁ : ℝ≥0∞) * (ENNReal.ofReal 2 *
              ENNReal.ofReal (∑' w : Λ', ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) +
            ENNReal.ofReal c₁ * ENNReal.ofReal ((K₂ : ℝ) * ‖f‖ ^ 2)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_Λ']
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hball (by positivity))) (by positivity)
      _ = ENNReal.ofReal (2 * (K₁ : ℝ) * (∑' w : Λ', ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) +
            ((K₁ : ℝ) * (K₂ : ℝ) * (8 * Real.exp (2 * α) / α) * δ ^ 2) * ‖f‖ ^ 2) := by
          rw [← ENNReal.ofReal_natCast K₁, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul hc₁,
            ← ENNReal.ofReal_add (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ sq_nonneg _))
              (by positivity),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg K₁)]
          congr 1; dsimp only [c₁]; ring
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)) (by positivity))).mp hennr

private lemma summable_and_tsum_le_of_subset {X : Type*} {Λ Λ' : Set X} (hsub : Λ' ⊆ Λ)
    (g : X → ℝ) (hnn : ∀ x, 0 ≤ g x) (hsum : Summable fun x : Λ ↦ g x) :
    Summable (fun w : Λ' ↦ g w) ∧ (∑' w : Λ', g w) ≤ ∑' x : Λ, g x := by
  let incl : Λ' → Λ := fun w ↦ ⟨w.val, hsub w.property⟩
  have hincl : Function.Injective incl := fun u v h ↦
    Subtype.ext (congrArg (Subtype.val : Λ → X) h)
  exact ⟨hsum.comp_injective hincl, tsum_comp_le_tsum_of_inj hsum (fun _ ↦ hnn _) hincl⟩

/-- **Separated thinning lemma**: every `(A, B)`-sampling set `Λ` for `BargmannFockSpace α`
(`α > 0`) contains a uniformly discrete subset `Λ' ⊆ Λ` that is still a sampling set for
`BargmannFockSpace α`. -/
theorem exists_uniformlyDiscrete_subset_isSamplingSet_bargmannFock {α : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} {A B : ℝ} (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) :
    ∃ Λ' : Set ℂ, Λ' ⊆ Λ ∧ Metric.IsUniformlyDiscrete Λ' ∧
      ∃ A' B' : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ' A' B' := by
  have hpos : 0 < α := hα.out
  obtain ⟨hA, hAB, hbound⟩ :=
    InnerProductSpace.isHilbertFrame_iff.mp (isSamplingSet_bargmannFock_iff.mp hs)
  have hB_cnt := hasBoundedDiskCounts_of_isSamplingSet_bargmannFock hs
  obtain ⟨K₁, hK₁⟩ := hB_cnt.forall_radius zero_lt_one
  obtain ⟨K₂, hK₂⟩ := hB_cnt.forall_radius (show (0 : ℝ) < 2 by norm_num)
  have hK₁_pos : 0 < K₁ := by
    by_contra hK0
    have hK₁_eq : K₁ = 0 := Nat.eq_zero_of_not_pos hK0
    have hΛ_emp : IsEmpty Λ := ⟨fun x ↦ by
      have hpos_card := (Set.ncard_pos (hK₁ (x : ℂ)).1).mpr
        ⟨(x : ℂ), x.property, mem_closedBall_self zero_le_one⟩
      exact absurd (hpos_card.trans_le (hK₁_eq ▸ (hK₁ (x : ℂ)).2)) (Nat.lt_irrefl 0)⟩
    obtain ⟨f₀, hf₀⟩ : ∃ f : BargmannFockSpace α, ‖f‖ = 1 :=
      ⟨fockNormKernel α (0 : ℂ), norm_fockNormKernel (0 : ℂ)⟩
    have hlow := (hbound f₀).2.1
    rw [hf₀, one_pow, mul_one, tsum_empty] at hlow
    linarith only [hA, hlow]
  let C_tot : ℝ := (K₁ : ℝ) * (K₂ : ℝ) * (8 * Real.exp (2 * α) / α)
  have hC_tot : 0 ≤ C_tot :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg K₁) (Nat.cast_nonneg K₂))
      (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hpos.le)
  have hC1_pos : 0 < C_tot + 1 := by linarith only [hC_tot]
  have hrad_pos : 0 < A / (2 * (C_tot + 1)) :=
    div_pos hA (mul_pos zero_lt_two hC1_pos)
  obtain ⟨δ, hδ, hδ1, hCδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C_tot * δ ^ 2 ≤ A / 2 := by
    refine ⟨min 1 (Real.sqrt (A / (2 * (C_tot + 1)))),
      lt_min zero_lt_one (Real.sqrt_pos.mpr hrad_pos), min_le_left _ _, ?_⟩
    have hsq : (min 1 (Real.sqrt (A / (2 * (C_tot + 1))))) ^ 2 ≤ A / (2 * (C_tot + 1)) :=
      (pow_le_pow_left₀ (le_min zero_le_one (Real.sqrt_nonneg _)) (min_le_right _ _) 2).trans_eq
        (Real.sq_sqrt hrad_pos.le)
    calc C_tot * (min 1 (Real.sqrt (A / (2 * (C_tot + 1))))) ^ 2
        ≤ C_tot * (A / (2 * (C_tot + 1))) := mul_le_mul_of_nonneg_left hsq hC_tot
      _ = (C_tot / (C_tot + 1)) * (A / 2) := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ 1 * (A / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one hC1_pos).mpr (by linarith only [hC_tot])) (half_pos hA).le
      _ = A / 2 := one_mul _
  obtain ⟨Λ', hΛ'_sub, hΛ'_ud, hcov⟩ := exists_maximal_separated_subset Λ hδ
  have hK₁_real_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr hK₁_pos
  have hK₁_real : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_pos
  refine ⟨Λ', hΛ'_sub, hΛ'_ud.isUniformlyDiscrete, A / (4 * (K₁ : ℝ)), B, ?_⟩
  rw [isSamplingSet_bargmannFock_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨div_pos hA (mul_pos (by norm_num) hK₁_real_pos),
    (div_le_self hA.le (by linarith only [hK₁_real] : (1 : ℝ) ≤ 4 * (K₁ : ℝ))).trans hAB,
    fun f ↦ ?_⟩
  obtain ⟨hsum_Λ, hlow_Λ, hupp_Λ⟩ := hbound f
  obtain ⟨hsum_Λ', hle_Λ'⟩ := summable_and_tsum_le_of_subset hΛ'_sub
    (fun z : ℂ ↦ ‖⟪fockNormKernel α z, f⟫_ℂ‖ ^ 2) (fun _ ↦ sq_nonneg _) hsum_Λ
  refine ⟨hsum_Λ', ?_, hle_Λ'.trans hupp_Λ⟩
  have h1 : A * ‖f‖ ^ 2 ≤
      2 * (K₁ : ℝ) * (∑' w : Λ', ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) + (A / 2) * ‖f‖ ^ 2 :=
    (hlow_Λ.trans (lower_bound_of_delta_cover hΛ'_sub hB_cnt hK₁ hK₂ hδ hδ1 hcov f hsum_Λ
      hsum_Λ')).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCδ (sq_nonneg ‖f‖)))
  have hhalf : (A / 2) * ‖f‖ ^ 2 ≤
      2 * (K₁ : ℝ) * (∑' w : Λ', ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) := by
    generalize (∑' w : Λ', ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2) = S' at h1 ⊢
    linarith only [h1]
  calc A / (4 * (K₁ : ℝ)) * ‖f‖ ^ 2 = ((A / 2) * ‖f‖ ^ 2) / (2 * (K₁ : ℝ)) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ ≤ ∑' w : Λ', ‖⟪fockNormKernel α (w : ℂ), f⟫_ℂ‖ ^ 2 :=
        (div_le_iff₀' (mul_pos zero_lt_two hK₁_real_pos)).mpr hhalf

end SeparatedThinning

/-! ### 3. Openness of Sampling in the Gaussian Weight and Dilation Scale -/

section SamplingOpenness

private lemma integrable_comp_real_mul {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    {F : ℂ → E} (hF : Integrable F volume) :
    Integrable (fun z : ℂ ↦ F ((r : ℂ) * z)) volume := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : MeasurableEmbedding (((r : ℂ) * ·) : ℂ → ℂ) :=
    (Homeomorph.mulLeft₀ _ hc).measurableEmbedding
  let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ (r : ℂ)).restrictScalars ℝ
  have hdet : LinearMap.det L = ‖(r : ℂ)‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_mulLeft, Complex.normSq_eq_norm_sq]
  have hdet_ne : LinearMap.det L ≠ 0 := by rw [hdet]; simp [hr.ne']
  have hmap : Measure.map (((r : ℂ) * ·) : ℂ → ℂ) (volume : Measure ℂ) =
      ENNReal.ofReal ((‖(r : ℂ)‖ ^ 2)⁻¹) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) (f := L) hdet_ne
    have hcoe : (L : ℂ → ℂ) = ((r : ℂ) * ·) := rfl
    rwa [hcoe, hdet, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))] at h
  have hne : ENNReal.ofReal ((‖(r : ℂ)‖ ^ 2)⁻¹) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hc)))
  exact he.integrable_map_iff.mp
    (by rw [hmap, integrable_smul_measure hne ENNReal.ofReal_ne_top]; exact hF)

private lemma memLp_dilated_weyl {α β ε r : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]
    (hε : 0 < ε) (hr : 0 < r) (hrel : β * r ^ 2 + ε = α)
    (w : ℂ) (f : BargmannFockSpace β) :
    MemLp (fun z : ℂ ↦ (weylTranslation β (-w) f : ℂ → ℂ) ((r : ℂ) * z)) 2
      (gaussianPlanarMeasure α) := by
  have hα_pos : 0 < α := hα.out
  have hβ_pos : 0 < β := hβ.out
  let g : BargmannFockSpace β := weylTranslation β (-w) f
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ (g : ℂ → ℂ) ((r : ℂ) * z)) := by
    have hg := g.differentiable; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable,
    integrable_gaussianPlanarMeasure_iff hα_pos.le]
  have hg_int : Integrable (fun u : ℂ ↦ ((β / π) * Real.exp (-β * ‖u‖ ^ 2)) • ‖g u‖ ^ 2) volume :=
    (integrable_gaussianPlanarMeasure_iff hβ_pos.le).mp g.integrable_norm_sq
  have hdom : Integrable (fun z : ℂ ↦
      (α / β) * (((β / π) * Real.exp (-β * ‖(r : ℂ) * z‖ ^ 2)) • ‖g ((r : ℂ) * z)‖ ^ 2)) volume :=
    (integrable_comp_real_mul hr hg_int).const_mul (α / β)
  refine hdom.mono' (by have hgc := g.continuous; fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by dsimp only [smul_eq_mul]; positivity)]
  dsimp only [smul_eq_mul]
  have hnorm_rz : ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow]
  have hexp_eq : Real.exp (-α * ‖z‖ ^ 2) =
      Real.exp (-β * ‖(r : ℂ) * z‖ ^ 2) * Real.exp (-ε * ‖z‖ ^ 2) := by
    rw [← Real.exp_add, hnorm_rz]; congr 1; linear_combination -‖z‖ ^ 2 * hrel.symm
  have hexp_le : Real.exp (-ε * ‖z‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
  rw [hexp_eq]
  calc (α / π) * (Real.exp (-β * ‖(r : ℂ) * z‖ ^ 2) * Real.exp (-ε * ‖z‖ ^ 2)) *
        ‖g ((r : ℂ) * z)‖ ^ 2
      ≤ (α / π) * (Real.exp (-β * ‖(r : ℂ) * z‖ ^ 2) * 1) * ‖g ((r : ℂ) * z)‖ ^ 2 := by gcongr
    _ = (α / β) * ((β / π) * Real.exp (-β * ‖(r : ℂ) * z‖ ^ 2) * ‖g ((r : ℂ) * z)‖ ^ 2) := by
        field_simp [hβ_pos.ne', Real.pi_pos.ne']

private lemma lintegral_dilated_weyl_pointwise {α β ε r A B : ℝ}
    [hα : Fact (0 < α)] [hβ : Fact (0 < β)] {Λ : Set ℂ}
    (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B)
    (hε : 0 < ε) (hr : 0 < r) (hrel : β * r ^ 2 + ε = α)
    (f : BargmannFockSpace β) (w : ℂ) :
    let Φ : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (‖f u‖ ^ 2 * Real.exp (-β * ‖u‖ ^ 2))
    ENNReal.ofReal (A * (α / π)) *
        (∫⁻ z : ℂ, Φ ((r : ℂ) * z + w) * ENNReal.ofReal (Real.exp (-ε * ‖z‖ ^ 2))) ≤
      ∑' x : Λ, Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * ((x : ℂ) - w)) *
        ENNReal.ofReal (Real.exp (-ε * ‖(x : ℂ) - w‖ ^ 2)) := by
  intro Φ
  have hα_pos : 0 < α := hα.out
  have hA : 0 < A :=
    (InnerProductSpace.isHilbertFrame_iff.mp (isSamplingSet_bargmannFock_iff.mp hs)).1
  let g : BargmannFockSpace β := weylTranslation β (-w) f
  have hdiff_hw : Differentiable ℂ (fun z : ℂ ↦ (g : ℂ → ℂ) ((r : ℂ) * z)) := by
    have hg := g.differentiable; fun_prop
  have hmem_hw : MemLp (fun z : ℂ ↦ (g : ℂ → ℂ) ((r : ℂ) * z)) 2 (gaussianPlanarMeasure α) :=
    memLp_dilated_weyl hε hr hrel w f
  let hw : BargmannFockSpace α := BargmannFockSpace.ofEntire hdiff_hw hmem_hw
  have hmod_hw : ∀ z : ℂ,
      ‖hw z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) =
        (‖f ((r : ℂ) * z + w)‖ ^ 2 * Real.exp (-β * ‖(r : ℂ) * z + w‖ ^ 2)) *
          Real.exp (-ε * ‖z‖ ^ 2) := fun z ↦ by
    have hweyl := congrArg (· ^ 2) (norm_weylTranslation_apply_mul_exp (-w) f ((r : ℂ) * z))
    simp only [sub_neg_eq_add, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat] at hweyl
    have h2b : ∀ t : ℝ, 2 * (-(β / 2) * t) = -β * t := fun t ↦ by ring
    simp_rw [h2b] at hweyl
    have hnorm_rz : ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow]
    have hexp : Real.exp (-α * ‖z‖ ^ 2) =
        Real.exp (-β * ‖(r : ℂ) * z‖ ^ 2) * Real.exp (-ε * ‖z‖ ^ 2) := by
      rw [← Real.exp_add, hnorm_rz]; congr 1; linear_combination -‖z‖ ^ 2 * hrel.symm
    rw [BargmannFockSpace.ofEntire_apply hdiff_hw hmem_hw z, hexp, ← mul_assoc]
    dsimp only [g]
    rw [hweyl]
  have hs_shift : RKHS.IsSamplingSet (BargmannFockSpace α) ((· + (-w)) '' Λ) A B :=
    (isSamplingSet_bargmannFock_image_add_right_iff Λ (-w) A B).mpr hs
  obtain ⟨hsum_s, hlow_s, -⟩ :=
    (InnerProductSpace.isHilbertFrame_iff.mp (isSamplingSet_bargmannFock_iff.mp hs_shift)).2.2 hw
  let σ : Λ ≃ ↥((· + (-w)) '' Λ) := Equiv.Set.image (· + (-w)) Λ (add_left_injective (-w))
  have hnorm_hw_eq : ENNReal.ofReal (A * ‖hw‖ ^ 2) =
      ENNReal.ofReal (A * (α / π)) *
        ∫⁻ z : ℂ, Φ ((r : ℂ) * z + w) * ENNReal.ofReal (Real.exp (-ε * ‖z‖ ^ 2)) := by
    have hint_hw : Integrable (fun z : ℂ ↦ ‖hw z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) volume := by
      have h1 := (integrable_gaussianPlanarMeasure_iff hα_pos.le).mp hw.integrable_norm_sq
      refine (h1.const_mul (π / α)).congr (ae_of_all _ fun z ↦ ?_)
      dsimp only [smul_eq_mul]; field_simp [hα_pos.ne', Real.pi_pos.ne']
    rw [hw.norm_sq_eq_integral, integral_gaussianPlanarMeasure hα_pos.le]
    have hre : (∫ z : ℂ, ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • ‖hw z‖ ^ 2) =
        (α / π) * ∫ z : ℂ, ‖hw z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [smul_eq_mul]; ring)
    rw [hre, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_hw (ae_of_all _ fun _ ↦ by positivity)]
    congr 1; exact lintegral_congr fun z ↦ by rw [hmod_hw z, ENNReal.ofReal_mul (by positivity)]
  have hrhs_eq :
      (∑' y : ↥((· + (-w)) '' Λ), ENNReal.ofReal (‖⟪fockNormKernel α (y : ℂ), hw⟫_ℂ‖ ^ 2)) =
        ∑' x : Λ, Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * ((x : ℂ) - w)) *
          ENNReal.ofReal (Real.exp (-ε * ‖(x : ℂ) - w‖ ^ 2)) := by
    rw [← σ.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    change ENNReal.ofReal (‖⟪fockNormKernel α ((x : ℂ) + (-w)), hw⟫_ℂ‖ ^ 2) = _
    rw [norm_inner_fockNormKernel_sq, ← sub_eq_add_neg, hmod_hw ((x : ℂ) - w),
      ENNReal.ofReal_mul (by positivity)]
    rw [show (r : ℂ) * ((x : ℂ) - w) + w =
      (x : ℂ) - ((1 - r : ℝ) : ℂ) * ((x : ℂ) - w) by push_cast; ring]
  calc ENNReal.ofReal (A * (α / π)) *
          (∫⁻ z : ℂ, Φ ((r : ℂ) * z + w) * ENNReal.ofReal (Real.exp (-ε * ‖z‖ ^ 2)))
      = ENNReal.ofReal (A * ‖hw‖ ^ 2) := hnorm_hw_eq.symm
    _ ≤ ENNReal.ofReal (∑' y : ↥((· + (-w)) '' Λ),
          ‖⟪fockNormKernel α (y : ℂ), hw⟫_ℂ‖ ^ 2) := ENNReal.ofReal_le_ofReal hlow_s
    _ = ∑' y : ↥((· + (-w)) '' Λ),
          ENNReal.ofReal (‖⟪fockNormKernel α (y : ℂ), hw⟫_ℂ‖ ^ 2) :=
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_s
    _ = ∑' x : Λ, Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * ((x : ℂ) - w)) *
          ENNReal.ofReal (Real.exp (-ε * ‖(x : ℂ) - w‖ ^ 2)) := hrhs_eq

/-- **Openness of sampling in the Gaussian weight parameter `α`**: if `Λ` is an `(A, B)`-sampling
set for `BargmannFockSpace α` (`α > 0`), then there exists `β > α` such that `Λ` remains a sampling
set for `BargmannFockSpace β`. -/
theorem exists_lt_isSamplingSet_bargmannFock {α : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} {A B : ℝ} (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) :
    ∃ β : ℝ, α < β ∧ ∀ [Fact (0 < β)], ∃ A' B' : ℝ,
      RKHS.IsSamplingSet (BargmannFockSpace β) Λ A' B' := by
  have hα_pos : 0 < α := hα.out
  have hA : 0 < A :=
    (InnerProductSpace.isHilbertFrame_iff.mp (isSamplingSet_bargmannFock_iff.mp hs)).1
  have hB_cnt := hasBoundedDiskCounts_of_isSamplingSet_bargmannFock hs
  have : Countable Λ := (countable_of_hasBoundedDiskCounts hB_cnt).to_subtype
  obtain ⟨K₁, hK₁⟩ := hB_cnt.forall_radius zero_lt_one
  obtain ⟨K₂, hK₂⟩ := hB_cnt.forall_radius (show (0 : ℝ) < 2 by norm_num)
  let B_max : ℝ := (Real.exp (2 * α) / α) * (K₁ : ℝ)
  let C_max : ℝ := (8 * Real.exp (4 * α) / α) * (K₂ : ℝ)
  have hB_max : 0 ≤ B_max := by positivity
  have hC_max : 0 ≤ C_max := by positivity
  let M_tail : ℝ := max 1 (Real.log (8 * (B_max + 1) / A))
  have hM_pos : 0 < M_tail := zero_lt_one.trans_le (le_max_left _ _)
  have htail_small : B_max * Real.exp (-M_tail) ≤ A / 8 := by
    have hexp_le : Real.exp (-M_tail) ≤ A / (8 * (B_max + 1)) := by
      calc Real.exp (-M_tail)
          ≤ Real.exp (-Real.log (8 * (B_max + 1) / A)) :=
            Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        _ = (Real.exp (Real.log (8 * (B_max + 1) / A)))⁻¹ := Real.exp_neg _
        _ = A / (8 * (B_max + 1)) := by rw [Real.exp_log (by positivity), inv_div]
    calc B_max * Real.exp (-M_tail)
        ≤ B_max * (A / (8 * (B_max + 1))) := mul_le_mul_of_nonneg_left hexp_le hB_max
      _ = (B_max / (B_max + 1)) * (A / 8) := by field_simp
      _ ≤ 1 * (A / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = A / 8 := one_mul _
  let ε : ℝ := min (α / 4)
    (min (α ^ 2 / (4 * M_tail)) (A * α ^ 2 / (32 * (C_max + 1) * M_tail)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_α : ε ≤ α / 4 := min_le_left _ _
  have hε_δ : ε ≤ α ^ 2 / (4 * M_tail) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_osc : ε ≤ A * α ^ 2 / (32 * (C_max + 1) * M_tail) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let β : ℝ := α + ε
  refine ⟨β, by dsimp only [β]; linarith, fun [hβ : Fact (0 < β)] ↦ ?_⟩
  have hβ_pos : 0 < β := hβ.out
  have hβ_le : β ≤ 2 * α := by dsimp only [β]; linarith
  have hα_div_β : (1 : ℝ) / 2 ≤ α / β := by
    rw [div_le_div_iff₀ zero_lt_two hβ_pos]; dsimp only [β]; linarith
  let r : ℝ := Real.sqrt ((α - ε) / β)
  have hα_sub_ε : 0 < α - ε := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hα_sub_ε hβ_pos)
  have hr_sq : r ^ 2 = (α - ε) / β := Real.sq_sqrt (div_pos hα_sub_ε hβ_pos).le
  have hrel : β * r ^ 2 + ε = α := by rw [hr_sq, mul_div_cancel₀ _ hβ_pos.ne']; ring
  have hr_lt_one : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr
    (by simpa using (div_lt_one hβ_pos).mpr (by dsimp only [β]; linarith))
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have h1r_le : 1 - r ≤ 2 * ε / α := by
    have hsq1 : 1 - r ^ 2 = 2 * ε / β := by
      rw [hr_sq]; dsimp only [β]; field_simp [hβ_pos.ne']; ring
    calc 1 - r ≤ 1 - r ^ 2 := by nlinarith
      _ = 2 * ε / β := hsq1
      _ ≤ 2 * ε / α :=
          div_le_div_of_nonneg_left (by positivity) hα_pos (by dsimp only [β]; linarith)
  let R : ℝ := Real.sqrt (M_tail / ε)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hM_pos hε)
  have hR_sq : R ^ 2 = M_tail / ε := Real.sq_sqrt (div_pos hM_pos hε).le
  have hεR2 : ε * R ^ 2 = M_tail := by rw [hR_sq, mul_div_cancel₀ _ hε.ne']
  let δ : ℝ := (1 - r) * R
  have hδ_pos : 0 < δ := mul_pos h1r_pos hR_pos
  have hδ_sq_le : δ ^ 2 ≤ (4 * M_tail / α ^ 2) * ε := by
    calc δ ^ 2 = (1 - r) ^ 2 * R ^ 2 := mul_pow _ _ 2
      _ ≤ (2 * ε / α) ^ 2 * (M_tail / ε) := by
          rw [hR_sq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1r_pos.le h1r_le 2) (by positivity)
      _ = (4 * M_tail / α ^ 2) * ε := by field_simp [hα_pos.ne', hε.ne']; ring
  have hδ_le_one : δ ≤ 1 := (sq_le_sq₀ hδ_pos.le zero_le_one).mp <| by
    calc δ ^ 2 ≤ (4 * M_tail / α ^ 2) * ε := hδ_sq_le
      _ ≤ (4 * M_tail / α ^ 2) * (α ^ 2 / (4 * M_tail)) :=
          mul_le_mul_of_nonneg_left hε_δ (by positivity)
      _ = 1 ^ 2 := by field_simp [hα_pos.ne', hM_pos.ne']
  have hosc_small : C_max * δ ^ 2 ≤ A / 8 := by
    calc C_max * δ ^ 2 ≤ C_max * ((4 * M_tail / α ^ 2) * ε) :=
          mul_le_mul_of_nonneg_left hδ_sq_le hC_max
      _ ≤ C_max * ((4 * M_tail / α ^ 2) * (A * α ^ 2 / (32 * (C_max + 1) * M_tail))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_osc (by positivity)) hC_max
      _ = (C_max / (C_max + 1)) * (A / 8) := by field_simp [hα_pos.ne', hM_pos.ne']; ring
      _ ≤ 1 * (A / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = A / 8 := one_mul _
  have hBβ_le : Real.exp β / β ≤ Real.exp (2 * α) / α :=
    div_le_div₀ (by positivity) (Real.exp_le_exp.mpr hβ_le) hα_pos (by dsimp only [β]; linarith)
  have hCβ_le : 8 * Real.exp (2 * β) / β ≤ 8 * Real.exp (4 * α) / α :=
    div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
      hα_pos (by dsimp only [β]; linarith)
  refine ⟨A / 8, max B_max (A / 8), ?_⟩
  rw [isSamplingSet_bargmannFock_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨by positivity, le_max_right _ _, fun f ↦ ?_⟩
  have hupp_ennr : (∑' x : Λ, ENNReal.ofReal (‖⟪fockNormKernel β (x : ℂ), f⟫_ℂ‖ ^ 2)) ≤
      ENNReal.ofReal (B_max * ‖f‖ ^ 2) := by
    simp_rw [norm_inner_fockNormKernel_sq]
    have h0 := tsum_shifted_weighted_le_of_boundedDiskCounts hB_cnt hK₁ 0 f
    simp only [sub_zero] at h0
    exact h0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBβ_le (Nat.cast_nonneg K₁)) (sq_nonneg _)))
  have hfin_B : ∀ s : Finset Λ,
      ∑ x ∈ s, ‖⟪fockNormKernel β (x : ℂ), f⟫_ℂ‖ ^ 2 ≤ B_max * ‖f‖ ^ 2 := fun s ↦
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      exact (sum_le_tsum s).trans hupp_ennr
  have hsum_f : Summable (fun x : Λ ↦ ‖⟪fockNormKernel β (x : ℂ), f⟫_ℂ‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_B
  refine ⟨hsum_f, ?_, (hsum_f.tsum_le_of_sum_le hfin_B).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  set S_β : ℝ := ∑' x : Λ, ‖⟪fockNormKernel β (x : ℂ), f⟫_ℂ‖ ^ 2
  have hS_β_nn : 0 ≤ S_β := tsum_nonneg fun _ ↦ sq_nonneg _
  set E_osc : ℝ := C_max * δ ^ 2
  set E_tail : ℝ := B_max * Real.exp (-M_tail)
  let Φ : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (‖f u‖ ^ 2 * Real.exp (-β * ‖u‖ ^ 2))
  have hΦ_meas : Measurable Φ := by have hfc := f.continuous; dsimp only [Φ]; fun_prop
  have hΦ_int : (∫⁻ u : ℂ, Φ u) = ENNReal.ofReal ((π / β) * ‖f‖ ^ 2) := by
    have hint_g := (integrable_gaussianPlanarMeasure_iff hβ_pos.le).mp f.integrable_norm_sq
    have heq : (fun u : ℂ ↦ ‖f u‖ ^ 2 * Real.exp (-β * ‖u‖ ^ 2)) =
        fun u ↦ (π / β) * (((β / π) * Real.exp (-β * ‖u‖ ^ 2)) • ‖f u‖ ^ 2) := by
      ext u; rw [smul_eq_mul]; field_simp [hβ_pos.ne', Real.pi_pos.ne']
    have hint : Integrable (fun u : ℂ ↦ ‖f u‖ ^ 2 * Real.exp (-β * ‖u‖ ^ 2)) volume :=
      heq ▸ hint_g.const_mul (π / β)
    dsimp only [Φ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      heq, integral_const_mul, ← integral_gaussianPlanarMeasure hβ_pos.le, ← f.norm_sq_eq_integral]
  have hlhs_int :
      (∫⁻ w : ℂ, ENNReal.ofReal (A * (α / π)) *
          (∫⁻ z : ℂ, Φ ((r : ℂ) * z + w) * ENNReal.ofReal (Real.exp (-ε * ‖z‖ ^ 2)))) =
        ENNReal.ofReal ((π / ε) * ((α / β) * A * ‖f‖ ^ 2)) := by
    have hmeas_prod : Measurable (fun p : ℂ × ℂ ↦
        Φ ((r : ℂ) * p.2 + p.1) * ENNReal.ofReal (Real.exp (-ε * ‖p.2‖ ^ 2))) :=
      (hΦ_meas.comp (by fun_prop)).mul (by fun_prop)
    rw [lintegral_const_mul _ hmeas_prod.lintegral_prod_right',
      lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ z : ℂ,
        (∫⁻ w : ℂ, Φ ((r : ℂ) * z + w) * ENNReal.ofReal (Real.exp (-ε * ‖z‖ ^ 2))) =
          ENNReal.ofReal (Real.exp (-ε * ‖z‖ ^ 2)) * ENNReal.ofReal ((π / β) * ‖f‖ ^ 2) :=
      fun z ↦ by
        have hm : Measurable (fun w : ℂ ↦ Φ ((r : ℂ) * z + w)) := hΦ_meas.comp (by fun_prop)
        rw [lintegral_mul_const _ hm, lintegral_add_left_eq_self Φ ((r : ℂ) * z), hΦ_int, mul_comm]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_neg_mul_norm_sq hε,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hβ_pos.ne', hε.ne', Real.pi_pos.ne']
  let S_v : ℂ → ℝ≥0∞ := fun v ↦ ∑' x : Λ, Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * v)
  have hrhs_int :
      (∫⁻ w : ℂ, ∑' x : Λ, Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * ((x : ℂ) - w)) *
          ENNReal.ofReal (Real.exp (-ε * ‖(x : ℂ) - w‖ ^ 2))) =
        ∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * S_v v := by
    have hm_w : ∀ x : Λ, AEMeasurable (fun w : ℂ ↦
        Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * ((x : ℂ) - w)) *
          ENNReal.ofReal (Real.exp (-ε * ‖(x : ℂ) - w‖ ^ 2))) volume :=
      fun x ↦ ((hΦ_meas.comp (by fun_prop)).mul (by fun_prop)).aemeasurable
    rw [lintegral_tsum hm_w]
    have hsub_x : ∀ x : Λ,
        (∫⁻ w : ℂ, Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * ((x : ℂ) - w)) *
            ENNReal.ofReal (Real.exp (-ε * ‖(x : ℂ) - w‖ ^ 2))) =
          ∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) *
            Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * v) := fun x ↦ by
      rw [lintegral_sub_left_eq_self (fun v : ℂ ↦
        Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * v) * ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2))) (x : ℂ)]
      exact lintegral_congr fun v ↦ mul_comm _ _
    simp_rw [hsub_x]
    have hm_v : ∀ x : Λ, AEMeasurable (fun v : ℂ ↦
        ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * v)) volume :=
      fun x ↦ ((by fun_prop : Measurable fun v : ℂ ↦
        ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2))).mul (hΦ_meas.comp (by fun_prop))).aemeasurable
    rw [← lintegral_tsum hm_v]
    exact lintegral_congr fun v ↦ ENNReal.tsum_mul_left
  have hpart1 :
      (∫⁻ v in closedBall (0 : ℂ) R, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * S_v v) ≤
        ENNReal.ofReal (π / ε) * ENNReal.ofReal (2 * S_β + E_osc * ‖f‖ ^ 2) := by
    have hbd_in : ∀ v ∈ closedBall (0 : ℂ) R,
        S_v v ≤ ENNReal.ofReal (2 * S_β + E_osc * ‖f‖ ^ 2) := fun v hv ↦ by
      have ha_le : ‖((1 - r : ℝ) : ℂ) * v‖ ≤ δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le]
        exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall_zero_iff] using hv) h1r_pos.le
      have htsum_eq : (∑' x : Λ, ENNReal.ofReal (‖f (x : ℂ)‖ ^ 2 * Real.exp (-β * ‖(x : ℂ)‖ ^ 2))) =
          ENNReal.ofReal S_β := by
        simp_rw [← norm_inner_fockNormKernel_sq]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_f).symm
      have h1 : (8 * Real.exp (2 * β) / β) * δ ^ 2 * (K₂ : ℝ) * ‖f‖ ^ 2 ≤ E_osc * ‖f‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hCβ_le (by positivity : 0 ≤ (K₂ : ℝ) * δ ^ 2 * ‖f‖ ^ 2)
        dsimp only [E_osc, C_max]; linarith
      calc S_v v
          ≤ ENNReal.ofReal 2 * ENNReal.ofReal S_β +
              ENNReal.ofReal ((8 * Real.exp (2 * β) / β) * δ ^ 2 * (K₂ : ℝ) * ‖f‖ ^ 2) :=
            htsum_eq ▸ tsum_oscillation_shift_le hB_cnt hK₂ hδ_pos hδ_le_one ha_le f
        _ ≤ ENNReal.ofReal (2 * S_β) + ENNReal.ofReal (E_osc * ‖f‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul zero_le_two]
            exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal h1)
        _ = ENNReal.ofReal (2 * S_β + E_osc * ‖f‖ ^ 2) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    calc (∫⁻ v in closedBall (0 : ℂ) R, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * S_v v)
        ≤ ∫⁻ v in closedBall (0 : ℂ) R, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) *
            ENNReal.ofReal (2 * S_β + E_osc * ‖f‖ ^ 2) :=
          setLIntegral_mono' measurableSet_closedBall fun v hv ↦
            mul_le_mul_of_nonneg_left (hbd_in v hv) (by positivity)
      _ = (∫⁻ v in closedBall (0 : ℂ) R, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2))) *
            ENNReal.ofReal (2 * S_β + E_osc * ‖f‖ ^ 2) := lintegral_mul_const _ (by fun_prop)
      _ ≤ ENNReal.ofReal (π / ε) * ENNReal.ofReal (2 * S_β + E_osc * ‖f‖ ^ 2) := by
          rw [← lintegral_exp_neg_mul_norm_sq hε]
          exact mul_le_mul_of_nonneg_right (setLIntegral_le_lintegral _ _) (by positivity)
  have hpart2 :
      (∫⁻ v in (closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * S_v v) ≤
        ENNReal.ofReal (π / ε) * ENNReal.ofReal (E_tail * ‖f‖ ^ 2) := by
    have hbd_all : ∀ v : ℂ, S_v v ≤ ENNReal.ofReal (B_max * ‖f‖ ^ 2) := fun v ↦
      (tsum_shifted_weighted_le_of_boundedDiskCounts hB_cnt hK₁ (((1 - r : ℝ) : ℂ) * v) f).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBβ_le (Nat.cast_nonneg K₁)) (sq_nonneg _)))
    calc (∫⁻ v in (closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * S_v v)
        ≤ ∫⁻ v in (closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) *
            ENNReal.ofReal (B_max * ‖f‖ ^ 2) :=
          lintegral_mono fun v ↦ mul_le_mul_of_nonneg_left (hbd_all v) (by positivity)
      _ = (∫⁻ v in (closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2))) *
            ENNReal.ofReal (B_max * ‖f‖ ^ 2) := lintegral_mul_const _ (by fun_prop)
      _ ≤ ENNReal.ofReal ((π / ε) * Real.exp (-ε * R ^ 2)) * ENNReal.ofReal (B_max * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (setLIntegral_exp_neg_mul_norm_sq_compl_closedBall hε hR_pos) (by positivity)
      _ = ENNReal.ofReal (π / ε) * ENNReal.ofReal (E_tail * ‖f‖ ^ 2) := by
          rw [show -ε * R ^ 2 = -M_tail by linarith [hεR2],
            ENNReal.ofReal_mul (by positivity), mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 2; dsimp only [E_tail]; ring
  have hcombined_ennr :
      ENNReal.ofReal ((π / ε) * ((α / β) * A * ‖f‖ ^ 2)) ≤
        ENNReal.ofReal ((π / ε) * (2 * S_β + (E_osc + E_tail) * ‖f‖ ^ 2)) := by
    calc ENNReal.ofReal ((π / ε) * ((α / β) * A * ‖f‖ ^ 2))
        = ∫⁻ w : ℂ, ENNReal.ofReal (A * (α / π)) *
            (∫⁻ z : ℂ, Φ ((r : ℂ) * z + w) * ENNReal.ofReal (Real.exp (-ε * ‖z‖ ^ 2))) :=
          hlhs_int.symm
      _ ≤ ∫⁻ w : ℂ, ∑' x : Λ, Φ ((x : ℂ) - ((1 - r : ℝ) : ℂ) * ((x : ℂ) - w)) *
            ENNReal.ofReal (Real.exp (-ε * ‖(x : ℂ) - w‖ ^ 2)) :=
          lintegral_mono (lintegral_dilated_weyl_pointwise hs hε hr_pos hrel f)
      _ = ∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * S_v v := hrhs_int
      _ = (∫⁻ v in closedBall (0 : ℂ) R, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * S_v v) +
          (∫⁻ v in (closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (Real.exp (-ε * ‖v‖ ^ 2)) * S_v v) :=
          (lintegral_add_compl _ measurableSet_closedBall).symm
      _ ≤ ENNReal.ofReal (π / ε) * ENNReal.ofReal (2 * S_β + E_osc * ‖f‖ ^ 2) +
            ENNReal.ofReal (π / ε) * ENNReal.ofReal (E_tail * ‖f‖ ^ 2) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal ((π / ε) * (2 * S_β + (E_osc + E_tail) * ‖f‖ ^ 2)) := by
          rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hcancel := le_of_mul_le_mul_left
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcombined_ennr) (by positivity : 0 < π / ε)
  have h1 : (A / 2) * ‖f‖ ^ 2 ≤ (α / β) * A * ‖f‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hα_div_β (mul_nonneg hA.le (sq_nonneg ‖f‖)); linarith
  have h2 : (E_osc + E_tail) * ‖f‖ ^ 2 ≤ (A / 4) * ‖f‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- **Scale-dilation openness of sampling**: if `Λ` is an `(A, B)`-sampling set for
`BargmannFockSpace α` (`α > 0`), then there exists a strict expansion factor `r > 1` such that
`((r : ℂ) * ·) '' Λ` remains a sampling set for `BargmannFockSpace α`. -/
theorem exists_one_lt_isSamplingSet_bargmannFock_image_mul_left {α : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} {A B : ℝ} (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) :
    ∃ r : ℝ, 1 < r ∧ ∃ A' B' : ℝ,
      RKHS.IsSamplingSet (BargmannFockSpace α) (((r : ℂ) * ·) '' Λ) A' B' := by
  have hα_pos : 0 < α := hα.out
  obtain ⟨β, hαβ, hsβ⟩ := exists_lt_isSamplingSet_bargmannFock hs
  have hβ_pos : 0 < β := hα_pos.trans hαβ
  have : Fact (0 < β) := ⟨hβ_pos⟩
  obtain ⟨A', B', hs'⟩ := hsβ
  let r : ℝ := Real.sqrt (β / α)
  have hr_gt1 : 1 < r :=
    (Real.lt_sqrt zero_le_one).mpr (by simpa using (one_lt_div hα_pos).mpr hαβ)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have : NeZero (r : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hr_pos.ne'⟩
  have hdiv : β / ‖(r : ℂ)‖ ^ 2 = α := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Real.sq_sqrt (by positivity)]
    field_simp [hα_pos.ne', hβ_pos.ne']
  have hdil := (isSamplingSet_bargmannFock_image_mul_left_iff (α := β) Λ (r : ℂ) A' B').mpr hs'
  have hcast : ∀ {γ : ℝ} [Fact (0 < γ)], γ = α →
      RKHS.IsSamplingSet (BargmannFockSpace γ) (((r : ℂ) * ·) '' Λ) A' B' →
      RKHS.IsSamplingSet (BargmannFockSpace α) (((r : ℂ) * ·) '' Λ) A' B' := by
    rintro _ _ rfl h; exact h
  exact ⟨r, hr_gt1, A', B', hcast hdiv hdil⟩

end SamplingOpenness

/-! ### 4. Complete Seip–Wallstén Sampling Necessity -/

section SeipWallstenNecessity

/-- **Seip–Wallstén sampling necessity**: every `(A, B)`-sampling set `Λ ⊆ ℂ` for
`BargmannFockSpace α` (`α > 0`) is a finite union of uniformly discrete sets and contains a
uniformly discrete subset `Λ' ⊆ Λ` satisfying the strict supercritical density inequality
`α / π < lowerBeurlingDensity Λ'`. -/
theorem seipWallsten_necessity_bargmannFock {α : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} {A B : ℝ} (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) :
    (∃ (m : ℕ) (S : Fin m → Set ℂ),
        (∀ j, Metric.IsUniformlyDiscrete (S j)) ∧ Λ = ⋃ j, S j) ∧
      ∃ Λ' : Set ℂ, Λ' ⊆ Λ ∧ Metric.IsUniformlyDiscrete Λ' ∧
        α / Real.pi < lowerBeurlingDensity Λ' := by
  have hα_pos : 0 < α := hα.out
  have hfin_union : ∃ (m : ℕ) (S : Fin m → Set ℂ),
      (∀ j, Metric.IsUniformlyDiscrete (S j)) ∧ Λ = ⋃ j, S j :=
    ((isBesselFamily_fockNormKernel_tfae (α := α) Λ).out 3 4).mp
      (hasBoundedDiskCounts_of_isSamplingSet_bargmannFock hs)
  obtain ⟨Λ', hΛ'_sub, hΛ'_ud, A', B', hs'⟩ :=
    exists_uniformlyDiscrete_subset_isSamplingSet_bargmannFock hs
  obtain ⟨β, hαβ, hsβ⟩ := exists_lt_isSamplingSet_bargmannFock hs'
  have : Fact (0 < β) := ⟨hα_pos.trans hαβ⟩
  obtain ⟨A'', B'', hs''⟩ := hsβ
  have hβ_le := div_pi_le_lowerBeurlingDensity_of_isSamplingSet_bargmannFock hs''
  exact ⟨hfin_union, Λ', hΛ'_sub, hΛ'_ud,
    (div_lt_div_of_pos_right hαβ Real.pi_pos).trans_le hβ_le⟩

/-- **Strict lower Beurling density necessity**: every `(A, B)`-sampling set `Λ ⊆ ℂ` for
`BargmannFockSpace α` (`α > 0`) satisfies `α / π < lowerBeurlingDensity Λ`. -/
theorem div_pi_lt_lowerBeurlingDensity_of_isSamplingSet_bargmannFock {α : ℝ} [Fact (0 < α)]
    {Λ : Set ℂ} {A B : ℝ} (hs : RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) :
    α / Real.pi < lowerBeurlingDensity Λ := by
  obtain ⟨_, Λ', hΛ'_sub, _, hlt⟩ := seipWallsten_necessity_bargmannFock hs
  exact hlt.trans_le (lowerBeurlingDensity_mono hΛ'_sub
    (hasBoundedDiskCounts_of_isSamplingSet_bargmannFock hs))

end SeipWallstenNecessity

/-! ### 5. Sharpness Counterexample: Unseparated Supercritical Non-Sampling Set -/

section SharpnessCounterexample

/-- **Sharpness of the uniformly discrete subset condition**: for every `α > 0`, there exists a
planar set `Λ ⊆ ℂ` that is a finite union of uniformly discrete sets and has strict supercritical
lower Beurling density `α / π < lowerBeurlingDensity Λ`, yet is not an `(A, B)`-sampling set for
`BargmannFockSpace α` for any `A, B : ℝ`. -/
theorem exists_dense_finite_union_uniformlyDiscrete_not_isSamplingSet_bargmannFock
    (α : ℝ) [hα : Fact (0 < α)] :
    ∃ Λ : Set ℂ,
      (∃ (m : ℕ) (S : Fin m → Set ℂ),
          (∀ j, Metric.IsUniformlyDiscrete (S j)) ∧ Λ = ⋃ j, S j) ∧
        α / Real.pi < lowerBeurlingDensity Λ ∧
        ∀ A B : ℝ, ¬ RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B := by
  have hα_pos : 0 < α := hα.out
  let s : ℝ := max 4 (Real.sqrt (2 * π / α))
  have hs_ge4 : 4 ≤ s := le_max_left _ _
  have hs_pos : 0 < s := by linarith
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_norm : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have hs_sq_ge : 2 * π / α ≤ s ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  have hs_inv_sq_lt : s⁻¹ ^ 2 < α / π := by
    have hle : s⁻¹ ^ 2 ≤ α / (2 * π) := by
      rw [inv_pow]
      have hinv := inv_anti₀ (by positivity : 0 < 2 * π / α) hs_sq_ge
      rwa [inv_div] at hinv
    linarith [show α / (2 * π) < α / π by
      rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]; nlinarith [Real.pi_pos]]
  let L₀ : Set ℂ := (Submodule.span ℤ ({(s : ℂ), Complex.I * (s : ℂ)} : Set ℂ) : Set ℂ)
  have hL₀_ud : Metric.IsUniformlyDiscreteWith s L₀ := by
    simpa only [hs_norm] using isUniformlyDiscreteWith_span_int_I_mul hs_ne
  have hL₀_bdd : HasBoundedDiskCounts L₀ := hasBoundedDiskCounts_span_int_I_mul hs_ne
  have hL₀_dens : lowerBeurlingDensity L₀ = s⁻¹ ^ 2 := by
    simpa only [hs_norm] using lowerBeurlingDensity_span_int_I_mul hs_ne
  obtain ⟨N, hN⟩ := exists_nat_gt (s ^ 2 * (α / π))
  have hN_pos : 0 < N := by exact_mod_cast lt_trans (by positivity : (0 : ℝ) < s ^ 2 * (α / π)) hN
  have hN_dens : α / π < (N : ℝ) * s⁻¹ ^ 2 := by
    rw [inv_pow]
    have hmul := mul_lt_mul_of_pos_right hN (inv_pos.mpr (sq_pos_of_pos hs_pos))
    simpa only [mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hs_pos).ne', mul_one, mul_comm (s ^ 2)]
      using hmul
  let offset : Fin N → ℂ → ℝ := fun k z ↦ (k : ℝ) / (((N : ℝ) + 1) * (1 + ‖z‖ ^ 2))
  have hoffset_nn : ∀ k z, 0 ≤ offset k z := fun k z ↦ by dsimp only [offset]; positivity
  have hoffset_lt : ∀ k z, offset k z < 1 / (1 + ‖z‖ ^ 2) := fun k z ↦ by
    dsimp only [offset]
    have hk : (k : ℝ) < (N : ℝ) + 1 := by
      have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt; linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖z‖]
  have hoffset_le_one : ∀ k z, offset k z ≤ 1 := fun k z ↦
    (hoffset_lt k z).le.trans ((div_le_one (by positivity)).mpr (by linarith [sq_nonneg ‖z‖]))
  let φ : Fin N × ℂ → ℂ := fun p ↦ p.2 + (offset p.1 p.2 : ℂ)
  have hφ_inj : ∀ {k₁ k₂ : Fin N} {w₁ w₂ : ℂ}, w₁ ∈ L₀ → w₂ ∈ L₀ →
      φ (k₁, w₁) = φ (k₂, w₂) → k₁ = k₂ ∧ w₁ = w₂ := by
    intro k₁ k₂ w₁ w₂ hw₁ hw₂ heq
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      have hdist : 4 ≤ ‖w₁ - w₂‖ := hs_ge4.trans (dist_eq_norm w₁ w₂ ▸ hL₀_ud.le_dist hw₁ hw₂ hne)
      have hsub : w₁ - w₂ = ((offset k₂ w₂ - offset k₁ w₁ : ℝ) : ℂ) := by
        dsimp only [φ] at heq; push_cast; linear_combination heq
      have hle2 : ‖w₁ - w₂‖ ≤ 2 := by
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (hoffset_nn k₂ w₂), abs_of_nonneg (hoffset_nn k₁ w₁)]
          linarith [hoffset_le_one k₂ w₂, hoffset_le_one k₁ w₁])
      linarith
    subst hw_eq
    have hoff_eq : offset k₁ w₁ = offset k₂ w₁ :=
      Complex.ofReal_injective (add_left_cancel heq)
    have hk_real : (k₁ : ℝ) = (k₂ : ℝ) := (div_left_inj₀ (by positivity)).mp hoff_eq
    exact ⟨Fin.ext (by exact_mod_cast hk_real), rfl⟩
  let S : Fin N → Set ℂ := fun k ↦ (fun z : ℂ ↦ φ (k, z)) '' L₀
  have hS_ud : ∀ k : Fin N, Metric.IsUniformlyDiscrete (S k) := fun k ↦ by
    refine ⟨2, by norm_num, ?_⟩
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hne
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (by rw [h])
    have h4 : 4 ≤ ‖w₁ - w₂‖ := hs_ge4.trans (dist_eq_norm w₁ w₂ ▸ hL₀_ud.le_dist hw₁ hw₂ hw_ne)
    have hdiff : φ (k, w₁) - φ (k, w₂) = (w₁ - w₂) + ((offset k w₁ - offset k w₂ : ℝ) : ℂ) := by
      dsimp only [φ]; push_cast; ring
    have hoff_le : ‖((offset k w₁ - offset k w₂ : ℝ) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hoffset_nn k w₁), abs_of_nonneg (hoffset_nn k w₂)]
        linarith [hoffset_le_one k w₁, hoffset_le_one k w₂])
    rw [dist_eq_norm, hdiff]
    have htri := norm_add_le (w₁ - w₂ + ((offset k w₁ - offset k w₂ : ℝ) : ℂ))
      (-((offset k w₁ - offset k w₂ : ℝ) : ℂ))
    simp only [add_neg_cancel_right, norm_neg] at htri
    linarith
  let Λ : Set ℂ := ⋃ k : Fin N, S k
  have hΛ_bdd : HasBoundedDiskCounts Λ := by
    have htfae := (finite_union_uniformlyDiscrete_tfae Λ zero_lt_one).out 1 3
    exact (htfae.mp ⟨N, S, hS_ud, rfl⟩).1
  refine ⟨Λ, ⟨N, S, hS_ud, rfl⟩, ?_, ?_⟩
  · let c : ℝ := (α / π + (N : ℝ) * s⁻¹ ^ 2) / 2
    have hα_lt_c : α / π < c := by dsimp only [c]; linarith
    have hc_lt : c / (N : ℝ) < lowerBeurlingDensity L₀ := by
      rw [hL₀_dens, div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]; dsimp only [c]; linarith
    have hev_shift : ∀ᶠ r : ℝ in atTop,
        c / (N : ℝ) < (minDiskCount L₀ (r - 1) : ℝ) / (π * (r - 1) ^ 2) :=
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id).eventually
        (Filter.eventually_lt_of_lt_liminf hc_lt
          (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio L₀))
    refine hα_lt_c.trans_le (hΛ_bdd.le_lowerBeurlingDensity_of_eventually_le (a := -1) ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hev_shift] with r hr hlt
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have hcount : N * minDiskCount L₀ (r - 1) ≤ minDiskCount Λ r := by
      rw [le_minDiskCount_iff]; intro z
      have hfin_L := hL₀_bdd.finite_inter_closedBall z (r - 1)
      have hfin_Λ := hΛ_bdd.finite_inter_closedBall z r
      let T : Finset (Fin N × ℂ) := Finset.univ ×ˢ hfin_L.toFinset
      have hmap : Set.MapsTo φ (T : Set (Fin N × ℂ)) (Λ ∩ closedBall z r) := by
        intro ⟨k, w⟩ hp
        have hw : w ∈ L₀ ∧ w ∈ closedBall z (r - 1) := by
          simpa [T, Finite.mem_toFinset] using hp
        refine ⟨mem_iUnion.mpr ⟨k, w, hw.1, rfl⟩, ?_⟩
        rw [mem_closedBall, dist_eq_norm,
          show φ (k, w) - z = (w - z) + (offset k w : ℂ) by dsimp only [φ]; ring]
        have hwz : ‖w - z‖ ≤ r - 1 := by simpa [mem_closedBall, dist_eq_norm] using hw.2
        have hoff : ‖(offset k w : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (hoffset_nn k w)]
          exact hoffset_le_one k w
        exact (norm_add_le _ _).trans (by linarith)
      have hinj : Set.InjOn φ (T : Set (Fin N × ℂ)) := by
        intro ⟨k₁, w₁⟩ hp₁ ⟨k₂, w₂⟩ hp₂ heq
        have hw₁ : w₁ ∈ L₀ := (hfin_L.mem_toFinset.mp (Finset.mem_product.mp hp₁).2).1
        have hw₂ : w₂ ∈ L₀ := (hfin_L.mem_toFinset.mp (Finset.mem_product.mp hp₂).2).1
        obtain ⟨hk, hw⟩ := hφ_inj hw₁ hw₂ heq
        exact Prod.ext hk hw
      have hcard_le : (T.image φ).card ≤ (Λ ∩ closedBall z r).ncard := by
        rw [Set.ncard_eq_toFinset_card _ hfin_Λ]
        refine Finset.card_le_card fun u hu ↦ ?_
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        exact hfin_Λ.mem_toFinset.mpr (hmap hp)
      have hcard_T : (T.image φ).card = N * (L₀ ∩ closedBall z (r - 1)).ncard := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_fin,
          Set.ncard_eq_toFinset_card _ hfin_L]
      exact (Nat.mul_le_mul_left N (minDiskCount_le_ncard L₀ (r - 1) z)).trans (hcard_T ▸ hcard_le)
    have hcount_real : (N : ℝ) * (minDiskCount L₀ (r - 1) : ℝ) ≤ (minDiskCount Λ r : ℝ) := by
      exact_mod_cast hcount
    have h1 : c / (N : ℝ) * (π * (r - 1) ^ 2) ≤ (minDiskCount L₀ (r - 1) : ℝ) :=
      ((lt_div_iff₀ (by positivity)).mp hlt).le
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
    calc c * (π * (r + -1) ^ 2)
        = (N : ℝ) * (c / (N : ℝ) * (π * (r - 1) ^ 2)) := by field_simp [hN_ne]; ring
      _ ≤ (N : ℝ) * (minDiskCount L₀ (r - 1) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
      _ ≤ (minDiskCount Λ r : ℝ) := hcount_real
  · intro A B hs
    obtain ⟨_, Λ', hΛ'_sub, ⟨δ, hδ⟩, hΛ'_dens⟩ := seipWallsten_necessity_bargmannFock hs
    have hδ_pos : 0 < δ := hδ.pos
    let R₀ : ℝ := Real.sqrt (1 / δ)
    let F : Set ℂ := Λ' ∩ closedBall (0 : ℂ) (R₀ + 1)
    have hF_fin : F.Finite := hδ.finite_inter_closedBall 0 (R₀ + 1)
    have hΛ'_bdd : HasBoundedDiskCounts Λ' := hδ.isUniformlyDiscrete.hasBoundedDiskCounts
    have hdiff_dens : lowerBeurlingDensity (Λ' \ F) = lowerBeurlingDensity Λ' :=
      lowerBeurlingDensity_diff_finite hΛ'_bdd hF_fin
    have hrep : ∀ u : ↥(Λ' \ F), ∃ k : Fin N, ∃ w ∈ L₀, φ (k, w) = (u : ℂ) := fun u ↦ by
      rcases mem_iUnion.mp (hΛ'_sub u.property.1) with ⟨k, w, hw, hwu⟩
      exact ⟨k, w, hw, hwu⟩
    choose kOf wOf hwOf hφOf using hrep
    have hw_inj : Function.Injective wOf := by
      intro u₁ u₂ hw_eq
      have hw_gt : R₀ < ‖wOf u₁‖ := by
        by_contra! hle
        have hu1_norm : ‖(u₁ : ℂ)‖ ≤ R₀ + 1 := by
          rw [← hφOf u₁]; dsimp only [φ]
          have hoff : ‖(offset (kOf u₁) (wOf u₁) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (hoffset_nn _ _)]
            exact hoffset_le_one _ _
          exact (norm_add_le _ _).trans (by linarith)
        exact u₁.property.2 ⟨u₁.property.1, by simpa [mem_closedBall_zero_iff] using hu1_norm⟩
      have h1_div : 1 / (1 + ‖wOf u₁‖ ^ 2) < δ := by
        have hsq : 1 / δ < ‖wOf u₁‖ ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm.trans_lt
            (pow_lt_pow_left₀ hw_gt (Real.sqrt_nonneg _) two_ne_zero)
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < δ * ‖wOf u₁‖ ^ 2 := by
          have := (div_lt_iff₀ hδ_pos).mp hsq; linarith
        linarith
      have hdist_lt : dist (u₁ : ℂ) (u₂ : ℂ) < δ := by
        rw [dist_eq_norm, ← hφOf u₁, ← hφOf u₂, ← hw_eq]
        dsimp only [φ]
        rw [add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h1 := hoffset_nn (kOf u₁) (wOf u₁)
        have h2 := hoffset_nn (kOf u₂) (wOf u₁)
        have h3 := hoffset_lt (kOf u₁) (wOf u₁)
        have h4 := hoffset_lt (kOf u₂) (wOf u₁)
        exact ((abs_lt.mpr ⟨by linarith, by linarith⟩ :
          |offset (kOf u₁) (wOf u₁) - offset (kOf u₂) (wOf u₁)| <
            1 / (1 + ‖wOf u₁‖ ^ 2))).trans h1_div
      by_contra hne
      have hge := hδ.le_dist u₁.property.1 u₂.property.1 (fun h ↦ hne (Subtype.ext h))
      linarith
    let M : Set ℂ := Set.range wOf
    have hM_sub : M ⊆ L₀ := by rintro _ ⟨u, rfl⟩; exact hwOf u
    let e : ↥(Λ' \ F) ≃ M := Equiv.ofInjective wOf hw_inj
    have hdisp : ∀ u : ↥(Λ' \ F), ‖(e u : ℂ) - (u : ℂ)‖ ≤ 1 := fun u ↦ by
      change ‖wOf u - (u : ℂ)‖ ≤ 1
      rw [← hφOf u]; dsimp only [φ]
      rw [sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hoffset_nn _ _)]
      exact hoffset_le_one _ _
    have hM_eq : lowerBeurlingDensity M = lowerBeurlingDensity (Λ' \ F) :=
      lowerBeurlingDensity_eq_of_bounded_displacement
        (hΛ'_bdd.subset sdiff_subset) (hL₀_bdd.subset hM_sub) e zero_le_one hdisp
    have hle_L₀ : lowerBeurlingDensity Λ' ≤ s⁻¹ ^ 2 := by
      rw [← hdiff_dens, ← hM_eq, ← hL₀_dens]
      exact lowerBeurlingDensity_mono hM_sub hL₀_bdd
    linarith

end SharpnessCounterexample

end Complex
