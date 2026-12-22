module

public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Probability.LogSobolev.EvenPoincare
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gordon's Min-Max Comparison Inequality and Escape Through a Mesh

This module establishes Gordon's finite-index Gaussian min-max comparison theorem via smooth
min-max interpolation and Gaussian integration by parts, the sharp Gaussian Euclidean-norm
expectation lower bound `√(l - 1 / 2) ≤ 𝔼[‖h‖₂]` from the even Gaussian Poincaré inequality, and
Gordon's escape-through-a-mesh theorem in both expectation and exponential tail forms for compact
subsets of the unit sphere in `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `ProbabilityTheory.integral_inf'_sup'_ge_of_cov_pi_gaussianReal`: finite Gordon min-max
  Gaussian comparison inequality for centered Gaussian arrays with matching variances, non-smaller
  within-row covariances, and non-larger cross-row covariances.
* `ProbabilityTheory.sqrt_sub_half_le_integral_norm_stdGaussian`: lower bound
  `√(l - 1 / 2) ≤ 𝔼[‖h‖₂]` for `h ~ stdGaussian (EuclideanSpace ℝ (Fin l))` (`l ≥ 1`).
* `ProbabilityTheory.integral_sInf_norm_transpose_mulVec_ge_of_compact_sphere`: expectation form of
  Gordon's escape through a mesh for compact nonempty subsets of the unit sphere.
* `ProbabilityTheory.measureReal_exists_transpose_mulVec_eq_zero_le_of_compact_sphere`: exponential
  tail bound for a random Gaussian kernel meeting a compact subset of the unit sphere.
* `ProbabilityTheory.exists_gordon_fin_two_witness`,
  `ProbabilityTheory.gordon_escape_singleton_sphere_witness`: explicit non-vacuity and boundary
  witnesses.

## References

* Zachary Frangella, Joel A. Tropp, Madeleine Udell, *Randomized Nyström Preconditioning*,
  arXiv:2110.02820 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Smooth min-max interpolation and finite Gordon comparison -/

section SmoothMinMaxRow

variable {I J : Type*} [Fintype J]

private lemma continuous_sum_univ {α κ : Type*} [TopologicalSpace α] [Fintype κ]
    {f : κ → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : κ, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private def rowExpSum (β : ℝ) (z : I → J → ℝ) (i : I) : ℝ := ∑ j : J, Real.exp (β * z i j)

private def rowProb (β : ℝ) (z : I → J → ℝ) (i : I) (j : J) : ℝ :=
  Real.exp (β * z i j) / rowExpSum β z i

private lemma rowExpSum_pos [Nonempty J] (β : ℝ) (z : I → J → ℝ) (i : I) :
    0 < rowExpSum β z i := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma rowProb_nonneg [Nonempty J] (β : ℝ) (z : I → J → ℝ) (i : I) (j : J) :
    0 ≤ rowProb β z i j := div_nonneg (Real.exp_pos _).le (rowExpSum_pos β z i).le

private lemma rowProb_le_one [Nonempty J] (β : ℝ) (z : I → J → ℝ) (i : I) (j : J) :
    rowProb β z i j ≤ 1 :=
  (div_le_one (rowExpSum_pos β z i)).mpr (Finset.single_le_sum
    (f := fun k ↦ Real.exp (β * z i k)) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j))

private lemma hasDerivAt_rowExpSum [Nonempty J] (β : ℝ) {f : I → J → ℝ → ℝ} {f' : I → J → ℝ}
    {t : ℝ} (hf : ∀ i j, HasDerivAt (f i j) (f' i j) t) (i : I) :
    HasDerivAt (fun s ↦ rowExpSum β (fun r k ↦ f r k s) i)
      (β * rowExpSum β (fun r k ↦ f r k t) i *
        ∑ j : J, rowProb β (fun r k ↦ f r k t) i j * f' i j) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : J, Real.exp (β * f i j s))
      (∑ j : J, Real.exp (β * f i j t) * (β * f' i j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (Real.hasDerivAt_exp _).comp t ((hf i j).const_mul β)
  have hS : rowExpSum β (fun r k ↦ f r k t) i ≠ 0 := (rowExpSum_pos β _ i).ne'
  refine hsum.congr_deriv ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [rowProb]; field_simp

private lemma hasDerivAt_rowExpSum_inv [Nonempty J] (β : ℝ) {f : I → J → ℝ → ℝ} {f' : I → J → ℝ}
    {t : ℝ} (hf : ∀ i j, HasDerivAt (f i j) (f' i j) t) (i : I) :
    HasDerivAt (fun s ↦ (rowExpSum β (fun r k ↦ f r k s) i)⁻¹)
      (-(β * (rowExpSum β (fun r k ↦ f r k t) i)⁻¹ *
        ∑ j : J, rowProb β (fun r k ↦ f r k t) i j * f' i j)) t := by
  have hS : rowExpSum β (fun r k ↦ f r k t) i ≠ 0 := (rowExpSum_pos β _ i).ne'
  exact ((hasDerivAt_rowExpSum β hf i).inv hS).congr_deriv (by field_simp)

private lemma continuous_rowProb_comp {α : Type*} [TopologicalSpace α] [Nonempty J] (β : ℝ)
    {Z : α → I → J → ℝ} (hZ : ∀ i j, Continuous fun x ↦ Z x i j) (i : I) (j : J) :
    Continuous fun x ↦ rowProb β (Z x) i j :=
  (Real.continuous_exp.comp (continuous_const.mul (hZ i j))).div
    (continuous_sum_univ fun k ↦ Real.continuous_exp.comp (continuous_const.mul (hZ i k)))
    fun x ↦ (rowExpSum_pos β (Z x) i).ne'

end SmoothMinMaxRow

section SmoothMinMax

variable {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]

private def rowInvSum (β : ℝ) (z : I → J → ℝ) : ℝ := ∑ i : I, (rowExpSum β z i)⁻¹

private def smoothMinMax (β : ℝ) (z : I → J → ℝ) : ℝ := -β⁻¹ * Real.log (rowInvSum β z)

private def outerProb (β : ℝ) (z : I → J → ℝ) (i : I) : ℝ :=
  (rowExpSum β z i)⁻¹ / rowInvSum β z

private def minMaxWeight (β : ℝ) (z : I → J → ℝ) (i : I) (j : J) : ℝ :=
  outerProb β z i * rowProb β z i j

private lemma rowInvSum_pos [Nonempty I] [Nonempty J] (β : ℝ) (z : I → J → ℝ) :
    0 < rowInvSum β z :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (rowExpSum_pos β z i)) Finset.univ_nonempty

private lemma outerProb_nonneg [Nonempty I] [Nonempty J] (β : ℝ) (z : I → J → ℝ) (i : I) :
    0 ≤ outerProb β z i :=
  div_nonneg (inv_nonneg.mpr (rowExpSum_pos β z i).le) (rowInvSum_pos β z).le

private lemma outerProb_le_one [Nonempty I] [Nonempty J] (β : ℝ) (z : I → J → ℝ) (i : I) :
    outerProb β z i ≤ 1 :=
  (div_le_one (rowInvSum_pos β z)).mpr (Finset.single_le_sum
    (f := fun r ↦ (rowExpSum β z r)⁻¹)
    (fun r _ ↦ inv_nonneg.mpr (rowExpSum_pos β z r).le) (Finset.mem_univ i))

private lemma minMaxWeight_nonneg [Nonempty I] [Nonempty J]
    (β : ℝ) (z : I → J → ℝ) (i : I) (j : J) : 0 ≤ minMaxWeight β z i j :=
  mul_nonneg (outerProb_nonneg β z i) (rowProb_nonneg β z i j)

private lemma minMaxWeight_le_one [Nonempty I] [Nonempty J]
    (β : ℝ) (z : I → J → ℝ) (i : I) (j : J) : minMaxWeight β z i j ≤ 1 :=
  (mul_le_of_le_one_left (rowProb_nonneg β z i j) (outerProb_le_one β z i)).trans
    (rowProb_le_one β z i j)

private lemma inf'_sup'_sub_le_smoothMinMax [Nonempty I] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (z : I → J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j) -
      β⁻¹ * Real.log (Fintype.card I) ≤ smoothMinMax β z := by
  set M : I → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty M
  have hrow_ge (i : I) : Real.exp (β * M i) ≤ rowExpSum β z i := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (z i)
    rw [show M i = z i j₀ from hj₀]
    exact Finset.single_le_sum (f := fun j ↦ Real.exp (β * z i j))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
  have hinv_le : rowInvSum β z ≤ (Fintype.card I : ℝ) * Real.exp (-(β * m)) :=
    calc rowInvSum β z
        ≤ ∑ i : I, (Real.exp (β * M i))⁻¹ := Finset.sum_le_sum fun i _ ↦
          inv_anti₀ (Real.exp_pos _) (hrow_ge i)
      _ = ∑ i : I, Real.exp (-(β * M i)) := Finset.sum_congr rfl fun _ _ ↦ (Real.exp_neg _).symm
      _ ≤ ∑ _ : I, Real.exp (-(β * m)) := Finset.sum_le_sum fun i _ ↦
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
            (Finset.inf'_le M (Finset.mem_univ i)) hβ.le))
      _ = (Fintype.card I : ℝ) * Real.exp (-(β * m)) := by simp
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (rowInvSum β z) ≤ Real.log (Fintype.card I) - β * m :=
    (Real.log_le_log (rowInvSum_pos β z) hinv_le).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
  have heq : β⁻¹ * (Real.log (Fintype.card I) - β * m) = β⁻¹ * Real.log (Fintype.card I) - m := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  rw [smoothMinMax, neg_mul]; linarith

private lemma smoothMinMax_le_inf'_sup'_add [Nonempty I] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (z : I → J → ℝ) :
    smoothMinMax β z ≤
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j) +
      β⁻¹ * Real.log (Fintype.card J) := by
  set M : I → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty M
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M
  have hrow_le : rowExpSum β z i₀ ≤ (Fintype.card J : ℝ) * Real.exp (β * m) :=
    calc rowExpSum β z i₀
        ≤ ∑ _ : J, Real.exp (β * M i₀) := Finset.sum_le_sum fun j _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (z i₀) (Finset.mem_univ j)) hβ.le)
      _ = (Fintype.card J : ℝ) * Real.exp (β * m) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hi₀]
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_ge : ((Fintype.card J : ℝ) * Real.exp (β * m))⁻¹ ≤ rowInvSum β z :=
    (inv_anti₀ (rowExpSum_pos β z i₀) hrow_le).trans
      (Finset.single_le_sum (f := fun i ↦ (rowExpSum β z i)⁻¹)
        (fun i _ ↦ inv_nonneg.mpr (rowExpSum_pos β z i).le) (Finset.mem_univ i₀))
  have hlog : -(Real.log (Fintype.card J) + β * m) ≤ Real.log (rowInvSum β z) := by
    refine (Real.log_le_log (inv_pos.mpr (mul_pos hcard (Real.exp_pos _))) hinv_ge).trans_eq' ?_
    rw [Real.log_inv, Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
  have heq : β⁻¹ * -(Real.log (Fintype.card J) + β * m) =
      -(β⁻¹ * Real.log (Fintype.card J) + m) := by
    rw [mul_neg, mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  rw [smoothMinMax, neg_mul]; linarith

private lemma hasDerivAt_rowInvSum [Nonempty I] [Nonempty J] (β : ℝ) {f : I → J → ℝ → ℝ}
    {f' : I → J → ℝ} {t : ℝ} (hf : ∀ i j, HasDerivAt (f i j) (f' i j) t) :
    HasDerivAt (fun s ↦ rowInvSum β (fun r k ↦ f r k s))
      (-(β * rowInvSum β (fun r k ↦ f r k t) *
        ∑ i : I, ∑ j : J, minMaxWeight β (fun r k ↦ f r k t) i j * f' i j)) t := by
  have hW : rowInvSum β (fun r k ↦ f r k t) ≠ 0 := (rowInvSum_pos β _).ne'
  refine (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_rowExpSum_inv β hf i).congr_deriv ?_
  rw [Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [minMaxWeight, outerProb]; field_simp

private lemma hasDerivAt_smoothMinMax [Nonempty I] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    {f : I → J → ℝ → ℝ} {f' : I → J → ℝ} {t : ℝ} (hf : ∀ i j, HasDerivAt (f i j) (f' i j) t) :
    HasDerivAt (fun s ↦ smoothMinMax β (fun r k ↦ f r k s))
      (∑ i : I, ∑ j : J, minMaxWeight β (fun r k ↦ f r k t) i j * f' i j) t := by
  have hW : rowInvSum β (fun r k ↦ f r k t) ≠ 0 := (rowInvSum_pos β _).ne'
  have hβne : β ≠ 0 := hβ.ne'
  exact (((hasDerivAt_rowInvSum β hf).log hW).const_mul (-β⁻¹)).congr_deriv (by field_simp)

private lemma hasDerivAt_minMaxWeight [Nonempty I] [Nonempty J] (β : ℝ) {f : I → J → ℝ → ℝ}
    {f' : I → J → ℝ} {t : ℝ} (hf : ∀ i j, HasDerivAt (f i j) (f' i j) t) (i : I) (j : J) :
    HasDerivAt (fun s ↦ minMaxWeight β (fun r k ↦ f r k s) i j)
      (β * minMaxWeight β (fun r k ↦ f r k t) i j *
        (f' i j - 2 * ∑ k : J, rowProb β (fun r k ↦ f r k t) i k * f' i k +
          ∑ r : I, ∑ k : J, minMaxWeight β (fun r k ↦ f r k t) r k * f' r k)) t := by
  have hS : rowExpSum β (fun r k ↦ f r k t) i ≠ 0 := (rowExpSum_pos β _ i).ne'
  have hW : rowInvSum β (fun r k ↦ f r k t) ≠ 0 := (rowInvSum_pos β _).ne'
  have hp : HasDerivAt (fun s ↦ rowProb β (fun r k ↦ f r k s) i j)
      (β * rowProb β (fun r k ↦ f r k t) i j *
        (f' i j - ∑ k : J, rowProb β (fun r k ↦ f r k t) i k * f' i k)) t := by
    have hnum : HasDerivAt (fun s ↦ Real.exp (β * f i j s))
        (Real.exp (β * f i j t) * (β * f' i j)) t :=
      (Real.hasDerivAt_exp _).comp t ((hf i j).const_mul β)
    exact (hnum.fun_div (hasDerivAt_rowExpSum β hf i) hS).congr_deriv
      (by simp only [rowProb]; field_simp)
  have hq : HasDerivAt (fun s ↦ outerProb β (fun r k ↦ f r k s) i)
      (β * outerProb β (fun r k ↦ f r k t) i *
        ((∑ r : I, ∑ k : J, minMaxWeight β (fun r k ↦ f r k t) r k * f' r k) -
          ∑ k : J, rowProb β (fun r k ↦ f r k t) i k * f' i k)) t :=
    ((hasDerivAt_rowExpSum_inv β hf i).fun_div (hasDerivAt_rowInvSum β hf) hW).congr_deriv
      (by simp only [outerProb]; field_simp; ring)
  exact (hq.mul hp).congr_deriv (by simp only [minMaxWeight]; ring)

private def gordonQuadForm [DecidableEq I] (β : ℝ) (z : I → J → ℝ) (C : I → J → ι → ℝ) : ℝ :=
  (∑ i : I, ∑ j : J, minMaxWeight β z i j * ∑ a : ι, C i j a ^ 2) -
    (∑ i : I, ∑ j : J, ∑ k : J,
      outerProb β z i * (2 - outerProb β z i) * rowProb β z i j * rowProb β z i k *
        ∑ a : ι, C i j a * C i k a) +
    (∑ i : I, ∑ r ∈ Finset.univ.erase i, ∑ j : J, ∑ k : J,
      outerProb β z i * outerProb β z r * rowProb β z i j * rowProb β z r k *
        ∑ a : ι, C i j a * C r k a)

private lemma gordon_quad_identity [DecidableEq I] (β : ℝ) (z : I → J → ℝ) (C : I → J → ι → ℝ) :
    ∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (minMaxWeight β z i j *
        (C i j a - 2 * ∑ k : J, rowProb β z i k * C i k a +
          ∑ r : I, ∑ k : J, minMaxWeight β z r k * C r k a)) =
      gordonQuadForm β z C := by
  set q := outerProb β z; set p := rowProb β z; set w := minMaxWeight β z
  have h1 : ∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (w i j * C i j a) =
      ∑ i : I, ∑ j : J, w i j * ∑ a : ι, C i j a ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have h2 : ∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (w i j * (2 * ∑ k : J, p i k * C i k a)) =
      ∑ i : I, ∑ j : J, ∑ k : J, 2 * q i * p i j * p i k * ∑ a : ι, C i j a * C i k a := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep : ∑ a : ι, C i j a * (w i j * (2 * ∑ k : J, p i k * C i k a)) =
        ∑ a : ι, ∑ k : J, 2 * q i * p i j * p i k * (C i j a * C i k a) :=
      Finset.sum_congr rfl fun a _ ↦ by
        simp only [Finset.mul_sum, w, minMaxWeight, q, p]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  have h3 : ∑ i : I, ∑ j : J, ∑ a : ι,
        C i j a * (w i j * ∑ r : I, ∑ k : J, w r k * C r k a) =
      (∑ i : I, ∑ j : J, ∑ k : J, q i * q i * p i j * p i k * ∑ a : ι, C i j a * C i k a) +
      (∑ i : I, ∑ r ∈ Finset.univ.erase i, ∑ j : J, ∑ k : J,
        q i * q r * p i j * p r k * ∑ a : ι, C i j a * C r k a) := by
    have hsplit : ∑ i : I, ∑ j : J, ∑ a : ι,
          C i j a * (w i j * ∑ r : I, ∑ k : J, w r k * C r k a) =
        ∑ i : I, ∑ r : I, ∑ j : J, ∑ k : J,
          q i * q r * p i j * p r k * ∑ a : ι, C i j a * C r k a := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ∑ j : J, ∑ a : ι, C i j a * (w i j * ∑ r : I, ∑ k : J, w r k * C r k a) =
          ∑ j : J, ∑ r : I, ∑ k : J, q i * q r * p i j * p r k * ∑ a : ι, C i j a * C r k a := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have ha : ∑ a : ι, C i j a * (w i j * ∑ r : I, ∑ k : J, w r k * C r k a) =
            ∑ a : ι, ∑ r : I, ∑ k : J, q i * q r * p i j * p r k * (C i j a * C r k a) :=
          Finset.sum_congr rfl fun a _ ↦ by
            simp only [Finset.mul_sum, w, minMaxWeight, q, p]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [ha, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hinner, Finset.sum_comm]
    rw [hsplit, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hexp : ∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (w i j *
        (C i j a - 2 * ∑ k : J, p i k * C i k a + ∑ r : I, ∑ k : J, w r k * C r k a)) =
      (∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (w i j * C i j a)) -
      (∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (w i j * (2 * ∑ k : J, p i k * C i k a))) +
      (∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (w i j * ∑ r : I, ∑ k : J, w r k * C r k a)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun a _ ↦ by ring
  have hcomb : (∑ i : I, ∑ j : J, ∑ k : J, 2 * q i * p i j * p i k * ∑ a : ι, C i j a * C i k a) -
      (∑ i : I, ∑ j : J, ∑ k : J, q i * q i * p i j * p i k * ∑ a : ι, C i j a * C i k a) =
      ∑ i : I, ∑ j : J, ∑ k : J,
        q i * (2 - q i) * p i j * p i k * ∑ a : ι, C i j a * C i k a := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, h1, h2, h3, gordonQuadForm]; linarith

private lemma integrable_abs_eval_pi_gaussianReal (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma abs_minMaxWeight_deriv_factor_le [Nonempty I] [Nonempty J]
    (β : ℝ) (z : I → J → ℝ) (i : I) (j : J) (c : I → J → ℝ) :
    |minMaxWeight β z i j * (c i j - 2 * ∑ k : J, rowProb β z i k * c i k +
        ∑ r : I, ∑ k : J, minMaxWeight β z r k * c r k)| ≤
      |c i j| + 2 * ∑ k : J, |c i k| + ∑ r : I, ∑ k : J, |c r k| := by
  rw [abs_mul, abs_of_nonneg (minMaxWeight_nonneg β z i j)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (minMaxWeight_le_one β z i j)).trans ?_
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg zero_le_two]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)) zero_le_two
    rw [abs_mul, abs_of_nonneg (rowProb_nonneg β z i k)]
    exact mul_le_of_le_one_left (abs_nonneg _) (rowProb_le_one β z i k)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    rw [abs_mul, abs_of_nonneg (minMaxWeight_nonneg β z r k)]
    exact mul_le_of_le_one_left (abs_nonneg _) (minMaxWeight_le_one β z r k)

private lemma abs_unit_comb_le {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| :=
  calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma continuous_smoothMinMax_comp {α : Type*} [TopologicalSpace α] [Nonempty I]
    [Nonempty J] (β : ℝ) {Z : α → I → J → ℝ} (hZ : ∀ i j, Continuous fun x ↦ Z x i j) :
    Continuous fun x ↦ smoothMinMax β (Z x) :=
  continuous_const.mul (Continuous.log
    (continuous_sum_univ fun i ↦
      (continuous_sum_univ fun j ↦ Real.continuous_exp.comp
        (continuous_const.mul (hZ i j))).inv₀ fun x ↦ (rowExpSum_pos β (Z x) i).ne')
    fun x ↦ (rowInvSum_pos β (Z x)).ne')

private lemma continuous_minMaxWeight_comp {α : Type*} [TopologicalSpace α] [Nonempty I]
    [Nonempty J] (β : ℝ) {Z : α → I → J → ℝ} (hZ : ∀ i j, Continuous fun x ↦ Z x i j)
    (i : I) (j : J) : Continuous fun x ↦ minMaxWeight β (Z x) i j :=
  (((continuous_sum_univ fun k ↦ Real.continuous_exp.comp (continuous_const.mul (hZ i k))).inv₀
      fun x ↦ (rowExpSum_pos β (Z x) i).ne').div
    (continuous_sum_univ fun r ↦
      (continuous_sum_univ fun k ↦ Real.continuous_exp.comp (continuous_const.mul (hZ r k))).inv₀
        fun x ↦ (rowExpSum_pos β (Z x) r).ne')
    fun x ↦ (rowInvSum_pos β (Z x)).ne').mul (continuous_rowProb_comp β hZ i j)

private lemma integrable_mul_minMaxWeight {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [Nonempty I] [Nonempty J] {f : α → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable (fun x ↦ |f x|) μ) (β : ℝ)
    {Z : α → I → J → ℝ} (hZ : ∀ i j, Continuous fun x ↦ Z x i j) (i : I) (j : J) (c : ℝ) :
    Integrable (fun x ↦ c * (f x * minMaxWeight β (Z x) i j)) μ :=
  (hf_int.mono' (hf_cont.mul (continuous_minMaxWeight_comp β hZ i j)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      dsimp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (minMaxWeight_nonneg _ _ _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (minMaxWeight_le_one _ _ _ _))).const_mul c

private lemma integrable_gordonQuadForm_comp {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [Nonempty I] [Nonempty J]
    [DecidableEq I] (β c : ℝ) {Z : α → I → J → ℝ} (hZ : ∀ i j, Continuous fun x ↦ Z x i j)
    (C : I → J → ι → ℝ) : Integrable (fun x ↦ c * gordonQuadForm β (Z x) C) μ := by
  have hp := continuous_rowProb_comp β hZ
  have hw := continuous_minMaxWeight_comp β hZ
  have hrew : (fun x ↦ c * gordonQuadForm β (Z x) C) =
      fun x ↦ ∑ i : I, ∑ j : J, ∑ a : ι, (c * C i j a) * (minMaxWeight β (Z x) i j *
        (C i j a - 2 * ∑ k : J, rowProb β (Z x) i k * C i k a +
          ∑ r : I, ∑ k : J, minMaxWeight β (Z x) r k * C r k a)) := by
    funext x; rw [← gordon_quad_identity β (Z x) C]; simp only [Finset.mul_sum, mul_assoc]
  rw [hrew]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ ?_
  have hcont : Continuous fun x ↦ (c * C i j a) * (minMaxWeight β (Z x) i j *
      (C i j a - 2 * ∑ k : J, rowProb β (Z x) i k * C i k a +
        ∑ r : I, ∑ k : J, minMaxWeight β (Z x) r k * C r k a)) :=
    continuous_const.mul ((hw i j).mul ((continuous_const.sub (continuous_const.mul
      (continuous_sum_univ fun k ↦ (hp i k).mul continuous_const))).add
      (continuous_sum_univ fun r ↦ continuous_sum_univ fun k ↦ (hw r k).mul continuous_const)))
  exact (integrable_const (|c * C i j a| * (|C i j a| + 2 * ∑ k : J, |C i k a| +
      ∑ r : I, ∑ k : J, |C r k a|))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_minMaxWeight_deriv_factor_le β (Z x) i j (fun r k ↦ C r k a)) (abs_nonneg _))

private lemma integral_smoothMinMax_ibp_factor [Nonempty I] [Nonempty J] [DecidableEq I]
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s β : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → J → ℝ := fun g i j ↦ s * (∑ a : ι, C i j a * g a) + y i j
    ∫ g, (∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (g a * minMaxWeight β (Z g) i j)) ∂μ =
      ∫ g, s * β * gordonQuadForm β (Z g) C ∂μ := by
  classical
  intro μ Z
  have hZ_cont (i : I) (j : J) : Continuous fun g ↦ Z g i j := by dsimp [Z]; fun_prop
  have hp_cont := continuous_rowProb_comp β hZ_cont
  have hw_cont := continuous_minMaxWeight_comp β hZ_cont
  have hfib (i : I) (j : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i j a * (g a * minMaxWeight β (Z g) i j)) μ :=
    integrable_mul_minMaxWeight (continuous_apply a) (integrable_abs_eval_pi_gaussianReal a)
      β hZ_cont i j (C i j a)
  have haux_cont (a : ι) (i : I) (j : J) (c : ℝ) :
      Continuous (fun g : ι → ℝ ↦ c * (minMaxWeight β (Z g) i j *
        (C i j a - 2 * ∑ k : J, rowProb β (Z g) i k * C i k a +
          ∑ r : I, ∑ k : J, minMaxWeight β (Z g) r k * C r k a))) :=
    continuous_const.mul ((hw_cont i j).mul ((continuous_const.sub (continuous_const.mul
      (continuous_sum_univ fun k ↦ (hp_cont i k).mul continuous_const))).add
      (continuous_sum_univ fun r ↦ continuous_sum_univ fun k ↦ (hw_cont r k).mul continuous_const)))
  have haux_int (a : ι) (i : I) (j : J) (c : ℝ) :
      Integrable (fun g : ι → ℝ ↦ c * (minMaxWeight β (Z g) i j *
        (C i j a - 2 * ∑ k : J, rowProb β (Z g) i k * C i k a +
          ∑ r : I, ∑ k : J, minMaxWeight β (Z g) r k * C r k a))) μ :=
    (integrable_const (|c| * (|C i j a| + 2 * ∑ k : J, |C i k a| +
        ∑ r : I, ∑ k : J, |C r k a|))).mono' (haux_cont a i j c).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_minMaxWeight_deriv_factor_le β (Z g) i j (fun r k ↦ C r k a)) (abs_nonneg _))
  have hIBP (i : I) (j : J) (a : ι) :
      ∫ g, g a * minMaxWeight β (Z g) i j ∂μ =
        ∫ g, (s * β) * (minMaxWeight β (Z g) i j *
          (C i j a - 2 * ∑ k : J, rowProb β (Z g) i k * C i k a +
            ∑ r : I, ∑ k : J, minMaxWeight β (Z g) r k * C r k a)) ∂μ := by
    refine integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := 1) (B := |s * β| * (|C i j a| + 2 * ∑ k : J, |C i k a| +
        ∑ r : I, ∑ k : J, |C r k a|)) (hw_cont i j) (haux_cont a i j (s * β))
      (fun g ↦ by
        rw [abs_of_nonneg (minMaxWeight_nonneg _ _ _ _)]; exact minMaxWeight_le_one _ _ _ _)
      (fun g ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_minMaxWeight_deriv_factor_le β (Z g) i j (fun r k ↦ C r k a)) (abs_nonneg _))
      (fun g t ↦ ?_)
    have hZ_der (r : I) (k : J) :
        HasDerivAt (fun u ↦ Z (Function.update g a u) r k) (s * C r k a) t := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C r k a' * Function.update g a u a' =
          C r k a * u + ∑ a' ∈ Finset.univ.erase a, C r k a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C r k a' * Function.update g a u a')
          (C r k a) t := by
        simp_rw [hdecomp]
        simpa using ((hasDerivAt_id t).const_mul (C r k a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C r k a' * g a')
      exact (hsum.const_mul s).add_const (y r k)
    refine (hasDerivAt_minMaxWeight β hZ_der i j).congr_deriv ?_
    have hf1 : ∑ k : J, rowProb β (Z (Function.update g a t)) i k * (s * C i k a) =
        s * ∑ k : J, rowProb β (Z (Function.update g a t)) i k * C i k a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hf2 : ∑ r : I, ∑ k : J,
          minMaxWeight β (Z (Function.update g a t)) r k * (s * C r k a) =
        s * ∑ r : I, ∑ k : J, minMaxWeight β (Z (Function.update g a t)) r k * C r k a := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hf1, hf2]; ring
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hfib i j a]
  calc ∑ i : I, ∫ g, (∑ j : J, ∑ a : ι, C i j a * (g a * minMaxWeight β (Z g) i j)) ∂μ
      = ∑ i : I, ∑ j : J, ∑ a : ι, ∫ g, (s * β * C i j a) * (minMaxWeight β (Z g) i j *
          (C i j a - 2 * ∑ k : J, rowProb β (Z g) i k * C i k a +
            ∑ r : I, ∑ k : J, minMaxWeight β (Z g) r k * C r k a)) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hfib i j a]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i j a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, hIBP i j a, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    _ = ∫ g, ∑ i : I, ∑ j : J, ∑ a : ι, (s * β * C i j a) * (minMaxWeight β (Z g) i j *
          (C i j a - 2 * ∑ k : J, rowProb β (Z g) i k * C i k a +
            ∑ r : I, ∑ k : J, minMaxWeight β (Z g) r k * C r k a)) ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun a _ ↦ haux_int a i j (s * β * C i j a)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ haux_int a i j (s * β * C i j a)]
        exact Finset.sum_congr rfl fun j _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ haux_int a i j (s * β * C i j a)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        dsimp only; rw [← gordon_quad_identity β (Z g) C]; simp only [Finset.mul_sum, mul_assoc])

private lemma gordonQuadForm_le_of_cov {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty I] [Nonempty J] [DecidableEq I] (β : ℝ) (z : I → J → ℝ)
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hrow : ∀ i j₁ j₂, ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcross : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a) :
    gordonQuadForm β z B ≤ gordonQuadForm β z A := by
  unfold gordonQuadForm
  have hdiag : ∑ i : I, ∑ j : J, minMaxWeight β z i j * ∑ b : ι₂, B i j b ^ 2 =
      ∑ i : I, ∑ j : J, minMaxWeight β z i j * ∑ a : ι₁, A i j a ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hvar i j]
  have hsame : ∑ i : I, ∑ j : J, ∑ k : J,
        outerProb β z i * (2 - outerProb β z i) * rowProb β z i j * rowProb β z i k *
          ∑ a : ι₁, A i j a * A i k a ≤
      ∑ i : I, ∑ j : J, ∑ k : J,
        outerProb β z i * (2 - outerProb β z i) * rowProb β z i j * rowProb β z i k *
          ∑ b : ι₂, B i j b * B i k b :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hrow i j k)
        (mul_nonneg (mul_nonneg (mul_nonneg (outerProb_nonneg β z i)
          (by linarith [outerProb_le_one β z i])) (rowProb_nonneg β z i j))
          (rowProb_nonneg β z i k))
  have hdiff : (∑ i : I, ∑ r ∈ Finset.univ.erase i, ∑ j : J, ∑ k : J,
        outerProb β z i * outerProb β z r * rowProb β z i j * rowProb β z r k *
          ∑ b : ι₂, B i j b * B r k b) ≤
      ∑ i : I, ∑ r ∈ Finset.univ.erase i, ∑ j : J, ∑ k : J,
        outerProb β z i * outerProb β z r * rowProb β z i j * rowProb β z r k *
          ∑ a : ι₁, A i j a * A r k a :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r hr ↦
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hcross i r j k (Finset.ne_of_mem_erase hr).symm)
          (mul_nonneg (mul_nonneg (mul_nonneg (outerProb_nonneg β z i) (outerProb_nonneg β z r))
            (rowProb_nonneg β z i j)) (rowProb_nonneg β z r k))
  linarith

private lemma integral_smoothMinMax_deriv_nonpos {ι₁ ι₂ : Type*} [Nonempty I] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂] (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hrow : ∀ i j₁ j₂, ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcross : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a)
    {β θ : ℝ} (hβ : 0 < β) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    let μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
    let μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
    let Z : (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ := fun p i j ↦
      Real.cos θ * (∑ a : ι₁, A i j a * p.1 a) + Real.sin θ * (∑ b : ι₂, B i j b * p.2 b)
    ∫ p, (∑ i : I, ∑ j : J, minMaxWeight β (Z p) i j *
        (-Real.sin θ * (∑ a : ι₁, A i j a * p.1 a) + Real.cos θ * (∑ b : ι₂, B i j b * p.2 b)))
        ∂(μ₁.prod μ₂) ≤ 0 := by
  classical
  intro μ₁ μ₂ Z
  have hZ_cont (i : I) (j : J) : Continuous fun p ↦ Z p i j := by dsimp [Z]; fun_prop
  have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, ∑ j : J, ∑ b : ι₂, B i j b * (p.2 b * minMaxWeight β (Z p) i j)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ integrable_mul_minMaxWeight
        ((continuous_apply b).comp continuous_snd)
        ((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)) β hZ_cont i j (B i j b)
  have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, ∑ j : J, ∑ a : ι₁, A i j a * (p.1 a * minMaxWeight β (Z p) i j)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ integrable_mul_minMaxWeight
        ((continuous_apply a).comp continuous_fst)
        ((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)) β hZ_cont i j (A i j a)
  have hquadB := integrable_gordonQuadForm_comp (μ := μ₁.prod μ₂)
    β (Real.sin θ * Real.cos θ * β) hZ_cont B
  have hquadA := integrable_gordonQuadForm_comp (μ := μ₁.prod μ₂)
    β (Real.sin θ * Real.cos θ * β) hZ_cont A
  have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
      (∑ i : I, ∑ j : J, minMaxWeight β (Z p) i j *
        (-Real.sin θ * (∑ a : ι₁, A i j a * p.1 a) + Real.cos θ * (∑ b : ι₂, B i j b * p.2 b))) =
      (Real.cos θ * ∑ i : I, ∑ j : J, ∑ b : ι₂, B i j b * (p.2 b * minMaxWeight β (Z p) i j)) -
      Real.sin θ * ∑ i : I, ∑ j : J, ∑ a : ι₁, A i j a * (p.1 a * minMaxWeight β (Z p) i j) := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
      (Finset.sum_congr rfl fun a _ ↦ by ring)
  have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ j : J, ∑ b : ι₂,
        B i j b * (p.2 b * minMaxWeight β (Z p) i j) ∂(μ₁.prod μ₂) =
      ∫ p, Real.sin θ * Real.cos θ * β * gordonQuadForm β (Z p) B ∂(μ₁.prod μ₂) := by
    rw [integral_prod _ hY_sum_int, ← integral_const_mul, integral_prod _ hquadB]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    have hibp := integral_smoothMinMax_ibp_factor B
      (fun i j ↦ Real.cos θ * ∑ a : ι₁, A i j a * g a) (Real.sin θ) β
    have hZeq (h : ι₂ → ℝ) : (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) +
        Real.cos θ * ∑ a : ι₁, A i j a * g a) = Z (g, h) := by
      funext i j; simp [Z, add_comm]
    simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
  have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ j : J, ∑ a : ι₁,
        A i j a * (p.1 a * minMaxWeight β (Z p) i j) ∂(μ₁.prod μ₂) =
      ∫ p, Real.sin θ * Real.cos θ * β * gordonQuadForm β (Z p) A ∂(μ₁.prod μ₂) := by
    rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul, integral_prod_symm _ hquadA]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
    have hibp := integral_smoothMinMax_ibp_factor A
      (fun i j ↦ Real.sin θ * ∑ b : ι₂, B i j b * h b) (Real.cos θ) β
    have hZeq (g : ι₁ → ℝ) : (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) +
        Real.sin θ * ∑ b : ι₂, B i j b * h b) = Z (g, h) := rfl
    simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
  simp_rw [hF'_eq]
  rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
    integral_const_mul, integral_const_mul, hY_part, hX_part, ← integral_sub hquadB hquadA]
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  refine integral_nonpos fun p ↦ ?_; change _ - _ ≤ 0; rw [sub_nonpos]
  exact mul_le_mul_of_nonneg_left (gordonQuadForm_le_of_cov β (Z p) A B hvar hrow hcross)
    (by positivity)

private lemma integral_smoothMinMax_ge_of_cov {ι₁ ι₂ : Type*} [Nonempty I] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂] (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hrow : ∀ i j₁ j₂, ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcross : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a)
    {β : ℝ} (hβ : 0 < β) :
    ∫ h, smoothMinMax β (fun i j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, smoothMinMax β (fun i j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → J → (ι₁ → ℝ) → ℝ := fun i j g ↦ ∑ a : ι₁, A i j a * g a
  let Y : I → J → (ι₂ → ℝ) → ℝ := fun i j h ↦ ∑ b : ι₂, B i j b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p i j ↦ Real.cos θ * X i j p.1 + Real.sin θ * Y i j p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, smoothMinMax β (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) (i : I) (j : J) : Continuous fun p ↦ Z θ p i j := by
    dsimp [Z, X, Y]; fun_prop
  have hsoft_cont (θ : ℝ) : Continuous fun p ↦ smoothMinMax β (Z θ p) :=
    continuous_smoothMinMax_comp β (hZ_cont θ)
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((integrable_abs_linear_pi_gaussianReal (A i j)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussianReal (B i j)).comp_snd (μ := μ₁))
  have hF_int (θ : ℝ) : Integrable (fun p ↦ smoothMinMax β (Z θ p)) (μ₁.prod μ₂) := by
    have hCI : 0 ≤ β⁻¹ * Real.log (Fintype.card I) := mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
    have hCJ : 0 ≤ β⁻¹ * Real.log (Fintype.card J) := mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J)))
    refine (hbound_int.add (integrable_const
        (β⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)))).mono'
      (hsoft_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ Z θ p i j)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p i₀)
    have hM : |Finset.univ.inf' Finset.univ_nonempty (fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ Z θ p i j)| ≤
        ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2|) := by
      rw [hi₀, hj₀]
      exact (abs_unit_comb_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)).trans
        ((Finset.single_le_sum (f := fun j : J ↦ |X i₀ j p.1| + |Y i₀ j p.2|)
          (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j₀)).trans
        (Finset.single_le_sum (f := fun i : I ↦ ∑ j : J, (|X i j p.1| + |Y i j p.2|))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i₀)))
    constructor <;> linarith [inf'_sup'_sub_le_smoothMinMax hβ (Z θ p),
      smoothMinMax_le_inf'_sup'_add hβ (Z θ p), (abs_le.mp hM).1, (abs_le.mp hM).2]
  have hderiv_φ (θ : ℝ) : HasDerivAt φ
      (∫ p, (∑ i : I, ∑ j : J, minMaxWeight β (Z θ p) i j *
        (-Real.sin θ * X i j p.1 + Real.cos θ * Y i j p.2)) ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous fun p ↦ ∑ i : I, ∑ j : J,
        minMaxWeight β (Z θ p) i j * (-Real.sin θ * X i j p.1 + Real.cos θ * Y i j p.2) :=
      continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦
        (continuous_minMaxWeight_comp β (hZ_cont θ) i j).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hsoft_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_smoothMinMax hβ fun i j ↦
        ((Real.hasDerivAt_cos t).mul_const (X i j p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i j p.2)))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [abs_mul, abs_of_nonneg (minMaxWeight_nonneg β (Z t p) i j)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (minMaxWeight_le_one β (Z t p) i j)).trans
      (abs_unit_comb_le (by rw [abs_neg]; exact Real.abs_sin_le_one t) (Real.abs_cos_le_one t))
  have hanti : AntitoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by
        rw [(hderiv_φ θ).deriv]
        exact integral_smoothMinMax_deriv_nonpos A B hvar hrow hcross hβ (interior_subset hθ))
  have hpi_le := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, smoothMinMax β (fun i j ↦ X i j g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, smoothMinMax β (fun i j ↦ Y i j h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at hpi_le

private lemma integrable_inf'_sup'_linear_pi_gaussianReal [Nonempty I] [Nonempty J]
    (C : I → J → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_abs_linear_pi_gaussianReal (C i j)).mono'
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C i j a * x a)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ ∑ a : ι, C i₀ j a * x a)
  rw [hi₀, hj₀]
  exact (Finset.single_le_sum (f := fun j : J ↦ |∑ a : ι, C i₀ j a * x a|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)).trans
    (Finset.single_le_sum (f := fun i : I ↦ ∑ j : J, |∑ a : ι, C i j a * x a|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))

private lemma integrable_smoothMinMax_linear_pi_gaussianReal [Nonempty I] [Nonempty J]
    (C : I → J → ι → ℝ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦ smoothMinMax β fun i j ↦ ∑ a : ι, C i j a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hCI : 0 ≤ β⁻¹ * Real.log (Fintype.card I) := mul_nonneg (inv_nonneg.mpr hβ.le)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
  have hCJ : 0 ≤ β⁻¹ * Real.log (Fintype.card J) := mul_nonneg (inv_nonneg.mpr hβ.le)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J)))
  have hcont := continuous_smoothMinMax_comp β
    (Z := fun (x : ι → ℝ) i j ↦ ∑ a : ι, C i j a * x a) fun i j ↦ by fun_prop
  refine (((integrable_inf'_sup'_linear_pi_gaussianReal C).abs).add
      (integrable_const (β⁻¹ * Real.log (Fintype.card I) +
        β⁻¹ * Real.log (Fintype.card J)))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  constructor <;> linarith [inf'_sup'_sub_le_smoothMinMax hβ (fun i j ↦ ∑ a : ι, C i j a * x a),
    smoothMinMax_le_inf'_sup'_add hβ (fun i j ↦ ∑ a : ι, C i j a * x a),
    neg_abs_le (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a),
    le_abs_self (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a)]

end SmoothMinMax

/-- **Gordon's min-max Gaussian comparison inequality (finite index sets).** Let centered Gaussian
arrays `X_{i,j} = ∑ a, A i j a * g a` and `Y_{i,j} = ∑ b, B i j b * h b` have identical
coordinate variances, non-smaller within-row covariances for `Y`, and non-larger cross-row
covariances for `Y`. Then `𝔼[min_i max_j Y_{i,j}] ≤ 𝔼[min_i max_j X_{i,j}]`. -/
theorem integral_inf'_sup'_ge_of_cov_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hrow : ∀ i j₁ j₂, ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcross : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a) :
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hX_int := integrable_inf'_sup'_linear_pi_gaussianReal A
  have hY_int := integrable_inf'_sup'_linear_pi_gaussianReal B
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set cI : ℝ := Real.log (Fintype.card I)
  set cJ : ℝ := Real.log (Fintype.card J)
  have hcI : 0 ≤ cI := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  have hcJ : 0 ≤ cJ := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))
  set β : ℝ := (cI + cJ + 1) / ε
  have hβ : 0 < β := div_pos (by linarith) hε
  have h1 : (∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b) ∂μ₂) -
      β⁻¹ * cI ≤ ∫ h, smoothMinMax β (fun i j ↦ ∑ b : ι₂, B i j b * h b) ∂μ₂ :=
    calc _ = ∫ h, ((Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b) -
            β⁻¹ * cI) ∂μ₂ := by
          rw [integral_sub hY_int (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (hY_int.sub (integrable_const _))
          (integrable_smoothMinMax_linear_pi_gaussianReal B hβ) fun _ ↦
          inf'_sup'_sub_le_smoothMinMax hβ _
  have h2 : ∫ g, smoothMinMax β (fun i j ↦ ∑ a : ι₁, A i j a * g a) ∂μ₁ ≤
      (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a) ∂μ₁) +
      β⁻¹ * cJ :=
    calc _ ≤ ∫ g, ((Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a) +
            β⁻¹ * cJ) ∂μ₁ := integral_mono (integrable_smoothMinMax_linear_pi_gaussianReal A hβ)
          (hX_int.add (integrable_const _)) fun _ ↦ smoothMinMax_le_inf'_sup'_add hβ _
      _ = _ := by
          rw [integral_add hX_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hβc : β⁻¹ * (cI + cJ) ≤ ε := by
    rw [show β⁻¹ * (cI + cJ) = ε * ((cI + cJ) / (cI + cJ + 1)) by dsimp only [β]; field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  linarith [integral_smoothMinMax_ge_of_cov A B hvar hrow hcross hβ]

/-! ### 2. Gaussian Euclidean-norm expectation lower bound -/

section GaussianNormLowerBound

/-- **Sharp lower bound on the expected Euclidean norm of a standard Gaussian vector.** For every
`l ≥ 1`, `√(l - 1 / 2) ≤ 𝔼[‖h‖₂]` under `stdGaussian (EuclideanSpace ℝ (Fin l))`. -/
theorem sqrt_sub_half_le_integral_norm_stdGaussian (l : ℕ) (hl : 1 ≤ l) :
    Real.sqrt ((l : ℝ) - 1 / 2) ≤
      ∫ h : EuclideanSpace ℝ (Fin l), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin l)) := by
  have hvar_le : Var[fun h : EuclideanSpace ℝ (Fin l) ↦ ‖h‖;
      stdGaussian (EuclideanSpace ℝ (Fin l))] ≤ 1 / 2 := by
    simpa using variance_le_half_sq_of_even_lipschitzWith_stdGaussian
      (E := EuclideanSpace ℝ (Fin l)) (K := 1) lipschitzWith_one_norm fun h ↦ norm_neg h
  have hmem : MemLp (fun h : EuclideanSpace ℝ (Fin l) ↦ ‖h‖) 2
      (stdGaussian (EuclideanSpace ℝ (Fin l))) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))).norm
  have hsq_eq : ∫ h : EuclideanSpace ℝ (Fin l), ‖h‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin l)) = (l : ℝ) := by
    rw [← map_pi_eq_stdGaussian,
      integral_map (f := fun h : EuclideanSpace ℝ (Fin l) ↦ ‖h‖ ^ 2)
        (WithLp.measurable_toLp 2 _).aemeasurable (by fun_prop)]
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord (i : Fin l) : Integrable (fun x : Fin l → ℝ ↦ (x i) ^ 2)
        (Measure.pi fun _ : Fin l ↦ gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin l ↦ gaussianReal 0 1) i)).integrable_sq
    rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
    have hterm (i : Fin l) : ∫ x : Fin l → ℝ, (x i) ^ 2
        ∂(Measure.pi fun _ : Fin l ↦ gaussianReal 0 1) = 1 := by
      have hmp := measurePreserving_eval (fun _ : Fin l ↦ gaussianReal 0 1) i
      have h := integral_map (μ := Measure.pi fun _ : Fin l ↦ gaussianReal 0 1)
        (f := fun t : ℝ ↦ t ^ 2) hmp.measurable.aemeasurable (by fun_prop)
      rw [hmp.map_eq] at h; simpa using h.symm.trans (integral_sq_gaussianReal 0 1)
    simp [hterm]
  have hvar_eq := variance_eq_sub hmem; simp only [Pi.pow_apply] at hvar_eq
  have hnn : 0 ≤ (l : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl; linarith
  have hsq_le : Real.sqrt ((l : ℝ) - 1 / 2) ^ 2 ≤
      (∫ h : EuclideanSpace ℝ (Fin l), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin l))) ^ 2 := by
    rw [Real.sq_sqrt hnn]; linarith
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)).mp hsq_le

end GaussianNormLowerBound

/-! ### 3. Gordon's escape through a mesh (expectation and tail bounds) -/

section EscapeThroughAMesh

private def matOfEucl {n l : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin l)) :
    Matrix (Fin n) (Fin l) ℝ := Matrix.of fun a b ↦ x.ofLp (a, b)

private def euclOfMat {n l : ℕ} (Ω : Matrix (Fin n) (Fin l) ℝ) :
    EuclideanSpace ℝ (Fin n × Fin l) := WithLp.toLp 2 fun p : Fin n × Fin l ↦ Ω p.1 p.2

private def minNormOn {n l : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ω : Matrix (Fin n) (Fin l) ℝ) : ℝ :=
  sInf ((fun w : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (Ωᵀ *ᵥ w.ofLp)‖) '' S)

private lemma exists_norm_sub_le_of_isCover {E : Type*} [SeminormedAddCommGroup E] {η : ℝ≥0}
    {s : Set E} {N : Finset E} (hcov : Metric.IsCover η s N) {x : E} (hx : x ∈ s) :
    ∃ y ∈ N, ‖x - y‖ ≤ (η : ℝ) := by
  obtain ⟨y, hy, hxy⟩ := hcov hx
  refine ⟨y, Finset.mem_coe.mp hy, ?_⟩
  have hdist : dist x y ≤ (η : ℝ) := by simpa [edist_dist] using hxy
  rwa [dist_eq_norm] at hdist

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hmp : MeasurePreserving φ μ ν)
    {f : β → ℝ} (hf : AEStronglyMeasurable f ν) : ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)
  rw [hmp.map_eq] at h; exact h.symm

private lemma norm_toLp_transpose_mulVec_le_frobenius {n l : ℕ}
    (Ω : Matrix (Fin n) (Fin l) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Ωᵀ *ᵥ v.ofLp)‖ ≤ ‖euclOfMat Ω‖ * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (Ωᵀ *ᵥ v.ofLp)‖ ^ 2 ≤ (‖euclOfMat Ω‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simpa [euclOfMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Fin n ↦ Ω a b) (fun a : Fin n ↦ v.ofLp a)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma continuous_norm_transpose_mulVec {n l : ℕ} (Ω : Matrix (Fin n) (Fin l) ℝ) :
    Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (Ωᵀ *ᵥ w.ofLp)‖ := by
  have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (Ωᵀ *ᵥ w.ofLp)‖) =
      fun w ↦ ‖Ωᵀ.toEuclideanLin.toContinuousLinearMap w‖ := by funext w; congr 1
  rw [heq]; fun_prop

private lemma exists_minNormOn_eq {n l : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) (Ω : Matrix (Fin n) (Fin l) ℝ) :
    ∃ w₀ ∈ S, minNormOn S Ω = ‖WithLp.toLp 2 (Ωᵀ *ᵥ w₀.ofLp)‖ := by
  obtain ⟨w₀, hw₀, hmin⟩ :=
    hS_cpt.exists_isMinOn hS_ne (continuous_norm_transpose_mulVec Ω).continuousOn
  exact ⟨w₀, hw₀, le_antisymm
    (csInf_le (hS_cpt.image (continuous_norm_transpose_mulVec Ω)).bddBelow ⟨w₀, hw₀, rfl⟩)
    (le_csInf (hS_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hmin hw))⟩

private lemma exists_sSup_eq_inner {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) (g : EuclideanSpace ℝ (Fin n)) :
    ∃ w₀ ∈ S, sSup ((fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪g, w⟫) '' S) = ⟪g, w₀⟫ := by
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪g, w⟫ :=
    continuous_const.inner continuous_id
  obtain ⟨w₀, hw₀, hmax⟩ := hS_cpt.exists_isMaxOn hS_ne hcont.continuousOn
  exact ⟨w₀, hw₀, le_antisymm
    (csSup_le (hS_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw))
    (le_csSup (hS_cpt.image hcont).bddAbove ⟨w₀, hw₀, rfl⟩)⟩

private lemma lipschitzWith_one_minNormOn {n l : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) (hS_unit : ∀ w ∈ S, ‖w‖ = 1) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n × Fin l) ↦ minNormOn S (matOfEucl x)) := by
  have hstep (x y : EuclideanSpace ℝ (Fin n × Fin l)) :
      minNormOn S (matOfEucl x) - minNormOn S (matOfEucl y) ≤ dist x y := by
    obtain ⟨w, hw, hFy⟩ := exists_minNormOn_eq hS_cpt hS_ne (matOfEucl y)
    have hFx : minNormOn S (matOfEucl x) ≤ ‖WithLp.toLp 2 ((matOfEucl x)ᵀ *ᵥ w.ofLp)‖ :=
      csInf_le (hS_cpt.image (continuous_norm_transpose_mulVec (matOfEucl x))).bddBelow ⟨w, hw, rfl⟩
    have hsub : WithLp.toLp 2 ((matOfEucl x)ᵀ *ᵥ w.ofLp) -
          WithLp.toLp 2 ((matOfEucl y)ᵀ *ᵥ w.ofLp) =
        WithLp.toLp 2 ((matOfEucl (x - y))ᵀ *ᵥ w.ofLp) := by
      ext b; simp [matOfEucl, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
    calc minNormOn S (matOfEucl x) - minNormOn S (matOfEucl y)
        ≤ ‖WithLp.toLp 2 ((matOfEucl x)ᵀ *ᵥ w.ofLp)‖ -
            ‖WithLp.toLp 2 ((matOfEucl y)ᵀ *ᵥ w.ofLp)‖ := by linarith
      _ ≤ ‖WithLp.toLp 2 ((matOfEucl x)ᵀ *ᵥ w.ofLp) -
            WithLp.toLp 2 ((matOfEucl y)ᵀ *ᵥ w.ofLp)‖ := norm_sub_norm_le _ _
      _ = ‖WithLp.toLp 2 ((matOfEucl (x - y))ᵀ *ᵥ w.ofLp)‖ := by rw [hsub]
      _ ≤ ‖euclOfMat (matOfEucl (x - y))‖ * ‖w‖ :=
          norm_toLp_transpose_mulVec_le_frobenius (matOfEucl (x - y)) w
      _ = dist x y := by rw [hS_unit w hw, mul_one, dist_eq_norm]; rfl
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  exact ⟨by linarith [hstep y x, dist_comm x y], hstep x y⟩

private lemma lipschitzWith_one_sSup_inner_sphere {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) (hS_unit : ∀ w ∈ S, ‖w‖ = 1) :
    LipschitzWith 1 (fun g : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪g, w⟫) '' S)) := by
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ sSup ((fun w ↦ ⟪g, w⟫) '' S)
  have hstep (g₁ g₂ : EuclideanSpace ℝ (Fin n)) : G g₁ - G g₂ ≤ dist g₁ g₂ := by
    obtain ⟨w, hw, hG1⟩ := exists_sSup_eq_inner hS_cpt hS_ne g₁
    have hG2 : ⟪g₂, w⟫ ≤ G g₂ :=
      le_csSup (hS_cpt.image (continuous_const.inner continuous_id)).bddAbove ⟨w, hw, rfl⟩
    calc G g₁ - G g₂ ≤ ⟪g₁, w⟫ - ⟪g₂, w⟫ := by linarith
      _ = ⟪g₁ - g₂, w⟫ := (inner_sub_left g₁ g₂ w).symm
      _ ≤ ‖g₁ - g₂‖ * ‖w‖ := real_inner_le_norm (g₁ - g₂) w
      _ = dist g₁ g₂ := by rw [hS_unit w hw, mul_one, dist_eq_norm]
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  exact ⟨by linarith [hstep g₂ g₁, dist_comm g₁ g₂], hstep g₁ g₂⟩

private lemma one_sub_mul_norm_le_sup'_inner_of_isCover {l : ℕ}
    {N : Finset (EuclideanSpace ℝ (Fin l))} [Nonempty ↥N] {η : ℝ≥0}
    (hcov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin l)) 1) N)
    (h : EuclideanSpace ℝ (Fin l)) :
    (1 - (η : ℝ)) * ‖h‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun y : ↥N ↦ ⟪h, y.val⟫ := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let u : EuclideanSpace ℝ (Fin l) := ‖h‖⁻¹ • h
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin l)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨y, hyN, huy⟩ := exists_norm_sub_le_of_isCover hcov hu
    have hinner_u : ⟪h, u⟫ = ‖h‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    have hdiff : ‖h‖ - ⟪h, y⟫ ≤ ‖h‖ * (η : ℝ) :=
      calc ‖h‖ - ⟪h, y⟫ = ⟪h, u - y⟫ := by rw [inner_sub_right, hinner_u]
        _ ≤ ‖h‖ * ‖u - y‖ := real_inner_le_norm h (u - y)
        _ ≤ ‖h‖ * (η : ℝ) := mul_le_mul_of_nonneg_left huy hpos.le
    exact (show (1 - (η : ℝ)) * ‖h‖ ≤ ⟪h, y⟫ by linarith).trans
      (Finset.le_sup' (f := fun z : ↥N ↦ ⟪h, z.val⟫) (Finset.mem_univ ⟨y, hyN⟩))

private lemma sup'_add_const {J : Type*} [Fintype J] [Nonempty J] (f : J → ℝ) (c : ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ f j + c) =
      (Finset.univ.sup' Finset.univ_nonempty f) + c := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
    have := Finset.le_sup' f (Finset.mem_univ j); linarith) ?_
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [hj₀]; exact Finset.le_sup' (f := fun j ↦ f j + c) (Finset.mem_univ j₀)

private lemma inf'_add_const {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (c : ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ f i + c) =
      (Finset.univ.inf' Finset.univ_nonempty f) + c := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
    have := Finset.inf'_le f (Finset.mem_univ i); linarith)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [hi₀]; exact Finset.inf'_le (f := fun i ↦ f i + c) (Finset.mem_univ i₀)

private lemma integrable_of_lipschitzWith_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) : Integrable f (stdGaussian E) := by
  refine ((integrable_const |f 0|).add
      ((IsGaussian.integrable_id (μ := stdGaussian E)).norm.const_mul (K : ℝ))).mono'
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; simp only [Pi.add_apply, id_eq]
  have h1 : |f x - f 0| ≤ (K : ℝ) * ‖x‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul x 0
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma integral_sInf_norm_net_lhs_le {n l : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty)
    (hS_unit : ∀ w ∈ S, ‖w‖ = 1) {N_S : Finset (EuclideanSpace ℝ (Fin n))}
    {N_Y : Finset (EuclideanSpace ℝ (Fin l))} [Nonempty ↥N_S] [Nonempty ↥N_Y]
    {η : ℝ≥0} (hNS_sub : (N_S : Set _) ⊆ S)
    (hNY_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin l)) 1) N_Y) :
    let B : ↥N_S → ↥N_Y → (Fin n ⊕ Fin l) → ℝ := fun w y ↦
      Sum.elim (fun a : Fin n ↦ w.val.ofLp a) (fun b : Fin l ↦ y.val.ofLp b)
    (1 - (η : ℝ)) *
        (∫ h : EuclideanSpace ℝ (Fin l), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin l))) -
      (∫ g : EuclideanSpace ℝ (Fin n), sSup ((fun w ↦ ⟪g, w⟫) '' S)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ∫ z, (Finset.univ.inf' Finset.univ_nonempty fun w : ↥N_S ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦
          ∑ b : Fin n ⊕ Fin l, B w y b * z b)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin l ↦ gaussianReal 0 1) := by
  intro B
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ sSup ((fun w ↦ ⟪g, w⟫) '' S)
  have hG_lip := lipschitzWith_one_sSup_inner_sphere hS_cpt hS_ne hS_unit
  set μ₂ : Measure ((Fin n ⊕ Fin l) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let gOf : ((Fin n ⊕ Fin l) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 fun a ↦ z (Sum.inl a)
  let hOf : ((Fin n ⊕ Fin l) → ℝ) → EuclideanSpace ℝ (Fin l) :=
    fun z ↦ WithLp.toLp 2 fun b ↦ z (Sum.inr b)
  have hmp_g : MeasurePreserving gOf μ₂ (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    MeasurePreserving.comp ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
      (measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi _))
  have hmp_h : MeasurePreserving hOf μ₂ (stdGaussian (EuclideanSpace ℝ (Fin l))) :=
    MeasurePreserving.comp ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
      (measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi _))
  have hmp_neg_g : MeasurePreserving (fun z ↦ -gOf z) μ₂ (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    MeasurePreserving.comp ⟨continuous_neg.measurable, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
      hmp_g
  have hLHS_pt (z : (Fin n ⊕ Fin l) → ℝ) :
      (1 - (η : ℝ)) * ‖hOf z‖ - G (-gOf z) ≤
        Finset.univ.inf' Finset.univ_nonempty fun w : ↥N_S ↦
          Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦
            ∑ b : Fin n ⊕ Fin l, B w y b * z b := by
    have hterm (w : ↥N_S) (y : ↥N_Y) : ∑ b : Fin n ⊕ Fin l, B w y b * z b =
        ⟪hOf z, y.val⟫ + ⟪gOf z, w.val⟫ := by
      rw [Fintype.sum_sum_type, add_comm]
      simp only [B, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, gOf, hOf]
    simp_rw [hterm, sup'_add_const]
    have hinf_eq : (Finset.univ.inf' Finset.univ_nonempty fun w : ↥N_S ↦
          (Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦ ⟪hOf z, y.val⟫) + ⟪gOf z, w.val⟫) =
        (Finset.univ.inf' Finset.univ_nonempty fun w : ↥N_S ↦ ⟪gOf z, w.val⟫) +
          (Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦ ⟪hOf z, y.val⟫) := by
      simp_rw [add_comm (Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦ ⟪hOf z, y.val⟫)]
      exact inf'_add_const _ _
    rw [hinf_eq]
    have hneg_le : -G (-gOf z) ≤
        Finset.univ.inf' Finset.univ_nonempty fun w : ↥N_S ↦ ⟪gOf z, w.val⟫ := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦ ?_
      have hle : ⟪-gOf z, w.val⟫ ≤ G (-gOf z) :=
        le_csSup (hS_cpt.image (continuous_const.inner continuous_id)).bddAbove
          ⟨w.val, hNS_sub w.property, rfl⟩
      rw [inner_neg_left] at hle; linarith
    linarith [one_sub_mul_norm_le_sup'_inner_of_isCover hNY_cov (hOf z)]
  have hGneg_int : Integrable (fun z ↦ G (-gOf z)) μ₂ :=
    (hmp_neg_g.integrable_comp hG_lip.continuous.aestronglyMeasurable).mpr
      (integrable_of_lipschitzWith_stdGaussian hG_lip)
  have hnorm_h_comp : Integrable (fun z ↦ ‖hOf z‖) μ₂ :=
    (hmp_h.integrable_comp continuous_norm.aestronglyMeasurable).mpr
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))).norm
  calc _ = ∫ z, ((1 - (η : ℝ)) * ‖hOf z‖ - G (-gOf z)) ∂μ₂ := by
        rw [integral_sub (hnorm_h_comp.const_mul _) hGneg_int, integral_const_mul,
          integral_comp_measurePreserving hmp_h continuous_norm.aestronglyMeasurable,
          integral_comp_measurePreserving hmp_neg_g hG_lip.continuous.aestronglyMeasurable]
    _ ≤ _ := integral_mono ((hnorm_h_comp.const_mul _).sub hGneg_int)
        (integrable_inf'_sup'_linear_pi_gaussianReal B) hLHS_pt

private lemma inf'_sup'_inner_le_minNormOn_add {n l : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty)
    {N_S : Finset (EuclideanSpace ℝ (Fin n))} {N_Y : Finset (EuclideanSpace ℝ (Fin l))}
    [Nonempty ↥N_S] [Nonempty ↥N_Y] {η : ℝ≥0} (hNS_cov : Metric.IsCover η S N_S)
    (hNY_sub : (N_Y : Set _) ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin l)) 1)
    (Ω : Matrix (Fin n) (Fin l) ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun w : ↥N_S ↦
      Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦
        ⟪WithLp.toLp 2 (Ωᵀ *ᵥ w.val.ofLp), y.val⟫) ≤
      minNormOn S Ω + (η : ℝ) * ‖euclOfMat Ω‖ := by
  have hny (y : ↥N_Y) : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hNY_sub y.property)
  obtain ⟨wStar, hwStar, hFstar⟩ := exists_minNormOn_eq hS_cpt hS_ne Ω
  obtain ⟨wNet, hwNet, hdist⟩ := exists_norm_sub_le_of_isCover hNS_cov hwStar
  have h1 := Finset.inf'_le (s := Finset.univ)
    (f := fun w : ↥N_S ↦ Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦
      ⟪WithLp.toLp 2 (Ωᵀ *ᵥ w.val.ofLp), y.val⟫) (Finset.mem_univ (⟨wNet, hwNet⟩ : ↥N_S))
  have h2 : (Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦
      ⟪WithLp.toLp 2 (Ωᵀ *ᵥ wNet.ofLp), y.val⟫) ≤ ‖WithLp.toLp 2 (Ωᵀ *ᵥ wNet.ofLp)‖ :=
    Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦
      (real_inner_le_norm _ _).trans_eq (by rw [hny y, mul_one])
  have h3 : ‖WithLp.toLp 2 (Ωᵀ *ᵥ wNet.ofLp)‖ ≤
      minNormOn S Ω + ‖WithLp.toLp 2 (Ωᵀ *ᵥ (wNet - wStar).ofLp)‖ := by
    have hadd : WithLp.toLp 2 (Ωᵀ *ᵥ wNet.ofLp) =
        WithLp.toLp 2 (Ωᵀ *ᵥ wStar.ofLp) + WithLp.toLp 2 (Ωᵀ *ᵥ (wNet - wStar).ofLp) := by
      ext b; simp [Matrix.mulVec, dotProduct, mul_sub]
    rw [hadd, hFstar]; exact norm_add_le _ _
  have h4 : ‖WithLp.toLp 2 (Ωᵀ *ᵥ (wNet - wStar).ofLp)‖ ≤ (η : ℝ) * ‖euclOfMat Ω‖ :=
    (norm_toLp_transpose_mulVec_le_frobenius Ω (wNet - wStar)).trans <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by rwa [norm_sub_rev]) (norm_nonneg _)
  linarith

private lemma integral_sInf_norm_net_rhs_le {n l : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty)
    (hS_unit : ∀ w ∈ S, ‖w‖ = 1) {N_S : Finset (EuclideanSpace ℝ (Fin n))}
    {N_Y : Finset (EuclideanSpace ℝ (Fin l))} [Nonempty ↥N_S] [Nonempty ↥N_Y]
    {η : ℝ≥0} (hNS_cov : Metric.IsCover η S N_S)
    (hNY_sub : (N_Y : Set _) ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin l)) 1) :
    let A : ↥N_S → ↥N_Y → ((Fin n × Fin l) ⊕ Unit) → ℝ := fun w y ↦
      Sum.elim (fun p : Fin n × Fin l ↦ w.val.ofLp p.1 * y.val.ofLp p.2) (fun _ : Unit ↦ (1 : ℝ))
    ∫ u, (Finset.univ.inf' Finset.univ_nonempty fun w : ↥N_S ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦
          ∑ a : (Fin n × Fin l) ⊕ Unit, A w y a * u a)
        ∂(Measure.pi fun _ : (Fin n × Fin l) ⊕ Unit ↦ gaussianReal 0 1) ≤
      (∫ Ω : Matrix (Fin n) (Fin l) ℝ, minNormOn S Ω ∂stdGaussianMatrix n l) +
      (η : ℝ) * ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖euclOfMat Ω‖ ∂stdGaussianMatrix n l := by
  intro A
  have hF_lip := lipschitzWith_one_minNormOn (l := l) hS_cpt hS_ne hS_unit
  have htoE_cont : Continuous (euclOfMat (n := n) (l := l)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_apply_apply p.1 p.2)
  have hF_eq : minNormOn (l := l) S = (fun x ↦ minNormOn S (matOfEucl x)) ∘ euclOfMat := rfl
  have hF_cont : Continuous (minNormOn (l := l) S) := hF_eq ▸ hF_lip.continuous.comp htoE_cont
  have hmp_eucl := measurePreserving_toEuclidean_stdGaussianMatrix n l
  have hF_int : Integrable (minNormOn (l := l) S) (stdGaussianMatrix n l) :=
    hF_eq ▸ (hmp_eucl.integrable_comp hF_lip.continuous.aestronglyMeasurable).mpr
      (integrable_of_lipschitzWith_stdGaussian hF_lip)
  have hnorm_mat_int : Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖euclOfMat Ω‖)
      (stdGaussianMatrix n l) :=
    (hmp_eucl.integrable_comp continuous_norm.aestronglyMeasurable).mpr
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin l)))).norm
  set μ₁ : Measure (((Fin n × Fin l) ⊕ Unit) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let matOf : (((Fin n × Fin l) ⊕ Unit) → ℝ) → Matrix (Fin n) (Fin l) ℝ :=
    fun u ↦ Matrix.of fun a b ↦ u (Sum.inl (a, b))
  let gamOf : (((Fin n × Fin l) ⊕ Unit) → ℝ) → ℝ := fun u ↦ u (Sum.inr ())
  have hmp_mat : MeasurePreserving matOf μ₁ (stdGaussianMatrix n l) :=
    (measurePreserving_of_pi_stdGaussianMatrix n l).comp
      (measurePreserving_fst.comp
        (measurePreserving_sumPiEquivProdPi fun _ : (Fin n × Fin l) ⊕ Unit ↦ gaussianReal 0 1))
  have hmp_gam : MeasurePreserving gamOf μ₁ (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : (Fin n × Fin l) ⊕ Unit ↦ gaussianReal 0 1) (Sum.inr ())
  have hRHS_pt (u : ((Fin n × Fin l) ⊕ Unit) → ℝ) :
      (Finset.univ.inf' Finset.univ_nonempty fun w : ↥N_S ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : ↥N_Y ↦
          ∑ a : (Fin n × Fin l) ⊕ Unit, A w y a * u a) ≤
        minNormOn S (matOf u) + (η : ℝ) * ‖euclOfMat (matOf u)‖ + gamOf u := by
    have hterm (w : ↥N_S) (y : ↥N_Y) : ∑ a : (Fin n × Fin l) ⊕ Unit, A w y a * u a =
        ⟪WithLp.toLp 2 ((matOf u)ᵀ *ᵥ w.val.ofLp), y.val⟫ + gamOf u := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [A, Sum.elim_inl, Sum.elim_inr, one_mul, Finset.univ_unique, Finset.sum_singleton,
        gamOf]
      congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, matOf, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hterm, sup'_add_const, inf'_add_const]
    linarith [inf'_sup'_inner_le_minNormOn_add hS_cpt hS_ne hNS_cov hNY_sub (matOf u)]
  have hF_comp : Integrable (fun u ↦ minNormOn S (matOf u)) μ₁ :=
    (hmp_mat.integrable_comp hF_cont.aestronglyMeasurable).mpr hF_int
  have hnorm_mat_comp : Integrable (fun u ↦ ‖euclOfMat (matOf u)‖) μ₁ :=
    (hmp_mat.integrable_comp (continuous_norm.comp htoE_cont).aestronglyMeasurable).mpr
      hnorm_mat_int
  have hgam_comp : Integrable gamOf μ₁ :=
    (hmp_gam.integrable_comp continuous_id.aestronglyMeasurable).mpr
      (IsGaussian.integrable_id (μ := gaussianReal 0 1))
  have hsum_int : Integrable (fun u ↦ minNormOn S (matOf u) + (η : ℝ) * ‖euclOfMat (matOf u)‖)
      μ₁ := hF_comp.add (hnorm_mat_comp.const_mul (η : ℝ))
  have hRHS_eq : ∫ u, (minNormOn S (matOf u) + (η : ℝ) * ‖euclOfMat (matOf u)‖ + gamOf u) ∂μ₁ =
      (∫ Ω : Matrix (Fin n) (Fin l) ℝ, minNormOn S Ω ∂stdGaussianMatrix n l) +
      (η : ℝ) * ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖euclOfMat Ω‖ ∂stdGaussianMatrix n l := by
    have hnorm_eq : ∫ a, ‖euclOfMat (matOf a)‖ ∂μ₁ =
        ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖euclOfMat Ω‖ ∂stdGaussianMatrix n l :=
      integral_comp_measurePreserving hmp_mat (continuous_norm.comp htoE_cont).aestronglyMeasurable
    have hgam_eq : ∫ a, gamOf a ∂μ₁ = 0 :=
      (integral_comp_measurePreserving hmp_gam
        (continuous_id (X := ℝ)).aestronglyMeasurable).trans integral_id_gaussianReal
    rw [integral_add hsum_int hgam_comp, integral_add hF_comp (hnorm_mat_comp.const_mul (η : ℝ)),
      integral_const_mul, integral_comp_measurePreserving hmp_mat hF_cont.aestronglyMeasurable,
      hnorm_eq, hgam_eq, add_zero]
  exact (integral_mono (integrable_inf'_sup'_linear_pi_gaussianReal A)
    (hsum_int.add hgam_comp) hRHS_pt).trans_eq hRHS_eq

private lemma integral_sInf_norm_transpose_mulVec_net_bound {n l : ℕ} (hl : 1 ≤ l)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty)
    (hS_unit : ∀ w ∈ S, ‖w‖ = 1) {η : ℝ≥0} (hη0 : 0 < η) :
    (1 - (η : ℝ)) *
        (∫ h : EuclideanSpace ℝ (Fin l), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin l))) -
      (∫ g : EuclideanSpace ℝ (Fin n), sSup ((fun w ↦ ⟪g, w⟫) '' S)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (∫ Ω : Matrix (Fin n) (Fin l) ℝ, minNormOn S Ω ∂stdGaussianMatrix n l) +
      (η : ℝ) * ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖euclOfMat Ω‖ ∂stdGaussianMatrix n l := by
  classical
  have hS_ball : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hS_unit w hw]
  obtain ⟨N_S, hNS_sub, hNS_cov, _⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (r := 1) hη0.ne' hS_ball
  have ⟨w₀, hw₀⟩ := hS_ne
  obtain ⟨w₁, hw₁, _⟩ := exists_norm_sub_le_of_isCover hNS_cov hw₀
  obtain ⟨N_Y, hNY_sub, hNY_cov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin l)) hη0.ne'
  obtain ⟨y₁, hy₁, _⟩ := exists_norm_sub_le_of_isCover hNY_cov
    (by simp : EuclideanSpace.single (⟨0, hl⟩ : Fin l) (1 : ℝ) ∈ Metric.sphere 0 1)
  have : Nonempty ↥N_S := ⟨⟨w₁, hw₁⟩⟩
  have : Nonempty ↥N_Y := ⟨⟨y₁, hy₁⟩⟩
  let A : ↥N_S → ↥N_Y → ((Fin n × Fin l) ⊕ Unit) → ℝ := fun w y ↦
    Sum.elim (fun p : Fin n × Fin l ↦ w.val.ofLp p.1 * y.val.ofLp p.2) (fun _ : Unit ↦ (1 : ℝ))
  let B : ↥N_S → ↥N_Y → (Fin n ⊕ Fin l) → ℝ := fun w y ↦
    Sum.elim (fun a : Fin n ↦ w.val.ofLp a) (fun b : Fin l ↦ y.val.ofLp b)
  have hnw (w : ↥N_S) : ‖w.val‖ = 1 := hS_unit w.val (hNS_sub w.property)
  have hny (y : ↥N_Y) : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hNY_sub y.property)
  have hcovA (w₁ w₂ : ↥N_S) (y₁ y₂ : ↥N_Y) :
      ∑ a : (Fin n × Fin l) ⊕ Unit, A w₁ y₁ a * A w₂ y₂ a =
        ⟪w₁.val, w₂.val⟫ * ⟪y₁.val, y₂.val⟫ + 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [A, Sum.elim_inl, Sum.elim_inr, mul_one, Finset.univ_unique, Finset.sum_singleton]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hcovB (w₁ w₂ : ↥N_S) (y₁ y₂ : ↥N_Y) :
      ∑ b : Fin n ⊕ Fin l, B w₁ y₁ b * B w₂ y₂ b = ⟪w₁.val, w₂.val⟫ + ⟪y₁.val, y₂.val⟫ := by
    rw [Fintype.sum_sum_type]
    simp only [B, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hcmp := integral_inf'_sup'_ge_of_cov_pi_gaussianReal A B
    (fun w y ↦ by
      simp_rw [sq]; rw [hcovA, hcovB, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hnw w, hny y]; ring)
    (fun w y₁ y₂ ↦ by rw [hcovA, hcovB, real_inner_self_eq_norm_sq, hnw w]; linarith)
    (fun w₁ w₂ y₁ y₂ _ ↦ by
      rw [hcovA, hcovB]
      have hw12 : ⟪w₁.val, w₂.val⟫ ≤ 1 := by
        simpa [hnw w₁, hnw w₂] using real_inner_le_norm w₁.val w₂.val
      have hy12 : ⟪y₁.val, y₂.val⟫ ≤ 1 := by
        simpa [hny y₁, hny y₂] using real_inner_le_norm y₁.val y₂.val
      nlinarith)
  exact ((integral_sInf_norm_net_lhs_le hS_cpt hS_ne hS_unit hNS_sub hNY_cov).trans hcmp).trans
    (integral_sInf_norm_net_rhs_le hS_cpt hS_ne hS_unit hNS_cov hNY_sub)

/-- **Gordon's escape through a mesh (expectation form).** Let `S` be a compact nonempty subset of
the unit sphere in `EuclideanSpace ℝ (Fin n)` and `l ≥ 1`. Then for a standard real Gaussian
`n × l` matrix `Ω`,
`𝔼[‖h‖₂] - w(S) ≤ 𝔼[inf_{w ∈ S} ‖Ωᵀ w‖₂]`,
where `w(S) = 𝔼[sup_{w ∈ S} ⟪g, w⟫]` is the Gaussian mean width of `S`. -/
theorem integral_sInf_norm_transpose_mulVec_ge_of_compact_sphere {n l : ℕ} (hl : 1 ≤ l)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty)
    (hS_unit : ∀ w ∈ S, ‖w‖ = 1) :
    (∫ h : EuclideanSpace ℝ (Fin l), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin l))) -
      (∫ g : EuclideanSpace ℝ (Fin n), sSup ((fun w ↦ ⟪g, w⟫) '' S)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ∫ Ω : Matrix (Fin n) (Fin l) ℝ,
        sInf ((fun w : EuclideanSpace ℝ (Fin n) ↦
          ‖WithLp.toLp 2 (Ωᵀ *ᵥ w.ofLp)‖) '' S)
        ∂(stdGaussianMatrix n l) := by
  set C_Ω : ℝ := ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖euclOfMat Ω‖ ∂stdGaussianMatrix n l
  set E_h : ℝ := ∫ h : EuclideanSpace ℝ (Fin l), ‖h‖ ∂stdGaussian (EuclideanSpace ℝ (Fin l))
  have hC_Ω_nn : 0 ≤ C_Ω := integral_nonneg fun _ ↦ norm_nonneg _
  have hE_h_nn : 0 ≤ E_h := integral_nonneg fun _ ↦ norm_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ≥0 := ⟨ε / (E_h + C_Ω + 1), by positivity⟩
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hη_bound : (η : ℝ) * (E_h + C_Ω) ≤ ε := by
    change (ε / (E_h + C_Ω + 1)) * (E_h + C_Ω) ≤ ε
    rw [show ε / (E_h + C_Ω + 1) * (E_h + C_Ω) = ε * ((E_h + C_Ω) / (E_h + C_Ω + 1)) by ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  have hnet := integral_sInf_norm_transpose_mulVec_net_bound hl hS_cpt hS_ne hS_unit hη0
  change E_h - _ ≤ (∫ Ω, minNormOn S Ω ∂stdGaussianMatrix n l) + ε
  linarith

/-- **Gordon's escape through a mesh (exponential tail bound).** Let `S` be a compact nonempty
subset of the unit sphere in `EuclideanSpace ℝ (Fin n)` with Gaussian width at most `W`, and let
`l ≥ 1`. Then the probability that `ker Ωᵀ` intersects `S` under `stdGaussianMatrix n l` is at
most `exp (-(max 0 (√(l - 1 / 2) - W)) ^ 2 / 2)`. -/
theorem measureReal_exists_transpose_mulVec_eq_zero_le_of_compact_sphere {n l : ℕ} (hl : 1 ≤ l)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_cpt : IsCompact S) (hS_ne : S.Nonempty)
    (hS_unit : ∀ w ∈ S, ‖w‖ = 1) {W : ℝ}
    (hW : ∫ g : EuclideanSpace ℝ (Fin n), sSup ((fun w ↦ ⟪g, w⟫) '' S)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ W) :
    (stdGaussianMatrix n l).real
        {Ω : Matrix (Fin n) (Fin l) ℝ | ∃ w ∈ S, Ωᵀ *ᵥ w.ofLp = 0} ≤
      Real.exp (-(max 0 (Real.sqrt ((l : ℝ) - 1 / 2) - W)) ^ 2 / 2) := by
  let F_eucl : EuclideanSpace ℝ (Fin n × Fin l) → ℝ := fun x ↦ minNormOn S (matOfEucl x)
  let negF : EuclideanSpace ℝ (Fin n × Fin l) → ℝ := fun x ↦ -F_eucl x
  have hF_lip : LipschitzWith 1 F_eucl := lipschitzWith_one_minNormOn hS_cpt hS_ne hS_unit
  have hnegF_lip : LipschitzWith 1 negF :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h := hF_lip.dist_le_mul x y
      rw [Real.dist_eq] at h ⊢; change |-F_eucl x - -F_eucl y| ≤ _
      rwa [show -F_eucl x - -F_eucl y = -(F_eucl x - F_eucl y) by ring, abs_neg]
  have hmp : MeasurePreserving (euclOfMat (n := n) (l := l))
      (stdGaussianMatrix n l) (stdGaussian (EuclideanSpace ℝ (Fin n × Fin l))) :=
    measurePreserving_toEuclidean_stdGaussianMatrix n l
  have hmean_eq : ∫ y, F_eucl y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l)) =
      ∫ Ω : Matrix (Fin n) (Fin l) ℝ, minNormOn S Ω ∂stdGaussianMatrix n l := by
    rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hF_lip.continuous.aestronglyMeasurable]
    rfl
  set m : ℝ := max 0 (Real.sqrt ((l : ℝ) - 1 / 2) - W)
  have hm_nn : 0 ≤ m := le_max_left _ _
  have hF_nn (y : EuclideanSpace ℝ (Fin n × Fin l)) : 0 ≤ F_eucl y :=
    le_csInf (hS_ne.image _) (by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _)
  have hm_le : m ≤ ∫ y, F_eucl y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l)) := by
    refine max_le (integral_nonneg hF_nn) ?_; rw [hmean_eq]
    have hnorm := sqrt_sub_half_le_integral_norm_stdGaussian l hl
    have hesc : _ ≤ ∫ Ω : Matrix (Fin n) (Fin l) ℝ, minNormOn S Ω ∂stdGaussianMatrix n l :=
      integral_sInf_norm_transpose_mulVec_ge_of_compact_sphere hl hS_cpt hS_ne hS_unit
    linarith
  have hsub : {Ω : Matrix (Fin n) (Fin l) ℝ | ∃ w ∈ S, Ωᵀ *ᵥ w.ofLp = 0} ⊆
      euclOfMat ⁻¹'
        {x | m ≤ negF x - ∫ y, negF y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l))} := by
    intro Ω ⟨w, hw, hw0⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hFx0 : F_eucl (euclOfMat Ω) = 0 := by
      refine le_antisymm ?_ (hF_nn _)
      have hle : F_eucl (euclOfMat Ω) ≤ ‖WithLp.toLp 2 (Ωᵀ *ᵥ w.ofLp)‖ :=
        csInf_le (hS_cpt.image (continuous_norm_transpose_mulVec Ω)).bddBelow ⟨w, hw, rfl⟩
      rwa [hw0, WithLp.toLp_zero, norm_zero] at hle
    have hneg_int : ∫ y, negF y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l)) =
        -(∫ y, F_eucl y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l))) := integral_neg F_eucl
    change m ≤ -F_eucl (euclOfMat Ω) - ∫ y, negF y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l))
    rw [hFx0, hneg_int]; linarith
  have hms : MeasurableSet {x : EuclideanSpace ℝ (Fin n × Fin l) |
      m ≤ negF x - ∫ y, negF y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l))} :=
    measurableSet_le measurable_const (hnegF_lip.continuous.measurable.sub measurable_const)
  calc (stdGaussianMatrix n l).real _
      ≤ (stdGaussianMatrix n l).real (euclOfMat ⁻¹'
            {x | m ≤ negF x - ∫ y, negF y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l))}) :=
        measureReal_mono hsub
    _ = (stdGaussian (EuclideanSpace ℝ (Fin n × Fin l))).real
          {x | m ≤ negF x - ∫ y, negF y ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin l))} := by
        rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hms, hmp.map_eq]
    _ ≤ Real.exp (-m ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) :=
        measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hnegF_lip hm_nn
    _ = Real.exp (-m ^ 2 / 2) := by simp

end EscapeThroughAMesh

/-! ### 4. Non-vacuity and boundary witnesses -/

section Witnesses

/-- **Non-vacuity witness (strict `2 × 2` finite Gordon comparison).** Explicit `2 × 2` centered
Gaussian arrays satisfying all covariance hypotheses of
`integral_inf'_sup'_ge_of_cov_pi_gaussianReal` with exact expectations `-√(2 / π) < √(2 / π)`. -/
theorem exists_gordon_fin_two_witness :
    ∃ (A B : Fin 2 → Fin 2 → Fin 1 → ℝ),
      (∀ i j, ∑ a : Fin 1, A i j a ^ 2 = ∑ b : Fin 1, B i j b ^ 2) ∧
      (∀ i j₁ j₂, ∑ a : Fin 1, A i j₁ a * A i j₂ a ≤ ∑ b : Fin 1, B i j₁ b * B i j₂ b) ∧
      (∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
        ∑ b : Fin 1, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : Fin 1, A i₁ j₁ a * A i₂ j₂ a) ∧
      (∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : Fin 1, B i j b * h b)
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = -Real.sqrt (2 / Real.pi)) ∧
      (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : Fin 1, A i j a * g a)
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = Real.sqrt (2 / Real.pi)) ∧
      -Real.sqrt (2 / Real.pi) < Real.sqrt (2 / Real.pi) := by
  let A : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ j _ ↦ if j = 0 then 1 else -1
  let B : Fin 2 → Fin 2 → Fin 1 → ℝ := fun i _ _ ↦ if i = 0 then 1 else -1
  have hmp0 := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)
  have habs_int : ∫ x : Fin 1 → ℝ, |x 0| ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
      Real.sqrt (2 / Real.pi) := by
    simpa using (integral_comp_measurePreserving hmp0 continuous_abs.aestronglyMeasurable).trans
      (integral_abs_gaussianReal 1)
  have hB_pt (h : Fin 1 → ℝ) :
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ b : Fin 1, B i j b * h b) =
      -|h 0| := by
    have hrow (i : Fin 2) : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
        ∑ b : Fin 1, B i j b * h b) = if i = 0 then h 0 else -h 0 :=
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases i <;> simp [B])
        ((Finset.le_sup' (f := fun j : Fin 2 ↦ ∑ b : Fin 1, B i j b * h b)
          (Finset.mem_univ (0 : Fin 2))).trans_eq' (by fin_cases i <;> simp [B]))
    simp_rw [hrow]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
      fin_cases i <;> simp [neg_abs_le, neg_le_neg (le_abs_self _)])
    have h0 := Finset.inf'_le (f := fun i : Fin 2 ↦ if i = 0 then h 0 else -h 0) (Finset.mem_univ 0)
    have h1 := Finset.inf'_le (f := fun i : Fin 2 ↦ if i = 0 then h 0 else -h 0) (Finset.mem_univ 1)
    simp only [ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] at h0 h1
    rcases le_or_gt 0 (h 0) with hnn | hlt
    · rwa [abs_of_nonneg hnn]
    · rw [abs_of_neg hlt]; linarith
  have hA_pt (g : Fin 1 → ℝ) :
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 1, A i j a * g a) =
      |g 0| := by
    have hrow (i : Fin 2) : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
        ∑ a : Fin 1, A i j a * g a) = |g 0| := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
        fin_cases j <;> simp [A, le_abs_self, neg_le_abs]) ?_
      rcases le_or_gt 0 (g 0) with hnn | hlt
      · rw [abs_of_nonneg hnn]
        exact (Finset.le_sup' (f := fun j : Fin 2 ↦ ∑ a : Fin 1, A i j a * g a)
          (Finset.mem_univ 0)).trans_eq' (by simp [A])
      · rw [abs_of_neg hlt]
        exact (Finset.le_sup' (f := fun j : Fin 2 ↦ ∑ a : Fin 1, A i j a * g a)
          (Finset.mem_univ 1)).trans_eq' (by simp [A])
    simp_rw [hrow]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  refine ⟨A, B, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A, B],
    fun i j₁ j₂ ↦ by fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> norm_num [A, B],
    fun i₁ i₂ j₁ j₂ hne ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        first | contradiction | norm_num [A, B],
    by simp_rw [hB_pt, integral_neg, habs_int], by simp_rw [hA_pt, habs_int], ?_⟩
  linarith [Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)]

/-- **Non-vacuity and boundary witness (`n = 1, l = 1` escape through a mesh).** For the singleton
sphere `S = {e₀}` in `EuclideanSpace ℝ (Fin 1)`, the Gaussian width vanishes,
`√(1 - 1 / 2) = √(1 / 2) ≤ √(2 / π) = 𝔼[‖Ωᵀ e₀‖₂]`, and `P(Ωᵀ e₀ = 0) = 0 ≤ exp (-1 / 4)`. -/
theorem gordon_escape_singleton_sphere_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {e₀}
    IsCompact S ∧ S.Nonempty ∧ (∀ w ∈ S, ‖w‖ = 1) ∧
      (∫ g : EuclideanSpace ℝ (Fin 1), sSup ((fun w ↦ ⟪g, w⟫) '' S)
          ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 0) ∧
      (∫ Ω : Matrix (Fin 1) (Fin 1) ℝ,
          sInf ((fun w : EuclideanSpace ℝ (Fin 1) ↦
            ‖WithLp.toLp 2 (Ωᵀ *ᵥ w.ofLp)‖) '' S)
          ∂(stdGaussianMatrix 1 1) = Real.sqrt (2 / Real.pi)) ∧
      Real.sqrt ((1 : ℝ) - 1 / 2) ≤ Real.sqrt (2 / Real.pi) ∧
      (stdGaussianMatrix 1 1).real
          {Ω : Matrix (Fin 1) (Fin 1) ℝ | ∃ w ∈ S, Ωᵀ *ᵥ w.ofLp = 0} = 0 ∧
      (0 : ℝ) ≤ Real.exp (-(max 0 (Real.sqrt ((1 : ℝ) - 1 / 2) - 0)) ^ 2 / 2) := by
  intro e₀ S
  have hmap00 : (stdGaussianMatrix 1 1).map (fun Ω : Matrix (Fin 1) (Fin 1) ℝ ↦ Ω 0 0) =
      gaussianReal 0 1 := by
    simpa [stdGaussianMatrix_def] using map_apply_matrixNormalMeasure
      (0 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one 0 0
  have hnorm_pt (Ω : Matrix (Fin 1) (Fin 1) ℝ) :
      sInf ((fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖WithLp.toLp 2 (Ωᵀ *ᵥ w.ofLp)‖) '' S) =
        |Ω 0 0| := by
    simp only [S, Set.image_singleton, csInf_singleton, EuclideanSpace.norm_eq,
      Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    simp [Matrix.mulVec, dotProduct, e₀]
  refine ⟨isCompact_singleton, Set.singleton_nonempty e₀,
    fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; simp [e₀], ?_, ?_, ?_, ?_, (Real.exp_pos _).le⟩
  · have hpt (g : EuclideanSpace ℝ (Fin 1)) : sSup ((fun w ↦ ⟪g, w⟫) '' S) = innerSL ℝ e₀ g := by
      simp [S, Set.image_singleton, real_inner_comm]
    simp_rw [hpt]; exact integral_strongDual_stdGaussian (innerSL ℝ e₀)
  · simp_rw [hnorm_pt]
    rw [← integral_map (Matrix.measurable_apply (i := 0) (j := 0)).aemeasurable (by fun_prop),
      hmap00]
    simpa using integral_abs_gaussianReal 1
  · refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  · have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hset : {Ω : Matrix (Fin 1) (Fin 1) ℝ | ∃ w ∈ S, Ωᵀ *ᵥ w.ofLp = 0} =
        (fun Ω : Matrix (Fin 1) (Fin 1) ℝ ↦ Ω 0 0) ⁻¹' {0} := by
      ext Ω; simp [S, e₀, funext_iff, Matrix.mulVec, dotProduct]
    rw [hset, Measure.real,
      ← Measure.map_apply (Matrix.measurable_apply (i := 0) (j := 0)) (measurableSet_singleton 0),
      hmap00, measure_singleton, ENNReal.toReal_zero]

end Witnesses

end ProbabilityTheory
