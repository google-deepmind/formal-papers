/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.PeetreMaximal

import Mathlib.MeasureTheory.Group.Prod
import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.VandermondeKernel
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Continuous Grand Maximal Function Bound via Radial Poisson Maximal Function

Completes the Fefferman–Stein maximal inequality on `ℝ^n` (`0 < p ≤ 1`): bounds the continuous
grand maximal function `grandMaximalENorm N F` pointwise by the tangential Peetre maximal
function `peetreMaximalENorm λ F` via dyadic telescoping with the Vandermonde Poisson kernel
combination `Ψ` and `Φ = Ψ_{1/2} - Ψ_1`, and combines this with
`PaperLib.lintegral_peetreMaximalENorm_rpow_le` to yield
`PaperLib.exists_lintegral_grandMaximalENorm_rpow_le`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Filter

namespace PaperLib

/-! ### 3. Tangential Peetre to Grand Maximal Function Bound -/

section PeetreToGrandMaximal

/-- `L¹`-normalized dilation `K_s(x) = s^{-n} K(s^{-1} x)`. -/
private noncomputable def dilateKernel {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  s ^ (-(n : ℝ)) * K (s⁻¹ • x)

/-- Convolution `(K * H)(x) = ∫ y, K(y) H(x - y) dy` of a real kernel with a complex function. -/
private noncomputable def convReal {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin n), (K y : ℂ) * H (x - y)

/-- Real convolution `(K₁ * K₂)(z) = ∫ y, K₁(y) K₂(z - y) dy`. -/
private noncomputable def realConv {n : ℕ} (K₁ K₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), K₁ y * K₂ (z - y)

private lemma integrable_dilateKernel {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : Integrable K) {s : ℝ} (hs : 0 < s) : Integrable (dilateKernel K s) :=
  (hK.comp_smul (inv_ne_zero hs.ne')).const_mul _

private lemma dilateKernel_one {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    dilateKernel K 1 = K := by
  funext x
  simp [dilateKernel]

private lemma dilateKernel_vandermondePhi_eq (n L : ℕ) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) :
    dilateKernel (vandermondePhi n L) s x =
      dilateKernel (vandermondePsi n L) (s / 2) x - dilateKernel (vandermondePsi n L) s x := by
  simp only [dilateKernel, vandermondePhi_eq_dilate_sub]
  have h1 : s ^ (-(n : ℝ)) * (2 : ℝ) ^ (n : ℝ) = (s / 2) ^ (-(n : ℝ)) := by
    rw [Real.div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have h2 : (2 : ℝ) • (s⁻¹ • x) = (s / 2)⁻¹ • x := by
    rw [smul_smul, inv_div, div_eq_mul_inv]
  rw [mul_sub, ← mul_assoc, h1, h2]

private lemma dilateKernel_contPoissonKernel (n : ℕ) {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) :
    dilateKernel (contPoissonKernel n a) s x = contPoissonKernel n (s * a) x := by
  simp only [dilateKernel, contPoissonKernel_eq_rpow_one_add _ ha,
    contPoissonKernel_eq_rpow_one_add _ (mul_pos hs ha)]
  have hsmul : a⁻¹ • s⁻¹ • x = (s * a)⁻¹ • x := by
    rw [smul_smul, mul_inv_rev]
  rw [hsmul, Real.mul_rpow hs.le ha.le]; ring

private lemma norm_le_one_of_isGrandMaxTestFunc {n N : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsGrandMaxTestFunc n N φ)
    (x : EuclideanSpace ℝ (Fin n)) : |φ x| ≤ 1 := by
  have h0 := (isGrandMaxTestFunc_iff.mp hφ).2.2 0 (Nat.zero_le N) x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0

private lemma integrable_of_isGrandMaxTestFunc {n N : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsGrandMaxTestFunc n N φ) :
    Integrable φ := by
  have hφ' := isGrandMaxTestFunc_iff.mp hφ
  have hcont : Continuous φ := hφ'.1.continuous
  have heq : Set.indicator (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) φ = φ := by
    funext x
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      have hgt : 1 ≤ ‖x‖ := by
        simp only [mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
      exact (hφ'.2.1 x hgt).symm
  have h1 : Integrable (Set.indicator (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) φ) :=
    (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).integrable_indicator
      measurableSet_closedBall
  rwa [heq] at h1

private lemma integrable_convReal_integrand {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hK : Integrable K)
    (hH_cont : Continuous H) (hH_bdd : ∀ y, ‖H y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (K y : ℂ) * H (x - y)) := by
  refine (hK.norm.mul_const (max M 0)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK.aestronglyMeasurable).mul
      (hH_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((hH_bdd _).trans (le_max_left M 0)) (norm_nonneg _)

private lemma norm_convReal_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hK : Integrable K)
    (hH_bdd : ∀ y, ‖H y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖convReal K H x‖ ≤ M * ∫ y, |K y| := by
  calc
    ‖convReal K H x‖ ≤ ∫ y, ‖(K y : ℂ) * H (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, |K y| * M := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hK.abs.mul_const M) (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hH_bdd _) (abs_nonneg _)
    _ = M * ∫ y, |K y| := by rw [integral_mul_const, mul_comm]

private lemma continuous_convReal {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hK : Integrable K)
    (hH_cont : Continuous H) (hH_bdd : ∀ y, ‖H y‖ ≤ M) :
    Continuous (convReal K H) := by
  refine continuous_of_dominated (bound := fun y ↦ |K y| * max M 0) ?_ ?_
    (hK.abs.mul_const (max M 0)) ?_
  · intro x
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hK.aestronglyMeasurable).mul
      (hH_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hH_bdd _).trans (le_max_left M 0)) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    exact continuous_const.mul (hH_cont.comp (continuous_id.sub continuous_const))

private lemma convReal_add {n : ℕ} {K₁ K₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hK₁ : Integrable K₁) (hK₂ : Integrable K₂)
    (hH_cont : Continuous H) (hH_bdd : ∀ y, ‖H y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    convReal (fun y ↦ K₁ y + K₂ y) H x = convReal K₁ H x + convReal K₂ H x := by
  simp only [convReal, Complex.ofReal_add, add_mul]
  exact integral_add (integrable_convReal_integrand hK₁ hH_cont hH_bdd x)
    (integrable_convReal_integrand hK₂ hH_cont hH_bdd x)

private lemma convReal_sub {n : ℕ} {K₁ K₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hK₁ : Integrable K₁) (hK₂ : Integrable K₂)
    (hH_cont : Continuous H) (hH_bdd : ∀ y, ‖H y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    convReal (fun y ↦ K₁ y - K₂ y) H x = convReal K₁ H x - convReal K₂ H x := by
  simp only [convReal, Complex.ofReal_sub, sub_mul]
  exact integral_sub (integrable_convReal_integrand hK₁ hH_cont hH_bdd x)
    (integrable_convReal_integrand hK₂ hH_cont hH_bdd x)

private lemma convReal_comm {n : ℕ} {K₁ K₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hK₁ : Integrable K₁) (hK₂ : Integrable K₂)
    (hH_cont : Continuous H) (hH_bdd : ∀ y, ‖H y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    convReal K₁ (convReal K₂ H) x = convReal K₂ (convReal K₁ H) x := by
  simp only [convReal]
  have h1 : ∀ y, (K₁ y : ℂ) * ∫ z, (K₂ z : ℂ) * H (x - y - z) =
      ∫ z, (K₁ y : ℂ) * ((K₂ z : ℂ) * H (x - y - z)) := fun y ↦ (integral_const_mul _ _).symm
  have h2 : ∀ z, (K₂ z : ℂ) * ∫ y, (K₁ y : ℂ) * H (x - z - y) =
      ∫ y, (K₁ y : ℂ) * ((K₂ z : ℂ) * H (x - y - z)) := fun z ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show x - z - y = x - y - z by abel]; ring
  simp_rw [h1, h2]
  refine integral_integral_swap ?_
  refine ((hK₁.norm.mul_prod hK₂.norm).mul_const (max M 0)).mono' ?_
    (Filter.Eventually.of_forall fun p ↦ ?_)
  · have hH_m : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ H (x - p.1 - p.2))
        (volume.prod volume) := by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          H (x - p.1 - p.2)) := by fun_prop
      exact hc.aestronglyMeasurable
    exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      hK₁.aestronglyMeasurable).comp_fst).mul
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable
        hK₂.aestronglyMeasurable).comp_snd).mul hH_m)
  · dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    have hb : ‖H (x - p.1 - p.2)‖ ≤ max M 0 := (hH_bdd _).trans (le_max_left M 0)
    calc
      ‖K₁ p.1‖ * (‖K₂ p.2‖ * ‖H (x - p.1 - p.2)‖)
        = (‖K₁ p.1‖ * ‖K₂ p.2‖) * ‖H (x - p.1 - p.2)‖ := by ring
      _ ≤ (‖K₁ p.1‖ * ‖K₂ p.2‖) * max M 0 :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma convReal_assoc {n : ℕ} {K₁ K₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hK₁ : Integrable K₁) (hK₂ : Integrable K₂)
    (hH_cont : Continuous H) (hH_bdd : ∀ y, ‖H y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    convReal K₁ (convReal K₂ H) x = convReal (realConv K₁ K₂) H x := by
  simp only [convReal, realConv]
  have hshift : ∀ y : EuclideanSpace ℝ (Fin n),
      (K₁ y : ℂ) * ∫ z, (K₂ z : ℂ) * H (x - y - z) =
        ∫ w, ((K₁ y * K₂ (w - y) : ℝ) : ℂ) * H (x - w) := fun y ↦ by
    rw [← integral_const_mul]
    have htr := integral_sub_right_eq_self (μ := volume)
      (fun w : EuclideanSpace ℝ (Fin n) ↦ (K₁ y : ℂ) * ((K₂ w : ℂ) * H (x - y - w))) y
    rw [← htr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [show x - y - (w - y) = x - w by abel, Complex.ofReal_mul]; ring
  simp_rw [hshift]
  have hprod : Integrable (Function.uncurry fun y w : EuclideanSpace ℝ (Fin n) ↦
      ((K₁ y * K₂ (w - y) : ℝ) : ℂ) * H (x - w)) (volume.prod volume) := by
    have hmp := measurePreserving_prod_sub
      (volume : Measure (EuclideanSpace ℝ (Fin n))) volume
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (‖K₁ p.1‖ * ‖K₂ (p.2 - p.1)‖) * max M 0) (volume.prod volume) := by
      have h1 : Integrable ((fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖K₁ q.1‖ * ‖K₂ q.2‖) ∘ fun p ↦ (p.1, p.2 - p.1)) (volume.prod volume) :=
        hmp.integrable_comp_of_integrable (hK₁.norm.mul_prod hK₂.norm)
      exact h1.mul_const (max M 0)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun y w : EuclideanSpace ℝ (Fin n) ↦
        ((K₁ y * K₂ (w - y) : ℝ) : ℂ) * H (x - w)) (volume.prod volume) := by
      have hK₂_sub : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) ↦ K₂ (p.2 - p.1)) (volume.prod volume) :=
        hK₂.aestronglyMeasurable.comp_snd.comp_measurePreserving hmp
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hK₁.aestronglyMeasurable.comp_fst.mul hK₂_sub)).mul
        (hH_cont.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    change ‖((K₁ p.1 * K₂ (p.2 - p.1) : ℝ) : ℂ) * H (x - p.2)‖ ≤
      ‖K₁ p.1‖ * ‖K₂ (p.2 - p.1)‖ * max M 0
    rw [norm_mul, Complex.norm_real, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hH_bdd _).trans (le_max_left M 0))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [integral_mul_const,
    show (∫ a : EuclideanSpace ℝ (Fin n), ((K₁ a * K₂ (w - a) : ℝ) : ℂ)) =
      ((∫ a : EuclideanSpace ℝ (Fin n), K₁ a * K₂ (w - a) : ℝ) : ℂ) from integral_ofReal]

private lemma convReal_dilateKernel_vandermondePsi (n L : ℕ) {F : EuclideanSpace ℝ (Fin n) → ℂ}
    {B : ℝ} (hF_cont : Continuous F) (hF_bdd : ∀ y, ‖F y‖ ≤ B) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin n)) :
    convReal (dilateKernel (vandermondePsi n L) s) F x =
      ∑ j : Fin (2 * L + 2),
        (vandermondeCoeffs L j : ℂ) * contPoissonExt F (s * vandermondeNodes L j) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (dilateKernel (vandermondePsi n L) s y : ℂ) * F (x - y)) =
      fun y ↦ ∑ j : Fin (2 * L + 2),
        (vandermondeCoeffs L j : ℂ) *
          ((contPoissonKernel n (s * vandermondeNodes L j) y : ℂ) * F (x - y)) := by
    funext y
    simp only [dilateKernel, vandermondePsi_def, Finset.mul_sum, Complex.ofReal_sum,
      Finset.sum_mul, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd := dilateKernel_contPoissonKernel n hs (vandermondeNodes_pos L j) y
    simp only [dilateKernel] at hd
    rw [← hd, Complex.ofReal_mul]; ring
  rw [convReal, heq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, contPoissonExt_def]
    congr 1
    exact (integral_sub_left_eq_self (μ := volume)
      (fun y ↦ (contPoissonKernel n (s * vandermondeNodes L j) y : ℂ) * F (x - y)) x).symm.trans
      (by simp only [sub_sub_cancel])
  · intro j _
    exact (integrable_convReal_integrand
      (integrable_contPoissonKernel n (mul_pos hs (vandermondeNodes_pos L j)))
      hF_cont hF_bdd x).const_mul _

private lemma euclid_eq_sum_single {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u = ∑ j : Fin n, u.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext l
  simp [EuclideanSpace.single, Pi.single_apply]

/-- Every continuous multilinear form of degree `k ≤ 2L + 1` integrates to `0` against `Φ`. -/
private lemma integral_multilinear_mul_vandermondePhi_eq_zero (n L : ℕ) {k : ℕ}
    (hk : k ≤ 2 * L + 1)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n), A (fun _ ↦ u) * vandermondePhi n L u = 0 := by
  have hexp : ∀ u : EuclideanSpace ℝ (Fin n),
      A (fun _ ↦ u) * vandermondePhi n L u =
        ∑ ι : Fin k → Fin n,
          A (fun i ↦ EuclideanSpace.single (ι i) (1 : ℝ)) *
            ((∏ i : Fin k, u.ofLp (ι i)) * vandermondePhi n L u) := fun u ↦ by
    have hA : A (fun _ ↦ u) =
        ∑ ι : Fin k → Fin n,
          (∏ i : Fin k, u.ofLp (ι i)) * A (fun i ↦ EuclideanSpace.single (ι i) (1 : ℝ)) := by
      change A.toMultilinearMap (fun _ : Fin k ↦ u) = _
      conv_lhs => rw [show (fun _ : Fin k ↦ u) =
        (fun _ : Fin k ↦ ∑ j : Fin n, u.ofLp j • EuclideanSpace.single j (1 : ℝ)) from
          funext fun _ ↦ euclid_eq_sum_single u]
      rw [A.toMultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [A.toMultilinearMap.map_smul_univ]; rfl
    rw [hA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ι _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun ι _ ↦ ?_
    rw [integral_const_mul, integral_monomial_mul_vandermondePhi_eq_zero n L hk ι, mul_zero]
  · intro ι _
    have hcont_p : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin k, u.ofLp (ι i)) :=
      by fun_prop
    refine ((integrable_norm_pow_mul_vandermondePhi n L k (by omega)).mono'
      (hcont_p.aestronglyMeasurable.mul (integrable_vandermondePhi n L).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)).const_mul _
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hprod_le : ∀ s : Finset (Fin k), ∏ i ∈ s, |u.ofLp (ι i)| ≤ ∏ _i ∈ s, ‖u‖ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (by simpa using PiLp.norm_apply_le u (ι a)) ih
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg u)
    calc
      |∏ i : Fin k, u.ofLp (ι i)| = ∏ i : Fin k, |u.ofLp (ι i)| := Finset.abs_prod _ _
      _ ≤ ∏ _i : Fin k, ‖u‖ := hprod_le Finset.univ
      _ = ‖u‖ ^ k := by simp

/-- Rapid decay + cancellation bound on `(φ * Φ_s)(z)` for `φ ∈ 𝓕_N`, `2L + 2 ≤ N`, `s ∈ (0, 1]`. -/
private lemma exists_abs_realConv_vandermondePhi_le (n L N : ℕ) (hN : 2 * L + 2 ≤ N) :
    ∃ C > (0 : ℝ), ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsGrandMaxTestFunc n N φ →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ z : EuclideanSpace ℝ (Fin n),
        |realConv φ (dilateKernel (vandermondePhi n L) s) z| ≤
          C * s ^ (2 * L + 2) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by
  obtain ⟨CΦ, hCΦ_pos, hΦ_dec⟩ := exists_abs_vandermondePhi_le n L
  set I_mom : ℝ := ∫ u : EuclideanSpace ℝ (Fin n), ‖u‖ ^ (2 * L + 2) * |vandermondePhi n L u|
  have hI_nonneg : 0 ≤ I_mom := integral_nonneg fun _ ↦ by positivity
  set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV₁_nonneg : 0 ≤ V₁ := measureReal_nonneg
  set C₁ : ℝ := I_mom * (3 : ℝ) ^ (n + 2 * L + 2)
  set C₂ : ℝ := V₁ * CΦ * (3 : ℝ) ^ (n + 2 * L + 3)
  refine ⟨max C₁ C₂ + 1, by positivity, fun φ hφ s hs z ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have hs_le1 : s ≤ 1 := hs.2
  by_cases hz : ‖z‖ ≤ 2
  · -- Near region `‖z‖ ≤ 2`: Taylor expansion of `φ(z - s • u)` around `z` of order `2L + 1`.
    have hch : realConv φ (dilateKernel (vandermondePhi n L) s) z =
        ∫ u : EuclideanSpace ℝ (Fin n), φ (z - s • u) * vandermondePhi n L u := by
      rw [realConv, ← integral_sub_left_eq_self (μ := volume)
        (fun y ↦ φ y * dilateKernel (vandermondePhi n L) s (z - y)) z]
      simp only [sub_sub_cancel, dilateKernel]
      have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
        (fun u : EuclideanSpace ℝ (Fin n) ↦ φ (z - s • u) * vandermondePhi n L u)
        (R := s) hs_pos.le
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
          φ (z - y) * (s ^ (-(n : ℝ)) * vandermondePhi n L (s⁻¹ • y))) =
          fun y ↦ s ^ (-(n : ℝ)) * (φ (z - s • (s⁻¹ • y)) * vandermondePhi n L (s⁻¹ • y)) := by
        funext y
        rw [smul_inv_smul₀ hs_pos.ne']; ring
      rw [heq, integral_const_mul, hsc, smul_eq_mul, finrank_euclideanSpace_fin]
      rw [← mul_assoc, ← Real.rpow_natCast s n, ← Real.rpow_add hs_pos, neg_add_cancel,
        Real.rpow_zero, one_mul]
    rw [hch]
    set P : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
      ∑ k ∈ Finset.range (2 * L + 2),
        ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k φ z (fun _ ↦ -(s • u)))
    have hP_exp : (fun u ↦ P u * vandermondePhi n L u) = fun u ↦
        ∑ k ∈ Finset.range (2 * L + 2),
          ((k.factorial : ℝ)⁻¹ * (-s) ^ k) *
            (iteratedFDeriv ℝ k φ z (fun _ ↦ u) * vandermondePhi n L u) := by
      funext u
      simp only [P, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsm : (fun _ : Fin k ↦ -(s • u)) = fun _ : Fin k ↦ (-s) • u := by
        funext _; rw [neg_smul]
      rw [hsm, (iteratedFDeriv ℝ k φ z).map_smul_univ, smul_eq_mul, smul_eq_mul,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hP_term_int : ∀ k ∈ Finset.range (2 * L + 2),
        Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
          ((k.factorial : ℝ)⁻¹ * (-s) ^ k) *
            (iteratedFDeriv ℝ k φ z (fun _ ↦ u) * vandermondePhi n L u)) := fun k hk ↦ by
      have hcm : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
          iteratedFDeriv ℝ k φ z (fun _ ↦ u)) :=
        (iteratedFDeriv ℝ k φ z).cont.comp (continuous_pi fun _ ↦ continuous_id)
      refine ((integrable_norm_pow_mul_vandermondePhi n L k (by grind)).const_mul
        ‖iteratedFDeriv ℝ k φ z‖ |>.mono'
        (hcm.aestronglyMeasurable.mul (integrable_vandermondePhi n L).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ ?_)).const_mul _
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simpa [Real.norm_eq_abs, Finset.prod_const] using
        (iteratedFDeriv ℝ k φ z).le_opNorm (fun _ : Fin k ↦ u)
    have hP_int_zero : ∫ u : EuclideanSpace ℝ (Fin n), P u * vandermondePhi n L u = 0 := by
      rw [hP_exp, integral_finsetSum _ hP_term_int]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [integral_const_mul,
        integral_multilinear_mul_vandermondePhi_eq_zero n L (by grind) (iteratedFDeriv ℝ k φ z),
        mul_zero]
    have hφ' := isGrandMaxTestFunc_iff.mp hφ
    have hφ_int : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        φ (z - s • u) * vandermondePhi n L u) := by
      have hφ_cont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ φ (z - s • u)) := by
        have := hφ'.1.continuous; fun_prop
      refine (integrable_vandermondePhi n L).abs.mono'
        (hφ_cont.aestronglyMeasurable.mul (integrable_vandermondePhi n L).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (norm_le_one_of_isGrandMaxTestFunc hφ _)
        (abs_nonneg _)).trans (by rw [one_mul])
    have hP_int : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        P u * vandermondePhi n L u) := by
      rw [hP_exp]
      exact integrable_finsetSum _ hP_term_int
    have hsub : ∫ u, φ (z - s • u) * vandermondePhi n L u =
        ∫ u, (φ (z - s • u) - P u) * vandermondePhi n L u := by
      simp_rw [sub_mul]
      rw [integral_sub hφ_int hP_int, hP_int_zero, sub_zero]
    rw [hsub]
    have hrem_le : ∀ u : EuclideanSpace ℝ (Fin n),
        |φ (z - s • u) - P u| ≤ s ^ (2 * L + 2) * ‖u‖ ^ (2 * L + 2) := fun u ↦ by
      have hcd : ContDiff ℝ (2 * L + 2 : ℕ) φ :=
        hφ'.1.of_le (by exact_mod_cast hN)
      have hT := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le
        (f := φ) (x := z) (y := -(s • u)) (n := 2 * L + 1) (M := 1)
        (fun t _ ↦ hcd.contDiffAt)
        (fun t _ ↦ hφ'.2.2 (2 * L + 2) hN _)
      rw [show z + -(s • u) = z - s • u by abel, Real.norm_eq_abs] at hT
      refine hT.trans ?_
      rw [one_mul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow]
      exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _))
    have hbound : |∫ u, (φ (z - s • u) - P u) * vandermondePhi n L u| ≤
        s ^ (2 * L + 2) * I_mom := by
      calc
        |∫ u, (φ (z - s • u) - P u) * vandermondePhi n L u|
          ≤ ∫ u, |(φ (z - s • u) - P u) * vandermondePhi n L u| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun u ↦ (φ (z - s • u) - P u) * vandermondePhi n L u)
        _ ≤ ∫ u, s ^ (2 * L + 2) * (‖u‖ ^ (2 * L + 2) * |vandermondePhi n L u|) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                ((integrable_norm_pow_mul_vandermondePhi n L (2 * L + 2) le_rfl).const_mul _)
                (Filter.Eventually.of_forall fun u ↦ ?_)
              dsimp only; rw [abs_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hrem_le u) (abs_nonneg _)
        _ = s ^ (2 * L + 2) * I_mom := integral_const_mul _ _
    have hz3 : (1 : ℝ) ≤ (3 : ℝ) ^ (n + 2 * L + 2) *
        (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by
      have h13 : 1 + ‖z‖ ≤ 3 := by linarith
      have h1 : (3 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) ≤
          (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg z]) h13
          (neg_nonpos.mpr (by positivity))
      calc
        (1 : ℝ) = (3 : ℝ) ^ ((n : ℝ) + 2 * (L : ℝ) + 2) *
            (3 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        _ = (3 : ℝ) ^ (n + 2 * L + 2) * (3 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by
          congr 1; rw [← Real.rpow_natCast]; push_cast; rfl
        _ ≤ (3 : ℝ) ^ (n + 2 * L + 2) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    calc
      |∫ u, (φ (z - s • u) - P u) * vandermondePhi n L u|
        ≤ s ^ (2 * L + 2) * I_mom := hbound
      _ = s ^ (2 * L + 2) * I_mom * 1 := (mul_one _).symm
      _ ≤ s ^ (2 * L + 2) * I_mom *
            ((3 : ℝ) ^ (n + 2 * L + 2) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hz3 (by positivity)
      _ = C₁ * s ^ (2 * L + 2) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by
          simp only [C₁]; ring
      _ ≤ (max C₁ C₂ + 1) * s ^ (2 * L + 2) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by
          gcongr; exact (le_max_left C₁ C₂).trans (by linarith)
  · -- Far region `2 < ‖z‖`: support `‖w‖ < 1` forces `‖z - w‖ > (1 + ‖z‖) / 3`.
    push Not at hz
    have hpt : ∀ w : EuclideanSpace ℝ (Fin n),
        |φ w * dilateKernel (vandermondePhi n L) s (z - w)| ≤
          Set.indicator (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
            (fun _ ↦ CΦ * (3 : ℝ) ^ (n + 2 * L + 3) * s ^ (2 * L + 2) *
              (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2))) w := fun w ↦ by
      by_cases hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
      · simp only [Set.indicator_of_mem hw, abs_mul, dilateKernel]
        have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
        have hzw : (1 + ‖z‖) / (3 * s) ≤ 1 + ‖s⁻¹ • (z - w)‖ := by
          have htri : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
          have hgt : (1 + ‖z‖) / 3 ≤ ‖z - w‖ := by linarith
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
          have hdiv : (1 + ‖z‖) / (3 * s) ≤ s⁻¹ * ‖z - w‖ := by
            rw [div_mul_eq_div_div, div_eq_inv_mul (a := (1 + ‖z‖) / 3)]
            exact mul_le_mul_of_nonneg_left hgt (inv_pos.mpr hs_pos).le
          linarith
        have hdec : |vandermondePhi n L (s⁻¹ • (z - w))| ≤
            CΦ * ((1 + ‖z‖) / (3 * s)) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
          (hΦ_dec _).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hzw (neg_nonpos.mpr (by positivity)))
            hCΦ_pos.le)
        have hpow_eq : s ^ (-(n : ℝ)) *
            ((1 + ‖z‖) / (3 * s)) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) =
            (3 : ℝ) ^ (n + 2 * L + 3) * s ^ (2 * L + 3) *
              (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          have h1 : ((1 + ‖z‖) / (3 * s)) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) =
              (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) *
                ((3 : ℝ) ^ ((n : ℝ) + 2 * (L : ℝ) + 3) * s ^ ((n : ℝ) + 2 * (L : ℝ) + 3)) := by
            rw [Real.div_rpow (by positivity) (by positivity),
              Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3 * s), div_inv_eq_mul,
              Real.mul_rpow (by norm_num) hs_pos.le]
          rw [h1, show (3 : ℝ) ^ ((n : ℝ) + 2 * (L : ℝ) + 3) = (3 : ℝ) ^ (n + 2 * L + 3) by
            rw [← Real.rpow_natCast]; push_cast; rfl]
          have hs_comb : s ^ (-(n : ℝ)) * s ^ ((n : ℝ) + 2 * (L : ℝ) + 3) = s ^ (2 * L + 3) := by
            rw [← Real.rpow_add hs_pos, show -(n : ℝ) + ((n : ℝ) + 2 * (L : ℝ) + 3) =
              ((2 * L + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          calc
            s ^ (-(n : ℝ)) * ((1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) *
                ((3 : ℝ) ^ (n + 2 * L + 3) * s ^ ((n : ℝ) + 2 * (L : ℝ) + 3)))
              = (3 : ℝ) ^ (n + 2 * L + 3) * (s ^ (-(n : ℝ)) * s ^ ((n : ℝ) + 2 * (L : ℝ) + 3)) *
                  (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by ring
            _ = _ := by rw [hs_comb]
        have hs_drop : s ^ (2 * L + 3) ≤ s ^ (2 * L + 2) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hs_le1
        have hz_drop : (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) ≤
            (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)
        calc
          |φ w| * (|s ^ (-(n : ℝ))| * |vandermondePhi n L (s⁻¹ • (z - w))|)
            ≤ 1 * (s ^ (-(n : ℝ)) * |vandermondePhi n L (s⁻¹ • (z - w))|) := by
                rw [abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
                exact mul_le_mul_of_nonneg_right (norm_le_one_of_isGrandMaxTestFunc hφ w)
                  (by positivity)
          _ ≤ CΦ * (s ^ (-(n : ℝ)) *
                ((1 + ‖z‖) / (3 * s)) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) := by
                rw [one_mul]; linarith [mul_le_mul_of_nonneg_left hdec
                  (Real.rpow_pos_of_pos hs_pos (-(n : ℝ))).le]
          _ = CΦ * (3 : ℝ) ^ (n + 2 * L + 3) * s ^ (2 * L + 3) *
                (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by rw [hpow_eq]; ring
          _ ≤ CΦ * (3 : ℝ) ^ (n + 2 * L + 3) * s ^ (2 * L + 2) *
                (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by gcongr
      · simp only [Set.indicator_of_notMem hw]
        have hge : 1 ≤ ‖w‖ := by
          simp only [mem_ball, dist_zero_right, not_lt] at hw; exact hw
        simp [(isGrandMaxTestFunc_iff.mp hφ).2.1 w hge]
    have hball_int : Integrable (Set.indicator (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun _ ↦ CΦ * (3 : ℝ) ^ (n + 2 * L + 3) * s ^ (2 * L + 2) *
          (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)))) :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    calc
      |realConv φ (dilateKernel (vandermondePhi n L) s) z|
        ≤ ∫ w, |φ w * dilateKernel (vandermondePhi n L) s (z - w)| := by
            simpa [Real.norm_eq_abs, realConv] using norm_integral_le_integral_norm
              (fun w ↦ φ w * dilateKernel (vandermondePhi n L) s (z - w))
      _ ≤ ∫ w, Set.indicator (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
            (fun _ ↦ CΦ * (3 : ℝ) ^ (n + 2 * L + 3) * s ^ (2 * L + 2) *
              (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2))) w :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hball_int (Filter.Eventually.of_forall hpt)
      _ = V₁ * (CΦ * (3 : ℝ) ^ (n + 2 * L + 3) * s ^ (2 * L + 2) *
            (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2))) := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      _ = C₂ * s ^ (2 * L + 2) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by
          simp only [C₂]; ring
      _ ≤ (max C₁ C₂ + 1) * s ^ (2 * L + 2) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) := by
          gcongr; exact (le_max_right C₁ C₂).trans (by linarith)

/-- Rapid decay of `φ * Ψ` for `φ ∈ 𝓕_N`. -/
private lemma exists_abs_realConv_vandermondePsi_le (n L N : ℕ) :
    ∃ C > (0 : ℝ), ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsGrandMaxTestFunc n N φ →
      ∀ z : EuclideanSpace ℝ (Fin n),
        |realConv φ (vandermondePsi n L) z| ≤
          C * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
  obtain ⟨CΨ, hCΨ_pos, hΨ_dec⟩ := exists_abs_vandermondePsi_le n L
  set I_Psi : ℝ := ∫ u : EuclideanSpace ℝ (Fin n), |vandermondePsi n L u|
  have hI_nonneg : 0 ≤ I_Psi := integral_nonneg fun _ ↦ abs_nonneg _
  set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV₁_nonneg : 0 ≤ V₁ := measureReal_nonneg
  set C₁ : ℝ := I_Psi * (3 : ℝ) ^ (n + 2 * L + 3)
  set C₂ : ℝ := V₁ * CΨ * (3 : ℝ) ^ (n + 2 * L + 3)
  refine ⟨max C₁ C₂ + 1, by positivity, fun φ hφ z ↦ ?_⟩
  by_cases hz : ‖z‖ ≤ 2
  · have hbound : |realConv φ (vandermondePsi n L) z| ≤ I_Psi := by
      calc
        |realConv φ (vandermondePsi n L) z|
          ≤ ∫ w, |φ w * vandermondePsi n L (z - w)| := by
              simpa [Real.norm_eq_abs, realConv] using
                norm_integral_le_integral_norm (fun w ↦ φ w * vandermondePsi n L (z - w))
        _ ≤ ∫ w, |vandermondePsi n L (z - w)| := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                ((integrable_vandermondePsi n L).abs.comp_sub_left z)
                (Filter.Eventually.of_forall fun w ↦ ?_)
              dsimp only; rw [abs_mul]
              exact (mul_le_mul_of_nonneg_right (norm_le_one_of_isGrandMaxTestFunc hφ w)
                (abs_nonneg _)).trans (by rw [one_mul])
        _ = I_Psi := integral_sub_left_eq_self (μ := volume) (fun u ↦ |vandermondePsi n L u|) z
    have hz3 : (1 : ℝ) ≤ (3 : ℝ) ^ (n + 2 * L + 3) *
        (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
      have h1 : (3 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) ≤
          (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg z]) (by linarith)
          (neg_nonpos.mpr (by positivity))
      calc
        (1 : ℝ) = (3 : ℝ) ^ ((n : ℝ) + 2 * (L : ℝ) + 3) *
            (3 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        _ = (3 : ℝ) ^ (n + 2 * L + 3) * (3 : ℝ) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          congr 1; rw [← Real.rpow_natCast]; push_cast; rfl
        _ ≤ (3 : ℝ) ^ (n + 2 * L + 3) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    calc
      |realConv φ (vandermondePsi n L) z| ≤ I_Psi * 1 := by linarith
      _ ≤ I_Psi * ((3 : ℝ) ^ (n + 2 * L + 3) *
            (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left hz3 hI_nonneg
      _ = C₁ * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by simp only [C₁]; ring
      _ ≤ (max C₁ C₂ + 1) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          gcongr; exact (le_max_left C₁ C₂).trans (by linarith)
  · push Not at hz
    have hpt : ∀ w : EuclideanSpace ℝ (Fin n),
        |φ w * vandermondePsi n L (z - w)| ≤
          Set.indicator (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
            (fun _ ↦ CΨ * (3 : ℝ) ^ (n + 2 * L + 3) *
              (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) w := fun w ↦ by
      by_cases hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
      · simp only [Set.indicator_of_mem hw, abs_mul]
        have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
        have hzw : (1 + ‖z‖) / 3 ≤ 1 + ‖z - w‖ := by
          have := norm_sub_norm_le z w; linarith
        have hdec : |vandermondePsi n L (z - w)| ≤
            CΨ * ((1 + ‖z‖) / 3) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) :=
          (hΨ_dec _).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hzw (neg_nonpos.mpr (by positivity)))
            hCΨ_pos.le)
        have hpow : ((1 + ‖z‖) / 3) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) =
            (3 : ℝ) ^ (n + 2 * L + 3) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          rw [Real.div_rpow (by linarith [norm_nonneg z]) (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
            div_inv_eq_mul, mul_comm, show (3 : ℝ) ^ ((n : ℝ) + 2 * (L : ℝ) + 3) =
              (3 : ℝ) ^ (n + 2 * L + 3) by rw [← Real.rpow_natCast]; push_cast; rfl]
        calc
          |φ w| * |vandermondePsi n L (z - w)| ≤ 1 * |vandermondePsi n L (z - w)| :=
            mul_le_mul_of_nonneg_right (norm_le_one_of_isGrandMaxTestFunc hφ w) (abs_nonneg _)
          _ ≤ CΨ * ((1 + ‖z‖) / 3) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by rw [one_mul]; exact hdec
          _ = CΨ * (3 : ℝ) ^ (n + 2 * L + 3) *
                (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by rw [hpow]; ring
      · simp only [Set.indicator_of_notMem hw]
        have hge : 1 ≤ ‖w‖ := by
          simp only [mem_ball, dist_zero_right, not_lt] at hw; exact hw
        simp [(isGrandMaxTestFunc_iff.mp hφ).2.1 w hge]
    have hball_int : Integrable (Set.indicator (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun _ ↦ CΨ * (3 : ℝ) ^ (n + 2 * L + 3) *
          (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)))) :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    calc
      |realConv φ (vandermondePsi n L) z|
        ≤ ∫ w, |φ w * vandermondePsi n L (z - w)| := by
            simpa [Real.norm_eq_abs, realConv] using
              norm_integral_le_integral_norm (fun w ↦ φ w * vandermondePsi n L (z - w))
      _ ≤ ∫ w, Set.indicator (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
            (fun _ ↦ CΨ * (3 : ℝ) ^ (n + 2 * L + 3) *
              (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) w :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hball_int (Filter.Eventually.of_forall hpt)
      _ = C₂ * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
          simp only [C₂]; ring
      _ ≤ (max C₁ C₂ + 1) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) := by
          gcongr; exact (le_max_right C₁ C₂).trans (by linarith)

/-- Pointwise Peetre bound on `(Ψ_s * F)(x - z)` for `s ∈ (0, 1]`. -/
private lemma norm_convReal_dilateKernel_vandermondePsi_le (n L : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {F : EuclideanSpace ℝ (Fin n) → ℂ} {B : ℝ} (hF_cont : Continuous F) (hF_bdd : ∀ y, ‖F y‖ ≤ B)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (x z : EuclideanSpace ℝ (Fin n)) :
    ‖convReal (dilateKernel (vandermondePsi n L) s) F (x - z)‖ ≤
      (∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j|) * s ^ (-lam) * (1 + ‖z‖) ^ lam *
        (peetreMaximalENorm lam F x).toReal := by
  rw [convReal_dilateKernel_vandermondePsi n L hF_cont hF_bdd hs.1 (x - z)]
  have hterm : ∀ j : Fin (2 * L + 2),
      ‖contPoissonExt F (s * vandermondeNodes L j) (x - z)‖ ≤
        s ^ (-lam) * (1 + ‖z‖) ^ lam * (peetreMaximalENorm lam F x).toReal := fun j ↦ by
    have ha := vandermondeNodes_mem_Icc L j
    have ha_pos : 0 < vandermondeNodes L j := vandermondeNodes_pos L j
    have hsa_pos : 0 < s * vandermondeNodes L j := mul_pos hs.1 ha_pos
    have hpe := norm_contPoissonExt_le_peetre hlam.le hF_bdd x (x - z) hsa_pos
    rw [sub_sub_cancel] at hpe
    refine hpe.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    have harg : 1 + ‖z‖ / (s * vandermondeNodes L j) ≤ (1 + ‖z‖) / s := by
      have h1 : ‖z‖ / (s * vandermondeNodes L j) ≤ ‖z‖ / s :=
        div_le_div_of_nonneg_left (norm_nonneg z) hs.1 (le_mul_of_one_le_right hs.1.le ha.1)
      have h2 : (1 : ℝ) ≤ 1 / s := (one_le_div hs.1).mpr hs.2
      rw [add_div]; linarith
    calc
      (1 + ‖z‖ / (s * vandermondeNodes L j)) ^ lam ≤ ((1 + ‖z‖) / s) ^ lam :=
        Real.rpow_le_rpow (by positivity) harg hlam.le
      _ = s ^ (-lam) * (1 + ‖z‖) ^ lam := by
        rw [Real.div_rpow (by positivity) hs.1.le, Real.rpow_neg hs.1.le, div_eq_inv_mul]
  calc
    ‖∑ j : Fin (2 * L + 2),
        (vandermondeCoeffs L j : ℂ) * contPoissonExt F (s * vandermondeNodes L j) (x - z)‖
      ≤ ∑ j : Fin (2 * L + 2),
          ‖(vandermondeCoeffs L j : ℂ) * contPoissonExt F (s * vandermondeNodes L j) (x - z)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin (2 * L + 2),
          |vandermondeCoeffs L j| *
            (s ^ (-lam) * (1 + ‖z‖) ^ lam * (peetreMaximalENorm lam F x).toReal) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hterm j) (abs_nonneg _)
    _ = (∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j|) * s ^ (-lam) * (1 + ‖z‖) ^ lam *
          (peetreMaximalENorm lam F x).toReal := by
        rw [← Finset.sum_mul]; ring

/-- Approximate identity: `(Ψ_{2^{-K}} * (Ψ_{2^{-K}} * G))(x) → G(x)` as `K → ∞`. -/
private lemma tendsto_iter_convReal_vandermondePsi (n L : ℕ) {G : EuclideanSpace ℝ (Fin n) → ℂ}
    {M : ℝ} (hG_cont : Continuous G) (hG_bdd : ∀ y, ‖G y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun K : ℕ ↦
      convReal (dilateKernel (vandermondePsi n L) ((2⁻¹ : ℝ) ^ K))
        (convReal (dilateKernel (vandermondePsi n L) ((2⁻¹ : ℝ) ^ K)) G) x)
      atTop (𝓝 (G x)) := by
  set s : ℕ → ℝ := fun K ↦ (2⁻¹ : ℝ) ^ K
  have hs_pos : ∀ K, 0 < s K := fun K ↦ by positivity
  have hs_tend : Tendsto s atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hG_bdd' : ∀ y, ‖G y‖ ≤ max M 0 := fun y ↦ (hG_bdd y).trans (le_max_left M 0)
  have hch_one : ∀ (K : ℕ) (H : EuclideanSpace ℝ (Fin n) → ℂ) (y : EuclideanSpace ℝ (Fin n)),
      convReal (dilateKernel (vandermondePsi n L) (s K)) H y =
        ∫ u : EuclideanSpace ℝ (Fin n), (vandermondePsi n L u : ℂ) * H (y - s K • u) := by
    intro K H y
    simp only [convReal, dilateKernel, Complex.ofReal_mul]
    have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun u : EuclideanSpace ℝ (Fin n) ↦ (vandermondePsi n L u : ℂ) * H (y - s K • u))
      (R := s K) (hs_pos K).le
    have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦
        ((s K ^ (-(n : ℝ)) : ℝ) : ℂ) * (vandermondePsi n L ((s K)⁻¹ • w) : ℂ) * H (y - w)) =
        fun w ↦ ((s K ^ (-(n : ℝ)) : ℝ) : ℂ) *
          ((vandermondePsi n L ((s K)⁻¹ • w) : ℂ) * H (y - s K • ((s K)⁻¹ • w))) := by
      funext w; rw [smul_inv_smul₀ (hs_pos K).ne']; ring
    rw [heq, integral_const_mul, hsc, Complex.real_smul, finrank_euclideanSpace_fin,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast (s K) n,
      ← Real.rpow_add (hs_pos K), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hrew : (fun K : ℕ ↦
      convReal (dilateKernel (vandermondePsi n L) (s K))
        (convReal (dilateKernel (vandermondePsi n L) (s K)) G) x) =
      fun K ↦ ∫ u : EuclideanSpace ℝ (Fin n),
        (vandermondePsi n L u : ℂ) *
          ∫ v : EuclideanSpace ℝ (Fin n),
            (vandermondePsi n L v : ℂ) * G (x - s K • u - s K • v) := by
    funext K
    rw [hch_one K]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [hch_one K]
  rw [hrew]
  have hPsi_cont := continuous_vandermondePsi n L
  have hlim_eq : G x = ∫ u : EuclideanSpace ℝ (Fin n), (vandermondePsi n L u : ℂ) * G x := by
    rw [integral_mul_const,
      show (∫ a : EuclideanSpace ℝ (Fin n), (vandermondePsi n L a : ℂ)) =
        ((∫ a : EuclideanSpace ℝ (Fin n), vandermondePsi n L a : ℝ) : ℂ) from integral_ofReal,
      integral_vandermondePsi, Complex.ofReal_one, one_mul]
  rw [hlim_eq]
  refine tendsto_integral_of_dominated_convergence
    (bound := fun u ↦ |vandermondePsi n L u| * (max M 0 * ∫ v, |vandermondePsi n L v|))
    ?_ ((integrable_vandermondePsi n L).abs.mul_const _) ?_ ?_
  · intro K
    have hcont_inner : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
        ∫ v : EuclideanSpace ℝ (Fin n),
          (vandermondePsi n L v : ℂ) * G (x - s K • u - s K • v)) := by
      refine continuous_of_dominated (bound := fun v ↦ |vandermondePsi n L v| * max M 0) ?_ ?_
        ((integrable_vandermondePsi n L).abs.mul_const _) ?_
      · intro u
        have hc : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
            (vandermondePsi n L v : ℂ) * G (x - s K • u - s K • v)) := by fun_prop
        exact hc.aestronglyMeasurable
      · intro u
        refine Filter.Eventually.of_forall fun v ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hG_bdd' _) (abs_nonneg _)
      · refine Filter.Eventually.of_forall fun v ↦ ?_
        fun_prop
    exact (Complex.continuous_ofReal.comp hPsi_cont).aestronglyMeasurable.mul
      hcont_inner.aestronglyMeasurable
  · intro K
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      ‖∫ v, (vandermondePsi n L v : ℂ) * G (x - s K • u - s K • v)‖
        ≤ ∫ v, ‖(vandermondePsi n L v : ℂ) * G (x - s K • u - s K • v)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v, |vandermondePsi n L v| * max M 0 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_vandermondePsi n L).abs.mul_const _)
            (Filter.Eventually.of_forall fun v ↦ ?_)
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hG_bdd' _) (abs_nonneg _)
      _ = max M 0 * ∫ v, |vandermondePsi n L v| := by rw [integral_mul_const, mul_comm]
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    refine Tendsto.const_mul (vandermondePsi n L u : ℂ) ?_
    rw [hlim_eq]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun v ↦ |vandermondePsi n L v| * max M 0) ?_
      ((integrable_vandermondePsi n L).abs.mul_const _) ?_ ?_
    · intro K
      have hc : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
          (vandermondePsi n L v : ℂ) * G (x - s K • u - s K • v)) := by fun_prop
      exact hc.aestronglyMeasurable
    · intro K
      refine Filter.Eventually.of_forall fun v ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hG_bdd' _) (abs_nonneg _)
    · refine Filter.Eventually.of_forall fun v ↦ ?_
      refine Tendsto.const_mul (vandermondePsi n L v : ℂ) ?_
      have harg : Tendsto (fun K ↦ x - s K • u - s K • v) atTop (𝓝 x) := by
        have h1 : Tendsto (fun K ↦ s K • u) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
          simpa using hs_tend.smul_const u
        have h2 : Tendsto (fun K ↦ s K • v) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
          simpa using hs_tend.smul_const v
        simpa using (tendsto_const_nhds.sub h1).sub h2
      exact (hG_cont.tendsto x).comp harg

/-- Pointwise Peetre-to-grand-maximal bound at scale `t = 1`. -/
private lemma exists_convReal_le_peetre (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (hN : 2 * (Nat.ceil (lam / 2) + 1) + 2 ≤ N) :
    ∃ C > (0 : ℝ), ∀ (F : EuclideanSpace ℝ (Fin n) → ℂ) (B : ℝ),
      Continuous F → (∀ y, ‖F y‖ ≤ B) →
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), IsGrandMaxTestFunc n N φ →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖convReal φ F x‖ₑ ≤ ENNReal.ofReal C * peetreMaximalENorm lam F x := by
  set L : ℕ := Nat.ceil (lam / 2) + 1
  have h2L : lam + 2 ≤ 2 * (L : ℝ) + 2 := by
    have hceil : lam / 2 ≤ (Nat.ceil (lam / 2) : ℝ) := Nat.le_ceil (lam / 2)
    have hL : (L : ℝ) = (Nat.ceil (lam / 2) : ℝ) + 1 := by simp [L]
    linarith
  have hδ : 0 < (2 * (L : ℝ) + 2) - lam := by linarith
  obtain ⟨CφΦ, hCφΦ_pos, hφΦ_dec⟩ := exists_abs_realConv_vandermondePhi_le n L N hN
  obtain ⟨CφΨ, hCφΨ_pos, hφΨ_dec⟩ := exists_abs_realConv_vandermondePsi_le n L N
  set C_c : ℝ := ∑ j : Fin (2 * L + 2), |vandermondeCoeffs L j|
  have hCc_nonneg : 0 ≤ C_c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set I_dec : ℝ := ∫ z : EuclideanSpace ℝ (Fin n),
    (1 + ‖z‖) ^ (-((n : ℝ) + ((2 * (L : ℝ) + 2) - lam)))
  have hI_dec_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖z‖) ^ (-((n : ℝ) + ((2 * (L : ℝ) + 2) - lam)))) :=
    integrable_one_add_norm_rpow_neg (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (by rw [finrank_euclideanSpace_fin]; linarith)
  have hI_dec_nonneg : 0 ≤ I_dec := integral_nonneg fun _ ↦ by positivity
  set q : ℝ := (2⁻¹ : ℝ) ^ ((2 * (L : ℝ) + 2) - lam)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  set C₀ : ℝ := CφΨ * C_c * I_dec
  set C₁ : ℝ := CφΦ * C_c * ((2 : ℝ) ^ lam + 1) * I_dec
  set C_tot : ℝ := C₀ + C₁ / (1 - q) + 1
  have hCtot_pos : 0 < C_tot := by
    have h1 : 0 ≤ C₀ := by positivity
    have h2 : 0 ≤ C₁ / (1 - q) := div_nonneg (by positivity) (by linarith)
    linarith
  refine ⟨C_tot, hCtot_pos, fun F B hF_cont hF_bdd φ hφ x ↦ ?_⟩
  by_cases hU : peetreMaximalENorm lam F x = ⊤
  · rw [hU, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCtot_pos).ne']; exact le_top
  set U : ℝ := (peetreMaximalENorm lam F x).toReal
  have hU_nonneg : 0 ≤ U := ENNReal.toReal_nonneg
  have hφ_int : Integrable φ := integrable_of_isGrandMaxTestFunc hφ
  set G : EuclideanSpace ℝ (Fin n) → ℂ := convReal φ F
  have hB' : 0 ≤ max B 0 := le_max_right B 0
  have hF_bdd' : ∀ y, ‖F y‖ ≤ max B 0 := fun y ↦ (hF_bdd y).trans (le_max_left B 0)
  have hG_cont : Continuous G := continuous_convReal hφ_int hF_cont hF_bdd'
  have hG_bdd : ∀ y, ‖G y‖ ≤ max B 0 * ∫ u, |φ u| := fun y ↦ norm_convReal_le hφ_int hF_bdd' y
  set s : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by positivity
  have hs_le1 : ∀ k, s k ≤ 1 := fun k ↦ pow_le_one₀ (by norm_num) (by norm_num)
  set Ψk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ dilateKernel (vandermondePsi n L) (s k)
  have hΨk_int : ∀ k, Integrable (Ψk k) := fun k ↦
    integrable_dilateKernel (integrable_vandermondePsi n L) (hs_pos k)
  set T : ℕ → ℂ := fun k ↦ convReal (Ψk k) (convReal (Ψk k) G) x
  -- Bound on `T 0`.
  have hT0_eq : T 0 = convReal (realConv φ (vandermondePsi n L))
      (convReal (vandermondePsi n L) F) x := by
    have hΨ0 : Ψk 0 = vandermondePsi n L := by simp [Ψk, s, dilateKernel_one]
    have hstep1 : convReal (vandermondePsi n L) (convReal φ F) =
        convReal φ (convReal (vandermondePsi n L) F) :=
      funext fun y ↦ convReal_comm (integrable_vandermondePsi n L) hφ_int hF_cont hF_bdd' y
    have hH0_cont : Continuous (convReal (vandermondePsi n L) F) :=
      continuous_convReal (integrable_vandermondePsi n L) hF_cont hF_bdd'
    have hH0_bdd : ∀ y, ‖convReal (vandermondePsi n L) F y‖ ≤
        max B 0 * ∫ u, |vandermondePsi n L u| := fun y ↦
      norm_convReal_le (integrable_vandermondePsi n L) hF_bdd' y
    simp only [T, hΨ0, G]
    rw [hstep1, convReal_comm (integrable_vandermondePsi n L) hφ_int hH0_cont hH0_bdd x,
      convReal_assoc hφ_int (integrable_vandermondePsi n L) hH0_cont hH0_bdd x]
  have hT0_le : ‖T 0‖ ≤ C₀ * U := by
    rw [hT0_eq]
    calc
      ‖convReal (realConv φ (vandermondePsi n L)) (convReal (vandermondePsi n L) F) x‖
        ≤ ∫ z, ‖(realConv φ (vandermondePsi n L) z : ℂ) *
            convReal (vandermondePsi n L) F (x - z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, (CφΨ * C_c * U) * (1 + ‖z‖) ^ (-((n : ℝ) + ((2 * (L : ℝ) + 2) - lam))) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hI_dec_int.const_mul _) (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hφΨ_dec φ hφ z
          have h2 := norm_convReal_dilateKernel_vandermondePsi_le n L hlam hF_cont hF_bdd'
            (s := 1) ⟨by norm_num, le_rfl⟩ x z
          rw [dilateKernel_one, Real.one_rpow, mul_one] at h2
          have hpow : (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) * (1 + ‖z‖) ^ lam ≤
              (1 + ‖z‖) ^ (-((n : ℝ) + ((2 * (L : ℝ) + 2) - lam))) := by
            rw [← Real.rpow_add (by linarith [norm_nonneg z])]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)
          calc
            |realConv φ (vandermondePsi n L) z| * ‖convReal (vandermondePsi n L) F (x - z)‖
              ≤ (CφΨ * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3))) *
                  (C_c * (1 + ‖z‖) ^ lam * U) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = (CφΨ * C_c * U) *
                  ((1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 3)) * (1 + ‖z‖) ^ lam) := by ring
            _ ≤ (CφΨ * C_c * U) * (1 + ‖z‖) ^ (-((n : ℝ) + ((2 * (L : ℝ) + 2) - lam))) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C₀ * U := by rw [integral_const_mul]; simp only [C₀]; ring
  -- Bound on `T (k + 1) - T k`.
  have hTdiff_le : ∀ k : ℕ, ‖T (k + 1) - T k‖ ≤ C₁ * q ^ k * U := fun k ↦ by
    have hsk1 : s (k + 1) = s k / 2 := by simp only [s, pow_succ]; ring
    have hΦ_eq : dilateKernel (vandermondePhi n L) (s k) =
        fun y ↦ Ψk (k + 1) y - Ψk k y := by
      funext y; simp only [Ψk, hsk1]; exact dilateKernel_vandermondePhi_eq n L (hs_pos k) y
    have hH_cont : Continuous (convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) F) :=
      continuous_convReal ((hΨk_int (k + 1)).add (hΨk_int k)) hF_cont hF_bdd'
    have hH_bdd : ∀ y, ‖convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) F y‖ ≤
        max B 0 * ∫ u, |Ψk (k + 1) u + Ψk k u| := fun y ↦
      norm_convReal_le ((hΨk_int (k + 1)).add (hΨk_int k)) hF_bdd' y
    have hdiff_eq : T (k + 1) - T k =
        convReal (realConv φ (dilateKernel (vandermondePhi n L) (s k)))
          (convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) F) x := by
      have h1 : T (k + 1) - T k =
          convReal (fun y ↦ Ψk (k + 1) y - Ψk k y)
            (convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) G) x := by
        have hΨG_cont : ∀ j, Continuous (convReal (Ψk j) G) := fun j ↦
          continuous_convReal (hΨk_int j) hG_cont hG_bdd
        have hΨG_bdd : ∀ j y, ‖convReal (Ψk j) G y‖ ≤
            (max B 0 * ∫ u, |φ u|) * ∫ u, |Ψk j u| := fun j y ↦
          norm_convReal_le (hΨk_int j) hG_bdd y
        have hadd_fn : convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) G =
            fun y ↦ convReal (Ψk (k + 1)) G y + convReal (Ψk k) G y :=
          funext fun y ↦ convReal_add (hΨk_int (k + 1)) (hΨk_int k) hG_cont hG_bdd y
        have hsum_int : Integrable (fun y ↦ Ψk (k + 1) y + Ψk k y) :=
          (hΨk_int (k + 1)).add (hΨk_int k)
        rw [convReal_sub (hΨk_int (k + 1)) (hΨk_int k)
          (continuous_convReal hsum_int hG_cont hG_bdd)
          (fun y ↦ norm_convReal_le hsum_int hG_bdd y) x]
        have hlin : ∀ j, convReal (Ψk j) (convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) G) x =
            convReal (Ψk j) (convReal (Ψk (k + 1)) G) x +
              convReal (Ψk j) (convReal (Ψk k) G) x := fun j ↦ by
          rw [hadd_fn]
          simp only [convReal, mul_add]
          exact integral_add (integrable_convReal_integrand (hΨk_int j) (hΨG_cont (k + 1))
            (hΨG_bdd (k + 1)) x)
            (integrable_convReal_integrand (hΨk_int j) (hΨG_cont k) (hΨG_bdd k) x)
        rw [hlin (k + 1), hlin k,
          convReal_comm (hΨk_int (k + 1)) (hΨk_int k) hG_cont hG_bdd x]
        simp only [T]; ring
      rw [h1, ← hΦ_eq]
      have hcommG : convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) G =
          convReal φ (convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) F) :=
        funext fun y ↦ convReal_comm ((hΨk_int (k + 1)).add (hΨk_int k)) hφ_int hF_cont hF_bdd' y
      rw [hcommG, convReal_comm (integrable_dilateKernel (integrable_vandermondePhi n L) (hs_pos k))
        hφ_int hH_cont hH_bdd x,
        convReal_assoc hφ_int (integrable_dilateKernel (integrable_vandermondePhi n L) (hs_pos k))
        hH_cont hH_bdd x]
    rw [hdiff_eq]
    calc
      ‖convReal (realConv φ (dilateKernel (vandermondePhi n L) (s k)))
          (convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) F) x‖
        ≤ ∫ z, ‖(realConv φ (dilateKernel (vandermondePhi n L) (s k)) z : ℂ) *
            convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) F (x - z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, (CφΦ * C_c * ((2 : ℝ) ^ lam + 1) * q ^ k * U) *
            (1 + ‖z‖) ^ (-((n : ℝ) + ((2 * (L : ℝ) + 2) - lam))) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hI_dec_int.const_mul _) (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hφΦ_dec φ hφ (s k) ⟨hs_pos k, hs_le1 k⟩ z
          have h2 : ‖convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) F (x - z)‖ ≤
              C_c * ((2 : ℝ) ^ lam + 1) * (s k) ^ (-lam) * (1 + ‖z‖) ^ lam * U := by
            rw [convReal_add (hΨk_int (k + 1)) (hΨk_int k) hF_cont hF_bdd' (x - z)]
            have ha := norm_convReal_dilateKernel_vandermondePsi_le n L hlam hF_cont hF_bdd'
              ⟨hs_pos (k + 1), hs_le1 (k + 1)⟩ x z
            have hb := norm_convReal_dilateKernel_vandermondePsi_le n L hlam hF_cont hF_bdd'
              ⟨hs_pos k, hs_le1 k⟩ x z
            have hsk_pow : (s (k + 1)) ^ (-lam) = (2 : ℝ) ^ lam * (s k) ^ (-lam) := by
              rw [hsk1, Real.div_rpow (hs_pos k).le (by norm_num),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
            rw [hsk_pow] at ha
            calc
              ‖convReal (Ψk (k + 1)) F (x - z) + convReal (Ψk k) F (x - z)‖
                ≤ ‖convReal (Ψk (k + 1)) F (x - z)‖ + ‖convReal (Ψk k) F (x - z)‖ :=
                  norm_add_le _ _
              _ ≤ C_c * ((2 : ℝ) ^ lam * (s k) ^ (-lam)) * (1 + ‖z‖) ^ lam * U +
                    C_c * (s k) ^ (-lam) * (1 + ‖z‖) ^ lam * U := add_le_add ha hb
              _ = C_c * ((2 : ℝ) ^ lam + 1) * (s k) ^ (-lam) * (1 + ‖z‖) ^ lam * U := by ring
          have hpow_z : (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) * (1 + ‖z‖) ^ lam =
              (1 + ‖z‖) ^ (-((n : ℝ) + ((2 * (L : ℝ) + 2) - lam))) := by
            rw [← Real.rpow_add (by linarith [norm_nonneg z])]; congr 1; ring
          have hpow_s : (s k) ^ (2 * L + 2) * (s k) ^ (-lam) = q ^ k := by
            rw [← Real.rpow_natCast (s k), ← Real.rpow_add (hs_pos k),
              show ((2 * L + 2 : ℕ) : ℝ) + -lam = (2 * (L : ℝ) + 2) - lam by push_cast; ring,
              show s k = (2⁻¹ : ℝ) ^ (k : ℝ) by simp [s],
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              Real.rpow_natCast]
          calc
            |realConv φ (dilateKernel (vandermondePhi n L) (s k)) z| *
                ‖convReal (fun y ↦ Ψk (k + 1) y + Ψk k y) F (x - z)‖
              ≤ (CφΦ * (s k) ^ (2 * L + 2) * (1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2))) *
                  (C_c * ((2 : ℝ) ^ lam + 1) * (s k) ^ (-lam) * (1 + ‖z‖) ^ lam * U) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = (CφΦ * C_c * ((2 : ℝ) ^ lam + 1) * U) *
                  ((s k) ^ (2 * L + 2) * (s k) ^ (-lam)) *
                  ((1 + ‖z‖) ^ (-((n : ℝ) + 2 * (L : ℝ) + 2)) * (1 + ‖z‖) ^ lam) := by ring
            _ = (CφΦ * C_c * ((2 : ℝ) ^ lam + 1) * q ^ k * U) *
                  (1 + ‖z‖) ^ (-((n : ℝ) + ((2 * (L : ℝ) + 2) - lam))) := by
                rw [hpow_s, hpow_z]; ring
      _ = C₁ * q ^ k * U := by rw [integral_const_mul]; simp only [C₁]; ring
  -- Telescoping bound for all `K : ℕ`.
  have hTK_le : ∀ K : ℕ, ‖T K‖ ≤ C_tot * U := fun K ↦ by
    have htele : T K = T 0 + ∑ k ∈ Finset.range K, (T (k + 1) - T k) := by
      rw [Finset.sum_range_sub T K]; ring
    rw [htele]
    have hgeom : ∑ k ∈ Finset.range K, q ^ k ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le K]) (by linarith)
    calc
      ‖T 0 + ∑ k ∈ Finset.range K, (T (k + 1) - T k)‖
        ≤ ‖T 0‖ + ‖∑ k ∈ Finset.range K, (T (k + 1) - T k)‖ := norm_add_le _ _
      _ ≤ ‖T 0‖ + ∑ k ∈ Finset.range K, ‖T (k + 1) - T k‖ :=
          add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ C₀ * U + ∑ k ∈ Finset.range K, (C₁ * q ^ k * U) :=
          add_le_add hT0_le (Finset.sum_le_sum fun k _ ↦ hTdiff_le k)
      _ = C₀ * U + (C₁ * U) * ∑ k ∈ Finset.range K, q ^ k := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ C₀ * U + (C₁ * U) * (1 / (1 - q)) := by
          gcongr
      _ = (C₀ + C₁ / (1 - q)) * U := by ring
      _ ≤ C_tot * U := by
          have : C₀ + C₁ / (1 - q) ≤ C_tot := by simp only [C_tot]; linarith
          exact mul_le_mul_of_nonneg_right this hU_nonneg
  have htend : Tendsto (fun K ↦ ‖T K‖) atTop (𝓝 ‖G x‖) :=
    (tendsto_iter_convReal_vandermondePsi n L hG_cont hG_bdd x).norm
  have hGx_le : ‖G x‖ ≤ C_tot * U := le_of_tendsto htend (Filter.Eventually.of_forall hTK_le)
  calc
    ‖convReal φ F x‖ₑ = ENNReal.ofReal ‖G x‖ := (ofReal_norm (G x)).symm
    _ ≤ ENNReal.ofReal (C_tot * U) := ENNReal.ofReal_le_ofReal hGx_le
    _ = ENNReal.ofReal C_tot * peetreMaximalENorm lam F x := by
        rw [ENNReal.ofReal_mul hCtot_pos.le, ENNReal.ofReal_toReal hU]

/-- Scaling invariance of the Peetre maximal function under `F_t(z) = F(t • z)`. -/
private lemma peetreMaximalENorm_comp_smul_le {n : ℕ} (lam : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℂ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    peetreMaximalENorm lam (fun z ↦ F (t • z)) (t⁻¹ • x) ≤ peetreMaximalENorm lam F x := by
  rw [peetreMaximalENorm_def, peetreMaximalENorm_def]
  refine iSup_le fun s ↦ iSup_le fun y ↦ ?_
  have hts : 0 < t * s.val := mul_pos ht s.property
  have hP : contPoissonExt (fun z ↦ F (t • z)) s.val y = contPoissonExt F (t * s.val) (t • y) := by
    rw [contPoissonExt_def, contPoissonExt_def]
    have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (contPoissonKernel n s.val (y - z) : ℂ) * F (t • z)) (R := t) ht.le
    have hmul : ∫ w : EuclideanSpace ℝ (Fin n),
        (contPoissonKernel n (t * s.val) (t • y - w) : ℂ) * F w =
        ((t ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ w : EuclideanSpace ℝ (Fin n),
          (contPoissonKernel n s.val (y - t⁻¹ • w) : ℂ) * F (t • (t⁻¹ • w)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only; rw [smul_inv_smul₀ ht.ne', ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      have hd := dilateKernel_contPoissonKernel n ht s.property (t • y - w)
      rw [← hd, dilateKernel, smul_sub, inv_smul_smul₀ ht.ne']
    rw [hmul, hsc, Complex.real_smul, finrank_euclideanSpace_fin, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.rpow_natCast t n, ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hdist : ‖t⁻¹ • x - y‖ / s.val = ‖x - t • y‖ / (t * s.val) := by
    have hsub : t⁻¹ • x - y = t⁻¹ • (x - t • y) := by
      rw [smul_sub, inv_smul_smul₀ ht.ne']
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div, div_div]
  rw [hP, hdist]
  exact le_iSup_of_le ⟨t * s.val, hts⟩ (le_iSup_of_le (t • y) le_rfl)

/-- Pointwise Peetre-to-grand-maximal bound at all scales `t > 0`. -/
private lemma exists_grandMaximalENorm_le_peetre (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (hN : 2 * (Nat.ceil (lam / 2) + 1) + 2 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : EuclideanSpace ℝ (Fin n) → ℂ) (B : ℝ),
      Continuous F → (∀ y, ‖F y‖ ≤ B) → ∀ x : EuclideanSpace ℝ (Fin n),
        grandMaximalENorm N F x ≤ C * peetreMaximalENorm lam F x := by
  obtain ⟨C, hC_pos, hconv⟩ := exists_convReal_le_peetre n hlam N hN
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun F B hF_cont hF_bdd x ↦ ?_⟩
  rw [grandMaximalENorm_def]
  refine iSup_le fun φ ↦ iSup_le fun t ↦ ?_
  have ht : 0 < t.val := t.property
  have hscale : (∫ y : EuclideanSpace ℝ (Fin n),
      ((t.val ^ (-(n : ℝ)) * φ.val (t.val⁻¹ • (x - y)) : ℝ) : ℂ) * F y) =
      convReal φ.val (fun z ↦ F (t.val • z)) (t.val⁻¹ • x) := by
    rw [convReal]
    have h1 := integral_sub_left_eq_self (μ := volume)
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        ((t.val ^ (-(n : ℝ)) * φ.val (t.val⁻¹ • u) : ℝ) : ℂ) * F (x - u)) x
    simp only [sub_sub_cancel] at h1
    rw [h1]
    have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        (φ.val u : ℂ) * F (t.val • (t.val⁻¹ • x - u))) (R := t.val) ht.le
    have heq : (fun u : EuclideanSpace ℝ (Fin n) ↦
        ((t.val ^ (-(n : ℝ)) * φ.val (t.val⁻¹ • u) : ℝ) : ℂ) * F (x - u)) =
        fun u ↦ ((t.val ^ (-(n : ℝ)) : ℝ) : ℂ) *
          ((φ.val (t.val⁻¹ • u) : ℂ) * F (t.val • (t.val⁻¹ • x - t.val⁻¹ • u))) := by
      funext u
      rw [smul_sub, smul_inv_smul₀ ht.ne', smul_inv_smul₀ ht.ne', Complex.ofReal_mul]; ring
    rw [heq, integral_const_mul, hsc, Complex.real_smul, finrank_euclideanSpace_fin,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_natCast t.val n, ← Real.rpow_add ht,
      neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  rw [hscale]
  have hFt_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ F (t.val • z)) := by fun_prop
  have hFt_bdd : ∀ z, ‖F (t.val • z)‖ ≤ B := fun z ↦ hF_bdd _
  calc
    ‖convReal φ.val (fun z ↦ F (t.val • z)) (t.val⁻¹ • x)‖ₑ
      ≤ ENNReal.ofReal C * peetreMaximalENorm lam (fun z ↦ F (t.val • z)) (t.val⁻¹ • x) :=
        hconv _ B hFt_cont hFt_bdd φ.val φ.property (t.val⁻¹ • x)
    _ ≤ ENNReal.ofReal C * peetreMaximalENorm lam F x := by
        gcongr; exact peetreMaximalENorm_comp_smul_le lam F ht x

end PeetreToGrandMaximal

public section

/-- **Fefferman–Stein continuous grand maximal inequality**: for `0 < p ≤ 1` and sufficiently
large smoothness order `N ≥ 2 * (⌈(n / p + 1) / 2⌉ + 1) + 2`, there exists a finite constant
`C(n, p, N) < ∞` such that for every continuous bounded function `F : ℝ^n → ℂ`,
```
  ∫⁻ x, (grandMaximalENorm N F x) ^ p ≤ C * ∫⁻ x, (contPoissonMaximalENorm F x) ^ p.
``` -/
theorem exists_lintegral_grandMaximalENorm_rpow_le (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (N : ℕ) (hN : 2 * (Nat.ceil (((n : ℝ) / p + 1) / 2) + 1) + 2 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : EuclideanSpace ℝ (Fin n) → ℂ) (B : ℝ),
      Continuous F → (∀ y, ‖F y‖ ≤ B) →
      ∫⁻ x, grandMaximalENorm N F x ^ p ≤
        C * ∫⁻ x, contPoissonMaximalENorm F x ^ p := by
  set lam : ℝ := (n : ℝ) / p + 1
  have hlam : 0 < lam := by positivity
  obtain ⟨C₁, hC₁_fin, hpt⟩ := exists_grandMaximalENorm_le_peetre n hlam N hN
  obtain ⟨C₂, hC₂_fin, hint⟩ := lintegral_peetreMaximalENorm_rpow_le n hp₀ hp₁
  refine ⟨C₁ ^ p * C₂,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp₀.le hC₁_fin) hC₂_fin,
    fun F B hF_cont hF_bdd ↦ ?_⟩
  calc
    ∫⁻ x, grandMaximalENorm N F x ^ p
      ≤ ∫⁻ x, (C₁ * peetreMaximalENorm lam F x) ^ p :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt F B hF_cont hF_bdd x) hp₀.le
    _ = ∫⁻ x, C₁ ^ p * peetreMaximalENorm lam F x ^ p :=
        lintegral_congr fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hp₀.le
    _ = C₁ ^ p * ∫⁻ x, peetreMaximalENorm lam F x ^ p :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp₀.le hC₁_fin)
    _ ≤ C₁ ^ p * (C₂ * ∫⁻ x, contPoissonMaximalENorm F x ^ p) := by
        gcongr; exact hint F B hF_cont hF_bdd
    _ = (C₁ ^ p * C₂) * ∫⁻ x, contPoissonMaximalENorm F x ^ p := (mul_assoc _ _ _).symm

end

end PaperLib
