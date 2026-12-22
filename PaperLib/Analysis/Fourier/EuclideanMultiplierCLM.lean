/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol

import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Dilation Scaling and $L^p$ Extensions of Euclidean Fourier Multipliers

Harmonic-analytic dilation scaling and continuous linear $L^q(\mathbb{R}^d) \to L^s(\mathbb{R}^d)$
extension infrastructure for Euclidean Fourier multipliers, proved under standard Lean axioms:

1. **Dilation covariance**: `satisfiesLizorkinSymbolBound_comp_smul` and
   `satisfiesLizorkinSymbolBound_zero_comp_smul` quantify the scaling of order-$\beta$
   Lizorkin–Marcinkiewicz symbol bounds under $\xi \mapsto c \cdot \xi$ ($c \neq 0$).
2. **Complex $L^q \to L^s$ extension**: `euclideanLpMultiplierCLM` extends an
   `IsEuclideanLpMultiplier d q s C m` symbol from Schwartz functions to a bounded `ℂ`-linear map
   `Lp ℂ (ENNReal.ofReal q) volume →L[ℂ] Lp ℂ (ENNReal.ofReal s) volume` with operator norm
   bound `norm_euclideanLpMultiplierCLM_le`, Schwartz action `euclideanLpMultiplierCLM_toLp`, and
   $L^2$ identification `euclideanLpMultiplierCLM_eq_fourierMultiplierCLM` with
   `MeasureTheory.Lp.fourierMultiplierCLM`.
3. **Real $L^q \to L^s$ extension**: `realEuclideanLpMultiplierCLM` produces the induced
   `ℝ`-linear operator on real-valued $L^p$ spaces with operator norm bound
   `norm_realEuclideanLpMultiplierCLM_le`, commuting with `Complex.ofRealCLM.compLpL` under
   Hermitian symmetry $m(-\xi) = \overline{m(\xi)}$
   (`ofRealCLM_compLpL_realEuclideanLpMultiplierCLM`).

## Main declarations

* `PaperLib.Analysis.Fourier.satisfiesLizorkinSymbolBound_comp_smul`,
  `PaperLib.Analysis.Fourier.satisfiesLizorkinSymbolBound_zero_comp_smul`
* `PaperLib.Analysis.Fourier.euclideanFourierMultiplierOp_add_right`,
  `PaperLib.Analysis.Fourier.euclideanFourierMultiplierOp_smul_right`
* `PaperLib.Analysis.Fourier.fact_one_le_ofReal`
* `PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM`,
  `PaperLib.Analysis.Fourier.norm_euclideanLpMultiplierCLM_apply_le`,
  `PaperLib.Analysis.Fourier.norm_euclideanLpMultiplierCLM_le`,
  `PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM_toLp`,
  `PaperLib.Analysis.Fourier.coeFn_euclideanLpMultiplierCLM_toLp`,
  `PaperLib.Analysis.Fourier.lp2_fourierInv_multiplier_ae`,
  `PaperLib.Analysis.Fourier.euclideanLpMultiplierCLM_eq_fourierMultiplierCLM`
* `PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM`,
  `PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM_apply`,
  `PaperLib.Analysis.Fourier.norm_realEuclideanLpMultiplierCLM_apply_le`,
  `PaperLib.Analysis.Fourier.norm_realEuclideanLpMultiplierCLM_le`,
  `PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM`

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer, 2014,
  DOI: `10.1007/978-1-4939-1230-8`.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, DOI: `10.1007/978-3-642-16830-7`.
* J. Duoandikoetxea, *Fourier Analysis*, American Mathematical Society, 2000,
  DOI: `10.1090/gsm/029`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1972, DOI: `10.1515/9781400883899`.
-/

noncomputable section

namespace PaperLib.Analysis.Fourier

open Filter MeasureTheory Set TauCeti.PDE
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology ComplexInnerProductSpace

private abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Dilation Scaling of Lizorkin Symbol Bounds -/

section DilationScaling

private lemma foldl_partialDerivEuc_comp_smul {d : ℕ} {U : Set (Ed d)} (hU : IsOpen U) {c : ℝ}
    (hU_smul : ∀ ξ ∈ U, c • ξ ∈ U) {α : Fin d → ℕ} (hα : IsBinaryMultiIndex α) :
    ∀ (l : List (Fin d)) (n : ℕ) (h₁ h₂ : Ed d → ℝ) (a : ℝ), l.length ≤ n → ContDiffOn ℝ n h₂ U →
      EqOn h₁ (fun y ↦ a * h₂ (c • y)) U → ∀ ξ ∈ U,
        l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) h₁ ξ =
          a * c ^ (l.map α).sum * l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) h₂ (c • ξ)
  | [], _, h₁, _, _, _, _, heq, ξ, hξ => by simp [heq hξ]
  | _ :: _, 0, _, _, _, hlen, _, _, _, _ => by simp only [List.length_cons] at hlen; omega
  | i :: tl, k + 1, h₁, h₂, a, hlen, h₂_cd, heq, ξ, hξ => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, pow_add]
    have htl : tl.length ≤ k := by simp only [List.length_cons] at hlen; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((isBinaryMultiIndex_iff.1 hα) i) with hi0 | hi1
    · simp only [hi0, Function.iterate_zero_apply, pow_zero, one_mul]
      exact foldl_partialDerivEuc_comp_smul hU hU_smul hα tl k h₁ h₂ a htl
        (h₂_cd.of_le (by exact_mod_cast Nat.le_succ k)) heq ξ hξ
    · simp only [hi1, Function.iterate_one, pow_one]
      have h₂_cd' : ContDiffOn ℝ k (partialDerivEuc i h₂) U := fun y hy ↦
        ((h₂_cd.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := k)
          (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const |>.contDiffWithinAt
      have heq' : EqOn (partialDerivEuc i h₁)
          (fun y ↦ (a * c) * partialDerivEuc i h₂ (c • y)) U := fun y hy ↦ by
        have hev : h₁ =ᶠ[𝓝 y] fun z ↦ a * h₂ (c • z) :=
          Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hy, heq⟩
        have hdiff : DifferentiableAt ℝ h₂ (c • y) :=
          ((h₂_cd.contDiffAt (hU.mem_nhds (hU_smul y hy))).of_le
            (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableAt one_ne_zero
        have hcomp : HasFDerivAt (fun z ↦ a * h₂ (c • z))
            (a • ((fderiv ℝ h₂ (c • y)).comp (c • ContinuousLinearMap.id ℝ (Ed d)))) y :=
          (hdiff.hasFDerivAt.comp y
            ((ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul c)).const_mul a
        rw [partialDerivEuc_apply, hev.fderiv_eq, hcomp.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
          smul_eq_mul, map_smul, partialDerivEuc_apply]
        ring
      simpa [mul_assoc, mul_left_comm, mul_comm] using foldl_partialDerivEuc_comp_smul hU hU_smul
        hα tl k (partialDerivEuc i h₁) (partialDerivEuc i h₂) (a * c) htl h₂_cd' heq' ξ hξ

private lemma multiIndexPartialDerivEuc_comp_smul {d : ℕ} {U : Set (Ed d)} (hU : IsOpen U) {c : ℝ}
    (hU_smul : ∀ ξ ∈ U, c • ξ ∈ U) {f : Ed d → ℝ} {α : Fin d → ℕ} (hα : IsBinaryMultiIndex α)
    (hf : ContDiffOn ℝ (d : ℕ) f U) {ξ : Ed d} (hξ : ξ ∈ U) :
    multiIndexPartialDerivEuc α (fun y ↦ f (c • y)) ξ =
      c ^ (∑ i : Fin d, α i) * multiIndexPartialDerivEuc α f (c • ξ) := by
  rw [multiIndexPartialDerivEuc_def, multiIndexPartialDerivEuc_def]
  have hsum : ((List.finRange d).map α).sum = ∑ i : Fin d, α i := by
    rw [← List.sum_toFinset _ (List.nodup_finRange d)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  simpa [hsum] using foldl_partialDerivEuc_comp_smul hU hU_smul hα (List.finRange d) d
    (fun y ↦ f (c • y)) f 1 (by simp) hf (fun _ _ ↦ (one_mul _).symm) ξ hξ

private lemma complexMultiIndexPartialDeriv_comp_smul {d : ℕ} {U : Set (Ed d)} (hU : IsOpen U)
    {c : ℝ} (hU_smul : ∀ ξ ∈ U, c • ξ ∈ U) {m : Ed d → ℂ} {α : Fin d → ℕ}
    (hα : IsBinaryMultiIndex α) (hm : ContDiffOn ℝ (d : ℕ) m U) {ξ : Ed d} (hξ : ξ ∈ U) :
    complexMultiIndexPartialDeriv α (fun y ↦ m (c • y)) ξ =
      (c ^ (∑ i : Fin d, α i) : ℂ) * complexMultiIndexPartialDeriv α m (c • ξ) := by
  have hre : ContDiffOn ℝ (d : ℕ) (fun y ↦ (m y).re) U := Complex.reCLM.contDiff.comp_contDiffOn hm
  have him : ContDiffOn ℝ (d : ℕ) (fun y ↦ (m y).im) U := Complex.imCLM.contDiff.comp_contDiffOn hm
  apply Complex.ext <;> simp [complexMultiIndexPartialDeriv_re, complexMultiIndexPartialDeriv_im,
    multiIndexPartialDerivEuc_comp_smul hU hU_smul hα hre hξ,
    multiIndexPartialDerivEuc_comp_smul hU hU_smul hα him hξ, ← Complex.ofReal_pow]

/-- Dilation scaling of `SatisfiesLizorkinSymbolBound`: if `m` satisfies the order-`β` Lizorkin
symbol bound with constant `B` and `c ≠ 0`, then `fun ξ ↦ m (c • ξ)` satisfies the order-`β`
Lizorkin symbol bound with constant `|c| ^ (-(d : ℝ) * β) * B`. -/
public theorem satisfiesLizorkinSymbolBound_comp_smul {d : ℕ} {β B c : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d β B m) (hc : c ≠ 0) :
    SatisfiesLizorkinSymbolBound d β (|c| ^ (-(d : ℝ) * β) * B) (fun ξ ↦ m (c • ξ)) := by
  obtain ⟨hβ0, hβ1, hB, hint, hcd, hbd⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hc_pos : 0 < |c| := abs_pos.2 hc
  have hsmul : ∀ ξ ∈ nonZeroCoordSet d, c • ξ ∈ nonZeroCoordSet d := fun ξ hξ ↦
    mem_nonZeroCoordSet.2 fun j ↦ mul_ne_zero hc (mem_nonZeroCoordSet.1 hξ j)
  have hint_c : ∀ φ : 𝓢(Ed d, ℂ), Integrable (fun ξ ↦ m (c • ξ) * 𝓕 φ ξ) volume := fun φ ↦ by
    let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)) φ
    have hψ_eq : ∀ ξ, 𝓕 φ ξ = |c ^ d| • 𝓕 ψ (c • ξ) := fun ξ ↦ by
      have hcov := TauCeti.fourier_comp_smul (φ : Ed d → ℂ) c (c • ξ)
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
        show (ψ : Ed d → ℂ) = fun x ↦ φ (c • x) from rfl, hcov, finrank_euclideanSpace_fin,
        inv_smul_smul₀ hc, smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero d hc))]
    have heq : (fun ξ ↦ m (c • ξ) * 𝓕 φ ξ) =
        fun ξ ↦ ((|c ^ d| : ℝ) : ℂ) * (m (c • ξ) * 𝓕 ψ (c • ξ)) :=
      funext fun ξ ↦ by rw [hψ_eq ξ, Complex.real_smul]; ring
    rw [heq]
    exact ((hint ψ).comp_smul hc).const_mul ((|c ^ d| : ℝ) : ℂ)
  refine satisfiesLizorkinSymbolBound_iff.2 ⟨hβ0, hβ1, mul_nonneg (by positivity) hB, hint_c,
    hcd.comp (contDiff_id.const_smul c).contDiffOn hsmul, fun α hα ξ hξ ↦ ?_⟩
  rw [complexMultiIndexPartialDeriv_comp_smul (isOpen_nonZeroCoordSet d) hsmul hα hcd hξ,
    norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hprod_eq : (∏ j : Fin d, |ξ j| ^ (β + (α j : ℝ))) * |c| ^ (∑ i : Fin d, α i) =
      |c| ^ (-(d : ℝ) * β) * ∏ j : Fin d, |(c • ξ) j| ^ (β + (α j : ℝ)) := by
    have hf : ∀ j : Fin d, |(c • ξ) j| ^ (β + (α j : ℝ)) =
        |c| ^ (β + (α j : ℝ)) * |ξ j| ^ (β + (α j : ℝ)) := fun j ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (ξ j))]
    simp_rw [hf, Finset.prod_mul_distrib]
    rw [show (∏ j : Fin d, |c| ^ (β + (α j : ℝ))) = |c| ^ ((d : ℝ) * β + ∑ j : Fin d, (α j : ℝ))
      by rw [← Real.rpow_sum_of_pos hc_pos, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
      ← Real.rpow_natCast |c| (∑ i : Fin d, α i), ← mul_assoc, ← Real.rpow_add hc_pos,
      show -(d : ℝ) * β + ((d : ℝ) * β + ∑ j : Fin d, (α j : ℝ)) =
        ((∑ i : Fin d, α i : ℕ) : ℝ) by push_cast; ring]
    ring
  calc (∏ j : Fin d, |ξ j| ^ (β + (α j : ℝ))) *
          (|c| ^ (∑ i : Fin d, α i) * ‖complexMultiIndexPartialDeriv α m (c • ξ)‖)
      = |c| ^ (-(d : ℝ) * β) * ((∏ j : Fin d, |(c • ξ) j| ^ (β + (α j : ℝ))) *
          ‖complexMultiIndexPartialDeriv α m (c • ξ)‖) := by rw [← mul_assoc, hprod_eq, mul_assoc]
    _ ≤ |c| ^ (-(d : ℝ) * β) * B :=
        mul_le_mul_of_nonneg_left (hbd α hα (c • ξ) (hsmul ξ hξ)) (by positivity)

/-- At order $\beta = 0$, dilation $\xi \mapsto c\,\xi$ ($c \ne 0$) preserves the Marcinkiewicz
symbol bound $B$ unchanged. -/
public theorem satisfiesLizorkinSymbolBound_zero_comp_smul {d : ℕ} {B c : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : SatisfiesLizorkinSymbolBound d 0 B m) (hc : c ≠ 0) :
    SatisfiesLizorkinSymbolBound d 0 B (fun ξ ↦ m (c • ξ)) := by
  simpa using satisfiesLizorkinSymbolBound_comp_smul hm hc

end DilationScaling

/-! ### Section 2: Continuous Linear $L^q \to L^s$ Extensions -/

section MultiplierExtensions

/-- Additivity of `euclideanFourierMultiplierOp` in the Schwartz input for integrable frequency
products. -/
public theorem euclideanFourierMultiplierOp_add_right {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    {φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hφ : Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume)
    (hψ : Integrable (fun ξ ↦ m ξ * 𝓕 ψ ξ) volume) :
    euclideanFourierMultiplierOp m (φ + ψ) =
      euclideanFourierMultiplierOp m φ + euclideanFourierMultiplierOp m ψ := by
  ext x; simp only [euclideanFourierMultiplierOp_apply, Pi.add_apply, Real.fourierInv_eq]
  have hint (η : 𝓢(Ed d, ℂ)) (hη : Integrable (fun ξ ↦ m ξ * 𝓕 η ξ) volume) :
      Integrable (fun ξ ↦ Real.fourierChar (inner ℝ ξ x) • (m ξ * 𝓕 η ξ)) volume :=
    hη.norm.mono' ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable.smul hη.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by simp [Circle.smul_def, Circle.norm_coe])
  rw [← integral_add (hint φ hφ) (hint ψ hψ)]
  congr 1; ext ξ; simp only [Circle.smul_def, smul_eq_mul, FourierAdd.fourier_add, add_apply]; ring

/-- Complex scalar homogeneity of `euclideanFourierMultiplierOp` in the Schwartz input. -/
public theorem euclideanFourierMultiplierOp_smul_right {d : ℕ} (c : ℂ)
    (m : EuclideanSpace ℝ (Fin d) → ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    euclideanFourierMultiplierOp m (c • φ) = c • euclideanFourierMultiplierOp m φ := by
  ext x; simp only [euclideanFourierMultiplierOp_apply, Pi.smul_apply, smul_eq_mul,
    Real.fourierInv_eq, Circle.smul_def, FourierSMul.fourier_smul, smul_apply]
  rw [← integral_const_mul]; congr 1; ext ξ; ring

/-- For any real exponent `p ≥ 1`, `ENNReal.ofReal p ≥ 1` as a `Fact` witness. -/
public lemma fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.2 hp⟩

private def schwartzMultiplierLM {d : ℕ} {q s C : ℝ} {m : Ed d → ℂ}
    (hm : IsEuclideanLpMultiplier d q s C m) :
    𝓢(Ed d, ℂ) →ₗ[ℂ] Lp ℂ (ENNReal.ofReal s) (volume : Measure (Ed d)) where
  toFun φ := ((isEuclideanLpMultiplier_iff.1 hm).2 φ).2.1.toLp (euclideanFourierMultiplierOp m φ)
  map_add' φ ψ := Lp.ext <| by
    have hφ := (isEuclideanLpMultiplier_iff.1 hm).2 φ
    have hψ := (isEuclideanLpMultiplier_iff.1 hm).2 ψ
    filter_upwards [((isEuclideanLpMultiplier_iff.1 hm).2 (φ + ψ)).2.1.coeFn_toLp,
      Lp.coeFn_add (hφ.2.1.toLp _) (hψ.2.1.toLp _), hφ.2.1.coeFn_toLp, hψ.2.1.coeFn_toLp]
      with x hx hadd hx₁ hx₂
    rw [hx, hadd, Pi.add_apply, hx₁, hx₂]
    exact congrFun (euclideanFourierMultiplierOp_add_right hφ.1 hψ.1) x
  map_smul' c φ := Lp.ext <| by
    have hφ := (isEuclideanLpMultiplier_iff.1 hm).2 φ
    filter_upwards [((isEuclideanLpMultiplier_iff.1 hm).2 (c • φ)).2.1.coeFn_toLp,
      Lp.coeFn_smul c (hφ.2.1.toLp _), hφ.2.1.coeFn_toLp] with x hx hsmul hx₁
    rw [hx, RingHom.id_apply, hsmul, Pi.smul_apply, hx₁]
    exact congrFun (euclideanFourierMultiplierOp_smul_right c m φ) x

private lemma denseRange_schwartzToLpℂ (d : ℕ) {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] :
    DenseRange (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) (volume : Measure (Ed d))).toLinearMap :=
  SchwartzMap.denseRange_toLpCLM (E := Ed d) (F := ℂ) (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top

/-- Continuous linear extension of an $(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$ Fourier multiplier
from Schwartz functions to `Lp ℂ (ENNReal.ofReal q) volume →L[ℂ] Lp ℂ (ENNReal.ofReal s) volume`
for $1 \le q, s < \infty$. -/
public def euclideanLpMultiplierCLM {d : ℕ} {q s C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)] :
    Lp ℂ (ENNReal.ofReal q) (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ (ENNReal.ofReal s) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (schwartzMultiplierLM hm).extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) volume).toLinearMap

private lemma schwartzMultiplierLM_norm_le {d : ℕ} {q s C : ℝ} {m : Ed d → ℂ}
    (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] (φ : 𝓢(Ed d, ℂ)) :
    ‖schwartzMultiplierLM hm φ‖ ≤
      C * ‖(SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) volume).toLinearMap φ‖ := by
  have hφ := (isEuclideanLpMultiplier_iff.1 hm).2 φ
  rw [show ‖schwartzMultiplierLM hm φ‖ = lpNorm (euclideanFourierMultiplierOp m φ)
      (ENNReal.ofReal s) volume by
    rw [schwartzMultiplierLM, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, ← toReal_eLpNorm,
      eLpNorm_congr_ae hφ.2.1.coeFn_toLp],
    show ‖(SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) volume).toLinearMap φ‖ =
      lpNorm (φ : Ed d → ℂ) (ENNReal.ofReal q) volume by
    rw [ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp,
      ← toReal_eLpNorm]]
  exact hφ.2.2

/-- Pointwise operator norm bound `‖euclideanLpMultiplierCLM hm f‖ ≤ C * ‖f‖`. -/
public theorem norm_euclideanLpMultiplierCLM_apply_le {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)]
    (f : Lp ℂ (ENNReal.ofReal q) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖euclideanLpMultiplierCLM hm f‖ ≤ C * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_schwartzToLpℂ d) C
    (schwartzMultiplierLM_norm_le hm) f

/-- Operator norm bound `‖euclideanLpMultiplierCLM hm‖ ≤ C`. -/
public theorem norm_euclideanLpMultiplierCLM_le {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)] :
    ‖euclideanLpMultiplierCLM hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ (isEuclideanLpMultiplier_iff.1 hm).1
    (norm_euclideanLpMultiplierCLM_apply_le hm)

/-- Action of `euclideanLpMultiplierCLM` on embedded Schwartz functions. -/
@[simp]
public theorem euclideanLpMultiplierCLM_toLp {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)]
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    euclideanLpMultiplierCLM hm (φ.toLp (ENNReal.ofReal q) volume) =
      ((isEuclideanLpMultiplier_iff.1 hm).2 φ).2.1.toLp (euclideanFourierMultiplierOp m φ) :=
  LinearMap.extendOfNorm_eq (denseRange_schwartzToLpℂ d) ⟨C, schwartzMultiplierLM_norm_le hm⟩ φ

/-- Almost-everywhere agreement of `euclideanLpMultiplierCLM` on `φ.toLp` with
`euclideanFourierMultiplierOp m φ`. -/
public theorem coeFn_euclideanLpMultiplierCLM_toLp {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)]
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (euclideanLpMultiplierCLM hm (φ.toLp (ENNReal.ofReal q) volume) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] euclideanFourierMultiplierOp m φ := by
  rw [euclideanLpMultiplierCLM_toLp hm φ]
  exact ((isEuclideanLpMultiplier_iff.1 hm).2 φ).2.1.coeFn_toLp

/-- Almost-everywhere identification of the $L^2$ inverse Fourier transform of `m * 𝓕 φ` with
`euclideanFourierMultiplierOp m φ`. -/
public theorem lp2_fourierInv_multiplier_ae {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    {φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hg_int : Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume)
    (hg_mem2 : MemLp (fun ξ ↦ m ξ * 𝓕 φ ξ) 2 volume) :
    ((𝓕⁻ (hg_mem2.toLp (fun ξ ↦ m ξ * 𝓕 φ ξ)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] euclideanFourierMultiplierOp m φ := by
  rw [euclideanFourierMultiplierOp_def]
  exact hg_int.coeFn_fourierInv_toLp hg_mem2

private def lpCastCLE {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p = q) :
    Lp ℂ p (volume : Measure (Ed d)) ≃L[ℂ] Lp ℂ q (volume : Measure (Ed d)) := by
  subst hpq; exact ContinuousLinearEquiv.refl ℂ _

private lemma coeFn_lpCastCLE {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p = q)
    (f : Lp ℂ p (volume : Measure (Ed d))) : (lpCastCLE hpq f : Ed d → ℂ) =ᵐ[volume] f := by
  subst hpq; exact Filter.EventuallyEq.rfl

private lemma lpCastCLE_symm_toLp {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p = q)
    (φ : 𝓢(Ed d, ℂ)) : (lpCastCLE hpq).symm (φ.toLp q volume) = φ.toLp p volume := by
  subst hpq; rfl

/-- For $q = s = 2$, `euclideanLpMultiplierCLM` agrees almost everywhere with
`MeasureTheory.Lp.fourierMultiplierCLM ℂ` whenever $m_{\mathrm{lp}} \in L^\infty(\mathbb{R}^d)$
equals $m$ almost everywhere. -/
public theorem euclideanLpMultiplierCLM_eq_fourierMultiplierCLM {d : ℕ} {C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d 2 2 C m)
    (m_lp : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) (hm_ae : m_lp =ᵐ[volume] m)
    (f : Lp ℂ (ENNReal.ofReal 2) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf_ae : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] f2) :
    (@euclideanLpMultiplierCLM d 2 2 C m hm
        (fact_one_le_ofReal (by norm_num)) (fact_one_le_ofReal (by norm_num)) f :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      Lp.fourierMultiplierCLM ℂ m_lp f2 := by
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
  let e := lpCastCLE (d := d) (ENNReal.ofReal_ofNat (n := 2))
  let T₁ : Lp ℂ 2 (volume : Measure (Ed d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Ed d)) :=
    e.toContinuousLinearMap ∘L euclideanLpMultiplierCLM hm ∘L e.symm.toContinuousLinearMap
  have hT : ∀ φ : 𝓢(Ed d, ℂ),
      T₁ (φ.toLp 2 volume) = Lp.fourierMultiplierCLM ℂ m_lp (φ.toLp 2 volume) := fun φ ↦ by
    let g := fun ξ ↦ m ξ * 𝓕 φ ξ
    have hg_int : Integrable g volume := ((isEuclideanLpMultiplier_iff.1 hm).2 φ).1
    have hg_mem2 : MemLp g 2 volume := (Lp.memLp (m_lp • (𝓕 φ).toLp 2 volume)).ae_eq <| by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) m_lp ((𝓕 φ).toLp 2 volume),
        (𝓕 φ).coeFn_toLp two_ne_zero volume, hm_ae] with ξ h₁ h₂ h₃
      simp [g, h₁, h₂, h₃]
    have hmul_eq : m_lp • 𝓕 (φ.toLp 2 volume) = hg_mem2.toLp g := Lp.ext <| by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) m_lp (𝓕 (φ.toLp 2 volume)),
        (𝓕 φ).coeFn_toLp two_ne_zero volume, hm_ae, hg_mem2.coeFn_toLp] with ξ h₁ h₂ h₃ h₄
      rw [SchwartzMap.toLp_fourier_eq] at h₁; simp [g, h₁, h₂, h₃, h₄]
    apply Lp.ext; rw [Lp.fourierMultiplierCLM_apply, hmul_eq]
    have hT₁_ae : (T₁ (φ.toLp 2 volume) : Ed d → ℂ) =ᵐ[volume]
        euclideanFourierMultiplierOp m φ := by
      change (e (euclideanLpMultiplierCLM hm (e.symm (φ.toLp 2 volume))) : Ed d → ℂ) =ᵐ[volume] _
      rw [lpCastCLE_symm_toLp (ENNReal.ofReal_ofNat (n := 2)) φ, euclideanLpMultiplierCLM_toLp]
      exact (coeFn_lpCastCLE (ENNReal.ofReal_ofNat (n := 2)) _).trans
        ((isEuclideanLpMultiplier_iff.1 hm).2 φ).2.1.coeFn_toLp
    rw [euclideanFourierMultiplierOp_def] at hT₁_ae
    exact hT₁_ae.trans (hg_int.coeFn_fourierInv_toLp hg_mem2).symm
  have hfun : T₁ = Lp.fourierMultiplierCLM ℂ m_lp := by
    ext1 g
    refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := Ed d) (F := ℂ) (p := 2)
        (μ := volume) ENNReal.ofNat_ne_top) g
      (isClosed_eq T₁.continuous (Lp.fourierMultiplierCLM ℂ m_lp).continuous) fun φ ↦ ?_
    simpa [SchwartzMap.toLpCLM_apply] using hT φ
  have hf_eq : e f = f2 := Lp.ext ((coeFn_lpCastCLE (ENNReal.ofReal_ofNat (n := 2)) f).trans hf_ae)
  have hT₁_eq : (euclideanLpMultiplierCLM hm f : Ed d → ℂ) =ᵐ[volume] T₁ f2 := by
    rw [show (T₁ f2 : Ed d → ℂ) =
        (e (euclideanLpMultiplierCLM hm (e.symm (e f))) : Ed d → ℂ) by rw [hf_eq]; rfl,
      e.symm_apply_apply]
    exact (coeFn_lpCastCLE (ENNReal.ofReal_ofNat (n := 2)) _).symm
  exact hT₁_eq.trans (by rw [congrArg (fun op ↦ op f2) hfun])

/-- Real-valued $L^q \to L^s$ continuous linear extension of an $(L^q, L^s)$ multiplier,
given by `reCLM ∘ euclideanLpMultiplierCLM ∘ ofRealCLM`. When `m` satisfies Hermitian symmetry
`m (-ξ) = star (m ξ)`, this agrees with `euclideanLpMultiplierCLM` via `ℝ ↪ ℂ`. -/
public def realEuclideanLpMultiplierCLM {d : ℕ} {q s C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)] :
    Lp ℝ (ENNReal.ofReal q) (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ (ENNReal.ofReal s) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Complex.reCLM.compLpL (ENNReal.ofReal s) volume ∘L
    ((euclideanLpMultiplierCLM hm).restrictScalars ℝ ∘L
      Complex.ofRealCLM.compLpL (ENNReal.ofReal q) volume)

/-- Evaluation formula for `realEuclideanLpMultiplierCLM`. -/
@[simp, grind =]
public lemma realEuclideanLpMultiplierCLM_apply {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)]
    (f : Lp ℝ (ENNReal.ofReal q) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    realEuclideanLpMultiplierCLM hm f =
      Complex.reCLM.compLpL (ENNReal.ofReal s) volume
        (euclideanLpMultiplierCLM hm (Complex.ofRealCLM.compLpL (ENNReal.ofReal q) volume f)) := by
  rfl

/-- Pointwise operator norm bound `‖realEuclideanLpMultiplierCLM hm f‖ ≤ C * ‖f‖`. -/
public theorem norm_realEuclideanLpMultiplierCLM_apply_le {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)]
    (f : Lp ℝ (ENNReal.ofReal q) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖realEuclideanLpMultiplierCLM hm f‖ ≤ C * ‖f‖ := by
  let ofR := Complex.ofRealCLM.compLpL (ENNReal.ofReal q) (volume : Measure (Ed d))
  let reC := Complex.reCLM.compLpL (ENNReal.ofReal s) (volume : Measure (Ed d))
  have hre : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have hof : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp [Complex.ofRealCLM_apply]
  have h1 : ‖reC ((euclideanLpMultiplierCLM hm) (ofR f))‖ ≤
      ‖(euclideanLpMultiplierCLM hm) (ofR f)‖ := by
    simpa using (reC.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.norm_compLpL_le _).trans hre) (norm_nonneg _))
  have h3 : ‖ofR f‖ ≤ ‖f‖ := by
    simpa using (ofR.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.norm_compLpL_le _).trans hof) (norm_nonneg _))
  exact h1.trans ((norm_euclideanLpMultiplierCLM_apply_le hm (ofR f)).trans
    (mul_le_mul_of_nonneg_left h3 (isEuclideanLpMultiplier_iff.1 hm).1))

/-- Operator norm bound `‖realEuclideanLpMultiplierCLM hm‖ ≤ C`. -/
public theorem norm_realEuclideanLpMultiplierCLM_le {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C m)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)] :
    ‖realEuclideanLpMultiplierCLM hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ (isEuclideanLpMultiplier_iff.1 hm).1
    (norm_realEuclideanLpMultiplierCLM_apply_le hm)

private lemma star_euclideanFourierMultiplierOp_ofReal {d : ℕ} {m : Ed d → ℂ}
    (hm_sym : ∀ ξ, m (-ξ) = star (m ξ)) (φ : 𝓢(Ed d, ℝ)) (x : Ed d) :
    star (euclideanFourierMultiplierOp m (φ.postcompCLM Complex.ofRealCLM) x) =
      euclideanFourierMultiplierOp m (φ.postcompCLM Complex.ofRealCLM) x := by
  rw [euclideanFourierMultiplierOp_apply, Real.fourierInv_eq]
  simp only [Complex.star_def]; rw [← integral_conj]
  change (∫ ξ : Ed d,
      star (Real.fourierChar (inner ℝ ξ x) • (m ξ * 𝓕 (fun y ↦ ((φ y : ℝ) : ℂ)) ξ))) =
    ∫ ξ : Ed d, Real.fourierChar (inner ℝ ξ x) • (m ξ * 𝓕 (fun y ↦ ((φ y : ℝ) : ℂ)) ξ)
  have hneg_eq : (fun ξ : Ed d ↦
        star (Real.fourierChar (inner ℝ ξ x) • (m ξ * 𝓕 (fun y ↦ ((φ y : ℝ) : ℂ)) ξ))) =
      fun ξ ↦ Real.fourierChar (inner ℝ (-ξ) x) •
        (m (-ξ) * 𝓕 (fun y ↦ ((φ y : ℝ) : ℂ)) (-ξ)) := by
    ext ξ
    have hchar : star (Real.fourierChar (inner ℝ ξ x) : ℂ) =
        (Real.fourierChar (inner ℝ (-ξ) x) : ℂ) := by
      simp [Real.fourierChar_apply, inner_neg_left, ← Complex.exp_conj, Complex.conj_ofReal,
        map_ofNat]
    have hf_conj : star (𝓕 (fun y : Ed d ↦ ((φ y : ℝ) : ℂ)) ξ) =
        𝓕 (fun y ↦ ((φ y : ℝ) : ℂ)) (-ξ) := by
      rw [Real.fourier_eq, Real.fourier_eq]; simp only [Complex.star_def]; rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [Circle.smul_def, Real.fourierChar_apply, inner_neg_right, ← Complex.exp_conj,
        Complex.conj_ofReal, map_ofNat]
    simp only [Circle.smul_def, smul_eq_mul, star_mul, hchar, hf_conj, hm_sym ξ]; ring
  rw [hneg_eq]; exact integral_neg_eq_self
    (fun ξ ↦ Real.fourierChar (inner ℝ ξ x) • (m ξ * 𝓕 (fun y ↦ ((φ y : ℝ) : ℂ)) ξ)) volume

/-- Under Hermitian symmetry `m (-ξ) = star (m ξ)`, `euclideanLpMultiplierCLM` preserves
real-valued `L^q` functions and agrees with `realEuclideanLpMultiplierCLM` via `ℝ ↪ ℂ`. -/
public theorem ofRealCLM_compLpL_realEuclideanLpMultiplierCLM {d : ℕ} {q s C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : IsEuclideanLpMultiplier d q s C m)
    (hm_sym : ∀ ξ, m (-ξ) = star (m ξ))
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal s)]
    (f : Lp ℝ (ENNReal.ofReal q) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Complex.ofRealCLM.compLpL (ENNReal.ofReal s) volume (realEuclideanLpMultiplierCLM hm f) =
      euclideanLpMultiplierCLM hm (Complex.ofRealCLM.compLpL (ENNReal.ofReal q) volume f) := by
  let ofRq := Complex.ofRealCLM.compLpL (ENNReal.ofReal q) (volume : Measure (Ed d))
  let ofRs := Complex.ofRealCLM.compLpL (ENNReal.ofReal s) (volume : Measure (Ed d))
  let reCs := Complex.reCLM.compLpL (ENNReal.ofReal s) (volume : Measure (Ed d))
  let LHS : Lp ℝ (ENNReal.ofReal q) (volume : Measure (Ed d)) →L[ℝ]
      Lp ℂ (ENNReal.ofReal s) (volume : Measure (Ed d)) := ofRs ∘L realEuclideanLpMultiplierCLM hm
  let RHS : Lp ℝ (ENNReal.ofReal q) (volume : Measure (Ed d)) →L[ℝ]
      Lp ℂ (ENNReal.ofReal s) (volume : Measure (Ed d)) :=
    (euclideanLpMultiplierCLM hm).restrictScalars ℝ ∘L ofRq
  change LHS f = RHS f
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := Ed d) (F := ℝ)
      (p := ENNReal.ofReal q) (μ := volume) ENNReal.ofReal_ne_top)
    f (isClosed_eq LHS.continuous RHS.continuous) fun φ ↦ ?_
  have hq0 : ENNReal.ofReal q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal q)).ne'
  have hofR_φ : ofRq (φ.toLp (ENNReal.ofReal q) volume) =
      (φ.postcompCLM Complex.ofRealCLM).toLp (ENNReal.ofReal q) volume := Lp.ext <| by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
        (φ.toLp (ENNReal.ofReal q) volume), φ.coeFn_toLp hq0 volume,
      (φ.postcompCLM Complex.ofRealCLM).coeFn_toLp hq0 volume] with x hx₁ hx₂ hx₃
    dsimp only [ofRq]
    rw [hx₁, hx₂, hx₃, SchwartzMap.postcompCLM_apply]
  have hRHS_ae : (RHS (φ.toLp (ENNReal.ofReal q) volume) : Ed d → ℂ) =ᵐ[volume]
      euclideanFourierMultiplierOp m (φ.postcompCLM Complex.ofRealCLM) := by
    change ((euclideanLpMultiplierCLM hm)
        (ofRq (φ.toLp (ENNReal.ofReal q) volume)) : Ed d → ℂ) =ᵐ[volume] _
    rw [hofR_φ]; exact coeFn_euclideanLpMultiplierCLM_toLp hm (φ.postcompCLM Complex.ofRealCLM)
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
      (realEuclideanLpMultiplierCLM hm (φ.toLp (ENNReal.ofReal q) volume)),
    ContinuousLinearMap.coeFn_compLpL Complex.reCLM ((euclideanLpMultiplierCLM hm)
      (ofRq (φ.toLp (ENNReal.ofReal q) volume))), hRHS_ae] with x hx₁ hx₂ hx₃
  change (ofRs (realEuclideanLpMultiplierCLM hm (φ.toLp (ENNReal.ofReal q) volume))) x =
    (RHS (φ.toLp (ENNReal.ofReal q) volume)) x
  rw [hx₁, hx₃, show (realEuclideanLpMultiplierCLM hm (φ.toLp (ENNReal.ofReal q) volume) x) =
      (euclideanFourierMultiplierOp m (φ.postcompCLM Complex.ofRealCLM) x).re from by
    change (reCs ((euclideanLpMultiplierCLM hm) (ofRq (φ.toLp (ENNReal.ofReal q) volume)))) x = _
    rw [hx₂, ← show (RHS (φ.toLp (ENNReal.ofReal q) volume)) x =
        ((euclideanLpMultiplierCLM hm) (ofRq (φ.toLp (ENNReal.ofReal q) volume))) x from rfl, hx₃]
    rfl, Complex.ofRealCLM_apply]
  have him0 : (euclideanFourierMultiplierOp m (φ.postcompCLM Complex.ofRealCLM) x).im = 0 := by
    have hconj := congrArg Complex.im (star_euclideanFourierMultiplierOp_ofReal hm_sym φ x)
    simp only [Complex.star_def, Complex.conj_im] at hconj; linarith
  exact Complex.ext rfl (by rw [Complex.ofReal_im, him0])

example :
    ∃ (hm : IsEuclideanLpMultiplier 1 2 2 1 (fun _ ↦ (1 : ℂ))),
      have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
      ‖euclideanLpMultiplierCLM hm‖ ≤ 1 ∧ ‖realEuclideanLpMultiplierCLM hm‖ ≤ 1 := by
  have hm : IsEuclideanLpMultiplier 1 2 2 1 (fun _ ↦ (1 : ℂ)) :=
    isEuclideanLpMultiplier_const_one 1 (by norm_num)
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
  exact ⟨hm, norm_euclideanLpMultiplierCLM_le hm, norm_realEuclideanLpMultiplierCLM_le hm⟩

end MultiplierExtensions

end PaperLib.Analysis.Fourier
