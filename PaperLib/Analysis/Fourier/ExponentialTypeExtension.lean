/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Forward Multivariate $L^p$ Paley–Wiener Extension on $\mathbb{R}^d$

On $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and $\mathbb{C}^d$ (`Fin d → ℂ`), this module
introduces the Euclidean exponential-type band predicate `Complex.HasExpTypeOnBand` and proves,
under standard Lean axioms, the forward multivariate $L^p(\mathbb{R}^d)$ Paley–Wiener extension
theorem (`1 ≤ p ≤ ∞`), the one-dimensional $L^2(\mathbb{R})$ converse base case, and the Gaussian
non-bandlimitedness witness:

1. **Exponential-type band predicate**: `Complex.HasExpTypeOnBand`, closure under addition,
   negation, scalar multiplication, and monotonicity in `t`.
2. **Forward Paley–Wiener extension (all `d`, all `1 ≤ p ≤ ∞`)**:
   `Complex.exists_entire_hasExpTypeOnBand_of_isVanishingOn_fourier` constructs an entire
   representative `G` of exponential type `t` via Bernstein's $L^p \to L^\infty$ inequality,
   Schwartz cutoff convolution, $\prod_j (1 + x_j^2)$ coordinate-integration bounds, and the
   slicewise complex identity principle.
3. **One-dimensional $L^2(\mathbb{R})$ converse base case**:
   `Complex.isVanishingOn_fourier_real_L2_of_exp_bound` deduces spectral ball localization on
   `EuclideanSpace ℝ (Fin 1)` from `MeasureTheory.isBandLimited_of_differentiable_exp_bound`.
4. **Gaussian non-bandlimitedness witness**:
   `Complex.not_isVanishingOn_fourier_gaussian_real` shows that $\exp(-\pi x^2)$ lies in
   $L^2(\mathbb{R})$ and extends to an entire function on $\mathbb{C}$, yet fails spectral
   band-limitation outside every closed ball.

## Main declarations

* `Complex.HasExpTypeOnBand`, `Complex.hasExpTypeOnBand_def`, `Complex.hasExpTypeOnBand_iff`
* `Complex.exists_entire_hasExpTypeOnBand_of_isVanishingOn_fourier`
* `Complex.isVanishingOn_fourier_real_L2_of_exp_bound`
* `Complex.not_isVanishingOn_fourier_gaussian_real`

## References

* Oleh Lopushansky, *Some exact constants for bilateral approximations in quasi-normed groups*,
  arXiv:2405.09775 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Distribution Filter MeasureTheory Metric SchwartzMap Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform InnerProductSpace LineDeriv

namespace Complex

/-! ### 1. Exponential-type band predicate on `ℂ^d` -/

section HasExpTypeOnBand

/-- Predicate asserting that `G : (Fin d → ℂ) → ℂ` is entire (`Differentiable ℂ G`) and satisfies
the Euclidean exponential-type bound of order `t`: for every `ε > 0`, there exists `C > 0` such
that `‖G (x + i y)‖ ≤ C * Real.exp ((t + ε) * ‖y‖)` for all
`x, y : EuclideanSpace ℝ (Fin d)`. -/
def HasExpTypeOnBand {d : ℕ} (t : ℝ) (G : (Fin d → ℂ) → ℂ) : Prop :=
  Differentiable ℂ G ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖G (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ))‖ ≤ C * Real.exp ((t + ε) * ‖y‖)

/-- Characterization of `Complex.HasExpTypeOnBand` by complex differentiability and Euclidean
exponential-type growth in the imaginary part. -/
@[simp, grind =]
theorem hasExpTypeOnBand_iff {d : ℕ} (t : ℝ) (G : (Fin d → ℂ) → ℂ) :
    HasExpTypeOnBand t G ↔
      Differentiable ℂ G ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ x y : EuclideanSpace ℝ (Fin d),
            ‖G (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ))‖ ≤ C * Real.exp ((t + ε) * ‖y‖) :=
  Iff.rfl

/-- Unapplied definitional unfolding of `Complex.HasExpTypeOnBand`. -/
theorem hasExpTypeOnBand_def {d : ℕ} (t : ℝ) (G : (Fin d → ℂ) → ℂ) :
    HasExpTypeOnBand t G =
      (Differentiable ℂ G ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ x y : EuclideanSpace ℝ (Fin d),
            ‖G (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ))‖ ≤ C * Real.exp ((t + ε) * ‖y‖)) :=
  propext (hasExpTypeOnBand_iff t G)

/-- An entire function satisfying `Complex.HasExpTypeOnBand t G` is complex differentiable. -/
theorem HasExpTypeOnBand.differentiable {d : ℕ} {t : ℝ} {G : (Fin d → ℂ) → ℂ}
    (hG : HasExpTypeOnBand t G) : Differentiable ℂ G :=
  hG.1

/-- Monotonicity of `Complex.HasExpTypeOnBand` in the exponential-type parameter `t`. -/
theorem HasExpTypeOnBand.mono {d : ℕ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {G : (Fin d → ℂ) → ℂ}
    (hG : HasExpTypeOnBand t₁ G) : HasExpTypeOnBand t₂ G :=
  ⟨hG.1, fun ε hε ↦
    let ⟨C, hC, hbd⟩ := hG.2 ε hε
    ⟨C, hC, fun x y ↦ (hbd x y).trans (by gcongr)⟩⟩

/-- The identically zero function on `Fin d → ℂ` has exponential type `t` for every `t : ℝ`. -/
theorem HasExpTypeOnBand.zero {d : ℕ} (t : ℝ) : HasExpTypeOnBand t (0 : (Fin d → ℂ) → ℂ) :=
  ⟨differentiable_const 0, fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ by
    simp only [Pi.zero_apply, norm_zero, one_mul]; positivity⟩⟩

/-- Closure of `Complex.HasExpTypeOnBand t` under negation. -/
theorem HasExpTypeOnBand.neg {d : ℕ} {t : ℝ} {G : (Fin d → ℂ) → ℂ}
    (hG : HasExpTypeOnBand t G) : HasExpTypeOnBand t (-G) :=
  ⟨hG.1.neg, fun ε hε ↦
    let ⟨C, hC, hbd⟩ := hG.2 ε hε
    ⟨C, hC, fun x y ↦ by simpa using hbd x y⟩⟩

/-- Closure of `Complex.HasExpTypeOnBand` under addition at order `max t₁ t₂`. -/
theorem HasExpTypeOnBand.add {d : ℕ} {t₁ t₂ : ℝ} {G₁ G₂ : (Fin d → ℂ) → ℂ}
    (h₁ : HasExpTypeOnBand t₁ G₁) (h₂ : HasExpTypeOnBand t₂ G₂) :
    HasExpTypeOnBand (max t₁ t₂) (G₁ + G₂) := by
  refine ⟨h₁.1.add h₂.1, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := (h₁.mono (le_max_left t₁ t₂)).2 ε hε
  obtain ⟨C₂, hC₂, hb₂⟩ := (h₂.mono (le_max_right t₁ t₂)).2 ε hε
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun x y ↦ ?_⟩
  exact (norm_add_le _ _).trans ((add_le_add (hb₁ x y) (hb₂ x y)).trans_eq (by ring))

/-- Closure of `Complex.HasExpTypeOnBand t` under complex scalar multiplication. -/
theorem HasExpTypeOnBand.smul {d : ℕ} {t : ℝ} (c : ℂ) {G : (Fin d → ℂ) → ℂ}
    (hG : HasExpTypeOnBand t G) : HasExpTypeOnBand t (c • G) := by
  refine ⟨hG.1.const_smul c, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hG.2 ε hε
  refine ⟨(‖c‖ + 1) * C, mul_pos (by positivity) hC, fun x y ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact (mul_le_mul (by linarith : ‖c‖ ≤ ‖c‖ + 1) (hbd x y) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

end HasExpTypeOnBand

/-! ### 2. Forward Paley–Wiener Extension for Spectral-Ball-Localized `L^p(ℝ^d)` -/

section ForwardHelpers

private def invOneAddSqProd (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, (1 + (x j) ^ 2)⁻¹

private lemma invOneAddSqProd_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < invOneAddSqProd d x :=
  Finset.prod_pos fun _ _ ↦ inv_pos.mpr (by positivity)

private lemma integrable_invOneAddSqProd (d : ℕ) :
    Integrable (invOneAddSqProd d) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let eToLp := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).symm.integrable_comp_emb eToLp.measurableEmbedding]
  exact MeasureTheory.Integrable.fintype_prod fun _ : Fin d ↦ integrable_inv_one_add_sq

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma integral_finset_sum_eq {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  suffices h : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    obtain ⟨ht, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj := hf j (Finset.mem_insert_self j t)
    simp_rw [Finset.sum_insert hjt]
    exact ⟨hj.add ht, by rw [integral_add hj ht, heq]⟩

private lemma invOneAddSqProd_le_three_pow {d : ℕ} {x x₀ : EuclideanSpace ℝ (Fin d)}
    (hx : dist x x₀ ≤ 1) (w : EuclideanSpace ℝ (Fin d)) :
    invOneAddSqProd d (x - w) ≤ 3 ^ d * invOneAddSqProd d (x₀ - w) := by
  have hcoord : ∀ j : Fin d, (1 + ((x - w) j) ^ 2)⁻¹ ≤ 3 * (1 + ((x₀ - w) j) ^ 2)⁻¹ := fun j ↦ by
    have hdiff : |(x - x₀) j| ≤ 1 := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using (PiLp.norm_apply_le (x - x₀) j).trans hx
    have habs2 : ((x - x₀) j) ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg ((x - x₀) j), abs_mul_abs_self ((x - x₀) j)]
    have hsub : (x₀ - w) j = (x - w) j - (x - x₀) j := by
      change x₀ j - w j = (x j - w j) - (x j - x₀ j); ring
    have hden : 1 + ((x₀ - w) j) ^ 2 ≤ 3 * (1 + ((x - w) j) ^ 2) := by
      rw [hsub]; nlinarith [sq_nonneg ((x - w) j + (x - x₀) j), sq_nonneg ((x - w) j)]
    calc (1 + ((x - w) j) ^ 2)⁻¹ = 3 * (3 * (1 + ((x - w) j) ^ 2))⁻¹ := by
          rw [mul_inv, mul_inv_cancel_left₀ (by norm_num)]
      _ ≤ 3 * (1 + ((x₀ - w) j) ^ 2)⁻¹ := by gcongr
  calc invOneAddSqProd d (x - w)
      ≤ ∏ j ∈ Finset.univ, (3 * (1 + ((x₀ - w) j) ^ 2)⁻¹) :=
        finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ inv_nonneg.mpr (by positivity))
          fun j _ ↦ hcoord j
    _ = 3 ^ d * invOneAddSqProd d (x₀ - w) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

private def realInnerCLM {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (innerSL ℝ y).toContinuousLinearMap

private def secondDerivStep (d : ℕ) (j : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) -
    ((4 * Real.pi ^ 2 : ℂ)⁻¹) •
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
        (EuclideanSpace.single j (1 : ℝ))).comp
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
          (EuclideanSpace.single j (1 : ℝ)))

private lemma tsupport_lineDerivOp_subset {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S)
    (hf : tsupport (f : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ S) :
    tsupport ((∂_{m} f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ S := by
  refine closure_minimal (fun ξ hξ ↦ ?_) hS
  by_contra hnot; apply hξ
  have hnhds : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᶠ[𝓝 ξ] 0 :=
    Filter.eventuallyEq_of_mem (hS.isOpen_compl.mem_nhds hnot) fun y hy ↦ by
      by_contra hy0; exact hy (hf (subset_closure hy0))
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hnhds.fderiv_eq]; simp

private lemma tsupport_secondDerivStep_subset {d : ℕ} (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S)
    (hψ : tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ S) :
    tsupport ((secondDerivStep d j ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ S := by
  have h2 := tsupport_lineDerivOp_subset (EuclideanSpace.single j 1) _ hS
    (tsupport_lineDerivOp_subset (EuclideanSpace.single j 1) ψ hS hψ)
  exact (tsupport_sub _ _).trans (Set.union_subset hψ
    ((tsupport_smul_subset_right
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ ((4 * Real.pi ^ 2 : ℂ)⁻¹)) _).trans h2))

private lemma fourierInv_secondDerivStep_apply {d : ℕ} (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (secondDerivStep d j ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x =
      ((1 + (x j) ^ 2 : ℝ) : ℂ) * 𝓕⁻ ψ x := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  let Finv := FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
  have hstep : 𝓕⁻ (secondDerivStep d j ψ) =
      𝓕⁻ ψ - ((4 * Real.pi ^ 2 : ℂ)⁻¹) • 𝓕⁻ (∂_{ej} (∂_{ej} ψ)) := by
    change Finv (ψ - ((4 * Real.pi ^ 2 : ℂ)⁻¹) • ∂_{ej} (∂_{ej} ψ)) = _
    rw [map_sub, map_smul]; rfl
  have htg : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, ej⟫_ℝ).HasTemperateGrowth := by
    have hfn : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, ej⟫_ℝ) = realInnerCLM ej :=
      funext fun u ↦ real_inner_comm ej u
    rw [hfn]; exact (realInnerCLM ej).hasTemperateGrowth
  have heq : (𝓕⁻ (∂_{ej} (∂_{ej} ψ))) x =
      (-(4 * (Real.pi : ℂ) ^ 2)) * ((x j : ℂ) * ((x j : ℂ) * (𝓕⁻ ψ) x)) := by
    rw [SchwartzMap.fourierInv_lineDerivOp_eq (∂_{ej} ψ) ej,
      SchwartzMap.fourierInv_lineDerivOp_eq ψ ej, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply htg, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply htg]
    have hinner : ⟪x, ej⟫_ℝ = x j := by simp [ej, EuclideanSpace.inner_single_right]
    rw [hinner]
    simp only [smul_eq_mul, Complex.real_smul]
    calc -(2 * (Real.pi : ℂ) * Complex.I) *
          ((x j : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I) * ((x j : ℂ) * (𝓕⁻ ψ) x)))
        = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * ((x j : ℂ) * ((x j : ℂ) * (𝓕⁻ ψ) x)) := by ring
      _ = -(4 * (Real.pi : ℂ) ^ 2) * ((x j : ℂ) * ((x j : ℂ) * (𝓕⁻ ψ) x)) := by
          rw [Complex.I_sq]; ring
  have hpi : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by norm_cast; positivity
  rw [hstep, sub_apply, smul_apply, heq, smul_eq_mul]
  push_cast; field_simp [hpi]; ring

private def allCoordDiffOp (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (List.finRange d).foldl (fun T j ↦ (secondDerivStep d j).comp T) (ContinuousLinearMap.id ℂ _)

private lemma tsupport_allCoordDiffOp_subset (d : ℕ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S)
    (hψ : tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ S) :
    tsupport ((allCoordDiffOp d ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ S := by
  unfold allCoordDiffOp
  suffices h : ∀ (l : List (Fin d))
      (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), tsupport (f : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ S →
        tsupport ((T f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ S) →
      tsupport (((l.foldl (fun U j ↦ (secondDerivStep d j).comp U) T ψ :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ S from
    h (List.finRange d) (ContinuousLinearMap.id ℂ _) (fun _ hf ↦ hf)
  intro l; induction l with
  | nil => intro T hT; exact hT ψ hψ
  | cons a t ih =>
    intro T hT; exact ih _ fun f hf ↦ tsupport_secondDerivStep_subset a (T f) hS (hT f hf)

private lemma fourierInv_allCoordDiffOp_apply (d : ℕ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (allCoordDiffOp d ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x =
      ((∏ j : Fin d, (1 + (x j) ^ 2) : ℝ) : ℂ) * 𝓕⁻ ψ x := by
  unfold allCoordDiffOp
  have hprod := Fin.prod_univ_def fun j : Fin d ↦ (1 + (x j) ^ 2 : ℝ)
  suffices h : ∀ (l : List (Fin d))
      (T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (c : ℝ),
      𝓕⁻ (T ψ) x = (c : ℂ) * 𝓕⁻ ψ x →
      𝓕⁻ (l.foldl (fun U j ↦ (secondDerivStep d j).comp U) T ψ) x =
        (((l.map (fun j ↦ 1 + (x j) ^ 2)).prod * c : ℝ) : ℂ) * 𝓕⁻ ψ x by
    simpa [hprod, mul_one] using h (List.finRange d) (ContinuousLinearMap.id ℂ _) 1 (by simp)
  intro l; induction l with
  | nil => intro T c hc; simpa using hc
  | cons a t ih =>
    intro T c hc
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have ha : 𝓕⁻ (((secondDerivStep d a).comp T) ψ) x =
        (((1 + (x a) ^ 2) * c : ℝ) : ℂ) * 𝓕⁻ ψ x := by
      change 𝓕⁻ (secondDerivStep d a (T ψ)) x = _
      rw [fourierInv_secondDerivStep_apply, hc]; push_cast; ring
    have hmul : ((1 + (x a) ^ 2) * (List.map (fun j ↦ 1 + (x j) ^ 2) t).prod * c : ℝ) =
        ((List.map (fun j ↦ 1 + (x j) ^ 2) t).prod * ((1 + (x a) ^ 2) * c) : ℝ) := by ring
    rw [hmul]; exact ih _ ((1 + (x a) ^ 2) * c) ha

private lemma eLpNorm_fourierInv_le_of_tsupport_subset {d : ℕ} {R : ℝ} (_hR : 0 ≤ R)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hψ : tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖𝓕⁻ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤
        M * invOneAddSqProd d x) ∧
      M ≤ (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal *
        (SchwartzMap.seminorm ℂ 0 0 (allCoordDiffOp d ψ)) := by
  let Dψ := allCoordDiffOp d ψ
  have hts := tsupport_allCoordDiffOp_subset d ψ isClosed_closedBall hψ
  let S : ℝ := SchwartzMap.seminorm ℂ 0 0 Dψ
  let M : ℝ := ∫ ξ, ‖Dψ ξ‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖𝓕⁻ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ M * invOneAddSqProd d x := fun x ↦ by
    have hprod_pos : 0 < ∏ j : Fin d, (1 + (x j) ^ 2) := Finset.prod_pos fun _ _ ↦ by positivity
    have hbd : ‖(𝓕⁻ Dψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x‖ ≤ M := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ξ ↦ ?_))
      dsimp only; rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have heq : (𝓕⁻ Dψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x =
        ((∏ j : Fin d, (1 + (x j) ^ 2) : ℝ) : ℂ) * 𝓕⁻ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) x := by
      rw [← SchwartzMap.fourierInv_coe ψ]; exact fourierInv_allCoordDiffOp_apply d ψ x
    have hn := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hprod_pos.le] at hn
    simpa [invOneAddSqProd, Finset.prod_inv_distrib, mul_comm M, div_eq_mul_inv] using
      (le_div_iff₀' hprod_pos).mpr (hn.symm.trans_le hbd)
  have hcongr : M = ∫ ξ in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖Dψ ξ‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · simp [hξ]
    · have h0 : Dψ ξ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hts hm)
      simp [hξ, h0]
  have hfin : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) < ⊤ :=
    (isCompact_closedBall 0 R).measure_lt_top
  have hleS : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖‖Dψ ξ‖‖ ≤ S := fun ξ _ ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; simpa using SchwartzMap.le_seminorm ℂ 0 0 Dψ ξ
  have hM_le : M ≤ (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal * S := by
    rw [hcongr]
    exact (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const hfin hleS).trans_eq (mul_comm _ _))
  exact ⟨M, hM_nn, hpt, hM_le⟩

private lemma norm_iteratedFDeriv_cexp_comp_linear {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n (fun u ↦ Complex.exp (L u)) ξ‖ ≤ ‖L‖ ^ n * Real.exp (L ξ).re := by
  have hex : ∀ m : ℕ, ∃ T : ContinuousMultilinearMap ℝ
      (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℂ,
      ‖T‖ ≤ ‖L‖ ^ m ∧ ∀ u : EuclideanSpace ℝ (Fin d),
        iteratedFDeriv ℝ m (fun w ↦ Complex.exp (L w)) u = Complex.exp (L u) • T := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨(continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℂ).symm (1 : ℂ),
        by simp, fun _ ↦ by ext _; simp⟩
    | succ m ih =>
      obtain ⟨T, hT, hTeq⟩ := ih
      let e := continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) ℂ
      refine ⟨e.symm (L.smulRight T), ?_, fun u ↦ ?_⟩
      · calc ‖e.symm (L.smulRight T)‖ = ‖L.smulRight T‖ := e.symm.norm_map _
          _ ≤ ‖L‖ * ‖T‖ := ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg (norm_nonneg L) (norm_nonneg T)) fun v ↦ by
                rw [ContinuousLinearMap.smulRight_apply, norm_smul]
                exact (mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg T)).trans_eq
                  (by ring)
          _ ≤ ‖L‖ * ‖L‖ ^ m := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
          _ = ‖L‖ ^ (m + 1) := (pow_succ' _ _).symm
      · have hd : HasFDerivAt (fun w ↦ Complex.exp (L w)) (Complex.exp (L u) • L) u :=
          (L.hasFDerivAt.cexp).congr_fderiv (by ext v; simp)
        have hfderiv : fderiv ℝ (fun w ↦ Complex.exp (L w) • T) u =
            L.smulRight (Complex.exp (L u) • T) := by
          convert (hd.smul_const T).fderiv using 1; ext v k; simp; ring
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext hTeq, hfderiv]
        ext v; simp [e]; ring
  obtain ⟨T, hT, hTeq⟩ := hex n
  rw [hTeq ξ, norm_smul, Complex.norm_exp, mul_comm]
  exact mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le

private noncomputable def bumpMulExpSchwartz {d : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {R : ℝ}
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R)
    (y : EuclideanSpace ℝ (Fin d)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun ξ hξ ↦
    hσ (subset_closure fun h0 ↦ hξ (by simp [h0]))).toSchwartzMap
    ((σ.smooth ⊤).mul (Complex.ofRealCLM.contDiff.cexp.comp
      ((realInnerCLM y).contDiff.const_smul (-2 * Real.pi))))

private lemma tsupport_bumpMulExpSchwartz_subset {d : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {R : ℝ}
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R)
    (y : EuclideanSpace ℝ (Fin d)) :
    tsupport ((bumpMulExpSchwartz σ hσ y : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R :=
  closure_minimal (fun _ hξ ↦ hσ (subset_closure fun h0 ↦ hξ (by simp [bumpMulExpSchwartz, h0])))
    isClosed_closedBall

private lemma exists_seminorm_bumpMulExpSchwartz_le {d : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R) (k n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y : EuclideanSpace ℝ (Fin d),
      SchwartzMap.seminorm ℂ k n (bumpMulExpSchwartz σ hσ y) ≤
        A * (1 + ‖y‖) ^ n * Real.exp (2 * Real.pi * R * ‖y‖) := by
  let L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    fun y ↦ Complex.ofRealCLM.comp ((-2 * Real.pi) • realInnerCLM y)
  have hL_norm : ∀ y : EuclideanSpace ℝ (Fin d), ‖L y‖ ≤ 2 * Real.pi * ‖y‖ := fun y ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    simp only [L, ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    have hi : |realInnerCLM y ξ| ≤ ‖y‖ * ‖ξ‖ := by
      simpa [realInnerCLM, real_inner_comm] using abs_real_inner_le_norm y ξ
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)
  let A : ℝ := (R + 1) ^ k * ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * SchwartzMap.seminorm ℂ 0 i σ * (2 * Real.pi) ^ (n - i)
  refine ⟨A, by positivity,
    fun y ↦ SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · have hξ_norm : ‖ξ‖ ≤ R := by simpa [dist_zero_right] using hξ
    have hexp_bd : Real.exp (L y ξ).re ≤ Real.exp (2 * Real.pi * R * ‖y‖) := by
      have hi : -⟪y, ξ⟫_ℝ ≤ ‖y‖ * ‖ξ‖ := (neg_le_abs _).trans (abs_real_inner_le_norm y ξ)
      have hre : (L y ξ).re = -2 * Real.pi * ⟪y, ξ⟫_ℝ := by simp [L, realInnerCLM]
      rw [hre]; refine Real.exp_le_exp.mpr ?_
      have h1 : 2 * Real.pi * (-⟪y, ξ⟫_ℝ) ≤ 2 * Real.pi * (‖y‖ * R) := by
        calc 2 * Real.pi * (-⟪y, ξ⟫_ℝ) ≤ 2 * Real.pi * (‖y‖ * ‖ξ‖) := by gcongr
          _ ≤ 2 * Real.pi * (‖y‖ * R) := by gcongr
      linarith
    have hfn : (⇑(bumpMulExpSchwartz σ hσ y) : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun u ↦ (σ : EuclideanSpace ℝ (Fin d) → ℂ) u * Complex.exp (L y u) := by
      ext u; simp [bumpMulExpSchwartz, L, realInnerCLM]
    rw [hfn]
    have hleib := norm_iteratedFDeriv_mul_le (n := n) (σ.smooth ⊤)
      ((L y).contDiff.cexp.of_le le_top) ξ (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))
    calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (fun u ↦ σ u * Complex.exp (L y u)) ξ‖
        ≤ (R + 1) ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (σ : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ *
            ‖iteratedFDeriv ℝ (n - i) (fun u ↦ Complex.exp (L y u)) ξ‖ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k) hleib (norm_nonneg _)
            (by positivity)
      _ ≤ (R + 1) ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            SchwartzMap.seminorm ℂ 0 i σ *
            ((2 * Real.pi) ^ (n - i) * (1 + ‖y‖) ^ n * Real.exp (2 * Real.pi * R * ‖y‖)) := by
          gcongr with i _hi
          · simpa using SchwartzMap.le_seminorm ℂ 0 i σ ξ
          · have hLpow := pow_le_pow_left₀ (norm_nonneg _) (hL_norm y) (n - i)
            have hy : ‖y‖ ^ (n - i) ≤ (1 + ‖y‖) ^ n :=
              (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
                (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (Nat.sub_le n i))
            calc ‖iteratedFDeriv ℝ (n - i) (fun u ↦ Complex.exp (L y u)) ξ‖
                ≤ ‖L y‖ ^ (n - i) * Real.exp (L y ξ).re :=
                  norm_iteratedFDeriv_cexp_comp_linear (L y) (n - i) ξ
              _ ≤ (2 * Real.pi * ‖y‖) ^ (n - i) * Real.exp (2 * Real.pi * R * ‖y‖) :=
                  mul_le_mul hLpow hexp_bd (Real.exp_pos _).le (by positivity)
              _ = (2 * Real.pi) ^ (n - i) * ‖y‖ ^ (n - i) * Real.exp (2 * Real.pi * R * ‖y‖) := by
                  rw [mul_pow]
              _ ≤ (2 * Real.pi) ^ (n - i) * (1 + ‖y‖) ^ n * Real.exp (2 * Real.pi * R * ‖y‖) := by
                  gcongr
      _ = A * (1 + ‖y‖) ^ n * Real.exp (2 * Real.pi * R * ‖y‖) := by
          dsimp only [A]; simp only [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  · have hnhds : (bumpMulExpSchwartz σ hσ y : EuclideanSpace ℝ (Fin d) → ℂ) =ᶠ[𝓝 ξ] 0 :=
      Filter.eventuallyEq_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hξ) fun u hu ↦ by
        by_contra hu0; exact hu (tsupport_bumpMulExpSchwartz_subset σ hσ y (subset_closure hu0))
    rw [(hnhds.iteratedFDeriv ℝ n).eq_of_nhds]
    simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]; positivity

private lemma exists_bound_allCoordDiffOp_bumpMulExp {d : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R) :
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ y : EuclideanSpace ℝ (Fin d),
      SchwartzMap.seminorm ℂ 0 0 (allCoordDiffOp d (bumpMulExpSchwartz σ hσ y)) ≤
        B * (1 + ‖y‖) ^ N * Real.exp (2 * Real.pi * R * ‖y‖) := by
  let p00 := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ (0, 0)
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ)
    (p00.comp (allCoordDiffOp d).toLinearMap)
    (((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).continuous_seminorm (0, 0)).comp
      (ContinuousLinearMap.continuous (allCoordDiffOp d)))
  let N : ℕ := s.sup Prod.snd
  choose A hA_nn hA using fun p : ℕ × ℕ ↦ exists_seminorm_bumpMulExpSchwartz_le σ hR hσ p.1 p.2
  have hC_nn : 0 ≤ (C : ℝ) := C.coe_nonneg
  have hsumA_nn : 0 ≤ ∑ p ∈ s, A p := Finset.sum_nonneg fun p _ ↦ hA_nn p
  let B : ℝ := (C : ℝ) * ∑ p ∈ s, A p
  refine ⟨B, N, mul_nonneg hC_nn hsumA_nn, fun y ↦ ?_⟩
  have hstep := hC (bumpMulExpSchwartz σ hσ y)
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, FunLike.coe_smul,
    NNReal.smul_def, p00, schwartzSeminormFamily_apply] at hstep
  let term : ℕ × ℕ → ℝ := fun q ↦ A q * (1 + ‖y‖) ^ N * Real.exp (2 * Real.pi * R * ‖y‖)
  have hterm_nn : ∀ q : ℕ × ℕ, 0 ≤ term q := fun q ↦ by have := hA_nn q; dsimp [term]; positivity
  have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
      (bumpMulExpSchwartz σ hσ y) ≤ ∑ q ∈ s, term q := by
    refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun q _ ↦ hterm_nn q) fun p hp ↦ ?_
    rw [schwartzSeminormFamily_apply]
    have hpow : (1 + ‖y‖) ^ p.2 ≤ (1 + ‖y‖) ^ N :=
      pow_le_pow_right₀ (by linarith [norm_nonneg y]) (Finset.le_sup (f := Prod.snd) hp)
    have hp_le : A p * (1 + ‖y‖) ^ p.2 * Real.exp (2 * Real.pi * R * ‖y‖) ≤ term p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hA_nn p)) (Real.exp_pos _).le
    exact (hA p y).trans (hp_le.trans (Finset.single_le_sum (fun q _ ↦ hterm_nn q) hp))
  calc SchwartzMap.seminorm ℂ 0 0 (allCoordDiffOp d (bumpMulExpSchwartz σ hσ y))
      ≤ (C : ℝ) * ∑ q ∈ s, term q := by
        simpa only [smul_eq_mul] using hstep.trans (mul_le_mul_of_nonneg_left hsup hC_nn)
    _ = B * (1 + ‖y‖) ^ N * Real.exp (2 * Real.pi * R * ‖y‖) := by
        dsimp only [B, term]; simp only [← Finset.sum_mul, mul_assoc]

private def expKernel {d : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (z : Fin d → ℂ) (w : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d),
    σ ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (z j - (w j : ℂ)) * (ξ j : ℂ))

private def realVec {d : ℕ} (z : Fin d → ℂ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (z j).re

private def imagVec {d : ℕ} (z : Fin d → ℂ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (z j).im

private lemma realVec_ofReal {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    realVec (fun j ↦ (x j : ℂ)) = x := by ext j; simp [realVec]

private lemma imagVec_ofReal {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    imagVec (fun j ↦ (x j : ℂ)) = 0 := by ext j; simp [imagVec]

private lemma realVec_add_I_mul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    realVec (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ)) = x := by ext j; simp [realVec]

private lemma imagVec_add_I_mul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    imagVec (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ)) = y := by ext j; simp [imagVec]

private lemma euclideanSpace_norm_le_sqrt_d_mul {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℂ) (hv : ∀ j : Fin d, ‖v j‖ ≤ ‖z j‖) :
    ‖v‖ ≤ Real.sqrt d * ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖v j‖ ^ 2 ≤ (d : ℝ) * ‖z‖ ^ 2 := by
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin d, ‖z‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((hv j).trans (norm_le_pi_norm z j)) 2
      _ = (d : ℝ) * ‖z‖ ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    ((Real.sqrt_mul (Nat.cast_nonneg d) _).trans (by rw [Real.sqrt_sq (norm_nonneg _)]))

private lemma dist_realVec_le_sqrt_d_mul {d : ℕ} (z z₀ : Fin d → ℂ) :
    dist (realVec z) (realVec z₀) ≤ Real.sqrt d * ‖z - z₀‖ := by
  rw [dist_eq_norm]
  exact euclideanSpace_norm_le_sqrt_d_mul _ (z - z₀) fun j ↦ by
    simpa [realVec] using Complex.abs_re_le_norm ((z - z₀) j)

private lemma norm_imagVec_le_sqrt_d_mul {d : ℕ} (z : Fin d → ℂ) :
    ‖imagVec z‖ ≤ Real.sqrt d * ‖z‖ :=
  euclideanSpace_norm_le_sqrt_d_mul _ z fun j ↦ by
    simpa [imagVec] using Complex.abs_im_le_norm (z j)

private lemma expKernel_eq_fourierInv_bumpMulExp {d : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {R : ℝ}
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R)
    (z : Fin d → ℂ) (w : EuclideanSpace ℝ (Fin d)) :
    expKernel σ z w =
      𝓕⁻ (bumpMulExpSchwartz σ hσ (imagVec z) : EuclideanSpace ℝ (Fin d) → ℂ)
        (realVec z - w) := by
  rw [expKernel, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hinner1 : ⟪ξ, realVec z - w⟫_ℝ = ∑ j : Fin d, ξ j * ((z j).re - w j) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, realVec, dotProduct, mul_comm]
  have hinner2 : ⟪imagVec z, ξ⟫_ℝ = ∑ j : Fin d, (z j).im * ξ j := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, imagVec, dotProduct, mul_comm]
  have hexp_eq : 2 * Real.pi * Complex.I * ∑ j : Fin d, (z j - (w j : ℂ)) * (ξ j : ℂ) =
      (((-2 * Real.pi * ⟪imagVec z, ξ⟫_ℝ : ℝ) : ℂ)) +
        ((2 * Real.pi * ⟪ξ, realVec z - w⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    rw [hinner1, hinner2]; push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [(Complex.re_add_im (z j)).symm]
    calc 2 * (Real.pi : ℂ) * Complex.I *
          ((((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I - (w j : ℂ)) * (ξ j : ℂ))
        = -2 * (Real.pi : ℂ) * ((z j).im : ℂ) * (ξ j : ℂ) +
            2 * (Real.pi : ℂ) * ((ξ j : ℂ) * (((z j).re : ℂ) - (w j : ℂ))) * Complex.I +
            2 * (Real.pi : ℂ) * ((z j).im : ℂ) * (ξ j : ℂ) * (Complex.I ^ 2 + 1) := by ring
      _ = (-2 * (Real.pi : ℂ) * (((z j).im : ℂ) * (ξ j : ℂ))) +
            2 * (Real.pi : ℂ) * ((ξ j : ℂ) * (((z j).re : ℂ) - (w j : ℂ))) * Complex.I := by
          rw [Complex.I_sq]; ring
  have hval : (bumpMulExpSchwartz σ hσ (imagVec z) : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      σ ξ * Complex.exp (((-2 * Real.pi * ⟪imagVec z, ξ⟫_ℝ : ℝ) : ℂ)) := by
    simp [bumpMulExpSchwartz, realInnerCLM, mul_assoc]
  rw [hexp_eq, Complex.exp_add, hval, smul_eq_mul]; ring

private lemma exists_expKernel_bound {d : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {R : ℝ} (hR : 0 ≤ R)
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (z : Fin d → ℂ) (w : EuclideanSpace ℝ (Fin d)),
        ‖expKernel σ z w‖ ≤
          C * (1 + ‖imagVec z‖) ^ N * Real.exp (2 * Real.pi * R * ‖imagVec z‖) *
            invOneAddSqProd d (realVec z - w) := by
  obtain ⟨B, N, hB_nn, hB⟩ := exists_bound_allCoordDiffOp_bumpMulExp σ hR hσ
  let V : ℝ := (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
  refine ⟨V * B, N, by positivity, fun z w ↦ ?_⟩
  obtain ⟨M, -, hpt, hM_le⟩ := eLpNorm_fourierInv_le_of_tsupport_subset hR
    (bumpMulExpSchwartz σ hσ (imagVec z)) (tsupport_bumpMulExpSchwartz_subset σ hσ (imagVec z))
  rw [expKernel_eq_fourierInv_bumpMulExp σ hσ z w]
  refine (hpt (realVec z - w)).trans (mul_le_mul_of_nonneg_right ?_ (invOneAddSqProd_pos d _).le)
  exact (hM_le.trans (mul_le_mul_of_nonneg_left (hB (imagVec z)) ENNReal.toReal_nonneg)).trans_eq
    (by ring)

private lemma norm_two_pi_I : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
  simp [abs_of_pos Real.pi_pos]

private lemma norm_exp_two_pi_I_sum_le {d : ℕ} (z : Fin d → ℂ)
    (w ξ : EuclideanSpace ℝ (Fin d)) {M R : ℝ} (hM : 0 ≤ M)
    (hzw : ∀ j : Fin d, ‖z j - (w j : ℂ)‖ ≤ M) (hξ : ‖ξ‖ ≤ R) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (z j - (w j : ℂ)) * (ξ j : ℂ))‖ ≤
      Real.exp (2 * Real.pi * (d : ℝ) * M * R) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  have hsum_bd : ‖∑ j : Fin d, (z j - (w j : ℂ)) * (ξ j : ℂ)‖ ≤ (d : ℝ) * M * R := by
    calc ‖∑ j : Fin d, (z j - (w j : ℂ)) * (ξ j : ℂ)‖
        ≤ ∑ j : Fin d, ‖(z j - (w j : ℂ)) * (ξ j : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, M * R := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hxj : |ξ j| ≤ R :=
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j : |ξ j| ≤ ‖ξ‖).trans hξ
          exact mul_le_mul (hzw j) hxj (abs_nonneg _) hM
      _ = (d : ℝ) * M * R := by simp [mul_assoc]
  calc (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (z j - (w j : ℂ)) * (ξ j : ℂ)).re
      ≤ ‖2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (z j - (w j : ℂ)) * (ξ j : ℂ)‖ :=
        Complex.re_le_norm _
    _ = 2 * Real.pi * ‖∑ j : Fin d, (z j - (w j : ℂ)) * (ξ j : ℂ)‖ := by
        rw [norm_mul, norm_two_pi_I]
    _ ≤ 2 * Real.pi * ((d : ℝ) * M * R) := by gcongr
    _ = 2 * Real.pi * (d : ℝ) * M * R := by ring

private lemma norm_sub_ofReal_le_of_mem_ball {d : ℕ} {z ζ : Fin d → ℂ}
    {w : EuclideanSpace ℝ (Fin d)} (hζ : ζ ∈ Metric.ball z 1) (j : Fin d) :
    ‖ζ j - (w j : ℂ)‖ ≤ ‖z‖ + 1 + ‖w‖ := by
  have hd : dist ζ z < 1 := Metric.mem_ball.mp hζ
  have hζ_norm : ‖ζ‖ ≤ ‖z‖ + 1 := by
    have h1 := dist_triangle ζ z 0
    rw [dist_zero_right, dist_zero_right] at h1; linarith
  calc ‖ζ j - (w j : ℂ)‖ ≤ ‖ζ j‖ + ‖(w j : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖ζ‖ + ‖w‖ := add_le_add (norm_le_pi_norm ζ j)
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using PiLp.norm_apply_le w j)
    _ ≤ ‖z‖ + 1 + ‖w‖ := by linarith

private lemma expKernel_hasFDerivAt {d : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {R : ℝ} (_hR : 0 ≤ R)
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℂ) :
    HasFDerivAt (fun ζ ↦ expKernel σ ζ w)
      (∑ j : Fin d, ((2 * Real.pi * Complex.I) *
        expKernel (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((ξ j : ℝ) : ℂ)) σ) z w) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) z := by
  let F : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ := fun ζ ξ ↦
    σ ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (ζ j - (w j : ℂ)) * (ξ j : ℂ))
  let F' : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → (Fin d → ℂ) →L[ℂ] ℂ := fun ζ ξ ↦
    ∑ j : Fin d, (F ζ ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ))) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j
  have hF_cont : ∀ ζ, Continuous (F ζ) := fun ζ ↦ by dsimp only [F]; fun_prop
  have hF_int : ∀ ζ, Integrable (F ζ) volume := fun ζ ↦
    (hF_cont ζ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun _ hξ ↦
        hσ (subset_closure fun h0 ↦ hξ (by simp [F, h0])))
  have hF'_cont : Continuous (F' z) := by
    have hc : ∀ j : Fin d, Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (F z ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) :=
      fun j ↦ ((hF_cont z).mul (by fun_prop)).smul continuous_const
    dsimp only [F']; fun_prop
  obtain ⟨C₀, N₀⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn
    σ.continuous.continuousOn
  let B : ℝ := (|C₀| + 1) * (d : ℝ) * (2 * Real.pi * (|R| + 1)) *
    Real.exp (2 * Real.pi * (d : ℝ) * (‖z‖ + 1 + ‖w‖) * R)
  have h_bound : ∀ᵐ ξ ∂volume, ∀ ζ ∈ Metric.ball z 1, ‖F' ζ ξ‖ ≤
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ B) ξ :=
    .of_forall fun ξ ζ hζ ↦ by
      by_cases hξ : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [Set.indicator_of_mem hξ]
        have hξ_norm : ‖ξ‖ ≤ R := by simpa [dist_zero_right] using hξ
        have hF_bd : ‖F ζ ξ‖ ≤
            (|C₀| + 1) * Real.exp (2 * Real.pi * (d : ℝ) * (‖z‖ + 1 + ‖w‖) * R) := by
          dsimp only [F]; rw [norm_mul]
          exact mul_le_mul ((N₀ ξ hξ).trans ((le_abs_self C₀).trans (by linarith)))
            (norm_exp_two_pi_I_sum_le ζ w ξ (by positivity)
              (norm_sub_ofReal_le_of_mem_ball hζ) hξ_norm) (norm_nonneg _) (by positivity)
        calc ‖F' ζ ξ‖
            ≤ ∑ j : Fin d, ‖(F ζ ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ))) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin d, ((|C₀| + 1) *
                Real.exp (2 * Real.pi * (d : ℝ) * (‖z‖ + 1 + ‖w‖) * R)) *
                  (2 * Real.pi * (|R| + 1)) := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, norm_mul, norm_mul (2 * (Real.pi : ℂ) * Complex.I), norm_two_pi_I,
                Complex.norm_real, Real.norm_eq_abs]
              have hpj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                  simpa using norm_le_pi_norm v j
              have hxj : |ξ j| ≤ |R| + 1 :=
                ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j : |ξ j| ≤ ‖ξ‖).trans
                  (hξ_norm.trans (le_abs_self R))).trans (by linarith)
              exact ((mul_le_mul_of_nonneg_left hpj (by positivity)).trans_eq (mul_one _)).trans
                (mul_le_mul hF_bd (by gcongr) (by positivity) (by positivity))
          _ = B := by simp [B]; ring
      · rw [Set.indicator_of_notMem hξ]
        have hσ0 : σ ξ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hσ hm)
        simp [F', F, hσ0, Finset.sum_const_zero]
  have h_bound_int : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun _ ↦ B)) volume :=
    (integrableOn_const (hs := (isCompact_closedBall 0 R).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have h_diff : ∀ᵐ ξ ∂volume, ∀ ζ ∈ Metric.ball z 1, HasFDerivAt (F · ξ) (F' ζ ξ) ζ :=
    .of_forall fun ξ ζ _ ↦ by
      have hlin : HasFDerivAt
          (fun η : Fin d → ℂ ↦ 2 * Real.pi * Complex.I * ∑ j : Fin d, (η j - (w j : ℂ)) * (ξ j : ℂ))
          (∑ j : Fin d, (2 * Real.pi * Complex.I * (ξ j : ℂ)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) ζ := by
        have hsum : HasFDerivAt (fun η : Fin d → ℂ ↦ ∑ j : Fin d, (η j - (w j : ℂ)) * (ξ j : ℂ))
            (∑ j : Fin d, ((ξ j : ℂ)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) ζ :=
          HasFDerivAt.fun_sum fun j _ ↦
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt
              (x := ζ)).sub_const (w j : ℂ)).mul_const (ξ j : ℂ)).congr_fderiv
              (by ext v; simp [mul_comm])
        exact (hsum.const_mul (2 * Real.pi * Complex.I)).congr_fderiv
          (by ext v; simp [Finset.mul_sum, mul_assoc])
      convert (hlin.cexp).const_mul (σ ξ) using 1
      ext v; simp only [F', F, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z zero_lt_one)
    (.of_forall fun ζ ↦ (hF_cont ζ).aestronglyMeasurable) (hF_int z) hF'_cont.aestronglyMeasurable
    h_bound h_bound_int h_diff
  have heq_int : (∫ ξ, F' z ξ) =
      ∑ j : Fin d, ((2 * Real.pi * Complex.I) *
        expKernel (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((ξ j : ℝ) : ℂ)) σ) z w) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j := by
    have hint_j : ∀ j : Fin d, Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (F z ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ))) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j) volume := fun j ↦
      (((hF_cont z).mul (by fun_prop)).smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun _ hξ ↦
          hσ (subset_closure fun h0 ↦ hξ (by simp [F, h0, zero_smul])))
    rw [integral_finset_sum_eq _ fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext v; rw [ContinuousLinearMap.integral_apply (hint_j j) v]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [expKernel, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have htg : (fun u : EuclideanSpace ℝ (Fin d) ↦ ((u j : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj j).hasTemperateGrowth
    change F z ξ * (2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ)) * v j =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ((SchwartzMap.smulLeftCLM ℂ (fun u ↦ ((u j : ℝ) : ℂ)) σ) ξ *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ∑ k : Fin d, (z k - (w k : ℂ)) * (ξ k : ℂ))) * v j
    rw [SchwartzMap.smulLeftCLM_apply_apply htg]; dsimp only [F]; simp only [smul_eq_mul]; ring
  rwa [heq_int] at hmain

private lemma continuous_expKernel {d : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {R : ℝ} (_hR : 0 ≤ R)
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R)
    (z : Fin d → ℂ) : Continuous (expKernel σ z) := by
  refine continuous_iff_continuousAt.mpr fun w ↦ ?_
  let B : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r ξ ↦
    (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun _ ↦ ‖σ ξ‖ * Real.exp (2 * Real.pi * (d : ℝ) * (‖z‖ + r + 1) * R)) ξ
  have hdom : Integrable (B ‖w‖) volume :=
    Integrable.indicator ((σ.integrable.norm).mul_const _) measurableSet_closedBall
  refine continuousAt_of_dominated (bound := B ‖w‖)
    (.of_forall fun u ↦ (by dsimp only [expKernel]; fun_prop : Continuous _).aestronglyMeasurable)
    ?_ hdom (.of_forall fun ξ ↦ by dsimp only [expKernel]; fun_prop)
  filter_upwards [Metric.ball_mem_nhds w zero_lt_one] with u hu
  refine .of_forall fun ξ ↦ ?_
  dsimp only [B]
  by_cases hξ : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · rw [Set.indicator_of_mem hξ, norm_mul]
    have hξ_norm : ‖ξ‖ ≤ R := by simpa [dist_zero_right] using hξ
    refine mul_le_mul_of_nonneg_left
      (norm_exp_two_pi_I_sum_le z u ξ (by positivity) (fun j ↦ ?_) hξ_norm) (norm_nonneg _)
    have hd2 : dist u w < 1 := Metric.mem_ball.mp hu
    have hu_norm : ‖u‖ ≤ ‖w‖ + 1 := by
      have h1 := dist_triangle u w 0
      rw [dist_zero_right, dist_zero_right] at h1; linarith
    calc ‖z j - (u j : ℂ)‖ ≤ ‖z j‖ + ‖(u j : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖u‖ := add_le_add (norm_le_pi_norm z j)
          (by simpa [Complex.norm_real, Real.norm_eq_abs] using PiLp.norm_apply_le u j)
      _ ≤ ‖z‖ + ‖w‖ + 1 := by linarith
  · rw [Set.indicator_of_notMem hξ]
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hσ hm)]

private lemma differentiable_integral_expKernel {d : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hσ : tsupport (σ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    {M_inf : ℝ} (hg_bd : ∀ᵐ w ∂volume, ‖g w‖ ≤ M_inf) :
    Differentiable ℂ
      (fun z : Fin d → ℂ ↦ ∫ w : EuclideanSpace ℝ (Fin d), expKernel σ z w * g w) := by
  intro z₀
  let r : ℝ := if d = 0 then 1 else (Real.sqrt d)⁻¹
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with hd
    · exact zero_lt_one
    · exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)))
  have hr_mul : Real.sqrt d * r ≤ 1 := by
    dsimp only [r]; split_ifs with hd
    · subst hd; simp
    · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))).ne']
  obtain ⟨C₀, N₀, hC₀_nn, hC₀⟩ := exists_expKernel_bound σ hR hσ
  let g_coord : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun j ξ ↦ ((ξ j : ℝ) : ℂ)
  have hg_coord : ∀ j : Fin d, (g_coord j).HasTemperateGrowth := fun j ↦
    Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj j).hasTemperateGrowth
  let σ_coord : Fin d → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun j ↦
    SchwartzMap.smulLeftCLM ℂ (g_coord j) σ
  have hσ_coord : ∀ j : Fin d,
      tsupport (σ_coord j : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 R := fun j ↦
    closure_minimal (fun ξ hξ ↦ hσ (subset_closure fun h0 ↦ hξ (by
      dsimp only [σ_coord]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hg_coord j), h0, smul_zero]))) isClosed_closedBall
  choose Cj Nj hCj_nn hCj using fun j : Fin d ↦ exists_expKernel_bound (σ_coord j) hR (hσ_coord j)
  let N : ℕ := Finset.univ.sup Nj
  let Y₀ : ℝ := Real.sqrt d * (‖z₀‖ + r)
  have hY₀_nn : 0 ≤ Y₀ := by positivity
  let B_deriv : ℝ := (2 * Real.pi * ∑ j : Fin d, Cj j) *
    (1 + Y₀) ^ N * Real.exp (2 * Real.pi * R * Y₀) * 3 ^ d * M_inf
  let F : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ := fun z w ↦ expKernel σ z w * g w
  let F' : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → (Fin d → ℂ) →L[ℂ] ℂ := fun z w ↦
    (∑ j : Fin d, ((2 * Real.pi * Complex.I) * expKernel (σ_coord j) z w) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).smulRight (g w)
  have hF_meas : ∀ z, AEStronglyMeasurable (F z) volume := fun z ↦
    (continuous_expKernel σ hR hσ z).aestronglyMeasurable.mul hg_meas
  have hF_int : Integrable (F z₀) volume := by
    let K₀ : ℝ := C₀ * (1 + ‖imagVec z₀‖) ^ N₀ * Real.exp (2 * Real.pi * R * ‖imagVec z₀‖) * M_inf
    refine ((integrable_invOneAddSqProd d).comp_sub_left (realVec z₀) |>.const_mul K₀).mono'
      (hF_meas z₀) ?_
    filter_upwards [hg_bd] with w hw
    dsimp only [F, Function.comp_apply]; rw [norm_mul]
    exact (mul_le_mul (hC₀ z₀ w) hw (norm_nonneg _)
      (mul_nonneg (by positivity) (invOneAddSqProd_pos d _).le)).trans_eq (by dsimp only [K₀]; ring)
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hL_cont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin d, ((2 * Real.pi * Complex.I) * expKernel (σ_coord j) z₀ w) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j := by
      have hc : ∀ j : Fin d, Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
          ((2 * Real.pi * Complex.I) * expKernel (σ_coord j) z₀ w) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j :=
        fun j ↦ (continuous_const.mul
          (continuous_expKernel (σ_coord j) hR (hσ_coord j) z₀)).smul continuous_const
      fun_prop
    exact (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (Fin d → ℂ) ℂ).continuous₂
      |>.comp_aestronglyMeasurable (hL_cont.aestronglyMeasurable.prodMk hg_meas)
  have h_bound : ∀ᵐ w ∂volume, ∀ z ∈ Metric.ball z₀ r,
      ‖F' z w‖ ≤ B_deriv * invOneAddSqProd d (realVec z₀ - w) := by
    filter_upwards [hg_bd] with w hw z hz
    have hd1 : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hdist_r : dist (realVec z) (realVec z₀) ≤ 1 :=
      (dist_realVec_le_sqrt_d_mul z z₀).trans
        ((mul_le_mul_of_nonneg_left hd1.le (Real.sqrt_nonneg _)).trans hr_mul)
    have him_le : ‖imagVec z‖ ≤ Y₀ := by
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + r := by linarith
      exact (norm_imagVec_le_sqrt_d_mul z).trans
        (mul_le_mul_of_nonneg_left hz_norm (Real.sqrt_nonneg _))
    have hinv_le := invOneAddSqProd_le_three_pow hdist_r w
    dsimp only [F']; rw [ContinuousLinearMap.norm_smulRight_apply]
    have hL_bd : ‖∑ j : Fin d, ((2 * Real.pi * Complex.I) * expKernel (σ_coord j) z w) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j‖ ≤
        (2 * Real.pi * ∑ j : Fin d, Cj j) * (1 + Y₀) ^ N *
          Real.exp (2 * Real.pi * R * Y₀) * 3 ^ d * invOneAddSqProd d (realVec z₀ - w) := by
      calc ‖∑ j : Fin d, ((2 * Real.pi * Complex.I) * expKernel (σ_coord j) z w) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j‖
          ≤ ∑ j : Fin d, ‖((2 * Real.pi * Complex.I) * expKernel (σ_coord j) z w) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, 2 * Real.pi * (Cj j * (1 + Y₀) ^ N *
              Real.exp (2 * Real.pi * R * Y₀) *
              (3 ^ d * invOneAddSqProd d (realVec z₀ - w))) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, norm_mul, norm_two_pi_I]
            have hpj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                simpa using norm_le_pi_norm v j
            have hNj : Nj j ≤ N := Finset.le_sup (f := Nj) (Finset.mem_univ j)
            have hpow : (1 + ‖imagVec z‖) ^ Nj j ≤ (1 + Y₀) ^ N :=
              (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
                (pow_le_pow_right₀ (by linarith) hNj)
            have hexp :
                Real.exp (2 * Real.pi * R * ‖imagVec z‖) ≤ Real.exp (2 * Real.pi * R * Y₀) :=
              Real.exp_le_exp.mpr (by gcongr)
            have hCj0 := hCj_nn j
            have hinv0 := (invOneAddSqProd_pos d (realVec z - w)).le
            have hinv0' := (invOneAddSqProd_pos d (realVec z₀ - w)).le
            have hKbd : ‖expKernel (σ_coord j) z w‖ ≤
                Cj j * (1 + Y₀) ^ N * Real.exp (2 * Real.pi * R * Y₀) *
                  (3 ^ d * invOneAddSqProd d (realVec z₀ - w)) :=
              (hCj j z w).trans (mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left hpow hCj0) hexp (Real.exp_pos _).le
                  (by positivity))
                hinv_le hinv0 (by positivity))
            exact ((mul_le_mul_of_nonneg_left hpj (by positivity)).trans_eq (mul_one _)).trans
              (mul_le_mul_of_nonneg_left hKbd (by positivity))
        _ = (2 * Real.pi * ∑ j : Fin d, Cj j) * (1 + Y₀) ^ N *
              Real.exp (2 * Real.pi * R * Y₀) * 3 ^ d * invOneAddSqProd d (realVec z₀ - w) := by
            simp only [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
    have hsum_nn : 0 ≤ ∑ j : Fin d, Cj j := Finset.sum_nonneg fun j _ ↦ hCj_nn j
    exact (mul_le_mul hL_bd hw (norm_nonneg _)
      (mul_nonneg (by positivity) (invOneAddSqProd_pos d _).le)).trans_eq
      (by dsimp only [B_deriv]; ring)
  have h_bound_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      B_deriv * invOneAddSqProd d (realVec z₀ - w)) volume :=
    ((integrable_invOneAddSqProd d).comp_sub_left (realVec z₀)).const_mul B_deriv
  have h_diff : ∀ᵐ w ∂volume, ∀ z ∈ Metric.ball z₀ r, HasFDerivAt (F · w) (F' z w) z :=
    .of_forall fun w z _ ↦ by
      convert (expKernel_hasFDerivAt σ hR hσ w z).mul_const (g w) using 1
      ext v
      simp [F', σ_coord, g_coord, ContinuousLinearMap.smulRight_apply, Finset.mul_sum,
        mul_comm, mul_left_comm, mul_assoc]
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z₀ hr_pos)
    (.of_forall hF_meas) hF_int hF'_meas h_bound h_bound_int h_diff).differentiableAt

private lemma eqOn_of_eq_on_realVec {d : ℕ} {G₁ G₂ : (Fin d → ℂ) → ℂ}
    (hG₁ : Differentiable ℂ G₁) (hG₂ : Differentiable ℂ G₂)
    (hreal : ∀ x : EuclideanSpace ℝ (Fin d), G₁ (fun j ↦ (x j : ℂ)) = G₂ (fun j ↦ (x j : ℂ)))
    (z : Fin d → ℂ) : G₁ z = G₂ z := by
  let x : Fin d → ℝ := fun j ↦ (z j).re
  let y : Fin d → ℝ := fun j ↦ (z j).im
  let φ₁ : ℂ → ℂ := fun ζ ↦ G₁ (fun j ↦ (x j : ℂ) + ζ * (y j : ℂ))
  let φ₂ : ℂ → ℂ := fun ζ ↦ G₂ (fun j ↦ (x j : ℂ) + ζ * (y j : ℂ))
  have harg : Differentiable ℂ (fun ζ : ℂ ↦ fun j : Fin d ↦ (x j : ℂ) + ζ * (y j : ℂ)) :=
    differentiable_pi.mpr fun _ ↦
      (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  have hφ_real : ∀ t : ℝ, φ₁ (t : ℂ) = φ₂ (t : ℂ) := fun t ↦ by
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ x j + t * y j
    have hu : (fun j : Fin d ↦ (x j : ℂ) + (t : ℂ) * (y j : ℂ)) = fun j ↦ (u j : ℂ) := by
      ext j; simp [u]
    dsimp only [φ₁, φ₂]; rw [hu]; exact hreal u
  have ht : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ))
      Filter.atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_ofReal.tendsto 0).comp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ ↦ one_div _),
      Filter.Eventually.of_forall fun _ ↦ by simp [Nat.cast_add_one_ne_zero]⟩
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), φ₁ ζ = φ₂ ζ :=
    ht.frequently (Filter.Frequently.of_forall fun n ↦ hφ_real ((n + 1 : ℝ)⁻¹))
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun ζ _ ↦ (hG₁.comp harg).analyticAt ζ) (fun ζ _ ↦ (hG₂.comp harg).analyticAt ζ)
    isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ Complex.I)
  have hz_eq : (fun j : Fin d ↦ (x j : ℂ) + Complex.I * (y j : ℂ)) = z := by
    ext j; have h := Complex.re_add_im (z j); dsimp only [x, y]; linear_combination h
  simpa [φ₁, φ₂, hz_eq] using heq

private noncomputable def bumpSchwartz {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r R : ℝ} (hr : 0 < r) (hR : r < R) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let b : ContDiffBump x₀ := ⟨r, R, hr, hR⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private lemma bumpSchwartz_apply {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (x : EuclideanSpace ℝ (Fin d)) :
    bumpSchwartz x₀ hr hR x = ((({ rIn := r, rOut := R, rIn_pos := hr, rIn_lt_rOut := hR } :
      ContDiffBump x₀) x : ℝ) : ℂ) := by
  let b : ContDiffBump x₀ := ⟨r, R, hr, hR⟩
  exact HasCompactSupport.toSchwartzMap_toFun
    (b.hasCompactSupport.comp_left Complex.ofReal_zero) _ x

private lemma tsupport_bumpSchwartz_subset {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    tsupport (bumpSchwartz x₀ hr hR : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall x₀ R := by
  let b : ContDiffBump x₀ := ⟨r, R, hr, hR⟩
  refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_closedBall
  have hmem : ξ ∈ tsupport (b : EuclideanSpace ℝ (Fin d) → ℝ) :=
    subset_closure fun h0 ↦ hξ (by rw [bumpSchwartz_apply]; simp [b, h0])
  rwa [b.tsupport_eq] at hmem

private lemma tsupport_bumpSchwartz_sub_one_subset {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    tsupport ((bumpSchwartz x₀ hr hR : EuclideanSpace ℝ (Fin d) → ℂ) - 1) ⊆ (ball x₀ r)ᶜ := by
  let b : ContDiffBump x₀ := ⟨r, R, hr, hR⟩
  refine closure_minimal (fun ξ hξ hball ↦ hξ ?_) isOpen_ball.isClosed_compl
  change bumpSchwartz x₀ hr hR ξ - (1 : ℂ) = 0
  rw [bumpSchwartz_apply]
  simp [b, b.one_of_mem_closedBall (ball_subset_closedBall hball)]

end ForwardHelpers

/-! ### 3. Forward Multivariate $L^p$ Paley–Wiener Extension -/

/-- **Forward multivariate $L^p$ Paley–Wiener extension**: for `d : ℕ`, `1 ≤ p ≤ ∞`, `t ≥ 0`, and
`f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))` whose tempered distributional Fourier
transform vanishes outside `Metric.closedBall 0 (t / (2 * Real.pi))`, there exists an entire
function `G : (Fin d → ℂ) → ℂ` satisfying `Complex.HasExpTypeOnBand t G` whose restriction to
`EuclideanSpace ℝ (Fin d)` agrees almost everywhere with `f`. -/
theorem exists_entire_hasExpTypeOnBand_of_isVanishingOn_fourier {d : ℕ} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
      𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (t / (2 * Real.pi)))ᶜ) :
    ∃ G : (Fin d → ℂ) → ℂ, HasExpTypeOnBand t G ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, f x = G (fun j ↦ (x j : ℂ))) := by
  let R₀ : ℝ := t / (2 * Real.pi)
  have hR₀ : 0 ≤ R₀ := by positivity
  have hf₁ : IsVanishingOn (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
      𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (closedBall 0 (R₀ + 1))ᶜ :=
    hf.mono (Set.compl_subset_compl.mpr (closedBall_subset_closedBall (by linarith)))
  obtain ⟨_, -, hbern⟩ :=
    TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier (E := EuclideanSpace ℝ (Fin d))
      (F := ℂ) (p := p) (q := ∞) le_top
  obtain ⟨g, hfg_distr, _⟩ := hbern (by linarith : 0 < R₀ + 1) f hf₁
  have hg_meas : AEStronglyMeasurable (g : EuclideanSpace ℝ (Fin d) → ℂ) volume :=
    Lp.aestronglyMeasurable g
  have hg_bd : ∀ᵐ w ∂volume, ‖(g : EuclideanSpace ℝ (Fin d) → ℂ) w‖ ≤ ‖g‖ := by
    have h1 : ∀ᵐ w ∂volume, ‖(g : EuclideanSpace ℝ (Fin d) → ℂ) w‖ₑ ≤
        eLpNormEssSup (g : EuclideanSpace ℝ (Fin d) → ℂ) volume :=
      MeasureTheory.ae_le_eLpNormEssSup
    have h2 : eLpNormEssSup (g : EuclideanSpace ℝ (Fin d) → ℂ) volume = ‖g‖ₑ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), Lp.eNorm_def]
    filter_upwards [h1] with w hw
    rw [h2] at hw; exact ENNReal.toReal_mono ENNReal.coe_ne_top hw
  let cutoffOf : ∀ {δ : ℝ}, 0 < δ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun {δ} hδ ↦
    bumpSchwartz (0 : EuclideanSpace ℝ (Fin d)) (by linarith [hR₀, hδ])
      (by linarith [hδ] : R₀ + δ / 4 < R₀ + δ / 2)
  have hcutoff_tsupp : ∀ {δ : ℝ} (hδ : 0 < δ),
      tsupport (cutoffOf hδ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedBall 0 (R₀ + δ) := fun hδ ↦
    (tsupport_bumpSchwartz_subset _ _ _).trans (closedBall_subset_closedBall (by linarith [hδ]))
  have hcutoff_sub_one : ∀ {δ : ℝ} (hδ : 0 < δ),
      tsupport ((cutoffOf hδ : EuclideanSpace ℝ (Fin d) → ℂ) - 1) ⊆ (closedBall 0 R₀)ᶜ := fun hδ ↦
    (tsupport_bumpSchwartz_sub_one_subset _ _ _).trans
      (Set.compl_subset_compl.mpr (closedBall_subset_ball (by linarith [hδ])))
  let GOf : ∀ {δ : ℝ}, 0 < δ → (Fin d → ℂ) → ℂ := fun {δ} hδ z ↦
    ∫ w : EuclideanSpace ℝ (Fin d),
      expKernel (cutoffOf hδ) z w * (g : EuclideanSpace ℝ (Fin d) → ℂ) w
  have hGOf_diff : ∀ {δ : ℝ} (hδ : 0 < δ), Differentiable ℂ (GOf hδ) := fun {δ} hδ ↦
    differentiable_integral_expKernel (cutoffOf hδ) (by linarith [hδ]) (hcutoff_tsupp hδ)
      hg_meas hg_bd
  have hGOf_ae : ∀ {δ : ℝ} (hδ : 0 < δ),
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, f x = GOf hδ (fun j ↦ (x j : ℂ))) := by
    intro δ hδ
    have hmult : TemperedDistribution.fourierMultiplierCLM ℂ
        (cutoffOf hδ : EuclideanSpace ℝ (Fin d) → ℂ)
        (g : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = (g : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
      rw [← hfg_distr]
      exact TemperedDistribution.fourierMultiplierCLM_eq_self_of_isVanishingOn hf
        (cutoffOf hδ).hasTemperateGrowth (hcutoff_sub_one hδ)
    have hloc : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        GOf hδ (fun j ↦ (x j : ℂ))) volume :=
      ((hGOf_diff hδ).continuous.comp (continuous_pi fun j ↦
        Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)).locallyIntegrable
    have hae_g : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin d) ↦ GOf hδ (fun j ↦ (x j : ℂ)) := by
      refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq g hloc fun φ ↦ ?_
      rw [← hmult, TemperedDistribution.fourierMultiplierCLM_toTemperedDistribution_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [GOf]; rw [MeasureTheory.convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; congr 1
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          𝓕⁻ (cutoffOf hδ : EuclideanSpace ℝ (Fin d) → ℂ) u *
            (g : EuclideanSpace ℝ (Fin d) → ℂ) (x - u)) volume x]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [sub_sub_cancel]
      rw [expKernel_eq_fourierInv_bumpMulExp (cutoffOf hδ) (hcutoff_tsupp hδ),
        realVec_ofReal, imagVec_ofReal]
      exact congrArg
        (fun h : EuclideanSpace ℝ (Fin d) → ℂ ↦
          𝓕⁻ h (x - w) * (g : EuclideanSpace ℝ (Fin d) → ℂ) w)
        (funext fun ξ ↦ by simp [bumpMulExpSchwartz, realInnerCLM])
    have hae_fg : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        (g : EuclideanSpace ℝ (Fin d) → ℂ) :=
      MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq f
        ((Lp.memLp g).locallyIntegrable le_top) fun φ ↦ by
          rw [hfg_distr, Lp.toTemperedDistribution_apply]
    exact hae_fg.trans hae_g
  let G : (Fin d → ℂ) → ℂ := GOf zero_lt_one
  have hG_diff : Differentiable ℂ G := hGOf_diff zero_lt_one
  have hGOf_eq : ∀ {δ : ℝ} (hδ : 0 < δ) (z : Fin d → ℂ), GOf hδ z = G z := fun {δ} hδ z ↦ by
    refine eqOn_of_eq_on_realVec (hGOf_diff hδ) hG_diff (fun x ↦ ?_) z
    have hcont1 : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ GOf hδ (fun j ↦ (u j : ℂ)) :=
      (hGOf_diff hδ).continuous.comp (continuous_pi fun j ↦
        Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)
    have hcont2 : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ G (fun j ↦ (u j : ℂ)) :=
      hG_diff.continuous.comp (continuous_pi fun j ↦
        Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)
    have hae_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦ GOf hδ (fun j ↦ (u j : ℂ))) =ᵐ[volume]
        (fun u : EuclideanSpace ℝ (Fin d) ↦ G (fun j ↦ (u j : ℂ))) := by
      filter_upwards [hGOf_ae hδ, hGOf_ae zero_lt_one] with u hu1 hu2
      exact hu1.symm.trans hu2
    exact congrFun ((hcont1.ae_eq_iff_eq volume hcont2).mp hae_eq) x
  refine ⟨G, ⟨hG_diff, fun ε hε ↦ ?_⟩, hGOf_ae zero_lt_one⟩
  let δ : ℝ := ε / (4 * Real.pi)
  have hδ : 0 < δ := by positivity
  obtain ⟨C₀, N, hC₀_nn, hC₀⟩ := exists_expKernel_bound (cutoffOf hδ) (by linarith [hδ])
    (hcutoff_tsupp hδ)
  let I₀ : ℝ := ∫ w : EuclideanSpace ℝ (Fin d), invOneAddSqProd d w
  let α : ℝ := ε / 2
  have hα : 0 < α := by positivity
  let M_poly : ℝ := (Nat.factorial N : ℝ) * (max 1 α⁻¹) ^ N * Real.exp α
  have hpoly_bd : ∀ y : EuclideanSpace ℝ (Fin d),
      (1 + ‖y‖) ^ N ≤ M_poly * Real.exp (α * ‖y‖) := fun y ↦ by
    have hpow := Real.pow_div_factorial_le_exp (α * (1 + ‖y‖)) (by positivity) N
    have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have h2 : (α * (1 + ‖y‖)) ^ N ≤ (Nat.factorial N : ℝ) * Real.exp (α * (1 + ‖y‖)) := by
      simpa [mul_comm] using (div_le_iff₀ hfac_pos).mp hpow
    have hα_inv : 1 ≤ max 1 α⁻¹ * α :=
      (inv_mul_cancel₀ hα.ne').symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hα.le)
    have h3 : (1 + ‖y‖) ^ N ≤ (max 1 α⁻¹) ^ N * (α * (1 + ‖y‖)) ^ N := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ N
      exact ((one_mul (1 + ‖y‖)).symm.trans_le
        (mul_le_mul_of_nonneg_right hα_inv (by positivity))).trans_eq (by ring)
    exact (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
      (by dsimp only [M_poly]; rw [mul_add, mul_one, Real.exp_add]; ring)
  let C : ℝ := (C₀ + 1) * M_poly * (‖g‖ + 1) * max I₀ 1
  refine ⟨C, by positivity, fun x y ↦ ?_⟩
  let z : Fin d → ℂ := fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ)
  rw [← hGOf_eq hδ z]; dsimp only [GOf]
  have h_ae_bd : ∀ᵐ w ∂volume,
      ‖expKernel (cutoffOf hδ) z w * (g : EuclideanSpace ℝ (Fin d) → ℂ) w‖ ≤
        ((C₀ + 1) * M_poly * (‖g‖ + 1) * Real.exp ((t + ε) * ‖y‖)) *
          invOneAddSqProd d (x - w) := by
    filter_upwards [hg_bd] with w hw
    rw [norm_mul]
    have hKz := hC₀ z w
    rw [realVec_add_I_mul, imagVec_add_I_mul] at hKz
    have hexp_comb : Real.exp (2 * Real.pi * (R₀ + δ) * ‖y‖) * Real.exp (α * ‖y‖) =
        Real.exp ((t + ε) * ‖y‖) := by
      rw [← Real.exp_add]; congr 1; dsimp only [R₀, δ, α]
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi_ne]; ring
    have h1 := mul_le_mul hKz hw (norm_nonneg _)
      (mul_nonneg (by positivity) (invOneAddSqProd_pos d _).le)
    have hinv_nn := (invOneAddSqProd_pos d (x - w)).le
    have h2 : C₀ * (1 + ‖y‖) ^ N * Real.exp (2 * Real.pi * (R₀ + δ) * ‖y‖) *
          invOneAddSqProd d (x - w) * ‖g‖ ≤
        (C₀ + 1) * (M_poly * Real.exp (α * ‖y‖)) * Real.exp (2 * Real.pi * (R₀ + δ) * ‖y‖) *
          invOneAddSqProd d (x - w) * (‖g‖ + 1) := by
      gcongr
      · linarith
      · exact hpoly_bd y
      · linarith
    exact (h1.trans h2).trans_eq (by rw [← hexp_comb]; ring)
  have hint_lhs : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      expKernel (cutoffOf hδ) z w * (g : EuclideanSpace ℝ (Fin d) → ℂ) w) volume :=
    (continuous_expKernel (cutoffOf hδ) (by linarith [hδ])
      (hcutoff_tsupp hδ) z).aestronglyMeasurable.mul hg_meas
  have hint_rhs : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ((C₀ + 1) * M_poly * (‖g‖ + 1) * Real.exp ((t + ε) * ‖y‖)) *
        invOneAddSqProd d (x - w)) volume :=
    ((integrable_invOneAddSqProd d).comp_sub_left x).const_mul _
  have h_ae_bd' : ∀ᵐ w ∂volume,
      ‖‖expKernel (cutoffOf hδ) z w * (g : EuclideanSpace ℝ (Fin d) → ℂ) w‖‖ ≤
        ((C₀ + 1) * M_poly * (‖g‖ + 1) * Real.exp ((t + ε) * ‖y‖)) *
          invOneAddSqProd d (x - w) := by
    filter_upwards [h_ae_bd] with w hw; simpa [Real.norm_of_nonneg (norm_nonneg _)] using hw
  calc ‖∫ w : EuclideanSpace ℝ (Fin d),
          expKernel (cutoffOf hδ) z w * (g : EuclideanSpace ℝ (Fin d) → ℂ) w‖
      ≤ ∫ w : EuclideanSpace ℝ (Fin d),
          ((C₀ + 1) * M_poly * (‖g‖ + 1) * Real.exp ((t + ε) * ‖y‖)) *
            invOneAddSqProd d (x - w) :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono_ae (hint_rhs.mono' hint_lhs.norm h_ae_bd') hint_rhs h_ae_bd)
    _ = ((C₀ + 1) * M_poly * (‖g‖ + 1) * Real.exp ((t + ε) * ‖y‖)) * I₀ := by
        rw [integral_const_mul, integral_sub_left_eq_self (invOneAddSqProd d) volume x]
    _ ≤ C * Real.exp ((t + ε) * ‖y‖) :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans_eq
          (by dsimp only [C]; ring)

/-! ### 4. Proved One-Dimensional `L²(ℝ)` Base Case -/

section OneDimHelpers

private noncomputable def realEquivFin1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma measurePreserving_realEquivFin1 : MeasurePreserving realEquivFin1 volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm

private lemma realEquivFin1_apply (u : ℝ) : (realEquivFin1 u) 0 = u := rfl

private lemma realEquivFin1_norm (u : ℝ) : ‖realEquivFin1 u‖ = |u| := by
  have hsq : ‖realEquivFin1 u‖ ^ 2 = |u| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [realEquivFin1_apply, sq_abs]
  nlinarith [norm_nonneg (realEquivFin1 u), abs_nonneg u]

end OneDimHelpers

/-- **Proved 1D `L²` base case of the converse Paley–Wiener theorem**: for `d = 1`, `p = 2`, and
`t ≥ 0`, if `G : (Fin 1 → ℂ) → ℂ` is entire with `‖G (x + i y)‖ ≤ C * Real.exp (t * ‖y‖)` and
agrees almost everywhere on `EuclideanSpace ℝ (Fin 1)` with `f : Lp ℂ 2 volume`, then the
tempered Fourier transform `𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))` vanishes outside
`Metric.closedBall 0 (t / (2 * Real.pi))`. -/
theorem isVanishingOn_fourier_real_L2_of_exp_bound {t C : ℝ} (ht : 0 ≤ t)
    {G : (Fin 1 → ℂ) → ℂ} (hG_diff : Differentiable ℂ G)
    (hG_bd : ∀ x y : EuclideanSpace ℝ (Fin 1),
      ‖G (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ))‖ ≤ C * Real.exp (t * ‖y‖))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (hfG : ∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume, f x = G (fun j ↦ (x j : ℂ))) :
    IsVanishingOn (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) :
      𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (t / (2 * Real.pi)))ᶜ := by
  let e1 := realEquivFin1
  have hmp : MeasurePreserving e1 volume volume := measurePreserving_realEquivFin1
  let G₁ : ℂ → ℂ := fun z ↦ G (fun _ ↦ z)
  have hG₁_diff : Differentiable ℂ G₁ :=
    hG_diff.comp (differentiable_pi.mpr fun _ ↦ differentiable_id)
  have hG₁_bd : ∀ z : ℂ, ‖G₁ z‖ ≤ C * Real.exp (t * |z.im|) := fun z ↦ by
    have harg : (fun j : Fin 1 ↦ ((e1 z.re) j : ℂ) + Complex.I * ((e1 z.im) j : ℂ)) =
        fun _ ↦ z := by
      ext j; rw [Subsingleton.elim j 0, realEquivFin1_apply, realEquivFin1_apply]
      linear_combination Complex.re_add_im z
    have hbd := hG_bd (e1 z.re) (e1 z.im)
    rw [harg, realEquivFin1_norm] at hbd; exact hbd
  let f₁_fun : ℝ → ℂ := fun u ↦ f (e1 u)
  have hf₁_mem : MemLp f₁_fun 2 volume := (Lp.memLp f).comp_measurePreserving hmp
  have hf₁G₁ : f₁_fun =ᵐ[volume] fun u : ℝ ↦ G₁ (u : ℂ) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hfG
  have hbl_f₁ : MeasureTheory.IsBandLimited t f₁_fun :=
    (MeasureTheory.isBandLimited_of_differentiable_exp_bound ht hG₁_diff
      (hf₁_mem.ae_eq hf₁G₁) hG₁_bd).of_ae_eq hf₁G₁.symm
  let f₁Lp : Lp ℂ 2 (volume : Measure ℝ) := hf₁_mem.toLp f₁_fun
  have hvan_1d : ∀ᵐ ω ∂(volume : Measure ℝ), t / (2 * Real.pi) < |ω| → (𝓕 f₁Lp) ω = 0 := by
    have hbp := (MeasureTheory.isBandLimited_iff_lp hf₁_mem).mp hbl_f₁
    rw [MeasureTheory.Lp.isBandLimited_iff, MeasureTheory.Lp.bochnerPlancherelEquiv_def,
      LinearIsometryEquiv.trans_apply] at hbp
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hc_ne : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero hpi_ne
    let D := MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc_ne
      ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) f₁Lp)
    have hdil : (D : ℝ → ℂ) =ᵐ[volume] fun ξ ↦
        (|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          (𝓕 f₁Lp) ((2 * Real.pi)⁻¹ • ξ) :=
      MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ)
        (2 * Real.pi)⁻¹ hc_ne (𝓕 f₁Lp)
    have hbp_scaled :
        ∀ᵐ ω ∂(volume : Measure ℝ), t < ‖(2 * Real.pi) * ω‖ → D ((2 * Real.pi) * ω) = 0 := by
      rw [ae_iff, show {ω : ℝ | ¬ (t < ‖(2 * Real.pi) * ω‖ → D ((2 * Real.pi) * ω) = 0)} =
        (fun ω : ℝ ↦ (2 * Real.pi) * ω) ⁻¹' {ξ : ℝ | ¬ (t < ‖ξ‖ → D ξ = 0)} from rfl,
        Real.volume_preimage_mul_left hpi_ne, ae_iff.mp hbp, mul_zero]
    let c₀ : ℝ := |(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2)
    have hc₀ : c₀ ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hc_ne) _).ne'
    have hdil_scaled :
        ∀ᵐ ω ∂(volume : Measure ℝ), D ((2 * Real.pi) * ω) = c₀ • (𝓕 f₁Lp) ω := by
      have hpre : {ω : ℝ | D ((2 * Real.pi) * ω) ≠ c₀ • (𝓕 f₁Lp) ω} =
          (fun ω : ℝ ↦ (2 * Real.pi) * ω) ⁻¹'
            {ξ : ℝ | D ξ ≠ c₀ • (𝓕 f₁Lp) ((2 * Real.pi)⁻¹ • ξ)} := by
        ext ω
        have hmul : ((2 * Real.pi)⁻¹ : ℝ) • ((2 * Real.pi) * ω) = ω := by
          rw [smul_eq_mul, inv_mul_cancel_left₀ hpi_ne]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmul]
      rw [ae_iff, hpre, Real.volume_preimage_mul_left hpi_ne, ae_iff.mp hdil, mul_zero]
    filter_upwards [hbp_scaled, hdil_scaled] with ω h1 h2 hlt
    have hlt' : t < ‖(2 * Real.pi) * ω‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      exact (div_lt_iff₀' Real.two_pi_pos).mp hlt
    exact (smul_eq_zero.mp (h2 ▸ h1 hlt')).resolve_left hc₀
  intro φ hφ
  change (f : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) (𝓕 φ) = 0
  rw [Lp.toTemperedDistribution_apply, (hmp.integral_comp e1.measurableEmbedding _).symm]
  let ι : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toEquiv := e1.toEquiv, map_add' := fun _ _ ↦ by ext j; fin_cases j; rfl,
      map_smul' := fun _ _ ↦ by ext j; fin_cases j; rfl, norm_map' := realEquivFin1_norm }
  let φ₁ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ι.toContinuousLinearEquiv φ
  have hφ₁_apply : ∀ v : ℝ, φ₁ v = φ (e1 v) := fun _ ↦ rfl
  have hφ₁_fourier : ∀ u : ℝ, (𝓕 φ) (e1 u) = (𝓕 φ₁) u := fun u ↦ by
    simp only [SchwartzMap.fourier_coe]
    rw [Real.fourier_eq', Real.fourier_eq',
      ← hmp.integral_comp e1.measurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp (((-2 * Real.pi * ⟪x, e1 u⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ x)]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    have hinner1 : ⟪e1 v, e1 u⟫_ℝ = v * u := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one,
        star_trivial, e1, realEquivFin1_apply]; ring
    have hinner2 : ⟪v, u⟫_ℝ = v * u := by simp [mul_comm]
    dsimp only [Function.comp_apply]; simp only [hinner1, hinner2, hφ₁_apply]
  have hint_eq : (∫ u : ℝ, (𝓕 φ) (e1 u) • f (e1 u)) = ∫ ω : ℝ, φ₁ ω • (𝓕 f₁Lp) ω := by
    have h1 : (∫ u : ℝ, (𝓕 φ) (e1 u) • f (e1 u)) = ∫ u : ℝ, (𝓕 φ₁) u • f₁Lp u := by
      refine integral_congr_ae ?_
      filter_upwards [hf₁_mem.coeFn_toLp] with u hu; rw [hφ₁_fourier u, hu]
    rw [h1]
    let ψ : ℝ → ℂ := fun u ↦ star ((𝓕 φ₁) u)
    have hψ_int : Integrable ψ volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (SchwartzMap.integrable (𝓕 φ₁))
    have hψ_mem : MemLp ψ 2 volume := MemLp.star (SchwartzMap.memLp (𝓕 φ₁) 2 (by norm_num))
    have hFψ : ∀ ω : ℝ, 𝓕 ψ ω = star (φ₁ ω) := fun ω ↦ by
      have hconj : 𝓕 ψ ω = star (𝓕⁻ ((𝓕 φ₁ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ω) := by
        rw [Real.fourier_eq', Real.fourierInv_eq']
        simp only [← starRingEnd_apply, ← integral_conj]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        simp only [ψ, smul_eq_mul, map_mul]
        rw [← Complex.exp_conj, starRingEnd_apply]; congr 2; rw [← starRingEnd_apply]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hconj, ← SchwartzMap.fourierInv_coe (𝓕 φ₁), FourierTransform.fourierInv_fourier_eq]
    have hplan := (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map (hψ_mem.toLp ψ) f₁Lp
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hplan
    have hlhs : (∫ ω : ℝ, inner ℂ (((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) (hψ_mem.toLp ψ)) ω)
        (((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) f₁Lp) ω)) =
        ∫ ω : ℝ, φ₁ ω • (𝓕 f₁Lp) ω := by
      refine integral_congr_ae ?_
      filter_upwards [hψ_int.coeFn_fourier_toLp hψ_mem] with ω hω
      change inner ℂ ((𝓕 (hψ_mem.toLp ψ)) ω) ((𝓕 f₁Lp) ω) = φ₁ ω • (𝓕 f₁Lp) ω
      rw [hω, hFψ ω, RCLike.inner_apply, starRingEnd_apply, star_star, smul_eq_mul, mul_comm]
    have hrhs : (∫ u : ℝ, inner ℂ ((hψ_mem.toLp ψ) u) (f₁Lp u)) =
        ∫ u : ℝ, (𝓕 φ₁) u • f₁Lp u := by
      refine integral_congr_ae ?_
      filter_upwards [hψ_mem.coeFn_toLp] with u hu
      rw [hu, RCLike.inner_apply, starRingEnd_apply]; simp [ψ, smul_eq_mul, mul_comm]
    rw [← hrhs, ← hlhs, hplan]
  rw [hint_eq]; refine integral_eq_zero_of_ae ?_
  filter_upwards [hvan_1d] with ω hω
  by_cases hle : |ω| ≤ t / (2 * Real.pi)
  · have hmem : e1 ω ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (t / (2 * Real.pi)) := by
      rw [Metric.mem_closedBall, dist_zero_right, realEquivFin1_norm]; exact hle
    have hφ0 : φ (e1 ω) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hφ hm hmem
    simp [hφ₁_apply, hφ0]
  · push Not at hle; simp [hω hle]

/-! ### 5. Sharpness Witness: Gaussian Non-Bandlimitedness -/

/-- **Sharpness witness**: on `EuclideanSpace ℝ (Fin 1)`, the Gaussian
`x ↦ Real.exp (-Real.pi * (x 0) ^ 2)` belongs to `L²`, extends to the entire function
`z ↦ Complex.exp (-Real.pi * (z 0) ^ 2)` on `Fin 1 → ℂ` (of order `2`, hence infinite
exponential type), and its tempered Fourier transform fails to vanish outside
`Metric.closedBall 0 R` for every `R : ℝ`. -/
theorem not_isVanishingOn_fourier_gaussian_real :
    ∃ (G : (Fin 1 → ℂ) → ℂ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
      Differentiable ℂ G ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume, f x = G (fun j ↦ (x j : ℂ))) ∧
      ∀ R : ℝ, ¬ IsVanishingOn (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) :
        𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ := by
  let G : (Fin 1 → ℂ) → ℂ := fun z ↦ Complex.exp (-(Real.pi : ℂ) * (z 0) ^ 2)
  let gFun : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ G (fun j ↦ (x j : ℂ))
  have hg_eq : gFun = fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((Real.exp (-Real.pi * (x 0) ^ 2) : ℝ) : ℂ) := by ext x; simp [gFun, G, Complex.ofReal_exp]
  let e1 := realEquivFin1
  have hmp : MeasurePreserving e1 volume volume := measurePreserving_realEquivFin1
  have hg_int : Integrable gFun volume := by
    rw [hg_eq, ← hmp.integrable_comp_emb e1.measurableEmbedding]
    exact (integrable_exp_neg_mul_sq Real.pi_pos).ofReal.congr
      (.of_forall fun t ↦ by simp [Function.comp_apply, e1, realEquivFin1_apply])
  have hg_mem : MemLp gFun 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr ?_
    rw [hg_eq]
    have hsq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ‖((Real.exp (-Real.pi * (x 0) ^ 2) : ℝ) : ℂ)‖ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(2 * Real.pi) * (x 0) ^ 2) := by
      ext x; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [hsq, ← hmp.integrable_comp_emb e1.measurableEmbedding]
    exact (integrable_exp_neg_mul_sq Real.two_pi_pos).congr
      (.of_forall fun t ↦ by simp [Function.comp_apply, e1, realEquivFin1_apply])
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := hg_mem.toLp gFun
  refine ⟨G, f, by dsimp only [G]; fun_prop, hg_mem.coeFn_toLp, fun R hvan ↦ ?_⟩
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ max R 0 + 2
  let φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    bumpSchwartz ξ₀ (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  have hφ_tsupp : tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℂ) ⊆ (closedBall 0 R)ᶜ := by
    refine (tsupport_bumpSchwartz_subset _ _ _).trans fun ξ hmem hcb ↦ ?_
    have hd1 : dist ξ ξ₀ ≤ 1 := by simpa using hmem
    have hd0 : dist ξ 0 ≤ R := by simpa using hcb
    have hξ₀_sq : ‖ξ₀‖ ^ 2 = (max R 0 + 2) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [ξ₀]
    have hξ₀ : ‖ξ₀‖ = max R 0 + 2 := by
      nlinarith [norm_nonneg ξ₀, (by positivity : (0 : ℝ) ≤ max R 0 + 2)]
    have htri := dist_triangle ξ₀ ξ 0
    rw [dist_zero_right, dist_comm ξ₀ ξ] at htri
    linarith [le_max_left R 0]
  have hzero := hvan φ hφ_tsupp
  rw [MeasureTheory.Lp.fourier_toTemperedDistribution_apply f hg_int hg_mem.coeFn_toLp] at hzero
  have hfg_fourier : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      𝓕 gFun ξ = ((Real.exp (-Real.pi * (ξ 0) ^ 2) : ℝ) : ℂ) := fun ξ ↦ by
    rw [hg_eq, Real.fourier_eq',
      ← hmp.integral_comp e1.measurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          ((Real.exp (-Real.pi * (x 0) ^ 2) : ℝ) : ℂ))]
    have hfg1 : ∫ t : ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ 0 : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) =
        ((Real.exp (-Real.pi * (ξ 0) ^ 2) : ℝ) : ℂ) := by
      have hg := congrFun (fourier_gaussian_pi (b := 1) zero_lt_one) (ξ 0)
      rw [Real.fourier_eq'] at hg
      have hinner0 : ∀ v : ℝ, ⟪v, ξ 0⟫_ℝ = v * ξ 0 := fun v ↦ by simp [mul_comm]
      simp only [div_one, Complex.one_cpow, one_mul, mul_one, smul_eq_mul, hinner0] at hg
      convert hg using 2
      · ext t; congr 2; push_cast; ring
      · rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [← hfg1]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hinner : ⟪e1 t, ξ⟫_ℝ = t * ξ 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one,
        star_trivial, e1, realEquivFin1_apply]
      ring
    have h0 : (e1 t) 0 = t := rfl
    dsimp only [Function.comp_apply]
    simp only [smul_eq_mul, Complex.ofReal_exp, hinner, h0]
    push_cast; congr 2; ring
  let b : ContDiffBump ξ₀ := ⟨1 / 2, 1, by positivity, by norm_num⟩
  have hre_zero : RCLike.re (∫ x : EuclideanSpace ℝ (Fin 1), φ x • 𝓕 gFun x) = 0 := by
    rw [hzero, map_zero]
  have hint_complex : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ x • 𝓕 gFun x) volume := by
    have hfg_cont : Continuous (𝓕 gFun) := by rw [funext hfg_fourier]; fun_prop
    refine (φ.integrable (μ := volume)).norm.mono'
      (φ.continuous.smul hfg_cont).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_smul, hfg_fourier x, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (x 0)]))
  have hint_re : ∫ x : EuclideanSpace ℝ (Fin 1), b x * Real.exp (-Real.pi * (x 0) ^ 2) = 0 := by
    rw [← integral_re hint_complex] at hre_zero
    rw [← hre_zero]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [φ]
    rw [bumpSchwartz_apply, hfg_fourier x, smul_eq_mul, ← Complex.ofReal_mul, RCLike.re_to_complex,
      Complex.ofReal_re]
  have hpos_int : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), b x * Real.exp (-Real.pi * (x 0) ^ 2) := by
    have hint_b : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        b x * Real.exp (-Real.pi * (x 0) ^ 2)) volume :=
      (b.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        (b.hasCompactSupport.mul_right)
    refine (integral_pos_iff_support_of_nonneg
      (fun x ↦ mul_nonneg b.nonneg (Real.exp_pos _).le) hint_b).mpr ?_
    have hsub : Metric.ball ξ₀ (1 / 2) ⊆
        Function.support
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ b x * Real.exp (-Real.pi * (x 0) ^ 2)) :=
      fun x hx ↦ by simp [b.one_of_mem_closedBall (ball_subset_closedBall hx)]
    exact lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos volume ⟨ξ₀, Metric.mem_ball_self (by positivity)⟩)
      (measure_mono hsub)
  linarith

end Complex
