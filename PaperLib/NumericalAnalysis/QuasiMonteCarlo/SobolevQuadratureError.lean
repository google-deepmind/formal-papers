module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ShiftedLatticeError

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Sobolev Quadrature Error Bounds

This module establishes the unshifted RKHS squared worst-case error formulas for equal-weight
quadrature rules in the weighted anchored (`c ∈ [0, 1]`) and weighted unanchored first-order mixed
Sobolev spaces on `[0, 1]^d`, together with the Cauchy–Schwarz quadrature error bounds for
mixed-`C^1` integrands (`QMC.IsMixedSmooth 1 f`).

## Main declarations

- `QMC.norm_equalWeightErrorCLM_sq_weightedAnchored`,
  `QMC.norm_equalWeightErrorCLM_sq_weightedUnanchored`: exact unshifted RKHS squared worst-case
  error formulas for equal-weight quadrature rules in weighted anchored and unanchored Sobolev
  spaces.
- `QMC.abs_sub_equalWeight_le_anchoredSobolevInner`,
  `QMC.abs_sub_equalWeight_le_unanchoredSobolevInner`: equal-weight quadrature error bounds for
  mixed-`C^1` functions on `[0, 1]^d` in terms of `QMC.anchoredSobolevInner` and
  `QMC.unanchoredSobolevInner`.

## Source correspondence

- J. Dick, F. Y. Kuo, and I. H. Sloan (2013), *High-dimensional integration: The quasi-Monte
  Carlo way*, Acta Numerica 22, 133--288, Sections 3--5.
- F. J. Hickernell (1998), *Lattice rules: How well do they measure up?*, in *Random and
  Quasi-Random Point Sets*, Lecture Notes in Statistics 138, Springer, 109--166.

## References

* Huicong Zhong, Xiaobing Feng, *An efficient implementation algorithm for quasi-Monte Carlo
  approximations of high-dimensional integrals*, arXiv:2404.08867 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace
open MeasureTheory Set ContinuousLinearMap InnerProductSpace

namespace QMC

/-! ### 1. Exact RKHS worst-case error norms in weighted Sobolev spaces -/

section WeightedSobolevWCE

private lemma continuous_uncurry_anchoredKernel1D (c : ℝ) :
    Continuous (Function.uncurry (anchoredKernel1D c)) := by
  have heq : Function.uncurry (anchoredKernel1D c) =
      fun p : ℝ × ℝ ↦ (|p.1 - c| + |p.2 - c| - |p.1 - p.2|) / 2 := by
    ext ⟨x, y⟩; exact anchoredKernel1D_def c x y
  rw [heq]
  exact (((continuous_fst.sub continuous_const).abs.add
    (continuous_snd.sub continuous_const).abs).sub
    (continuous_fst.sub continuous_snd).abs).div_const 2

private lemma unanchoredKernel1D_eq_clamp (x y : ℝ) :
    unanchoredKernel1D x y =
      unanchoredKernel1D (max 0 (min 1 x)) (max 0 (min 1 y)) := by
  have hfeat : ∀ z t : ℝ, unanchoredFeature1D z t = unanchoredFeature1D (max 0 (min 1 z)) t :=
    fun z t ↦ by
      have h : max 0 (min 1 (max 0 (min 1 z))) = max 0 (min 1 z) := by
        have h0 : 0 ≤ max (0 : ℝ) (min 1 z) := le_max_left 0 _
        have h1 : max (0 : ℝ) (min 1 z) ≤ 1 := max_le zero_le_one (min_le_left 1 z)
        rw [min_eq_right h1, max_eq_right h0]
      simp only [unanchoredFeature1D_def, h]
  simp only [unanchoredKernel1D_def, ← hfeat]

private lemma continuous_uncurry_unanchoredKernel1D :
    Continuous (Function.uncurry unanchoredKernel1D) := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Icc (0 : ℝ) 1 := fun u ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩
  have heq : Function.uncurry unanchoredKernel1D = fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * bernoulliFun 2 |clamp p.1 - clamp p.2| +
        (clamp p.1 - 1 / 2) * (clamp p.2 - 1 / 2) := by
    ext ⟨x, y⟩
    dsimp only [Function.uncurry]
    rw [unanchoredKernel1D_eq_clamp x y,
      unanchoredKernel1D_eq_bernoulli (hclamp_mem x) (hclamp_mem y)]
  rw [heq]
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * bernoulliFun 2 |clamp p.1 - clamp p.2|) :=
    continuous_const.mul ((continuous_bernoulliFun (k := 2)).comp
      ((hclamp_cont.comp continuous_fst).sub (hclamp_cont.comp continuous_snd)).abs)
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (clamp p.1 - 1 / 2) * (clamp p.2 - 1 / 2)) :=
    ((hclamp_cont.comp continuous_fst).sub continuous_const).mul
      ((hclamp_cont.comp continuous_snd).sub continuous_const)
  exact h1.add h2

private lemma setIntegral_double_anchoredKernel1D {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, anchoredKernel1D c z y = anchoredWceConst c := by
  have hsym : ∀ y : ℝ, ∫ z in Icc (0 : ℝ) 1, anchoredKernel1D c z y =
      ∫ z in Icc (0 : ℝ) 1, anchoredKernel1D c y z := fun y ↦
    setIntegral_congr_fun measurableSet_Icc fun z _ ↦ anchoredKernel1D_symm c z y
  simp_rw [hsym]
  exact setIntegral_anchoredKernel1D_double hc

private lemma setIntegral_unanchoredKernel1D_right_all (x : ℝ) :
    ∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D x y = 0 := by
  let x' : ℝ := max 0 (min 1 x)
  have hx' : x' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hcongr : EqOn (fun y : ℝ ↦ unanchoredKernel1D x y)
      (fun y : ℝ ↦ unanchoredKernel1D x' y) (Icc (0 : ℝ) 1) := fun y hy ↦ by
    dsimp only
    rw [unanchoredKernel1D_eq_clamp x y, min_eq_right hy.2, max_eq_right hy.1]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  exact setIntegral_unanchoredKernel1D_right hx'

private lemma setIntegral_double_unanchoredKernel1D :
    ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, unanchoredKernel1D z y = 0 := by
  have hsym : ∀ y : ℝ, ∫ z in Icc (0 : ℝ) 1, unanchoredKernel1D z y =
      ∫ z in Icc (0 : ℝ) 1, unanchoredKernel1D y z := fun y ↦
    setIntegral_congr_fun measurableSet_Icc fun z _ ↦ unanchoredKernel1D_symm z y
  simp_rw [hsym]
  exact setIntegral_unanchoredKernel1D_double

private lemma norm_equalWeightErrorCLM_sq_weighted {n d : ℕ}
    {γ : Finset (Fin d) → ℝ} {K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {K1 : ℝ → ℝ → ℝ}
    (hK1 : Continuous (Function.uncurry K1))
    (hK : K = fun x y : Fin d → ℝ ↦ ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, K1 (x j) (y j))
    (hk : Matrix.PosSemidef K)
    (hInt : Integrable hk.kolmogorovFeature (volume.restrict (unitCube d)))
    (Q : Fin n → Fin d → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    ‖equalWeightErrorCLM hμ Q‖ ^ 2 =
      (∑ ν : Finset (Fin d),
          γ ν * ∏ _j ∈ ν, ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, K1 z y) -
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, K1 (Q i j) y) +
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, K1 (Q i j) (Q l j) := by
  subst hK
  exact norm_equalWeightErrorCLM_sq_of_prod hK1 hk hInt Q

/-- Exact RKHS squared worst-case error formula for an equal-weight quadrature rule in the
weighted anchored Sobolev space (`c ∈ [0, 1]`). -/
theorem norm_equalWeightErrorCLM_sq_weightedAnchored {n d : ℕ}
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 ≤ γ ν) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (P : Fin n → Fin d → ℝ) :
    let hk := posSemidef_weightedAnchoredKernel hγ c
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    ‖equalWeightErrorCLM hμ P‖ ^ 2 =
      (∑ ν : Finset (Fin d), γ ν * anchoredWceConst c ^ ν.card) -
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c (P i j) y) +
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j) := by
  intro hk _ hμ
  have hK : weightedAnchoredKernel γ c = fun x y : Fin d → ℝ ↦
      ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, anchoredKernel1D c (x j) (y j) :=
    funext fun x ↦ funext fun y ↦ weightedAnchoredKernel_def γ c x y
  have hres := norm_equalWeightErrorCLM_sq_weighted (continuous_uncurry_anchoredKernel1D c) hK hk
    (integrable_kolmogorovFeature_weightedAnchored hk) P
  simp only [setIntegral_double_anchoredKernel1D hc, Finset.prod_const] at hres
  exact hres

/-- Exact RKHS squared worst-case error formula for an equal-weight quadrature rule in the
weighted unanchored Sobolev space (`0 < n`). -/
theorem norm_equalWeightErrorCLM_sq_weightedUnanchored {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 ≤ γ ν) (P : Fin n → Fin d → ℝ) :
    let hk := posSemidef_weightedUnanchoredKernel hγ
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    ‖equalWeightErrorCLM hμ P‖ ^ 2 =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j)) := by
  intro hk _ hμ
  have hK : weightedUnanchoredKernel γ = fun x y : Fin d → ℝ ↦
      ∑ ν : Finset (Fin d), γ ν * ∏ j ∈ ν, unanchoredKernel1D (x j) (y j) :=
    funext fun x ↦ funext fun y ↦ weightedUnanchoredKernel_def γ x y
  have hres := norm_equalWeightErrorCLM_sq_weighted continuous_uncurry_unanchoredKernel1D hK hk
    (integrable_kolmogorovFeature_weightedUnanchored hk) P
  have h1 : ∑ ν : Finset (Fin d), γ ν *
        ∏ _j ∈ ν, ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, unanchoredKernel1D z y = γ ∅ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
    have hrest : ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)), γ ν *
          ∏ _j ∈ ν, ∫ y in Icc (0 : ℝ) 1, ∫ z in Icc (0 : ℝ) 1, unanchoredKernel1D z y = 0 :=
      Finset.sum_eq_zero fun ν hν ↦ by
        obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.1 (Finset.mem_erase.1 hν).1
        rw [Finset.prod_eq_zero hj setIntegral_double_unanchoredKernel1D, mul_zero]
    rw [hrest, add_zero, Finset.prod_empty, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h2 : 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
        γ ν * ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D (P i j) y) = 2 * γ ∅ := by
    have hrow : ∀ i : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D (P i j) y) = γ ∅ := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
      have hrest : ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)), γ ν *
            ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, unanchoredKernel1D (P i j) y) = 0 :=
        Finset.sum_eq_zero fun ν hν ↦ by
          obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.1 (Finset.mem_erase.1 hν).1
          rw [Finset.prod_eq_zero hj (setIntegral_unanchoredKernel1D_right_all (P i j)), mul_zero]
      rw [hrest, add_zero, Finset.prod_empty, mul_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have h3 : (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
        γ ν * ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j) =
      γ ∅ + ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j)) := by
    have hswap : ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j) =
        ∑ ν : Finset (Fin d), γ ν * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j) := by
      rw [Finset.sum_comm]
      calc
        ∑ l : Fin n, ∑ i : Fin n, ∑ ν : Finset (Fin d),
            γ ν * ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j)
            = ∑ l : Fin n, ∑ ν : Finset (Fin d), ∑ i : Fin n,
                γ ν * ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ ν : Finset (Fin d), ∑ l : Fin n, ∑ i : Fin n,
              γ ν * ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j) := Finset.sum_comm
        _ = ∑ ν : Finset (Fin d), γ ν * ∑ i : Fin n, ∑ l : Fin n,
              ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j) := by
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
    rw [hswap, Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
    have hempty : (n : ℝ)⁻¹ ^ 2 * (γ ∅ * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ (∅ : Finset (Fin d)), unanchoredKernel1D (P i j) (P l j)) = γ ∅ := by
      simp only [Finset.prod_empty, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hn0]
    rw [hempty]
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [h1, h2, h3] at hres
  linarith

end WeightedSobolevWCE

/-! ### 2. Cauchy–Schwarz quadrature error bounds in weighted Sobolev spaces -/

section SobolevErrorBounds

private lemma ae_notMem_pair (a b : ℝ) : ∀ᵐ x ∂volume, x ∉ ({a, b} : Set ℝ) := by
  simp only [ae_iff, not_not]
  exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume

private lemma intervalIntegral_quad_poly (a b c₂ c₁ c₀ : ℝ) :
    ∫ x in a..b, (c₂ * x ^ 2 + c₁ * x + c₀) =
      (c₂ / 3 * b ^ 3 + c₁ / 2 * b ^ 2 + c₀ * b) -
        (c₂ / 3 * a ^ 3 + c₁ / 2 * a ^ 2 + c₀ * a) := by
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b :=
    continuous_const.intervalIntegrable a b
  have h0 : ∫ x in a..b, (c₂ * x ^ 2 + c₁ * x + c₀) =
      (∫ x in a..b, (c₂ * x ^ 2 + c₁ * x)) + ∫ _x in a..b, c₀ :=
    intervalIntegral.integral_add (hi2.add hi1) hi0
  have h1 : ∫ x in a..b, (c₂ * x ^ 2 + c₁ * x) =
      (∫ x in a..b, c₂ * x ^ 2) + ∫ x in a..b, c₁ * x :=
    intervalIntegral.integral_add hi2 hi1
  rw [h0, h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, integral_pow 2,
    show (∫ x in a..b, x) = ∫ x in a..b, x ^ 1 by simp, integral_pow 1]
  norm_num; ring

private lemma setIntegral_sq_cauchy_schwarz {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) (unitCube d) volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) (unitCube d) volume)
    (hfg : IntegrableOn (fun x ↦ f x * g x) (unitCube d) volume) :
    (∫ x in unitCube d, f x * g x) ^ 2 ≤
      (∫ x in unitCube d, f x ^ 2) * (∫ x in unitCube d, g x ^ 2) := by
  let A : ℝ := ∫ x in unitCube d, f x ^ 2
  let B : ℝ := ∫ x in unitCube d, f x * g x
  let C : ℝ := ∫ x in unitCube d, g x ^ 2
  have hquad : ∀ α : ℝ, 0 ≤ A - 2 * α * B + α ^ 2 * C := fun α ↦ by
    have hint12 : IntegrableOn (fun x ↦ f x ^ 2 - 2 * α * (f x * g x)) (unitCube d) volume :=
      hf2.sub (hfg.const_mul (2 * α))
    have hint : IntegrableOn (fun x ↦ (f x - α * g x) ^ 2) (unitCube d) volume := by
      have heq : (fun x ↦ (f x - α * g x) ^ 2) =
          fun x ↦ (f x ^ 2 - 2 * α * (f x * g x)) + α ^ 2 * g x ^ 2 := funext fun x ↦ by ring
      rw [heq]
      exact hint12.add (hg2.const_mul (α ^ 2))
    have hnonneg : 0 ≤ ∫ x in unitCube d, (f x - α * g x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∫ x in unitCube d, (f x - α * g x) ^ 2 = A - 2 * α * B + α ^ 2 * C := by
      have heq : (fun x ↦ (f x - α * g x) ^ 2) =
          fun x ↦ (f x ^ 2 - 2 * α * (f x * g x)) + α ^ 2 * g x ^ 2 := funext fun x ↦ by ring
      rw [heq, integral_add hint12 (hg2.const_mul (α ^ 2)),
        integral_sub hf2 (hfg.const_mul (2 * α)), integral_const_mul, integral_const_mul]
    linarith
  have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hC0 with hCz | hCp
  · have hBz : B = 0 := by
      by_contra hBne
      have hbad := hquad ((A + 1) / (2 * B))
      have hcancel : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← hCz]
        field_simp [hBne]
        ring
      linarith
    change B ^ 2 ≤ A * C
    rw [hBz, zero_pow two_ne_zero, ← hCz, mul_zero]
  · have hgood := hquad (B / C)
    have hcalc : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hCp.ne']
      ring
    have hdiv : B ^ 2 / C ≤ A := by linarith
    exact (div_le_iff₀ hCp).1 hdiv

private lemma measurable_uncurry_anchoredFeature1D (c : ℝ) :
    Measurable (Function.uncurry (anchoredFeature1D c)) := by
  let S1 : Set (ℝ × ℝ) :=
    (Prod.snd ⁻¹' Ici c) ∩ ((fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹' Iio 0)
  let S2 : Set (ℝ × ℝ) :=
    ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Iic 0) ∩ (Prod.snd ⁻¹' Iio c)
  have hS1 : MeasurableSet S1 :=
    (measurableSet_Ici.preimage measurable_snd).inter
      (measurableSet_Iio.preimage (measurable_snd.sub measurable_fst))
  have hS2 : MeasurableSet S2 :=
    (measurableSet_Iic.preimage (measurable_fst.sub measurable_snd)).inter
      (measurableSet_Iio.preimage measurable_snd)
  have heq : Function.uncurry (anchoredFeature1D c) =
      S1.indicator (fun _ ↦ (1 : ℝ)) - S2.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨x, t⟩
    simp only [Function.uncurry, anchoredFeature1D_def, Pi.sub_apply, Set.indicator,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Iio, Set.mem_Iic,
      sub_neg, sub_nonpos, S1, S2]
  rw [heq]
  exact (measurable_const.indicator hS1).sub (measurable_const.indicator hS2)

private lemma measurable_uncurry_unanchoredFeature1D :
    Measurable (Function.uncurry unanchoredFeature1D) := by
  let S : Set (ℝ × ℝ) :=
    (fun p : ℝ × ℝ ↦ max 0 (min 1 p.1) - p.2) ⁻¹' Iio 0
  have hS : MeasurableSet S := measurableSet_Iio.preimage
    (((continuous_const.max (continuous_const.min continuous_fst)).sub continuous_snd).measurable)
  have heq : Function.uncurry unanchoredFeature1D =
      fun p : ℝ × ℝ ↦ p.2 - S.indicator (fun _ ↦ (1 : ℝ)) p := by
    ext ⟨x, t⟩
    simp only [Function.uncurry, unanchoredFeature1D_def, Set.indicator, Set.mem_preimage,
      Set.mem_Iio, sub_neg, S]
  rw [heq]
  exact measurable_snd.sub (measurable_const.indicator hS)

private lemma setIntegral_anchoredFeature1D_first {c s : ℝ} (_hc : c ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ u in Icc (0 : ℝ) 1, anchoredFeature1D c u s = if c ≤ s then 1 - s else -s := by
  by_cases hcs : c ≤ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcs).elim)]
    have hpt : EqOn (fun u : ℝ ↦ anchoredFeature1D c u s)
        ((Ioi s).indicator (fun _ ↦ (1 : ℝ))) (Icc (0 : ℝ) 1) := fun u _ ↦ by
      have hnot : ¬ (u ≤ s ∧ s < c) := fun h ↦ by linarith [h.2]
      simp only [anchoredFeature1D_def, Set.indicator, Set.mem_Ioi, hnot, ↓reduceIte, sub_zero]
      by_cases hus : s < u <;> simp [hcs, hus]
    have hinter : Ioi s ∩ Icc (0 : ℝ) 1 = Ioc s 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨hs.1.trans h.1.le, h.2⟩⟩⟩
    rw [setIntegral_congr_fun measurableSet_Icc hpt, setIntegral_indicator measurableSet_Ioi,
      inter_comm, hinter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.2 hs.2)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcs h).elim)]
    have hsc : s < c := lt_of_not_ge hcs
    have hpt : EqOn (fun u : ℝ ↦ anchoredFeature1D c u s)
        (fun u ↦ -((Iic s).indicator (fun _ ↦ (1 : ℝ)) u)) (Icc (0 : ℝ) 1) := fun u _ ↦ by
      have hnot : ¬ (c ≤ s ∧ s < u) := fun h ↦ by linarith [h.1]
      simp only [anchoredFeature1D_def, Set.indicator, Set.mem_Iic, hnot, ↓reduceIte, zero_sub]
      by_cases hus : u ≤ s <;> simp [hsc, hus]
    have hinter : Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, ⟨h.1, h.2.trans hs.2⟩⟩⟩
    rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_neg,
      setIntegral_indicator measurableSet_Iic, inter_comm, hinter, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Icc, sub_zero, max_eq_left hs.1]

private lemma setIntegral_anchoredMean_sq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫ s in Icc (0 : ℝ) 1, (if c ≤ s then 1 - s else -s) ^ 2 = anchoredWceConst c := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hmeas : Measurable (fun s : ℝ ↦ (if c ≤ s then 1 - s else -s) ^ 2) :=
    ((measurable_const.sub measurable_id).ite (measurableSet_Ici) measurable_id.neg).pow_const 2
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖(if c ≤ s then 1 - s else -s) ^ 2‖ ≤ (1 : ℝ) := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_sq]
    split_ifs <;> nlinarith [hs.1, hs.2]
  have hint_all : IntervalIntegrable (fun s : ℝ ↦ (if c ≤ s then 1 - s else -s) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
        hmeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hbd))
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ (if c ≤ s then 1 - s else -s) ^ 2) volume 0 c :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le hc.1, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hc.2)
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ (if c ≤ s then 1 - s else -s) ^ 2) volume c 1 :=
    hint_all.mono_set (by
      rw [Set.uIcc_of_le hc.2, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hc.1 le_rfl)
  have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) c →
      (if c ≤ s then 1 - s else -s) ^ 2 = (1 : ℝ) * s ^ 2 + 0 * s + 0 := by
    refine (ae_notMem_pair 0 c).mono fun s hs hm ↦ ?_
    rw [Set.uIoc_of_le hc.1] at hm
    have hlt : s < c := lt_of_le_of_ne hm.2 fun h ↦ hs (by simp [h])
    rw [ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hlt h).elim)]
    ring
  have hae2 : ∀ᵐ s ∂volume, s ∈ uIoc c 1 →
      (if c ≤ s then 1 - s else -s) ^ 2 = (1 : ℝ) * s ^ 2 + (-2) * s + 1 := by
    refine (ae_notMem_pair c 1).mono fun s _ hm ↦ ?_
    rw [Set.uIoc_of_le hc.2] at hm
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hm.1.le).elim)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral_quad_poly, intervalIntegral_quad_poly, anchoredWceConst_def]
  ring

private lemma setIntegral_anchoredFeature1D_mul_mean {c a : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ s in Icc (0 : ℝ) 1, anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s) =
      ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c a y := by
  rw [setIntegral_anchoredKernel1D_right hc ha]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hmeas :
      Measurable (fun s : ℝ ↦ anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s)) := by
    have h1 : Measurable (anchoredFeature1D c a) :=
      (measurable_uncurry_anchoredFeature1D c).comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable (fun s : ℝ ↦ if c ≤ s then 1 - s else -s) :=
      (measurable_const.sub measurable_id).ite measurableSet_Ici measurable_id.neg
    exact h1.mul h2
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s)‖ ≤ (2 : ℝ) := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |anchoredFeature1D c a s| ≤ 2 := by
      rw [anchoredFeature1D_def]
      split_ifs <;> norm_num
    have h2 : |if c ≤ s then 1 - s else -s| ≤ 1 := by
      split_ifs <;> exact abs_le.2 ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    nlinarith [abs_nonneg (anchoredFeature1D c a s), abs_nonneg (if c ≤ s then 1 - s else -s)]
  have hint_all :
      IntervalIntegrable (fun s : ℝ ↦ anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s))
        volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (Integrable.mono' (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
        hmeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hbd))
  by_cases hca : c ≤ a
  · have hi1 :
        IntervalIntegrable (fun s : ℝ ↦ anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s))
          volume 0 c :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le hc.1, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hc.2)
    have hi2 :
        IntervalIntegrable (fun s : ℝ ↦ anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s))
          volume c a :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le hca, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc hc.1 ha.2)
    have hi3 :
        IntervalIntegrable (fun s : ℝ ↦ anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s))
          volume a 1 :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le ha.2, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.1 le_rfl)
    have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) c →
        anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s) = 0 := by
      refine (ae_notMem_pair 0 c).mono fun s hs hm ↦ ?_
      rw [Set.uIoc_of_le hc.1] at hm
      have hsc : s < c := lt_of_le_of_ne hm.2 fun h ↦ hs (by simp [h])
      have hnot1 : ¬ (c ≤ s ∧ s < a) := fun h ↦ by linarith [h.1]
      have hnot2 : ¬ (a ≤ s ∧ s < c) := fun h ↦ by linarith [h.1]
      simp [anchoredFeature1D_def, hnot1, hnot2]
    have hae2 : ∀ᵐ s ∂volume, s ∈ uIoc c a →
        anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s) =
          (0 : ℝ) * s ^ 2 + (-1) * s + 1 := by
      refine (ae_notMem_pair c a).mono fun s hs hm ↦ ?_
      rw [Set.uIoc_of_le hca] at hm
      have hsa : s < a := lt_of_le_of_ne hm.2 fun h ↦ hs (by simp [h])
      have hnot2 : ¬ (a ≤ s ∧ s < c) := fun h ↦ by linarith [h.2]
      rw [anchoredFeature1D_def, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hm.1.le, hsa⟩).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hm.1.le).elim)]
      ring
    have hae3 : ∀ᵐ s ∂volume, s ∈ uIoc a 1 →
        anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s) = 0 := by
      refine (ae_notMem_pair a 1).mono fun s _ hm ↦ ?_
      rw [Set.uIoc_of_le ha.2] at hm
      have hnot1 : ¬ (c ≤ s ∧ s < a) := fun h ↦ by linarith [h.2, hm.1]
      have hnot2 : ¬ (a ≤ s ∧ s < c) := fun h ↦ by linarith [h.2]
      simp [anchoredFeature1D_def, hnot1, hnot2]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
      intervalIntegral.integral_congr_ae hae3, intervalIntegral.integral_zero,
      intervalIntegral.integral_zero, intervalIntegral_quad_poly,
      abs_of_nonneg (sub_nonneg.2 hca)]
    ring
  · have hac : a < c := lt_of_not_ge hca
    have hi1 :
        IntervalIntegrable (fun s : ℝ ↦ anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s))
          volume 0 a :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ha.2)
    have hi2 :
        IntervalIntegrable (fun s : ℝ ↦ anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s))
          volume a c :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le hac.le, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.1 hc.2)
    have hi3 :
        IntervalIntegrable (fun s : ℝ ↦ anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s))
          volume c 1 :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le hc.2, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc hc.1 le_rfl)
    have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) a →
        anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s) = 0 := by
      refine (ae_notMem_pair 0 a).mono fun s hs hm ↦ ?_
      rw [Set.uIoc_of_le ha.1] at hm
      have hsa : s < a := lt_of_le_of_ne hm.2 fun h ↦ hs (by simp [h])
      have hnot1 : ¬ (c ≤ s ∧ s < a) := fun h ↦ by linarith [h.2]
      have hnot2 : ¬ (a ≤ s ∧ s < c) := fun h ↦ by linarith [h.1]
      simp [anchoredFeature1D_def, hnot1, hnot2]
    have hae2 : ∀ᵐ s ∂volume, s ∈ uIoc a c →
        anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s) =
          (0 : ℝ) * s ^ 2 + 1 * s + 0 := by
      refine (ae_notMem_pair a c).mono fun s hs hm ↦ ?_
      rw [Set.uIoc_of_le hac.le] at hm
      have hsc : s < c := lt_of_le_of_ne hm.2 fun h ↦ hs (by simp [h])
      have hnot1 : ¬ (c ≤ s ∧ s < a) := fun h ↦ by linarith [h.1]
      rw [anchoredFeature1D_def, ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hm.1.le, hsc⟩).elim),
        ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hsc h).elim)]
      ring
    have hae3 : ∀ᵐ s ∂volume, s ∈ uIoc c 1 →
        anchoredFeature1D c a s * (if c ≤ s then 1 - s else -s) = 0 := by
      refine (ae_notMem_pair c 1).mono fun s _ hm ↦ ?_
      rw [Set.uIoc_of_le hc.2] at hm
      have hnot1 : ¬ (c ≤ s ∧ s < a) := fun h ↦ by linarith [h.2]
      have hnot2 : ¬ (a ≤ s ∧ s < c) := fun h ↦ by linarith [h.2, hm.1]
      simp [anchoredFeature1D_def, hnot1, hnot2]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
      intervalIntegral.integral_congr_ae hae3, intervalIntegral.integral_zero,
      intervalIntegral.integral_zero, intervalIntegral_quad_poly,
      abs_of_nonpos (sub_nonpos.2 hac.le)]
    ring

private lemma setIntegral_unanchoredFeature1D_first {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ u in Icc (0 : ℝ) 1, unanchoredFeature1D u s = 0 := by
  have hpt : EqOn (fun u : ℝ ↦ unanchoredFeature1D u s)
      (fun u ↦ s - (Iio s).indicator (fun _ ↦ (1 : ℝ)) u) (Icc (0 : ℝ) 1) := fun u hu ↦ by
    have hclamp : max 0 (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
    simp only [unanchoredFeature1D_def, hclamp, Set.indicator, Set.mem_Iio]
  have hint_s : IntegrableOn (fun _ : ℝ ↦ s) (Icc (0 : ℝ) 1) volume :=
    continuousOn_const.integrableOn_Icc
  have hint_ind : IntegrableOn ((Iio s).indicator (fun _ ↦ (1 : ℝ))) (Icc (0 : ℝ) 1) volume :=
    Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
      (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by simp only [Set.indicator]; split_ifs <;> norm_num)
  have hinter : Iio s ∩ Icc (0 : ℝ) 1 = Ico 0 s := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, ⟨h.1, h.2.le.trans hs.2⟩⟩⟩
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_sub hint_s hint_ind,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one,
    one_mul, setIntegral_indicator measurableSet_Iio, inter_comm, hinter, setIntegral_const,
    smul_eq_mul, mul_one, Real.volume_real_Ico, sub_zero, max_eq_left hs.1, sub_self]

private lemma continuousOn_mixedPartialDeriv_of_isMixedSmooth :
    ∀ {d α : ℕ} {f : (Fin d → ℝ) → ℝ}, IsMixedSmooth α f →
      ∀ ν : Fin d → ℕ, (∀ j, ν j ≤ α) → ContinuousOn (mixedPartialDeriv ν f) (unitCube d)
  | 0, _, _, _, _, _ => continuous_of_discreteTopology.continuousOn
  | _ + 1, _, _, hf, ν, hν => hf.1 ν hν

private lemma integrableOn_prod_feature {d : ℕ} {G : (Fin d → ℝ) → ℝ}
    (hG : ContinuousOn G (unitCube d)) {φ : ℝ → ℝ → ℝ}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |φ x t| ≤ 2) (ν : Finset (Fin d)) :
    IntegrableOn
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ G p.2 * ∏ j ∈ ν, φ (p.1 j) (p.2 j))
      (unitCube d ×ˢ unitCube d) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn hG
  have hG_int : IntegrableOn G (unitCube d) volume := integrableOn_unitCube_of_continuousOn hG
  have hG_snd : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ G p.2)
      ((volume.restrict (unitCube d)).prod (volume.restrict (unitCube d))) :=
    hG_int.aestronglyMeasurable.comp_snd
  have hφ_prod : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ j ∈ ν, φ (p.1 j) (p.2 j)) :=
    Finset.measurable_prod ν fun j _ ↦
      hφ_meas.comp (f := fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (p.1 j, p.2 j))
        (((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
  have hF_meas : AEStronglyMeasurable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ G p.2 * ∏ j ∈ ν, φ (p.1 j) (p.2 j))
      ((volume.prod volume).restrict (unitCube d ×ˢ unitCube d)) := by
    rw [← Measure.prod_restrict]
    exact hG_snd.mul hφ_prod.aestronglyMeasurable
  have hFin_meas : (volume.prod volume) (unitCube d ×ˢ unitCube d) ≠ ⊤ := by
    rw [Measure.prod_prod, volume_unitCube, one_mul]
    exact ENNReal.one_ne_top
  refine Integrable.mono'
    (integrableOn_const (C := M * (2 : ℝ) ^ ν.card) (hs := hFin_meas))
    hF_meas ((ae_restrict_mem ((measurableSet_unitCube d).prod (measurableSet_unitCube d))).mono
      fun p hp ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul (hM p.2 hp.2) ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (le_trans (abs_nonneg _) (hM p.2 hp.2))
  calc
    ∏ j ∈ ν, |φ (p.1 j) (p.2 j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun j _ ↦ hφ_bd (p.1 j) (hp.1 j (Set.mem_univ j)) (p.2 j) (hp.2 j (Set.mem_univ j)))
    _ = (2 : ℝ) ^ ν.card := by simp

private lemma outer_integrableOn_prod_feature {d : ℕ} {G : (Fin d → ℝ) → ℝ}
    (hG : ContinuousOn G (unitCube d)) {φ : ℝ → ℝ → ℝ}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |φ x t| ≤ 2) (ν : Finset (Fin d)) :
    IntegrableOn (fun x : Fin d → ℝ ↦ ∫ t in unitCube d, G t * ∏ j ∈ ν, φ (x j) (t j))
      (unitCube d) volume := by
  have hF := integrableOn_prod_feature hG hφ_meas hφ_bd ν
  rw [IntegrableOn, ← Measure.prod_restrict] at hF
  exact hF.integral_prod_left

private lemma fubini_swap_prod_feature {d : ℕ} {G : (Fin d → ℝ) → ℝ}
    (hG : ContinuousOn G (unitCube d)) {φ : ℝ → ℝ → ℝ}
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |φ x t| ≤ 2) (ν : Finset (Fin d)) :
    (∫ x in unitCube d, ∫ t in unitCube d, G t * ∏ j ∈ ν, φ (x j) (t j)) =
      ∫ t in unitCube d, G t * ∫ x in unitCube d, ∏ j ∈ ν, φ (x j) (t j) := by
  have hF : Integrable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ G p.2 * ∏ j ∈ ν, φ (p.1 j) (p.2 j))
      ((volume.restrict (unitCube d)).prod (volume.restrict (unitCube d))) := by
    have h1 := integrableOn_prod_feature hG hφ_meas hφ_bd ν
    rwa [IntegrableOn, ← Measure.prod_restrict] at h1
  have hswap := integral_integral_swap
    (f := fun (x t : Fin d → ℝ) ↦ G t * ∏ j ∈ ν, φ (x j) (t j)) hF
  rw [hswap]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ ?_
  rw [integral_const_mul]

private lemma abs_sum_integral_le_cauchy_schwarz {d : ℕ} {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 < γ ν) {G R : Finset (Fin d) → (Fin d → ℝ) → ℝ}
    (hG2 : ∀ ν, IntegrableOn (fun t ↦ G ν t ^ 2) (unitCube d) volume)
    (hR2 : ∀ ν, IntegrableOn (fun t ↦ R ν t ^ 2) (unitCube d) volume)
    (hGR : ∀ ν, IntegrableOn (fun t ↦ G ν t * R ν t) (unitCube d) volume) :
    |∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t * R ν t| ≤
      Real.sqrt (∑ ν : Finset (Fin d), (γ ν)⁻¹ * ∫ t in unitCube d, G ν t ^ 2) *
        Real.sqrt (∑ ν : Finset (Fin d), γ ν * ∫ t in unitCube d, R ν t ^ 2) := by
  let a : Finset (Fin d) → ℝ := fun ν ↦ Real.sqrt ((γ ν)⁻¹ * ∫ t in unitCube d, G ν t ^ 2)
  let b : Finset (Fin d) → ℝ := fun ν ↦ Real.sqrt (γ ν * ∫ t in unitCube d, R ν t ^ 2)
  have hterm : ∀ ν : Finset (Fin d),
      |∫ t in unitCube d, G ν t * R ν t| ≤ a ν * b ν := fun ν ↦ by
    have hcs := setIntegral_sq_cauchy_schwarz (hG2 ν) (hR2 ν) (hGR ν)
    have hG_nn : 0 ≤ ∫ t in unitCube d, G ν t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hR_nn : 0 ≤ ∫ t in unitCube d, R ν t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hprod : (∫ t in unitCube d, G ν t ^ 2) * (∫ t in unitCube d, R ν t ^ 2) =
        ((γ ν)⁻¹ * ∫ t in unitCube d, G ν t ^ 2) * (γ ν * ∫ t in unitCube d, R ν t ^ 2) := by
      have hgn0 : γ ν ≠ 0 := (hγ ν).ne'
      field_simp [hgn0]
    have hsqrt := Real.sqrt_le_sqrt (hcs.trans_eq hprod)
    rw [Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (mul_nonneg (inv_nonneg.2 (hγ ν).le) hG_nn)] at hsqrt
    exact hsqrt
  have hle_sum : |∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t * R ν t| ≤
      ∑ ν : Finset (Fin d), a ν * b ν :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ hterm ν)
  have hfin_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha2 : ∀ ν : Finset (Fin d), a ν ^ 2 = (γ ν)⁻¹ * ∫ t in unitCube d, G ν t ^ 2 := fun ν ↦ by
    dsimp only [a]
    exact Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (hγ ν).le) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hb2 : ∀ ν : Finset (Fin d), b ν ^ 2 = γ ν * ∫ t in unitCube d, R ν t ^ 2 := fun ν ↦ by
    dsimp only [b]
    exact Real.sq_sqrt (mul_nonneg (hγ ν).le (integral_nonneg fun _ ↦ sq_nonneg _))
  simp_rw [ha2, hb2] at hfin_cs
  have hsq : |∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t * R ν t| ^ 2 ≤
      (∑ ν : Finset (Fin d), (γ ν)⁻¹ * ∫ t in unitCube d, G ν t ^ 2) *
        ∑ ν : Finset (Fin d), γ ν * ∫ t in unitCube d, R ν t ^ 2 :=
    (sq_le_sq.2 (by
      rw [abs_abs, abs_of_nonneg (Finset.sum_nonneg fun ν _ ↦ mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))]
      exact hle_sum)).trans hfin_cs
  have hS1_nn : 0 ≤ ∑ ν : Finset (Fin d), (γ ν)⁻¹ * ∫ t in unitCube d, G ν t ^ 2 :=
    Finset.sum_nonneg fun ν _ ↦
      mul_nonneg (inv_nonneg.2 (hγ ν).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hres := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul hS1_nn] at hres

/-- Equal-weight quadrature error bound for mixed-`C^1` functions on `[0, 1]^d` in terms of the
weighted anchored Sobolev inner product (`c ∈ [0, 1]`). -/
theorem abs_sub_equalWeight_le_anchoredSobolevInner {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 < γ ν) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {P : Fin n → Fin d → ℝ} (hP : ∀ i : Fin n, P i ∈ unitCube d)
    {f : (Fin d → ℝ) → ℝ} (hf : IsMixedSmooth 1 f) :
    let hk := posSemidef_weightedAnchoredKernel (fun ν ↦ (hγ ν).le) c
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    |(∫ x in unitCube d, f x) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i)| ≤
      ‖equalWeightErrorCLM hμ P‖ * Real.sqrt (anchoredSobolevInner γ c f f) := by
  intro hk _ hμ
  let G : Finset (Fin d) → (Fin d → ℝ) → ℝ := fun ν t ↦
    mixedPartialDeriv (subsetMultiIndex ν) f (anchorPoint ν c t)
  let m1 : ℝ → ℝ := fun s ↦ if c ≤ s then 1 - s else -s
  let R : Finset (Fin d) → (Fin d → ℝ) → ℝ := fun ν t ↦
    (∏ j ∈ ν, m1 (t j)) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)
  have hG_cont : ∀ ν : Finset (Fin d), ContinuousOn (G ν) (unitCube d) := fun ν ↦ by
    have hidx : ∀ j, subsetMultiIndex ν j ≤ 1 := fun j ↦ by
      rw [subsetMultiIndex_apply]; split_ifs <;> omega
    have hcont_anc : Continuous (anchorPoint ν c) := by
      refine continuous_pi fun j ↦ ?_
      simp only [anchorPoint_apply]
      split_ifs
      · exact continuous_apply j
      · exact continuous_const
    have hmem_anc : ∀ t ∈ unitCube d, anchorPoint ν c t ∈ unitCube d := fun t ht j _ ↦ by
      rw [anchorPoint_apply]
      split_ifs
      · exact ht j (Set.mem_univ j)
      · exact hc
    exact (continuousOn_mixedPartialDeriv_of_isMixedSmooth hf (subsetMultiIndex ν) hidx).comp
      hcont_anc.continuousOn hmem_anc
  have hφ_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |anchoredFeature1D c x t| ≤ 2 :=
    fun x _ t _ ↦ by rw [anchoredFeature1D_def]; split_ifs <;> norm_num
  have hfeat_meas : ∀ (ν : Finset (Fin d)) (i : Fin n),
      Measurable (fun t : Fin d → ℝ ↦ ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) := fun ν i ↦
    Finset.measurable_prod ν fun j _ ↦
      ((measurable_uncurry_anchoredFeature1D c).comp
        (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j)
  have hm1_meas : Measurable m1 :=
    (measurable_const.sub measurable_id).ite measurableSet_Ici measurable_id.neg
  have hm1_bd : ∀ s ∈ Icc (0 : ℝ) 1, |m1 s| ≤ 1 := fun s hs ↦ by
    dsimp only [m1]
    split_ifs <;> exact abs_le.2 ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hR_meas : ∀ ν : Finset (Fin d), Measurable (R ν) := fun ν ↦
    (Finset.measurable_prod ν fun j _ ↦ hm1_meas.comp (measurable_pi_apply j)).sub
      (Finset.measurable_sum Finset.univ (fun i _ ↦ hfeat_meas ν i) |>.const_mul _)
  have hR_bd : ∀ (ν : Finset (Fin d)), ∀ t ∈ unitCube d, |R ν t| ≤ 1 + (2 : ℝ) ^ ν.card :=
    fun ν t ht ↦ by
      dsimp only [R]
      have hm_bd : |∏ j ∈ ν, m1 (t j)| ≤ 1 := by
        rw [Finset.abs_prod]
        calc
          ∏ j ∈ ν, |m1 (t j)| ≤ ∏ _j ∈ ν, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              hm1_bd (t j) (ht j (Set.mem_univ j))
          _ = 1 := by simp
      have hsum_bd : |(n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)| ≤
          (2 : ℝ) ^ ν.card := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
        have hsum_le : |∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)| ≤
            (n : ℝ) * (2 : ℝ) ^ ν.card := by
          calc
            |∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)| ≤
                ∑ i : Fin n, |∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, (2 : ℝ) ^ ν.card := Finset.sum_le_sum fun i _ ↦ by
              rw [Finset.abs_prod]
              calc
                ∏ j ∈ ν, |anchoredFeature1D c (P i j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                    hφ_bd (P i j) (hP i j (Set.mem_univ j)) (t j) (ht j (Set.mem_univ j))
                _ = (2 : ℝ) ^ ν.card := by simp
            _ = (n : ℝ) * (2 : ℝ) ^ ν.card := by simp
        calc
          (n : ℝ)⁻¹ * |∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)| ≤
              (n : ℝ)⁻¹ * ((n : ℝ) * (2 : ℝ) ^ ν.card) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 (Nat.cast_nonneg n))
          _ = (2 : ℝ) ^ ν.card := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
            rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      exact (abs_sub _ _).trans (add_le_add hm_bd hsum_bd)
  have hR2_int : ∀ ν : Finset (Fin d), IntegrableOn (fun t ↦ R ν t ^ 2) (unitCube d) volume :=
    fun ν ↦ Integrable.mono'
      (integrableOn_const (C := (1 + (2 : ℝ) ^ ν.card) ^ 2)
        (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
      ((hR_meas ν).pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        exact sq_le_sq.2 (by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ ν.card)]
          exact hR_bd ν t ht))
  have hG_int : ∀ ν : Finset (Fin d), IntegrableOn (G ν) (unitCube d) volume := fun ν ↦
    integrableOn_unitCube_of_continuousOn (hG_cont ν)
  have hG2_int : ∀ ν : Finset (Fin d), IntegrableOn (fun t ↦ G ν t ^ 2) (unitCube d) volume :=
    fun ν ↦ integrableOn_unitCube_of_continuousOn ((hG_cont ν).pow 2)
  have hGR_int : ∀ ν : Finset (Fin d), IntegrableOn (fun t ↦ G ν t * R ν t) (unitCube d) volume :=
    fun ν ↦ by
      obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn (hG_cont ν)
      refine Integrable.mono'
        (integrableOn_const (C := M * (1 + (2 : ℝ) ^ ν.card))
          (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
        ((hG_int ν).aestronglyMeasurable.mul (hR_meas ν).aestronglyMeasurable)
        ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM t ht) (hR_bd ν t ht) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hM t ht))
  have hf_int_term : ∀ (ν : Finset (Fin d)) (y : Fin d → ℝ),
      IntegrableOn (fun t : Fin d → ℝ ↦ G ν t * ∏ j ∈ ν, anchoredFeature1D c (y j) (t j))
        (unitCube d) volume := fun ν y ↦ by
    obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn (hG_cont ν)
    have hm : Measurable (fun t : Fin d → ℝ ↦ ∏ j ∈ ν, anchoredFeature1D c (y j) (t j)) :=
      Finset.measurable_prod ν fun j _ ↦
        ((measurable_uncurry_anchoredFeature1D c).comp
          (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j)
    refine Integrable.mono'
      (integrableOn_const (C := M * (2 : ℝ) ^ ν.card)
        (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
      ((hG_int ν).aestronglyMeasurable.mul hm.aestronglyMeasurable)
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    refine mul_le_mul (hM t ht) ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (le_trans (abs_nonneg _) (hM t ht))
    calc
      ∏ j ∈ ν, |anchoredFeature1D c (y j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
          rw [anchoredFeature1D_def]; split_ifs <;> norm_num
      _ = (2 : ℝ) ^ ν.card := by simp
  have houter_int : ∀ ν : Finset (Fin d),
      IntegrableOn (fun x : Fin d → ℝ ↦ ∫ t in unitCube d, G ν t *
        ∏ j ∈ ν, anchoredFeature1D c (x j) (t j)) (unitCube d) volume := fun ν ↦
    outer_integrableOn_prod_feature (hG_cont ν) (measurable_uncurry_anchoredFeature1D c) hφ_bd ν
  have herr_eq : (∫ x in unitCube d, f x) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i) =
      ∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t * R ν t := by
    have hf_cube : EqOn f (fun y ↦ ∑ ν : Finset (Fin d), ∫ t in unitCube d,
          G ν t * ∏ j ∈ ν, anchoredFeature1D c (y j) (t j)) (unitCube d) :=
      fun y hy ↦ anchored_anova_reproducing hf hc hy
    have hI_left : ∫ x in unitCube d, f x =
        ∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t * ∏ j ∈ ν, m1 (t j) := by
      rw [setIntegral_congr_fun (measurableSet_unitCube d) hf_cube,
        integral_finsetSum Finset.univ fun ν _ ↦ houter_int ν]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [fubini_swap_prod_feature (hG_cont ν) (measurable_uncurry_anchoredFeature1D c) hφ_bd ν]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun t ht ↦ ?_
      congr 1
      rw [setIntegral_unitCube_finsetProd ν (φ := fun j u ↦ anchoredFeature1D c u (t j))
        fun j _ ↦ Integrable.mono'
          (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
          ((measurable_uncurry_anchoredFeature1D c).comp (f := fun u : ℝ ↦ (u, t j))
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦ by
            rw [Real.norm_eq_abs, anchoredFeature1D_def]; split_ifs <;> norm_num)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact setIntegral_anchoredFeature1D_first hc (ht j (Set.mem_univ j))
    have hI_right : (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i) =
        ∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) := by
      have hfi : ∀ i : Fin n, f (P i) = ∑ ν : Finset (Fin d), ∫ t in unitCube d,
          G ν t * ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j) := fun i ↦
        anchored_anova_reproducing hf hc (hP i)
      simp_rw [hfi]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ (hf_int_term ν (P i)).const_mul _]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦
        Finset.sum_congr rfl fun i _ ↦ by ring
    have hright_int : ∀ ν : Finset (Fin d), IntegrableOn (fun t : Fin d → ℝ ↦
        G ν t * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)))
        (unitCube d) volume := fun ν ↦ by
      have heq : (fun t : Fin d → ℝ ↦
            G ν t * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j))) =
          fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (G ν t * ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) := funext fun t ↦ by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ hf_int_term ν (P i)).const_mul _
    have hleft_int : ∀ ν : Finset (Fin d),
        IntegrableOn (fun t : Fin d → ℝ ↦ G ν t * ∏ j ∈ ν, m1 (t j)) (unitCube d) volume :=
      fun ν ↦ by
        have heq : (fun t : Fin d → ℝ ↦ G ν t * ∏ j ∈ ν, m1 (t j)) = fun t ↦
            G ν t * R ν t +
              G ν t * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) :=
          funext fun t ↦ by dsimp only [R]; ring
        rw [heq]
        exact (hGR_int ν).add (hright_int ν)
    rw [hI_left, hI_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← integral_sub (hleft_int ν) (hright_int ν)]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ ?_
    dsimp only [R]; ring
  have hR_norm : (∑ ν : Finset (Fin d), γ ν * ∫ t in unitCube d, R ν t ^ 2) =
      ‖equalWeightErrorCLM hμ P‖ ^ 2 := by
    have hA_meas : ∀ ν : Finset (Fin d),
        Measurable (fun t : Fin d → ℝ ↦ ∏ j ∈ ν, m1 (t j)) := fun ν ↦
      Finset.measurable_prod ν fun j _ ↦ hm1_meas.comp (measurable_pi_apply j)
    have hA2_int : ∀ ν : Finset (Fin d),
        IntegrableOn (fun t : Fin d → ℝ ↦ (∏ j ∈ ν, m1 (t j)) ^ 2) (unitCube d) volume :=
      fun ν ↦ Integrable.mono'
        (integrableOn_const (C := (1 : ℝ))
          (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
        ((hA_meas ν).pow_const 2).aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← Finset.prod_pow]
          calc
            ∏ j ∈ ν, m1 (t j) ^ 2 ≤ ∏ _j ∈ ν, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ by
                have h1 := hm1_bd (t j) (ht j (Set.mem_univ j))
                nlinarith [abs_nonneg (m1 (t j)), sq_abs (m1 (t j))]
            _ = 1 := by simp)
    have hAB_int : ∀ (ν : Finset (Fin d)) (i : Fin n),
        IntegrableOn (fun t : Fin d → ℝ ↦
          (∏ j ∈ ν, m1 (t j)) * ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j))
          (unitCube d) volume := fun ν i ↦
      Integrable.mono'
        (integrableOn_const (C := (2 : ℝ) ^ ν.card)
          (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
        ((hA_meas ν).mul (hfeat_meas ν i)).aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
          have h1 : ∏ j ∈ ν, |m1 (t j)| ≤ 1 := by
            calc
              ∏ j ∈ ν, |m1 (t j)| ≤ ∏ _j ∈ ν, (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                  hm1_bd (t j) (ht j (Set.mem_univ j))
              _ = 1 := by simp
          have h2 : ∏ j ∈ ν, |anchoredFeature1D c (P i j) (t j)| ≤ (2 : ℝ) ^ ν.card := by
            calc
              ∏ j ∈ ν, |anchoredFeature1D c (P i j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                  hφ_bd (P i j) (hP i j (Set.mem_univ j)) (t j) (ht j (Set.mem_univ j))
              _ = (2 : ℝ) ^ ν.card := by simp
          calc
            (∏ j ∈ ν, |m1 (t j)|) * ∏ j ∈ ν, |anchoredFeature1D c (P i j) (t j)| ≤
                1 * (2 : ℝ) ^ ν.card := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                  zero_le_one
            _ = (2 : ℝ) ^ ν.card := one_mul _)
    have hBB_int : ∀ (ν : Finset (Fin d)) (i l : Fin n),
        IntegrableOn (fun t : Fin d → ℝ ↦
          (∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) *
            ∏ j ∈ ν, anchoredFeature1D c (P l j) (t j)) (unitCube d) volume := fun ν i l ↦
      Integrable.mono'
        (integrableOn_const (C := (4 : ℝ) ^ ν.card)
          (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
        ((hfeat_meas ν i).mul (hfeat_meas ν l)).aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
          have h1 : ∏ j ∈ ν, |anchoredFeature1D c (P i j) (t j)| ≤ (2 : ℝ) ^ ν.card := by
            calc
              ∏ j ∈ ν, |anchoredFeature1D c (P i j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                  hφ_bd (P i j) (hP i j (Set.mem_univ j)) (t j) (ht j (Set.mem_univ j))
              _ = (2 : ℝ) ^ ν.card := by simp
          have h2 : ∏ j ∈ ν, |anchoredFeature1D c (P l j) (t j)| ≤ (2 : ℝ) ^ ν.card := by
            calc
              ∏ j ∈ ν, |anchoredFeature1D c (P l j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                  hφ_bd (P l j) (hP l j (Set.mem_univ j)) (t j) (ht j (Set.mem_univ j))
              _ = (2 : ℝ) ^ ν.card := by simp
          calc
            (∏ j ∈ ν, |anchoredFeature1D c (P i j) (t j)|) *
                ∏ j ∈ ν, |anchoredFeature1D c (P l j) (t j)| ≤
                (2 : ℝ) ^ ν.card * (2 : ℝ) ^ ν.card :=
              mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
            _ = (4 : ℝ) ^ ν.card := by rw [← mul_pow]; norm_num)
    have hRν : ∀ ν : Finset (Fin d), ∫ t in unitCube d, R ν t ^ 2 =
        anchoredWceConst c ^ ν.card -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∏ j ∈ ν, (∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c (P i j) y) +
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j) := fun ν ↦ by
      have hsq_eq : (fun t : Fin d → ℝ ↦ R ν t ^ 2) = fun t ↦
          (∏ j ∈ ν, m1 (t j)) ^ 2 -
            2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
              (∏ j ∈ ν, m1 (t j)) * ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j) +
            (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
              (∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) *
                ∏ j ∈ ν, anchoredFeature1D c (P l j) (t j) := funext fun t ↦ by
        dsimp only [R]
        rw [sub_sq, mul_pow, sq (∑ i : Fin n, ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)),
          Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        ring_nf
      have hT1 : ∫ t in unitCube d, (∏ j ∈ ν, m1 (t j)) ^ 2 = anchoredWceConst c ^ ν.card := by
        have hpow_eq : (fun t : Fin d → ℝ ↦ (∏ j ∈ ν, m1 (t j)) ^ 2) =
            fun t ↦ ∏ j ∈ ν, m1 (t j) ^ 2 := funext fun t ↦ by rw [Finset.prod_pow]
        rw [hpow_eq, setIntegral_unitCube_finsetProd ν (φ := fun _ s ↦ m1 s ^ 2) fun j _ ↦
          Integrable.mono'
            (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
            (hm1_meas.pow_const 2).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_sq]
              have := hm1_bd s hs
              nlinarith [abs_nonneg (m1 s), sq_abs (m1 s)])]
        dsimp only [m1]
        simp_rw [setIntegral_anchoredMean_sq hc, Finset.prod_const]
      have hT2 : (∫ t in unitCube d, 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            (∏ j ∈ ν, m1 (t j)) * ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) =
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c (P i j) y := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hAB_int ν i]
        refine congrArg (2 * (n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        have hprod_eq : (fun t : Fin d → ℝ ↦
              (∏ j ∈ ν, m1 (t j)) * ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) =
            fun t ↦ ∏ j ∈ ν, (anchoredFeature1D c (P i j) (t j) * m1 (t j)) := funext fun t ↦ by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ mul_comm _ _
        rw [hprod_eq, setIntegral_unitCube_finsetProd ν
          (φ := fun j s ↦ anchoredFeature1D c (P i j) s * m1 s) fun j _ ↦
          Integrable.mono'
            (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
            (((measurable_uncurry_anchoredFeature1D c).comp (f := fun s : ℝ ↦ (P i j, s))
              (measurable_const.prodMk measurable_id)).mul hm1_meas).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have := hφ_bd (P i j) (hP i j (Set.mem_univ j)) s hs
              have := hm1_bd s hs
              nlinarith [abs_nonneg (anchoredFeature1D c (P i j) s), abs_nonneg (m1 s)])]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact setIntegral_anchoredFeature1D_mul_mean hc (hP i j (Set.mem_univ j))
      have hT3 : (∫ t in unitCube d, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            (∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) *
              ∏ j ∈ ν, anchoredFeature1D c (P l j) (t j)) =
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun l _ ↦ hBB_int ν i l]
        refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [integral_finsetSum Finset.univ fun l _ ↦ hBB_int ν i l]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hprod_eq : (fun t : Fin d → ℝ ↦
              (∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) *
                ∏ j ∈ ν, anchoredFeature1D c (P l j) (t j)) =
            fun t ↦ ∏ j ∈ ν,
              (anchoredFeature1D c (P i j) (t j) * anchoredFeature1D c (P l j) (t j)) :=
          funext fun t ↦ (Finset.prod_mul_distrib).symm
        rw [hprod_eq, setIntegral_unitCube_finsetProd ν
          (φ := fun j s ↦ anchoredFeature1D c (P i j) s * anchoredFeature1D c (P l j) s)
          fun j _ ↦ Integrable.mono'
            (integrableOn_const (C := (4 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
            (((measurable_uncurry_anchoredFeature1D c).comp (f := fun s : ℝ ↦ (P i j, s))
              (measurable_const.prodMk measurable_id)).mul
              ((measurable_uncurry_anchoredFeature1D c).comp (f := fun s : ℝ ↦ (P l j, s))
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have h1 := hφ_bd (P i j) (hP i j (Set.mem_univ j)) s hs
              have h2 := hφ_bd (P l j) (hP l j (Set.mem_univ j)) s hs
              nlinarith [abs_nonneg (anchoredFeature1D c (P i j) s),
                abs_nonneg (anchoredFeature1D c (P l j) s)])]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact setIntegral_anchoredFeature1D_mul hc (hP i j (Set.mem_univ j)) (P l j)
      have hsub_int : IntegrableOn (fun t : Fin d → ℝ ↦
            (∏ j ∈ ν, m1 (t j)) ^ 2 -
              2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
                (∏ j ∈ ν, m1 (t j)) * ∏ j ∈ ν, anchoredFeature1D c (P i j) (t j))
          (unitCube d) volume :=
        (hA2_int ν).sub ((integrable_finsetSum Finset.univ fun i _ ↦ hAB_int ν i).const_mul _)
      have h3_int : IntegrableOn (fun t : Fin d → ℝ ↦
            (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
              (∏ j ∈ ν, anchoredFeature1D c (P i j) (t j)) *
                ∏ j ∈ ν, anchoredFeature1D c (P l j) (t j)) (unitCube d) volume :=
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun l _ ↦ hBB_int ν i l).const_mul _
      rw [hsq_eq, integral_add hsub_int h3_int,
        integral_sub (hA2_int ν)
          ((integrable_finsetSum Finset.univ fun i _ ↦ hAB_int ν i).const_mul _),
        hT1, hT2, hT3]
    simp_rw [hRν, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [norm_equalWeightErrorCLM_sq_weightedAnchored (fun ν ↦ (hγ ν).le) hc P]
    have hS2 : (∑ ν : Finset (Fin d), γ ν * (2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c (P i j) y)) =
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c (P i j) y := by
      have h1 : ∀ ν : Finset (Fin d), γ ν * (2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c (P i j) y) =
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            γ ν * ∏ j ∈ ν, ∫ y in Icc (0 : ℝ) 1, anchoredKernel1D c (P i j) y := fun ν ↦ by
        rw [mul_left_comm (γ ν) (2 * (n : ℝ)⁻¹), Finset.mul_sum]
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hS3 : (∑ ν : Finset (Fin d), γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j))) =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
          γ ν * ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j) := by
      have h1 : ∀ ν : Finset (Fin d), γ ν * ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j)) =
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            γ ν * ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j) := fun ν ↦ by
        rw [mul_left_comm (γ ν) ((n : ℝ)⁻¹ ^ 2), Finset.mul_sum]
        refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [Finset.mul_sum]
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      calc
        ∑ ν : Finset (Fin d), ∑ i : Fin n, ∑ l : Fin n,
            γ ν * ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j)
            = ∑ i : Fin n, ∑ ν : Finset (Fin d), ∑ l : Fin n,
                γ ν * ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ l : Fin n, ∑ ν : Finset (Fin d),
              γ ν * ∏ j ∈ ν, anchoredKernel1D c (P i j) (P l j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hS2, hS3]
  have hG_norm : (∑ ν : Finset (Fin d), (γ ν)⁻¹ * ∫ t in unitCube d, G ν t ^ 2) =
      anchoredSobolevInner γ c f f := by
    rw [anchoredSobolevInner_def]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ ?_
    exact sq (G ν t)
  have hcs := abs_sum_integral_le_cauchy_schwarz hγ hG2_int hR2_int hGR_int
  rw [← herr_eq] at hcs
  rw [hG_norm, hR_norm, Real.sqrt_sq (norm_nonneg _)] at hcs
  rw [mul_comm (Real.sqrt (anchoredSobolevInner γ c f f))] at hcs
  exact hcs

/-- Equal-weight quadrature error bound for mixed-`C^1` functions on `[0, 1]^d` in terms of the
weighted unanchored Sobolev inner product. -/
theorem abs_sub_equalWeight_le_unanchoredSobolevInner {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 < γ ν)
    {P : Fin n → Fin d → ℝ} (hP : ∀ i : Fin n, P i ∈ unitCube d)
    {f : (Fin d → ℝ) → ℝ} (hf : IsMixedSmooth 1 f) :
    let hk := posSemidef_weightedUnanchoredKernel (fun ν ↦ (hγ ν).le)
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (unitCube d))
    |(∫ x in unitCube d, f x) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i)| ≤
      ‖equalWeightErrorCLM hμ P‖ * Real.sqrt (unanchoredSobolevInner γ f f) := by
  intro hk _ hμ
  let G : Finset (Fin d) → (Fin d → ℝ) → ℝ := fun ν t ↦
    partialCubeIntegral ν (mixedPartialDeriv (subsetMultiIndex ν) f) t
  let R : Finset (Fin d) → (Fin d → ℝ) → ℝ := fun ν t ↦
    (if ν = ∅ then (1 : ℝ) else 0) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)
  have hG_cont : ∀ ν : Finset (Fin d), ContinuousOn (G ν) (unitCube d) := fun ν ↦ by
    have hidx : ∀ j, subsetMultiIndex ν j ≤ 1 := fun j ↦ by
      rw [subsetMultiIndex_apply]; split_ifs <;> omega
    exact continuousOn_partialCubeIntegral ν
      (continuousOn_mixedPartialDeriv_of_isMixedSmooth hf (subsetMultiIndex ν) hidx)
  have hφ_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |unanchoredFeature1D x t| ≤ 2 :=
    fun x _ t ht ↦ by
      rw [unanchoredFeature1D_def]
      split_ifs <;> exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfeat_meas : ∀ (ν : Finset (Fin d)) (i : Fin n),
      Measurable (fun t : Fin d → ℝ ↦ ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)) := fun ν i ↦
    Finset.measurable_prod ν fun j _ ↦
      (measurable_uncurry_unanchoredFeature1D.comp
        (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j)
  have hR_meas : ∀ ν : Finset (Fin d), Measurable (R ν) := fun ν ↦
    measurable_const.sub
      ((Finset.measurable_sum Finset.univ (fun i _ ↦ hfeat_meas ν i)).const_mul _)
  have hR_bd : ∀ (ν : Finset (Fin d)), ∀ t ∈ unitCube d, |R ν t| ≤ 1 + (2 : ℝ) ^ ν.card :=
    fun ν t ht ↦ by
      dsimp only [R]
      have h1_bd : |if ν = ∅ then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      have hsum_bd : |(n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)| ≤
          (2 : ℝ) ^ ν.card := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
        have hsum_le : |∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)| ≤
            (n : ℝ) * (2 : ℝ) ^ ν.card := by
          calc
            |∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)| ≤
                ∑ i : Fin n, |∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, (2 : ℝ) ^ ν.card := Finset.sum_le_sum fun i _ ↦ by
              rw [Finset.abs_prod]
              calc
                ∏ j ∈ ν, |unanchoredFeature1D (P i j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                    hφ_bd (P i j) (hP i j (Set.mem_univ j)) (t j) (ht j (Set.mem_univ j))
                _ = (2 : ℝ) ^ ν.card := by simp
            _ = (n : ℝ) * (2 : ℝ) ^ ν.card := by simp
        calc
          (n : ℝ)⁻¹ * |∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)| ≤
              (n : ℝ)⁻¹ * ((n : ℝ) * (2 : ℝ) ^ ν.card) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 (Nat.cast_nonneg n))
          _ = (2 : ℝ) ^ ν.card := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
            rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      exact (abs_sub _ _).trans (add_le_add h1_bd hsum_bd)
  have hR2_int : ∀ ν : Finset (Fin d), IntegrableOn (fun t ↦ R ν t ^ 2) (unitCube d) volume :=
    fun ν ↦ Integrable.mono'
      (integrableOn_const (C := (1 + (2 : ℝ) ^ ν.card) ^ 2)
        (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
      ((hR_meas ν).pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        exact sq_le_sq.2 (by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ ν.card)]
          exact hR_bd ν t ht))
  have hG_int : ∀ ν : Finset (Fin d), IntegrableOn (G ν) (unitCube d) volume := fun ν ↦
    integrableOn_unitCube_of_continuousOn (hG_cont ν)
  have hG2_int : ∀ ν : Finset (Fin d), IntegrableOn (fun t ↦ G ν t ^ 2) (unitCube d) volume :=
    fun ν ↦ integrableOn_unitCube_of_continuousOn ((hG_cont ν).pow 2)
  have hGR_int : ∀ ν : Finset (Fin d), IntegrableOn (fun t ↦ G ν t * R ν t) (unitCube d) volume :=
    fun ν ↦ by
      obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn (hG_cont ν)
      refine Integrable.mono'
        (integrableOn_const (C := M * (1 + (2 : ℝ) ^ ν.card))
          (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
        ((hG_int ν).aestronglyMeasurable.mul (hR_meas ν).aestronglyMeasurable)
        ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM t ht) (hR_bd ν t ht) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hM t ht))
  have hf_int_term : ∀ (ν : Finset (Fin d)) (y : Fin d → ℝ),
      IntegrableOn (fun t : Fin d → ℝ ↦ G ν t * ∏ j ∈ ν, unanchoredFeature1D (y j) (t j))
        (unitCube d) volume := fun ν y ↦ by
    obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn (hG_cont ν)
    have hm : Measurable (fun t : Fin d → ℝ ↦ ∏ j ∈ ν, unanchoredFeature1D (y j) (t j)) :=
      Finset.measurable_prod ν fun j _ ↦
        (measurable_uncurry_unanchoredFeature1D.comp
          (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j)
    refine Integrable.mono'
      (integrableOn_const (C := M * (2 : ℝ) ^ ν.card)
        (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
      ((hG_int ν).aestronglyMeasurable.mul hm.aestronglyMeasurable)
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    refine mul_le_mul (hM t ht) ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (le_trans (abs_nonneg _) (hM t ht))
    calc
      ∏ j ∈ ν, |unanchoredFeature1D (y j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
          rw [unanchoredFeature1D_def]
          have htj := ht j (Set.mem_univ j)
          split_ifs <;> exact abs_le.2 ⟨by linarith [htj.1], by linarith [htj.2]⟩
      _ = (2 : ℝ) ^ ν.card := by simp
  have houter_int : ∀ ν : Finset (Fin d),
      IntegrableOn (fun x : Fin d → ℝ ↦ ∫ t in unitCube d, G ν t *
        ∏ j ∈ ν, unanchoredFeature1D (x j) (t j)) (unitCube d) volume := fun ν ↦
    outer_integrableOn_prod_feature (hG_cont ν) measurable_uncurry_unanchoredFeature1D hφ_bd ν
  have herr_eq : (∫ x in unitCube d, f x) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i) =
      ∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t * R ν t := by
    have hf_cube : EqOn f (fun y ↦ ∑ ν : Finset (Fin d), ∫ t in unitCube d,
          G ν t * ∏ j ∈ ν, unanchoredFeature1D (y j) (t j)) (unitCube d) :=
      fun y hy ↦ unanchored_anova_reproducing hf hy
    have hI_left : ∫ x in unitCube d, f x =
        ∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t * (if ν = ∅ then (1 : ℝ) else 0) := by
      rw [setIntegral_congr_fun (measurableSet_unitCube d) hf_cube,
        integral_finsetSum Finset.univ fun ν _ ↦ houter_int ν]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [fubini_swap_prod_feature (hG_cont ν) measurable_uncurry_unanchoredFeature1D hφ_bd ν]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun t ht ↦ ?_
      congr 1
      rw [setIntegral_unitCube_finsetProd ν (φ := fun j u ↦ unanchoredFeature1D u (t j))
        fun j _ ↦ Integrable.mono'
          (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
          (measurable_uncurry_unanchoredFeature1D.comp (f := fun u : ℝ ↦ (u, t j))
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦ by
            rw [Real.norm_eq_abs, unanchoredFeature1D_def]
            have htj := ht j (Set.mem_univ j)
            split_ifs <;> exact abs_le.2 ⟨by linarith [htj.1], by linarith [htj.2]⟩)]
      by_cases hν : ν = ∅
      · subst hν; simp
      · obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.1 hν
        rw [ite_eq_right_iff.mpr (fun h ↦ (hν h).elim)]
        exact Finset.prod_eq_zero hj (setIntegral_unanchoredFeature1D_first (ht j (Set.mem_univ j)))
    have hI_right : (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i) =
        ∑ ν : Finset (Fin d), ∫ t in unitCube d, G ν t *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)) := by
      have hfi : ∀ i : Fin n, f (P i) = ∑ ν : Finset (Fin d), ∫ t in unitCube d,
          G ν t * ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j) := fun i ↦
        unanchored_anova_reproducing hf (hP i)
      simp_rw [hfi]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ (hf_int_term ν (P i)).const_mul _]
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦
        Finset.sum_congr rfl fun i _ ↦ by ring
    have hright_int : ∀ ν : Finset (Fin d), IntegrableOn (fun t : Fin d → ℝ ↦
        G ν t * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)))
        (unitCube d) volume := fun ν ↦ by
      have heq : (fun t : Fin d → ℝ ↦
            G ν t * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j))) =
          fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (G ν t * ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)) := funext fun t ↦ by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ hf_int_term ν (P i)).const_mul _
    have hleft_int : ∀ ν : Finset (Fin d),
        IntegrableOn (fun t : Fin d → ℝ ↦ G ν t * (if ν = ∅ then (1 : ℝ) else 0))
          (unitCube d) volume := fun ν ↦ by
      have heq : (fun t : Fin d → ℝ ↦ G ν t * (if ν = ∅ then (1 : ℝ) else 0)) = fun t ↦
          G ν t * R ν t +
            G ν t * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)) :=
        funext fun t ↦ by dsimp only [R]; ring
      rw [heq]
      exact (hGR_int ν).add (hright_int ν)
    rw [hI_left, hI_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← integral_sub (hleft_int ν) (hright_int ν)]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ ?_
    dsimp only [R]; ring
  have hR_norm : (∑ ν : Finset (Fin d), γ ν * ∫ t in unitCube d, R ν t ^ 2) =
      ‖equalWeightErrorCLM hμ P‖ ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hR_empty : ∀ t : Fin d → ℝ, R (∅ : Finset (Fin d)) t = 0 := fun t ↦ by
      dsimp only [R]
      simp only [↓reduceIte, Finset.prod_empty, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one]
      rw [inv_mul_cancel₀ hn0, sub_self]
    have hBB_int : ∀ (ν : Finset (Fin d)) (i l : Fin n),
        IntegrableOn (fun t : Fin d → ℝ ↦
          (∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)) *
            ∏ j ∈ ν, unanchoredFeature1D (P l j) (t j)) (unitCube d) volume := fun ν i l ↦
      Integrable.mono'
        (integrableOn_const (C := (4 : ℝ) ^ ν.card)
          (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top))
        ((hfeat_meas ν i).mul (hfeat_meas ν l)).aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_unitCube d)).mono fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
          have h1 : ∏ j ∈ ν, |unanchoredFeature1D (P i j) (t j)| ≤ (2 : ℝ) ^ ν.card := by
            calc
              ∏ j ∈ ν, |unanchoredFeature1D (P i j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                  hφ_bd (P i j) (hP i j (Set.mem_univ j)) (t j) (ht j (Set.mem_univ j))
              _ = (2 : ℝ) ^ ν.card := by simp
          have h2 : ∏ j ∈ ν, |unanchoredFeature1D (P l j) (t j)| ≤ (2 : ℝ) ^ ν.card := by
            calc
              ∏ j ∈ ν, |unanchoredFeature1D (P l j) (t j)| ≤ ∏ _j ∈ ν, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                  hφ_bd (P l j) (hP l j (Set.mem_univ j)) (t j) (ht j (Set.mem_univ j))
              _ = (2 : ℝ) ^ ν.card := by simp
          calc
            (∏ j ∈ ν, |unanchoredFeature1D (P i j) (t j)|) *
                ∏ j ∈ ν, |unanchoredFeature1D (P l j) (t j)| ≤
                (2 : ℝ) ^ ν.card * (2 : ℝ) ^ ν.card :=
              mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
            _ = (4 : ℝ) ^ ν.card := by rw [← mul_pow]; norm_num)
    have hRν : ∀ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)), ∫ t in unitCube d, R ν t ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
          ∏ j ∈ ν, unanchoredKernel1D (P i j) (P l j) := fun ν hν ↦ by
      have hne : ν ≠ ∅ := (Finset.mem_erase.1 hν).1
      have hsq_eq : (fun t : Fin d → ℝ ↦ R ν t ^ 2) = fun t ↦
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            (∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)) *
              ∏ j ∈ ν, unanchoredFeature1D (P l j) (t j) := funext fun t ↦ by
        dsimp only [R]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_sub, neg_sq, mul_pow,
          sq (∑ i : Fin n, ∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)), Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      rw [hsq_eq, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hBB_int ν i l]
      refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [integral_finsetSum Finset.univ fun l _ ↦ hBB_int ν i l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hprod_eq : (fun t : Fin d → ℝ ↦
            (∏ j ∈ ν, unanchoredFeature1D (P i j) (t j)) *
              ∏ j ∈ ν, unanchoredFeature1D (P l j) (t j)) =
          fun t ↦ ∏ j ∈ ν,
            (unanchoredFeature1D (P i j) (t j) * unanchoredFeature1D (P l j) (t j)) :=
        funext fun t ↦ (Finset.prod_mul_distrib).symm
      rw [hprod_eq, setIntegral_unitCube_finsetProd ν
        (φ := fun j s ↦ unanchoredFeature1D (P i j) s * unanchoredFeature1D (P l j) s)
        fun j _ ↦ Integrable.mono'
          (integrableOn_const (C := (4 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
          ((measurable_uncurry_unanchoredFeature1D.comp (f := fun s : ℝ ↦ (P i j, s))
            (measurable_const.prodMk measurable_id)).mul
            (measurable_uncurry_unanchoredFeature1D.comp (f := fun s : ℝ ↦ (P l j, s))
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := hφ_bd (P i j) (hP i j (Set.mem_univ j)) s hs
            have h2 := hφ_bd (P l j) (hP l j (Set.mem_univ j)) s hs
            nlinarith [abs_nonneg (unanchoredFeature1D (P i j) s),
              abs_nonneg (unanchoredFeature1D (P l j) s)])]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (unanchoredKernel1D_def (P i j) (P l j)).symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
    have h0 : γ (∅ : Finset (Fin d)) * ∫ t in unitCube d, R (∅ : Finset (Fin d)) t ^ 2 = 0 := by
      simp_rw [hR_empty]
      simp
    rw [h0, zero_add, norm_equalWeightErrorCLM_sq_weightedUnanchored hn (fun ν ↦ (hγ ν).le) P]
    exact Finset.sum_congr rfl fun ν hν ↦ congrArg (γ ν * ·) (hRν ν hν)
  have hG_norm : (∑ ν : Finset (Fin d), (γ ν)⁻¹ * ∫ t in unitCube d, G ν t ^ 2) =
      unanchoredSobolevInner γ f f := by
    rw [unanchoredSobolevInner_def]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ ?_
    exact sq (G ν t)
  have hcs := abs_sum_integral_le_cauchy_schwarz hγ hG2_int hR2_int hGR_int
  rw [← herr_eq] at hcs
  rw [hG_norm, hR_norm, Real.sqrt_sq (norm_nonneg _)] at hcs
  rw [mul_comm (Real.sqrt (unanchoredSobolevInner γ f f))] at hcs
  exact hcs

end SobolevErrorBounds

end QMC

