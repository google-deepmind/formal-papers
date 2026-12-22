module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Regularization
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Polyharmonic Fundamental Solution in Odd Dimension with `2m > n`

Establishes the exact fundamental solution for the polyharmonic operator `(-Δ)^m` on
`EuclideanSpace ℝ (Fin n)` when `n ≥ 3` is odd and `2 * m > n`:

$$K_{m,n}(x) = c_{m,n} \|x\|^{2m - n}, \qquad
c_{m,n}^{-1} = (-1)^{m-1}
  \Bigl(\prod_{j=0}^{m-2} (2m - n - 2j)(2m - 2 - 2j)\Bigr) n (n-2) \omega_n,$$

where `\omega_n` is the Lebesgue volume of the Euclidean unit ball `Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `InnerProductSpace.polyharmonicFundFactor`, `InnerProductSpace.polyharmonicFundConst`,
  `InnerProductSpace.polyharmonicKernel`, `InnerProductSpace.polyharmonicPotential` (with `_def`,
  symmetry, zero, negation, and scaling lemmas).
- `InnerProductSpace.polyharmonicFundFactor_ne_zero`,
  `InnerProductSpace.polyharmonicFundConst_ne_zero`: nonvanishing of the normalizing constant for
  odd `n ≥ 3` with `n < 2 * m`.
- `InnerProductSpace.sign_mul_polyharmonicFundConst_pos`,
  `InnerProductSpace.polyharmonicFundConst_mul_gammaRatio_pos`,
  `InnerProductSpace.polyharmonicFundConst_neg_of_two_mul_eq_succ`: exact sign formula
  `(-1) ^ (m - (n - 1) / 2)` for `polyharmonicFundConst m n`, sign agreement with
  `Γ(n / 2 + m) / Γ(n / 2 - m)`, and strict negativity when `2 * m = n + 1`.
- `InnerProductSpace.integral_laplacian_mul_norm_rpow`: distributional Laplacian identity for radial
  powers `‖x‖ ^ α` with `2 - n < α`.
- `InnerProductSpace.integral_iteratedLaplacian_mul_polyharmonicKernel`,
  `InnerProductSpace.integral_iteratedLaplacian_mul_polyharmonicKernel_sub`: distributional
  fundamental solution identity `(-Δ)^m K_{m,n} = δ_0` and its translated-pole counterpart `δ_a`.
- `InnerProductSpace.integrable_polyharmonicKernel_sub_mul`,
  `InnerProductSpace.polyharmonicPotential_growth`,
  `InnerProductSpace.continuous_polyharmonicPotential`,
  `InnerProductSpace.integral_iteratedLaplacian_mul_polyharmonicPotential`: integrability,
  polynomial growth, continuity, and distributional PDE `(-Δ)^m (K_{m,n} * F) = F` for weighted
  integrable sources `F`.
- `InnerProductSpace.polyharmonicFundConst_two_three_neg`,
  `InnerProductSpace.polyharmonicFundConst_three_three_pos`: concrete sign evaluations at
  `(m, n) = (2, 3)` and `(3, 3)`.

## References

* Ali Hyder, Quôc Anh Ngô, *On the Hang-Yang conjecture for GJMS equations on $\mathbb S^n$*,
  arXiv:2307.05401 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace InnerProductSpace

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### 1. Definitions and Normalizing Constants -/

/-- Normalizing denominator factor in the fundamental solution of `(-Δ)^m` on
`EuclideanSpace ℝ (Fin n)`. -/
def polyharmonicFundFactor (m n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m - 1) *
    (∏ j ∈ Finset.range (m - 1),
      (((2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ)) * ((2 * m : ℝ) - 2 - 2 * (j : ℝ)))) *
    ((n : ℝ) * ((n : ℝ) - 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- Definitional unfolding of `polyharmonicFundFactor`. -/
theorem polyharmonicFundFactor_def (m n : ℕ) :
    polyharmonicFundFactor m n =
      (-1 : ℝ) ^ (m - 1) *
        (∏ j ∈ Finset.range (m - 1),
          (((2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ)) * ((2 * m : ℝ) - 2 - 2 * (j : ℝ)))) *
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rw [polyharmonicFundFactor]

/-- Normalizing constant `c_{m,n} = (polyharmonicFundFactor m n)⁻¹` in the fundamental solution of
`(-Δ)^m` on `EuclideanSpace ℝ (Fin n)`. -/
def polyharmonicFundConst (m n : ℕ) : ℝ :=
  (polyharmonicFundFactor m n)⁻¹

/-- Definitional unfolding of `polyharmonicFundConst`. -/
theorem polyharmonicFundConst_def (m n : ℕ) :
    polyharmonicFundConst m n = (polyharmonicFundFactor m n)⁻¹ := by
  rw [polyharmonicFundConst]

/-- The polyharmonic fundamental kernel `K_{m,n}(x) = c_{m,n} ‖x‖^{2m - n}` for `(-Δ)^m` on
`EuclideanSpace ℝ (Fin n)`. -/
def polyharmonicKernel (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  polyharmonicFundConst m n * ‖x‖ ^ (2 * m - n : ℕ)

/-- Definitional unfolding of `polyharmonicKernel`. -/
theorem polyharmonicKernel_def (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicKernel m n x = polyharmonicFundConst m n * ‖x‖ ^ (2 * m - n : ℕ) := by
  rw [polyharmonicKernel]

/-- When `n < 2 * m`, the polyharmonic kernel vanishes at the origin. -/
@[simp]
theorem polyharmonicKernel_zero {m n : ℕ} (hmn : n < 2 * m) :
    polyharmonicKernel m n 0 = 0 := by
  rw [polyharmonicKernel_def, norm_zero, zero_pow (by omega), mul_zero]

/-- The polyharmonic kernel is even under negation. -/
@[simp]
theorem polyharmonicKernel_neg (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicKernel m n (-x) = polyharmonicKernel m n x := by
  rw [polyharmonicKernel_def, polyharmonicKernel_def, norm_neg]

/-- The polyharmonic kernel is radial, hence invariant under linear isometries. -/
@[simp]
theorem polyharmonicKernel_map_linearIsometryEquiv (m n : ℕ)
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicKernel m n (e x) = polyharmonicKernel m n x := by
  rw [polyharmonicKernel_def, polyharmonicKernel_def, e.norm_map]

/-- The polyharmonic kernel is symmetric under exchanging a point and its pole. -/
theorem polyharmonicKernel_sub_comm (m n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    polyharmonicKernel m n (x - y) = polyharmonicKernel m n (y - x) := by
  rw [polyharmonicKernel_def, polyharmonicKernel_def, norm_sub_rev]

/-- The polyharmonic potential `x ↦ ∫ y, polyharmonicKernel m n (x - y) * F y` of a source
`F : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def polyharmonicPotential (m n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, polyharmonicKernel m n (x - y) * F y

/-- Definitional unfolding of `polyharmonicPotential`. -/
theorem polyharmonicPotential_def (m n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicPotential m n F x = ∫ y, polyharmonicKernel m n (x - y) * F y := by
  rw [polyharmonicPotential]

/-- The polyharmonic potential of the zero source vanishes identically. -/
@[simp]
theorem polyharmonicPotential_zero (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicPotential m n 0 x = 0 := by
  rw [polyharmonicPotential_def]
  simp

/-- Negating the source negates the polyharmonic potential. -/
@[simp]
theorem polyharmonicPotential_neg (m n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicPotential m n (-F) x = -polyharmonicPotential m n F x := by
  rw [polyharmonicPotential_def, polyharmonicPotential_def]
  simp [mul_neg, integral_neg]

/-- Scaling a source by a real constant scales its polyharmonic potential by the same constant. -/
theorem polyharmonicPotential_const_mul (m n : ℕ) (c : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicPotential m n (fun y ↦ c * F y) x = c * polyharmonicPotential m n F x := by
  rw [polyharmonicPotential_def, polyharmonicPotential_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  ring

/-- Rewrites the polyharmonic potential by factoring `polyharmonicFundConst m n` out of the
integral against the unnormalized radial kernel `‖x - y‖ ^ (2 * m - n)`. -/
theorem polyharmonicPotential_eq_mul_integral (m n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicPotential m n F x =
      polyharmonicFundConst m n * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * F y := by
  rw [polyharmonicPotential_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [polyharmonicKernel_def]
  ring

/-- For odd `n ≥ 3` with `n < 2 * m`, the normalizing factor `polyharmonicFundFactor m n` is
nonzero. -/
theorem polyharmonicFundFactor_ne_zero {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hmn : n < 2 * m) :
    polyharmonicFundFactor m n ≠ 0 := by
  rw [polyharmonicFundFactor_def]
  have hpow : (-1 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hprod : ∏ j ∈ Finset.range (m - 1),
      (((2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ)) * ((2 * m : ℝ) - 2 - 2 * (j : ℝ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : (2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ) ≠ 0 := by
      obtain ⟨k, rfl⟩ := hodd
      intro heq
      have hcast : ((2 * m : ℤ) - (2 * k + 1 : ℤ) - 2 * (j : ℤ) : ℝ) = 0 := by
        push_cast at heq ⊢
        linarith
      have hint : (2 * m : ℤ) - (2 * k + 1 : ℤ) - 2 * (j : ℤ) = 0 := by exact_mod_cast hcast
      omega
    have h2 : (2 * m : ℝ) - 2 - 2 * (j : ℝ) ≠ 0 := by
      have hlt : 2 + 2 * j < 2 * m := by omega
      have hltR : ((2 + 2 * j : ℕ) : ℝ) < (2 * m : ℝ) := by exact_mod_cast hlt
      push_cast at hltR
      linarith
    exact mul_ne_zero h1 h2
  have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    TauCeti.volume_real_unitBall_pos n
  have hlast : (n : ℝ) * ((n : ℝ) - 2) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hvol.ne'
  exact mul_ne_zero (mul_ne_zero hpow hprod) hlast

/-- For odd `n ≥ 3` with `n < 2 * m`, the normalizing constant `polyharmonicFundConst m n` is
nonzero. -/
theorem polyharmonicFundConst_ne_zero {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hmn : n < 2 * m) :
    polyharmonicFundConst m n ≠ 0 := by
  rw [polyharmonicFundConst_def]
  exact inv_ne_zero (polyharmonicFundFactor_ne_zero hodd hn hmn)

/-! ### 2. Sign Comparison with the Gamma Ratio -/

private lemma prod_sub_two_mul_sign_pos {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    0 < (-1 : ℝ) ^ (k - 1) *
      ∏ j ∈ Finset.range (m - 1), ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) := by
  have hsplit : m - 1 = (m - k) + (k - 1) := by omega
  rw [hsplit, Finset.prod_range_add]
  have hpos1 : 0 < ∏ j ∈ Finset.range (m - k),
      ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (j : ℝ)) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hlt : 2 * k + 1 + 2 * j < 2 * m := by omega
    have hltR : ((2 * k + 1 + 2 * j : ℕ) : ℝ) < (2 * m : ℝ) := by exact_mod_cast hlt
    push_cast at hltR ⊢
    linarith
  have hpos2 : 0 < (-1 : ℝ) ^ (k - 1) *
      ∏ j ∈ Finset.range (k - 1),
        ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (((m - k) + j : ℕ) : ℝ)) := by
    have hpow_prod : (-1 : ℝ) ^ (k - 1) = ∏ _j ∈ Finset.range (k - 1), (-1 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hgt : 2 * m < 2 * k + 1 + 2 * ((m - k) + j) := by omega
    have hgtR : (2 * m : ℝ) < ((2 * k + 1 + 2 * ((m - k) + j) : ℕ) : ℝ) := by exact_mod_cast hgt
    push_cast at hgtR ⊢
    linarith
  have heq : (-1 : ℝ) ^ (k - 1) *
      ((∏ x ∈ Finset.range (m - k), ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (x : ℝ))) *
        ∏ x ∈ Finset.range (k - 1),
          ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (((m - k) + x : ℕ) : ℝ))) =
      (∏ x ∈ Finset.range (m - k), ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (x : ℝ))) *
        ((-1 : ℝ) ^ (k - 1) *
          ∏ x ∈ Finset.range (k - 1),
            ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (((m - k) + x : ℕ) : ℝ))) := by ring
  rw [heq]
  exact mul_pos hpos1 hpos2

private lemma gamma_half_sub_nat_sign_pos (r : ℕ) :
    0 < (-1 : ℝ) ^ r * Real.Gamma (1 / 2 - (r : ℝ)) := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
    exact Real.Gamma_pos_of_pos (by norm_num)
  | succ r ih =>
    have hne : 1 / 2 - ((r + 1 : ℕ) : ℝ) ≠ 0 := by
      push_cast; linarith
    have hadd : (1 / 2 - ((r + 1 : ℕ) : ℝ)) + 1 = 1 / 2 - (r : ℝ) := by
      push_cast; ring
    have hstep := Real.Gamma_add_one hne
    rw [hadd] at hstep
    have hneg : 0 < -(1 / 2 - ((r + 1 : ℕ) : ℝ)) := by
      push_cast; linarith
    have hmul : (-(1 / 2 - ((r + 1 : ℕ) : ℝ))) *
        ((-1 : ℝ) ^ (r + 1) * Real.Gamma (1 / 2 - ((r + 1 : ℕ) : ℝ))) =
        (-1 : ℝ) ^ r * Real.Gamma (1 / 2 - (r : ℝ)) := by
      rw [pow_succ, hstep]
      ring
    exact pos_of_mul_pos_right (hmul.symm ▸ ih) hneg.le

private lemma sign_mul_polyharmonicFundConst_pos {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    0 < (-1 : ℝ) ^ (m - k) * polyharmonicFundConst m (2 * k + 1) := by
  have hn : 3 ≤ 2 * k + 1 := by omega
  have hfac_sign : 0 < (-1 : ℝ) ^ (m - k) * polyharmonicFundFactor m (2 * k + 1) := by
    rw [polyharmonicFundFactor_def, Finset.prod_mul_distrib]
    have hprod2 : 0 < ∏ j ∈ Finset.range (m - 1), ((2 * m : ℝ) - 2 - 2 * (j : ℝ)) := by
      refine Finset.prod_pos fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hlt : 2 + 2 * j < 2 * m := by omega
      have hltR : ((2 + 2 * j : ℕ) : ℝ) < (2 * m : ℝ) := by exact_mod_cast hlt
      push_cast at hltR
      linarith
    have hnℝ : (3 : ℝ) ≤ (2 * k + 1 : ℕ) := by exact_mod_cast hn
    have hvol : 0 < ((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (TauCeti.volume_real_unitBall_pos (2 * k + 1))
    have hsign_eq : (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ (m - 1) = (-1 : ℝ) ^ (k - 1) := by
      calc (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ (m - 1)
          = (-1 : ℝ) ^ ((m - k) + (m - 1)) := (pow_add _ _ _).symm
        _ = (-1 : ℝ) ^ (2 * (m - k) + (k - 1)) := by congr 1; omega
        _ = ((-1 : ℝ) ^ 2) ^ (m - k) * (-1 : ℝ) ^ (k - 1) := by rw [pow_add, pow_mul]
        _ = (-1 : ℝ) ^ (k - 1) := by norm_num
    have hprod1 := prod_sub_two_mul_sign_pos hk1 hkm
    have hrw : (-1 : ℝ) ^ (m - k) * ((-1 : ℝ) ^ (m - 1) *
        ((∏ j ∈ Finset.range (m - 1), ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (j : ℝ))) *
          ∏ j ∈ Finset.range (m - 1), ((2 * m : ℝ) - 2 - 2 * (j : ℝ))) *
        (((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 2) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1))) =
        (((-1 : ℝ) ^ (k - 1) *
          ∏ j ∈ Finset.range (m - 1), ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (j : ℝ))) *
          ∏ j ∈ Finset.range (m - 1), ((2 * m : ℝ) - 2 - 2 * (j : ℝ))) *
        (((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 2) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1)) := by
      calc _ = (((-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ (m - 1)) *
              ∏ j ∈ Finset.range (m - 1), ((2 * m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) - 2 * (j : ℝ))) *
            (∏ j ∈ Finset.range (m - 1), ((2 * m : ℝ) - 2 - 2 * (j : ℝ))) *
            (((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 2) *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1)) := by ring
        _ = _ := by rw [hsign_eq]
    rw [hrw]
    exact mul_pos (mul_pos hprod1 hprod2) hvol
  rw [polyharmonicFundConst_def]
  have hinv_eq : (-1 : ℝ) ^ (m - k) * (polyharmonicFundFactor m (2 * k + 1))⁻¹ =
      ((-1 : ℝ) ^ (m - k) * polyharmonicFundFactor m (2 * k + 1))⁻¹ := by
    rw [mul_inv, ← inv_pow]
    norm_num
  rw [hinv_eq]
  exact inv_pos.mpr hfac_sign

/-- For odd `n ≥ 3` and `n < 2 * m`, `polyharmonicFundConst m n` and
`Γ(n / 2 + m) / Γ(n / 2 - m)` share the sign `(-1) ^ (m - (n - 1) / 2)`, so their product is
strictly positive. -/
theorem polyharmonicFundConst_mul_gammaRatio_pos {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hmn : n < 2 * m) :
    0 < polyharmonicFundConst m n *
      (Real.Gamma ((n : ℝ) / 2 + m) / Real.Gamma ((n : ℝ) / 2 - m)) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have hkm : k < m := by omega
  have hconst_sign := sign_mul_polyharmonicFundConst_pos hk1 hkm
  have hgam_num : 0 < Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hgam_den_eq : ((2 * k + 1 : ℕ) : ℝ) / 2 - m = 1 / 2 - ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm.le]
    push_cast
    ring
  have hgam_den_sign : 0 < (-1 : ℝ) ^ (m - k) * Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m) := by
    rw [hgam_den_eq]
    exact gamma_half_sub_nat_sign_pos (m - k)
  have hgam_ratio_sign :
      0 < (-1 : ℝ) ^ (m - k) *
        (Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) /
          Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m)) := by
    have hdiv_eq : (-1 : ℝ) ^ (m - k) *
        (Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) /
          Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m)) =
        Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) /
          ((-1 : ℝ) ^ (m - k) * Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m)) := by
      have hinv : ((-1 : ℝ) ^ (m - k))⁻¹ = (-1 : ℝ) ^ (m - k) := by
        rw [← inv_pow]
        norm_num
      simp only [div_eq_mul_inv, mul_inv, hinv]
      ring
    rw [hdiv_eq]
    exact div_pos hgam_num hgam_den_sign
  have hsq : ((-1 : ℝ) ^ (m - k)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hprod_eq : polyharmonicFundConst m (2 * k + 1) *
      (Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) /
        Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m)) =
      ((-1 : ℝ) ^ (m - k) * polyharmonicFundConst m (2 * k + 1)) *
        ((-1 : ℝ) ^ (m - k) *
          (Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) /
            Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m))) := by
    calc polyharmonicFundConst m (2 * k + 1) *
          (Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) /
            Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m))
        = 1 * (polyharmonicFundConst m (2 * k + 1) *
            (Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) /
              Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m))) := (one_mul _).symm
      _ = ((-1 : ℝ) ^ (m - k)) ^ 2 * (polyharmonicFundConst m (2 * k + 1) *
            (Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + m) /
              Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 - m))) := by rw [hsq]
      _ = _ := by ring
  rw [hprod_eq]
  exact mul_pos hconst_sign hgam_ratio_sign

/-- When `n ≥ 3` and `2 * m = n + 1` (so `n = 2m - 1` is odd), the fundamental normalizing
constant `polyharmonicFundConst m n` is strictly negative. -/
theorem polyharmonicFundConst_neg_of_two_mul_eq_succ {m n : ℕ} (hn : 3 ≤ n) (hmn : 2 * m = n + 1) :
    polyharmonicFundConst m n < 0 := by
  have hk1 : 1 ≤ m - 1 := by omega
  have hkm : m - 1 < m := by omega
  have hn_eq : n = 2 * (m - 1) + 1 := by omega
  have hsub_eq : m - (m - 1) = 1 := by omega
  have hsign := sign_mul_polyharmonicFundConst_pos hk1 hkm
  rw [hsub_eq, ← hn_eq] at hsign
  linarith

/-! ### 3. Distributional Laplacian on Radial Power Functions -/

/-- Green's second identity for a compactly supported `C²` function `ψ` and a globally `C²`
function `g` on `EuclideanSpace ℝ (Fin n)`. -/
private lemma integral_laplacian_mul_eq_integral_mul_laplacian {n : ℕ}
    {ψ g : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (hg : ContDiff ℝ 2 g) :
    ∫ x, Δ ψ x * g x = ∫ x, ψ x * Δ g x := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hΔψ : ∀ x, Δ ψ x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) := fun x ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hψ1.differentiable one_ne_zero x)
  have hΔg : ∀ x, Δ g x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) := fun x ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hg1.differentiable one_ne_zero x)
  have hψi : ∀ i, ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y (b i)) := fun i ↦
    hψ1.clm_apply contDiff_const
  have hgi : ∀ i, ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y (b i)) := fun i ↦
    hg1.clm_apply contDiff_const
  have hcψi : ∀ i, HasCompactSupport (fun y ↦ fderiv ℝ ψ y (b i)) := fun i ↦
    (hc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (b i)) rfl
  have hψii_cont : ∀ i, Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i)) :=
    fun i ↦ ((hψi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgii_cont : ∀ i, Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i)) :=
    fun i ↦ ((hgi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcψii : ∀ i, HasCompactSupport (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i)) :=
    fun i ↦ ((hcψi i).fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (b i)) rfl
  have hintL : ∀ i,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) * g x) := fun i ↦
    ((hψii_cont i).mul hg.continuous).integrable_of_hasCompactSupport (hcψii i).mul_right
  have hintR : ∀ i,
      Integrable (fun x ↦ ψ x * fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i)) := fun i ↦
    (hψ.continuous.mul (hgii_cont i)).integrable_of_hasCompactSupport hc.mul_right
  simp_rw [hΔψ, hΔg, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hintL i, integral_finsetSum _ fun i _ ↦ hintR i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := g) (g := fun y ↦ fderiv ℝ ψ y (b i)) (v := b i)
    (((hgi i).continuous.mul (hψi i).continuous).integrable_of_hasCompactSupport (hcψi i).mul_left)
    ((hg.continuous.mul (hψii_cont i)).integrable_of_hasCompactSupport (hcψii i).mul_left)
    ((hg.continuous.mul (hψi i).continuous).integrable_of_hasCompactSupport (hcψi i).mul_left)
    (fun x _ ↦ hg.differentiable (by norm_num) x)
    (fun x _ ↦ (hψi i).differentiable one_ne_zero x)
  have hibp2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y ↦ fderiv ℝ g y (b i)) (g := ψ) (v := b i)
    (((hgii_cont i).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (((hgi i).continuous.mul (hψi i).continuous).integrable_of_hasCompactSupport (hcψi i).mul_left)
    (((hgi i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ ↦ (hgi i).differentiable one_ne_zero x)
    (fun x _ ↦ hψ.differentiable (by norm_num) x)
  have hcomm1 : ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) * g x =
      ∫ x, g x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hcomm2 : ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) * ψ x =
      ∫ x, ψ x * fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [hcomm1, hibp1, hibp2, neg_neg, hcomm2]

private lemma contDiff_norm_sq_add_rpow {n : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2 + t) ^ (α / 2)) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun x ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht).ne'

private lemma laplacian_norm_sq_add_rpow {n : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 + t) ^ (α / 2)) x =
      α * (‖x‖ ^ 2 + t) ^ (α / 2 - 2) * ((α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t) := by
  let F : ℝ → ℝ := fun r ↦ (r + t) ^ (α / 2)
  have hF : ContDiffAt ℝ 2 F (‖x‖ ^ 2) :=
    (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht).ne'
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hderivF : ∀ r : ℝ, 0 < r + t →
      HasDerivAt F (α / 2 * (r + t) ^ (α / 2 - 1)) r := fun r hr ↦ by
    simpa [F] using ((hasDerivAt_id r).add_const t).rpow_const (p := α / 2) (Or.inl hr.ne')
  have hderiv_ev : deriv F =ᶠ[𝓝 (‖x‖ ^ 2)] fun r ↦ α / 2 * (r + t) ^ (α / 2 - 1) := by
    have hopen : IsOpen {r : ℝ | 0 < r + t} :=
      isOpen_lt continuous_const (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht)] with r hr
    exact (hderivF r hr).deriv
  have hd1 : deriv F (‖x‖ ^ 2) = α / 2 * (‖x‖ ^ 2 + t) ^ (α / 2 - 1) :=
    hderiv_ev.self_of_nhds
  have hd2 : deriv (deriv F) (‖x‖ ^ 2) =
      α / 2 * (α / 2 - 1) * (‖x‖ ^ 2 + t) ^ (α / 2 - 2) := by
    rw [hderiv_ev.deriv_eq]
    have hpos : 0 < ‖x‖ ^ 2 + t := add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht
    have h2 := (((hasDerivAt_id (‖x‖ ^ 2)).add_const t).rpow_const (p := α / 2 - 1)
      (Or.inl hpos.ne')).const_mul (α / 2)
    dsimp only [id] at h2
    rw [h2.deriv]
    ring_nf
  have hgrad_norm : ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x‖ ^ 2 =
      4 * ‖x‖ ^ 2 := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, fderiv_norm_sq_apply, RCLike.norm_nsmul ℝ,
      innerSL_apply_norm]
    norm_num
    ring
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 + t) ^ (α / 2)) =
      F ∘ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := rfl
  have hpos : 0 < ‖x‖ ^ 2 + t := add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht
  have hrpow : (‖x‖ ^ 2 + t) ^ (α / 2 - 1) = (‖x‖ ^ 2 + t) ^ (α / 2 - 2) * (‖x‖ ^ 2 + t) := by
    rw [← Real.rpow_add_one hpos.ne']
    ring_nf
  rw [hcomp, hF.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) hq,
    hd1, hd2, hgrad_norm, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, hrpow]
  ring

private lemma sq_add_rpow_le_add {a t R p : ℝ} (ha : 0 < a) (haR : a ≤ R)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (a ^ 2 + t) ^ p ≤ (R ^ 2 + 1) ^ p + a ^ (2 * p) := by
  have hpos1 : 0 ≤ (R ^ 2 + 1) ^ p := Real.rpow_nonneg (by positivity) p
  have hpos2 : 0 ≤ a ^ (2 * p) := Real.rpow_nonneg ha.le (2 * p)
  rcases le_total p 0 with hp | hp
  · have h1 : (a ^ 2 + t) ^ p ≤ (a ^ 2) ^ p :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha) (by linarith) hp
    have h2 : (a ^ 2) ^ p = a ^ (2 * p) := by
      rw [← Real.rpow_natCast_mul ha.le]
      norm_num
    linarith
  · have h1 : (a ^ 2 + t) ^ p ≤ (R ^ 2 + 1) ^ p :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) hp
    linarith

private lemma locallyIntegrable_norm_rpow {n : ℕ} {s : ℝ} (hs : -(n : ℝ) < s) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s) volume := by
  have h := TauCeti.locallyIntegrable_norm_sub_rpow (E := EuclideanSpace ℝ (Fin n))
    (mu := volume) (s := s) (by simpa [finrank_euclideanSpace_fin] using hs) 0
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp [norm_neg]

/-- **Distributional Laplacian of radial powers `‖x‖ ^ α`.** For `n ≥ 3`, `2 - n < α`, and any
`C²` function `ψ` with compact support on `EuclideanSpace ℝ (Fin n)`,
`∫ x, Δ ψ x * ‖x‖ ^ α = α * (α + n - 2) * ∫ x, ψ x * ‖x‖ ^ (α - 2)`. -/
theorem integral_laplacian_mul_norm_rpow {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα : 2 - (n : ℝ) < α) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, Δ ψ x * ‖x‖ ^ α = α * (α + (n : ℝ) - 2) * ∫ x, ψ x * ‖x‖ ^ (α - 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hΔR : tsupport (Δ ψ) ⊆ closedBall 0 R := (TauCeti.tsupport_laplacian_subset ψ).trans hR
  -- Green's second identity for the smooth regularizations `g_t(x) = (‖x‖^2 + t)^(α/2)`, `t > 0`.
  have hgreen : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∫ x, Δ ψ x * (‖x‖ ^ 2 + t) ^ (α / 2) =
        ∫ x, ψ x * (α * (‖x‖ ^ 2 + t) ^ (α / 2 - 2) *
          ((α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t)) :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
      rw [integral_laplacian_mul_eq_integral_mul_laplacian hψ hc
        (contDiff_norm_sq_add_rpow α ht)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [laplacian_norm_sq_add_rpow α ht x]
  -- Dominated convergence for the left-hand side.
  have hboundL_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      |Δ ψ x| * ((R ^ 2 + 1) ^ (α / 2) + ‖x‖ ^ α)) := by
    have hloc : LocallyIntegrable
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (R ^ 2 + 1) ^ (α / 2) + ‖x‖ ^ α) volume :=
      (locallyIntegrable_const _).add (locallyIntegrable_norm_rpow (by linarith))
    simpa [smul_eq_mul, mul_comm] using hloc.integrable_smul_right_of_hasCompactSupport
      hψ.continuous_laplacian.abs (hc.laplacian.comp_left abs_zero)
  have hlimL : Tendsto (fun t : ℝ ↦ ∫ x, Δ ψ x * (‖x‖ ^ 2 + t) ^ (α / 2)) (𝓝[>] 0)
      (𝓝 (∫ x, Δ ψ x * ‖x‖ ^ α)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ |Δ ψ x| * ((R ^ 2 + 1) ^ (α / 2) + ‖x‖ ^ α)) ?_ ?_ hboundL_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (hψ.continuous_laplacian.mul (contDiff_norm_sq_add_rpow α ht).continuous)
        |>.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg _) ht.1.le) _)]
      by_cases hxR : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hle := sq_add_rpow_le_add (norm_pos_iff.mpr hx) (mem_closedBall_zero_iff.mp hxR)
          ht.1.le ht.2 (p := α / 2)
        simpa [show 2 * (α / 2) = α by ring] using hle
      · have h0 : Δ ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' ↦ hxR (hΔR hx'))
        simp [h0]
    · filter_upwards [hae] with x hx
      have h1 := (TauCeti.tendsto_sq_add_rpow (e := α / 2)
        (Or.inl (norm_ne_zero_iff.mpr hx))).const_mul (Δ ψ x)
      simpa [add_zero, Real.sq_rpow_div_two (norm_nonneg x)] using h1
  -- Dominated convergence for the right-hand side.
  set C : ℝ := |α| * (|α + (n : ℝ) - 2| + (n : ℝ))
  have hC0 : 0 ≤ C := by positivity
  have hboundR_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      |ψ x| * (C * ((R ^ 2 + 1) ^ (α / 2 - 1) + ‖x‖ ^ (α - 2)))) := by
    have hloc : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        C * ((R ^ 2 + 1) ^ (α / 2 - 1) + ‖x‖ ^ (α - 2))) volume :=
      ((locallyIntegrable_const _).add
        (locallyIntegrable_norm_rpow (s := α - 2) (by linarith))).smul C
    simpa [smul_eq_mul, mul_comm] using hloc.integrable_smul_right_of_hasCompactSupport
      hψ.continuous.abs (hc.comp_left abs_zero)
  have hlimR : Tendsto (fun t : ℝ ↦ ∫ x, ψ x * (α * (‖x‖ ^ 2 + t) ^ (α / 2 - 2) *
        ((α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t))) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x * (α * (α + (n : ℝ) - 2) * ‖x‖ ^ (α - 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ |ψ x| * (C * ((R ^ 2 + 1) ^ (α / 2 - 1) + ‖x‖ ^ (α - 2)))) ?_ ?_ hboundR_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          α * (‖x‖ ^ 2 + t) ^ (α / 2 - 2) *
            ((α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t)) :=
        (continuous_const.mul (((continuous_norm.pow 2).add continuous_const).rpow_const
          fun x ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht).ne')).mul
          ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
      exact (hψ.continuous.mul hcont).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hxR : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hpos : 0 < ‖x‖ ^ 2 + t := add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) ht.1
        have hrpow : (‖x‖ ^ 2 + t) ^ (α / 2 - 2) * (‖x‖ ^ 2 + t) =
            (‖x‖ ^ 2 + t) ^ (α / 2 - 1) := by
          rw [← Real.rpow_add_one hpos.ne']
          ring_nf
        have hlin : |(α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t| ≤
            (|α + (n : ℝ) - 2| + (n : ℝ)) * (‖x‖ ^ 2 + t) := by
          calc |(α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t|
              ≤ |(α + (n : ℝ) - 2) * ‖x‖ ^ 2| + |(n : ℝ) * t| := abs_add_le _ _
            _ = |α + (n : ℝ) - 2| * ‖x‖ ^ 2 + (n : ℝ) * t := by
                have hnt : |(n : ℝ) * t| = (n : ℝ) * t :=
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) ht.1.le)
                rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖), hnt]
            _ ≤ |α + (n : ℝ) - 2| * (‖x‖ ^ 2 + t) + (n : ℝ) * (‖x‖ ^ 2 + t) := by
                have h1 : |α + (n : ℝ) - 2| * ‖x‖ ^ 2 ≤ |α + (n : ℝ) - 2| * (‖x‖ ^ 2 + t) :=
                  mul_le_mul_of_nonneg_left (by linarith [ht.1]) (abs_nonneg _)
                have h2 : (n : ℝ) * t ≤ (n : ℝ) * (‖x‖ ^ 2 + t) :=
                  mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x‖]) (Nat.cast_nonneg n)
                linarith
            _ = (|α + (n : ℝ) - 2| + (n : ℝ)) * (‖x‖ ^ 2 + t) := by ring
        have hle := sq_add_rpow_le_add (norm_pos_iff.mpr hx) (mem_closedBall_zero_iff.mp hxR)
          ht.1.le ht.2 (p := α / 2 - 1)
        have hexp : 2 * (α / 2 - 1) = α - 2 := by ring
        rw [hexp] at hle
        calc |α * (‖x‖ ^ 2 + t) ^ (α / 2 - 2) * ((α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t)|
            = |α| * (‖x‖ ^ 2 + t) ^ (α / 2 - 2) *
                |(α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
          _ ≤ |α| * (‖x‖ ^ 2 + t) ^ (α / 2 - 2) *
                ((|α + (n : ℝ) - 2| + (n : ℝ)) * (‖x‖ ^ 2 + t)) :=
              mul_le_mul_of_nonneg_left hlin (by positivity)
          _ = C * ((‖x‖ ^ 2 + t) ^ (α / 2 - 2) * (‖x‖ ^ 2 + t)) := by dsimp [C]; ring
          _ = C * (‖x‖ ^ 2 + t) ^ (α / 2 - 1) := by rw [hrpow]
          _ ≤ C * ((R ^ 2 + 1) ^ (α / 2 - 1) + ‖x‖ ^ (α - 2)) :=
              mul_le_mul_of_nonneg_left hle hC0
      · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' ↦ hxR (hR hx'))
        simp [h0]
    · filter_upwards [hae] with x hx
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have ht1 := (TauCeti.tendsto_sq_add_rpow (e := α / 2 - 2)
        (Or.inl (norm_ne_zero_iff.mpr hx))).const_mul α
      have ht2 : Tendsto (fun t : ℝ ↦ (α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * t) (𝓝[>] 0)
          (𝓝 ((α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * 0)) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (n : ℝ))
      have ht3 := (ht1.mul ht2).const_mul (ψ x)
      have hlim_eq : ψ x * (α * (‖x‖ ^ 2 + 0) ^ (α / 2 - 2) *
          ((α + (n : ℝ) - 2) * ‖x‖ ^ 2 + (n : ℝ) * 0)) =
          ψ x * (α * (α + (n : ℝ) - 2) * ‖x‖ ^ (α - 2)) := by
        rw [add_zero, mul_zero, add_zero]
        have hpow : (‖x‖ ^ 2) ^ (α / 2 - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (α - 2) := by
          rw [← Real.rpow_natCast_mul hpos.le, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hpos]
          congr 1
          norm_num
          ring
        calc ψ x * (α * (‖x‖ ^ 2) ^ (α / 2 - 2) * ((α + (n : ℝ) - 2) * ‖x‖ ^ 2))
            = ψ x * (α * (α + (n : ℝ) - 2) * ((‖x‖ ^ 2) ^ (α / 2 - 2) * ‖x‖ ^ 2)) := by ring
          _ = _ := by rw [hpow]
      rwa [hlim_eq] at ht3
  have heq := tendsto_nhds_unique (hlimL.congr' hgreen) hlimR
  rw [heq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-! ### 4. Distributional Fundamental Solution for `(-Δ)^m` -/

private lemma hasCompactSupport_iteratedLaplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) {f : E → ℝ}
    (hc : HasCompactSupport f) : HasCompactSupport (iteratedLaplacian k f) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [iteratedLaplacian_succ]
    exact ih.laplacian

private lemma integral_iteratedLaplacian_mul_norm_rpow {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {α : ℝ} (hα : 2 * (k : ℝ) - (n : ℝ) < α)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (2 * k : ℕ) φ)
    (hc : HasCompactSupport φ) :
    ∫ x, iteratedLaplacian k φ x * ‖x‖ ^ α =
      (∏ j ∈ Finset.range k, (α - 2 * (j : ℝ)) * (α - 2 * (j : ℝ) + (n : ℝ) - 2)) *
        ∫ x, φ x * ‖x‖ ^ (α - 2 * (k : ℝ)) := by
  induction k generalizing φ with
  | zero =>
    simp
  | succ k ih =>
    have hΔφ : ContDiff ℝ (2 * k : ℕ) (Δ φ) := by
      refine hφ.laplacian ?_
      have hcast : 2 * k + 2 = 2 * (k + 1) := by omega
      have hcast' : ((2 * k : ℕ) : WithTop ℕ∞) + 2 = ((2 * (k + 1) : ℕ) : WithTop ℕ∞) := by
        rw [← hcast, Nat.cast_add]
        rfl
      exact hcast'.le
    have hφ2 : ContDiff ℝ 2 φ :=
      hφ.of_le (by exact_mod_cast (show 2 ≤ 2 * (k + 1) by omega))
    have hαk : 2 * (k : ℝ) - (n : ℝ) < α := by
      push_cast at hα
      linarith
    have hαstep : 2 - (n : ℝ) < α - 2 * (k : ℝ) := by
      push_cast at hα
      linarith
    rw [iteratedLaplacian_succ', ih hαk hΔφ hc.laplacian,
      integral_laplacian_mul_norm_rpow hn hαstep hφ2 hc, Finset.prod_range_succ]
    have hexp : α - 2 * (k : ℝ) - 2 = α - 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp]
    ring

/-- **Distributional fundamental solution of `(-Δ)^m` at the origin.** For odd `n ≥ 3` with
`n < 2 * m` and any `C^{2m}` compactly supported test function `φ`,
`∫ x, (-1)^m * Δ^m φ x * K_{m,n}(x) = φ 0`. -/
theorem integral_iteratedLaplacian_mul_polyharmonicKernel {m n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) (hmn : n < 2 * m)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (2 * m : ℕ) φ)
    (hc : HasCompactSupport φ) :
    ∫ x, (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m φ x *
        polyharmonicKernel m n x = φ 0 := by
  have hm1 : 1 ≤ m := by omega
  have hle_exp : n ≤ 2 * m := hmn.le
  have hΔφ : ContDiff ℝ (2 * (m - 1) : ℕ) (Δ φ) := by
    refine hφ.laplacian ?_
    have hcast : 2 * (m - 1) + 2 = 2 * m := by omega
    have hcast' : ((2 * (m - 1) : ℕ) : WithTop ℕ∞) + 2 = ((2 * m : ℕ) : WithTop ℕ∞) := by
      rw [← hcast, Nat.cast_add]
      rfl
    exact hcast'.le
  have hφ2 : ContDiff ℝ 2 φ :=
    hφ.of_le (by exact_mod_cast (show 2 ≤ 2 * m by omega))
  have hpull : ∫ x, (-1 : ℝ) ^ m * iteratedLaplacian m φ x * polyharmonicKernel m n x =
      (-1 : ℝ) ^ m * polyharmonicFundConst m n *
        ∫ x, iteratedLaplacian (m - 1) (Δ φ) x * ‖x‖ ^ ((2 * m : ℝ) - (n : ℝ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hm_succ : m = (m - 1) + 1 := by omega
    have hstep : iteratedLaplacian m φ x = iteratedLaplacian (m - 1) (Δ φ) x := by
      conv_lhs => rw [hm_succ]
      rw [iteratedLaplacian_succ']
    have hrpow : ‖x‖ ^ (2 * m - n : ℕ) = ‖x‖ ^ ((2 * m : ℝ) - (n : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hle_exp]
      push_cast
      rfl
    dsimp only
    rw [polyharmonicKernel_def, hstep, hrpow]
    ring
  have hα : 2 * ((m - 1 : ℕ) : ℝ) - (n : ℝ) < (2 * m : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    linarith
  have hiter := integral_iteratedLaplacian_mul_norm_rpow hn (m - 1) hα hΔφ hc.laplacian
  have hexp_end : (2 * m : ℝ) - (n : ℝ) - 2 * ((m - 1 : ℕ) : ℝ) = 2 - (n : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    ring
  rw [hexp_end] at hiter
  have hprod_eq :
      (∏ j ∈ Finset.range (m - 1),
        (((2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ)) *
          ((2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ) + (n : ℝ) - 2))) =
      ∏ j ∈ Finset.range (m - 1),
        (((2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ)) * ((2 * m : ℝ) - 2 - 2 * (j : ℝ))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod_eq] at hiter
  set ω := (n : ℝ) * ((n : ℝ) - 2) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_ne : ω ≠ 0 := by
    have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith))
      (TauCeti.volume_real_unitBall_pos n).ne'
  have hnewt : ∫ x, Δ φ x * ‖x‖ ^ (2 - (n : ℝ)) = ω * (-φ 0) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ Δ φ x * ‖x‖ ^ (2 - (n : ℝ))) =
        fun x ↦ ω * (Δ φ x * TauCeti.newtonianKernel n x) := by
      funext x
      rw [TauCeti.newtonianKernel_def]
      change Δ φ x * ‖x‖ ^ (2 - (n : ℝ)) = ω * (Δ φ x * (ω⁻¹ * ‖x‖ ^ (2 - (n : ℝ))))
      field_simp [hω_ne]
    rw [hfun, integral_const_mul,
      TauCeti.integral_laplacian_mul_newtonianKernel (by omega) (by omega) hφ2 hc]
  have hsign : (-1 : ℝ) ^ m * (-1) = (-1 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  have hfac_ne := polyharmonicFundFactor_ne_zero hodd hn hmn
  rw [hpull, hiter, hnewt, polyharmonicFundConst_def]
  calc (-1 : ℝ) ^ m * (polyharmonicFundFactor m n)⁻¹ *
        ((∏ j ∈ Finset.range (m - 1),
            (((2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ)) * ((2 * m : ℝ) - 2 - 2 * (j : ℝ)))) *
          (ω * -φ 0))
      = (polyharmonicFundFactor m n)⁻¹ *
          (((-1 : ℝ) ^ m * (-1)) *
            (∏ j ∈ Finset.range (m - 1),
              (((2 * m : ℝ) - (n : ℝ) - 2 * (j : ℝ)) * ((2 * m : ℝ) - 2 - 2 * (j : ℝ)))) *
            ω) * φ 0 := by ring
    _ = (polyharmonicFundFactor m n)⁻¹ * polyharmonicFundFactor m n * φ 0 := by
        rw [hsign, polyharmonicFundFactor_def]
    _ = φ 0 := by rw [inv_mul_cancel₀ hfac_ne, one_mul]

/-- **Distributional fundamental solution of `(-Δ)^m` at an arbitrary pole `a`.** For odd
`n ≥ 3` with `n < 2 * m` and any `C^{2m}` compactly supported test function `φ`,
`∫ x, (-1)^m * Δ^m φ x * K_{m,n}(x - a) = φ a`. -/
theorem integral_iteratedLaplacian_mul_polyharmonicKernel_sub {m n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) (hmn : n < 2 * m)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (2 * m : ℕ) φ)
    (hc : HasCompactSupport φ) (a : EuclideanSpace ℝ (Fin n)) :
    ∫ x, (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m φ x *
        polyharmonicKernel m n (x - a) = φ a := by
  have h := integral_iteratedLaplacian_mul_polyharmonicKernel hodd hn hmn
    (φ := fun y ↦ φ (y + a)) (hφ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight a))
  rw [iteratedLaplacian_comp_add_right, zero_add] at h
  rw [← h, ← integral_add_right_eq_self _ a]
  simp

/-! ### 5. Potential Integrability, Polynomial Growth, Continuity, and Distributional PDE -/

private lemma norm_sub_pow_le_two_pow_mul {E : Type*} [SeminormedAddCommGroup E]
    (k : ℕ) (x y : E) :
    ‖x - y‖ ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k) := by
  calc ‖x - y‖ ^ k
      ≤ (‖x‖ + ‖y‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) k
    _ ≤ (2 * max ‖x‖ ‖y‖) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]) k
    _ = 2 ^ k * (max ‖x‖ ‖y‖) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (‖x‖ ^ k + ‖y‖ ^ k) := by
        gcongr
        rcases le_total ‖x‖ ‖y‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg x) k]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg y) k]
    _ ≤ 2 ^ k * ((1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k)) := by
        gcongr
        nlinarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg y) k]
    _ = 2 ^ k * (1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k) := by ring

private lemma continuous_polyharmonicKernel (m n : ℕ) :
    Continuous (polyharmonicKernel m n) := by
  rw [show polyharmonicKernel m n =
      fun x : EuclideanSpace ℝ (Fin n) ↦ polyharmonicFundConst m n * ‖x‖ ^ (2 * m - n : ℕ) from
        funext (polyharmonicKernel_def m n)]
  fun_prop

private lemma norm_polyharmonicKernel_sub_mul_le (m n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖polyharmonicKernel m n (x - y) * F y‖ ≤
      (|polyharmonicFundConst m n| * 2 ^ (2 * m - n) * (1 + ‖x‖ ^ (2 * m - n))) *
        ((1 + ‖y‖ ^ (2 * m - n)) * ‖F y‖) := by
  rw [polyharmonicKernel_def, norm_mul, norm_mul, Real.norm_eq_abs, norm_pow, norm_norm]
  have hle := norm_sub_pow_le_two_pow_mul (2 * m - n) x y
  calc |polyharmonicFundConst m n| * ‖x - y‖ ^ (2 * m - n) * ‖F y‖
      ≤ |polyharmonicFundConst m n| *
          (2 ^ (2 * m - n) * (1 + ‖x‖ ^ (2 * m - n)) * (1 + ‖y‖ ^ (2 * m - n))) * ‖F y‖ := by
        gcongr
    _ = _ := by ring

/-- Pointwise integrability of the polyharmonic potential integrand against a measurable weighted
integrable source `F`. -/
theorem integrable_polyharmonicKernel_sub_mul {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖))
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ polyharmonicKernel m n (x - y) * F y) := by
  refine (hF.const_mul
    (|polyharmonicFundConst m n| * 2 ^ (2 * m - n) * (1 + ‖x‖ ^ (2 * m - n)))).mono' ?_
    (ae_of_all _ fun y ↦ norm_polyharmonicKernel_sub_mul_le m n F x y)
  exact (((continuous_polyharmonicKernel m n).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hFm

/-- Polynomial growth bound of order `2 * m - n` for the polyharmonic potential of a weighted
integrable source `F`. -/
theorem polyharmonicPotential_growth {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖)) :
    ∃ C ≥ 0, ∀ x, |polyharmonicPotential m n F x| ≤ C * (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by
  set I : ℝ := ∫ y, (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖
  have hI0 : 0 ≤ I := integral_nonneg fun y ↦ by positivity
  refine ⟨|polyharmonicFundConst m n| * 2 ^ (2 * m - n) * I, by positivity, fun x ↦ ?_⟩
  rw [polyharmonicPotential_def, ← Real.norm_eq_abs]
  have hle := norm_integral_le_of_norm_le
    (hF.const_mul (|polyharmonicFundConst m n| * 2 ^ (2 * m - n) * (1 + ‖x‖ ^ (2 * m - n))))
    (ae_of_all _ fun y ↦ norm_polyharmonicKernel_sub_mul_le m n F x y)
  rw [integral_const_mul] at hle
  linarith

/-- Continuity of the polyharmonic potential for any measurable weighted integrable source `F`. -/
theorem continuous_polyharmonicPotential {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖)) :
    Continuous (polyharmonicPotential m n F) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [show polyharmonicPotential m n F =
      fun x ↦ ∫ y, polyharmonicKernel m n (x - y) * F y from
        funext (polyharmonicPotential_def m n F)]
  set M : ℝ := |polyharmonicFundConst m n| * 2 ^ (2 * m - n) * (1 + (‖x₀‖ + 1) ^ (2 * m - n))
  refine continuousAt_of_dominated
    (bound := fun y ↦ M * ((1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖))
    (Eventually.of_forall fun x ↦
      (((continuous_polyharmonicKernel m n).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hFm)
    ?_ (hF.const_mul M) ?_
  · filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
    refine ae_of_all _ fun y ↦ (norm_polyharmonicKernel_sub_mul_le m n F x y).trans ?_
    have hxle : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hdist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hx
      linarith [norm_sub_norm_le x x₀]
    have hpow : 1 + ‖x‖ ^ (2 * m - n) ≤ 1 + (‖x₀‖ + 1) ^ (2 * m - n) := by
      gcongr
    dsimp only [M]
    gcongr
  · refine ae_of_all _ fun y ↦ ?_
    exact (((continuous_polyharmonicKernel m n).comp
      (continuous_id.sub continuous_const)).mul continuous_const).continuousAt

/-- **Distributional polyharmonic PDE for the polyharmonic potential.** For odd `n ≥ 3` with
`n < 2 * m`, a measurable weighted integrable source `F`, and any `C^{2m}` compactly supported
test function `φ`, `∫ x, (-1)^m * Δ^m φ x * (K_{m,n} * F)(x) = ∫ y, φ y * F y`. -/
theorem integral_iteratedLaplacian_mul_polyharmonicPotential {m n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) (hmn : n < 2 * m)
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (2 * m : ℕ) φ)
    (hc : HasCompactSupport φ) :
    ∫ x, (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m φ x *
        polyharmonicPotential m n F x = ∫ y, φ y * F y := by
  have hcont_Lφ : Continuous (iteratedLaplacian m φ) :=
    (hφ.iteratedLaplacian (k := 0) (by simp)).continuous
  have hc_Lφ : HasCompactSupport (iteratedLaplacian m φ) :=
    hasCompactSupport_iteratedLaplacian m hc
  have hstep1 : ∫ x, (-1 : ℝ) ^ m * iteratedLaplacian m φ x * polyharmonicPotential m n F x =
      ∫ x, ∫ y, (-1 : ℝ) ^ m * iteratedLaplacian m φ x *
        (polyharmonicKernel m n (x - y) * F y) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [polyharmonicPotential_def, ← integral_const_mul]
  have hprod_int : Integrable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
      (-1 : ℝ) ^ m * iteratedLaplacian m φ x * (polyharmonicKernel m n (x - y) * F y))
      (volume.prod volume) := by
    let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      |iteratedLaplacian m φ x| *
        (|polyharmonicFundConst m n| * 2 ^ (2 * m - n) * (1 + ‖x‖ ^ (2 * m - n)))
    let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖
    have hg₁ : Integrable g₁ volume := by
      have hcont : Continuous g₁ := by
        dsimp [g₁]
        fun_prop
      have hcs : HasCompactSupport g₁ := (hc_Lφ.comp_left abs_zero).mul_right
      exact hcont.integrable_of_hasCompactSupport hcs
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        g₁ p.1 * g₂ p.2) (volume.prod volume) := hg₁.mul_prod hF
    refine hdom.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (-1 : ℝ) ^ m * iteratedLaplacian m φ p.1 * polyharmonicKernel m n (p.1 - p.2)) :=
        ((continuous_const.mul (hcont_Lφ.comp continuous_fst)).mul
          ((continuous_polyharmonicKernel m n).comp (continuous_fst.sub continuous_snd)))
      have heq : (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
            (-1 : ℝ) ^ m * iteratedLaplacian m φ x * (polyharmonicKernel m n (x - y) * F y)) =
          fun p ↦ ((-1 : ℝ) ^ m * iteratedLaplacian m φ p.1 *
            polyharmonicKernel m n (p.1 - p.2)) * F p.2 := by
        funext ⟨x, y⟩
        simp [Function.uncurry, mul_assoc]
      rw [heq]
      exact h1.aestronglyMeasurable.mul hFm.comp_snd
    · simp only [Function.uncurry, norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      have hle := norm_polyharmonicKernel_sub_mul_le m n F p.1 p.2
      rw [Real.norm_eq_abs, abs_mul] at hle
      calc |iteratedLaplacian m φ p.1| * (|polyharmonicKernel m n (p.1 - p.2)| * |F p.2|)
          ≤ |iteratedLaplacian m φ p.1| *
              ((|polyharmonicFundConst m n| * 2 ^ (2 * m - n) * (1 + ‖p.1‖ ^ (2 * m - n))) *
                ((1 + ‖p.2‖ ^ (2 * m - n)) * ‖F p.2‖)) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = g₁ p.1 * g₂ p.2 := by dsimp [g₁, g₂]; ring
  rw [hstep1, integral_integral_swap hprod_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hmul : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (-1 : ℝ) ^ m * iteratedLaplacian m φ x * (polyharmonicKernel m n (x - y) * F y)) =
      fun x ↦ ((-1 : ℝ) ^ m * iteratedLaplacian m φ x * polyharmonicKernel m n (x - y)) * F y := by
    funext x; ring
  dsimp only
  rw [hmul, integral_mul_const,
    integral_iteratedLaplacian_mul_polyharmonicKernel_sub hodd hn hmn hφ hc y]

/-! ### 6. Concrete Sign Witnesses -/

/-- Concrete witness at `(m, n) = (2, 3)`: `polyharmonicFundConst 2 3 < 0`. -/
theorem polyharmonicFundConst_two_three_neg : polyharmonicFundConst 2 3 < 0 := by
  rw [polyharmonicFundConst_def, polyharmonicFundFactor_def]
  have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.volume_real_unitBall_pos 3
  rw [show 2 - 1 = 1 by rfl, Finset.prod_range_one]
  norm_num
  linarith

/-- Concrete witness at `(m, n) = (3, 3)`: `0 < polyharmonicFundConst 3 3`. -/
theorem polyharmonicFundConst_three_three_pos : 0 < polyharmonicFundConst 3 3 := by
  rw [polyharmonicFundConst_def, polyharmonicFundFactor_def]
  have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.volume_real_unitBall_pos 3
  rw [show 3 - 1 = 2 by rfl, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num
  positivity

end InnerProductSpace

end
