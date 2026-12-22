module

public import PaperLib.NumberTheory.ExponentialSum.AProcess
public import PaperLib.NumberTheory.ExponentialSum.Monomial.JetExponentPair

import PaperLib.NumberTheory.ExponentialSum.BProcess
import PaperLib.NumberTheory.ExponentialSum.SawtoothSum

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite-Jet Exponent-Pair Processes, Monotonicity, and Explicit Witnesses

This module bridges the finite-jet monomial phase and exponent-pair predicates of
`PaperLib.NumberTheory.ExponentialSum.Monomial.JetExponentPair`
(`CircleMethod.HasMonomialSmoothScaleUpTo`, `CircleMethod.IsFiniteJetExponentPair`) with the
Graham--Kolesnik finite-order framework of
`PaperLib.NumberTheory.ExponentialSum.ExponentPairOrder`
(`CircleMethod.HasMonomialSmoothScaleOrder`, `CircleMethod.IsGKExponentPair`), transfers the
$A$-process, $B$-process, and convex interpolation to `CircleMethod.IsFiniteJetExponentPair`,
proves monotonicity in $(\kappa, \lambda)$, and derives explicit finite-jet exponent-pair
witnesses under standard Lean axioms:

- **Equivalence of finite-jet and Graham--Kolesnik predicates**
  (`CircleMethod.hasMonomialSmoothScaleUpTo_eq_hasMonomialSmoothScaleOrder`,
  `CircleMethod.hasMonomialSmoothScaleUpTo_iff_hasMonomialSmoothScaleOrder`,
  `CircleMethod.IsGKExponentPair.isFiniteJetExponentPair`,
  `CircleMethod.IsFiniteJetExponentPair.isGKExponentPair`,
  `CircleMethod.isGKExponentPair_iff_isFiniteJetExponentPair`): exact equality of the finite-jet
  and finite-order monomial smooth-scale conditions and logical equivalence between
  `CircleMethod.IsGKExponentPair` and `CircleMethod.IsFiniteJetExponentPair`.
- **$A$-process, $B$-process, convex interpolation, and monotonicity**
  (`CircleMethod.IsFiniteJetExponentPair.aProcess`,
  `CircleMethod.IsFiniteJetExponentPair.bProcess`,
  `CircleMethod.IsFiniteJetExponentPair.convex`,
  `CircleMethod.IsGKExponentPair.mono`,
  `CircleMethod.IsFiniteJetExponentPair.mono`): Weyl--van der Corput $A$-differencing, van der
  Corput $B$-differencing, convex interpolation, and monotonicity
  $(\kappa_0, \lambda_0) \le (\kappa_1, \lambda_1)$ within $[0, 1/2] \times [1/2, 1]$.
- **Explicit Graham--Kolesnik finite-jet exponent-pair witnesses**: $(1/6, 2/3)$,
  $(1/14, 11/14)$, $(2/7, 4/7)$, and $(1/9, 13/18)$.

## Main declarations

- `CircleMethod.hasMonomialSmoothScaleUpTo_eq_hasMonomialSmoothScaleOrder`,
  `CircleMethod.hasMonomialSmoothScaleUpTo_iff_hasMonomialSmoothScaleOrder`: equivalence between
  `HasMonomialSmoothScaleUpTo` and `HasMonomialSmoothScaleOrder`.
- `CircleMethod.IsGKExponentPair.isFiniteJetExponentPair`,
  `CircleMethod.IsFiniteJetExponentPair.isGKExponentPair`,
  `CircleMethod.isGKExponentPair_iff_isFiniteJetExponentPair`: equivalence between
  `IsGKExponentPair` and `IsFiniteJetExponentPair`.
- `CircleMethod.IsFiniteJetExponentPair.aProcess`,
  `CircleMethod.IsFiniteJetExponentPair.bProcess`,
  `CircleMethod.IsFiniteJetExponentPair.convex`: $A$-process, $B$-process, and convex
  interpolation for `IsFiniteJetExponentPair`.
- `CircleMethod.IsGKExponentPair.mono`, `CircleMethod.IsFiniteJetExponentPair.mono`:
  monotonicity of finite-order and finite-jet exponent pairs.
- `CircleMethod.isFiniteJetExponentPair_one_sixth_two_thirds`,
  `CircleMethod.isFiniteJetExponentPair_one_fourteenth_eleven_fourteenths`,
  `CircleMethod.isFiniteJetExponentPair_two_sevenths_four_sevenths`,
  `CircleMethod.isFiniteJetExponentPair_one_ninth_thirteen_eighteenths`:
  explicit finite-jet exponent-pair witnesses.

## References

* Wei Zhang, *On fractional sums of the divisor functions*, arXiv:2207.00923 (2022) (source
  licensed under CC0 1.0).
-/

public section

namespace CircleMethod

/-! ### Equivalence of finite-jet and Graham--Kolesnik predicates -/

section Equivalence

/-- Exact equality between `CircleMethod.HasMonomialSmoothScaleUpTo` and
`CircleMethod.HasMonomialSmoothScaleOrder`. -/
theorem hasMonomialSmoothScaleUpTo_eq_hasMonomialSmoothScaleOrder
    (P : ℕ) (g : ℝ → ℝ) (B h s A ε : ℝ) :
    HasMonomialSmoothScaleUpTo P g B h s A ε = HasMonomialSmoothScaleOrder P g B h s A ε := by
  rw [hasMonomialSmoothScaleUpTo_def, hasMonomialSmoothScaleOrder_def]

/-- Logical equivalence between `CircleMethod.HasMonomialSmoothScaleUpTo` and
`CircleMethod.HasMonomialSmoothScaleOrder`. -/
theorem hasMonomialSmoothScaleUpTo_iff_hasMonomialSmoothScaleOrder
    {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ} :
    HasMonomialSmoothScaleUpTo P g B h s A ε ↔ HasMonomialSmoothScaleOrder P g B h s A ε :=
  Iff.of_eq (hasMonomialSmoothScaleUpTo_eq_hasMonomialSmoothScaleOrder P g B h s A ε)

/-- Every finite-order Graham--Kolesnik exponent pair (`CircleMethod.IsGKExponentPair`) is a
finite-jet exponent pair (`CircleMethod.IsFiniteJetExponentPair`). -/
theorem IsGKExponentPair.isFiniteJetExponentPair {κ lam : ℝ}
    (hpair : IsGKExponentPair κ lam) : IsFiniteJetExponentPair κ lam := by
  rcases isGKExponentPair_iff.mp hpair with ⟨hκ0, hκ1, hlam0, hlam1, hbd⟩
  refine isFiniteJetExponentPair_iff.mpr ⟨hκ0, hκ1, hlam0, hlam1, fun s hs ↦ ?_⟩
  obtain ⟨P, _, ε, hε0, hε1, C, hC, hsum⟩ := hbd s hs
  exact ⟨P, ε, hε0, hε1, C, hC, fun B h A g hB hh1 hhB hA hg ↦
    hsum B h A g hB hh1 hhB hA
      (hasMonomialSmoothScaleUpTo_iff_hasMonomialSmoothScaleOrder.mp hg)⟩

/-- Every finite-jet exponent pair (`CircleMethod.IsFiniteJetExponentPair`) is a finite-order
Graham--Kolesnik exponent pair (`CircleMethod.IsGKExponentPair`), obtained by raising the jet
truncation order to `max P 2`. -/
theorem IsFiniteJetExponentPair.isGKExponentPair {κ lam : ℝ}
    (hpair : IsFiniteJetExponentPair κ lam) : IsGKExponentPair κ lam := by
  rcases isFiniteJetExponentPair_iff.mp hpair with ⟨hκ0, hκ1, hlam0, hlam1, hbd⟩
  refine isGKExponentPair_iff.mpr ⟨hκ0, hκ1, hlam0, hlam1, fun s hs ↦ ?_⟩
  obtain ⟨P, ε, hε0, hε1, C, hC, hsum⟩ := hbd s hs
  exact ⟨max P 2, le_max_right P 2, ε, hε0, hε1, C, hC, fun B h A g hB hh1 hhB hA hg ↦
    hsum B h A g hB hh1 hhB hA
      (hasMonomialSmoothScaleUpTo_iff_hasMonomialSmoothScaleOrder.mpr
        (hg.mono_order (le_max_left P 2)))⟩

/-- Equivalence between `CircleMethod.IsGKExponentPair` and
`CircleMethod.IsFiniteJetExponentPair`. -/
theorem isGKExponentPair_iff_isFiniteJetExponentPair {κ lam : ℝ} :
    IsGKExponentPair κ lam ↔ IsFiniteJetExponentPair κ lam :=
  ⟨IsGKExponentPair.isFiniteJetExponentPair, IsFiniteJetExponentPair.isGKExponentPair⟩

end Equivalence

/-! ### Processes, convex interpolation, and monotonicity -/

section ProcessesAndMonotonicity

/-- Weyl--van der Corput $A$-process for `CircleMethod.IsFiniteJetExponentPair`: if
$(\kappa, \lambda)$ is a finite-jet exponent pair, then
$\bigl(\kappa / (2\kappa + 2),\; (\kappa + \lambda + 1) / (2\kappa + 2)\bigr)$ is also a
finite-jet exponent pair. -/
theorem IsFiniteJetExponentPair.aProcess {κ lam : ℝ}
    (hpair : IsFiniteJetExponentPair κ lam) :
    IsFiniteJetExponentPair (κ / (2 * κ + 2)) ((κ + lam + 1) / (2 * κ + 2)) :=
  hpair.isGKExponentPair.aProcess.isFiniteJetExponentPair

/-- Van der Corput $B$-process for `CircleMethod.IsFiniteJetExponentPair`: if
$(\kappa, \lambda)$ is a finite-jet exponent pair satisfying $\lambda > 1/2$ or $\kappa = 1/2$,
then $(\lambda - 1/2, \kappa + 1/2)$ is also a finite-jet exponent pair. -/
theorem IsFiniteJetExponentPair.bProcess {κ lam : ℝ}
    (hpair : IsFiniteJetExponentPair κ lam) (hlam : 1 / 2 < lam ∨ κ = 1 / 2) :
    IsFiniteJetExponentPair (lam - 1 / 2) (κ + 1 / 2) :=
  (hpair.isGKExponentPair.bProcess hlam).isFiniteJetExponentPair

/-- Convex interpolation of finite-jet exponent pairs: if $(\kappa_1, \lambda_1)$ and
$(\kappa_2, \lambda_2)$ satisfy `CircleMethod.IsFiniteJetExponentPair` and $0 \le \theta \le 1$,
then $\bigl((1 - \theta)\kappa_1 + \theta\kappa_2,\;
(1 - \theta)\lambda_1 + \theta\lambda_2\bigr)$ also satisfies
`CircleMethod.IsFiniteJetExponentPair`. -/
theorem IsFiniteJetExponentPair.convex {κ₁ lam₁ κ₂ lam₂ θ : ℝ}
    (h1 : IsFiniteJetExponentPair κ₁ lam₁) (h2 : IsFiniteJetExponentPair κ₂ lam₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsFiniteJetExponentPair ((1 - θ) * κ₁ + θ * κ₂) ((1 - θ) * lam₁ + θ * lam₂) :=
  (h1.isGKExponentPair.convex h2.isGKExponentPair hθ0 hθ1).isFiniteJetExponentPair

/-- Monotonicity of finite-order Graham--Kolesnik exponent pairs: if $(\kappa_0, \lambda_0)$
satisfies `CircleMethod.IsGKExponentPair` and $\kappa_0 \le \kappa_1 \le 1/2$,
$\lambda_0 \le \lambda_1 \le 1$, then $(\kappa_1, \lambda_1)$ also satisfies
`CircleMethod.IsGKExponentPair`. -/
theorem IsGKExponentPair.mono {κ₀ lam₀ κ₁ lam₁ : ℝ} (hpair : IsGKExponentPair κ₀ lam₀)
    (hκ_le : κ₀ ≤ κ₁) (hκ₁ : κ₁ ≤ 1 / 2) (hlam_le : lam₀ ≤ lam₁) (hlam₁ : lam₁ ≤ 1) :
    IsGKExponentPair κ₁ lam₁ := by
  rcases isGKExponentPair_iff.mp hpair with ⟨hκ₀0, _, hlam₀0, _, hbd⟩
  have hκ₁0 : 0 ≤ κ₁ := hκ₀0.trans hκ_le
  have hlam₁0 : 1 / 2 ≤ lam₁ := hlam₀0.trans hlam_le
  refine isGKExponentPair_iff.mpr ⟨hκ₁0, hκ₁, hlam₁0, hlam₁, fun s hs ↦ ?_⟩
  obtain ⟨P, hP, ε, hε0, hε1, C₀, hC₀, hsum⟩ := hbd s hs
  set C_half : ℝ :=
    (18 * ((1 + ε) * s) + 112 * (1 + ε)) /
        Real.sqrt ((1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s) +
      1 / ((1 - ε) * (2 : ℝ) ^ (-s)) + 3
  set C : ℝ := max C₀ C_half
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left C₀ C_half)
  refine ⟨P, hP, ε, hε0, hε1, C, hC_pos, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  have hB_nn : 0 ≤ B := zero_le_one.trans hB
  by_cases hA_le : A ≤ 1
  · have hvdc := norm_sum_stdExp_le_half_half_of_hasMonomialSmoothScaleOrder hP hB hh1 hhB hA
      hε0.le (by linarith : ε < 1) hg
    have hA_pow : A ^ (1 / 2 : ℝ) ≤ A ^ κ₁ :=
      Real.rpow_le_rpow_of_exponent_ge hA hA_le hκ₁
    have hB_pow : B ^ (1 / 2 : ℝ) ≤ B ^ lam₁ :=
      Real.rpow_le_rpow_of_exponent_le hB hlam₁0
    have hmul : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤ A ^ κ₁ * B ^ lam₁ :=
      mul_le_mul hA_pow hB_pow (Real.rpow_nonneg hB_nn _) (Real.rpow_nonneg hA.le _)
    have hbrack : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ ≤ A ^ κ₁ * B ^ lam₁ + A⁻¹ := by
      gcongr
    have hbrack_nn : 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB_nn _))
        (inv_nonneg.mpr hA.le)
    exact hvdc.trans (mul_le_mul (le_max_right C₀ C_half) hbrack hbrack_nn hC_pos.le)
  · have hA_ge : 1 ≤ A := (lt_of_not_ge hA_le).le
    have hA_pow : A ^ κ₀ ≤ A ^ κ₁ := Real.rpow_le_rpow_of_exponent_le hA_ge hκ_le
    have hB_pow : B ^ lam₀ ≤ B ^ lam₁ := Real.rpow_le_rpow_of_exponent_le hB hlam_le
    have hmul : A ^ κ₀ * B ^ lam₀ ≤ A ^ κ₁ * B ^ lam₁ :=
      mul_le_mul hA_pow hB_pow (Real.rpow_nonneg hB_nn _) (Real.rpow_nonneg hA.le _)
    have hbrack : A ^ κ₀ * B ^ lam₀ + A⁻¹ ≤ A ^ κ₁ * B ^ lam₁ + A⁻¹ := by
      gcongr
    have hbrack_nn : 0 ≤ A ^ κ₀ * B ^ lam₀ + A⁻¹ :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB_nn _))
        (inv_nonneg.mpr hA.le)
    exact (hsum B h A g hB hh1 hhB hA hg).trans
      (mul_le_mul (le_max_left C₀ C_half) hbrack hbrack_nn hC_pos.le)

/-- Monotonicity of finite-jet exponent pairs: if $(\kappa_0, \lambda_0)$ satisfies
`CircleMethod.IsFiniteJetExponentPair` and $\kappa_0 \le \kappa_1 \le 1/2$,
$\lambda_0 \le \lambda_1 \le 1$, then $(\kappa_1, \lambda_1)$ also satisfies
`CircleMethod.IsFiniteJetExponentPair`. -/
theorem IsFiniteJetExponentPair.mono {κ₀ lam₀ κ₁ lam₁ : ℝ}
    (hpair : IsFiniteJetExponentPair κ₀ lam₀) (hκ_le : κ₀ ≤ κ₁) (hκ₁ : κ₁ ≤ 1 / 2)
    (hlam_le : lam₀ ≤ lam₁) (hlam₁ : lam₁ ≤ 1) :
    IsFiniteJetExponentPair κ₁ lam₁ :=
  (hpair.isGKExponentPair.mono hκ_le hκ₁ hlam_le hlam₁).isFiniteJetExponentPair

end ProcessesAndMonotonicity

/-! ### Explicit finite-jet exponent-pair witnesses -/

section Witnesses

/-- Explicit finite-jet exponent pair $(1/6, 2/3) = A(1/2, 1/2)$. -/
theorem isFiniteJetExponentPair_one_sixth_two_thirds :
    IsFiniteJetExponentPair (1 / 6) (2 / 3) :=
  isGKExponentPair_one_sixth_two_thirds.isFiniteJetExponentPair

/-- Explicit finite-jet exponent pair $(1/14, 11/14) = A^2 (1/2, 1/2)$. -/
theorem isFiniteJetExponentPair_one_fourteenth_eleven_fourteenths :
    IsFiniteJetExponentPair (1 / 14) (11 / 14) :=
  isGKExponentPair_one_fourteenth_eleven_fourteenths.isFiniteJetExponentPair

/-- Explicit finite-jet exponent pair $(2/7, 4/7) = B A^2 (1/2, 1/2)$. -/
theorem isFiniteJetExponentPair_two_sevenths_four_sevenths :
    IsFiniteJetExponentPair (2 / 7) (4 / 7) :=
  isGKExponentPair_two_sevenths_four_sevenths.isFiniteJetExponentPair

/-- Explicit finite-jet exponent pair $(1/9, 13/18) = A B A^2 (1/2, 1/2)$. -/
theorem isFiniteJetExponentPair_one_ninth_thirteen_eighteenths :
    IsFiniteJetExponentPair (1 / 9) (13 / 18) :=
  isGKExponentPair_one_ninth_thirteen_eighteenths.isFiniteJetExponentPair

end Witnesses

end CircleMethod
