module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPair

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Finite-Order Monomial Smooth-Scale Phases and Graham--Kolesnik Exponent Pairs

This module refines `PaperLib.NumberTheory.ExponentialSum.ExponentPair` to track explicit
finite derivative orders $P \in \mathbb{N}$ in Graham--Kolesnik $s$-monomial phase approximations
and exponent pairs in `CircleMethod`:

- **Finite-order $s$-monomial phase condition** (`CircleMethod.HasMonomialSmoothScaleOrder`,
  `CircleMethod.hasMonomialSmoothScaleOrder_def`, `CircleMethod.hasMonomialSmoothScaleOrder_iff`,
  `CircleMethod.HasMonomialSmoothScaleOrder.mono`,
  `CircleMethod.HasMonomialSmoothScaleOrder.mono_order`,
  `CircleMethod.HasMonomialSmoothScaleOrder.const_mul`,
  `CircleMethod.HasMonomialSmoothScaleOrder.neg`,
  `CircleMethod.HasMonomialSmoothScaleOrder.of_hasMonomialSmoothScale`,
  `CircleMethod.HasMonomialSmoothScaleOrder.hasSmoothDerivScale_of_le`): smooth phases on
  $[B, B + h]$ whose $(p + 1)$-th derivatives for $0 \le p < P$ approximate
  $\sigma (-1)^p (\prod_{i < p} (s + i)) A B^s x^{-(s + p)}$ within relative tolerance
  $\varepsilon$.
- **Exact monomial phase witnesses** (`CircleMethod.hasMonomialSmoothScaleOrder_log`,
  `CircleMethod.hasMonomialSmoothScaleOrder_const_mul_rpow`,
  `CircleMethod.not_hasMonomialSmoothScaleOrder_const`): logarithmic phases, general positive and
  negative real powers $c x^\theta$ ($\theta < 1$, $\theta \ne 0$), and constant-phase
  counterexample. (See `PaperLib.NumberTheory.ExponentialSum.PowerPhase` for shifted
  reciprocal and inverse-linear power-phase witnesses.)
- **Finite-order Graham--Kolesnik exponent pairs** (`CircleMethod.IsGKExponentPair`,
  `CircleMethod.isGKExponentPair_def`, `CircleMethod.isGKExponentPair_iff`,
  `CircleMethod.IsGKExponentPair.bound`, `CircleMethod.IsGKExponentPair.isExponentPair`,
  `CircleMethod.isGKExponentPair_zero_one`, `CircleMethod.isGKExponentPair_half_half`,
  `CircleMethod.not_isGKExponentPair_neg`): finite-order exponent-pair interface, bridge to
  `CircleMethod.IsExponentPair`, and unconditional $(0, 1)$ and $(1/2, 1/2)$ witnesses.

## Main declarations

- `CircleMethod.HasMonomialSmoothScaleOrder`, `CircleMethod.hasMonomialSmoothScaleOrder_def`,
  `CircleMethod.hasMonomialSmoothScaleOrder_iff`,
  `CircleMethod.HasMonomialSmoothScaleOrder.mono`,
  `CircleMethod.HasMonomialSmoothScaleOrder.mono_order`,
  `CircleMethod.HasMonomialSmoothScaleOrder.const_mul`,
  `CircleMethod.HasMonomialSmoothScaleOrder.neg`,
  `CircleMethod.HasMonomialSmoothScaleOrder.of_hasMonomialSmoothScale`,
  `CircleMethod.HasMonomialSmoothScaleOrder.hasSmoothDerivScale_of_le`: finite-order $s$-monomial
  phase predicate, scaling/negation, and derivative-scale estimates.
- `CircleMethod.hasMonomialSmoothScaleOrder_log`,
  `CircleMethod.hasMonomialSmoothScaleOrder_const_mul_rpow`,
  `CircleMethod.not_hasMonomialSmoothScaleOrder_const`: smooth monomial phase witnesses and
  non-vacuity counterexample.
- `CircleMethod.norm_sum_stdExp_le_half_half_of_hasMonomialSmoothScaleOrder`,
  `CircleMethod.IsGKExponentPair`, `CircleMethod.isGKExponentPair_def`,
  `CircleMethod.isGKExponentPair_iff`, `CircleMethod.IsGKExponentPair.bound`,
  `CircleMethod.IsGKExponentPair.isExponentPair`, `CircleMethod.isGKExponentPair_zero_one`,
  `CircleMethod.isGKExponentPair_half_half`, `CircleMethod.not_isGKExponentPair_neg`: finite-order
  van der Corput $(1/2, 1/2)$ bound and Graham--Kolesnik exponent pairs.

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace CircleMethod

/-! ### Finite-order Graham--Kolesnik $s$-monomial phase condition -/

section MonomialScaleOrder

/-- Finite-order Graham--Kolesnik $s$-monomial phase condition of derivative order $P$ on
$[B, B + h]$: $s > 0$, $g$ is $C^\infty$ on $[B, B + h]$, and there exists a sign
$\sigma \in \{1, -1\}$ such that for every integer $0 \le p < P$ and every $x \in [B, B + h]$,
$$\left|g^{(p + 1)}(x) - \sigma (-1)^p \Bigl(\prod_{i = 0}^{p - 1} (s + i)\Bigr) A B^s
x^{-(s + p)}\right| \le \varepsilon \Bigl(\prod_{i = 0}^{p - 1} (s + i)\Bigr) A B^s x^{-(s + p)}.$$
-/
def HasMonomialSmoothScaleOrder (P : ℕ) (g : ℝ → ℝ) (B h s A ε : ℝ) : Prop :=
  0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
        |iteratedDeriv (p + 1) g x -
            σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
              (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
          ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))

/-- Definitional equality for `CircleMethod.HasMonomialSmoothScaleOrder`. -/
theorem hasMonomialSmoothScaleOrder_def (P : ℕ) (g : ℝ → ℝ) (B h s A ε : ℝ) :
    HasMonomialSmoothScaleOrder P g B h s A ε =
      (0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
            |iteratedDeriv (p + 1) g x -
                σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                  (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
              ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                (A * B ^ s) * x ^ (-(s + (p : ℝ)))) := by
  rfl

/-- Unfolding equivalence for `CircleMethod.HasMonomialSmoothScaleOrder`. -/
@[simp, grind =]
theorem hasMonomialSmoothScaleOrder_iff {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ} :
    HasMonomialSmoothScaleOrder P g B h s A ε ↔
      0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
            |iteratedDeriv (p + 1) g x -
                σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                  (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
              ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                (A * B ^ s) * x ^ (-(s + (p : ℝ))) := by
  rfl

/-- Monotonicity of `CircleMethod.HasMonomialSmoothScaleOrder` in the relative tolerance
$\varepsilon$ when $B > 0$ and $A \ge 0$. -/
theorem HasMonomialSmoothScaleOrder.mono {P : ℕ} {g : ℝ → ℝ} {B h s A ε₁ ε₂ : ℝ}
    (hB : 0 < B) (hA : 0 ≤ A) (hle : ε₁ ≤ ε₂)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε₁) :
    HasMonomialSmoothScaleOrder P g B h s A ε₂ := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  refine hasMonomialSmoothScaleOrder_iff.mpr ⟨hs, hcd, σ, hσ, fun p hp x hx ↦
    (hbd p hp x hx).trans ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range p, (s + (i : ℝ)) :=
    Finset.prod_nonneg fun i _ ↦ by positivity
  have hrhs_nn :
      0 ≤ (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ))) :=
    mul_nonneg (mul_nonneg hprod_nn (mul_nonneg hA (Real.rpow_nonneg hB.le s)))
      (Real.rpow_nonneg hx_pos.le _)
  nlinarith

/-- Order-monotonicity of `CircleMethod.HasMonomialSmoothScaleOrder`: if $P_1 \le P_2$, any phase
satisfying the condition to order $P_2$ also satisfies it to order $P_1$. -/
theorem HasMonomialSmoothScaleOrder.mono_order {P₁ P₂ : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hP : P₁ ≤ P₂) (hg : HasMonomialSmoothScaleOrder P₂ g B h s A ε) :
    HasMonomialSmoothScaleOrder P₁ g B h s A ε := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  exact hasMonomialSmoothScaleOrder_iff.mpr
    ⟨hs, hcd, σ, hσ, fun p hp x hx ↦ hbd p (lt_of_lt_of_le hp hP) x hx⟩

/-- Scaling a finite-order $s$-monomial phase $g$ by a nonzero real constant $c$ scales its
derivative magnitude $A$ by $|c|$ while preserving order $P$, exponent $s$, and tolerance
$\varepsilon$. -/
theorem HasMonomialSmoothScaleOrder.const_mul {P : ℕ} {g : ℝ → ℝ} {B h s A ε c : ℝ}
    (hc : c ≠ 0) (hg : HasMonomialSmoothScaleOrder P g B h s A ε) :
    HasMonomialSmoothScaleOrder P (fun x ↦ c * g x) B h s (|c| * A) ε := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  have hcd_mul : ContDiffOn ℝ ⊤ (fun x ↦ c * g x) (Set.Icc B (B + h)) :=
    contDiffOn_const.mul hcd
  set τ : ℝ := if 0 < c then σ else -σ
  have hτ : τ = 1 ∨ τ = -1 := by
    dsimp [τ]; split_ifs <;> rcases hσ with rfl | rfl <;> simp
  have hτ_eq : τ * |c| = σ * c := by
    dsimp [τ]; split_ifs with hpos
    · rw [abs_of_pos hpos]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hc)]; ring
  refine hasMonomialSmoothScaleOrder_iff.mpr ⟨hs, hcd_mul, τ, hτ, fun p hp x hx ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field]
  have hmain : τ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
      (|c| * A * B ^ s) * x ^ (-(s + (p : ℝ))) =
      c * (σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
        (A * B ^ s) * x ^ (-(s + (p : ℝ)))) := by
    calc τ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
          (|c| * A * B ^ s) * x ^ (-(s + (p : ℝ)))
        = (τ * |c|) * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
            (A * B ^ s) * x ^ (-(s + (p : ℝ))) := by ring
      _ = (σ * c) * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
            (A * B ^ s) * x ^ (-(s + (p : ℝ))) := by rw [hτ_eq]
      _ = _ := by ring
  rw [hmain, ← mul_sub, abs_mul]
  calc |c| * |iteratedDeriv (p + 1) g x -
          σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
            (A * B ^ s) * x ^ (-(s + (p : ℝ)))|
      ≤ |c| * (ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) *
          x ^ (-(s + (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hbd p hp x hx) (abs_nonneg c)
    _ = ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (|c| * A * B ^ s) *
          x ^ (-(s + (p : ℝ))) := by ring

/-- Negation preserves `CircleMethod.HasMonomialSmoothScaleOrder`. -/
theorem HasMonomialSmoothScaleOrder.neg {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) :
    HasMonomialSmoothScaleOrder P (fun x ↦ -g x) B h s A ε := by
  simpa using hg.const_mul (c := -1) (by norm_num)

/-- Every phase satisfying the all-order `CircleMethod.HasMonomialSmoothScale` condition satisfies
`CircleMethod.HasMonomialSmoothScaleOrder P` for every finite order $P \in \mathbb{N}$. -/
theorem HasMonomialSmoothScaleOrder.of_hasMonomialSmoothScale {P : ℕ} {g : ℝ → ℝ}
    {B h s A ε : ℝ} (hg : HasMonomialSmoothScale g B h s A ε) :
    HasMonomialSmoothScaleOrder P g B h s A ε := by
  rcases hasMonomialSmoothScale_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  exact hasMonomialSmoothScaleOrder_iff.mpr ⟨hs, hcd, σ, hσ, fun p _ x hx ↦ hbd p x hx⟩

/-- Every finite-order $s$-monomial phase of order $P$ on $[B, B + h]$ ($B \ge 1$, $h \le B$,
$A \ge 0$, $0 \le \varepsilon < 1$) satisfies two-sided smooth derivative-scale bounds of order
$1 \le j \le P$ with explicit constants
$c_1(j) = (1 - \varepsilon) 2^{-(s + j - 1)} \prod_{i = 0}^{j - 2} (s + i)$ and
$c_2(j) = (1 + \varepsilon) \prod_{i = 0}^{j - 2} (s + i)$. -/
theorem HasMonomialSmoothScaleOrder.hasSmoothDerivScale_of_le {P : ℕ} {g : ℝ → ℝ}
    {B h s A ε : ℝ} (hB : 1 ≤ B) (hhB : h ≤ B) (hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScaleOrder P g B h s A ε) :
    ∀ j : ℕ, 1 ≤ j → j ≤ P →
      0 < (1 - ε) * (2 : ℝ) ^ (-(s + ((j - 1 : ℕ) : ℝ))) *
          (∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) ∧
        (1 - ε) * (2 : ℝ) ^ (-(s + ((j - 1 : ℕ) : ℝ))) *
            (∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) ≤
          (1 + ε) * (∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) ∧
        ∀ x ∈ Set.Icc B (B + h),
          (1 - ε) * (2 : ℝ) ^ (-(s + ((j - 1 : ℕ) : ℝ))) *
              (∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) * (A * B ^ (1 - (j : ℤ))) ≤
            |iteratedDeriv j g x| ∧
          |iteratedDeriv j g x| ≤
            (1 + ε) * (∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) *
              (A * B ^ (1 - (j : ℤ))) := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, _, σ, hσ, hbd⟩
  have hB_pos : 0 < B := by linarith
  intro j hj hjP
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel]
  have hpP : p < P := by omega
  have hprod_pos : 0 < ∏ i ∈ Finset.range p, (s + (i : ℝ)) :=
    Finset.prod_pos fun i _ ↦ by positivity
  have h2_le_one : (2 : ℝ) ^ (-(s + (p : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) p])
  have hc1_pos :
      0 < (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * ∏ i ∈ Finset.range p, (s + (i : ℝ)) :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _)) hprod_pos
  have hc1_le_c2 :
      (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * (∏ i ∈ Finset.range p, (s + (i : ℝ))) ≤
        (1 + ε) * ∏ i ∈ Finset.range p, (s + (i : ℝ)) := by
    have hcoeff : (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) ≤ 1 + ε :=
      (mul_le_of_le_one_right (by linarith) h2_le_one).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hcoeff hprod_pos.le
  refine ⟨hc1_pos, hc1_le_c2, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
  have hx_le : x ≤ 2 * B := by linarith [hx.2, hhB]
  set Q : ℝ := ∏ i ∈ Finset.range p, (s + (i : ℝ))
  set M : ℝ := Q * (A * B ^ s) * x ^ (-(s + (p : ℝ)))
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg hprod_pos.le (mul_nonneg hA (Real.rpow_nonneg hB_pos.le s)))
      (Real.rpow_nonneg hx_pos.le _)
  have hσ_abs : |σ * (-1 : ℝ) ^ p| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    rcases hσ with rfl | rfl <;> simp
  have hmain_abs : |σ * (-1 : ℝ) ^ p * Q * (A * B ^ s) * x ^ (-(s + (p : ℝ)))| = M := by
    rw [show σ * (-1 : ℝ) ^ p * Q * (A * B ^ s) * x ^ (-(s + (p : ℝ))) =
      (σ * (-1 : ℝ) ^ p) * M by dsimp [M]; ring, abs_mul, hσ_abs, one_mul, abs_of_nonneg hM_nn]
  have hp_bd : |iteratedDeriv (p + 1) g x -
      σ * (-1 : ℝ) ^ p * Q * (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤ ε * M := by
    simpa only [Q, M, mul_assoc] using hbd p hpP x hx
  have htri_lo : (1 - ε) * M ≤ |iteratedDeriv (p + 1) g x| := by
    have h1 := abs_sub_abs_le_abs_sub (σ * (-1 : ℝ) ^ p * Q * (A * B ^ s) * x ^ (-(s + (p : ℝ))))
      (iteratedDeriv (p + 1) g x)
    rw [abs_sub_comm] at hp_bd
    linarith [h1.trans hp_bd, hmain_abs]
  have htri_hi : |iteratedDeriv (p + 1) g x| ≤ (1 + ε) * M := by
    have h1 := abs_sub_abs_le_abs_sub (iteratedDeriv (p + 1) g x)
      (σ * (-1 : ℝ) ^ p * Q * (A * B ^ s) * x ^ (-(s + (p : ℝ))))
    linarith [h1.trans hp_bd, hmain_abs]
  have hexp_neg : -(s + (p : ℝ)) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hx_pow_lo :
      (2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ))) ≤ x ^ (-(s + (p : ℝ))) := by
    rw [← Real.mul_rpow zero_le_two hB_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le hexp_neg
  have hx_pow_hi : x ^ (-(s + (p : ℝ))) ≤ B ^ (-(s + (p : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hB_pos hx.1 hexp_neg
  have hB_zpow : B ^ s * B ^ (-(s + (p : ℝ))) = B ^ (1 - ((p + 1 : ℕ) : ℤ)) := by
    rw [← Real.rpow_add hB_pos, ← Real.rpow_intCast B (1 - ((p + 1 : ℕ) : ℤ))]
    congr 1; push_cast; ring
  have hQA_nn : 0 ≤ Q * (A * B ^ s) :=
    mul_nonneg hprod_pos.le (mul_nonneg hA (Real.rpow_nonneg hB_pos.le s))
  refine ⟨?_, ?_⟩
  · calc (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * Q * (A * B ^ (1 - ((p + 1 : ℕ) : ℤ)))
        = (1 - ε) * (Q * (A * B ^ s) *
            ((2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ))))) := by
          rw [← hB_zpow]; ring
      _ ≤ (1 - ε) * M :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow_lo hQA_nn) (by linarith)
      _ ≤ |iteratedDeriv (p + 1) g x| := htri_lo
  · calc |iteratedDeriv (p + 1) g x|
        ≤ (1 + ε) * M := htri_hi
      _ ≤ (1 + ε) * (Q * (A * B ^ s) * B ^ (-(s + (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow_hi hQA_nn) (by linarith)
      _ = (1 + ε) * Q * (A * B ^ (1 - ((p + 1 : ℕ) : ℤ))) := by rw [← hB_zpow]; ring

/-- Logarithmic witness for `CircleMethod.HasMonomialSmoothScaleOrder`: $\log x$ on $[B, B + h]$
($B > 0$) satisfies the $1$-monomial phase condition to every order $P \in \mathbb{N}$ with
$s = 1$, $A = B^{-1}$, and any tolerance $\varepsilon \ge 0$. -/
theorem hasMonomialSmoothScaleOrder_log {P : ℕ} {B h ε : ℝ} (hB : 0 < B) (hε : 0 ≤ ε) :
    HasMonomialSmoothScaleOrder P Real.log B h 1 B⁻¹ ε :=
  HasMonomialSmoothScaleOrder.of_hasMonomialSmoothScale (hasMonomialSmoothScale_log hB hε)

private lemma iteratedDeriv_const_mul_rpow_of_pos (c θ : ℝ) :
    ∀ (j : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv j (fun t : ℝ ↦ c * t ^ θ) x =
        c * (∏ i ∈ Finset.range j, (θ - (i : ℝ))) * x ^ (θ - (j : ℝ))
  | 0, x, _ => by simp
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun t : ℝ ↦ c * t ^ θ) =ᶠ[nhds x]
        fun t : ℝ ↦ c * (∏ i ∈ Finset.range j, (θ - (i : ℝ))) * t ^ (θ - (j : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_const_mul_rpow_of_pos c θ j ht
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (p := θ - (j : ℝ)) (Or.inl hx.ne')).const_mul _)).deriv,
      Finset.prod_range_succ, Nat.cast_succ]
    ring_nf

private lemma prod_range_succ_sub_eq_neg_pow {θ : ℝ} :
    ∀ p : ℕ, ∏ i ∈ Finset.range (p + 1), (θ - (i : ℝ)) =
      θ * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))
  | 0 => by simp
  | p + 1 => by
    rw [Finset.prod_range_succ (fun i ↦ θ - (i : ℝ)) (p + 1), prod_range_succ_sub_eq_neg_pow p,
      Finset.prod_range_succ (fun i ↦ 1 - θ + (i : ℝ)) p, pow_succ, Nat.cast_succ]
    ring

/-- General power-phase witness for `CircleMethod.HasMonomialSmoothScaleOrder`: for $\theta < 1$,
$\theta \ne 0$, $c \ne 0$, $B > 0$, $\varepsilon \ge 0$, and any order $P \in \mathbb{N}$
(including negative exponents $\theta < 0$ as well as fractional exponents $0 < \theta < 1$),
$x \mapsto c x^\theta$ satisfies `HasMonomialSmoothScaleOrder` on $[B, B + h]$ with monomial
exponent $s = 1 - \theta$ and derivative scale $A = |c| \, |\theta| \, B^{\theta - 1}$. -/
theorem hasMonomialSmoothScaleOrder_const_mul_rpow {P : ℕ} {c θ B h ε : ℝ}
    (hθ1 : θ < 1) (hθ0 : θ ≠ 0) (hc : c ≠ 0) (hB : 0 < B) (hε : 0 ≤ ε) :
    HasMonomialSmoothScaleOrder P (fun x ↦ c * x ^ θ) B h (1 - θ)
      (|c| * |θ| * B ^ (θ - 1)) ε := by
  have hA_nn : 0 ≤ |c| * |θ| * B ^ (θ - 1) :=
    mul_nonneg (mul_nonneg (abs_nonneg c) (abs_nonneg θ)) (Real.rpow_nonneg hB.le _)
  refine HasMonomialSmoothScaleOrder.mono hB hA_nn hε ?_
  rw [hasMonomialSmoothScaleOrder_iff]
  have hcd : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ c * x ^ θ) (Set.Icc B (B + h)) :=
    fun x hx ↦ (contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hB hx.1).ne')).contDiffWithinAt
  have hcθ_ne : c * θ ≠ 0 := mul_ne_zero hc hθ0
  set σ : ℝ := if 0 < c * θ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs with hc_pos
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσ_mul_abs : σ * (|c| * |θ|) = c * θ := by
    rw [← abs_mul]; dsimp [σ]; split_ifs with hc_pos
    · rw [one_mul, abs_of_pos hc_pos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hc_pos) hcθ_ne), neg_neg]
  have hAB : |c| * |θ| * B ^ (θ - 1) * B ^ (1 - θ) = |c| * |θ| := by
    rw [mul_assoc (|c| * |θ|), ← Real.rpow_add hB, show θ - 1 + (1 - θ) = 0 by ring,
      Real.rpow_zero, mul_one]
  refine ⟨by linarith, hcd, σ, hσ, fun p _ x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  rw [iteratedDeriv_const_mul_rpow_of_pos c θ (p + 1) hx_pos, prod_range_succ_sub_eq_neg_pow p,
    hAB, Nat.cast_succ, show θ - ((p : ℝ) + 1) = -(1 - θ + (p : ℝ)) by ring,
    zero_mul, zero_mul, zero_mul]
  have heq : c * (θ * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))) =
      σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))) * (|c| * |θ|) := by
    calc c * (θ * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ)))
        = (c * θ) * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ)) := by ring
      _ = (σ * (|c| * |θ|)) * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ)) := by
          rw [hσ_mul_abs]
      _ = σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))) * (|c| * |θ|) := by ring
  rw [heq, sub_self, abs_zero]

/-- Negative witness for `CircleMethod.HasMonomialSmoothScaleOrder`: for $P \ge 1$, no constant
function satisfies the finite-order $s$-monomial phase condition on $[B, B + h]$ when $B > 0$,
$h \ge 0$, $A > 0$, and $\varepsilon < 1$. -/
theorem not_hasMonomialSmoothScaleOrder_const {P : ℕ} {B h s A ε c : ℝ}
    (hP : 1 ≤ P) (hB : 0 < B) (hh : 0 ≤ h) (hA : 0 < A) (hε1 : ε < 1) :
    ¬ HasMonomialSmoothScaleOrder P (fun _ ↦ c) B h s A ε := by
  intro hmon
  rcases hasMonomialSmoothScaleOrder_iff.mp hmon with ⟨_, _, σ, hσ, hbd⟩
  have hp0 := hbd 0 (by omega) B ⟨le_rfl, by linarith⟩
  simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
    add_zero, show iteratedDeriv 1 (fun _ : ℝ ↦ c) B = 0 by simp [iteratedDeriv_succ], zero_sub,
    abs_neg] at hp0
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hpos : 0 < A * B ^ s * B ^ (-s) :=
    mul_pos (mul_pos hA (Real.rpow_pos_of_pos hB s)) (Real.rpow_pos_of_pos hB (-s))
  rw [show |σ * (A * B ^ s) * B ^ (-s)| = |σ| * (A * B ^ s * B ^ (-s)) by
    rw [mul_assoc, abs_mul, abs_of_pos hpos], hσ_abs, one_mul, mul_assoc] at hp0
  nlinarith

end MonomialScaleOrder

/-! ### Finite-order second-derivative bound and Graham--Kolesnik exponent pairs -/

section GKExponentPair

private lemma exists_second_deriv_eq_second_diff_order {M N m : ℕ} {φ : ℝ → ℝ}
    (hm : m ∈ Finset.Ico (M + 1) (N - 1))
    (hcd : ContDiffOn ℝ ⊤ φ (Set.Icc (M : ℝ) (N : ℝ))) :
    ∃ c ∈ Set.Ioo (M : ℝ) (N : ℝ),
      (φ ((m + 2 : ℕ) : ℝ) - φ ((m + 1 : ℕ) : ℝ)) -
        (φ ((m + 1 : ℕ) : ℝ) - φ (m : ℝ)) = iteratedDeriv 2 φ c := by
  rw [Finset.mem_Ico] at hm
  have hcd_at : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), ContDiffAt ℝ ⊤ φ x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_φ : ContinuousOn φ (Set.Icc (M : ℝ) (N : ℝ)) := hcd.continuousOn
  have hm_lt1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hm1_le_N : ((m + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 2 ≤ N by omega)
  have hh_cont : ContinuousOn (fun t ↦ φ (t + 1) - φ t) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    (hcont_φ.comp (f := fun t : ℝ ↦ t + 1) (continuous_id.add continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1, show (M : ℝ) < m by exact_mod_cast hm.1],
        by linarith [hy.2, hm1_le_N]⟩).sub (hcont_φ.mono (Set.Icc_subset_Icc
          (by exact_mod_cast (show M ≤ m by omega))
          (by exact_mod_cast (show m + 1 ≤ N by omega))))
  have hh_deriv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun x ↦ φ (x + 1) - φ x) (deriv φ (t + 1) - deriv φ t) t := fun t ht ↦ by
    have ht0 : t ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨lt_trans (by exact_mod_cast (show M < m by omega)) ht.1,
        lt_trans ht.2 (by exact_mod_cast (show m + 1 < N by omega))⟩
    have ht1 : t + 1 ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨by linarith [ht0.1], by linarith [ht.2, hm1_le_N]⟩
    exact ((((hcd_at (t + 1) ht1).differentiableAt (by simp)).hasDerivAt).comp t
      ((hasDerivAt_id t).add_const 1)).sub
        (((hcd_at t ht0).differentiableAt (by simp)).hasDerivAt) |>.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ φ (x + 1) - φ x)
    (fun t ↦ deriv φ (t + 1) - deriv φ t) hm_lt1 hh_cont hh_deriv
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Ioo (M : ℝ) (N : ℝ) := fun y hy ↦
    ⟨lt_of_lt_of_le (lt_trans (by exact_mod_cast (show M < m by omega)) hξ.1) hy.1,
      lt_of_le_of_lt hy.2 (by linarith [hξ.2, hm1_le_N])⟩
  have hcont_d1 : ContinuousOn (deriv φ) (Set.Icc ξ (ξ + 1)) := fun x hx ↦
    ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub hx))
      (by simp)).continuousAt).continuousWithinAt
  have hdiff_d1 : DifferentiableOn ℝ (deriv φ) (Set.Ioo ξ (ξ + 1)) := fun x hx ↦
    ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub ⟨hx.1.le, hx.2.le⟩))
      (by simp)).differentiableAt one_ne_zero).differentiableWithinAt
  obtain ⟨c, hc, hslope2⟩ := exists_deriv_eq_slope (deriv φ) (by linarith : ξ < ξ + 1)
    hcont_d1 hdiff_d1
  refine ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hslope1
  rw [show ξ + 1 - ξ = 1 by ring, div_one] at hslope2
  rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    iteratedDeriv_succ, iteratedDeriv_one]
  linarith

private lemma norm_sum_stdExp_inc_second_deriv_order {M N : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2 := by
    linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
    rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      have : (0 : ℝ) ≤ 2 / Real.sqrt lam2 := by positivity
      linarith
    · rw [show θ = Real.sqrt lam2 / 2 from min_eq_right hle,
        show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by field_simp [hsqrt_pos.ne']]
      linarith
  have hmono_diff : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
      Δ n₁ + (d : ℝ) * lam2 ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := by
    intro d; induction d with
    | zero => intro n₁ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂
      obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hmem : n₁ + r ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hlo := hstep_lo (n₁ + r) hmem
      have hhi := hstep_hi (n₁ + r) hmem
      rw [← Nat.add_assoc]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmono_pair : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_sub_cancel_left] using hmono_diff d n₁ hn₁.1 hn₂.2
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hmem : M + 1 ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo (M + 1) hmem, hstep_hi (M + 1) hmem]
  have hsqrt_lt_one : Real.sqrt lam2 < 1 := by
    have hlt : Real.sqrt lam2 * Real.sqrt lam2 < 1 * Real.sqrt lam2 := by
      rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt
    exact lt_of_mul_lt_mul_right hlt hsqrt_pos.le
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
  set k₀ : ℤ := ⌊Δ (M + 1)⌋
  set k₁ : ℤ := ⌊Δ (N - 1)⌋ + 1
  have hk_range : ∀ n ∈ Finset.Ico (M + 1) N, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ (k₁ : ℝ) := fun n hn ↦ by
    have hM_mem : M + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hN_mem : N - 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair (M + 1) hM_mem n (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn) (N - 1) hN_mem (by omega)).1
    have hd1 : (0 : ℝ) ≤ ((n - (M + 1) : ℕ) : ℝ) * lam2 := by positivity
    have hd2 : (0 : ℝ) ≤ ((N - 1 - n : ℕ) : ℝ) * lam2 := by positivity
    exact ⟨(Int.floor_le (Δ (M + 1))).trans (by linarith),
      (by linarith : Δ n ≤ Δ (N - 1)).trans
        (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (N - 1))])⟩
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    have h := hk_range (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    exact_mod_cast h.1.trans h.2
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 2 := by
    have hM_mem : M + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hN_mem : N - 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdiff := (hmono_pair (M + 1) hM_mem (N - 1) hN_mem (by omega)).2
    have hlen : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
      exact_mod_cast (show N - 1 - (M + 1) ≤ N - M by omega)
    have hk0_gt : Δ (M + 1) - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (N - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hlam2 hlam2_le_U2]
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hdisj_BG : ∀ k₁' k₂' : ℤ, Disjoint (Bset k₁') (Gopen k₂') := fun k₁' k₂' ↦ by
    rw [Finset.disjoint_left]; intro n hnB hnG
    simp only [Bset, Gopen, Finset.mem_filter] at hnB hnG
    rcases lt_or_ge k₁' (k₂' + 1) with hlt | hge
    · have : (k₁' : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast Int.le_of_lt_add_one hlt
      linarith [hnB.2.2, hnG.2.1]
    · have : (k₂' : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast hge
      linarith [hnB.2.1, hnG.2.2]
  have hdisj_B : (Ks : Set ℤ).PairwiseDisjoint Bset := fun a _ b _ hab ↦ by
    change Disjoint (Bset a) (Bset b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Bset, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_quarter]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_quarter]
  have hdisj_G : (Ks : Set ℤ).PairwiseDisjoint Gopen := fun a _ b _ hab ↦ by
    change Disjoint (Gopen a) (Gopen b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Gopen, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_pos]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_pos]
  have hpart : Finset.Ico (M + 1) N = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, ?_⟩
    · obtain ⟨hlo, hhi⟩ := hk_range n hn
      set m : ℤ := ⌊Δ n⌋
      have hm_le : (m : ℝ) ≤ Δ n := Int.floor_le (Δ n)
      have hm_gt : Δ n < (m : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
      have hm_k₀ : k₀ ≤ m := by
        by_contra! hlt
        have : (m : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        linarith
      have hm_k₁ : m ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
      by_cases hleft : Δ n ≤ (m : ℝ) + θ
      · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hleft⟩⟩
      · by_cases hright : (m : ℝ) + 1 - θ ≤ Δ n
        · have hm1_k₁ : m + 1 ≤ k₁ := by
            by_contra! hgt
            have : (m : ℝ) + 1 ≥ (k₁ : ℝ) + 1 := by exact_mod_cast hgt
            linarith [hθ_quarter]
          exact Or.inl ⟨m + 1, ⟨by omega, hm1_k₁⟩, hn,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩
    · rintro (⟨k, _, hn, _⟩ | ⟨k, _, hn, _⟩) <;> exact hn
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / lam2 + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne
      set v := (Bset k).max' hne
      have hu_mem := Finset.min'_mem (Bset k) hne
      have hv_mem := Finset.max'_mem (Bset k) hne
      have huv : u ≤ v := Finset.min'_le (Bset k) _ hv_mem
      have hsub : Bset k ⊆ Finset.Icc u v := fun n hn ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
      have hcard_le : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        have h1 : (Bset k).card ≤ v + 1 - u :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
        exact_mod_cast h1.trans_eq (by omega)
      simp only [Bset, Finset.mem_filter] at hu_mem hv_mem
      have hstep := (hmono_pair u hu_mem.1 v hv_mem.1 huv).1
      have hdiv : ((v - u : ℕ) : ℝ) ≤ 2 * θ / lam2 :=
        (le_div_iff₀ hlam2).mpr (by linarith [hu_mem.2.1, hv_mem.2.2])
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hG_sum : ∀ k ∈ Ks, ‖∑ n ∈ Gopen k, stdExp (φ n)‖ ≤ 1 + 1 / θ := fun k _ ↦ by
    have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
      have h := (hmono_pair n₁ hn₁ n₂ hn₂ hle).1
      have : (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 := by positivity
      linarith
    by_cases hne : (Gopen k).Nonempty
    · let u₀ := (Gopen k).min' hne; let u := u₀ - 1; let v := (Gopen k).max' hne
      have hu₀_mem : u₀ ∈ Gopen k := Finset.min'_mem (Gopen k) hne
      have hv_mem : v ∈ Gopen k := Finset.max'_mem (Gopen k) hne
      have hu₀_Ico : M + 1 ≤ u₀ ∧ u₀ < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
      have hv_Ico : M + 1 ≤ v ∧ v < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1
      have hu₀_bd := (Finset.mem_filter.mp hu₀_mem).2; have hv_bd := (Finset.mem_filter.mp hv_mem).2
      have hG_eq : Gopen k = Finset.Ioc u v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le (Gopen k) n hn; omega, Finset.le_max' (Gopen k) n hn⟩,
          fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hn_Ico : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨hn_Ico,
          lt_of_lt_of_le hu₀_bd.1 (hmono_Δ u₀ (Finset.mem_Ico.mpr hu₀_Ico) n hn_Ico (by omega)),
          lt_of_le_of_lt (hmono_Δ n hn_Ico v (Finset.mem_Ico.mpr hv_Ico) hn.2) hv_bd.2⟩
      rw [hG_eq]
      refine norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half (fun n hn ↦ ?_) (Or.inl ?_)
      · rw [Finset.mem_Ico] at hn
        have hn_bd := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ Gopen k)).2
        rw [← hΔ_def n]; exact ⟨hn_bd.1.le, hn_bd.2.le⟩
      · intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
        rw [← hΔ_def n₁, ← hΔ_def n₂]
        exact hmono_Δ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  rw [show Finset.Ioc M N = insert N (Finset.Ico (M + 1) N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have hdisj_union : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    rw [Finset.disjoint_biUnion_left]; intro k₁' _
    rw [Finset.disjoint_biUnion_right]; intro k₂' _; exact hdisj_BG k₁' k₂'
  rw [hpart, Finset.sum_union hdisj_union, Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have hB_norm : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by
    have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
      rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam2 ≤ lam2 ↔
        2 * θ * Real.sqrt lam2 ≤ Real.sqrt lam2 * Real.sqrt lam2
        by rw [Real.mul_self_sqrt hlam2.le]]
      exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
    calc ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖
        ≤ ∑ k ∈ Ks, ((Bset k).card : ℝ) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans_eq (by simp))
      _ ≤ ∑ _k ∈ Ks, (1 / Real.sqrt lam2 + 1) := Finset.sum_le_sum fun k hk ↦
          (hB_card k hk).trans (by linarith)
      _ = (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_norm : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) :=
    calc ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖
        ≤ ∑ _k ∈ Ks, (5 + 2 / Real.sqrt lam2) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk ↦ (hG_sum k hk).trans (by linarith))
      _ = (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKs_card : (Ks.card : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 3 := by
    have hcard_eq : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      have hcastR : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)
      rw [hcastR]; push_cast; ring
    linarith
  have hfactor_le : 6 + 3 / Real.sqrt lam2 ≤ 9 / Real.sqrt lam2 := by
    have : 6 ≤ 6 / Real.sqrt lam2 := by
      rw [show 6 / Real.sqrt lam2 = 6 * (1 / Real.sqrt lam2) by ring]
      exact le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt
    linarith [show 6 / Real.sqrt lam2 + 3 / Real.sqrt lam2 = 9 / Real.sqrt lam2 by ring]
  have htri1 := norm_add_le (stdExp (φ N))
    ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) + ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  have htri2 := norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n))
    (∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  rw [norm_stdExp] at htri1
  have hsum_BG : ‖stdExp (φ N) + ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) +
        ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))‖ ≤
      1 + (Ks.card : ℝ) * (9 / Real.sqrt lam2) := by
    have h1 : (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) +
        (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) =
        (Ks.card : ℝ) * (6 + 3 / Real.sqrt lam2) := by ring
    have h2 := mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg Ks.card)
    linarith
  have h2 : (Ks.card : ℝ) * (9 / Real.sqrt lam2) ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 := by
    have hm := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt lam2)
    linarith [show (((N - M : ℕ) : ℝ) * U2 + 3) * (9 / Real.sqrt lam2) =
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 by ring]
  linarith [hone_le_inv_sqrt, show 1 / Real.sqrt lam2 + 27 / Real.sqrt lam2 =
    28 / Real.sqrt lam2 by ring]

private lemma phi_deriv_one_bound_of_hasMonomial {σ : ℝ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hs : 0 < s) (hB : 0 < B) (hhB : h ≤ B) (hA : 0 < A) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : ∀ x ∈ Set.Icc B (B + h),
      |deriv g x - σ * (A * B ^ s) * x ^ (-s)| ≤ ε * (A * B ^ s) * x ^ (-s))
    {x : ℝ} (hxB : x ∈ Set.Icc B (B + h)) :
    -((1 + ε) * A) ≤ deriv (fun t ↦ -σ * g t) x ∧
      deriv (fun t ↦ -σ * g t) x ≤ -((1 - ε) * (2 : ℝ) ^ (-s) * A) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hB hxB.1
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |-σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let M₁ : ℝ := A * B ^ s * x ^ (-s)
  have hphi_d : deriv (fun t ↦ -σ * g t) x + M₁ = (-σ) * (deriv g x - σ * M₁) := by
    dsimp [M₁]; rw [deriv_const_mul_field]; linear_combination -M₁ * hσ_sq
  have habs : |deriv (fun t ↦ -σ * g t) x + M₁| ≤ ε * M₁ := by
    rw [hphi_d, abs_mul, hσ_abs, one_mul]
    simpa only [M₁, mul_assoc] using hp0 x hxB
  have hlo1 : (2 : ℝ) ^ (-s) * B ^ (-s) ≤ x ^ (-s) := by
    rw [← Real.mul_rpow zero_le_two hB.le]
    exact Real.rpow_le_rpow_of_nonpos hx_pos (by linarith [hxB.2, hhB]) (by linarith)
  have hhi1 : x ^ (-s) ≤ B ^ (-s) := Real.rpow_le_rpow_of_nonpos hB hxB.1 (by linarith)
  have hBs : B ^ s * B ^ (-s) = 1 := by
    rw [← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero]
  have hM₁_lo : (2 : ℝ) ^ (-s) * A ≤ M₁ := by
    calc (2 : ℝ) ^ (-s) * A = A * B ^ s * ((2 : ℝ) ^ (-s) * B ^ (-s)) := by
          linear_combination -((2 : ℝ) ^ (-s) * A) * hBs
      _ ≤ M₁ := mul_le_mul_of_nonneg_left hlo1 (by positivity)
  have hM₁_hi : M₁ ≤ A := by
    calc M₁ ≤ A * B ^ s * B ^ (-s) := mul_le_mul_of_nonneg_left hhi1 (by positivity)
      _ = A := by rw [mul_assoc, hBs, mul_one]
  have h1 := (abs_le.mp habs).1
  have h2 := (abs_le.mp habs).2
  refine ⟨?_, ?_⟩
  · have : -(1 + ε) * M₁ ≤ deriv (fun t ↦ -σ * g t) x := by linarith
    have : -(1 + ε) * A ≤ -(1 + ε) * M₁ := by nlinarith
    linarith
  · have : deriv (fun t ↦ -σ * g t) x ≤ -(1 - ε) * M₁ := by linarith
    have : -(1 - ε) * M₁ ≤ -(1 - ε) * ((2 : ℝ) ^ (-s) * A) := by nlinarith
    linarith

private lemma phi_deriv_two_bound_of_hasMonomial {σ : ℝ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hs : 0 < s) (hB : 0 < B) (hhB : h ≤ B) (hA : 0 < A) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hσ : σ = 1 ∨ σ = -1)
    (hp1 : ∀ x ∈ Set.Icc B (B + h),
      |iteratedDeriv 2 g x - σ * (-1 : ℝ) * s * (A * B ^ s) * x ^ (-(s + 1))| ≤
        ε * s * (A * B ^ s) * x ^ (-(s + 1)))
    {x : ℝ} (hxB : x ∈ Set.Icc B (B + h)) :
    (1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s * (A * B⁻¹) ≤ iteratedDeriv 2 (fun t ↦ -σ * g t) x ∧
      iteratedDeriv 2 (fun t ↦ -σ * g t) x ≤ (1 + ε) * s * (A * B⁻¹) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hB hxB.1
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |-σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let M₂ : ℝ := s * (A * B ^ s) * x ^ (-(s + 1))
  have hphi_d2 : iteratedDeriv 2 (fun t ↦ -σ * g t) x - M₂ =
      (-σ) * (iteratedDeriv 2 g x - σ * (-1 : ℝ) * M₂) := by
    dsimp [M₂]; rw [iteratedDeriv_const_mul_field]; linear_combination M₂ * hσ_sq
  have habs : |iteratedDeriv 2 (fun t ↦ -σ * g t) x - M₂| ≤ ε * M₂ := by
    rw [hphi_d2, abs_mul, hσ_abs, one_mul]
    simpa only [M₂, mul_assoc] using hp1 x hxB
  have hlo2 : (2 : ℝ) ^ (-(s + 1)) * B ^ (-(s + 1)) ≤ x ^ (-(s + 1)) := by
    rw [← Real.mul_rpow zero_le_two hB.le]
    exact Real.rpow_le_rpow_of_nonpos hx_pos (by linarith [hxB.2, hhB]) (by linarith)
  have hhi2 : x ^ (-(s + 1)) ≤ B ^ (-(s + 1)) :=
    Real.rpow_le_rpow_of_nonpos hB hxB.1 (by linarith)
  have hBs1 : B ^ s * B ^ (-(s + 1)) = B⁻¹ := by
    rw [← Real.rpow_add hB, show s + -(s + 1) = -1 by ring, Real.rpow_neg_one]
  have hM₂_lo : (2 : ℝ) ^ (-(s + 1)) * s * (A * B⁻¹) ≤ M₂ := by
    calc (2 : ℝ) ^ (-(s + 1)) * s * (A * B⁻¹)
        = s * (A * B ^ s) * ((2 : ℝ) ^ (-(s + 1)) * B ^ (-(s + 1))) := by
          rw [← hBs1]; ring
      _ ≤ M₂ := mul_le_mul_of_nonneg_left hlo2 (by positivity)
  have hM₂_hi : M₂ ≤ s * (A * B⁻¹) := by
    calc M₂ ≤ s * (A * B ^ s) * B ^ (-(s + 1)) := mul_le_mul_of_nonneg_left hhi2 (by positivity)
      _ = s * (A * B⁻¹) := by rw [← hBs1]; ring
  have h1 := (abs_le.mp habs).1
  have h2 := (abs_le.mp habs).2
  refine ⟨?_, ?_⟩
  · have : (1 - ε) * M₂ ≤ iteratedDeriv 2 (fun t ↦ -σ * g t) x := by linarith
    have : (1 - ε) * ((2 : ℝ) ^ (-(s + 1)) * s * (A * B⁻¹)) ≤ (1 - ε) * M₂ :=
      mul_le_mul_of_nonneg_left hM₂_lo (by linarith)
    linarith
  · have : iteratedDeriv 2 (fun t ↦ -σ * g t) x ≤ (1 + ε) * M₂ := by linarith
    have : (1 + ε) * M₂ ≤ (1 + ε) * (s * (A * B⁻¹)) :=
      mul_le_mul_of_nonneg_left hM₂_hi (by linarith)
    linarith

private lemma norm_sum_stdExp_half_half_first_branch {M N : ℕ} {φ : ℝ → ℝ}
    {c₁₁ c₂₁ lam2 U2 A C_vdc C₀ B_val : ℝ}
    (hMN : M + 2 < N) (hc₁₁ : 0 < c₁₁) (hc₁₁_le : c₁₁ ≤ c₂₁) (hA : 0 < A)
    (hC_vdc : 0 ≤ C_vdc) (hC₀_def : C₀ = C_vdc + 1 / c₁₁ + 3)
    (hsum_ge_one : 1 ≤ A ^ (1 / 2 : ℝ) * B_val + A⁻¹) (hB_val_nn : 0 ≤ B_val)
    (hcd_φ : ContDiffOn ℝ ⊤ φ (Set.Icc (M : ℝ) (N : ℝ)))
    (hd1_φ : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), -(c₂₁ * A) ≤ deriv φ x ∧ deriv φ x ≤ -(c₁₁ * A))
    (hstep_Δ : ∀ m ∈ Finset.Ico (M + 1) (N - 1),
      lam2 ≤ (φ ((m + 2 : ℕ) : ℝ) - φ ((m + 1 : ℕ) : ℝ)) -
        (φ ((m + 1 : ℕ) : ℝ) - φ (m : ℝ)) ∧
      (φ ((m + 2 : ℕ) : ℝ) - φ ((m + 1 : ℕ) : ℝ)) -
        (φ ((m + 1 : ℕ) : ℝ) - φ (m : ℝ)) ≤ U2)
    (hlam2_pos : 0 < lam2) (hA_small : c₂₁ * A ≤ 1 / 4) :
    ‖stdExp (φ M) + ∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      C₀ * (A ^ (1 / 2 : ℝ) * B_val + A⁻¹) := by
  have htri_M : ‖stdExp (φ M) + ∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  have hmono_inc : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → φ ((n₁ + 1 : ℕ) : ℝ) - φ (n₁ : ℝ) ≤ φ ((n₂ + 1 : ℕ) : ℝ) - φ (n₂ : ℝ) := by
    have hinc_d : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
        φ ((n₁ + 1 : ℕ) : ℝ) - φ (n₁ : ℝ) ≤
          φ ((n₁ + d + 1 : ℕ) : ℝ) - φ ((n₁ + d : ℕ) : ℝ) := by
      intro d; induction d with
      | zero => intro _ _ _; simp
      | succ r ih =>
        intro n₁ hn₁ hn₂
        have hlo := (hstep_Δ (n₁ + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
        have ih' := ih n₁ hn₁ (by omega)
        rw [show n₁ + (r + 1) + 1 = n₁ + r + 2 by omega,
          show n₁ + (r + 1) = n₁ + r + 1 by omega]
        linarith
    intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hinc_d d n₁ hn₁.1 hn₂.2
  have hc₁₁A_half : c₁₁ * A ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hc₁₁_le hA.le).trans (hA_small.trans (by norm_num))
  have hkl := norm_sum_Ioc_stdExp_le_kusminLandau (M := M) (N := N) (φ := fun n ↦ φ n)
    (k := -1) (θ := c₁₁ * A) (mul_pos hc₁₁ hA) hc₁₁A_half (fun n hn ↦ ?_)
    (Or.inl hmono_inc)
  · have hinv_eq : 1 / (c₁₁ * A) = (1 / c₁₁) * A⁻¹ := by field_simp [hc₁₁.ne', hA.ne']
    have hbd : ‖stdExp (φ M) + ∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤ 2 + (1 / c₁₁) * A⁻¹ := by
      linarith [htri_M, hkl, hinv_eq]
    refine hbd.trans ?_
    rw [hC₀_def]
    have hA_inv_nn : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
    have h1c : 0 ≤ 1 / c₁₁ := by positivity
    have hAB_nn : 0 ≤ A ^ (1 / 2 : ℝ) * B_val := by positivity
    nlinarith [hsum_ge_one, mul_nonneg hC_vdc (zero_le_one.trans hsum_ge_one),
      mul_nonneg h1c hAB_nn]
  · rw [Finset.mem_Ico] at hn
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hsub_n : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 1 ≤ N by omega))
    have hdiff_on : DifferentiableOn ℝ φ (Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx ↦ ((hcd_φ.contDiffAt (Icc_mem_nhds
        (lt_trans (by exact_mod_cast (show M < n by omega)) hx.1)
        (lt_of_lt_of_le hx.2 (by exact_mod_cast (show n + 1 ≤ N by omega))))).differentiableAt
        (by simp)).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hlt (hcd_φ.continuousOn.mono hsub_n)
      hdiff_on
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
    obtain ⟨h1, h2⟩ := hd1_φ ξ (hsub_n ⟨hξ.1.le, hξ.2.le⟩)
    rw [← hslope, Int.cast_neg, Int.cast_one]
    exact ⟨by linarith, by linarith⟩

private lemma norm_sum_stdExp_half_half_second_branch {M N : ℕ} {φ : ℝ → ℝ}
    {B h A c₁₁ c₂₁ c₁₂ c₂₂ C_vdc C₀ : ℝ}
    (hMN : M + 2 < N) (hB : 1 ≤ B) (hhB : h ≤ B) (hA : 0 < A)
    (hc₁₁ : 0 < c₁₁) (hc₂₁ : 0 < c₂₁) (hc₁₂ : 0 < c₁₂) (hc₂₂ : 0 < c₂₂)
    (hM_ge_B : B ≤ (M : ℝ)) (hN_le_Bh : (N : ℝ) ≤ B + h)
    (hC_vdc_def : C_vdc = (18 * c₂₂ + 112 * c₂₁) / Real.sqrt c₁₂)
    (hC₀_def : C₀ = C_vdc + 1 / c₁₁ + 3)
    (hsum_ge_one : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹)
    (hA_big : 1 / 4 < c₂₁ * A)
    (hstep_Δ : ∀ m ∈ Finset.Ico (M + 1) (N - 1),
      c₁₂ * (A * B⁻¹) ≤ (φ ((m + 2 : ℕ) : ℝ) - φ ((m + 1 : ℕ) : ℝ)) -
        (φ ((m + 1 : ℕ) : ℝ) - φ (m : ℝ)) ∧
      (φ ((m + 2 : ℕ) : ℝ) - φ ((m + 1 : ℕ) : ℝ)) -
        (φ ((m + 1 : ℕ) : ℝ) - φ (m : ℝ)) ≤ c₂₂ * (A * B⁻¹)) :
    ‖stdExp (φ M) + ∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
  have hB_pos : 0 < B := by linarith
  have htri_M : ‖stdExp (φ M) + ∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  have hNM_le : ((N - M : ℕ) : ℝ) ≤ 2 * B := by
    linarith [Nat.cast_sub (R := ℝ) (show M ≤ N by omega)]
  have hlam2_pos : 0 < c₁₂ * (A * B⁻¹) := by positivity
  have hsqrt_lam2 : Real.sqrt (c₁₂ * (A * B⁻¹)) =
      Real.sqrt c₁₂ * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul hc₁₂.le, Real.sqrt_mul hA.le, Real.sqrt_eq_rpow A, Real.sqrt_inv,
      Real.sqrt_eq_rpow B, ← Real.rpow_neg hB_pos.le, mul_assoc]
  have hU_div : (c₂₂ * (A * B⁻¹)) / Real.sqrt (c₁₂ * (A * B⁻¹)) =
      (c₂₂ / Real.sqrt c₁₂) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
    rw [hsqrt_lam2]
    have hA_half : A / A ^ (1 / 2 : ℝ) = A ^ (1 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_sub hA]; norm_num
    have hB_half : B⁻¹ / B ^ (-(1 / 2 : ℝ)) = B ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one B, ← Real.rpow_sub hB_pos]; norm_num
    rw [show c₂₂ * (A * B⁻¹) / (Real.sqrt c₁₂ * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
      (c₂₂ / Real.sqrt c₁₂) * (A / A ^ (1 / 2 : ℝ)) * (B⁻¹ / B ^ (-(1 / 2 : ℝ))) by ring,
      hA_half, hB_half]
  have hB_prod : B * B ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_add hB_pos]; norm_num
  have hAB_nn : 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by positivity
  have hC_vdc_nn : 0 ≤ C_vdc := by rw [hC_vdc_def]; positivity
  have h1c₁₁_nn : 0 ≤ 1 / c₁₁ := by positivity
  have hAinv_nn : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
  have hfinish : ∀ X : ℝ, X ≤ 1 + C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) →
      X ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := fun X hX ↦ by
    refine hX.trans ?_
    rw [hC₀_def]
    nlinarith [hsum_ge_one, mul_nonneg hC_vdc_nn hAinv_nn,
      mul_nonneg h1c₁₁_nn (add_nonneg hAB_nn hAinv_nn)]
  by_cases hU2_big : Real.sqrt (c₁₂ * (A * B⁻¹)) ≤ c₂₂ * (A * B⁻¹)
  · have hratio : 1 ≤ (c₂₂ * (A * B⁻¹)) / Real.sqrt (c₁₂ * (A * B⁻¹)) :=
      (one_le_div (Real.sqrt_pos.mpr hlam2_pos)).mpr hU2_big
    have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
        (2 * c₂₂ / Real.sqrt c₁₂) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
      calc ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖
          ≤ ((N - M : ℕ) : ℝ) * ((c₂₂ * (A * B⁻¹)) / Real.sqrt (c₁₂ * (A * B⁻¹))) :=
            ((norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])).trans
              (le_mul_of_one_le_right (Nat.cast_nonneg _) hratio)
        _ ≤ (2 * B) * ((c₂₂ / Real.sqrt c₁₂) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) := by
            rw [hU_div]; exact mul_le_mul_of_nonneg_right hNM_le (by positivity)
        _ = (2 * c₂₂ / Real.sqrt c₁₂) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
            rw [show (2 * B) * ((c₂₂ / Real.sqrt c₁₂) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
              (2 * c₂₂ / Real.sqrt c₁₂) * A ^ (1 / 2 : ℝ) * (B * B ^ (-(1 / 2 : ℝ))) by ring,
              hB_prod, mul_assoc]
    have hc_le : 2 * c₂₂ / Real.sqrt c₁₂ ≤ C_vdc := by
      rw [hC_vdc_def]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    exact hfinish _ (by linarith [htri_M, htriv.trans (mul_le_mul_of_nonneg_right hc_le hAB_nn)])
  push Not at hU2_big
  have hMN_bound : ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * (c₂₂ * (A * B⁻¹)) / Real.sqrt (c₁₂ * (A * B⁻¹)) +
        28 / Real.sqrt (c₁₂ * (A * B⁻¹)) :=
    norm_sum_stdExp_inc_second_deriv_order (φ := fun n ↦ φ n)
      (Δ := fun n ↦ φ ((n + 1 : ℕ) : ℝ) - φ (n : ℝ)) hMN hlam2_pos hU2_big (fun _ ↦ rfl)
      (fun m hm ↦ (hstep_Δ m hm).1) (fun m hm ↦ (hstep_Δ m hm).2)
  have hterm1 : 9 * ((N - M : ℕ) : ℝ) * (c₂₂ * (A * B⁻¹)) / Real.sqrt (c₁₂ * (A * B⁻¹)) ≤
      (18 * c₂₂ / Real.sqrt c₁₂) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    rw [mul_div_assoc, hU_div]
    calc 9 * ((N - M : ℕ) : ℝ) *
          ((c₂₂ / Real.sqrt c₁₂) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)))
        ≤ 9 * (2 * B) * ((c₂₂ / Real.sqrt c₁₂) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM_le (by norm_num))
            (by positivity)
      _ = (18 * c₂₂ / Real.sqrt c₁₂) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
          rw [show 9 * (2 * B) *
              ((c₂₂ / Real.sqrt c₁₂) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
            (18 * c₂₂ / Real.sqrt c₁₂) * A ^ (1 / 2 : ℝ) * (B * B ^ (-(1 / 2 : ℝ))) by ring,
            hB_prod, mul_assoc]
  have hterm2 : 28 / Real.sqrt (c₁₂ * (A * B⁻¹)) ≤
      (112 * c₂₁ / Real.sqrt c₁₂) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    have hA_inv_le : 1 / A ^ (1 / 2 : ℝ) ≤ 4 * c₂₁ * A ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hA _), mul_assoc, ← Real.rpow_add hA,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      linarith [hA_big]
    have hB_inv_eq : 1 / B ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hB_pos.le, neg_neg]
    rw [hsqrt_lam2, show 28 / (Real.sqrt c₁₂ * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
      (28 / Real.sqrt c₁₂) * (1 / A ^ (1 / 2 : ℝ)) * (1 / B ^ (-(1 / 2 : ℝ))) by ring, hB_inv_eq]
    calc (28 / Real.sqrt c₁₂) * (1 / A ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ)
        ≤ (28 / Real.sqrt c₁₂) * (4 * c₂₁ * A ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by gcongr
      _ = (112 * c₂₁ / Real.sqrt c₁₂) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by ring
  have hsum_terms : (18 * c₂₂ / Real.sqrt c₁₂) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) +
      (112 * c₂₁ / Real.sqrt c₁₂) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) =
      C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    rw [hC_vdc_def]; ring
  exact hfinish _ (by linarith [htri_M, hMN_bound, hterm1, hterm2, hsum_terms])

/-- Finite-order van der Corput $(1/2, 1/2)$ exponential sum bound: if $P \ge 2$, $B \ge 1$,
$1 \le h \le B$, $A > 0$, $0 \le \varepsilon < 1$, and $g$ satisfies
`CircleMethod.HasMonomialSmoothScaleOrder P g B h s A ε`, then with
$c_{1,1} = (1 - \varepsilon) 2^{-s}$, $c_{2,1} = 1 + \varepsilon$,
$c_{1,2} = (1 - \varepsilon) 2^{-(s + 1)} s$, and $c_{2,2} = (1 + \varepsilon) s$,
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\right| \le
\left(\frac{18 c_{2,2} + 112 c_{2,1}}{\sqrt{c_{1,2}}} + \frac{1}{c_{1,1}} + 3\right)
\bigl(A^{1/2} B^{1/2} + A^{-1}\bigr).$$ -/
theorem norm_sum_stdExp_le_half_half_of_hasMonomialSmoothScaleOrder {P : ℕ} {g : ℝ → ℝ}
    {B h s A ε : ℝ} (hP : 2 ≤ P) (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hg : HasMonomialSmoothScaleOrder P g B h s A ε) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      ((18 * ((1 + ε) * s) + 112 * (1 + ε)) /
          Real.sqrt ((1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s) +
        1 / ((1 - ε) * (2 : ℝ) ^ (-s)) + 3) *
        (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  have hB_pos : 0 < B := by linarith
  let c₁₁ : ℝ := (1 - ε) * (2 : ℝ) ^ (-s)
  let c₂₁ : ℝ := 1 + ε
  let c₁₂ : ℝ := (1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s
  let c₂₂ : ℝ := (1 + ε) * s
  have hc₁₁_pos : 0 < c₁₁ := mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _)
  have hc₂₁_pos : 0 < c₂₁ := by dsimp [c₂₁]; linarith
  have hc₁₂_pos : 0 < c₁₂ :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _)) hs
  have hc₂₂_pos : 0 < c₂₂ := mul_pos (by linarith) hs
  have hc₁₁_le_c₂₁ : c₁₁ ≤ c₂₁ := by
    have h2 : (2 : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    dsimp [c₁₁, c₂₁]; exact (mul_le_of_le_one_right (by linarith) h2).trans (by linarith)
  let C_vdc : ℝ := (18 * c₂₂ + 112 * c₂₁) / Real.sqrt c₁₂
  let C₀ : ℝ := C_vdc + 1 / c₁₁ + 3
  have hsum_ge_one : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ := by
    rcases le_or_gt 1 A with hA1 | hA1
    · have : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA1 (by norm_num))
          (Real.one_le_rpow hB (by norm_num))
      linarith [inv_nonneg.mpr hA.le]
    · linarith [(one_le_inv₀ hA).mpr hA1.le,
        show 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) by positivity]
  let M₀ : ℕ := ⌊B⌋₊; let N : ℕ := ⌊B + h⌋₊; let M : ℕ := M₀ + 1
  by_cases hMN : N ≤ M + 2
  · have hcard : ((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).card : ℝ) ≤ 3 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show N - M₀ ≤ 3 by dsimp [M] at hMN; omega)
    have hC₀_ge3 : 3 ≤ C₀ := by
      dsimp [C₀]; linarith [show 0 ≤ C_vdc by positivity, show 0 ≤ 1 / c₁₁ by positivity]
    exact ((norm_sum_le _ _).trans_eq (by simp)).trans
      (hcard.trans ((by linarith : (3 : ℝ) ≤ C₀ * 1).trans
        (mul_le_mul_of_nonneg_left hsum_ge_one (by linarith))))
  push Not at hMN
  have hM_ge_B : B ≤ (M : ℝ) := by dsimp [M, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le
  have hN_le_Bh : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
  have hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h) :=
    Set.Icc_subset_Icc hM_ge_B hN_le_Bh
  let φ : ℝ → ℝ := fun x ↦ -σ * g x
  have hnorm_φ : ‖∑ n ∈ Finset.Ioc M₀ N, stdExp (g n)‖ =
      ‖∑ n ∈ Finset.Ioc M₀ N, stdExp (φ n)‖ := by
    rcases hσ with rfl | rfl
    · rw [← norm_star, star_sum]; congr 1
      exact Finset.sum_congr rfl fun n _ ↦ by
        dsimp [φ]; rw [neg_one_mul, ← Complex.star_def, star_stdExp]
    · congr 1; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [φ]; ring_nf
  rw [hnorm_φ, show Finset.Ioc M₀ N = insert M (Finset.Ioc M N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega,
    Finset.sum_insert (by simp)]
  have hcd_φ : ContDiffOn ℝ ⊤ φ (Set.Icc (M : ℝ) (N : ℝ)) :=
    contDiffOn_const.mul (hcd.mono hsub_Icc)
  have hp0 : ∀ x ∈ Set.Icc B (B + h),
      |deriv g x - σ * (A * B ^ s) * x ^ (-s)| ≤ ε * (A * B ^ s) * x ^ (-s) := fun x hx ↦ by
    simpa only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
      add_zero, iteratedDeriv_one] using hbd 0 (by omega) x hx
  have hp1 : ∀ x ∈ Set.Icc B (B + h),
      |iteratedDeriv 2 g x - σ * (-1 : ℝ) * s * (A * B ^ s) * x ^ (-(s + 1))| ≤
        ε * s * (A * B ^ s) * x ^ (-(s + 1)) := fun x hx ↦ by
    simpa only [Nat.reduceAdd, pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
      add_zero, Nat.cast_one] using hbd 1 hP x hx
  have hd1_φ : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      -(c₂₁ * A) ≤ deriv φ x ∧ deriv φ x ≤ -(c₁₁ * A) := fun x hx ↦
    phi_deriv_one_bound_of_hasMonomial hs hB_pos hhB hA hε0 hε1 hσ hp0 (hsub_Icc hx)
  have hd2_φ : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      c₁₂ * (A * B⁻¹) ≤ iteratedDeriv 2 φ x ∧ iteratedDeriv 2 φ x ≤ c₂₂ * (A * B⁻¹) :=
    fun x hx ↦ phi_deriv_two_bound_of_hasMonomial hs hB_pos hhB hA hε0 hε1 hσ hp1 (hsub_Icc hx)
  have hstep_Δ : ∀ m ∈ Finset.Ico (M + 1) (N - 1),
      c₁₂ * (A * B⁻¹) ≤ (φ ((m + 2 : ℕ) : ℝ) - φ ((m + 1 : ℕ) : ℝ)) -
        (φ ((m + 1 : ℕ) : ℝ) - φ (m : ℝ)) ∧
      (φ ((m + 2 : ℕ) : ℝ) - φ ((m + 1 : ℕ) : ℝ)) -
        (φ ((m + 1 : ℕ) : ℝ) - φ (m : ℝ)) ≤ c₂₂ * (A * B⁻¹) := fun m hm ↦ by
    obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff_order hm hcd_φ
    rw [heq]; exact hd2_φ c ⟨hc.1.le, hc.2.le⟩
  by_cases hA_small : c₂₁ * A ≤ 1 / 4
  · exact norm_sum_stdExp_half_half_first_branch (C_vdc := C_vdc) (C₀ := C₀) hMN hc₁₁_pos
      hc₁₁_le_c₂₁ hA (by dsimp [C_vdc]; positivity) rfl hsum_ge_one (by positivity) hcd_φ hd1_φ
      hstep_Δ (by positivity) hA_small
  · exact norm_sum_stdExp_half_half_second_branch hMN hB hhB hA hc₁₁_pos hc₂₁_pos hc₁₂_pos
      hc₂₂_pos hM_ge_B hN_le_Bh rfl rfl hsum_ge_one (lt_of_not_ge hA_small) hstep_Δ

/-- Finite-order Graham--Kolesnik exponent pair predicate: $(\kappa, \lambda) \in [0, 1/2] \times
[1/2, 1]$ is a *Graham--Kolesnik exponent pair* if for every monomial parameter $s > 0$ there exist
a finite derivative order $P \ge 2$, a relative tolerance $\varepsilon \in (0, 1/2)$, and a
constant $C > 0$ such that for all $B \ge 1$, $1 \le h \le B$, $A > 0$, and every phase $g$
satisfying `CircleMethod.HasMonomialSmoothScaleOrder P g B h s A ε`,
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\right| \le
C\bigl(A^\kappa B^\lambda + A^{-1}\bigr).$$ -/
def IsGKExponentPair (κ lam : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
    ∀ s : ℝ, 0 < s →
      ∃ P : ℕ, 2 ≤ P ∧
        ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
          ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
            1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScaleOrder P g B h s A ε →
              ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                C * (A ^ κ * B ^ lam + A⁻¹)

/-- Definitional equality for `CircleMethod.IsGKExponentPair`. -/
theorem isGKExponentPair_def (κ lam : ℝ) :
    IsGKExponentPair κ lam =
      (0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        ∀ s : ℝ, 0 < s →
          ∃ P : ℕ, 2 ≤ P ∧
            ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
              ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
                1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScaleOrder P g B h s A ε →
                  ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                    C * (A ^ κ * B ^ lam + A⁻¹)) := by rfl

/-- Unfolding equivalence for `CircleMethod.IsGKExponentPair`. -/
@[simp, grind =]
theorem isGKExponentPair_iff {κ lam : ℝ} :
    IsGKExponentPair κ lam ↔
      0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        ∀ s : ℝ, 0 < s →
          ∃ P : ℕ, 2 ≤ P ∧
            ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
              ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
                1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScaleOrder P g B h s A ε →
                  ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                    C * (A ^ κ * B ^ lam + A⁻¹) := by rfl

/-- Extraction of the finite-order parameters $(P, \varepsilon, C)$ and exponential sum bound for
any `CircleMethod.IsGKExponentPair` at a given monomial parameter $s > 0$. -/
theorem IsGKExponentPair.bound {κ lam : ℝ} (hpair : IsGKExponentPair κ lam) {s : ℝ}
    (hs : 0 < s) :
    ∃ P : ℕ, 2 ≤ P ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
        ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
          1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScaleOrder P g B h s A ε →
            ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
              C * (A ^ κ * B ^ lam + A⁻¹) :=
  (isGKExponentPair_iff.mp hpair).2.2.2.2 s hs

/-- Every finite-order Graham--Kolesnik exponent pair (`CircleMethod.IsGKExponentPair`) is an
all-order exponent pair (`CircleMethod.IsExponentPair`). -/
theorem IsGKExponentPair.isExponentPair {κ lam : ℝ} (hpair : IsGKExponentPair κ lam) :
    IsExponentPair κ lam := by
  rcases isGKExponentPair_iff.mp hpair with ⟨hκ0, hκ1, hlam0, hlam1, hbd⟩
  refine isExponentPair_iff.mpr ⟨hκ0, hκ1, hlam0, hlam1, fun s hs ↦ ?_⟩
  obtain ⟨P, _, ε, hε0, hε1, C, hC, hsum⟩ := hbd s hs
  exact ⟨ε, hε0, hε1, C, hC, fun B h A g hB hh1 hhB hA hg ↦
    hsum B h A g hB hh1 hhB hA (HasMonomialSmoothScaleOrder.of_hasMonomialSmoothScale hg)⟩

/-- Every finite-order Graham--Kolesnik exponent pair $(\kappa, \lambda)$ necessarily satisfies
$\kappa > 0$ or $\lambda = 1$: if $\kappa = 0$ and $\lambda < 1$, testing the exact $2$-monomial
phase $g(t) = M (2N)!\, t^{-1}$ on $[N, 2N]$ makes $g(n) \in \mathbb{N}$ for every
$n \in (N, 2N]$, forcing $N \le C (N^\lambda + 1)$ for arbitrarily large $N$, a contradiction. -/
theorem IsGKExponentPair.pos_or_eq_one {κ lam : ℝ} (hpair : IsGKExponentPair κ lam) :
    0 < κ ∨ lam = 1 := by
  rcases isGKExponentPair_iff.mp hpair with ⟨hκ0, _, hlam_half, hlam1, hbd⟩
  rcases hκ0.eq_or_lt with hκ_zero | hκ_pos
  · right
    by_contra hlam_ne
    have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_ne
    obtain ⟨P, _, ε, hε0, _, C, hC, hsum⟩ := hbd 2 two_pos
    have h1ml_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
    set t : ℝ := max 2 ((2 * C) ^ (1 / (1 - lam)) + 1)
    set N : ℕ := ⌈t⌉₊
    have hN_ge_t : t ≤ (N : ℝ) := Nat.le_ceil t
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge_t
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN_gt_pow : (2 * C) ^ (1 / (1 - lam)) < (N : ℝ) :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hN_ge_t)
    have h2C_lt : 2 * C < (N : ℝ) ^ (1 - lam) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hN_gt_pow h1ml_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ml_pos.ne', Real.rpow_one] at hpow
    have hN_lam_ge1 : 1 ≤ (N : ℝ) ^ lam := Real.one_le_rpow hN_ge1 (by linarith)
    have hbound_lt : C * ((N : ℝ) ^ lam + 1) < (N : ℝ) := by
      have hmul : 2 * C * (N : ℝ) ^ lam < (N : ℝ) := by
        calc 2 * C * (N : ℝ) ^ lam
            < (N : ℝ) ^ (1 - lam) * (N : ℝ) ^ lam :=
              mul_lt_mul_of_pos_right h2C_lt (Real.rpow_pos_of_pos hN_pos lam)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
      nlinarith
    set M : ℕ := ⌈(N : ℝ) ^ 2 / ((Nat.factorial (2 * N) : ℕ) : ℝ)⌉₊ + 1
    set c : ℕ := M * Nat.factorial (2 * N)
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * N) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * N)
    have hM_ge : (N : ℝ) ^ 2 / ((Nat.factorial (2 * N) : ℕ) : ℝ) ≤ (M : ℝ) := by
      have h1 := Nat.le_ceil ((N : ℝ) ^ 2 / ((Nat.factorial (2 * N) : ℕ) : ℝ))
      dsimp [M]; push_cast; linarith
    have hc_ge : (N : ℝ) ^ 2 ≤ (c : ℝ) := by
      have h1 := (div_le_iff₀ hfac_pos).mp hM_ge
      dsimp [c]; push_cast; exact h1
    have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le (by positivity) hc_ge
    set A : ℝ := (c : ℝ) * (N : ℝ) ^ (-(2 : ℝ))
    have hA_eq : A = (c : ℝ) / (N : ℝ) ^ 2 := by
      dsimp [A]; rw [Real.rpow_neg hN_pos.le, Real.rpow_two, div_eq_mul_inv]
    have hA_ge1 : 1 ≤ A := by
      rw [hA_eq, one_le_div (by positivity)]; exact hc_ge
    have hA_pos : 0 < A := by linarith
    have hg : HasMonomialSmoothScaleOrder P (fun x ↦ (c : ℝ) * x ^ (-(1 : ℝ))) (N : ℝ) (N : ℝ)
        2 A ε := by
      have hraw := hasMonomialSmoothScaleOrder_const_mul_rpow (P := P) (c := (c : ℝ)) (θ := -1)
        (B := (N : ℝ)) (h := (N : ℝ)) (ε := ε) (by norm_num) (by norm_num) hc_pos.ne' hN_pos hε0.le
      rw [show (1 : ℝ) - -1 = 2 by norm_num, abs_of_pos hc_pos, abs_neg, abs_one, mul_one,
        show (-1 : ℝ) - 1 = -2 by norm_num] at hraw
      exact hraw
    have hsum_bd := hsum (N : ℝ) (N : ℝ) A (fun x ↦ (c : ℝ) * x ^ (-(1 : ℝ)))
      hN_ge1 hN_ge1 le_rfl hA_pos hg
    have hfl1 : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
    have hfl2 : ⌊(N : ℝ) + (N : ℝ)⌋₊ = 2 * N := by
      rw [show (N : ℝ) + (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    have hterm_one : ∀ n ∈ Finset.Ioc N (2 * N),
        stdExp ((c : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) = 1 := fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hdvd : n ∣ c := dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hn.2) M
      rcases hdvd with ⟨q, hq⟩
      have hval : (c : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) = (q : ℝ) := by
        rw [hq, Nat.cast_mul, Real.rpow_neg_one, mul_assoc, mul_comm (q : ℝ), ← mul_assoc,
          mul_inv_cancel₀ hn_pos.ne', one_mul]
      rw [hval, stdExp_natCast]
    have hlhs : ‖∑ n ∈ Finset.Ioc ⌊(N : ℝ)⌋₊ ⌊(N : ℝ) + (N : ℝ)⌋₊,
        stdExp ((c : ℝ) * (n : ℝ) ^ (-(1 : ℝ)))‖ = (N : ℝ) := by
      rw [hfl1, hfl2, Finset.sum_congr rfl hterm_one, Finset.sum_const, Nat.card_Ioc,
        show 2 * N - N = N by omega, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    have hrhs_le : C * (A ^ κ * (N : ℝ) ^ lam + A⁻¹) ≤ C * ((N : ℝ) ^ lam + 1) := by
      rw [← hκ_zero, Real.rpow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (inv_le_one_of_one_le₀ hA_ge1)) hC.le
    linarith [hlhs ▸ hsum_bd]
  · exact Or.inl hκ_pos

/-- Positive witness for `CircleMethod.IsGKExponentPair`: the trivial pair $(0, 1)$ is a
finite-order Graham--Kolesnik exponent pair (with $P = 2$). -/
theorem isGKExponentPair_zero_one : IsGKExponentPair 0 1 := by
  rw [isGKExponentPair_iff]
  refine ⟨le_rfl, by norm_num, by norm_num, le_rfl,
    fun _ _ ↦ ⟨2, le_rfl, 1 / 4, by norm_num, by norm_num, 2, two_pos, ?_⟩⟩
  intro B h A g hB _ hhB hA _
  have htriv : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
  have hcard_le : ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) ≤ 2 * B := by
    linarith [Nat.floor_le (show 0 ≤ B + h by linarith),
      (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ⌊B + h⌋₊ ⌊B⌋₊)]
  calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
      ≤ 2 * B := htriv.trans hcard_le
    _ ≤ 2 * (A ^ (0 : ℝ) * B ^ (1 : ℝ) + A⁻¹) := by
        rw [Real.rpow_zero, Real.rpow_one, one_mul]; linarith [inv_nonneg.mpr hA.le]

/-- Non-trivial positive witness for `CircleMethod.IsGKExponentPair`: van der Corput's pair
$(1/2, 1/2)$ is a finite-order Graham--Kolesnik exponent pair (with $P = 2$ and
$\varepsilon = 1/4$), proved unconditionally via the Kusmin--Landau and second-derivative bounds. -/
theorem isGKExponentPair_half_half : IsGKExponentPair (1 / 2) (1 / 2) := by
  rw [isGKExponentPair_iff]
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, fun s hs ↦ ?_⟩
  set C : ℝ :=
    (18 * ((1 + (1 / 4 : ℝ)) * s) + 112 * (1 + (1 / 4 : ℝ))) /
        Real.sqrt ((1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-(s + 1)) * s) +
      1 / ((1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-s)) + 3
  have hc12_pos : 0 < (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-(s + 1)) * s :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)) hs
  have hc11_pos : 0 < (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-s) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)
  refine ⟨2, le_rfl, 1 / 4, by norm_num, by norm_num, C, by positivity,
    fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  exact norm_sum_stdExp_le_half_half_of_hasMonomialSmoothScaleOrder le_rfl hB hh1 hhB hA
    (by norm_num) (by norm_num) hg

/-- Negative witness for `CircleMethod.IsGKExponentPair`: $(-1, 1)$ is not a finite-order
Graham--Kolesnik exponent pair because $\kappa = -1 < 0$. -/
theorem not_isGKExponentPair_neg : ¬ IsGKExponentPair (-1) 1 := by
  intro h; exact not_isExponentPair_neg h.isExponentPair

end GKExponentPair

end CircleMethod
