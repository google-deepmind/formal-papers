module

public import PaperLib.NumberTheory.ExponentialSum.KusminLandau

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Monomial Smooth-Scale Phases and Graham--Kolesnik Exponent Pairs

This module develops Graham--Kolesnik $s$-monomial phase approximations (including exact power and
logarithmic phases) and the canonical Graham--Kolesnik exponent pair interface in `CircleMethod`:

- **$s$-monomial phase condition** (`CircleMethod.HasMonomialSmoothScale`,
  `CircleMethod.hasMonomialSmoothScale_def`, `CircleMethod.hasMonomialSmoothScale_iff`,
  `CircleMethod.HasMonomialSmoothScale.mono`,
  `CircleMethod.HasMonomialSmoothScale.hasSmoothDerivScale`): smooth phases on $[B, B + h]$ whose
  $(p + 1)$-th derivatives approximate $\sigma (-1)^p (\prod_{i < p} (s + i)) A B^s x^{-(s + p)}$
  within relative tolerance $\varepsilon$.
- **Exact logarithmic and power-phase witnesses** (`CircleMethod.hasMonomialSmoothScale_log`,
  `CircleMethod.hasMonomialSmoothScale_const_mul_rpow`,
  `CircleMethod.not_hasMonomialSmoothScale_const`): $\log x$ ($s = 1$) and $c x^\theta$
  ($0 < \theta < 1$, $s = 1 - \theta$) satisfy `HasMonomialSmoothScale` identically
  ($\varepsilon = 0$, hence every $\varepsilon \ge 0$), whereas constant functions never satisfy it
  for $\varepsilon < 1$.
- **Graham--Kolesnik exponent pairs** (`CircleMethod.IsExponentPair`,
  `CircleMethod.isExponentPair_def`, `CircleMethod.isExponentPair_iff`,
  `CircleMethod.isExponentPair_zero_one`, `CircleMethod.isExponentPair_half_half`,
  `CircleMethod.not_isExponentPair_neg`): the canonical exponent-pair predicate together with the
  trivial pair $(0, 1)$, van der Corput's unconditional non-trivial pair $(1/2, 1/2)$, and a
  negative witness.

## Main declarations

- `CircleMethod.HasMonomialSmoothScale`, `CircleMethod.hasMonomialSmoothScale_def`,
  `CircleMethod.hasMonomialSmoothScale_iff`, `CircleMethod.HasMonomialSmoothScale.mono`,
  `CircleMethod.HasMonomialSmoothScale.hasSmoothDerivScale`: Graham--Kolesnik $s$-monomial phase
  predicate and bridge to `CircleMethod.HasSmoothDerivScale`.
- `CircleMethod.hasMonomialSmoothScale_log`,
  `CircleMethod.hasMonomialSmoothScale_const_mul_rpow`,
  `CircleMethod.not_hasMonomialSmoothScale_const`: logarithmic, fractional-power, and constant
  witnesses for `HasMonomialSmoothScale`.
- `CircleMethod.IsExponentPair`, `CircleMethod.isExponentPair_def`,
  `CircleMethod.isExponentPair_iff`, `CircleMethod.isExponentPair_zero_one`,
  `CircleMethod.isExponentPair_half_half`, `CircleMethod.not_isExponentPair_neg`: exponent-pair
  predicate and witnesses.
-/

public section

namespace CircleMethod

/-! ### Graham--Kolesnik $s$-monomial phase condition -/

section MonomialScale

/-- Graham--Kolesnik $s$-monomial phase condition on $[B, B + h]$ (Graham--Kolesnik Section 3.2):
$s > 0$, $g$ is $C^\infty$ on $[B, B + h]$, and there exists a sign $\sigma \in \{1, -1\}$ such
that for every integer $p \ge 0$ and every $x \in [B, B + h]$,
$$\left|g^{(p + 1)}(x) - \sigma (-1)^p \Bigl(\prod_{i = 0}^{p - 1} (s + i)\Bigr) A B^s
x^{-(s + p)}\right| \le \varepsilon \Bigl(\prod_{i = 0}^{p - 1} (s + i)\Bigr) A B^s x^{-(s + p)}.$$
Exact power phases $c x^{1 - s}$ ($s \ne 1$) and $c \log x$ ($s = 1$) satisfy this condition with
$\varepsilon = 0$. -/
def HasMonomialSmoothScale (g : ℝ → ℝ) (B h s A ε : ℝ) : Prop :=
  0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ (p : ℕ), ∀ x ∈ Set.Icc B (B + h),
        |iteratedDeriv (p + 1) g x -
            σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
              (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
          ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))

/-- Definitional equality for `CircleMethod.HasMonomialSmoothScale`. -/
theorem hasMonomialSmoothScale_def (g : ℝ → ℝ) (B h s A ε : ℝ) :
    HasMonomialSmoothScale g B h s A ε =
      (0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ (p : ℕ), ∀ x ∈ Set.Icc B (B + h),
            |iteratedDeriv (p + 1) g x -
                σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                  (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
              ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))) := by
  rfl

/-- Unfolding equivalence for `CircleMethod.HasMonomialSmoothScale`. -/
@[simp, grind =]
theorem hasMonomialSmoothScale_iff {g : ℝ → ℝ} {B h s A ε : ℝ} :
    HasMonomialSmoothScale g B h s A ε ↔
      0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ (p : ℕ), ∀ x ∈ Set.Icc B (B + h),
            |iteratedDeriv (p + 1) g x -
                σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                  (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
              ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ))) := by
  rfl

/-- Monotonicity of `CircleMethod.HasMonomialSmoothScale` in the relative tolerance $\varepsilon$
when $B > 0$ and $A \ge 0$. -/
theorem HasMonomialSmoothScale.mono {g : ℝ → ℝ} {B h s A ε₁ ε₂ : ℝ}
    (hB : 0 < B) (hA : 0 ≤ A) (hle : ε₁ ≤ ε₂) (hg : HasMonomialSmoothScale g B h s A ε₁) :
    HasMonomialSmoothScale g B h s A ε₂ := by
  rcases hasMonomialSmoothScale_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  refine hasMonomialSmoothScale_iff.mpr ⟨hs, hcd, σ, hσ, fun p x hx ↦ (hbd p x hx).trans ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range p, (s + (i : ℝ)) :=
    Finset.prod_nonneg fun i _ ↦ by positivity
  have hrhs_nn :
      0 ≤ (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ))) :=
    mul_nonneg (mul_nonneg hprod_nn (mul_nonneg hA (Real.rpow_nonneg hB.le s)))
      (Real.rpow_nonneg hx_pos.le _)
  nlinarith

/-- Every $s$-monomial phase on $[B, B + h]$ ($B \ge 1$, $h \le B$, $A \ge 0$,
$0 \le \varepsilon < 1$) satisfies `CircleMethod.HasSmoothDerivScale` with explicit lower and upper
constants $c_1(j) = (1 - \varepsilon) 2^{-(s + j - 1)} \prod_{i = 0}^{j - 2} (s + i)$ and
$c_2(j) = (1 + \varepsilon) \prod_{i = 0}^{j - 2} (s + i)$. -/
theorem HasMonomialSmoothScale.hasSmoothDerivScale {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hB : 1 ≤ B) (hhB : h ≤ B) (hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hg : HasMonomialSmoothScale g B h s A ε) :
    HasSmoothDerivScale g B h A
      (fun j ↦ (1 - ε) * (2 : ℝ) ^ (-(s + ((j - 1 : ℕ) : ℝ))) *
        ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ)))
      (fun j ↦ (1 + ε) * ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) := by
  rcases hasMonomialSmoothScale_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  have hB_pos : 0 < B := by linarith
  refine hasSmoothDerivScale_iff.mpr ⟨hcd, fun j hj ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel]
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
  set P : ℝ := ∏ i ∈ Finset.range p, (s + (i : ℝ))
  set M : ℝ := P * (A * B ^ s) * x ^ (-(s + (p : ℝ)))
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg hprod_pos.le (mul_nonneg hA (Real.rpow_nonneg hB_pos.le s)))
      (Real.rpow_nonneg hx_pos.le _)
  have hσ_abs : |σ * (-1 : ℝ) ^ p| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    rcases hσ with rfl | rfl <;> simp
  have hmain_abs : |σ * (-1 : ℝ) ^ p * P * (A * B ^ s) * x ^ (-(s + (p : ℝ)))| = M := by
    rw [show σ * (-1 : ℝ) ^ p * P * (A * B ^ s) * x ^ (-(s + (p : ℝ))) =
      (σ * (-1 : ℝ) ^ p) * M by dsimp [M]; ring, abs_mul, hσ_abs, one_mul, abs_of_nonneg hM_nn]
  have hp_bd : |iteratedDeriv (p + 1) g x -
      σ * (-1 : ℝ) ^ p * P * (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤ ε * M := by
    simpa only [P, M, mul_assoc] using hbd p x hx
  have htri_lo : (1 - ε) * M ≤ |iteratedDeriv (p + 1) g x| := by
    have h1 := abs_sub_abs_le_abs_sub (σ * (-1 : ℝ) ^ p * P * (A * B ^ s) * x ^ (-(s + (p : ℝ))))
      (iteratedDeriv (p + 1) g x)
    rw [abs_sub_comm] at hp_bd
    linarith [h1.trans hp_bd, hmain_abs]
  have htri_hi : |iteratedDeriv (p + 1) g x| ≤ (1 + ε) * M := by
    have h1 := abs_sub_abs_le_abs_sub (iteratedDeriv (p + 1) g x)
      (σ * (-1 : ℝ) ^ p * P * (A * B ^ s) * x ^ (-(s + (p : ℝ))))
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
  have hPA_nn : 0 ≤ P * (A * B ^ s) :=
    mul_nonneg hprod_pos.le (mul_nonneg hA (Real.rpow_nonneg hB_pos.le s))
  refine ⟨?_, ?_⟩
  · calc (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * P * (A * B ^ (1 - ((p + 1 : ℕ) : ℤ)))
        = (1 - ε) * (P * (A * B ^ s) * ((2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ))))) := by
          rw [← hB_zpow]; ring
      _ ≤ (1 - ε) * M :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow_lo hPA_nn) (by linarith)
      _ ≤ |iteratedDeriv (p + 1) g x| := htri_lo
  · calc |iteratedDeriv (p + 1) g x|
        ≤ (1 + ε) * M := htri_hi
      _ ≤ (1 + ε) * (P * (A * B ^ s) * B ^ (-(s + (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_pow_hi hPA_nn) (by linarith)
      _ = (1 + ε) * P * (A * B ^ (1 - ((p + 1 : ℕ) : ℤ))) := by rw [← hB_zpow]; ring

private lemma iteratedDeriv_log_of_pos' :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv (k + 1) Real.log x =
        (-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-((k + 1 : ℕ) : ℤ))
  | 0, x, _ => by simp [iteratedDeriv_succ, Real.deriv_log]
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (k + 1) Real.log =ᶠ[nhds x]
        fun t : ℝ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * t ^ (-((k + 1 : ℕ) : ℤ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_log_of_pos' k ht
    rw [hev.deriv_eq, ((hasDerivAt_zpow (-((k + 1 : ℕ) : ℤ)) x (Or.inl hx.ne')).const_mul _).deriv,
      Nat.factorial_succ, show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by omega, ← mul_assoc]
    congr 1; push_cast; ring

private lemma prod_range_one_add_eq_factorial :
    ∀ p : ℕ, (∏ i ∈ Finset.range p, (1 + (i : ℝ))) = (p.factorial : ℝ)
  | 0 => by simp
  | p + 1 => by
    rw [Finset.prod_range_succ, prod_range_one_add_eq_factorial p, Nat.factorial_succ]
    push_cast; ring

/-- Positive witness for `CircleMethod.HasMonomialSmoothScale`: $\log x$ on $[B, B + h]$ ($B > 0$)
satisfies the $1$-monomial phase condition with $s = 1$, $A = B^{-1}$, and any tolerance
$\varepsilon \ge 0$ (in particular $\varepsilon = 0$). -/
theorem hasMonomialSmoothScale_log {B h ε : ℝ} (hB : 0 < B) (hε : 0 ≤ ε) :
    HasMonomialSmoothScale Real.log B h 1 B⁻¹ ε := by
  refine HasMonomialSmoothScale.mono hB (inv_nonneg.mpr hB.le) hε ?_
  rw [hasMonomialSmoothScale_iff]
  refine ⟨one_pos,
    fun x hx ↦ (Real.contDiffAt_log.mpr (by linarith [hx.1])).contDiffWithinAt,
    1, Or.inl rfl, fun p x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  rw [iteratedDeriv_log_of_pos' p hx_pos, prod_range_one_add_eq_factorial p,
    Real.rpow_one, inv_mul_cancel₀ hB.ne', mul_one, one_mul, zero_mul, zero_mul, zero_mul,
    ← Real.rpow_intCast x (-((p + 1 : ℕ) : ℤ)),
    show ((-((p + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -(1 + (p : ℝ)) by push_cast; ring,
    sub_self, abs_zero]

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

/-- Exact power-phase witness for `CircleMethod.HasMonomialSmoothScale`: for $0 < \theta < 1$,
$c \ne 0$, $B > 0$, and any $\varepsilon \ge 0$, the fractional-power phase $x \mapsto c x^\theta$
satisfies `HasMonomialSmoothScale` on $[B, B + h]$ with monomial exponent $s = 1 - \theta$ and
derivative scale $A = |c| \theta B^{\theta - 1}$. -/
theorem hasMonomialSmoothScale_const_mul_rpow {c θ B h ε : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : c ≠ 0) (hB : 0 < B) (hε : 0 ≤ ε) :
    HasMonomialSmoothScale (fun x ↦ c * x ^ θ) B h (1 - θ) (|c| * θ * B ^ (θ - 1)) ε := by
  have hA_nn : 0 ≤ |c| * θ * B ^ (θ - 1) :=
    mul_nonneg (mul_nonneg (abs_nonneg c) hθ0.le) (Real.rpow_nonneg hB.le _)
  refine HasMonomialSmoothScale.mono hB hA_nn hε ?_
  rw [hasMonomialSmoothScale_iff]
  have hcd : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ c * x ^ θ) (Set.Icc B (B + h)) :=
    fun x hx ↦ (contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hB hx.1).ne')).contDiffWithinAt
  set σ : ℝ := if 0 < c then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs with hc_pos
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσ_mul_abs : σ * |c| = c := by
    dsimp [σ]; split_ifs with hc_pos
    · rw [one_mul, abs_of_pos hc_pos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hc_pos) hc), neg_neg]
  have hAB : |c| * θ * B ^ (θ - 1) * B ^ (1 - θ) = |c| * θ := by
    rw [mul_assoc (|c| * θ), ← Real.rpow_add hB, show θ - 1 + (1 - θ) = 0 by ring,
      Real.rpow_zero, mul_one]
  refine ⟨by linarith, hcd, σ, hσ, fun p x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  rw [iteratedDeriv_const_mul_rpow_of_pos c θ (p + 1) hx_pos, prod_range_succ_sub_eq_neg_pow p,
    hAB, Nat.cast_succ, show θ - ((p : ℝ) + 1) = -(1 - θ + (p : ℝ)) by ring,
    zero_mul, zero_mul, zero_mul]
  have heq : c * (θ * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))) =
      σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))) * (|c| * θ) := by
    calc c * (θ * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ)))
        = (σ * |c|) * (θ * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))) := by
          rw [hσ_mul_abs]
      _ = σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))) * (|c| * θ) := by ring
  rw [heq, sub_self, abs_zero]

/-- Negative witness for `CircleMethod.HasMonomialSmoothScale`: no constant function satisfies the
$s$-monomial phase condition on $[B, B + h]$ when $B > 0$, $h \ge 0$, $A > 0$, and
$\varepsilon < 1$. -/
theorem not_hasMonomialSmoothScale_const {B h s A ε c : ℝ}
    (hB : 0 < B) (hh : 0 ≤ h) (hA : 0 < A) (hε1 : ε < 1) :
    ¬ HasMonomialSmoothScale (fun _ ↦ c) B h s A ε := by
  intro hmon
  rcases hasMonomialSmoothScale_iff.mp hmon with ⟨hs, _, σ, hσ, hbd⟩
  have hp0 := hbd 0 B ⟨le_rfl, by linarith⟩
  simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
    add_zero, show iteratedDeriv 1 (fun _ : ℝ ↦ c) B = 0 by simp [iteratedDeriv_succ], zero_sub,
    abs_neg] at hp0
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hpos : 0 < A * B ^ s * B ^ (-s) :=
    mul_pos (mul_pos hA (Real.rpow_pos_of_pos hB s)) (Real.rpow_pos_of_pos hB (-s))
  rw [show |σ * (A * B ^ s) * B ^ (-s)| = |σ| * (A * B ^ s * B ^ (-s)) by
    rw [mul_assoc, abs_mul, abs_of_pos hpos], hσ_abs, one_mul, mul_assoc] at hp0
  nlinarith

end MonomialScale

/-! ### Graham--Kolesnik exponent pairs -/

section ExponentPair

/-- Graham--Kolesnik exponent pair predicate (Graham--Kolesnik Section 3.2, Definition on
p. 30--31): $(\kappa, \lambda) \in [0, 1/2] \times [1/2, 1]$ is an *exponent pair* if for every
monomial parameter $s > 0$ there exist a relative tolerance $\varepsilon \in (0, 1/2)$ and a
constant $C > 0$ such that for all $B \ge 1$, $1 \le h \le B$, $A > 0$, and every phase $g$
satisfying `CircleMethod.HasMonomialSmoothScale g B h s A ε`,
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\right| \le
C\bigl(A^\kappa B^\lambda + A^{-1}\bigr).$$ -/
def IsExponentPair (κ lam : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
    ∀ s : ℝ, 0 < s →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
        ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
          1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScale g B h s A ε →
            ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
              C * (A ^ κ * B ^ lam + A⁻¹)

/-- Definitional equality for `CircleMethod.IsExponentPair`. -/
theorem isExponentPair_def (κ lam : ℝ) :
    IsExponentPair κ lam =
      (0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        ∀ s : ℝ, 0 < s →
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
            ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
              1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScale g B h s A ε →
                ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                  C * (A ^ κ * B ^ lam + A⁻¹)) := by rfl

/-- Unfolding equivalence for `CircleMethod.IsExponentPair`. -/
@[simp, grind =]
theorem isExponentPair_iff {κ lam : ℝ} :
    IsExponentPair κ lam ↔
      0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        ∀ s : ℝ, 0 < s →
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
            ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
              1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScale g B h s A ε →
                ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                  C * (A ^ κ * B ^ lam + A⁻¹) := by rfl

/-- Positive witness for `CircleMethod.IsExponentPair`: the trivial pair $(0, 1)$ is an exponent
pair. -/
theorem isExponentPair_zero_one : IsExponentPair 0 1 := by
  rw [isExponentPair_iff]
  refine ⟨le_rfl, by norm_num, by norm_num, le_rfl,
    fun _ _ ↦ ⟨1 / 4, by norm_num, by norm_num, 2, two_pos, ?_⟩⟩
  intro B h A g hB hh1 hhB hA _
  have htriv : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])
  have hcard_le : ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) ≤ 2 * B := by
    linarith [Nat.floor_le (show 0 ≤ B + h by linarith),
      (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ⌊B + h⌋₊ ⌊B⌋₊)]
  calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
      ≤ 2 * B := htriv.trans hcard_le
    _ ≤ 2 * (A ^ (0 : ℝ) * B ^ (1 : ℝ) + A⁻¹) := by
        rw [Real.rpow_zero, Real.rpow_one, one_mul]; linarith [inv_nonneg.mpr hA.le]

/-- Non-trivial positive witness for `CircleMethod.IsExponentPair`: van der Corput's pair
$(1/2, 1/2)$ is an exponent pair, proved unconditionally via the Kusmin--Landau and
second-derivative bounds. -/
theorem isExponentPair_half_half : IsExponentPair (1 / 2) (1 / 2) := by
  rw [isExponentPair_iff]
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, fun s hs ↦ ?_⟩
  set c₁ : ℕ → ℝ := fun j ↦ (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-(s + ((j - 1 : ℕ) : ℝ))) *
    ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))
  set c₂ : ℕ → ℝ := fun j ↦ (1 + (1 / 4 : ℝ)) * ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))
  set C : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3
  have hc1_1_pos : 0 < c₁ 1 := by dsimp [c₁]; positivity
  have hc1_2_pos : 0 < c₁ 2 := by
    dsimp [c₁]; exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _))
      (Finset.prod_pos fun i _ ↦ by positivity)
  have hc2_1_pos : 0 < c₂ 1 := by dsimp [c₂]; positivity
  have hc2_2_pos : 0 < c₂ 2 := by
    dsimp [c₂]; exact mul_pos (by norm_num) (Finset.prod_pos fun i _ ↦ by positivity)
  refine ⟨1 / 4, by norm_num, by norm_num, C, by positivity, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  exact norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale hB hh1 hhB hA
    (hg.hasSmoothDerivScale hB hhB hA.le (by norm_num) (by norm_num))

/-- Negative witness for `CircleMethod.IsExponentPair`: $(-1, 1)$ is not an exponent pair because
$\kappa = -1 < 0$. -/
theorem not_isExponentPair_neg : ¬ IsExponentPair (-1) 1 := by
  intro h; rw [isExponentPair_iff] at h; linarith [h.1]

end ExponentPair

end CircleMethod
