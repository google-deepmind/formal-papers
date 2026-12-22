module

public import PaperLib.NumberTheory.Diophantine.PerfectPowers
public import Mathlib.Data.Set.Finite.Basic

import PaperLib.NumberTheory.DiophantineApproximation.SUnitEquation
import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLogarithms
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Ideal.DvdAway
import TauCeti.NumberTheory.NumberField.SplittingField

/-!
# Perfect Powers in Non-Degenerate Integer Binary Recurrences (Pethő–Shorey–Stewart)

This module proves unconditionally under standard Lean axioms the **Pethő–Shorey–Stewart theorem**
(Pethő 1982;
Shorey–Stewart 1983): for any nonzero integers $a, b, \alpha, \beta \in \mathbb{Z}$ with
$\alpha \neq \pm \beta$, the set of indices $t \in \mathbb{N}$ for which
$a \alpha^t + b \beta^t \in \mathcal{P}_{\mathbb{Z}}$ is finite. As a direct consequence, for every
nonzero rational $\gamma \in \mathbb{Q}^\times$, the shifted dyadic sequence $\gamma - 2^t$ lies in
$\mathcal{P}_{\mathbb{Q}}$ for only finitely many $t \in \mathbb{N}$ (and avoids
$\mathcal{P}_{\mathbb{Q}}$ for all integers $t > D(\gamma)$). Finally, we establish
single-hypothesis sharpness counterexamples showing that dropping any of the six
nonvanishing/non-degeneracy hypotheses in Pethő–Shorey–Stewart or $\gamma \neq 0$ in the
shifted-dyadic corollary produces infinitely many perfect powers.

The proof combines two unconditional Layer 2–3 Diophantine-approximation pillars:
1. **Uniform exponent bound via Kunrui Yu's $p$-adic linear forms in logarithms**
   (`Rat.yu_padicValRat_prod_zpow_sub_one_le`): assuming $|\alpha| > |\beta| \ge 1$ by symmetry and
   choosing a prime $p \mid (\alpha / \gcd(\alpha, \beta))$, Euclidean division $t = n q + r$
   expresses $(a / b) (\alpha / \beta)^t = (y / \beta^q)^n \beta^{-r} b^{-1} - 1 \neq 0$, comparing
   the linear $p$-adic order $\ge t - v_p(b)$ against Yu's logarithmic height bound to bound
   $n \le N_0$ uniformly for all large $t$.
2. **Fixed-exponent finiteness via number-field $S$-unit equations**
   (`TauCeti.NumberField.exists_finset_subgroup_forall_eq_mul` and
   `TauCeti.hasFiniteNondegenerateSolutions_of_fg`): for each fixed $n \in [2, N_0]$ and residue
   $r < n$, splitting $X^n - a \alpha^r$ over $K$ yields two distinct algebraic-integer roots
   $\theta_1 \neq \theta_2 \in \mathcal{O}_K$, reducing $y^n - a \alpha^r (\alpha^q)^n =
   b \beta^{n q + r}$ to finitely many two-term $S$-unit equations in $K^\times$, which restrict
   $y / \alpha^q \in \mathbb{Q}$ to a finite set and uniquely determine $q$.

## Main declarations

- `Int.finite_setOf_isPerfectPower_mul_pow_add_mul_pow`,
  `Int.exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow`,
  `Int.exists_int_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow`: Pethő–Shorey–Stewart finiteness
  and threshold formulations for $a \alpha^t + b \beta^t \in \mathcal{P}_{\mathbb{Z}}$.
- `Rat.finite_setOf_isPerfectPower_sub_two_pow`,
  `Rat.exists_forall_gt_not_isPerfectPower_sub_two_pow`,
  `Rat.exists_int_forall_gt_not_isPerfectPower_sub_two_zpow`: finiteness and integer threshold
  formulations for $\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$ ($\gamma \neq 0$).
- `Int.infinite_setOf_isPerfectPower_zero_mul_pow_add`,
  `Int.infinite_setOf_isPerfectPower_mul_pow_add_zero_mul_pow`,
  `Int.infinite_setOf_isPerfectPower_mul_zero_pow_add`,
  `Int.infinite_setOf_isPerfectPower_add_mul_zero_pow`,
  `Int.infinite_setOf_isPerfectPower_same_base_witness`,
  `Int.infinite_setOf_isPerfectPower_neg_base_witness`,
  `Rat.infinite_setOf_isPerfectPower_zero_sub_two_pow`: hypothesis-sharpness witnesses.
- `Int.nonempty_and_finite_isPerfectPower_seven_pow_add_two_pow`,
  `Rat.nonempty_and_finite_isPerfectPower_nine_div_four_sub_two_pow`: intended-domain witnesses with
  nontrivial perfect-power hits.

## References

* Katerina Santicola, *Reverse Engineered Diophantine Equations over $\mathbb{Q}$*,
  arXiv:2208.05145 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open IsDedekindDomain NumberField Polynomial
open scoped NumberField Polynomial

/-! ### 1. Pethő–Shorey–Stewart Theorem for Integer Binary Recurrences -/

namespace Int

section PethoShoreyStewartHelpers

/-- Elementary dominance bound: if $B + 1 \le A$, then $(B + t) B^t \le B A^t$ for all
$t \in \mathbb{N}$. -/
private lemma add_mul_pow_le_mul_pow {B A : ℕ} (hBA : B + 1 ≤ A) :
    ∀ t : ℕ, (B + t) * B ^ t ≤ B * A ^ t
  | 0 => by simp
  | t + 1 => by
    have hstep : (B + t + 1) * B ≤ (B + t) * A :=
      (by nlinarith : (B + t + 1) * B ≤ (B + t) * (B + 1)).trans (Nat.mul_le_mul_left _ hBA)
    calc (B + (t + 1)) * B ^ (t + 1)
        = ((B + t + 1) * B) * B ^ t := by ring
      _ ≤ ((B + t) * A) * B ^ t := Nat.mul_le_mul_right _ hstep
      _ = ((B + t) * B ^ t) * A := by ring
      _ ≤ (B * A ^ t) * A := Nat.mul_le_mul_right A (add_mul_pow_le_mul_pow hBA t)
      _ = B * A ^ (t + 1) := by ring

/-- When $|\alpha| > |\beta| \ge 1$ and $a \neq 0$, for every
$t \ge |\beta| (|b| + 2) + 1$ we have $|a \alpha^t + b \beta^t| \ge 2$. -/
private lemma two_le_natAbs_recurrence_of_ge {a b α β : ℤ} (ha : a ≠ 0) (hβ : β ≠ 0)
    (hβα : β.natAbs < α.natAbs) {t : ℕ} (ht : β.natAbs * (b.natAbs + 2) + 1 ≤ t) :
    2 ≤ (a * α ^ t + b * β ^ t).natAbs := by
  set B := β.natAbs
  set A := α.natAbs
  have hB : 1 ≤ B := Int.natAbs_pos.mpr hβ
  have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have hdom : (b.natAbs + 2) * B ^ t ≤ A ^ t := by
    apply Nat.le_of_mul_le_mul_left _ hB
    calc B * ((b.natAbs + 2) * B ^ t)
        = (B * (b.natAbs + 2)) * B ^ t := by ring
      _ ≤ (B + t) * B ^ t := Nat.mul_le_mul_right _ (by omega)
      _ ≤ B * A ^ t := add_mul_pow_le_mul_pow hβα t
  have hBp : 1 ≤ B ^ t := Nat.one_le_pow t B hB
  have hgap : b.natAbs * B ^ t + 2 ≤ a.natAbs * A ^ t := by
    calc b.natAbs * B ^ t + 2 ≤ (b.natAbs + 2) * B ^ t := by nlinarith
      _ ≤ 1 * A ^ t := by simpa using hdom
      _ ≤ a.natAbs * A ^ t := Nat.mul_le_mul_right _ ha1
  have htri : a.natAbs * A ^ t ≤ (a * α ^ t + b * β ^ t).natAbs + b.natAbs * B ^ t := by
    simpa [Int.natAbs_mul, Int.natAbs_pow, A, B] using
      Int.natAbs_add_le (a * α ^ t + b * β ^ t) (-(b * β ^ t))
  omega

/-- Elementary linear upper bound on the exponent: if $a \alpha^t + b \beta^t = y^n$ with
$n \ge 2$ and $t \ge |\beta|(|b| + 2) + 1$, then $|y| \ge 2$ and
$n \le (|a| + |b| + |\alpha|) t$. -/
private lemma two_le_natAbs_and_exp_le_linear {a b α β y : ℤ} (ha : a ≠ 0) (hβ : β ≠ 0)
    (hβα : β.natAbs < α.natAbs) {t n : ℕ} (ht : β.natAbs * (b.natAbs + 2) + 1 ≤ t)
    (heq : a * α ^ t + b * β ^ t = y ^ n) :
    2 ≤ y.natAbs ∧ y.natAbs ^ n ≤ (a.natAbs + b.natAbs) * α.natAbs ^ t ∧
      n ≤ (a.natAbs + b.natAbs + α.natAbs) * t := by
  have hge2 : 2 ≤ y.natAbs ^ n := by
    rw [← Int.natAbs_pow, ← heq]
    exact two_le_natAbs_recurrence_of_ge ha hβ hβα ht
  have hy2 : 2 ≤ y.natAbs := by
    by_contra hlt
    have hpow1 : y.natAbs ^ n ≤ 1 ^ n := Nat.pow_le_pow_left (by omega) n
    rw [one_pow] at hpow1
    omega
  have hub : y.natAbs ^ n ≤ (a.natAbs + b.natAbs) * α.natAbs ^ t := by
    rw [← Int.natAbs_pow, ← heq]
    calc (a * α ^ t + b * β ^ t).natAbs
        ≤ a.natAbs * α.natAbs ^ t + b.natAbs * β.natAbs ^ t := by
          simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_add_le (a * α ^ t) (b * β ^ t)
      _ ≤ a.natAbs * α.natAbs ^ t + b.natAbs * α.natAbs ^ t :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hβα.le t)) _
      _ = (a.natAbs + b.natAbs) * α.natAbs ^ t := by ring
  have h2pow : 2 ^ n ≤ 2 ^ ((a.natAbs + b.natAbs) + α.natAbs * t) := by
    calc 2 ^ n ≤ y.natAbs ^ n := Nat.pow_le_pow_left hy2 n
      _ ≤ (a.natAbs + b.natAbs) * α.natAbs ^ t := hub
      _ ≤ 2 ^ (a.natAbs + b.natAbs) * (2 ^ α.natAbs) ^ t :=
          Nat.mul_le_mul (a.natAbs + b.natAbs).lt_two_pow_self.le
            (Nat.pow_le_pow_left α.natAbs.lt_two_pow_self.le t)
      _ = 2 ^ ((a.natAbs + b.natAbs) + α.natAbs * t) := by rw [← pow_mul, ← pow_add]
  have hn_add : n ≤ (a.natAbs + b.natAbs) + α.natAbs * t :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  refine ⟨hy2, hub, ?_⟩
  have ht1 : 1 ≤ t := by omega
  calc n ≤ (a.natAbs + b.natAbs) * 1 + α.natAbs * t := by omega
    _ ≤ (a.natAbs + b.natAbs) * t + α.natAbs * t :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ht1) _
    _ = (a.natAbs + b.natAbs + α.natAbs) * t := by ring

/-- Quadratic exponential bound $(\log n)^2 \le 2 n$ for all $n \ge 1$. -/
private lemma sq_log_natCast_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hquad := Real.quadratic_le_exp_of_nonneg hlog_nn
  rw [Real.exp_log hn_pos] at hquad
  linarith

/-- Extraction of a prime $p$ with $v_p(\alpha / \beta) \ge 1$ when $|\alpha| > |\beta| \ge 1$. -/
private lemma exists_prime_one_le_padicValRat_div {α β : ℤ} (hβ : β ≠ 0)
    (hβα : β.natAbs < α.natAbs) :
    ∃ p : ℕ, p.Prime ∧ 1 ≤ padicValRat p ((α : ℚ) / β) := by
  set g : ℕ := Nat.gcd α.natAbs β.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hβ)
  set A₀ : ℕ := α.natAbs / g
  set B₀ : ℕ := β.natAbs / g
  have hA₀_mul : A₀ * g = α.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hB₀_mul : B₀ * g = β.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hB₀_pos : 1 ≤ B₀ := by
    rcases Nat.eq_zero_or_pos B₀ with h0 | hpos
    · rw [h0, zero_mul] at hB₀_mul
      exact absurd hB₀_mul.symm (Int.natAbs_pos.mpr hβ).ne'
    · exact hpos
  have hBA₀ : B₀ < A₀ := by nlinarith
  have hcop : Nat.Coprime A₀ B₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  set p : ℕ := A₀.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpA₀ : p ∣ A₀ := A₀.minFac_dvd
  have hpB₀ : ¬ p ∣ B₀ := fun hdvd ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpA₀ hdvd)
  refine ⟨p, hp, ?_⟩
  have hα_ne : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (by omega))
  have hβ_ne : (β : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hβ
  have hval_abs (z : ℤ) : padicValRat p (z : ℚ) = padicValRat p (z.natAbs : ℚ) := by
    rw [padicValRat.of_int, padicValInt, padicValRat.of_nat]
  have hratio_abs : ((α.natAbs : ℚ) / β.natAbs) = (A₀ : ℚ) / B₀ := by
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [← hA₀_mul, ← hB₀_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hgQ]
  have hval_eq : padicValRat p ((α : ℚ) / β) =
      (padicValNat p A₀ : ℤ) - (padicValNat p B₀ : ℤ) := by
    rw [padicValRat.div hα_ne hβ_ne, hval_abs α, hval_abs β,
      ← padicValRat.div (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr hβ).ne'),
      hratio_abs, padicValRat.div (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by omega)),
      padicValRat.of_nat, padicValRat.of_nat, ← Nat.padicValNat_def, ← Nat.padicValNat_def]
  have hA₀_val : 1 ≤ padicValNat p A₀ := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (by omega)).mp (by simpa using hpA₀)
  have hB₀_val : padicValNat p B₀ = 0 := by
    rw [Nat.padicValNat_def]
    by_contra hne
    exact hpB₀ (Nat.multiplicity_dvd_of_ne_zero hne)
  rw [hval_eq, hB₀_val]
  omega

/-- Modified height estimate for $y / \beta^q$ when $|y|^n \le (|a| + |b|) |\alpha|^t$ and
$n q \le t$. -/
private lemma yuModifiedLogHeight_div_pow_le {a b α β y : ℤ} {p n q t : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hβ : β ≠ 0) (hβα : β.natAbs < α.natAbs)
    (hn : 2 ≤ n) (hnq : n * q ≤ t)
    (hub : y.natAbs ^ n ≤ (a.natAbs + b.natAbs) * α.natAbs ^ t) :
    NumberField.yuModifiedLogHeight 1 1 p ((y : ℚ) / ((β ^ q : ℤ) : ℚ)) ≤
      (t : ℝ) / (n : ℝ) * Real.log (α.natAbs : ℝ) +
        (Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) + Real.log (p : ℝ) + 1) := by
  set γ₀ : ℚ := (y : ℚ) / ((β ^ q : ℤ) : ℚ)
  set M₀ : ℝ := Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) + Real.log (p : ℝ) + 1
  have hab_ge2 : 2 ≤ a.natAbs + b.natAbs := by
    have := Int.natAbs_pos.mpr ha; have := Int.natAbs_pos.mpr hb; omega
  have hlog_ab_nn : 0 ≤ Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a.natAbs + b.natAbs))
  have hlog_α_nn : 0 ≤ Real.log (α.natAbs : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ α.natAbs))
  have htn_nn : 0 ≤ (t : ℝ) / (n : ℝ) * Real.log (α.natAbs : ℝ) := by positivity
  have hH_pow : Height.mulHeight₁ γ₀ ^ n ≤
      ((a.natAbs + b.natAbs : ℕ) : ℝ) * (α.natAbs : ℝ) ^ t := by
    have hdiv := Rat.mulHeight₁_intCast_div_le y (pow_ne_zero q hβ)
    refine (pow_le_pow_left₀ (Height.mulHeight₁_nonneg γ₀) hdiv n).trans ?_
    have hy_abs : |(y : ℝ)| = (y.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hβ_abs : |((β ^ q : ℤ) : ℝ)| = ((β.natAbs ^ q : ℕ) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.natAbs_pow, Int.cast_natCast]
    rw [hy_abs, hβ_abs]
    rcases le_total (y.natAbs : ℝ) ((β.natAbs ^ q : ℕ) : ℝ) with hle | hle
    · rw [max_eq_right hle]
      have hβ_pow : (β.natAbs ^ q) ^ n ≤ (a.natAbs + b.natAbs) * α.natAbs ^ t := by
        calc (β.natAbs ^ q) ^ n = β.natAbs ^ (n * q) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ α.natAbs ^ (n * q) := Nat.pow_le_pow_left hβα.le _
          _ ≤ 1 * α.natAbs ^ t := by simpa using Nat.pow_le_pow_right (by omega) hnq
          _ ≤ (a.natAbs + b.natAbs) * α.natAbs ^ t := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast hβ_pow
    · rw [max_eq_left hle]; exact_mod_cast hub
  have hlog_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have hlog_γ₀ : absLogHeight₁ γ₀ ≤ (t : ℝ) / (n : ℝ) * Real.log (α.natAbs : ℝ) + M₀ := by
    have hγ₀_abs : absLogHeight₁ γ₀ = Height.logHeight₁ γ₀ := by
      simpa using NumberField.absLogHeight₁_ratCast (F := ℚ) γ₀
    rw [hγ₀_abs, Height.logHeight₁_eq_log_mulHeight₁]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα_pos : (0 : ℝ) < (α.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < α.natAbs)
    have hmul_log : (n : ℝ) * Real.log (Height.mulHeight₁ γ₀) ≤
        Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) + (t : ℝ) * Real.log (α.natAbs : ℝ) := by
      rw [← Real.log_pow]
      calc Real.log (Height.mulHeight₁ γ₀ ^ n)
          ≤ Real.log (((a.natAbs + b.natAbs : ℕ) : ℝ) * (α.natAbs : ℝ) ^ t) :=
            Real.log_le_log (pow_pos (Height.mulHeight₁_pos γ₀) n) hH_pow
        _ = Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) + (t : ℝ) * Real.log (α.natAbs : ℝ) := by
            rw [Real.log_mul (by positivity) (pow_ne_zero t hα_pos.ne'), Real.log_pow]
    have hdiv_n := (le_div_iff₀' hn_pos).mpr hmul_log
    have hlog_div_le : Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) / (n : ℝ) ≤
        Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) :=
      div_le_self hlog_ab_nn (by exact_mod_cast (by omega : 1 ≤ n))
    dsimp only [M₀]
    linarith [add_div (Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ))
      ((t : ℝ) * Real.log (α.natAbs : ℝ)) (n : ℝ),
      mul_div_right_comm (t : ℝ) (Real.log (α.natAbs : ℝ)) (n : ℝ)]
  refine NumberField.yuModifiedLogHeight_le_iff.mpr ⟨hlog_γ₀, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul, div_one]; dsimp only [M₀]; linarith
  · simp only [Nat.cast_one, div_one]; dsimp only [M₀]; linarith

/-- Core Yu $p$-adic comparison for a solution $a \alpha^t + b \beta^t = y^n$ with $n \ge 3$. -/
private lemma sub_padicValRat_le_yu_rhs {a b α β y : ℤ} {p t n : ℕ}
    (hp : p.Prime) (hp_val : 1 ≤ padicValRat p ((α : ℚ) / β))
    (ha : a ≠ 0) (hb : b ≠ 0) (hβ : β ≠ 0) (hβα : β.natAbs < α.natAbs)
    (ht0 : β.natAbs * (b.natAbs + 2) + 1 ≤ t) (hn3 : 3 ≤ n)
    (heq : a * α ^ t + b * β ^ t = y ^ n) :
    let M₀ : ℝ := Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) + Real.log (p : ℝ) + 1
    let K₁ : ℝ := NumberField.yuPadicConst 3 1 1 1 p *
      NumberField.yuModifiedLogHeight 1 1 p (β : ℚ) *
      NumberField.yuModifiedLogHeight 1 1 p (b : ℚ)
    let K₂ : ℝ := max 1 (K₁ * (Real.log (α.natAbs : ℝ) + M₀))
    (t : ℝ) - |(padicValRat p (b : ℚ) : ℝ)| ≤
      K₂ * (Real.log (n : ℝ) / (n : ℝ)) * (t : ℝ) + K₂ * Real.log (n : ℝ) := by
  intro M₀ K₁ K₂
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hy2, hub, -⟩ := two_le_natAbs_and_exp_le_linear ha hβ hβα ht0 heq
  have hy_ne : y ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  set q : ℕ := t / n
  set r : ℕ := t % n
  have hdiv_mod : n * q + r = t := Nat.div_add_mod t n
  have hr_lt : r < n := Nat.mod_lt t (by omega)
  let γ : Fin 3 → ℚ := ![((y : ℚ) / ((β ^ q : ℤ) : ℚ)), (β : ℚ), (b : ℚ)]
  let e : Fin 3 → ℤ := ![(n : ℤ), -(r : ℤ), -1]
  have hγ_ne : ∀ j : Fin 3, γ j ≠ 0 := by
    intro j; fin_cases j
    · exact div_ne_zero (Int.cast_ne_zero.mpr hy_ne) (Int.cast_ne_zero.mpr (pow_ne_zero q hβ))
    · exact Int.cast_ne_zero.mpr hβ
    · exact Int.cast_ne_zero.mpr hb
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; simp only [e, Matrix.cons_val_zero, Pi.zero_apply] at this; omega
  have hα_ne : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (by omega))
  have hβ_ne : (β : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hβ
  have ha_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hb_ne : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hprod_eq : (∏ j : Fin 3, γ j ^ e j) - 1 = ((a : ℚ) / b) * ((α : ℚ) / β) ^ t := by
    have hprod_val : (∏ j : Fin 3, γ j ^ e j) =
        ((y : ℚ) / ((β : ℚ) ^ q)) ^ n * ((β : ℚ) ^ r)⁻¹ * (b : ℚ)⁻¹ := by
      simp [Fin.prod_univ_three, γ, e]
    have hpow_split : (β : ℚ) ^ t = ((β : ℚ) ^ q) ^ n * (β : ℚ) ^ r := by
      rw [← pow_mul, mul_comm q n, ← pow_add, hdiv_mod]
    have hyQ : (y : ℚ) ^ n = (a : ℚ) * (α : ℚ) ^ t + (b : ℚ) * (β : ℚ) ^ t := by
      exact_mod_cast heq.symm
    rw [hprod_val, div_pow, div_pow, hyQ, hpow_split]; field_simp [hb_ne, hβ_ne]; ring
  have hΞ_ne : (∏ j : Fin 3, γ j ^ e j) - 1 ≠ 0 := by
    rw [hprod_eq]
    exact mul_ne_zero (div_ne_zero ha_ne hb_ne) (pow_ne_zero t (div_ne_zero hα_ne hβ_ne))
  have hyu := Rat.yu_padicValRat_prod_zpow_sub_one_le hp (by decide : 1 ≤ 3) γ hγ_ne e he_ne hΞ_ne
  have hval_lb : (t : ℝ) - |(padicValRat p (b : ℚ) : ℝ)| ≤
      (padicValRat p ((∏ j : Fin 3, γ j ^ e j) - 1) : ℝ) := by
    have hval_z : (t : ℤ) - padicValRat p (b : ℚ) ≤
        padicValRat p (((a : ℚ) / b) * ((α : ℚ) / β) ^ t) := by
      rw [padicValRat.mul (div_ne_zero ha_ne hb_ne) (pow_ne_zero t (div_ne_zero hα_ne hβ_ne)),
        padicValRat.div ha_ne hb_ne, padicValRat.pow]
      have ha_nn : 0 ≤ padicValRat p (a : ℚ) := by rw [padicValRat.of_int]; exact Nat.cast_nonneg _
      have ht_mul := le_mul_of_one_le_right (Nat.cast_nonneg t) hp_val
      omega
    rw [hprod_eq]
    have hval_r : (t : ℝ) - (padicValRat p (b : ℚ) : ℝ) ≤
        (padicValRat p (((a : ℚ) / b) * ((α : ℚ) / β) ^ t) : ℝ) := by exact_mod_cast hval_z
    linarith [le_abs_self (padicValRat p (b : ℚ) : ℝ)]
  have hB_le : NumberField.yuMaxExponent e ≤ n := by
    refine NumberField.yuMaxExponent_le_iff.mpr ⟨fun j ↦ ?_, hn3⟩
    fin_cases j <;> simp [e] <;> omega
  have hlogB : Real.log (NumberField.yuMaxExponent e : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by linarith [NumberField.three_le_yuMaxExponent e] :
      0 < NumberField.yuMaxExponent e)) (by exact_mod_cast hB_le)
  have hH0 := yuModifiedLogHeight_div_pow_le (p := p) (q := q) ha hb hβ hβα
    (by omega) (by omega) hub
  have hK1_pos : 0 < K₁ := mul_pos (mul_pos (NumberField.yuPadicConst_pos le_rfl le_rfl hp.pos)
    (NumberField.yuModifiedLogHeight_pos le_rfl 1 p (β : ℚ)))
    (NumberField.yuModifiedLogHeight_pos le_rfl 1 p (b : ℚ))
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hprodH : NumberField.yuPadicConst 3 1 1 1 p *
      Real.log (NumberField.yuMaxExponent e : ℝ) *
      (∏ j : Fin 3, NumberField.yuModifiedLogHeight 1 1 p (γ j)) =
      K₁ * Real.log (NumberField.yuMaxExponent e : ℝ) *
        NumberField.yuModifiedLogHeight 1 1 p (γ 0) := by
    have h3 : (∏ j : Fin 3, NumberField.yuModifiedLogHeight 1 1 p (γ j)) =
        NumberField.yuModifiedLogHeight 1 1 p (γ 0) *
          NumberField.yuModifiedLogHeight 1 1 p (β : ℚ) *
          NumberField.yuModifiedLogHeight 1 1 p (b : ℚ) := by
      simp [Fin.prod_univ_three, γ, mul_assoc]
    rw [h3]; dsimp only [K₁]; ring
  have hstep1 : K₁ * Real.log (NumberField.yuMaxExponent e : ℝ) *
      NumberField.yuModifiedLogHeight 1 1 p (γ 0) ≤
      K₁ * Real.log (n : ℝ) * ((t : ℝ) / (n : ℝ) * Real.log (α.natAbs : ℝ) + M₀) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlogB hK1_pos.le) hH0
      (NumberField.yuModifiedLogHeight_nonneg 1 1 p (γ 0)) (mul_nonneg hK1_pos.le hlogn_pos.le)
  have hM0_pos : 0 < M₀ := by
    have : 0 ≤ Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) := Real.log_nonneg (by
      exact_mod_cast (by have := Int.natAbs_pos.mpr ha; have := Int.natAbs_pos.mpr hb; omega :
        1 ≤ a.natAbs + b.natAbs))
    have : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    dsimp only [M₀]; linarith
  have hlogα_nn : 0 ≤ Real.log (α.natAbs : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ α.natAbs))
  have hK1_α : K₁ * Real.log (α.natAbs : ℝ) ≤ K₂ :=
    (by nlinarith : K₁ * Real.log (α.natAbs : ℝ) ≤ K₁ * (Real.log (α.natAbs : ℝ) + M₀)).trans
      (le_max_right _ _)
  have hK1_M0 : K₁ * M₀ ≤ K₂ :=
    (by nlinarith : K₁ * M₀ ≤ K₁ * (Real.log (α.natAbs : ℝ) + M₀)).trans (le_max_right _ _)
  have ht1 := mul_le_mul_of_nonneg_right hK1_α
    (by positivity : 0 ≤ Real.log (n : ℝ) * ((t : ℝ) / (n : ℝ)))
  have ht2 := mul_le_mul_of_nonneg_right hK1_M0 hlogn_pos.le
  linarith [hval_lb.trans (hyu.trans (hprodH ▸ hstep1)),
    show K₁ * Real.log (n : ℝ) * ((t : ℝ) / (n : ℝ) * Real.log (α.natAbs : ℝ) + M₀) =
      (K₁ * Real.log (α.natAbs : ℝ)) * (Real.log (n : ℝ) * ((t : ℝ) / (n : ℝ))) +
        (K₁ * M₀) * Real.log (n : ℝ) by ring,
    show K₂ * (Real.log (n : ℝ) * ((t : ℝ) / (n : ℝ))) =
      K₂ * (Real.log (n : ℝ) / (n : ℝ)) * (t : ℝ) by ring]

/-- Uniform exponent bound from Kunrui Yu's $p$-adic linear forms in logarithms: when
$|\alpha| > |\beta| \ge 1$ and $a, b \neq 0$, there exist $T_1, N_0 \in \mathbb{N}$ such that
whenever $t \ge T_1$, $n \ge 2$, and $a \alpha^t + b \beta^t = y^n$, one has $n \le N_0$. -/
private lemma exists_uniform_exp_bound {a b α β : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hβ : β ≠ 0) (hβα : β.natAbs < α.natAbs) :
    ∃ T₁ N₀ : ℕ, ∀ t n : ℕ, ∀ y : ℤ, T₁ ≤ t →
      a * α ^ t + b * β ^ t = y ^ n → n ≤ N₀ := by
  obtain ⟨p, hp, hp_val⟩ := exists_prime_one_le_padicValRat_div hβ hβα
  set T₀ : ℕ := β.natAbs * (b.natAbs + 2) + 1
  set C₀ : ℕ := a.natAbs + b.natAbs + α.natAbs
  set M₀ : ℝ := Real.log ((a.natAbs + b.natAbs : ℕ) : ℝ) + Real.log (p : ℝ) + 1
  set K₁ : ℝ := NumberField.yuPadicConst 3 1 1 1 p *
    NumberField.yuModifiedLogHeight 1 1 p (β : ℚ) *
    NumberField.yuModifiedLogHeight 1 1 p (b : ℚ)
  set K₂ : ℝ := max 1 (K₁ * (Real.log (α.natAbs : ℝ) + M₀))
  set V : ℝ := |(padicValRat p (b : ℚ) : ℝ)|
  set N₀ : ℕ := max 3 ⌈Real.exp (8 * K₂ * (C₀ : ℝ))⌉₊
  set T₁ : ℕ := max T₀ (⌈2 * V⌉₊ + 1)
  refine ⟨T₁, N₀, fun t n y ht heq ↦ ?_⟩
  by_contra! hn_gt
  have ht0 : T₀ ≤ t := (le_max_left _ _).trans ht
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn_gt.le
  obtain ⟨-, -, hn_lin⟩ := two_le_natAbs_and_exp_le_linear ha hβ hβα ht0 heq
  have hyu_cmp := sub_padicValRat_le_yu_rhs hp hp_val ha hb hβ hβα ht0 hn3 heq
  set L : ℝ := Real.log (n : ℝ)
  have hK2_ge1 : 1 ≤ K₂ := le_max_left _ _
  have hC0_ge1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ C₀)
  have hexp_lt : Real.exp (8 * K₂ * (C₀ : ℝ)) < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (le_max_right _ _).trans_lt hn_gt)
  have hLC : 8 * K₂ * (C₀ : ℝ) < L := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hL_pos : 0 < L := by nlinarith
  have hL_sq : L ^ 2 ≤ 2 * (n : ℝ) := sq_log_natCast_le_two_mul (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm1 : K₂ * (L / (n : ℝ)) * (t : ℝ) ≤ (1 / 4 : ℝ) * (t : ℝ) := by
    have h8K2 : 8 * K₂ ≤ L := by nlinarith
    have h4K2L : 4 * K₂ * L ≤ (n : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right h8K2 hL_pos.le]
    have hdiv1 : K₂ * (L / (n : ℝ)) ≤ 1 / 4 := by
      rw [show K₂ * (L / (n : ℝ)) = (K₂ * L) / (n : ℝ) by ring, div_le_iff₀ hn_pos]; linarith
    exact mul_le_mul_of_nonneg_right hdiv1 (Nat.cast_nonneg t)
  have hterm2 : K₂ * L ≤ (1 / 4 : ℝ) * (t : ℝ) := by
    have hn_linR : (n : ℝ) ≤ (C₀ : ℝ) * (t : ℝ) := by exact_mod_cast hn_lin
    have hmulL : 8 * K₂ * (C₀ : ℝ) * L ≤ 2 * ((C₀ : ℝ) * (t : ℝ)) := by
      calc 8 * K₂ * (C₀ : ℝ) * L ≤ L ^ 2 := by
            simpa [sq] using mul_le_mul_of_nonneg_right hLC.le hL_pos.le
        _ ≤ 2 * (n : ℝ) := hL_sq
        _ ≤ 2 * ((C₀ : ℝ) * (t : ℝ)) := by linarith
    have h4t : 4 * (K₂ * L) ≤ (t : ℝ) :=
      (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (C₀ : ℝ))).mp
        (by linarith : (2 * (C₀ : ℝ)) * (4 * (K₂ * L)) ≤ (2 * (C₀ : ℝ)) * (t : ℝ))
    linarith
  have ht_gt_2V : 2 * V < (t : ℝ) := by
    have h1 : (⌈2 * V⌉₊ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (le_max_right _ _).trans ht
    linarith [Nat.le_ceil (2 * V)]
  linarith

/-- Separability of $X^n - a' \in \mathbb{Q}[X]$ for $n \ge 2$ and $a' \neq 0$, yielding two
distinct algebraic-integer $n$-th roots $\theta_1 \neq \theta_2$ of $a'$ in the splitting field of
$X^n - a'$. -/
private lemma exists_distinct_roots_X_pow_sub_C {a' : ℤ} (ha' : a' ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    let P_Q : ℚ[X] := X ^ n - C (a' : ℚ)
    ∃ θ₁ θ₂ : 𝓞 P_Q.SplittingField,
      θ₁ ≠ θ₂ ∧ θ₁ ^ n = (a' : 𝓞 P_Q.SplittingField) ∧
        θ₂ ^ n = (a' : 𝓞 P_Q.SplittingField) := by
  intro P_Q
  let K := P_Q.SplittingField
  have ha'Q : (a' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha'
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsep : P_Q.Separable := by
    refine ⟨C (-((a' : ℚ)⁻¹)), C (((a' : ℚ) * (n : ℚ))⁻¹) * X, ?_⟩
    have hder : derivative P_Q = C (n : ℚ) * X ^ (n - 1) := by simp [P_Q, derivative_X_pow]
    have hXpow : X * X ^ (n - 1) = (X : ℚ[X]) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h1 : C (-((a' : ℚ)⁻¹)) * (X ^ n - C (a' : ℚ)) = -C ((a' : ℚ)⁻¹) * X ^ n + 1 := by
      rw [map_neg, neg_mul, mul_sub, ← C_mul, inv_mul_cancel₀ ha'Q, map_one]; ring
    have h2 : (C (((a' : ℚ) * (n : ℚ))⁻¹) * X) * (C (n : ℚ) * X ^ (n - 1)) =
        C ((a' : ℚ)⁻¹) * X ^ n := by
      have hc : ((a' : ℚ) * (n : ℚ))⁻¹ * (n : ℚ) = (a' : ℚ)⁻¹ := by field_simp [ha'Q, hnQ]
      calc (C (((a' : ℚ) * (n : ℚ))⁻¹) * X) * (C (n : ℚ) * X ^ (n - 1))
          = (C (((a' : ℚ) * (n : ℚ))⁻¹) * C (n : ℚ)) * (X * X ^ (n - 1)) := by ring
        _ = C ((a' : ℚ)⁻¹) * X ^ n := by rw [← C_mul, hc, hXpow]
    rw [hder]; change C (-((a' : ℚ)⁻¹)) * (X ^ n - C (a' : ℚ)) + _ = 1
    rw [h1, h2]; ring
  have hcard : Fintype.card (P_Q.rootSet K) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits P_Q),
      Polynomial.natDegree_X_pow_sub_C]
  obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, hr_ne⟩ :=
    Fintype.exists_pair_of_one_lt_card (by rw [hcard]; omega)
  have hr_pow (r : K) (hr : r ∈ P_Q.rootSet K) : r ^ n = (a' : K) := by
    have hroot := (Polynomial.mem_rootSet.mp hr).2
    simpa [P_Q, sub_eq_zero] using hroot
  let P_Z : ℤ[X] := X ^ n - C a'
  have hmonic : P_Z.Monic := Polynomial.monic_X_pow_sub_C a' (by omega)
  have hroot_Z (r : K) (hr : r ∈ P_Q.rootSet K) : eval₂ (algebraMap ℤ K) r P_Z = 0 := by
    dsimp only [P_Z]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_intCast, hr_pow r hr, sub_self]
  let θ₁ : 𝓞 K := ⟨r₁, ⟨P_Z, hmonic, hroot_Z r₁ hr₁⟩⟩
  let θ₂ : 𝓞 K := ⟨r₂, ⟨P_Z, hmonic, hroot_Z r₂ hr₂⟩⟩
  refine ⟨θ₁, θ₂, fun heq ↦ hr_ne (Subtype.ext (congrArg (fun z : 𝓞 K ↦ (z : K)) heq)), ?_, ?_⟩
  · apply RingOfIntegers.ext; push_cast; exact hr_pow r₁ hr₁
  · apply RingOfIntegers.ext; push_cast; exact hr_pow r₂ hr₂

/-- Two-term unit equation finiteness wrapper for finitely generated subgroups $\Gamma \le K^\times$
over a characteristic-zero field. -/
private lemma finite_two_term_unit_eq {K : Type*} [Field K] [CharZero K]
    {Γ : Subgroup Kˣ} (hΓ : Γ.FG) {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    {XY : Kˣ × Kˣ | XY.1 ∈ Γ ∧ XY.2 ∈ Γ ∧ c₁ * (XY.1 : K) + c₂ * (XY.2 : K) = 1}.Finite := by
  have hcoeff : ∀ i : Fin 2, (![c₁, c₂] : Fin 2 → K) i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hfin := TauCeti.hasFiniteNondegenerateSolutions_of_fg hΓ 2 ![c₁, c₂] hcoeff
  refine (hfin.image fun x : Fin 2 → Γ ↦ ((x 0 : Kˣ), (x 1 : Kˣ))).subset ?_
  rintro ⟨X, Y⟩ ⟨hX, hY, hXY⟩
  refine ⟨![⟨X, hX⟩, ⟨Y, hY⟩], ?_, rfl⟩
  change TauCeti.IsNondegenerateSolution ![c₁, c₂] _
  rw [TauCeti.isNondegenerateSolution_fin_two_iff]
  simpa [mul_ne_zero hc₁ X.ne_zero, mul_ne_zero hc₂ Y.ne_zero] using hXY

/-- Finiteness of rational ratios $y / \alpha^q$ among solutions to
$y^n - a' (\alpha^q)^n = b' \beta^{n q}$ via two-term number-field $S$-unit equations. -/
private lemma finite_ratios_of_pow_sub_mul_pow {a' b' α β : ℤ}
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    {ρ : ℚ | ∃ q : ℕ, ∃ y : ℤ, ρ = (y : ℚ) / (α : ℚ) ^ q ∧
      y ^ n - a' * (α ^ q) ^ n = b' * β ^ (n * q)}.Finite := by
  classical
  let P_Q : ℚ[X] := X ^ n - C (a' : ℚ)
  let K := P_Q.SplittingField
  obtain ⟨θ₁, θ₂, hθ_ne, hθ₁_pow, hθ₂_pow⟩ := exists_distinct_roots_X_pow_sub_C ha' hn
  have hθ_sub_ne : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hθ_ne
  set z₀ : 𝓞 K := (b' : 𝓞 K) * (β : 𝓞 K) * (α : 𝓞 K) * (θ₁ - θ₂)
  have hz₀ : z₀ ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hb') (Int.cast_ne_zero.mpr hβ))
      (Int.cast_ne_zero.mpr hα)) hθ_sub_ne
  have hPfin := Ideal.finite_factors (R := 𝓞 K) (I := Ideal.span {z₀})
    (by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  set P : Finset (HeightOneSpectrum (𝓞 K)) := hPfin.toFinset
  have hz₀_not_mem (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ P) : z₀ ∉ v.asIdeal := fun hm ↦
    hv (hPfin.mem_toFinset.mpr (by rwa [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]))
  obtain ⟨M, Γ, hΓ, -, hMΓ⟩ :=
    TauCeti.NumberField.exists_finset_subgroup_forall_eq_mul P (one_ne_zero : (1 : 𝓞 K) ≠ 0)
  have hval_one_le {w : 𝓞 K} (hw : ∀ v ∉ P, w ∉ v.asIdeal) (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ P) : v.intValuation (1 : 𝓞 K) ≤ v.intValuation w := by
    simp [HeightOneSpectrum.intValuation_eq_one_iff.mpr (hw v hv)]
  let Mnz : Finset (𝓞 K) := M.erase 0
  let Triples : Set ((𝓞 K) × (𝓞 K) × (𝓞 K)) := (Mnz ×ˢ (Mnz ×ˢ Mnz) : Finset _)
  let SolSet (μ : (𝓞 K) × (𝓞 K) × (𝓞 K)) : Set K :=
    if hμ : μ.1 ≠ 0 ∧ μ.2.1 ≠ 0 ∧ μ.2.2 ≠ 0 then
      (fun XY : Kˣ × Kˣ ↦ ((μ.1 : K) / (μ.2.2 : K)) * (XY.1 : K)) ''
        {XY : Kˣ × Kˣ | XY.1 ∈ Γ ∧ XY.2 ∈ Γ ∧
          ((μ.1 : K) / (μ.2.2 : K)) * (XY.1 : K) +
            ((μ.2.1 : K) / (μ.2.2 : K)) * (XY.2 : K) = 1}
    else ∅
  have hSol_fin (μ : (𝓞 K) × (𝓞 K) × (𝓞 K)) : (SolSet μ).Finite := by
    dsimp only [SolSet]; split_ifs with hμ
    · exact (finite_two_term_unit_eq hΓ
        (div_ne_zero (by simpa using hμ.1) (by simpa using hμ.2.2))
        (div_ne_zero (by simpa using hμ.2.1) (by simpa using hμ.2.2))).image _
    · exact Set.finite_empty
  let U : Set K := ⋃ μ ∈ Triples, SolSet μ
  have hU_fin : U.Finite := (Finset.finite_toSet _).biUnion fun μ _ ↦ hSol_fin μ
  let R_K : Set K := (fun u : K ↦ ((θ₁ : K) - (θ₂ : K)) * u + (θ₂ : K)) '' U
  have hRK_fin : R_K.Finite := hU_fin.image _
  have hRQ_fin : ((algebraMap ℚ K) ⁻¹' R_K).Finite :=
    hRK_fin.preimage (RingHom.injective (algebraMap ℚ K)).injOn
  refine hRQ_fin.subset ?_
  rintro ρ ⟨q, y, rfl, hy_sub⟩
  have hy_sub_O : (y : 𝓞 K) ^ n - (a' : 𝓞 K) * ((α : 𝓞 K) ^ q) ^ n =
      (b' : 𝓞 K) * (β : 𝓞 K) ^ (n * q) := by exact_mod_cast hy_sub
  set w₁ : 𝓞 K := (y : 𝓞 K) - θ₂ * (α : 𝓞 K) ^ q
  set w₂ : 𝓞 K := θ₁ * (α : 𝓞 K) ^ q - (y : 𝓞 K)
  set w₃ : 𝓞 K := (θ₁ - θ₂) * (α : 𝓞 K) ^ q
  have hrhs_ne : (b' : 𝓞 K) * (β : 𝓞 K) ^ (n * q) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hb') (pow_ne_zero _ (Int.cast_ne_zero.mpr hβ))
  have hw₁_dvd : w₁ ∣ (b' : 𝓞 K) * (β : 𝓞 K) ^ (n * q) := by
    have hd := sub_dvd_pow_sub_pow (y : 𝓞 K) (θ₂ * (α : 𝓞 K) ^ q) n
    rwa [mul_pow, hθ₂_pow, hy_sub_O] at hd
  have hw₂_dvd : w₂ ∣ (b' : 𝓞 K) * (β : 𝓞 K) ^ (n * q) := by
    have hd := sub_dvd_pow_sub_pow (y : 𝓞 K) (θ₁ * (α : 𝓞 K) ^ q) n
    rw [mul_pow, hθ₁_pow, hy_sub_O] at hd; simpa [w₂] using hd.neg_left
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hrhs_ne (zero_dvd_iff.mp (h0 ▸ hw₁_dvd))
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ hrhs_ne (zero_dvd_iff.mp (h0 ▸ hw₂_dvd))
  have hw₃_ne : w₃ ≠ 0 := mul_ne_zero hθ_sub_ne (pow_ne_zero q (Int.cast_ne_zero.mpr hα))
  have hrhs_not_mem (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ P) :
      (b' : 𝓞 K) * (β : 𝓞 K) ^ (n * q) ∉ v.asIdeal := by
    intro hm; rcases v.isPrime.mem_or_mem hm with hbm | hβm
    · exact hz₀_not_mem v hv (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hbm)))
    · exact hz₀_not_mem v hv (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (v.isPrime.mem_of_pow_mem _ hβm))))
  have hw₃_not_mem (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ P) : w₃ ∉ v.asIdeal := by
    intro hm; rcases v.isPrime.mem_or_mem hm with hθm | hαm
    · exact hz₀_not_mem v hv (Ideal.mul_mem_left _ _ hθm)
    · exact hz₀_not_mem v hv (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_left _ _ (v.isPrime.mem_of_pow_mem _ hαm)))
  obtain ⟨μ₁, hμ₁M, g₁, hg₁, hw₁_eq⟩ :=
    hMΓ w₁ hw₁_ne (hval_one_le fun v hv hm ↦ hrhs_not_mem v hv (Ideal.mem_of_dvd _ hw₁_dvd hm))
  obtain ⟨μ₂, hμ₂M, g₂, hg₂, hw₂_eq⟩ :=
    hMΓ w₂ hw₂_ne (hval_one_le fun v hv hm ↦ hrhs_not_mem v hv (Ideal.mem_of_dvd _ hw₂_dvd hm))
  obtain ⟨μ₃, hμ₃M, g₃, hg₃, hw₃_eq⟩ := hMΓ w₃ hw₃_ne (hval_one_le hw₃_not_mem)
  have hμ_ne {w μ : 𝓞 K} {g : Kˣ} (hw : w ≠ 0) (heq : (w : K) = μ * (g : K)) : μ ≠ 0 := by
    rintro rfl
    exact hw (RingOfIntegers.ext (by simpa using heq))
  have hμ₁_ne := hμ_ne hw₁_ne hw₁_eq
  have hμ₂_ne := hμ_ne hw₂_ne hw₂_eq
  have hμ₃_ne := hμ_ne hw₃_ne hw₃_eq
  have hw_sum : (w₁ : K) + (w₂ : K) = (w₃ : K) := by
    exact_mod_cast (by dsimp only [w₁, w₂, w₃]; ring : w₁ + w₂ = w₃)
  have hμ₃K_ne : (μ₃ : K) ≠ 0 := by simpa using hμ₃_ne
  have hg₃K_ne : (g₃ : K) ≠ 0 := g₃.ne_zero
  have hunit_eq : ((μ₁ : K) / (μ₃ : K)) * ((g₁ / g₃ : Kˣ) : K) +
      ((μ₂ : K) / (μ₃ : K)) * ((g₂ / g₃ : Kˣ) : K) = 1 := by
    simp only [Units.val_div_eq_div_val]
    have hsum' : (μ₁ : K) * (g₁ : K) + (μ₂ : K) * (g₂ : K) = (μ₃ : K) * (g₃ : K) := by
      rw [← hw₁_eq, ← hw₂_eq, ← hw₃_eq, hw_sum]
    calc ((μ₁ : K) / (μ₃ : K)) * ((g₁ : K) / (g₃ : K)) +
          ((μ₂ : K) / (μ₃ : K)) * ((g₂ : K) / (g₃ : K))
        = ((μ₁ : K) * (g₁ : K) + (μ₂ : K) * (g₂ : K)) / ((μ₃ : K) * (g₃ : K)) := by
          field_simp [hμ₃K_ne, hg₃K_ne]
      _ = 1 := by rw [hsum', div_self (mul_ne_zero hμ₃K_ne hg₃K_ne)]
  have hu_mem : (w₁ : K) / (w₃ : K) ∈ U := by
    refine Set.mem_biUnion (x := (μ₁, (μ₂, μ₃)))
      (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hμ₁_ne, hμ₁M⟩,
        Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hμ₂_ne, hμ₂M⟩,
          Finset.mem_erase.mpr ⟨hμ₃_ne, hμ₃M⟩⟩⟩) ?_
    dsimp only [SolSet]; rw [dite_eq_left ⟨hμ₁_ne, hμ₂_ne, hμ₃_ne⟩]
    refine ⟨(g₁ / g₃, g₂ / g₃), ⟨div_mem hg₁ hg₃, div_mem hg₂ hg₃, hunit_eq⟩, ?_⟩
    simp only [Units.val_div_eq_div_val]; rw [hw₁_eq, hw₃_eq]; field_simp [hμ₃K_ne, hg₃K_ne]
  change algebraMap ℚ K ((y : ℚ) / (α : ℚ) ^ q) ∈ R_K
  refine ⟨(w₁ : K) / (w₃ : K), hu_mem, ?_⟩
  have hαK_ne : (α : K) ^ q ≠ 0 := pow_ne_zero q (Int.cast_ne_zero.mpr hα)
  have hθK_ne : (θ₁ : K) - (θ₂ : K) ≠ 0 := sub_ne_zero.mpr fun h ↦ hθ_ne (RingOfIntegers.ext h)
  have hw₁_val : (w₁ : K) = (y : K) - (θ₂ : K) * (α : K) ^ q := by dsimp only [w₁]; push_cast; rfl
  have hw₃_val : (w₃ : K) = ((θ₁ : K) - (θ₂ : K)) * (α : K) ^ q := by
    dsimp only [w₃]; push_cast; rfl
  have hmap_Q : algebraMap ℚ K ((y : ℚ) / (α : ℚ) ^ q) = (y : K) / (α : K) ^ q := by simp
  rw [hmap_Q, hw₁_val, hw₃_val]
  dsimp only
  field_simp [hαK_ne, hθK_ne]; ring

/-- Fixed-exponent, fixed-residue quotient finiteness: for fixed $n \ge 2$ and $r$, only finitely
many $q \in \mathbb{N}$ admit $y \in \mathbb{Z}$ with
$a \alpha^{n q + r} + b \beta^{n q + r} = y^n$. -/
private lemma finite_quotients_for_fixed_exp_rem {a b α β : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hβα : β.natAbs < α.natAbs)
    {n r : ℕ} (hn : 2 ≤ n) :
    {q : ℕ | ∃ y : ℤ, a * α ^ (n * q + r) + b * β ^ (n * q + r) = y ^ n}.Finite := by
  classical
  set a' : ℤ := a * α ^ r
  set b' : ℤ := b * β ^ r
  have ha' : a' ≠ 0 := mul_ne_zero ha (pow_ne_zero r hα)
  have hb' : b' ≠ 0 := mul_ne_zero hb (pow_ne_zero r hβ)
  have hR_fin := finite_ratios_of_pow_sub_mul_pow ha' hb' hα hβ hn
  set Qset := {q : ℕ | ∃ y : ℤ, a * α ^ (n * q + r) + b * β ^ (n * q + r) = y ^ n}
  let f : ℕ → ℚ := fun q ↦ if hq : q ∈ Qset then (hq.choose : ℚ) / (α : ℚ) ^ q else 0
  have hf_maps : f '' Qset ⊆ {ρ : ℚ | ∃ q : ℕ, ∃ y : ℤ, ρ = (y : ℚ) / (α : ℚ) ^ q ∧
      y ^ n - a' * (α ^ q) ^ n = b' * β ^ (n * q)} := by
    rintro _ ⟨q, hq, rfl⟩
    simp only [f, hq, ↓reduceDIte]
    refine ⟨q, hq.choose, rfl, ?_⟩
    have hy_eq := hq.choose_spec
    have ha_sp : a * α ^ (n * q + r) = a' * (α ^ q) ^ n := by
      dsimp only [a']; rw [pow_add, Nat.mul_comm, pow_mul]; ring
    have hb_sp : b * β ^ (n * q + r) = b' * β ^ (n * q) := by dsimp only [b']; rw [pow_add]; ring
    linarith
  have hnat_cancel {q₁ q₂ : ℕ} (hlt : q₁ < q₂)
      (hnat : α.natAbs ^ (n * q₁) * β.natAbs ^ (n * q₂) =
        α.natAbs ^ (n * q₂) * β.natAbs ^ (n * q₁)) : False := by
    set d : ℕ := q₂ - q₁
    have hd : 0 < n * d := Nat.mul_pos (by omega) (by omega)
    rw [show q₂ = q₁ + d from (Nat.add_sub_cancel' hlt.le).symm, Nat.mul_add, pow_add,
      pow_add] at hnat
    have hpos : 0 < α.natAbs ^ (n * q₁) * β.natAbs ^ (n * q₁) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Int.natAbs_pos.mpr hβ))
    have heq_d : β.natAbs ^ (n * d) = α.natAbs ^ (n * d) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc (α.natAbs ^ (n * q₁) * β.natAbs ^ (n * q₁)) * β.natAbs ^ (n * d)
          = α.natAbs ^ (n * q₁) * (β.natAbs ^ (n * q₁) * β.natAbs ^ (n * d)) := by ring
        _ = (α.natAbs ^ (n * q₁) * α.natAbs ^ (n * d)) * β.natAbs ^ (n * q₁) := hnat
        _ = (α.natAbs ^ (n * q₁) * β.natAbs ^ (n * q₁)) * α.natAbs ^ (n * d) := by ring
    exact (Nat.pow_lt_pow_left hβα hd.ne').ne heq_d
  have hf_inj : Set.InjOn f Qset := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    simp only [f, hq₁, hq₂, ↓reduceDIte] at hfeq
    have hαQ_ne : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα
    have hβQ_ne : (β : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hβ
    have heq_ρ (ρ₀ : ℚ) (q : ℕ) (hq : q ∈ Qset) (hρ : (hq.choose : ℚ) / (α : ℚ) ^ q = ρ₀) :
        (ρ₀ ^ n - (a' : ℚ)) * (((α : ℚ) / β) ^ n) ^ q = (b' : ℚ) := by
      have hy_eq : (hq.choose : ℚ) = ρ₀ * (α : ℚ) ^ q :=
        (div_eq_iff (pow_ne_zero q hαQ_ne)).mp hρ
      have hspec : (a : ℚ) * (α : ℚ) ^ (n * q + r) + (b : ℚ) * (β : ℚ) ^ (n * q + r) =
          (hq.choose : ℚ) ^ n := by exact_mod_cast hq.choose_spec
      have ha_sp : (a : ℚ) * (α : ℚ) ^ (n * q + r) = (a' : ℚ) * ((α : ℚ) ^ n) ^ q := by
        dsimp only [a']; push_cast; rw [pow_add, pow_mul]; ring
      have hb_sp : (b : ℚ) * (β : ℚ) ^ (n * q + r) = (b' : ℚ) * ((β : ℚ) ^ n) ^ q := by
        dsimp only [b']; push_cast; rw [pow_add, pow_mul]; ring
      rw [hy_eq, mul_pow, ← pow_mul, mul_comm q n, pow_mul, ha_sp, hb_sp] at hspec
      have hsub : (ρ₀ ^ n - (a' : ℚ)) * ((α : ℚ) ^ n) ^ q = (b' : ℚ) * ((β : ℚ) ^ n) ^ q := by
        linarith
      calc (ρ₀ ^ n - (a' : ℚ)) * (((α : ℚ) / β) ^ n) ^ q
          = ((ρ₀ ^ n - (a' : ℚ)) * ((α : ℚ) ^ n) ^ q) / ((β : ℚ) ^ n) ^ q := by
            rw [div_pow, div_pow, mul_div_assoc]
        _ = (b' : ℚ) := by
            rw [hsub, mul_div_cancel_right₀ _ (pow_ne_zero q (pow_ne_zero n hβQ_ne))]
    set ρ : ℚ := (hq₁.choose : ℚ) / (α : ℚ) ^ q₁
    have h1 := heq_ρ ρ q₁ hq₁ rfl
    have h2 := heq_ρ ρ q₂ hq₂ hfeq.symm
    have hρa_ne : ρ ^ n - (a' : ℚ) ≠ 0 := fun h0 ↦
      (Int.cast_ne_zero.mpr hb') (by rw [← h1, h0, zero_mul])
    have hpow_eq : (((α : ℚ) / β) ^ n) ^ q₁ = (((α : ℚ) / β) ^ n) ^ q₂ :=
      mul_left_cancel₀ hρa_ne (h1.trans h2.symm)
    have hnat_eq : α.natAbs ^ (n * q₁) * β.natAbs ^ (n * q₂) =
        α.natAbs ^ (n * q₂) * β.natAbs ^ (n * q₁) := by
      have h3 : ((α : ℚ) ^ (n * q₁)) / ((β : ℚ) ^ (n * q₁)) =
          ((α : ℚ) ^ (n * q₂)) / ((β : ℚ) ^ (n * q₂)) := by simpa [div_pow, pow_mul] using hpow_eq
      have h4 : (α ^ (n * q₁) * β ^ (n * q₂) : ℤ) = α ^ (n * q₂) * β ^ (n * q₁) := by
        exact_mod_cast (div_eq_div_iff (pow_ne_zero _ hβQ_ne) (pow_ne_zero _ hβQ_ne)).mp h3
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnat_cancel hlt hnat_eq
    · exact hnat_cancel hgt hnat_eq.symm
  exact Set.Finite.of_finite_image (hR_fin.subset hf_maps) hf_inj

/-- Ordered-base case ($|\beta| < |\alpha|$) of Pethő–Shorey–Stewart. -/
private lemma finite_setOf_isPerfectPower_of_natAbs_lt {a b α β : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hβα : β.natAbs < α.natAbs) :
    {t : ℕ | IsPerfectPower (a * α ^ t + b * β ^ t)}.Finite := by
  obtain ⟨T₁, N₀, hbound⟩ := exists_uniform_exp_bound ha hb hβ hβα
  let Tail : Set ℕ := ⋃ n ∈ Set.Icc 2 N₀, ⋃ r ∈ Set.Iio n,
    (fun q : ℕ ↦ n * q + r) ''
      {q : ℕ | ∃ y : ℤ, a * α ^ (n * q + r) + b * β ^ (n * q + r) = y ^ n}
  have hTail_fin : Tail.Finite :=
    (Set.finite_Icc 2 N₀).biUnion fun n hn_mem ↦ (Set.finite_Iio n).biUnion fun r _ ↦
      (finite_quotients_for_fixed_exp_rem ha hb hα hβ hβα (r := r) hn_mem.1).image _
  refine ((Set.finite_Iio T₁).union hTail_fin).subset fun t ht ↦ ?_
  by_cases ht_lt : t < T₁
  · exact Or.inl ht_lt
  · right
    push Not at ht_lt
    rcases ht with ⟨y, n, hn2, hy_eq⟩
    have hn_le : n ≤ N₀ := hbound t n y ht_lt hy_eq.symm
    have hdiv_mod : n * (t / n) + t % n = t := Nat.div_add_mod t n
    have hr_lt : t % n < n := Nat.mod_lt t (by omega)
    exact Set.mem_biUnion ⟨hn2, hn_le⟩
      (Set.mem_biUnion hr_lt ⟨t / n, ⟨y, by rw [hdiv_mod, hy_eq]⟩, hdiv_mod⟩)

end PethoShoreyStewartHelpers

/-- **Pethő–Shorey–Stewart Theorem** (Pethő 1982; Shorey–Stewart 1983): for any nonzero integers
$a, b, \alpha, \beta \in \mathbb{Z}$ satisfying $\alpha \neq \beta$ and $\alpha \neq -\beta$, the
set of natural numbers $t \in \mathbb{N}$ such that $a \alpha^t + b \beta^t$ is an integer perfect
power is finite. -/
theorem finite_setOf_isPerfectPower_mul_pow_add_mul_pow {a b α β : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (hαnβ : α ≠ -β) :
    {t : ℕ | IsPerfectPower (a * α ^ t + b * β ^ t)}.Finite := by
  have habs_ne : α.natAbs ≠ β.natAbs := fun heq ↦
    (Int.natAbs_eq_natAbs_iff.mp heq).elim hαβ hαnβ
  rcases lt_or_gt_of_ne habs_ne with hlt | hgt
  · have hsymm : {t : ℕ | IsPerfectPower (a * α ^ t + b * β ^ t)} =
        {t : ℕ | IsPerfectPower (b * β ^ t + a * α ^ t)} := by ext t; simp [add_comm]
    rw [hsymm]
    exact finite_setOf_isPerfectPower_of_natAbs_lt hb ha hβ hα hlt
  · exact finite_setOf_isPerfectPower_of_natAbs_lt ha hb hα hβ hgt

/-- Natural-number threshold formulation of Pethő–Shorey–Stewart: for nonzero integers
$a, b, \alpha, \beta \in \mathbb{Z}$ with $\alpha \neq \pm \beta$, there exists $C \in \mathbb{N}$
such that $a \alpha^t + b \beta^t \notin \mathcal{P}_{\mathbb{Z}}$ for all $t > C$. -/
theorem exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow {a b α β : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (hαnβ : α ≠ -β) :
    ∃ C : ℕ, ∀ t : ℕ, C < t → ¬ IsPerfectPower (a * α ^ t + b * β ^ t) := by
  classical
  have hfin := finite_setOf_isPerfectPower_mul_pow_add_mul_pow ha hb hα hβ hαβ hαnβ
  exact ⟨hfin.toFinset.sup id, fun t ht hmem ↦
    ht.not_ge (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem))⟩

/-- Nonnegative integer threshold formulation of Pethő–Shorey–Stewart: for nonzero integers
$a, b, \alpha, \beta \in \mathbb{Z}$ with $\alpha \neq \pm \beta$, there exists an integer
$C \ge 0$ such that $a \alpha^t + b \beta^t \notin \mathcal{P}_{\mathbb{Z}}$ for every $t \in
\mathbb{N}$ with $(t : \mathbb{Z}) > C$. -/
theorem exists_int_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow {a b α β : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (hαnβ : α ≠ -β) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ t : ℕ, C < (t : ℤ) → ¬ IsPerfectPower (a * α ^ t + b * β ^ t) := by
  obtain ⟨C, hC⟩ := exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow ha hb hα hβ hαβ hαnβ
  exact ⟨(C : ℤ), Nat.cast_nonneg C, fun t ht ↦ hC t (Nat.cast_lt.mp ht)⟩

/-- Intended-domain witness: for $(a, b, \alpha, \beta) = (1, 1, 7, 2)$, the set of perfect-power
indices of $7^t + 2^t$ is both nonempty (hitting $7^1 + 2^1 = 9 = 3^2$ at $t = 1$) and finite. -/
theorem nonempty_and_finite_isPerfectPower_seven_pow_add_two_pow :
    {t : ℕ | IsPerfectPower ((1 : ℤ) * 7 ^ t + 1 * 2 ^ t)}.Nonempty ∧
      {t : ℕ | IsPerfectPower ((1 : ℤ) * 7 ^ t + 1 * 2 ^ t)}.Finite :=
  ⟨⟨1, 3, 2, le_rfl, by norm_num⟩,
    finite_setOf_isPerfectPower_mul_pow_add_mul_pow
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Int

/-! ### 2. Shifted Powers of Two Avoiding Rational Perfect Powers -/

namespace Rat

/-- For every nonzero rational $\gamma \in \mathbb{Q}^\times$, the set of exponents $t \in
\mathbb{N}$ for which $\gamma - 2^t \in \mathcal{P}_{\mathbb{Q}}$ is finite. -/
theorem finite_setOf_isPerfectPower_sub_two_pow {γ : ℚ} (hγ : γ ≠ 0) :
    {t : ℕ | IsPerfectPower (γ - (2 : ℚ) ^ t)}.Finite := by
  set u : ℤ := γ.num
  set v : ℤ := (γ.den : ℤ)
  have hu : u ≠ 0 := Rat.num_ne_zero.mpr hγ
  have hv_pos : 1 ≤ v := by have := γ.den_pos; omega
  have hcop_uv : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr γ.reduced
  have hfin := Int.finite_setOf_isPerfectPower_mul_pow_add_mul_pow
    hu (by omega : -v ≠ 0) (by decide : (1 : ℤ) ≠ 0) (by decide : (2 : ℤ) ≠ 0)
    (by decide) (by decide)
  refine hfin.subset fun t ht ↦ ?_
  have hcop_t : IsCoprime (u - v * (2 : ℤ) ^ t) v := by
    rcases hcop_uv with ⟨x, y, hxy⟩
    exact ⟨x, y + x * (2 : ℤ) ^ t, by linear_combination hxy⟩
  have hγ_eq : γ - (2 : ℚ) ^ t = ((u - v * (2 : ℤ) ^ t : ℤ) : ℚ) / v := by
    have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
    have hγ_div : γ = (u : ℚ) / v := by
      simpa [u, v, Int.cast_natCast] using (Rat.num_div_den γ).symm
    rw [hγ_div, div_sub' hvQ]; push_cast; ring
  rw [Set.mem_ofPred_eq, hγ_eq] at ht
  simpa [sub_eq_add_neg, neg_mul] using (Rat.isPerfectPower_num_and_den_of_div hv_pos hcop_t ht).1

/-- Natural-number threshold formulation: for every nonzero rational $\gamma \in \mathbb{Q}^\times$,
there exists $D \in \mathbb{N}$ such that $\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$ for all
$t > D$. -/
theorem exists_forall_gt_not_isPerfectPower_sub_two_pow {γ : ℚ} (hγ : γ ≠ 0) :
    ∃ D : ℕ, ∀ t : ℕ, D < t → ¬ IsPerfectPower (γ - (2 : ℚ) ^ t) := by
  classical
  have hfin := finite_setOf_isPerfectPower_sub_two_pow hγ
  exact ⟨hfin.toFinset.sup id, fun t ht hmem ↦
    ht.not_ge (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem))⟩

/-- Integer-exponent threshold formulation: for every nonzero rational
$\gamma \in \mathbb{Q}^\times$, there exists an integer $D \ge 0$ such that
$\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$ for every integer $t > D$. -/
theorem exists_int_forall_gt_not_isPerfectPower_sub_two_zpow {γ : ℚ} (hγ : γ ≠ 0) :
    ∃ D : ℤ, 0 ≤ D ∧ ∀ t : ℤ, D < t → ¬ IsPerfectPower (γ - (2 : ℚ) ^ t) := by
  obtain ⟨D, hD⟩ := exists_forall_gt_not_isPerfectPower_sub_two_pow hγ
  refine ⟨(D : ℤ), Nat.cast_nonneg D, fun t ht ↦ ?_⟩
  have ht_cast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  rw [← ht_cast, zpow_natCast]
  exact hD t.toNat (by omega)

/-- Non-integer rational intended-domain witness: for $\gamma = 9 / 4$, the set of $t \in
\mathbb{N}$ with $9 / 4 - 2^t \in \mathcal{P}_{\mathbb{Q}}$ is both nonempty (hitting
$9 / 4 - 2^1 = 1 / 4 = (1 / 2)^2$ at $t = 1$) and finite. -/
theorem nonempty_and_finite_isPerfectPower_nine_div_four_sub_two_pow :
    {t : ℕ | IsPerfectPower ((9 : ℚ) / 4 - (2 : ℚ) ^ t)}.Nonempty ∧
      {t : ℕ | IsPerfectPower ((9 : ℚ) / 4 - (2 : ℚ) ^ t)}.Finite :=
  ⟨⟨1, (1 : ℚ) / 2, 2, le_rfl, by norm_num⟩,
    finite_setOf_isPerfectPower_sub_two_pow (by norm_num)⟩

end Rat

/-! ### 3. Hypothesis Sharpness Counterexamples -/

namespace Int

/-- Sharpness of $a \neq 0$ in Pethő–Shorey–Stewart: for $(a, b, \alpha, \beta) = (0, 1, 2, 1)$
(where $b, \alpha, \beta \neq 0$ and $\alpha \neq \pm \beta$), $0 \cdot 2^t + 1 \cdot 1^t = 1^2$ is
a perfect power for all $t \in \mathbb{N}$. -/
theorem infinite_setOf_isPerfectPower_zero_mul_pow_add :
    {t : ℕ | IsPerfectPower ((0 : ℤ) * 2 ^ t + 1 * 1 ^ t)}.Infinite :=
  Set.infinite_of_injective_forall_mem Function.injective_id fun _ ↦ by simp

/-- Sharpness of $b \neq 0$ in Pethő–Shorey–Stewart: for $(a, b, \alpha, \beta) = (1, 0, 2, 1)$
(where $a, \alpha, \beta \neq 0$ and $\alpha \neq \pm \beta$), $1 \cdot 2^{2k} + 0 \cdot 1^{2k} =
(2^k)^2$ is a perfect power for infinitely many $t \in \mathbb{N}$. -/
theorem infinite_setOf_isPerfectPower_mul_pow_add_zero_mul_pow :
    {t : ℕ | IsPerfectPower ((1 : ℤ) * 2 ^ t + 0 * 1 ^ t)}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
    (fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega) fun k ↦
      ⟨(2 : ℤ) ^ k, 2, le_rfl, by simp [← pow_mul, Nat.mul_comm]⟩

/-- Sharpness of $\alpha \neq 0$ in Pethő–Shorey–Stewart: for $(a, b, \alpha, \beta) = (1, 1, 0, 1)$
(where $a, b, \beta \neq 0$ and $\alpha \neq \pm \beta$), $1 \cdot 0^t + 1 \cdot 1^t = 1^2$ is a
perfect power for every $t \ge 1$. -/
theorem infinite_setOf_isPerfectPower_mul_zero_pow_add :
    {t : ℕ | IsPerfectPower ((1 : ℤ) * 0 ^ t + 1 * 1 ^ t)}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
    (fun k₁ k₂ (h : k₁ + 1 = k₂ + 1) ↦ by omega) fun k ↦ by simp [zero_pow (Nat.succ_ne_zero k)]

/-- Sharpness of $\beta \neq 0$ in Pethő–Shorey–Stewart: for $(a, b, \alpha, \beta) = (1, 1, 1, 0)$
(where $a, b, \alpha \neq 0$ and $\alpha \neq \pm \beta$), $1 \cdot 1^t + 1 \cdot 0^t = 1^2$ is a
perfect power for every $t \ge 1$. -/
theorem infinite_setOf_isPerfectPower_add_mul_zero_pow :
    {t : ℕ | IsPerfectPower ((1 : ℤ) * 1 ^ t + 1 * 0 ^ t)}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
    (fun k₁ k₂ (h : k₁ + 1 = k₂ + 1) ↦ by omega) fun k ↦ by simp [zero_pow (Nat.succ_ne_zero k)]

/-- Sharpness of $\alpha \neq \beta$ in Pethő–Shorey–Stewart: for
$(a, b, \alpha, \beta) = (3, 1, 2, 2)$ (where $a, b, \alpha, \beta \neq 0$ and
$\alpha \neq -\beta$), $3 \cdot 2^{2k} + 1 \cdot 2^{2k} = (2^{k+1})^2$ is a perfect power for
infinitely many $t \in \mathbb{N}$. -/
theorem infinite_setOf_isPerfectPower_same_base_witness :
    {t : ℕ | IsPerfectPower ((3 : ℤ) * 2 ^ t + 1 * 2 ^ t)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
    (fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega) fun k ↦ ⟨(2 : ℤ) ^ (k + 1), 2, le_rfl, ?_⟩
  calc ((2 : ℤ) ^ (k + 1)) ^ 2 = (2 : ℤ) ^ ((k + 1) * 2) := (pow_mul _ _ _).symm
    _ = (2 : ℤ) ^ (2 * k + 2) := by ring_nf
    _ = (3 : ℤ) * 2 ^ (2 * k) + 1 * 2 ^ (2 * k) := by rw [pow_add]; ring

/-- Sharpness of $\alpha \neq -\beta$ in Pethő–Shorey–Stewart: for
$(a, b, \alpha, \beta) = (3, 1, 2, -2)$ (where $a, b, \alpha, \beta \neq 0$ and
$\alpha \neq \beta$), $3 \cdot 2^{2k} + 1 \cdot (-2)^{2k} = (2^{k+1})^2$ is a perfect power for
infinitely many $t \in \mathbb{N}$. -/
theorem infinite_setOf_isPerfectPower_neg_base_witness :
    {t : ℕ | IsPerfectPower ((3 : ℤ) * 2 ^ t + 1 * (-2) ^ t)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
    (fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega) fun k ↦ ⟨(2 : ℤ) ^ (k + 1), 2, le_rfl, ?_⟩
  have hneg : ((-2 : ℤ) ^ (2 * k)) = (2 : ℤ) ^ (2 * k) := by
    rw [pow_mul, show (-2 : ℤ) ^ 2 = 2 ^ 2 by norm_num, ← pow_mul]
  calc ((2 : ℤ) ^ (k + 1)) ^ 2 = (2 : ℤ) ^ ((k + 1) * 2) := (pow_mul _ _ _).symm
    _ = (2 : ℤ) ^ (2 * k + 2) := by ring_nf
    _ = (3 : ℤ) * 2 ^ (2 * k) + 1 * 2 ^ (2 * k) := by rw [pow_add]; ring
    _ = (3 : ℤ) * 2 ^ (2 * k) + 1 * (-2) ^ (2 * k) := by rw [hneg]

end Int

namespace Rat

/-- Sharpness of $\gamma \neq 0$ in `Rat.finite_setOf_isPerfectPower_sub_two_pow`: at $\gamma = 0$,
$0 - 2^{3k} = (-2^k)^3 \in \mathcal{P}_{\mathbb{Q}}$ for every $k \in \mathbb{N}$, so the set of
perfect-power exponents is infinite. -/
theorem infinite_setOf_isPerfectPower_zero_sub_two_pow :
    {t : ℕ | IsPerfectPower ((0 : ℚ) - (2 : ℚ) ^ t)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 3 * k)
    (fun k₁ k₂ (h : 3 * k₁ = 3 * k₂) ↦ by omega) fun k ↦ ⟨-((2 : ℚ) ^ k), 3, by decide, ?_⟩
  rw [Odd.neg_pow (by decide : Odd 3), ← pow_mul, Nat.mul_comm, zero_sub]

end Rat
