module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import PaperLib.NumberTheory.Sieve.GallagherMeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Fixed-Modulus Hybrid Mean-Value Theorems for Dirichlet Polynomials

This module establishes fixed-modulus continuous and discrete $L^2$ hybrid mean-value theorems for
Dirichlet polynomials twisted by all complex Dirichlet characters $\chi \bmod q$, built on
character orthogonality (`Mathlib.NumberTheory.DirichletCharacter.Orthogonality`), Gallagher's
continuous $L^2$ mean-value theorem (`PaperLib.NumberTheory.Sieve.GallagherMeanValue`), and
Gallagher's 1D Sobolev inequality (`PaperLib.NumberTheory.Sieve.ContinuousLargeSieve`).

## Main declarations

- `DirichletCharacter.sum_dirichletCharacter_norm_sum_sq_eq`: exact character-orthogonality
  Parseval $L^2$ identity expressing $\sum_{\chi \bmod q} \|\sum_{n \in S} b_n \chi(n)\|^2$ via
  reduced residue classes modulo $q$.
- `DirichletCharacter.sum_integral_norm_dirichletPoly_sq_le`,
  `DirichletCharacter.sum_integral_norm_dirichletPoly_shift_sq_le`: continuous fixed-modulus
  hybrid mean-value bounds on vertical segments $[-T, T]$ with explicit constant $\pi^2$, both on
  the imaginary axis and on shifted vertical lines $\sigma + i t$.
- `DirichletCharacter.exists_sum_dirichletCharacter_discrete_real_le`: discrete $1$-separated
  fixed-modulus hybrid mean-value theorem on vertical segments $[-T, T]$ via Gallagher's 1D
  Sobolev inequality.
- `DirichletCharacter.exists_sum_dirichletCharacter_discrete_hybrid_le`: discrete $1$-separated
  fixed-modulus hybrid mean-value theorem on dyadic intervals $(N, 2N]$ allowing varying real
  parts $\rho.\mathrm{re} \in [\sigma, \sigma + 1]$, via exponential Taylor expansion and
  infinite Cauchy–Schwarz.
- `DirichletCharacter.exists_sum_integral_norm_mollifier_sq_le`: critical-line mean-square bound
  for truncated Möbius mollifiers $\sum_{1 \le m \le X} \mu(m) \chi(m) m^{-1/2 - i t}$.
- `DirichletCharacter.sum_integral_norm_divisor_dirichletPoly_sq_le`,
  `DirichletCharacter.exists_sum_integral_norm_divisor_dirichletPoly_sq_le`: mean-square bounds
  for divisor-weighted Dirichlet polynomials on vertical lines $\sigma + i t$.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory intervalIntegral

namespace DirichletCharacter

/-! ### Character orthogonality $L^2$ identity -/

private lemma norm_dirichletChar_eq_one_of_isUnit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod q)ˣ) ?_ Fintype.card_ne_zero
  rw [← map_pow, ← hx.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
    map_one]

private lemma norm_dirichletChar_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ZMod q) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · exact (norm_dirichletChar_eq_one_of_isUnit χ hx).le
  · rw [MulChar.map_nonunit χ hx, norm_zero]; exact zero_le_one

private lemma star_dirichletChar_eq_inv_of_isUnit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) : star (χ x) = χ x⁻¹ := by
  have hnorm : ‖χ x‖ = 1 := norm_dirichletChar_eq_one_of_isUnit χ hx
  have hne : χ x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (χ x) * χ x = 1 := by rw [Complex.star_def, Complex.conj_mul', hnorm]; norm_num
  have h2 : χ x⁻¹ * χ x = 1 := by rw [← map_mul, ZMod.inv_mul_of_unit x hx, map_one]
  exact h1.trans h2.symm

private lemma sum_mul_char_eq_sum_units {q : ℕ} [NeZero q] (S : Finset ℕ) (b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    ∑ n ∈ S, b n * χ n =
      ∑ a : (ZMod q)ˣ, χ a * ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = (a : ZMod q)), b n := by
  classical
  let f : (ZMod q)ˣ → Finset ℕ := fun a ↦ S.filter (fun n : ℕ ↦ (n : ZMod q) = (a : ZMod q))
  have hfilter : ∑ n ∈ S, b n * χ n =
      ∑ n ∈ S.filter (fun n : ℕ ↦ IsUnit (n : ZMod q)), b n * χ n := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by
      split_ifs with hu <;> [rfl; rw [MulChar.map_nonunit χ hu, mul_zero]]
  have hbi : S.filter (fun n : ℕ ↦ IsUnit (n : ZMod q)) = Finset.univ.biUnion f := by
    ext n; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨hn, hu⟩ ↦ ⟨hu.unit, hn, (IsUnit.unit_spec hu).symm⟩,
      fun ⟨a, hn, hna⟩ ↦ ⟨hn, hna ▸ a.isUnit⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod q)ˣ) f := fun a₁ _ a₂ _ hne ↦
    Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne <|
      Units.ext ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  rw [hfilter, hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2, mul_comm]

/-- **Character orthogonality $L^2$ identity**: for any modulus $q \ge 1$, finite set
$S \subseteq \mathbb{N}$, and coefficients $b : \mathbb{N} \to \mathbb{C}$,
$\sum_{\chi \bmod q} \|\sum_{n \in S} b_n \chi(n)\|^2 = \varphi(q)
\sum_{a \in (\mathbb{Z}/q\mathbb{Z})^\times} \|\sum_{n \in S,\, n \equiv a \pmod q} b_n\|^2$. -/
theorem sum_dirichletCharacter_norm_sum_sq_eq {q : ℕ} [NeZero q] (S : Finset ℕ) (b : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, b n * χ n‖ ^ 2 =
      (Nat.totient q : ℝ) *
        ∑ a : (ZMod q)ˣ,
          ‖∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = (a : ZMod q)), b n‖ ^ 2 := by
  classical
  let w : (ZMod q)ˣ → ℂ := fun a ↦
    ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = (a : ZMod q)), b n
  have hC : (∑ χ : DirichletCharacter ℂ q, ((‖∑ n ∈ S, b n * χ n‖ ^ 2 : ℝ) : ℂ)) =
      (Nat.totient q : ℂ) * ∑ a : (ZMod q)ˣ, ((‖w a‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ χ : DirichletCharacter ℂ q,
        ((‖∑ n ∈ S, b n * χ n‖ ^ 2 : ℝ) : ℂ) =
          ∑ a : (ZMod q)ˣ, ∑ a' : (ZMod q)ˣ,
            (w a * star (w a')) * (χ (a' : ZMod q)⁻¹ * χ (a : ZMod q)) := fun χ ↦ by
      rw [sum_mul_char_eq_sum_units S b χ, Complex.ofReal_pow, ← Complex.mul_conj',
        ← Complex.star_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ ↦ by
        rw [star_mul, star_dirichletChar_eq_inv_of_isUnit χ a'.isUnit]; ring
    simp_rw [hexp]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    trans ∑ a' : (ZMod q)ˣ,
        (w a * star (w a')) * (if (a' : ZMod q) = (a : ZMod q) then (Nat.totient q : ℂ) else 0)
    · exact Finset.sum_congr rfl fun a' _ ↦ by
        rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ a'.isUnit (a : ZMod q)]
    · rw [Finset.sum_eq_single a]
      · simp [Complex.mul_conj', mul_comm]
      · intro a' _ hne; simp [show (a' : ZMod q) ≠ (a : ZMod q) from fun h ↦ hne (Units.ext h)]
      · intro hnot; exact absurd (Finset.mem_univ a) hnot
  exact_mod_cast hC

/-! ### Continuous fixed-modulus hybrid mean-value theorem -/

private lemma card_filter_residue_window_le {q M : ℕ} [NeZero q] {T x : ℝ} {S : Finset ℕ}
    (hT : 0 < T) (hS : S ⊆ Finset.Icc 1 M) (r : (ZMod q)ˣ) :
    (((S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q))).filter
        (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T))).card : ℝ) ≤
      1 + (M : ℝ) / ((q : ℝ) * T) := by
  set W := (S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q))).filter
    (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  by_cases hne : W.Nonempty
  · set m₀ := W.min' hne
    set m₁ := W.max' hne
    have hm₀ : m₀ ∈ W := W.min'_mem hne
    have hm₁ : m₁ ∈ W := W.max'_mem hne
    have hm₀_mod : (m₀ : ZMod q) = (r : ZMod q) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).2
    have hm₀_gt : x < (m₀ : ℝ) := (Finset.mem_filter.mp hm₀).2.1
    have hm₁_le_exp : (m₁ : ℝ) ≤ x * Real.exp (1 / T) := (Finset.mem_filter.mp hm₁).2.2
    have hm₁_le_M : m₁ ≤ M :=
      (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1)).2
    have hdvd : ∀ n ∈ W, q ∣ (n - m₀) := fun n hn ↦ by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (W.min'_le n hn),
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2, hm₀_mod, sub_self]
    have hcard_nat : W.card ≤ (m₁ - m₀) / q + 1 := by
      have hle := Finset.card_le_card_of_injOn (fun n ↦ (n - m₀) / q)
        (t := Finset.range ((m₁ - m₀) / q + 1))
        (fun n hn ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (W.le_max' n hn) m₀))))
        (fun n₁ hn₁ n₂ hn₂ heq ↦ by
          dsimp only at heq
          have hsub : n₁ - m₀ = n₂ - m₀ := by
            rw [← Nat.mul_div_cancel' (hdvd n₁ hn₁), ← Nat.mul_div_cancel' (hdvd n₂ hn₂), heq]
          have := W.min'_le n₁ hn₁; have := W.min'_le n₂ hn₂; omega)
      simpa only [Finset.card_range] using hle
    have hdiv_real : (((m₁ - m₀) / q : ℕ) : ℝ) ≤ ((m₁ : ℝ) - (m₀ : ℝ)) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos, ← Nat.cast_sub (W.min'_le m₁ hm₁)]
      exact_mod_cast Nat.div_mul_le_self (m₁ - m₀) q
    have hm₀_lb : (m₁ : ℝ) * Real.exp (-(1 / T)) < (m₀ : ℝ) := by
      calc (m₁ : ℝ) * Real.exp (-(1 / T))
          ≤ (x * Real.exp (1 / T)) * Real.exp (-(1 / T)) :=
            mul_le_mul_of_nonneg_right hm₁_le_exp (Real.exp_pos _).le
        _ = x := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ < (m₀ : ℝ) := hm₀_gt
    have hdiff_le : (m₁ : ℝ) - (m₀ : ℝ) ≤ (M : ℝ) / T := by
      have hexp_bound : 1 - Real.exp (-(1 / T)) ≤ 1 / T := by
        linarith [Real.add_one_le_exp (-(1 / T))]
      calc (m₁ : ℝ) - (m₀ : ℝ) ≤ (m₁ : ℝ) * (1 - Real.exp (-(1 / T))) := by linarith
        _ ≤ (m₁ : ℝ) * (1 / T) := mul_le_mul_of_nonneg_left hexp_bound (Nat.cast_nonneg m₁)
        _ ≤ (M : ℝ) * (1 / T) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm₁_le_M) (by positivity)
        _ = (M : ℝ) / T := by ring
    have hcard_real : (W.card : ℝ) ≤ (((m₁ - m₀) / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
    have hquot : ((m₁ : ℝ) - (m₀ : ℝ)) / (q : ℝ) ≤ (M : ℝ) / ((q : ℝ) * T) := by
      rw [div_le_iff₀ hq_pos]
      calc (m₁ : ℝ) - (m₀ : ℝ) ≤ (M : ℝ) / T := hdiff_le
        _ = (M : ℝ) / ((q : ℝ) * T) * (q : ℝ) := by field_simp [hq_pos.ne', hT.ne']
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma integrableOn_indicator_Ico_div {c : ℝ} {n : ℕ} (hn : 1 ≤ n) {T : ℝ} :
    IntegrableOn
      (Set.indicator (Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ)) (fun u ↦ c / u))
      (Set.Ioi (0 : ℝ)) volume := by
  set a₀ : ℝ := (n : ℝ) * Real.exp (-(1 / T))
  have ha₀_pos : 0 < a₀ := mul_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _)
  have hcont : ContinuousOn (fun u : ℝ ↦ c / u) (Set.Icc a₀ (n : ℝ)) :=
    continuousOn_const.div continuousOn_id fun u hu ↦ (lt_of_lt_of_le ha₀_pos hu.1).ne'
  exact ((hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator
    measurableSet_Ico).integrableOn

private lemma integral_indicator_Ico_div_eq {c : ℝ} {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) :
    ∫ x in Set.Ioi (0 : ℝ),
        Set.indicator (Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ)) (fun u ↦ c / u) x =
      c * (1 / T) := by
  set a₀ : ℝ := (n : ℝ) * Real.exp (-(1 / T))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha₀_pos : 0 < a₀ := mul_pos hn_pos (Real.exp_pos _)
  have hT_inv : 0 < 1 / T := one_div_pos.mpr hT
  have ha₀_le : a₀ ≤ (n : ℝ) := by
    have hexp_le : Real.exp (-(1 / T)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc a₀ = (n : ℝ) * Real.exp (-(1 / T)) := rfl
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le hn_pos.le
      _ = (n : ℝ) := mul_one _
  have hsub : Set.Ico a₀ (n : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ lt_of_lt_of_le ha₀_pos hu.1
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₀_le]
  have hdiv_eq : (fun u : ℝ ↦ c / u) = fun u ↦ c * u⁻¹ := funext fun u ↦ div_eq_mul_inv c u
  rw [hdiv_eq, intervalIntegral.integral_const_mul, integral_inv_of_pos ha₀_pos hn_pos]
  congr 1
  have hdiv : (n : ℝ) / a₀ = Real.exp (1 / T) := by
    dsimp [a₀]
    rw [Real.exp_neg, div_mul_eq_div_div, div_self hn_pos.ne', one_div, inv_inv]
  rw [hdiv, Real.log_exp]

private lemma sum_dirichletPoly_eq_largeSieve {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    (c : ℕ → ℂ) (t : ℝ) :
    ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) = LargeSieve.dirichletPoly S c t := by
  rw [LargeSieve.dirichletPoly_eq_sum_cpow hS]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2; ring

private lemma sum_integral_norm_dirichletPoly_sq_eq_units {q : ℕ} [NeZero q] {T : ℝ}
    {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 =
      (Nat.totient q : ℝ) *
        ∑ r : (ZMod q)ˣ,
          ∫ t in (-T)..T,
            ‖∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q)),
              a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
  have hint_char : ∀ χ : DirichletCharacter ℂ q,
      IntervalIntegrable
        (fun t : ℝ ↦ ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
        volume (-T) T := fun χ ↦ by
    have heq : (fun t : ℝ ↦ ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) =
        fun t ↦ ‖LargeSieve.dirichletPoly S (fun n ↦ a n * χ n) t‖ ^ 2 :=
      funext fun t ↦ by rw [← sum_dirichletPoly_eq_largeSieve hS]
    rw [heq]
    exact ((continuous_pow 2).comp
      (LargeSieve.continuous_dirichletPoly S _).norm).intervalIntegrable (-T) T
  have hint_res : ∀ r : (ZMod q)ˣ,
      IntervalIntegrable
        (fun t : ℝ ↦
          ‖∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q)),
            a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
        volume (-T) T := fun r ↦ by
    set Sr : Finset ℕ := S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q))
    have hSr : ∀ n ∈ Sr, 1 ≤ n := fun n hn ↦ hS n (Finset.mem_filter.mp hn).1
    have heq : (fun t : ℝ ↦ ‖∑ n ∈ Sr, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) =
        fun t ↦ ‖LargeSieve.dirichletPoly Sr a t‖ ^ 2 :=
      funext fun t ↦ by rw [← sum_dirichletPoly_eq_largeSieve hSr]
    rw [heq]
    exact ((continuous_pow 2).comp
      (LargeSieve.continuous_dirichletPoly Sr a).norm).intervalIntegrable (-T) T
  rw [← intervalIntegral.integral_finsetSum (fun χ _ ↦ hint_char χ),
    ← intervalIntegral.integral_finsetSum (fun r _ ↦ hint_res r),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hpoint := sum_dirichletCharacter_norm_sum_sq_eq (q := q) S
    (fun n ↦ a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
  refine (Finset.sum_congr rfl fun χ _ ↦ ?_).trans hpoint
  congr 2; refine Finset.sum_congr rfl fun n _ ↦ by ring

private lemma integral_norm_residue_dirichletPoly_sq_le {q M : ℕ} [NeZero q] {T : ℝ}
    {S : Finset ℕ} (a : ℕ → ℂ) (hT : 0 < T) (hS : S ⊆ Finset.Icc 1 M) (r : (ZMod q)ˣ) :
    (∫ t in (-T)..T,
        ‖∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q)),
          a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.pi ^ 2 * (T + (M : ℝ) / (q : ℝ)) *
        ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q)), ‖a n‖ ^ 2 := by
  set Sr : Finset ℕ := S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q))
  have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (hS hn)).1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hSr_pos : ∀ n ∈ Sr, (0 : ℝ) < n := fun n hn ↦
    Nat.cast_pos.mpr (hS_pos n (Finset.mem_filter.mp hn).1)
  have hgal : (∫ t in (-T)..T, ‖∑ n ∈ Sr, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.pi ^ 2 * T ^ 2 *
        ∫ x in Set.Ioi (0 : ℝ),
          ‖∑ n ∈ Sr.filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)),
            a n‖ ^ 2 / x := by
    have h := LargeSieve.integral_norm_sum_cpow_sq_le Sr (ω := fun m : ℕ ↦ (m : ℝ))
      hSr_pos a hT
    have h_eq : (fun t : ℝ ↦ ‖∑ n ∈ Sr, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) =
        fun t : ℝ ↦ ‖∑ n ∈ Sr, a n * ((n : ℝ) : ℂ) ^ (-Complex.I * t)‖ ^ 2 :=
      funext fun t ↦ by
        congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Complex.ofReal_natCast]; congr 2; ring
    rwa [h_eq]
  set B : ℝ := 1 + (M : ℝ) / ((q : ℝ) * T)
  let rhsFn : ℝ → ℝ := fun x ↦
    B * ∑ n ∈ Sr,
      Set.indicator (Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ))
        (fun u ↦ ‖a n‖ ^ 2 / u) x
  have h_int_lhs : IntegrableOn
      (fun x : ℝ ↦
        ‖∑ n ∈ Sr.filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)),
          a n‖ ^ 2 / x)
      (Set.Ioi (0 : ℝ)) volume :=
    LargeSieve.integrableOn_norm_sum_cpow_window_sq_div Sr hSr_pos a T
  have h_int_rhs : IntegrableOn rhsFn (Set.Ioi (0 : ℝ)) volume :=
    (MeasureTheory.integrable_finsetSum Sr fun n hn ↦
      integrableOn_indicator_Ico_div (hS_pos n (Finset.mem_filter.mp hn).1)).const_mul B
  have h_pw : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖∑ n ∈ Sr.filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)),
        a n‖ ^ 2 / x ≤ rhsFn x := fun x hx ↦ by
    set W := Sr.filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T))
    have hcs : ‖∑ n ∈ W, a n‖ ^ 2 ≤ (W.card : ℝ) * ∑ n ∈ W, ‖a n‖ ^ 2 := by
      calc ‖∑ n ∈ W, a n‖ ^ 2
          ≤ (∑ n ∈ W, ‖a n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le W a) 2
        _ = (∑ n ∈ W, (1 : ℝ) * ‖a n‖) ^ 2 := by simp only [one_mul]
        _ ≤ (∑ _n ∈ W, (1 : ℝ) ^ 2) * ∑ n ∈ W, ‖a n‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq W _ _
        _ = (W.card : ℝ) * ∑ n ∈ W, ‖a n‖ ^ 2 := by simp
    have hcard : (W.card : ℝ) ≤ B := card_filter_residue_window_le hT hS r
    have hW_sum : (∑ n ∈ W, ‖a n‖ ^ 2) / x =
        ∑ n ∈ Sr, Set.indicator (Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ))
          (fun u ↦ ‖a n‖ ^ 2 / u) x := by
      rw [Finset.sum_div]; simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
      simp only [W, Finset.mem_filter, Set.mem_Ico, and_congr_right_iff]; intro _
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        calc (n : ℝ) * Real.exp (-(1 / T))
            ≤ (x * Real.exp (1 / T)) * Real.exp (-(1 / T)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = x := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        calc (n : ℝ) = ((n : ℝ) * Real.exp (-(1 / T))) * Real.exp (1 / T) := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ x * Real.exp (1 / T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc ‖∑ n ∈ W, a n‖ ^ 2 / x
        ≤ ((W.card : ℝ) * ∑ n ∈ W, ‖a n‖ ^ 2) / x := div_le_div_of_nonneg_right hcs hx.le
      _ ≤ (B * ∑ n ∈ W, ‖a n‖ ^ 2) / x :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hx.le
      _ = B * ((∑ n ∈ W, ‖a n‖ ^ 2) / x) := mul_div_assoc _ _ _
      _ = rhsFn x := by rw [hW_sum]
  have h_int_rhs_eval : ∫ x in Set.Ioi (0 : ℝ), rhsFn x = B * (1 / T) * ∑ n ∈ Sr, ‖a n‖ ^ 2 := by
    dsimp only [rhsFn]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Sr fun n hn ↦
        integrableOn_indicator_Ico_div (hS_pos n (Finset.mem_filter.mp hn).1)]
    have hsum_eq : (∑ n ∈ Sr, ∫ x in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ))
            (fun u ↦ ‖a n‖ ^ 2 / u) x) = ∑ n ∈ Sr, ‖a n‖ ^ 2 * (1 / T) :=
      Finset.sum_congr rfl fun n hn ↦
        integral_indicator_Ico_div_eq (c := ‖a n‖ ^ 2) (hS_pos n (Finset.mem_filter.mp hn).1) hT
    rw [hsum_eq, ← Finset.sum_mul]; ring
  have h_mono := MeasureTheory.setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Ioi h_pw
  rw [h_int_rhs_eval] at h_mono
  refine hgal.trans ((mul_le_mul_of_nonneg_left h_mono (by positivity)).trans_eq ?_)
  dsimp only [B]
  field_simp [hq_pos.ne', hT.ne']

/-- **Continuous fixed-modulus hybrid mean-value theorem**: for any modulus $q \ge 1$, $T > 0$,
$M \in \mathbb{N}$, $S \subseteq [1, M]$, and coefficients $a : \mathbb{N} \to \mathbb{C}$,
$\sum_{\chi \bmod q} \int_{-T}^T \|\sum_{n \in S} a_n \chi(n) n^{-i t}\|^2\,dt \le
\pi^2 (q T + M) \sum_{n \in S} \|a_n\|^2$. -/
theorem sum_integral_norm_dirichletPoly_sq_le {q : ℕ} [NeZero q] {T : ℝ} {M : ℕ}
    {S : Finset ℕ} (a : ℕ → ℂ) (hT : 0 < T) (hS : S ⊆ Finset.Icc 1 M) :
    ∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.pi ^ 2 * ((q : ℝ) * T + M) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (hS hn)).1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [sum_integral_norm_dirichletPoly_sq_eq_units hS_pos a]
  let Sres : (ZMod q)ˣ → Finset ℕ := fun r ↦ S.filter (fun n : ℕ ↦ (n : ZMod q) = (r : ZMod q))
  have hsum_res : ∑ r : (ZMod q)ˣ, ∑ n ∈ Sres r, ‖a n‖ ^ 2 ≤ ∑ n ∈ S, ‖a n‖ ^ 2 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod q)ˣ) Sres := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne ?_
      exact Units.ext ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨r, _, hnr⟩
    exact (Finset.mem_filter.mp hnr).1
  have htot : (Nat.totient q : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
  have hfac : (Nat.totient q : ℝ) * (Real.pi ^ 2 * (T + (M : ℝ) / (q : ℝ))) ≤
      Real.pi ^ 2 * ((q : ℝ) * T + M) := by
    calc (Nat.totient q : ℝ) * (Real.pi ^ 2 * (T + (M : ℝ) / (q : ℝ)))
        ≤ (q : ℝ) * (Real.pi ^ 2 * (T + (M : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right htot (by positivity)
      _ = Real.pi ^ 2 * ((q : ℝ) * T + M) := by field_simp [hq_pos.ne']
  have hsum_nn : 0 ≤ ∑ r : (ZMod q)ˣ, ∑ n ∈ Sres r, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (Nat.totient q : ℝ) *
        ∑ r : (ZMod q)ˣ,
          ∫ t in (-T)..T, ‖∑ n ∈ Sres r, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
      ≤ (Nat.totient q : ℝ) *
          ∑ r : (ZMod q)ˣ, (Real.pi ^ 2 * (T + (M : ℝ) / (q : ℝ)) * ∑ n ∈ Sres r, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ ↦ integral_norm_residue_dirichletPoly_sq_le a hT hS r)
          (Nat.cast_nonneg _)
    _ = ((Nat.totient q : ℝ) * (Real.pi ^ 2 * (T + (M : ℝ) / (q : ℝ)))) *
          ∑ r : (ZMod q)ˣ, ∑ n ∈ Sres r, ‖a n‖ ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ (Real.pi ^ 2 * ((q : ℝ) * T + M)) * ∑ n ∈ S, ‖a n‖ ^ 2 :=
        mul_le_mul hfac hsum_res hsum_nn (by positivity)

private lemma norm_cpow_neg_ofReal_sq {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    ‖(n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 = 1 / (n : ℝ) ^ (2 * σ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re, Complex.ofReal_re,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
    show -σ * ((2 : ℕ) : ℝ) = -(2 * σ) by push_cast; ring,
    Real.rpow_neg hn_pos.le, one_div]

private lemma cpow_neg_add_mul_I {n : ℕ} (hn : 1 ≤ n) (σ t : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.cpow_add _ _ hn_ne]
  congr 1; ring

/-- **Shifted continuous fixed-modulus hybrid mean-value theorem**: for any modulus $q \ge 1$,
$T > 0$, $M \in \mathbb{N}$, $S \subseteq [1, M]$, real shift $\sigma \in \mathbb{R}$, and
coefficients $a : \mathbb{N} \to \mathbb{C}$,
$\sum_{\chi \bmod q} \int_{-T}^T \|\sum_{n \in S} a_n \chi(n) n^{-(\sigma + i t)}\|^2\,dt \le
\pi^2 (q T + M) \sum_{n \in S} \|a_n\|^2 / n^{2\sigma}$. -/
theorem sum_integral_norm_dirichletPoly_shift_sq_le {q : ℕ} [NeZero q] {T : ℝ} {M : ℕ}
    {S : Finset ℕ} (a : ℕ → ℂ) (σ : ℝ) (hT : 0 < T) (hS : S ⊆ Finset.Icc 1 M) :
    ∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T,
          ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 ≤
      Real.pi ^ 2 * ((q : ℝ) * T + M) * ∑ n ∈ S, ‖a n‖ ^ 2 / (n : ℝ) ^ (2 * σ) := by
  have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (hS hn)).1
  have h := sum_integral_norm_dirichletPoly_sq_le (q := q)
    (fun n ↦ a n * (n : ℂ) ^ (-(σ : ℂ))) hT hS
  have hlhs : ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
      (∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) =
        ∑ n ∈ S, (a n * (n : ℂ) ^ (-(σ : ℂ))) * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) :=
    fun χ t ↦ Finset.sum_congr rfl fun n hn ↦ by
      rw [cpow_neg_add_mul_I (hS_pos n hn) σ t]; ring
  have hrhs : ∑ n ∈ S, ‖a n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 =
      ∑ n ∈ S, ‖a n‖ ^ 2 / (n : ℝ) ^ (2 * σ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [norm_mul, mul_pow, norm_cpow_neg_ofReal_sq (hS_pos n hn) σ, mul_one_div]
  simpa only [hlhs, hrhs] using h

/-! ### Discrete $1$-separated fixed-modulus hybrid mean-value theorems -/

/-- **Discrete $1$-separated fixed-modulus hybrid mean-value theorem (real frequencies)**: there
exists an absolute constant $C > 0$ such that for every modulus $q \ge 1$, $T \ge 1$, $M \ge 1$,
$S \subseteq [1, M]$, coefficients $a : \mathbb{N} \to \mathbb{C}$, and character-dependent
$1$-separated finite sets $R(\chi) \subseteq [-T, T]$,
$\sum_{\chi \bmod q} \sum_{t \in R(\chi)} \|\sum_{n \in S} a_n \chi(n) n^{-i t}\|^2 \le
C (\log M + 1)(q T + M) \sum_{n \in S} \|a_n\|^2$. -/
theorem exists_sum_dirichletCharacter_discrete_real_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {T : ℝ} {M : ℕ} {S : Finset ℕ}
      (a : ℕ → ℂ) (R : DirichletCharacter ℂ q → Finset ℝ),
      1 ≤ T → 1 ≤ M → S ⊆ Finset.Icc 1 M →
      (∀ χ, ∀ t ∈ R χ, |t| ≤ T) →
      (∀ χ, ∀ t₁ ∈ R χ, ∀ t₂ ∈ R χ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ R χ,
          ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
        C * (Real.log M + 1) * ((q : ℝ) * T + M) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  refine ⟨4 * Real.pi ^ 2, by positivity, ?_⟩
  intro q _ T M S a R hT hM hS hR_bd hR_sep
  have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (hS hn)).1
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  set lam : ℝ := Real.log M + 1
  have hlam_ge : 1 ≤ lam := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  have hT1_pos : 0 < T + 1 := by linarith
  have hsob : ∀ χ : DirichletCharacter ℂ q,
      ∑ t ∈ R χ, ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
        (1 + lam / 2) *
          (∫ t in (-(T + 1))..(T + 1),
            ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) +
        (1 / (2 * lam)) *
          (∫ t in (-(T + 1))..(T + 1),
            ‖∑ n ∈ S, LargeSieve.gallagherWindowCoeff 0 a n * χ n *
              (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) := fun χ ↦ by
    have h := LargeSieve.sum_dirichletPoly_norm_sq_sobolev_le (R χ) (fun t ↦ t)
      (δ := 1) (A := -(T + 1)) (B := T + 1) (lam := lam)
      zero_lt_one (by linarith) hlam_pos
      (fun t ht ↦ by have hb := abs_le.mp (hR_bd χ t ht); exact ⟨by linarith, by linarith⟩)
      (fun t₁ ht₁ t₂ ht₂ hne ↦ hR_sep χ t₁ ht₁ t₂ ht₂ hne)
      S (fun n ↦ a n * χ n) 0
    simp only [div_one, LargeSieve.char_gallagherWindowCoeff_eq] at h
    simpa only [← sum_dirichletPoly_eq_largeSieve hS_pos] using h
  have hsum_sob :
      ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ R χ,
          ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
        (1 + lam / 2) * (∑ χ : DirichletCharacter ℂ q, ∫ t in (-(T + 1))..(T + 1),
            ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) +
        (1 / (2 * lam)) * (∑ χ : DirichletCharacter ℂ q, ∫ t in (-(T + 1))..(T + 1),
            ‖∑ n ∈ S, LargeSieve.gallagherWindowCoeff 0 a n * χ n *
              (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun χ _ ↦ hsob χ
  have hI₁ := sum_integral_norm_dirichletPoly_sq_le (q := q) a hT1_pos hS
  have hI₂ := sum_integral_norm_dirichletPoly_sq_le (q := q)
    (LargeSieve.gallagherWindowCoeff 0 a) hT1_pos hS
  have hwin : ∑ n ∈ S, ‖LargeSieve.gallagherWindowCoeff 0 a n‖ ^ 2 ≤
      lam ^ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 := hS_pos n hn
    rw [LargeSieve.norm_gallagherWindowCoeff_sq 0 a hn1, sub_zero]
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    have hlog_le : Real.log n ≤ lam :=
      (Real.log_le_log (Nat.cast_pos.mpr hn1)
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (hS hn)).2)).trans (by linarith)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _)
  have hI₂' := hI₂.trans (mul_le_mul_of_nonneg_left hwin (by positivity))
  have hcomb :
      ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ R χ,
          ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
        (1 + lam) * (Real.pi ^ 2 * ((q : ℝ) * (T + 1) + M) * ∑ n ∈ S, ‖a n‖ ^ 2) := by
    calc _ ≤ (1 + lam / 2) * (Real.pi ^ 2 * ((q : ℝ) * (T + 1) + M) * ∑ n ∈ S, ‖a n‖ ^ 2) +
            (1 / (2 * lam)) *
              (Real.pi ^ 2 * ((q : ℝ) * (T + 1) + M) * (lam ^ 2 * ∑ n ∈ S, ‖a n‖ ^ 2)) :=
          hsum_sob.trans (add_le_add (mul_le_mul_of_nonneg_left hI₁ (by positivity))
            (mul_le_mul_of_nonneg_left hI₂' (by positivity)))
      _ = (1 + lam) * (Real.pi ^ 2 * ((q : ℝ) * (T + 1) + M) * ∑ n ∈ S, ‖a n‖ ^ 2) := by
          field_simp [hlam_pos.ne']; ring
  have hT_scale : (q : ℝ) * (T + 1) + M ≤ 2 * ((q : ℝ) * T + M) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) M]
  calc _ ≤ (1 + lam) * (Real.pi ^ 2 * ((q : ℝ) * (T + 1) + M) * ∑ n ∈ S, ‖a n‖ ^ 2) := hcomb
    _ ≤ (2 * lam) * (Real.pi ^ 2 * (2 * ((q : ℝ) * T + M)) * ∑ n ∈ S, ‖a n‖ ^ 2) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hT_scale (sq_nonneg _)
    _ = 4 * Real.pi ^ 2 * (Real.log M + 1) * ((q : ℝ) * T + M) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
        dsimp [lam]; ring

private lemma summable_inv_factorial : Summable (fun k : ℕ ↦ (1 : ℝ) / (k.factorial : ℝ)) := by
  simpa only [one_pow] using NormedSpace.expSeries_div_summable (1 : ℝ)

private lemma tsum_inv_factorial : (∑' k : ℕ, (1 : ℝ) / (k.factorial : ℝ)) = Real.exp 1 := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp only [one_pow]

private lemma norm_tsum_div_factorial_sq_le {c : ℕ → ℂ} {B : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ B) :
    ‖∑' k : ℕ, c k / (k.factorial : ℂ)‖ ^ 2 ≤
      Real.exp 1 * ∑' k : ℕ, ‖c k‖ ^ 2 / (k.factorial : ℝ) := by
  have hsumm_norm : Summable (fun k : ℕ ↦ ‖c k‖ / (k.factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by rw [mul_one_div]; exact div_le_div_of_nonneg_right (hc k) (Nat.cast_nonneg _))
      (summable_inv_factorial.mul_left B)
  have hsumm_norm_c : Summable (fun k : ℕ ↦ ‖c k / (k.factorial : ℂ)‖) := by
    convert hsumm_norm using 1; ext k; rw [norm_div, Complex.norm_natCast]
  have hsumm_sq : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2 / (k.factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc k) 2)
        (Nat.cast_nonneg _)) (summable_inv_factorial.mul_left (B ^ 2))
  have hnorm_le : ‖∑' k : ℕ, c k / (k.factorial : ℂ)‖ ^ 2 ≤
      (∑' k : ℕ, ‖c k‖ / (k.factorial : ℝ)) ^ 2 := by
    have h1 := norm_tsum_le_tsum_norm hsumm_norm_c
    simp_rw [norm_div, Complex.norm_natCast] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hnorm_le.trans (le_of_tendsto ((hsumm_norm.hasSum.tendsto_sum_nat).pow 2)
    (Filter.Eventually.of_forall fun K ↦ ?_))
  have hcs : (∑ k ∈ Finset.range K, ‖c k‖ / (k.factorial : ℝ)) ^ 2 ≤
      (∑ k ∈ Finset.range K, (1 : ℝ) / (k.factorial : ℝ)) *
        (∑ k ∈ Finset.range K, ‖c k‖ ^ 2 / (k.factorial : ℝ)) := by
    have hrew : (∑ k ∈ Finset.range K, ‖c k‖ / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range K,
          (1 / Real.sqrt (k.factorial : ℝ)) * (‖c k‖ / Real.sqrt (k.factorial : ℝ)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hrew]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) _ _).trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hcs.trans (mul_le_mul
    ((summable_inv_factorial.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)).trans_eq
      tsum_inv_factorial)
    (hsumm_sq.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity))
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.exp_pos 1).le)

private lemma cpow_neg_split_dyadic {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (σ : ℝ) (ρ : ℂ) :
    (n : ℂ) ^ (-ρ) =
      (((N : ℝ) ^ (-(ρ.re - σ)) : ℝ) : ℂ) *
        ((((n : ℝ) / (N : ℝ)) ^ (-(ρ.re - σ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set δ : ℝ := ρ.re - σ
  have hexp_eq : -ρ = -(σ : ℂ) + (-(δ : ℂ)) + (-(ρ.im : ℂ) * Complex.I) := by
    have hre : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
    conv_lhs => rw [hre]
    dsimp [δ]; push_cast; ring
  rw [hexp_eq, Complex.cpow_add _ _ hn_ne, Complex.cpow_add _ _ hn_ne]
  have hreal_cpow : (n : ℂ) ^ (-(δ : ℂ)) =
      (((N : ℝ) ^ (-δ) : ℝ) : ℂ) * ((((n : ℝ) / (N : ℝ)) ^ (-δ) : ℝ) : ℂ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.mul_rpow hN_pos.le (div_nonneg hn_pos.le hN_pos.le),
      mul_div_cancel₀ _ hN_pos.ne']
  rw [hreal_cpow]; ring

private lemma log_div_dyadic_mem_Icc {n N : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Ioc N (2 * N)) :
    0 ≤ Real.log ((n : ℝ) / N) ∧ Real.log ((n : ℝ) / N) ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
  have hge1 : (1 : ℝ) ≤ (n : ℝ) / N := (one_le_div hN_pos).mpr (Nat.cast_le.mpr h1.le)
  have hle2 : (n : ℝ) / N ≤ 2 := (div_le_iff₀ hN_pos).mpr (by exact_mod_cast h2)
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  exact ⟨Real.log_nonneg hge1, (Real.log_le_log (by positivity) hle2).trans hlog2⟩

private lemma norm_dyadic_taylor_poly_le {q N : ℕ} [NeZero q] (hN : 1 ≤ N)
    (b : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (k : ℕ) (t : ℝ) :
    ‖∑ n ∈ Finset.Ioc N (2 * N),
        (b n * ((Real.log ((n : ℝ) / N) ^ k : ℝ) : ℂ)) * χ n *
          (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
      ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
  have hlog := log_div_dyadic_mem_Icc hN hn
  have hcpow_norm : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    simp
  have hlog_pow : ‖((Real.log ((n : ℝ) / N) ^ k : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlog.1 k)]
    exact pow_le_one₀ hlog.1 hlog.2
  rw [norm_mul, norm_mul, norm_mul, hcpow_norm, mul_one]
  calc ‖b n‖ * ‖((Real.log ((n : ℝ) / N) ^ k : ℝ) : ℂ)‖ * ‖χ n‖
      ≤ ‖b n‖ * 1 * 1 := by gcongr; exact norm_dirichletChar_le_one χ n
    _ = ‖b n‖ := by ring

private lemma summable_dyadic_taylor_poly_sq_div {q N : ℕ} [NeZero q] (hN : 1 ≤ N)
    (b : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (fun k : ℕ ↦
      ‖∑ n ∈ Finset.Ioc N (2 * N),
          (b n * ((Real.log ((n : ℝ) / N) ^ k : ℝ) : ℂ)) * χ n *
            (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 / (k.factorial : ℝ)) := by
  set B : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_inv_factorial.mul_left (B ^ 2))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_dyadic_taylor_poly_le hN b χ k t) 2)
    (Nat.cast_nonneg _)

private lemma dyadic_point_norm_sq_le_tsum {q N : ℕ} [NeZero q] {σ : ℝ} (hN : 1 ≤ N)
    (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hre_lo : σ ≤ ρ.re)
    (hre_hi : ρ.re ≤ σ + 1) :
    let S : Finset ℕ := Finset.Ioc N (2 * N)
    let bk : ℕ → ℕ → ℂ := fun k n ↦
      a n * (n : ℂ) ^ (-(σ : ℂ)) * ((Real.log ((n : ℝ) / N) ^ k : ℝ) : ℂ)
    let D : ℕ → ℝ → ℂ := fun k t ↦
      ∑ n ∈ S, bk k n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
    ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
      Real.exp 1 * ∑' k : ℕ, ‖D k ρ.im‖ ^ 2 / (k.factorial : ℝ) := by
  intro S bk D
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega
  let b : ℕ → ℂ := fun n ↦ a n * (n : ℂ) ^ (-(σ : ℂ))
  set B : ℝ := ∑ n ∈ S, ‖b n‖
  set δ : ℝ := ρ.re - σ
  have hδ_nn : 0 ≤ δ := by linarith
  have hδ_le : δ ≤ 1 := by linarith
  have hN_pow_le : (N : ℝ) ^ (-δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN) (by linarith)
  have hterm_tsum : ∀ n ∈ S,
      a n * χ n * (n : ℂ) ^ (-ρ) =
        (((N : ℝ) ^ (-δ) : ℝ) : ℂ) *
          ∑' k : ℕ,
            (((-δ) ^ k : ℝ) : ℂ) *
              (bk k n * χ n * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)) / (k.factorial : ℂ) := by
    intro n hn
    have hratio_pos : 0 < (n : ℝ) / N := div_pos (Nat.cast_pos.mpr (hS_pos n hn)) hN_pos
    have hrpow_tsum : ((((n : ℝ) / N) ^ (-δ) : ℝ) : ℂ) =
        ∑' k : ℕ, (((-δ) ^ k : ℝ) : ℂ) * ((Real.log ((n : ℝ) / N) ^ k : ℝ) : ℂ) /
          (k.factorial : ℂ) := by
      rw [Real.rpow_def_of_pos hratio_pos, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ,
        NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun k ↦ ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← mul_pow, mul_comm (-δ)]
    have hsplit : a n * χ n * (n : ℂ) ^ (-ρ) =
        (((N : ℝ) ^ (-δ) : ℝ) : ℂ) *
          ((b n * χ n * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)) *
            ((((n : ℝ) / N) ^ (-δ) : ℝ) : ℂ)) := by
      rw [cpow_neg_split_dyadic (hS_pos n hn) hN σ ρ]
      change a n * χ n * ((((N : ℝ) ^ (-δ) : ℝ) : ℂ) *
        ((((n : ℝ) / N) ^ (-δ) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)) = _
      dsimp only [b]; ring
    rw [hsplit, hrpow_tsum, ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_; dsimp only [bk, b]; ring
  have hterm_summ : ∀ n ∈ S,
      Summable (fun k : ℕ ↦
        (((-δ) ^ k : ℝ) : ℂ) *
          (bk k n * χ n * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)) / (k.factorial : ℂ)) := by
    intro n _
    have h1 := NormedSpace.expSeries_div_summable (((-δ * Real.log ((n : ℝ) / N) : ℝ) : ℂ))
    refine (h1.mul_right (b n * χ n * (n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I))).congr fun k ↦ ?_
    dsimp only [bk, b]; rw [← Complex.ofReal_pow, mul_pow, Complex.ofReal_mul]; ring
  have hsum_eq : (∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-ρ)) =
      (((N : ℝ) ^ (-δ) : ℝ) : ℂ) *
        ∑' k : ℕ, (((-δ) ^ k : ℝ) : ℂ) * D k ρ.im / (k.factorial : ℂ) := by
    rw [Finset.sum_congr rfl hterm_tsum, ← Finset.mul_sum, ← Summable.tsum_finsetSum hterm_summ]
    congr 1; refine tsum_congr fun k ↦ ?_; dsimp only [D]; rw [Finset.mul_sum, Finset.sum_div]
  rw [hsum_eq, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  have hpre_le : ((N : ℝ) ^ (-δ)) ^ 2 ≤ 1 := by
    nlinarith [Real.rpow_nonneg hN_pos.le (-δ), hN_pow_le]
  have hc_bd : ∀ k : ℕ, ‖(((-δ) ^ k : ℝ) : ℂ) * D k ρ.im‖ ≤ B := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg hδ_nn]
    calc δ ^ k * ‖D k ρ.im‖ ≤ 1 * B :=
          mul_le_mul (pow_le_one₀ hδ_nn hδ_le) (norm_dyadic_taylor_poly_le hN b χ k ρ.im)
            (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have htsum_le : (∑' k : ℕ, ‖(((-δ) ^ k : ℝ) : ℂ) * D k ρ.im‖ ^ 2 / (k.factorial : ℝ)) ≤
      ∑' k : ℕ, ‖D k ρ.im‖ ^ 2 / (k.factorial : ℝ) := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ (summable_dyadic_taylor_poly_sq_div hN b χ ρ.im)
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg,
        abs_of_nonneg hδ_nn]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      calc (δ ^ k) ^ 2 * ‖D k ρ.im‖ ^ 2 ≤ 1 ^ 2 * ‖D k ρ.im‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (pow_nonneg hδ_nn k) (pow_le_one₀ hδ_nn hδ_le) 2) (sq_nonneg _)
        _ = ‖D k ρ.im‖ ^ 2 := by ring
    · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (summable_inv_factorial.mul_left (B ^ 2))
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc_bd k) 2) (Nat.cast_nonneg _)
  calc ((N : ℝ) ^ (-δ)) ^ 2 *
        ‖∑' k : ℕ, (((-δ) ^ k : ℝ) : ℂ) * D k ρ.im / (k.factorial : ℂ)‖ ^ 2
      ≤ 1 * (Real.exp 1 *
          ∑' k : ℕ, ‖(((-δ) ^ k : ℝ) : ℂ) * D k ρ.im‖ ^ 2 / (k.factorial : ℝ)) :=
        mul_le_mul hpre_le (norm_tsum_div_factorial_sq_le hc_bd) (sq_nonneg _) zero_le_one
    _ ≤ Real.exp 1 * ∑' k : ℕ, ‖D k ρ.im‖ ^ 2 / (k.factorial : ℝ) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos 1).le

/-- **Discrete $1$-separated fixed-modulus hybrid mean-value theorem (varying real parts)**: there
exists an absolute constant $C > 0$ such that for every modulus $q \ge 1$, $T \ge 1$,
$\sigma \in \mathbb{R}$, $N \ge 1$, coefficients $a : \mathbb{N} \to \mathbb{C}$, and
character-dependent finite sets $R(\chi) \subseteq [\sigma, \sigma + 1] \times [-T, T]$ whose
ordinates are pairwise $1$-separated,
$\sum_{\chi \bmod q} \sum_{\rho \in R(\chi)} \|\sum_{N < n \le 2N} a_n \chi(n) n^{-\rho}\|^2
\le C (\log(2N) + 1)(q T + N) \sum_{N < n \le 2N} \|a_n\|^2 / n^{2\sigma}$. -/
theorem exists_sum_dirichletCharacter_discrete_hybrid_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {T σ : ℝ} {N : ℕ}
      (a : ℕ → ℂ) (R : DirichletCharacter ℂ q → Finset ℂ),
      1 ≤ T → 1 ≤ N →
      (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re ≤ σ + 1 ∧ |ρ.im| ≤ T) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ,
          ‖∑ n ∈ Finset.Ioc N (2 * N), a n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
        C * (Real.log (2 * N) + 1) * ((q : ℝ) * T + N) *
          ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 / (n : ℝ) ^ (2 * σ) := by
  classical
  obtain ⟨C₀, hC₀_pos, hreal⟩ := exists_sum_dirichletCharacter_discrete_real_le
  refine ⟨2 * Real.exp 1 ^ 2 * C₀, by positivity, ?_⟩
  intro q _ T σ N a R hT hN hR_box hR_sep
  set S : Finset ℕ := Finset.Ioc N (2 * N)
  have hS_sub : S ⊆ Finset.Icc 1 (2 * N) := fun n hn ↦ by
    rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (hS_sub hn)).1
  let b : ℕ → ℂ := fun n ↦ a n * (n : ℂ) ^ (-(σ : ℂ))
  let bk : ℕ → ℕ → ℂ := fun k n ↦ b n * ((Real.log ((n : ℝ) / N) ^ k : ℝ) : ℂ)
  let D : ℕ → DirichletCharacter ℂ q → ℝ → ℂ := fun k χ t ↦
    ∑ n ∈ S, bk k n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hD_summ : ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
      Summable (fun k : ℕ ↦ ‖D k χ t‖ ^ 2 / (k.factorial : ℝ)) :=
    fun χ t ↦ summable_dyadic_taylor_poly_sq_div hN b χ t
  have hsum_step :
      ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ,
          ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
        Real.exp 1 * ∑' k : ℕ, (1 / (k.factorial : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ, ‖D k χ ρ.im‖ ^ 2 := by
    have h1 : ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ,
          ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
        Real.exp 1 * ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ,
          ∑' k : ℕ, ‖D k χ ρ.im‖ ^ 2 / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ρ hρ ↦
        dyadic_point_norm_sq_le_tsum hN a χ (hR_box χ ρ hρ).1 (hR_box χ ρ hρ).2.1
    refine h1.trans_eq ?_
    congr 1
    have hinner : ∀ χ : DirichletCharacter ℂ q,
        (∑ ρ ∈ R χ, ∑' k : ℕ, ‖D k χ ρ.im‖ ^ 2 / (k.factorial : ℝ)) =
          ∑' k : ℕ, ∑ ρ ∈ R χ, ‖D k χ ρ.im‖ ^ 2 / (k.factorial : ℝ) := fun χ ↦
      (Summable.tsum_finsetSum fun ρ _ ↦ hD_summ χ ρ.im).symm
    simp_rw [hinner]
    rw [← Summable.tsum_finsetSum (fun χ _ ↦ summable_sum fun ρ _ ↦ hD_summ χ ρ.im)]
    refine tsum_congr fun k ↦ ?_
    simp_rw [← Finset.sum_div, one_div_mul_eq_div]
  let Rim : DirichletCharacter ℂ q → Finset ℝ := fun χ ↦ (R χ).image Complex.im
  have hk_bound : ∀ k : ℕ,
      ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ, ‖D k χ ρ.im‖ ^ 2 ≤
        2 * C₀ * (Real.log (2 * N) + 1) * ((q : ℝ) * T + N) * ∑ n ∈ S, ‖b n‖ ^ 2 := fun k ↦ by
    have him : ∀ χ : DirichletCharacter ℂ q,
        ∑ ρ ∈ R χ, ‖D k χ ρ.im‖ ^ 2 = ∑ t ∈ Rim χ, ‖D k χ t‖ ^ 2 := fun χ ↦ by
      symm
      refine Finset.sum_image fun ρ₁ hρ₁ ρ₂ hρ₂ heq ↦ ?_
      by_contra hne
      have hsep := hR_sep χ ρ₁ hρ₁ ρ₂ hρ₂ hne
      rw [heq, sub_self, abs_zero] at hsep
      linarith
    simp_rw [him]
    have hstep := hreal (q := q) (T := T) (M := 2 * N) (S := S) (bk k) Rim
      hT (by omega) hS_sub
      (fun χ t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨ρ, hρ, rfl⟩
        exact (hR_box χ ρ hρ).2.2)
      (fun χ t₁ ht₁ t₂ ht₂ hne ↦ by
        rcases Finset.mem_image.mp ht₁ with ⟨ρ₁, hρ₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨ρ₂, hρ₂, rfl⟩
        exact hR_sep χ ρ₁ hρ₁ ρ₂ hρ₂ fun h ↦ hne (congrArg Complex.im h))
    have hbk_le : ∑ n ∈ S, ‖bk k n‖ ^ 2 ≤ ∑ n ∈ S, ‖b n‖ ^ 2 := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hlog := log_div_dyadic_mem_Icc hN hn
      dsimp only [bk]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlog.1 k)]
      have hpow : (Real.log ((n : ℝ) / N) ^ k) ^ 2 ≤ 1 := by
        nlinarith [pow_nonneg hlog.1 k, pow_le_one₀ (n := k) hlog.1 hlog.2]
      calc ‖b n‖ ^ 2 * (Real.log ((n : ℝ) / N) ^ k) ^ 2 ≤ ‖b n‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        _ = ‖b n‖ ^ 2 := mul_one _
    have hqTN : (q : ℝ) * T + ((2 * N : ℕ) : ℝ) ≤ 2 * ((q : ℝ) * T + N) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) N]
    have hlog_cast : Real.log ((2 * N : ℕ) : ℝ) = Real.log (2 * (N : ℝ)) := by push_cast; rfl
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hN]
      linarith [Real.log_nonneg this]
    calc ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ Rim χ, ‖D k χ t‖ ^ 2
        ≤ C₀ * (Real.log ((2 * N : ℕ) : ℝ) + 1) * ((q : ℝ) * T + ((2 * N : ℕ) : ℝ)) *
            ∑ n ∈ S, ‖bk k n‖ ^ 2 := hstep
      _ ≤ C₀ * (Real.log (2 * (N : ℝ)) + 1) * (2 * ((q : ℝ) * T + N)) * ∑ n ∈ S, ‖b n‖ ^ 2 := by
          rw [hlog_cast]
          refine mul_le_mul ?_ hbk_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hqTN (by positivity)
      _ = 2 * C₀ * (Real.log (2 * (N : ℝ)) + 1) * ((q : ℝ) * T + N) * ∑ n ∈ S, ‖b n‖ ^ 2 := by
          ring
  set RHS₀ : ℝ := 2 * C₀ * (Real.log (2 * (N : ℝ)) + 1) * ((q : ℝ) * T + N) *
    ∑ n ∈ S, ‖b n‖ ^ 2
  have hsumm_lhs : Summable (fun k : ℕ ↦
      (1 / (k.factorial : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ, ‖D k χ ρ.im‖ ^ 2) := by
    have h := summable_sum (s := Finset.univ) fun χ _ ↦
      summable_sum (s := R χ) fun ρ _ ↦ hD_summ χ ρ.im
    refine h.congr fun k ↦ ?_
    simp_rw [← Finset.sum_div, one_div_mul_eq_div]
  have htsum_bound :
      (∑' k : ℕ, (1 / (k.factorial : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ, ‖D k χ ρ.im‖ ^ 2) ≤
        Real.exp 1 * RHS₀ := by
    calc _ ≤ ∑' k : ℕ, (1 / (k.factorial : ℝ)) * RHS₀ :=
          Summable.tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left (hk_bound k) (by positivity))
            hsumm_lhs (summable_inv_factorial.mul_right RHS₀)
      _ = Real.exp 1 * RHS₀ := by rw [tsum_mul_right, tsum_inv_factorial]
  have hb_sq : ∑ n ∈ S, ‖b n‖ ^ 2 = ∑ n ∈ S, ‖a n‖ ^ 2 / (n : ℝ) ^ (2 * σ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      dsimp only [b]
      rw [norm_mul, mul_pow, norm_cpow_neg_ofReal_sq (hS_pos n hn) σ, mul_one_div]
  calc ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ,
        ‖∑ n ∈ S, a n * χ n * (n : ℂ) ^ (-ρ)‖ ^ 2
      ≤ Real.exp 1 * (Real.exp 1 * RHS₀) :=
        hsum_step.trans (mul_le_mul_of_nonneg_left htsum_bound (Real.exp_pos 1).le)
    _ = (2 * Real.exp 1 ^ 2 * C₀) * (Real.log (2 * (N : ℝ)) + 1) * ((q : ℝ) * T + N) *
          ∑ n ∈ S, ‖a n‖ ^ 2 / (n : ℝ) ^ (2 * σ) := by
        dsimp only [RHS₀]; rw [hb_sq]; ring

/-! ### Truncated Möbius mollifier and divisor Dirichlet polynomial bounds -/

private lemma sum_inv_Icc_eq_harmonic (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, ((m : ℝ)⁻¹) = (harmonic X : ℝ) := by
  rw [harmonic, Rat.cast_sum]
  refine Finset.sum_bij (fun m _ ↦ m - 1)
    (fun m hm ↦ Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
    (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩,
      Nat.add_sub_cancel i 1⟩)
    (fun m hm ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1]; push_cast; rfl)

/-- **Truncated Möbius mollifier critical-line mean-square bound**: there exists an absolute
constant $C > 0$ such that for all $q \ge 1$, $T \ge 1$, and $X \ge 1$,
$\sum_{\chi \bmod q} \int_{-T}^T \|\sum_{1 \le m \le X} \mu(m) \chi(m) m^{-(1/2 + i t)}\|^2\,dt
\le C (q T + X)(\log(2X) + 1)$. -/
theorem exists_sum_integral_norm_mollifier_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {T : ℝ} {X : ℕ},
      1 ≤ T → 1 ≤ X →
      ∑ χ : DirichletCharacter ℂ q,
          ∫ t in (-T)..T,
            ‖∑ m ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius m : ℂ) * χ m *
                (m : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 ≤
        C * ((q : ℝ) * T + X) * (Real.log (2 * X) + 1) := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro q _ T X hT hX
  have hshift := sum_integral_norm_dirichletPoly_shift_sq_le (q := q)
    (fun m ↦ (ArithmeticFunction.moebius m : ℂ)) (1 / 2 : ℝ) (by linarith)
    (Finset.Subset.refl (Finset.Icc 1 X))
  have hcast_half : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hcast_half] at hshift
  refine hshift.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hterm : ∀ m ∈ Finset.Icc 1 X,
      ‖(ArithmeticFunction.moebius m : ℂ)‖ ^ 2 / (m : ℝ) ^ (2 * (1 / 2 : ℝ)) ≤ (m : ℝ)⁻¹ := by
    intro m _
    rw [show 2 * (1 / 2 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one, ← one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    have habs : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    rw [Complex.norm_intCast]; nlinarith [abs_nonneg (ArithmeticFunction.moebius m : ℝ), habs]
  have hharm : ∑ m ∈ Finset.Icc 1 X, ((m : ℝ)⁻¹) ≤ Real.log (2 * (X : ℝ)) + 1 := by
    rw [sum_inv_Icc_eq_harmonic]
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    linarith [Real.log_le_log hX_pos (show (X : ℝ) ≤ 2 * (X : ℝ) by linarith),
      harmonic_le_one_add_log X]
  exact (Finset.sum_le_sum hterm).trans hharm

/-- **Divisor-weighted Dirichlet polynomial mean-square bound (explicit constant)**: for any
modulus $q \ge 1$, $T > 0$, $M \in \mathbb{N}$, $S \subseteq [1, M]$, and real shift
$\sigma \in \mathbb{R}$,
$\sum_{\chi \bmod q} \int_{-T}^T \|\sum_{n \in S} d(n) \chi(n) n^{-(\sigma + i t)}\|^2\,dt \le
\pi^2 (q T + M) \sum_{n \in S} d(n)^2 / n^{2\sigma}$. -/
theorem sum_integral_norm_divisor_dirichletPoly_sq_le {q : ℕ} [NeZero q] {T : ℝ} {M : ℕ}
    {S : Finset ℕ} (σ : ℝ) (hT : 0 < T) (hS : S ⊆ Finset.Icc 1 M) :
    ∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T,
          ‖∑ n ∈ S,
            ((n.divisors.card : ℝ) : ℂ) * χ n *
              (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 ≤
      Real.pi ^ 2 * ((q : ℝ) * T + M) *
        ∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
  simpa only [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)] using
    sum_integral_norm_dirichletPoly_shift_sq_le (q := q)
      (fun n ↦ ((n.divisors.card : ℝ) : ℂ)) σ hT hS

/-- **Divisor-weighted Dirichlet polynomial mean-square bound**: there exists an absolute constant
$C > 0$ such that for every modulus $q \ge 1$, $T > 0$, $\sigma \in \mathbb{R}$, $M \in \mathbb{N}$,
and $S \subseteq [1, M]$,
$\sum_{\chi \bmod q} \int_{-T}^T \|\sum_{n \in S} d(n) \chi(n) n^{-(\sigma + i t)}\|^2\,dt \le
C (q T + M) \sum_{n \in S} d(n)^2 / n^{2\sigma}$. -/
theorem exists_sum_integral_norm_divisor_dirichletPoly_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {T σ : ℝ} {M : ℕ} {S : Finset ℕ},
      0 < T → S ⊆ Finset.Icc 1 M →
      ∑ χ : DirichletCharacter ℂ q,
          ∫ t in (-T)..T,
            ‖∑ n ∈ S,
              ((n.divisors.card : ℝ) : ℂ) * χ n *
                (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 ≤
        C * ((q : ℝ) * T + M) *
          ∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) :=
  ⟨Real.pi ^ 2, by positivity, fun hT hS ↦
    sum_integral_norm_divisor_dirichletPoly_sq_le _ hT hS⟩

end DirichletCharacter
