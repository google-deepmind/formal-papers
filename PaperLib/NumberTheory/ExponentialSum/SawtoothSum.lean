module

public import PaperLib.NumberTheory.Analytic.VaalerApproximation
public import PaperLib.NumberTheory.ExponentialSum.ExponentPairOrder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Vaaler Sawtooth Exponential Sums and Graham--Kolesnik Exponent-Pair Bounds

This module combines Vaaler's trigonometric approximation of the first periodic Bernoulli
function $\tilde{B}_1(x) = \{x\} - 1/2$ (`Asymptotics.periodicBernoulli 1`) with finite-order
Graham--Kolesnik exponent pairs (`CircleMethod.IsGKExponentPair`) to establish:

- **Graham--Kolesnik sawtooth bound**
  (`CircleMethod.abs_sum_Ioc_periodicBernoulli_le_of_isGKExponentPair` and
  `CircleMethod.abs_sum_Ioc_fract_sub_half_le_of_isGKExponentPair`): for any exponent pair
  $(\kappa, \lambda)$ and any $s > 0$, any
  finite-order $s$-monomial phase $g$ on $[B, B + h]$ satisfies
  $$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} \tilde{B}_1(g(n))\right| \le
  C\bigl(A^{\kappa / (\kappa + 1)} B^{(\kappa + \lambda) / (\kappa + 1)} + A^{-1}\bigr).$$
- **Specialized power-phase sawtooth bound**
  (`CircleMethod.abs_sum_Ioc_periodicBernoulli_le_rpow_of_isGKExponentPair`): specialization
  to $s = r + 1$ ($r > 0$) and derivative scale $A = r y B^{-(r + 1)}$, yielding
  $$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} \tilde{B}_1(g(n))\right| \le
  C\left(y^{\kappa / (\kappa + 1)} B^{(\lambda - r\kappa) / (\kappa + 1)} +
  \frac{B^{r + 1}}{y}\right).$$
- **Exponent-pair convexity and ratio density**
  (`CircleMethod.IsGKExponentPair.convex`, `CircleMethod.ExponentPairRatioConjecture`,
  `CircleMethod.exists_isGKExponentPair_ratio_one`, `CircleMethod.exponentPairRatioConjecture`):
  closedness of finite-order Graham--Kolesnik exponent pairs under convex interpolation, the
  canonical ratio-density predicate $\lambda / \kappa \approx r$ ($r \ge 1$), its base-case
  witness at $r = 1$ via $(1/2, 1/2)$, and its unconditional proof via convex interpolation
  between $(0, 1)$ and $(1/2, 1/2)$.
- **Positive benchmark and sharpness counterexample**
  (`CircleMethod.exists_const_abs_sum_Ioc_periodicBernoulli_mul_neg_rpow_le`,
  `CircleMethod.exists_counterexample_const_periodicBernoulli_one`): concrete power-phase
  sawtooth bound for $x \mapsto y x^{-r}$ using $(1/2, 1/2)$, together with a constant-phase
  counterexample showing that `CircleMethod.HasMonomialSmoothScaleOrder` is essential whenever
  $\kappa > 0$.

## Main declarations

- `CircleMethod.abs_sum_Ioc_periodicBernoulli_le_of_isGKExponentPair`,
  `CircleMethod.abs_sum_Ioc_fract_sub_half_le_of_isGKExponentPair`
- `CircleMethod.abs_sum_Ioc_periodicBernoulli_le_rpow_of_isGKExponentPair`
- `CircleMethod.IsGKExponentPair.convex`, `CircleMethod.ExponentPairRatioConjecture`,
  `CircleMethod.exponentPairRatioConjecture_def`, `CircleMethod.exponentPairRatioConjecture_iff`,
  `CircleMethod.exists_isGKExponentPair_ratio_one`, `CircleMethod.exponentPairRatioConjecture`
- `CircleMethod.exists_const_abs_sum_Ioc_periodicBernoulli_mul_neg_rpow_le`,
  `CircleMethod.exists_counterexample_const_periodicBernoulli_one`

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace CircleMethod

/-! ### Auxiliary finite-sum estimates -/

section AuxSums

private lemma sum_Icc_erase_zero_eq {M : Type*} [AddCommMonoid M] (J : ℕ) (f : ℤ → M) :
    ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, f m =
      ∑ m ∈ Finset.Icc 1 J, (f (m : ℤ) + f (-(m : ℤ))) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsp : (Finset.Icc (-((J + 1 : ℕ) : ℤ)) (J + 1 : ℕ)).erase 0 =
        insert ((J + 1 : ℕ) : ℤ) (insert (-((J + 1 : ℕ) : ℤ))
          ((Finset.Icc (-(J : ℤ)) J).erase 0)) := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, hIcc,
      Finset.sum_insert (by simp)]
    abel

private lemma rpow_sub_one_le_diff_rpow_div {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (κ - 1) ≤ (((m + 1 : ℕ) : ℝ) ^ κ - (m : ℝ) ^ κ) / κ := by
  set a : ℝ := (m : ℝ)
  set b : ℝ := ((m + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr hm
  have hab : a < b := by
    dsimp [a, b]
    exact_mod_cast Nat.lt_succ_self m
  have hba : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ κ) (Set.Icc a b) := fun t ht ↦
    (Real.continuousAt_rpow_const t κ (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ κ) (Set.Ioo a b) := fun t ht ↦
    (Real.hasDerivAt_rpow_const (p := κ)
      (Or.inl (ha_pos.trans ht.1).ne')).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ κ) hab hcont hdiff
  have hξ_pos : 0 < ξ := ha_pos.trans hξ.1
  have hderiv : deriv (fun t : ℝ ↦ t ^ κ) ξ = κ * ξ ^ (κ - 1) :=
    (Real.hasDerivAt_rpow_const (p := κ) (Or.inl hξ_pos.ne')).deriv
  rw [hba, div_one, hderiv] at hslope
  have hpow : b ^ (κ - 1) ≤ ξ ^ (κ - 1) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
  have hmul : κ * b ^ (κ - 1) ≤ b ^ κ - a ^ κ := by
    rw [← hslope]
    exact mul_le_mul_of_nonneg_left hpow hκ0.le
  exact (le_div_iff₀ hκ0).mpr (by linarith)

private lemma sum_Icc_rpow_sub_one_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (J : ℕ) :
    ∑ m ∈ Finset.Icc 1 J, (m : ℝ) ^ (κ - 1) ≤ (J : ℝ) ^ κ / κ := by
  induction J with
  | zero => simp [Real.zero_rpow hκ0.ne']
  | succ J ih =>
    have hIcc : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : J + 1 ∉ Finset.Icc 1 J := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, zero_add,
        Nat.cast_one, Real.one_rpow, add_zero]
      exact (le_div_iff₀ hκ0).mpr (by linarith)
    · have hstep := rpow_sub_one_le_diff_rpow_div hκ0 hκ1 hJ
      rw [sub_div] at hstep
      linarith

private lemma sum_Icc_one_div_sq_le_two_sub_inv {J : ℕ} (hJ : 1 ≤ J) :
    ∑ m ∈ Finset.Icc 1 J, 1 / (m : ℝ) ^ 2 ≤ 2 - 1 / (J : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1k : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hIcc : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 + 1 ∉ Finset.Icc 1 (k + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : 1 / ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ) := by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast, div_sub_div _ _ hk_pos.ne' (by positivity), one_mul, mul_one,
        show ((k + 1 : ℕ) : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) = 1 by ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith [ih h1k]

private lemma sum_Icc_one_div_sq_le (J : ℕ) :
    ∑ m ∈ Finset.Icc 1 J, 1 / (m : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · have hpos : (0 : ℝ) ≤ 1 / (J : ℝ) := by positivity
    linarith [sum_Icc_one_div_sq_le_two_sub_inv hJ]

end AuxSums

/-! ### Repaired Graham--Kolesnik sawtooth exponential sum bounds -/

section SawtoothBounds

private lemma abs_sum_Ioc_periodicBernoulli_le_of_vaaler
    {κ lam s C_pair : ℝ} {P : ℕ} {ε : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC_pair : 0 < C_pair)
    {B h A : ℝ} (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    {g : ℝ → ℝ} (hg : HasMonomialSmoothScaleOrder P g B h s A ε)
    (hstd : ∀ (A' : ℝ) (g' : ℝ → ℝ), 0 < A' →
      HasMonomialSmoothScaleOrder P g' B h s A' ε →
        ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g' n)‖ ≤ C_pair * (A' ^ κ * B ^ lam + A'⁻¹))
    (J : ℕ) :
    |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)| ≤
      B / ((J : ℝ) + 1) + (2 * C_pair / κ) * (J : ℝ) ^ κ * A ^ κ * B ^ lam +
        4 * C_pair * A⁻¹ := by
  set I : Finset ℕ := Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊
  have hI_card : (I.card : ℝ) ≤ 2 * B := by
    rw [Nat.card_Ioc]
    linarith [Nat.floor_le (show 0 ≤ B + h by linarith),
      (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ⌊B + h⌋₊ ⌊B⌋₊)]
  have htri : |∑ n ∈ I, Asymptotics.periodicBernoulli 1 (g n)| ≤
      |∑ n ∈ I, vaalerSawtooth J (g n)| + ∑ n ∈ I, vaalerError J (g n) := by
    have hsplit : ∑ n ∈ I, Asymptotics.periodicBernoulli 1 (g n) =
        ∑ n ∈ I, vaalerSawtooth J (g n) -
          ∑ n ∈ I, (vaalerSawtooth J (g n) - Asymptotics.periodicBernoulli 1 (g n)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 := abs_sub (∑ n ∈ I, vaalerSawtooth J (g n))
      (∑ n ∈ I, (vaalerSawtooth J (g n) - Asymptotics.periodicBernoulli 1 (g n)))
    have h2 : |∑ n ∈ I, (vaalerSawtooth J (g n) - Asymptotics.periodicBernoulli 1 (g n))| ≤
        ∑ n ∈ I, vaalerError J (g n) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun n _ ↦ abs_vaalerSawtooth_sub_periodicBernoulli_le J (g n))
    linarith [hsplit ▸ h1]
  have hsaw_eq : ((∑ n ∈ I, vaalerSawtooth J (g n) : ℝ) : ℂ) =
      ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        vaalerCoeff J m * ∑ n ∈ I, stdExp ((m : ℝ) * g n) := by
    rw [Complex.ofReal_sum]
    simp_rw [vaalerSawtooth_eq_sum_stdExp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  have herr_eq : ((∑ n ∈ I, vaalerError J (g n) : ℝ) : ℂ) =
      vaalerErrorCoeff J 0 * ∑ n ∈ I, stdExp ((0 : ℝ) * g n) +
        ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
          vaalerErrorCoeff J m * ∑ n ∈ I, stdExp ((m : ℝ) * g n) := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Complex.ofReal_sum]
    simp_rw [vaalerError_eq_sum_stdExp]
    rw [Finset.sum_comm, ← Finset.add_sum_erase (Finset.Icc (-(J : ℤ)) J) _ h0_mem]
    congr 1
    · rw [Int.cast_zero, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
  have hsaw_norm : |∑ n ∈ I, vaalerSawtooth J (g n)| ≤
      ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        ‖vaalerCoeff J m‖ * ‖∑ n ∈ I, stdExp ((m : ℝ) * g n)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsaw_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul]
  have herr_nonneg : 0 ≤ ∑ n ∈ I, vaalerError J (g n) :=
    Finset.sum_nonneg fun n _ ↦ vaalerError_nonneg J (g n)
  have herr_norm : ∑ n ∈ I, vaalerError J (g n) ≤
      B / ((J : ℝ) + 1) + ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        ‖vaalerErrorCoeff J m‖ * ‖∑ n ∈ I, stdExp ((m : ℝ) * g n)‖ := by
    rw [← abs_of_nonneg herr_nonneg, ← Real.norm_eq_abs, ← Complex.norm_real, herr_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      have hsum0 : ‖∑ n ∈ I, stdExp ((0 : ℝ) * g n)‖ ≤ (I.card : ℝ) :=
        (norm_sum_le _ _).trans_eq (by simp)
      have h0le := norm_vaalerErrorCoeff_le J 0
      calc ‖vaalerErrorCoeff J 0‖ * ‖∑ n ∈ I, stdExp ((0 : ℝ) * g n)‖
          ≤ (1 / (2 * ((J : ℝ) + 1))) * (2 * B) :=
            mul_le_mul h0le (hsum0.trans hI_card) (norm_nonneg _) (by positivity)
        _ = B / ((J : ℝ) + 1) := by
            have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hJ1]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul]
  have hfreq : ∀ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
      (‖vaalerCoeff J m‖ + ‖vaalerErrorCoeff J m‖) * ‖∑ n ∈ I, stdExp ((m : ℝ) * g n)‖ ≤
        (1 / |(m : ℝ)|) * (C_pair * ((|(m : ℝ)| * A) ^ κ * B ^ lam + (|(m : ℝ)| * A)⁻¹)) := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hm_icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have hm_abs_pos : 0 < |(m : ℝ)| := abs_pos.mpr hmR
    have hm_abs_le : |(m : ℝ)| ≤ (J : ℝ) := by
      exact_mod_cast abs_le.mpr hm_icc
    have hcoeff_saw : ‖vaalerCoeff J m‖ ≤ 1 / (2 * |(m : ℝ)|) := by
      refine (norm_vaalerCoeff_le J hm0).trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    have hcoeff_err : ‖vaalerErrorCoeff J m‖ ≤ 1 / (2 * |(m : ℝ)|) := by
      refine (norm_vaalerErrorCoeff_le J m).trans ?_
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcoeff_sum : ‖vaalerCoeff J m‖ + ‖vaalerErrorCoeff J m‖ ≤ 1 / |(m : ℝ)| := by
      have : 1 / (2 * |(m : ℝ)|) + 1 / (2 * |(m : ℝ)|) = 1 / |(m : ℝ)| := by
        field_simp [hm_abs_pos.ne']
        ring
      linarith
    have hsum_m := hstd (|(m : ℝ)| * A) (fun x ↦ (m : ℝ) * g x)
      (mul_pos hm_abs_pos hA) (hg.const_mul hmR)
    exact mul_le_mul hcoeff_sum hsum_m (norm_nonneg _) (by positivity)
  have hcomb : ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        (‖vaalerCoeff J m‖ + ‖vaalerErrorCoeff J m‖) * ‖∑ n ∈ I, stdExp ((m : ℝ) * g n)‖ ≤
      (2 * C_pair / κ) * (J : ℝ) ^ κ * A ^ κ * B ^ lam + 4 * C_pair * A⁻¹ := by
    have hle1 := Finset.sum_le_sum hfreq
    rw [sum_Icc_erase_zero_eq J, sum_Icc_erase_zero_eq J] at hle1
    have hpair : ∑ k ∈ Finset.Icc 1 J,
        ((1 / |((k : ℤ) : ℝ)|) *
            (C_pair * ((|((k : ℤ) : ℝ)| * A) ^ κ * B ^ lam + (|((k : ℤ) : ℝ)| * A)⁻¹)) +
          (1 / |((-(k : ℤ) : ℤ) : ℝ)|) *
            (C_pair * ((|((-(k : ℤ) : ℤ) : ℝ)| * A) ^ κ * B ^ lam +
              (|((-(k : ℤ) : ℤ) : ℝ)| * A)⁻¹))) =
        2 * C_pair * (A ^ κ * B ^ lam * ∑ k ∈ Finset.Icc 1 J, (k : ℝ) ^ (κ - 1) +
          A⁻¹ * ∑ k ∈ Finset.Icc 1 J, 1 / (k : ℝ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [Int.cast_natCast, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hk_pos,
        Real.mul_rpow hk_pos.le hA.le]
      have hk_pow : (k : ℝ)⁻¹ * (k : ℝ) ^ κ = (k : ℝ) ^ (κ - 1) := by
        rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos, add_comm (-1) κ,
          ← sub_eq_add_neg]
      have hk_inv : (k : ℝ)⁻¹ * ((k : ℝ) * A)⁻¹ = A⁻¹ * (1 / (k : ℝ) ^ 2) := by
        field_simp [hk_pos.ne', hA.ne']
      calc (1 / (k : ℝ)) * (C_pair * ((k : ℝ) ^ κ * A ^ κ * B ^ lam + ((k : ℝ) * A)⁻¹)) +
            (1 / (k : ℝ)) * (C_pair * ((k : ℝ) ^ κ * A ^ κ * B ^ lam + ((k : ℝ) * A)⁻¹))
          = 2 * C_pair * (A ^ κ * B ^ lam * ((k : ℝ)⁻¹ * (k : ℝ) ^ κ) +
              (k : ℝ)⁻¹ * ((k : ℝ) * A)⁻¹) := by ring
        _ = 2 * C_pair * (A ^ κ * B ^ lam * (k : ℝ) ^ (κ - 1) + A⁻¹ * (1 / (k : ℝ) ^ 2)) := by
            rw [hk_pow, hk_inv]
    rw [hpair] at hle1
    have hsum1 := sum_Icc_rpow_sub_one_le hκ0 hκ1 J
    have hsum2 := sum_Icc_one_div_sq_le J
    have hAB_nn : 0 ≤ A ^ κ * B ^ lam := by positivity
    have hAinv_nn : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
    rw [sum_Icc_erase_zero_eq J]
    calc ∑ m ∈ Finset.Icc 1 J,
          ((‖vaalerCoeff J (m : ℤ)‖ + ‖vaalerErrorCoeff J (m : ℤ)‖) *
              ‖∑ n ∈ I, stdExp (((m : ℤ) : ℝ) * g n)‖ +
            (‖vaalerCoeff J (-(m : ℤ))‖ + ‖vaalerErrorCoeff J (-(m : ℤ))‖) *
              ‖∑ n ∈ I, stdExp (((-(m : ℤ) : ℤ) : ℝ) * g n)‖)
        ≤ 2 * C_pair * (A ^ κ * B ^ lam * ((J : ℝ) ^ κ / κ) + A⁻¹ * 2) := by
          refine hle1.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hsum1 hAB_nn)
            (mul_le_mul_of_nonneg_left hsum2 hAinv_nn)) (by positivity))
      _ = (2 * C_pair / κ) * (J : ℝ) ^ κ * A ^ κ * B ^ lam + 4 * C_pair * A⁻¹ := by ring
  have hsum_add : ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        ‖vaalerCoeff J m‖ * ‖∑ n ∈ I, stdExp ((m : ℝ) * g n)‖ +
      ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        ‖vaalerErrorCoeff J m‖ * ‖∑ n ∈ I, stdExp ((m : ℝ) * g n)‖ =
      ∑ m ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        (‖vaalerCoeff J m‖ + ‖vaalerErrorCoeff J m‖) * ‖∑ n ∈ I, stdExp ((m : ℝ) * g n)‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Graham--Kolesnik sawtooth exponential sum bound**: for any Graham--Kolesnik exponent pair
$(\kappa, \lambda)$ and any $s > 0$, there exist $P \ge 2$, $\varepsilon \in (0, 1/2)$, and
$C > 0$ such that for all $B \ge 1$, $1 \le h \le B$, $A > 0$, and every $g$ satisfying
`CircleMethod.HasMonomialSmoothScaleOrder P g B h s A ε`,
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor}
\tilde{B}_1(g(n))\right| \le
C\bigl(A^{\kappa / (\kappa + 1)} B^{(\kappa + \lambda) / (\kappa + 1)} + A^{-1}\bigr).$$ -/
theorem abs_sum_Ioc_periodicBernoulli_le_of_isGKExponentPair
    {κ lam : ℝ} (hpair : IsGKExponentPair κ lam) {s : ℝ} (hs : 0 < s) :
    ∃ P : ℕ, 2 ≤ P ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ (B h A : ℝ) (g : ℝ → ℝ),
            1 ≤ B → 1 ≤ h → h ≤ B → 0 < A →
              HasMonomialSmoothScaleOrder P g B h s A ε →
                |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)| ≤
                  C * (A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) + A⁻¹) := by
  have hκ : 0 < κ ∨ lam = 1 := hpair.pos_or_eq_one
  rcases isGKExponentPair_iff.mp hpair with ⟨hκ0, hκ_half, hlam_half, hlam1, hbound_fn⟩
  have htriv_bd : ∀ (B h : ℝ) (g : ℝ → ℝ), 1 ≤ B → 0 ≤ h → h ≤ B →
      |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)| ≤ B := by
    intro B h g hB hh0 hhB
    have hcard : ((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).card : ℝ) ≤ 2 * B := by
      rw [Nat.card_Ioc]
      linarith [Nat.floor_le (show 0 ≤ B + h by linarith),
        (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ⌊B + h⌋₊ ⌊B⌋₊)]
    calc |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)|
        ≤ ∑ _n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, (1 / 2 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun n _ ↦ Asymptotics.abs_periodicBernoulli_one_le (g n))
      _ = (1 / 2 : ℝ) * ((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (1 / 2 : ℝ) * (2 * B) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = B := by ring
  rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
  · obtain rfl : lam = 1 := hκ.resolve_left (lt_irrefl 0)
    refine ⟨2, le_rfl, 1 / 4, by norm_num, by norm_num, 1, one_pos, ?_⟩
    intro B h A g hB hh1 hhB hA _
    rw [zero_div, Real.rpow_zero, one_mul, zero_add, div_one, Real.rpow_one, one_mul]
    exact (htriv_bd B h g hB (by linarith) hhB).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr hA.le))
  · obtain ⟨P, hP, ε, hε0, hε1, C_pair, hC_pair, hstd⟩ := hbound_fn s hs
    set C : ℝ := 1 + 2 * C_pair / κ + 4 * C_pair
    have hC_pos : 0 < C := by positivity
    refine ⟨P, hP, ε, hε0, hε1, C, hC_pos, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
    have hB_pos : 0 < B := by linarith
    have hκ1_pos : 0 < κ + 1 := by linarith
    have hden_pos : 0 < A ^ κ * B ^ lam := by positivity
    set J_real : ℝ := (B / (A ^ κ * B ^ lam)) ^ (1 / (κ + 1))
    have hJr_pos : 0 < J_real := Real.rpow_pos_of_pos (div_pos hB_pos hden_pos) _
    have hrhs_nn : 0 ≤ A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) + A⁻¹ := by positivity
    by_cases hJr_lt : J_real < 1
    · have hB_lt : B < A ^ κ * B ^ lam := by
        by_contra! hle
        have : 1 ≤ J_real := Real.one_le_rpow ((one_le_div hden_pos).mpr hle) (by positivity)
        linarith
      have hB_pow : B ^ (1 / (κ + 1)) ≤ A ^ (κ / (κ + 1)) * B ^ (lam / (κ + 1)) := by
        have h1 := Real.rpow_le_rpow hB_pos.le hB_lt.le (by positivity : 0 ≤ 1 / (κ + 1))
        rw [Real.mul_rpow (Real.rpow_nonneg hA.le κ) (Real.rpow_nonneg hB_pos.le lam),
          ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le,
          show κ * (1 / (κ + 1)) = κ / (κ + 1) by ring,
          show lam * (1 / (κ + 1)) = lam / (κ + 1) by ring] at h1
        exact h1
      have hB_le_bal : B ≤ A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) := by
        calc B = B ^ (κ / (κ + 1) + 1 / (κ + 1)) := by
              rw [show κ / (κ + 1) + 1 / (κ + 1) = 1 by field_simp [hκ1_pos.ne'],
                Real.rpow_one]
          _ = B ^ (κ / (κ + 1)) * B ^ (1 / (κ + 1)) := Real.rpow_add hB_pos _ _
          _ ≤ B ^ (κ / (κ + 1)) * (A ^ (κ / (κ + 1)) * B ^ (lam / (κ + 1))) :=
              mul_le_mul_of_nonneg_left hB_pow (by positivity)
          _ = A ^ (κ / (κ + 1)) * (B ^ (κ / (κ + 1)) * B ^ (lam / (κ + 1))) := by ring
          _ = A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) := by
              rw [← Real.rpow_add hB_pos,
                show κ / (κ + 1) + lam / (κ + 1) = (κ + lam) / (κ + 1) by ring]
      have h1C : 1 ≤ C := by
        dsimp [C]
        linarith [show 0 ≤ 2 * C_pair / κ + 4 * C_pair by positivity]
      calc |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)|
          ≤ B := htriv_bd B h g hB (by linarith) hhB
        _ ≤ A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) + A⁻¹ :=
            hB_le_bal.trans (le_add_of_nonneg_right (inv_nonneg.mpr hA.le))
        _ ≤ C * (A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) + A⁻¹) :=
            le_mul_of_one_le_left hrhs_nn h1C
    · push Not at hJr_lt
      set J : ℕ := ⌊J_real⌋₊
      have hJ_le : (J : ℝ) ≤ J_real := Nat.floor_le hJr_pos.le
      have hJr_lt_succ : J_real < (J : ℝ) + 1 := Nat.lt_floor_add_one J_real
      have hvaaler := abs_sum_Ioc_periodicBernoulli_le_of_vaaler hκ_pos (by linarith) hC_pair
        hB hh1 hhB hA hg (fun A' g' hA' hg' ↦ hstd B h A' g' hB hh1 hhB hA' hg') J
      have hB_div_eq : B / J_real = A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) := by
        have hJr_decomp : J_real = B ^ (1 / (κ + 1)) /
            (A ^ (κ / (κ + 1)) * B ^ (lam / (κ + 1))) := by
          dsimp [J_real]
          rw [Real.div_rpow hB_pos.le hden_pos.le,
            Real.mul_rpow (Real.rpow_nonneg hA.le κ) (Real.rpow_nonneg hB_pos.le lam),
            ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le,
            show κ * (1 / (κ + 1)) = κ / (κ + 1) by ring,
            show lam * (1 / (κ + 1)) = lam / (κ + 1) by ring]
        rw [hJr_decomp, div_div_eq_mul_div, mul_comm B, mul_div_assoc,
          show B / B ^ (1 / (κ + 1)) = B ^ (κ / (κ + 1)) by
            conv_lhs => lhs; rw [← Real.rpow_one B]
            rw [← Real.rpow_sub hB_pos, show 1 - 1 / (κ + 1) = κ / (κ + 1) by
              field_simp [hκ1_pos.ne']; ring]]
        calc (A ^ (κ / (κ + 1)) * B ^ (lam / (κ + 1))) * B ^ (κ / (κ + 1))
            = A ^ (κ / (κ + 1)) * (B ^ (lam / (κ + 1)) * B ^ (κ / (κ + 1))) := by ring
          _ = A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) := by
              rw [← Real.rpow_add hB_pos,
                show lam / (κ + 1) + κ / (κ + 1) = (κ + lam) / (κ + 1) by ring]
      have hterm1 : B / ((J : ℝ) + 1) ≤ A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) := by
        rw [← hB_div_eq]
        exact div_le_div_of_nonneg_left hB_pos.le hJr_pos hJr_lt_succ.le
      have hJr_pow_eq : J_real ^ κ * A ^ κ * B ^ lam =
          A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) := by
        have hJr_κ : J_real ^ κ = B ^ (κ / (κ + 1)) /
            (A ^ (κ * κ / (κ + 1)) * B ^ (lam * κ / (κ + 1))) := by
          dsimp [J_real]
          rw [← Real.rpow_mul (div_pos hB_pos hden_pos).le,
            show (1 / (κ + 1)) * κ = κ / (κ + 1) by ring,
            Real.div_rpow hB_pos.le hden_pos.le,
            Real.mul_rpow (Real.rpow_nonneg hA.le κ) (Real.rpow_nonneg hB_pos.le lam),
            ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le,
            show κ * (κ / (κ + 1)) = κ * κ / (κ + 1) by ring,
            show lam * (κ / (κ + 1)) = lam * κ / (κ + 1) by ring]
        rw [hJr_κ]
        have hA_pow : A ^ κ / A ^ (κ * κ / (κ + 1)) = A ^ (κ / (κ + 1)) := by
          rw [← Real.rpow_sub hA]
          congr 1
          field_simp [hκ1_pos.ne']
          ring
        have hB_pow : B ^ (κ / (κ + 1)) * B ^ lam / B ^ (lam * κ / (κ + 1)) =
            B ^ ((κ + lam) / (κ + 1)) := by
          rw [← Real.rpow_add hB_pos, ← Real.rpow_sub hB_pos]
          congr 1
          field_simp [hκ1_pos.ne']
          ring
        calc B ^ (κ / (κ + 1)) / (A ^ (κ * κ / (κ + 1)) * B ^ (lam * κ / (κ + 1))) *
              A ^ κ * B ^ lam
            = (A ^ κ / A ^ (κ * κ / (κ + 1))) *
                (B ^ (κ / (κ + 1)) * B ^ lam / B ^ (lam * κ / (κ + 1))) := by ring
          _ = A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) := by rw [hA_pow, hB_pow]
      have hterm2 : (J : ℝ) ^ κ * A ^ κ * B ^ lam ≤
          A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) := by
        rw [← hJr_pow_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg J) hJ_le hκ_pos.le)
            (by positivity))
          (by positivity)
      have hmain_coeff : (2 * C_pair / κ) * (J : ℝ) ^ κ * A ^ κ * B ^ lam ≤
          (2 * C_pair / κ) * (A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1))) := by
        rw [mul_assoc (2 * C_pair / κ), mul_assoc (2 * C_pair / κ)]
        exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hterm2) (by positivity)
      calc |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)|
          ≤ B / ((J : ℝ) + 1) + (2 * C_pair / κ) * (J : ℝ) ^ κ * A ^ κ * B ^ lam +
              4 * C_pair * A⁻¹ := hvaaler
        _ ≤ (1 + 2 * C_pair / κ) * (A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1))) +
              (4 * C_pair) * A⁻¹ := by linarith
        _ ≤ C * (A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) + A⁻¹) := by
            have h1 : 1 + 2 * C_pair / κ ≤ C := by dsimp [C]; linarith
            have h2 : 4 * C_pair ≤ C := by
              dsimp [C]
              linarith [show 0 ≤ 1 + 2 * C_pair / κ by positivity]
            nlinarith [show 0 ≤ A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) by positivity,
              inv_nonneg.mpr hA.le]

/-- Fractional-part reformulation of
`CircleMethod.abs_sum_Ioc_periodicBernoulli_le_of_isGKExponentPair` for
$\{g(n)\} - 1/2$. -/
theorem abs_sum_Ioc_fract_sub_half_le_of_isGKExponentPair
    {κ lam : ℝ} (hpair : IsGKExponentPair κ lam) {s : ℝ} (hs : 0 < s) :
    ∃ P : ℕ, 2 ≤ P ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ (B h A : ℝ) (g : ℝ → ℝ),
            1 ≤ B → 1 ≤ h → h ≤ B → 0 < A →
              HasMonomialSmoothScaleOrder P g B h s A ε →
                |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, (Int.fract (g n) - 1 / 2)| ≤
                  C * (A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) + A⁻¹) := by
  simpa only [Asymptotics.periodicBernoulli_one_eq] using
    abs_sum_Ioc_periodicBernoulli_le_of_isGKExponentPair hpair hs

/-- Specialized power-phase sawtooth sum bound for $s = r + 1$ ($r > 0$) and derivative scale
$A = r y B^{-(r + 1)}$ ($y > 0$): for any `CircleMethod.IsGKExponentPair` $(\kappa, \lambda)$,
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} \tilde{B}_1(g(n))\right| \le
C\left(y^{\kappa / (\kappa + 1)} B^{(\lambda - r\kappa) / (\kappa + 1)} +
\frac{B^{r + 1}}{y}\right).$$ -/
theorem abs_sum_Ioc_periodicBernoulli_le_rpow_of_isGKExponentPair
    {κ lam : ℝ} (hpair : IsGKExponentPair κ lam) {r : ℝ} (hr : 0 < r) :
    ∃ P : ℕ, 2 ≤ P ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ (B h y : ℝ) (g : ℝ → ℝ),
            1 ≤ B → 1 ≤ h → h ≤ B → 0 < y →
              HasMonomialSmoothScaleOrder P g B h (r + 1) (r * y * B ^ (-(r + 1))) ε →
                |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)| ≤
                  C * (y ^ (κ / (κ + 1)) * B ^ ((lam - r * κ) / (κ + 1)) + B ^ (r + 1) / y) := by
  have hκ0 : 0 ≤ κ := (isGKExponentPair_iff.mp hpair).1
  have hκ1_pos : 0 < κ + 1 := by linarith
  obtain ⟨P, hP, ε, hε0, hε1, C₀, hC₀, hbd⟩ :=
    abs_sum_Ioc_periodicBernoulli_le_of_isGKExponentPair hpair (by linarith : 0 < r + 1)
  set K : ℝ := max (r ^ (κ / (κ + 1))) r⁻¹
  have hK_pos : 0 < K := lt_of_lt_of_le (inv_pos.mpr hr) (le_max_right _ _)
  refine ⟨P, hP, ε, hε0, hε1, C₀ * K, mul_pos hC₀ hK_pos, fun B h y g hB hh1 hhB hy hg ↦ ?_⟩
  have hB_pos : 0 < B := by linarith
  set A : ℝ := r * y * B ^ (-(r + 1))
  have hA_pos : 0 < A := by positivity
  have hsum := hbd B h A g hB hh1 hhB hA_pos hg
  have hterm1 : A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) =
      r ^ (κ / (κ + 1)) * (y ^ (κ / (κ + 1)) * B ^ ((lam - r * κ) / (κ + 1))) := by
    have hA_pow : A ^ (κ / (κ + 1)) =
        r ^ (κ / (κ + 1)) * y ^ (κ / (κ + 1)) * B ^ (-(r + 1) * (κ / (κ + 1))) := by
      dsimp [A]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hB_pos.le _),
        Real.mul_rpow hr.le hy.le, ← Real.rpow_mul hB_pos.le]
    have hB_pow : B ^ (-(r + 1) * (κ / (κ + 1))) * B ^ ((κ + lam) / (κ + 1)) =
        B ^ ((lam - r * κ) / (κ + 1)) := by
      rw [← Real.rpow_add hB_pos]
      congr 1
      field_simp [hκ1_pos.ne']
      ring
    calc A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1))
        = (r ^ (κ / (κ + 1)) * y ^ (κ / (κ + 1))) *
            (B ^ (-(r + 1) * (κ / (κ + 1))) * B ^ ((κ + lam) / (κ + 1))) := by
          rw [hA_pow]; ring
      _ = r ^ (κ / (κ + 1)) * (y ^ (κ / (κ + 1)) * B ^ ((lam - r * κ) / (κ + 1))) := by
          rw [hB_pow]; ring
  have hterm2 : A⁻¹ = r⁻¹ * (B ^ (r + 1) / y) := by
    dsimp [A]
    rw [mul_inv, mul_inv, ← Real.rpow_neg hB_pos.le, neg_neg]
    ring
  have hrhs1 : A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) ≤
      K * (y ^ (κ / (κ + 1)) * B ^ ((lam - r * κ) / (κ + 1))) := by
    rw [hterm1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hrhs2 : A⁻¹ ≤ K * (B ^ (r + 1) / y) := by
    rw [hterm2]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  calc |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (g n)|
      ≤ C₀ * (A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) + A⁻¹) := hsum
    _ ≤ C₀ * (K * (y ^ (κ / (κ + 1)) * B ^ ((lam - r * κ) / (κ + 1))) +
          K * (B ^ (r + 1) / y)) := mul_le_mul_of_nonneg_left (add_le_add hrhs1 hrhs2) hC₀.le
    _ = (C₀ * K) * (y ^ (κ / (κ + 1)) * B ^ ((lam - r * κ) / (κ + 1)) + B ^ (r + 1) / y) := by
        ring

end SawtoothBounds

/-! ### Exponent-pair convexity and ratio density -/

section ExponentPairRatio

/-- Convex interpolation of finite-order Graham--Kolesnik exponent pairs: if $(\kappa_1, \lambda_1)$
and $(\kappa_2, \lambda_2)$ satisfy `CircleMethod.IsGKExponentPair` and $0 \le \theta \le 1$, then
$((1 - \theta)\kappa_1 + \theta\kappa_2, (1 - \theta)\lambda_1 + \theta\lambda_2)$ is also a
`CircleMethod.IsGKExponentPair`. -/
theorem IsGKExponentPair.convex {κ₁ lam₁ κ₂ lam₂ θ : ℝ}
    (h1 : IsGKExponentPair κ₁ lam₁) (h2 : IsGKExponentPair κ₂ lam₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsGKExponentPair ((1 - θ) * κ₁ + θ * κ₂) ((1 - θ) * lam₁ + θ * lam₂) := by
  rcases isGKExponentPair_iff.mp h1 with ⟨hκ₁0, hκ₁1, hlam₁0, hlam₁1, hbd1⟩
  rcases isGKExponentPair_iff.mp h2 with ⟨hκ₂0, hκ₂1, hlam₂0, hlam₂1, hbd2⟩
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  rw [isGKExponentPair_iff]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, fun s hs ↦ ?_⟩
  obtain ⟨P₁, hP₁, ε₁, hε₁0, hε₁1, C₁, hC₁, hsum1⟩ := hbd1 s hs
  obtain ⟨P₂, hP₂, ε₂, hε₂0, hε₂1, C₂, hC₂, hsum2⟩ := hbd2 s hs
  set P : ℕ := max P₁ P₂
  set ε : ℝ := min ε₁ ε₂
  set C : ℝ := max C₁ C₂
  refine ⟨P, le_trans hP₁ (le_max_left P₁ P₂), ε, lt_min hε₁0 hε₂0,
    (min_le_left ε₁ ε₂).trans_lt hε₁1, C, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂),
    fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  have hB_pos : 0 < B := by linarith
  have hg1 : HasMonomialSmoothScaleOrder P₁ g B h s A ε₁ :=
    (hg.mono_order (le_max_left P₁ P₂)).mono hB_pos hA.le (min_le_left ε₁ ε₂)
  have hg2 : HasMonomialSmoothScaleOrder P₂ g B h s A ε₂ :=
    (hg.mono_order (le_max_right P₁ P₂)).mono hB_pos hA.le (min_le_right ε₁ ε₂)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)
  have hb1 : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      C * (A ^ κ₁ * B ^ lam₁ + A⁻¹) :=
    (hsum1 B h A g hB hh1 hhB hA hg1).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  have hb2 : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      C * (A ^ κ₂ * B ^ lam₂ + A⁻¹) :=
    (hsum2 B h A g hB hh1 hhB hA hg2).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))
  have hmin : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      C * (min (A ^ κ₁ * B ^ lam₁) (A ^ κ₂ * B ^ lam₂) + A⁻¹) := by
    rw [← min_add_add_right, mul_min_of_nonneg _ _ hC_pos.le]
    exact le_min hb1 hb2
  have hinterp : min (A ^ κ₁ * B ^ lam₁) (A ^ κ₂ * B ^ lam₂) ≤
      (A ^ κ₁ * B ^ lam₁) ^ (1 - θ) * (A ^ κ₂ * B ^ lam₂) ^ θ := by
    set X : ℝ := A ^ κ₁ * B ^ lam₁
    set Y : ℝ := A ^ κ₂ * B ^ lam₂
    have hX_pos : 0 < X := by positivity
    have hY_pos : 0 < Y := by positivity
    have hm_pos : 0 < min X Y := lt_min hX_pos hY_pos
    calc min X Y
        = (min X Y) ^ ((1 - θ) + θ) := by
          rw [show (1 - θ) + θ = 1 by ring, Real.rpow_one]
      _ = (min X Y) ^ (1 - θ) * (min X Y) ^ θ := Real.rpow_add hm_pos _ _
      _ ≤ X ^ (1 - θ) * Y ^ θ :=
          mul_le_mul (Real.rpow_le_rpow hm_pos.le (min_le_left X Y) h1θ0)
            (Real.rpow_le_rpow hm_pos.le (min_le_right X Y) hθ0) (by positivity) (by positivity)
  have hexp_eq : (A ^ κ₁ * B ^ lam₁) ^ (1 - θ) * (A ^ κ₂ * B ^ lam₂) ^ θ =
      A ^ ((1 - θ) * κ₁ + θ * κ₂) * B ^ ((1 - θ) * lam₁ + θ * lam₂) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA.le κ₁) (Real.rpow_nonneg hB_pos.le lam₁),
      Real.mul_rpow (Real.rpow_nonneg hA.le κ₂) (Real.rpow_nonneg hB_pos.le lam₂),
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le,
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le]
    calc (A ^ (κ₁ * (1 - θ)) * B ^ (lam₁ * (1 - θ))) * (A ^ (κ₂ * θ) * B ^ (lam₂ * θ))
        = (A ^ (κ₁ * (1 - θ)) * A ^ (κ₂ * θ)) * (B ^ (lam₁ * (1 - θ)) * B ^ (lam₂ * θ)) := by
          ring
      _ = A ^ ((1 - θ) * κ₁ + θ * κ₂) * B ^ ((1 - θ) * lam₁ + θ * lam₂) := by
          rw [← Real.rpow_add hA, ← Real.rpow_add hB_pos,
            show κ₁ * (1 - θ) + κ₂ * θ = (1 - θ) * κ₁ + θ * κ₂ by ring,
            show lam₁ * (1 - θ) + lam₂ * θ = (1 - θ) * lam₁ + θ * lam₂ by ring]
  exact hmin.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hinterp.trans_eq hexp_eq) le_rfl) hC_pos.le)

/-- Graham--Kolesnik exponent-pair ratio density predicate: for every real $r \ge 1$ and
every $\varepsilon > 0$, there exists a Graham--Kolesnik exponent pair $(\kappa, \lambda)$ with
$\kappa > 0$ such that $|\lambda / \kappa - r| < \varepsilon$. (Unconditionally proved below via
`CircleMethod.IsGKExponentPair.convex` interpolating between $(0, 1)$ and $(1/2, 1/2)$.) -/
def ExponentPairRatioConjecture : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∃ κ lam : ℝ, IsGKExponentPair κ lam ∧ 0 < κ ∧ |lam / κ - r| < ε

/-- Definitional equality for `CircleMethod.ExponentPairRatioConjecture`. -/
theorem exponentPairRatioConjecture_def :
    ExponentPairRatioConjecture =
      (∀ r : ℝ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
        ∃ κ lam : ℝ, IsGKExponentPair κ lam ∧ 0 < κ ∧ |lam / κ - r| < ε) := by
  rfl

/-- Unfolding equivalence for `CircleMethod.ExponentPairRatioConjecture`. -/
@[simp, grind =]
theorem exponentPairRatioConjecture_iff :
    ExponentPairRatioConjecture ↔
      ∀ r : ℝ, 1 ≤ r → ∀ ε : ℝ, 0 < ε →
        ∃ κ lam : ℝ, IsGKExponentPair κ lam ∧ 0 < κ ∧ |lam / κ - r| < ε := by
  rfl

/-- Unconditional base-case witness for `CircleMethod.ExponentPairRatioConjecture` at ratio $r = 1$
via van der Corput's pair $(1/2, 1/2)$. -/
theorem exists_isGKExponentPair_ratio_one :
    ∀ ε : ℝ, 0 < ε →
      ∃ κ lam : ℝ, IsGKExponentPair κ lam ∧ 0 < κ ∧ |lam / κ - 1| < ε := fun ε hε ↦
  ⟨1 / 2, 1 / 2, isGKExponentPair_half_half, by norm_num, by simpa using hε⟩

/-- Unconditional proof of `CircleMethod.ExponentPairRatioConjecture` via convex interpolation
(`CircleMethod.IsGKExponentPair.convex`) between $(0, 1)$ and $(1/2, 1/2)$. -/
theorem exponentPairRatioConjecture : ExponentPairRatioConjecture := by
  rw [exponentPairRatioConjecture_iff]
  intro r hr ε hε
  have hr1_pos : 0 < r + 1 := by linarith
  set θ : ℝ := 2 / (r + 1)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hr1_pos).mpr (by linarith)
  refine ⟨(1 - θ) * 0 + θ * (1 / 2), (1 - θ) * 1 + θ * (1 / 2),
    isGKExponentPair_zero_one.convex isGKExponentPair_half_half hθ0 hθ1, ?_, ?_⟩
  · dsimp [θ]
    positivity
  · have hratio : ((1 - θ) * 1 + θ * (1 / 2)) / ((1 - θ) * 0 + θ * (1 / 2)) = r := by
      dsimp [θ]
      field_simp [hr1_pos.ne']
      ring
    rw [hratio, sub_self, abs_zero]
    exact hε

end ExponentPairRatio

/-! ### Positive benchmark and sharpness counterexample -/

section Witnesses

/-- Positive benchmark for `CircleMethod.abs_sum_Ioc_periodicBernoulli_le_rpow_of_isGKExponentPair`:
applying $(1/2, 1/2)$ to the exact power phase $g(x) = y x^{-r}$ ($r > 0$, $y > 0$) yields
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor}
\tilde{B}_1(y n^{-r})\right| \le C\left(y^{1/3} B^{(1 - r) / 3} + \frac{B^{r + 1}}{y}\right)$$
for all $B \ge 1$ and $1 \le h \le B$. -/
theorem exists_const_abs_sum_Ioc_periodicBernoulli_mul_neg_rpow_le
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B h y : ℝ), 1 ≤ B → 1 ≤ h → h ≤ B → 0 < y →
      |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, Asymptotics.periodicBernoulli 1 (y * (n : ℝ) ^ (-r))| ≤
        C * (y ^ (1 / 3 : ℝ) * B ^ ((1 - r) / 3) + B ^ (r + 1) / y) := by
  obtain ⟨P, _, ε, hε0, _, C, hC, hbd⟩ :=
    abs_sum_Ioc_periodicBernoulli_le_rpow_of_isGKExponentPair
      isGKExponentPair_half_half hr
  refine ⟨C, hC, fun B h y hB hh1 hhB hy ↦ ?_⟩
  have hB_pos : 0 < B := by linarith
  have hmon : HasMonomialSmoothScaleOrder P (fun x : ℝ ↦ y * x ^ (-r)) B h (r + 1)
      (r * y * B ^ (-(r + 1))) ε := by
    have hraw := hasMonomialSmoothScaleOrder_const_mul_rpow (P := P) (c := y) (θ := -r)
      (B := B) (h := h) (ε := ε) (by linarith) (by linarith) hy.ne' hB_pos hε0.le
    rw [show 1 - -r = r + 1 by ring, abs_of_pos hy, abs_neg, abs_of_pos hr,
      show -r - 1 = -(r + 1) by ring, show y * r * B ^ (-(r + 1)) = r * y * B ^ (-(r + 1)) by
        ring] at hraw
    exact hraw
  have hsum := hbd B h y (fun x : ℝ ↦ y * x ^ (-r)) hB hh1 hhB hy hmon
  have hk1 : ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) = 1 / 3 := by norm_num
  have hk2 : (((1 / 2 : ℝ) - r * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) + 1)) = (1 - r) / 3 := by ring
  simpa only [hk1, hk2] using hsum

/-- Sharpness counterexample showing that `CircleMethod.HasMonomialSmoothScaleOrder` is
genuinely required in `CircleMethod.abs_sum_Ioc_periodicBernoulli_le_of_isGKExponentPair`:
for any $\kappa > 0$, $\lambda \le 1$, order $P \ge 1$, $s \in \mathbb{R}$, $\varepsilon < 1$, and
any constant $C > 0$, there exist admissible $B \ge 1$, $1 \le h \le B$, and $A > 0$ such that the
constant zero function fails `HasMonomialSmoothScaleOrder` and strictly violates the
$C(A^{\kappa / (\kappa + 1)} B^{(\kappa + \lambda) / (\kappa + 1)} + A^{-1})$ sawtooth bound. -/
theorem exists_counterexample_const_periodicBernoulli_one
    {κ lam s ε C : ℝ} {P : ℕ} (hκ : 0 < κ) (hlam : lam ≤ 1)
    (hP : 1 ≤ P) (hε : ε < 1) (hC : 0 < C) :
    ∃ B h A : ℝ, 1 ≤ B ∧ 1 ≤ h ∧ h ≤ B ∧ 0 < A ∧
      ¬ HasMonomialSmoothScaleOrder P (fun _ : ℝ ↦ (0 : ℝ)) B h s A ε ∧
      C * (A ^ (κ / (κ + 1)) * B ^ ((κ + lam) / (κ + 1)) + A⁻¹) <
        |∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊,
          Asymptotics.periodicBernoulli 1 ((fun _ : ℝ ↦ (0 : ℝ)) n)| := by
  have hκ1_pos : 0 < κ + 1 := by linarith
  set δ : ℝ := min (1 / 2 : ℝ) (κ / (2 * (κ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  set T : ℝ := (4 * C + 1) ^ (1 / δ)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt T
  set N : ℕ := max M 1
  have hN1 : 1 ≤ N := le_max_right M 1
  have hNR_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNR_pos : (0 : ℝ) < N := by linarith
  have hT_lt : T < (N : ℝ) := lt_of_lt_of_le hM_gt (by exact_mod_cast le_max_left M 1)
  have hN_pow_gt : 4 * C + 1 < (N : ℝ) ^ δ := by
    have hpow : (T ^ δ) < (N : ℝ) ^ δ :=
      Real.rpow_lt_rpow (by positivity) hT_lt hδ_pos
    have hT_eq : T ^ δ = 4 * C + 1 := by
      dsimp [T]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
    linarith
  set A : ℝ := (N : ℝ) ^ (-1 / 2 : ℝ)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hNR_pos _
  refine ⟨(N : ℝ), (N : ℝ), A, hNR_ge1, hNR_ge1, le_rfl, hA_pos,
    not_hasMonomialSmoothScaleOrder_const hP hNR_pos (by positivity) hA_pos hε, ?_⟩
  have hlhs : |∑ n ∈ Finset.Ioc ⌊(N : ℝ)⌋₊ ⌊(N : ℝ) + (N : ℝ)⌋₊,
      Asymptotics.periodicBernoulli 1 0| = (N : ℝ) / 2 := by
    rw [show (N : ℝ) + (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast, Nat.floor_natCast,
      show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, Asymptotics.periodicBernoulli_intCast,
      bernoulli_one, Rat.cast_neg, Rat.cast_inv, Rat.cast_ofNat,
      Finset.sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul, abs_mul,
      abs_of_pos hNR_pos, show |(-(2⁻¹ : ℝ))| = 1 / 2 by norm_num]
    ring
  have hA_pow : A ^ (κ / (κ + 1)) * (N : ℝ) ^ ((κ + lam) / (κ + 1)) ≤ (N : ℝ) ^ (1 - δ) := by
    dsimp [A]
    rw [← Real.rpow_mul hNR_pos.le, ← Real.rpow_add hNR_pos]
    refine Real.rpow_le_rpow_of_exponent_le hNR_ge1 ?_
    have hδ_le : δ ≤ κ / (2 * (κ + 1)) := min_le_right _ _
    have hlam_le : (κ + lam) / (κ + 1) ≤ 1 := (div_le_one hκ1_pos).mpr (by linarith)
    have heq : (-1 / 2 : ℝ) * (κ / (κ + 1)) = -(κ / (2 * (κ + 1))) := by
      field_simp [hκ1_pos.ne']
    linarith
  have hA_inv : A⁻¹ ≤ (N : ℝ) ^ (1 - δ) := by
    dsimp [A]
    rw [← Real.rpow_neg hNR_pos.le, show -(-1 / 2 : ℝ) = 1 / 2 by norm_num]
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    exact Real.rpow_le_rpow_of_exponent_le hNR_ge1 (by linarith)
  have hrhs_bound : C * (A ^ (κ / (κ + 1)) * (N : ℝ) ^ ((κ + lam) / (κ + 1)) + A⁻¹) ≤
      2 * C * (N : ℝ) ^ (1 - δ) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hA_pow hA_inv) hC.le
    linarith
  have hN_split : (N : ℝ) = (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ := by
    rw [← Real.rpow_add hNR_pos, sub_add_cancel, Real.rpow_one]
  have hlt : 2 * C * (N : ℝ) ^ (1 - δ) < (N : ℝ) / 2 := by
    have h1 : 4 * C < (N : ℝ) ^ δ := by linarith
    have h2 : 0 < (N : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos hNR_pos _
    nlinarith [mul_lt_mul_of_pos_left h1 h2]
  dsimp only
  exact (hrhs_bound.trans_lt hlt).trans_eq hlhs.symm

end Witnesses

end CircleMethod
